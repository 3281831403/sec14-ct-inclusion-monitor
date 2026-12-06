"""Public smoke tests for the CT inclusion monitoring exercise."""

from __future__ import annotations

import hashlib

import pytest

from ctmon import (
    MAX_TIMESTAMP,
    STAGES,
    fold_path,
    leaf_hash,
    merkle_root,
    node_hash,
    parse_sth,
    profile,
    prove,
    run_monitor,
    sth_signature,
)

T = 1_650_000_000
ENTRIES = ["alpha", "bravo", "charlie"]


def digest(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def nodes():
    leaves = [digest("leaf|" + str(index) + "|" + entry) for index, entry in enumerate(ENTRIES)]
    inner = digest("node|" + leaves[0] + "|" + leaves[1])
    return leaves, inner, digest("node|" + inner + "|" + leaves[2])


def head(size=3, root=None, timestamp=T):
    _, _, root_hash = nodes()
    root = root_hash if root is None else root
    signature = sth_signature(size, root, timestamp)
    return {
        "tree_size": size,
        "root_hash": root,
        "timestamp": timestamp,
        "signature": signature,
    }


def snapshot(size=2, entries=None):
    entries = ENTRIES[:size] if entries is None else entries
    return {
        "tree_size": size,
        "root_hash": merkle_root(entries),
        "timestamp": T - 100,
    }


def report(entries=None):
    entries = ENTRIES if entries is None else entries
    proofs = [
        {"index": index, "entry": entries[index], "path": prove(entries, index)}
        for index in (0, len(entries) - 1)
    ]
    return {"sth": head(len(entries), merkle_root(entries)), "batch": list(entries), "proofs": proofs}


def test_tree_head_shape_and_signature():
    prof = profile()
    assert prof["stages"] == list(STAGES)
    assert prof["max_tree"] == 128 and prof["max_entry"] == 96
    assert prof["max_timestamp"] == MAX_TIMESTAMP
    assert parse_sth(head())["tree_size"] == 3
    with pytest.raises(ValueError):
        parse_sth(head(size=0))
    with pytest.raises(ValueError):
        parse_sth(head(size=129))
    with pytest.raises(ValueError):
        parse_sth(head(timestamp=MAX_TIMESTAMP))
    with pytest.raises(ValueError):
        parse_sth(dict(head(), signature=digest("sth|3|x|0")))
    with pytest.raises(ValueError):
        parse_sth(dict(head(), extra=1))
    with pytest.raises(ValueError):
        parse_sth(dict(head(), root_hash="0" * 63))
    with pytest.raises(ValueError):
        profile("loose")


def test_leaf_and_node_hashing():
    leaves, inner, root_hash = nodes()
    assert leaf_hash("alpha", 0) == leaves[0]
    assert leaf_hash("alpha", 0) != leaf_hash("alpha", 1)
    assert leaf_hash("bravo", 1) == leaves[1]
    assert node_hash(leaves[0], leaves[1]) == inner
    assert node_hash(leaves[1], leaves[0]) != inner
    assert merkle_root(ENTRIES) == root_hash
    assert merkle_root(["alpha"]) == leaves[0]
    assert merkle_root(["alpha", "bravo"]) == inner
    with pytest.raises(ValueError):
        merkle_root([])
    with pytest.raises(ValueError):
        leaf_hash("a" * 97, 0)


def test_inclusion_paths_fold_to_the_root():
    _, _, root_hash = nodes()
    assert fold_path("alpha", 0, 3, prove(ENTRIES, 0)) == root_hash
    assert fold_path("bravo", 1, 3, prove(ENTRIES, 1)) == root_hash
    assert fold_path("charlie", 2, 3, prove(ENTRIES, 2)) == root_hash
    with pytest.raises(ValueError):
        fold_path("alpha", 0, 3, prove(ENTRIES, 0) + [leaf_hash("alpha", 0)])
    assert fold_path("alpha", 0, 3, list(reversed(prove(ENTRIES, 0)))) != root_hash
    with pytest.raises(ValueError):
        fold_path("alpha", 3, 3, [])
    with pytest.raises(ValueError):
        fold_path("alpha", 0, 3, ["zz"])
    with pytest.raises(ValueError):
        prove(ENTRIES, 3)


def test_monitor_batch_and_snapshot():
    document = report()
    out = run_monitor(document, snapshot())
    assert out["state"] == "consistent" and out["stages"] == list(STAGES)
    assert out["tree_size"] == 3 and out["root_hash"] == merkle_root(ENTRIES)
    assert out["snapshot"]["tree_size"] == 3
    short = dict(document, batch=ENTRIES[:2])
    assert run_monitor(short, snapshot())["stage"] == "leaf"
    detached = dict(document, batch=ENTRIES[:2] + ["delta"], proofs=[])
    assert run_monitor(detached, snapshot())["stage"] == "root"
    wrong_prefix = {"tree_size": 2, "root_hash": merkle_root(["xray", "yankee"]), "timestamp": T}
    assert run_monitor(document, wrong_prefix)["stage"] == "monitor"
    ahead = {"tree_size": 4, "root_hash": merkle_root(["a", "b", "c", "d"]), "timestamp": T}
    assert run_monitor(document, ahead)["stage"] == "monitor"


def test_monitor_policy_and_stage_rollback():
    document = report()
    strict = run_monitor(document)
    assert strict["state"] == "rejected" and strict["stage"] == "monitor"
    relaxed = run_monitor(document, policy="relaxed")
    assert relaxed["state"] == "consistent"
    assert relaxed["snapshot"]["root_hash"] == merkle_root(ENTRIES)

    for broken in (
        dict(document, sth=dict(document["sth"], tree_size=0)),
        dict(document, batch=[]),
        dict(document, proofs=[{"index": 0, "entry": "wrong", "path": prove(ENTRIES, 0)}]),
        dict(document, proofs=[{"index": 0, "entry": "alpha", "path": ["0" * 64]}]),
    ):
        out = run_monitor(broken)
        assert out["state"] == "rejected"
        assert out["tree_size"] == 0 and out["root_hash"] == ""
        assert out["snapshot"] == {}
        assert out["stages"][-1] == out["stage"]

    duplicated = dict(
        document,
        proofs=[
            {"index": 0, "entry": "alpha", "path": prove(ENTRIES, 0)},
            {"index": 0, "entry": "alpha", "path": prove(ENTRIES, 0)},
        ],
    )
    assert run_monitor(duplicated)["stage"] == "path"
    assert run_monitor(document, snapshot()) == run_monitor(document, snapshot())
    with pytest.raises(ValueError):
        run_monitor(document, policy="loose")