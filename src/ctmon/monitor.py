"""Certificate transparency inclusion monitoring: proofs, roots and snapshots."""

from __future__ import annotations

import hashlib

ERROR = "invalid inclusion report"
STAGES = ("sth", "leaf", "path", "root", "monitor")
POLICIES = ("strict", "relaxed")
DEFAULT_POLICY = "strict"
HEX = frozenset("0123456789abcdef")
MAX_TREE = 128
MIN_TREE = 1
MAX_ENTRY = 96
MAX_PROOFS = 4
MAX_TIMESTAMP = 2**48


def _text(value, limit, low=1):
    if not isinstance(value, str) or not value.isascii():
        raise ValueError(ERROR)
    if not low <= len(value) <= limit:
        raise ValueError(ERROR)
    return value


def _count(value, low, high):
    if not isinstance(value, int) or isinstance(value, bool):
        raise ValueError(ERROR)
    if not low <= value <= high:
        raise ValueError(ERROR)
    return value


def _hex(value, width=64):
    if not isinstance(value, str) or len(value) != width:
        raise ValueError(ERROR)
    if any(char not in HEX for char in value):
        raise ValueError(ERROR)
    return value


def _digest(text):
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def profile(policy=DEFAULT_POLICY):
    """Report the policy vocabulary, the stages and the tree budgets."""
    if policy not in POLICIES:
        raise ValueError(ERROR)
    return {
        "policy": policy,
        "policies": list(POLICIES),
        "stages": list(STAGES),
        "max_tree": MAX_TREE,
        "max_entry": MAX_ENTRY,
        "max_proofs": MAX_PROOFS,
        "max_timestamp": MAX_TIMESTAMP,
    }


def leaf_hash(entry, index):
    """Hash one leaf with its position bound into the material."""
    text = _text(entry, MAX_ENTRY)
    index = _count(index, 0, MAX_TREE - 1)
    return _digest("leaf|" + str(index) + "|" + text)


def node_hash(left, right):
    """Hash an internal node from its two children in order."""
    left = _hex(left)
    right = _hex(right)
    return _digest("node|" + left + "|" + right)


def merkle_root(entries):
    """Build the promote-odd Merkle root of a leaf batch."""
    if not isinstance(entries, list) or not MIN_TREE <= len(entries) <= MAX_TREE:
        raise ValueError(ERROR)
    layer = [leaf_hash(entry, index) for index, entry in enumerate(entries)]
    while len(layer) > 1:
        level = []
        for index in range(0, len(layer) - 1, 2):
            level.append(node_hash(layer[index], layer[index + 1]))
        if len(layer) % 2:
            # The lone trailing node has no partner: promote it unchanged.
            level.append(layer[-1])
        layer = level
    return layer[0]


def prove(entries, index):
    """Return the sibling path for one leaf of a leaf batch."""
    size = len(entries) if isinstance(entries, list) else 0
    if not MIN_TREE <= size <= MAX_TREE:
        raise ValueError(ERROR)
    index = _count(index, 0, size - 1)
    layer = [leaf_hash(entry, position) for position, entry in enumerate(entries)]
    path = []
    position = index
    while len(layer) > 1:
        level = []
        for step in range(0, len(layer) - 1, 2):
            level.append(node_hash(layer[step], layer[step + 1]))
        if len(layer) % 2:
            level.append(layer[-1])
        if position % 2 == 1:
            path.append(layer[position - 1])
        elif position + 1 < len(layer):
            path.append(layer[position + 1])
        layer = level
        position //= 2
    return path


def _path_length(index, size):
    """Number of sibling hashes on the promote-odd path of ``index``.

    Every level pairs adjacent nodes (0,1), (2,3), ...; a lone trailing
    node in an odd-sized layer is promoted without a sibling.  The count is
    therefore a strict function of the leaf position and the tree size.
    """
    count = 0
    position = index
    layer = size
    while layer > 1:
        if position % 2 == 1 or position + 1 < layer:
            count += 1
        position //= 2
        layer = (layer + 1) // 2
    return count


def fold_path(entry, index, tree_size, path):
    """Recompute a root by folding one leaf with its sibling path."""
    text = _text(entry, MAX_ENTRY)
    index = _count(index, 0, MAX_TREE - 1)
    size = _count(tree_size, MIN_TREE, MAX_TREE)
    if index >= size:
        raise ValueError(ERROR)
    if not isinstance(path, list) or len(path) > MAX_TREE:
        raise ValueError(ERROR)
    expected = _path_length(index, size)
    if len(path) != expected:
        raise ValueError(ERROR)
    current = leaf_hash(text, index)
    position = index
    cursor = 0
    while size > 1:
        if position % 2 == 1:
            # Current node is the right child: sibling goes on the left.
            if cursor >= len(path):
                raise ValueError(ERROR)
            sibling = _hex(path[cursor])
            cursor += 1
            current = node_hash(sibling, current)
        elif position + 1 < size:
            # Current node is the left child: sibling goes on the right.
            if cursor >= len(path):
                raise ValueError(ERROR)
            sibling = _hex(path[cursor])
            cursor += 1
            current = node_hash(current, sibling)
        position //= 2
        size = (size + 1) // 2
    if cursor != len(path):
        raise ValueError(ERROR)
    return current


def sth_signature(tree_size, root_hash, timestamp):
    """Derive the stand-in log signature over the tree head."""
    material = "|".join(("sth", str(tree_size), root_hash, str(timestamp)))
    return _digest(material)


def parse_sth(document):
    """Validate one signed tree head and check its signature."""
    if not isinstance(document, dict):
        raise ValueError(ERROR)
    if set(document) != {"tree_size", "root_hash", "timestamp", "signature"}:
        raise ValueError(ERROR)
    tree_size = _count(document["tree_size"], MIN_TREE, MAX_TREE)
    root_hash = _hex(document["root_hash"])
    timestamp = _count(document["timestamp"], 0, MAX_TIMESTAMP - 1)
    signature = _hex(document["signature"])
    if signature != sth_signature(tree_size, root_hash, timestamp):
        raise ValueError(ERROR)
    return {
        "tree_size": tree_size,
        "root_hash": root_hash,
        "timestamp": timestamp,
        "signature": signature,
    }


def _reject(stage, reason):
    return {
        "state": "rejected",
        "stage": stage,
        "reason": reason,
        "stages": list(STAGES[: STAGES.index(stage) + 1]),
        "tree_size": 0,
        "root_hash": "",
        "timestamp": 0,
        "snapshot": {},
    }


def run_monitor(report, snapshot=None, policy=DEFAULT_POLICY):
    """Walk sth, leaf, path, root and monitor for one report."""
    if policy not in POLICIES:
        raise ValueError(ERROR)
    if not isinstance(report, dict) or set(report) != {"sth", "batch", "proofs"}:
        raise ValueError(ERROR)
    try:
        head = parse_sth(report["sth"])
    except (ValueError, TypeError):
        return _reject("sth", "tree_head")
    batch = report["batch"]
    try:
        if not isinstance(batch, list):
            raise ValueError(ERROR)
        if len(batch) != head["tree_size"]:
            raise ValueError(ERROR)
        for entry in batch:
            _text(entry, MAX_ENTRY)
    except (ValueError, TypeError):
        return _reject("leaf", "leaf_batch")
    proofs = report["proofs"]
    try:
        if not isinstance(proofs, list) or len(proofs) > MAX_PROOFS:
            raise ValueError(ERROR)
        seen = []
        for item in proofs:
            if not isinstance(item, dict) or set(item) != {"index", "entry", "path"}:
                raise ValueError(ERROR)
            index = _count(item["index"], 0, head["tree_size"] - 1)
            if index in seen:
                raise ValueError(ERROR)
            seen.append(index)
            if _text(item["entry"], MAX_ENTRY) != batch[index]:
                raise ValueError(ERROR)
            if not isinstance(item["path"], list):
                raise ValueError(ERROR)
            if fold_path(item["entry"], index, head["tree_size"], item["path"]) != (
                head["root_hash"]
            ):
                raise ValueError(ERROR)
    except (ValueError, TypeError, IndexError):
        return _reject("path", "inclusion_path")
    try:
        if merkle_root(batch) != head["root_hash"]:
            raise ValueError(ERROR)
    except (ValueError, TypeError):
        return _reject("root", "root_mismatch")
    current_snapshot = {
        "tree_size": head["tree_size"],
        "root_hash": head["root_hash"],
        "timestamp": head["timestamp"],
    }
    if snapshot is None:
        # No prior snapshot: strict policy refuses the first meeting; the
        # relaxed policy accepts and records this tree head as the snapshot.
        if policy == DEFAULT_POLICY:
            return _reject("monitor", "first_seen")
        updated = dict(current_snapshot)
    else:
        try:
            if not isinstance(snapshot, dict) or set(snapshot) != {
                "tree_size",
                "root_hash",
                "timestamp",
            }:
                raise ValueError(ERROR)
            old_size = _count(snapshot["tree_size"], MIN_TREE, MAX_TREE)
            old_root = _hex(snapshot["root_hash"])
            old_time = _count(snapshot["timestamp"], 0, MAX_TIMESTAMP - 1)
            # Size and timestamp must be monotonic non-decreasing.
            if old_size > head["tree_size"]:
                raise ValueError(ERROR)
            if old_time > head["timestamp"]:
                raise ValueError(ERROR)
            # The old root must be the root of the new batch's prefix.
            if merkle_root(batch[:old_size]) != old_root:
                raise ValueError(ERROR)
        except (ValueError, TypeError):
            return _reject("monitor", "append_only")
        updated = dict(current_snapshot)
    return {
        "state": "consistent",
        "stage": "monitor",
        "reason": "",
        "stages": list(STAGES),
        "tree_size": head["tree_size"],
        "root_hash": head["root_hash"],
        "timestamp": head["timestamp"],
        "snapshot": updated,
        "policy": policy,
    }