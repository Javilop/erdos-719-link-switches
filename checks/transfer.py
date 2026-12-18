"""Find distinct partners by alternating paths, then change representatives."""
from collections import deque
from basics import check_size, check_packing, check_cover, faces, index, key, need


def markers(inc, packing):
    left = {}
    assigned = {}
    for x in sorted(packing, key=key):
        labels = sorted(faces(x), key=key)
        private = next((f for f in labels if len(inc[f]) == 1), None)
        if private is not None:
            assigned[x] = private
        else:
            left[x] = [next(iter(inc[f] - {x})) for f in labels if len(inc[f]) == 2]
    owner = {}
    for size, root in enumerate(left, start=1):
        via = {}
        previous = {root: None}
        todo = deque([root])
        while todo:
            u = todo.popleft()
            for v in left[u]:
                if v in via:
                    continue
                via[v] = u
                if v not in owner:
                    while v is not None:
                        owner[v] = via[v]
                        v = previous[via[v]]
                    todo.clear()
                    break
                if owner[v] not in previous:
                    previous[owner[v]] = v
                    todo.append(owner[v])
        need(len(owner) == size,
             "Hall obstruction")
    for v, u in owner.items():
        assigned[u] = v & u
    return assigned


def validate(inc, packing, marks):
    need(marks.keys() == packing, "wrong marker domain")
    used = set()
    for u, f in marks.items():
        need(f in faces(u), "not a face of the row")
        need(len(inc[f]) <= 2, "too many options")
        need(used.isdisjoint(inc[f]), "overlapping options")
        used.update(inc[f])


def phase(family, k, packing, marks, inc):
    """Return kind, new or exempted packing, current cover, number of switches."""
    check_packing(family, packing)
    validate(inc, packing, marks)
    q = {x: x for x in packing}
    for count in range(len(packing) + 1):
        chosen = set(q.values())
        need(len(chosen) == len(packing), "repeated row")
        check_packing(family, chosen)
        cover = set()
        for u, v in q.items():
            need(v in inc[marks[u]], "representative outside its options")
            cover.update(faces(v) - {marks[u]})
        rest = sorted((t for t in family - packing if faces(t).isdisjoint(cover)), key=key)
        if not rest:
            check_cover(family - packing, cover, k, (k - 1) * len(packing))
            return "done", set(packing), cover, count
        t = rest[0]
        owners = [u for u in q if len(t & q[u]) >= k - 1]
        if not owners:
            check_packing(family, chosen | {t})
            return "grow", chosen | {t}, None, count
        need(len(owners) == 1, "ambiguous switch")
        u, = owners
        need(u == q[u] and t in inc[marks[u]], "invalid switch")
        q[u] = t
    raise AssertionError("exceeded the switch bound")


def reduced_cover(family, k):
    check_size(family, k)
    inc = index(family)
    p = set()
    changes = 0
    restarts = 0
    while True:
        action, q, cover, n = phase(family, k, p, markers(inc, p), inc)
        changes += n
        if action == "done":
            need(not family or p, "empty packing")
            need(changes <= len(p) * (len(p) + 1) // 2, "switch count")
            return p, cover, changes, restarts
        need(len(q) == len(p) + 1, "packing did not grow")
        restarts += int(n > 0)
        p = q
