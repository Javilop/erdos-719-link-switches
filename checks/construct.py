"""Lift reduced covers on links, or use two light faces per packed row."""
from itertools import combinations
from basics import check_size, check_packing, check_cover, faces, index, key, need
from transfer import reduced_cover


def lift(family, k, core):
    need(0 < len(core) <= k - 2, "core size")
    check_size(family, k)
    link = {x - core for x in family if core <= x}
    need(link, "empty link")
    p, face_set, flips, restarts = reduced_cover(link, k - len(core))
    raised = {t | core for t in p}
    paid = {f | core for f in face_set}
    paid.update(t | (core - {x}) for x in core for t in p)
    check_packing(family, raised)
    neighbors = {x for x in family if core <= x or any(len(x & t) >= k - 1 for t in raised)}
    check_cover(neighbors, paid, k, (k - 1) * len(p))
    return raised, paid, flips, restarts


def eliminate(family, k, cores):
    check_size(family, k)
    active = set(family)
    packing, cover = set(), set()
    for core in cores:
        if not any(core <= row for row in active):
            continue
        p, c, _, _ = lift(active, k, core)
        packing.update(p)
        cover.update(c)
        active = {x for x in active if faces(x).isdisjoint(c)}
    need(not active, "incomplete elimination")
    check_packing(family, packing)
    check_cover(family, cover, k, (k - 1) * len(packing))
    return packing, cover


def two_faces(family, k, packing):
    """The direct argument. A reported augmentation is a certificate
    that the supplied packing was not maximum.
    """
    need(k >= 3, "rank")
    check_size(family, k)
    check_packing(family, packing)
    inc = index(family)
    paid = set()
    for x in packing:
        available = sorted((f for f in faces(x) if len(inc[f]) <= 2), key=key)
        need(len(available) >= 2, "fewer than two light faces")
        paid.update(faces(x) - set(available[:2]))
    rest = {x for x in family if faces(x).isdisjoint(paid)}
    while rest:
        parts = {min(rest, key=key)}
        while True:
            owners = {u for u in packing if any(len(u & t) >= k - 1 for t in parts)}
            more = {t for t in rest - parts if any(len(u & t) >= k - 1 for u in owners)}
            if not more:
                break
            parts.update(more)
        rest.difference_update(parts)
        need(len(parts) <= len(owners) + 1, "incidence count")
        if len(parts) > len(owners):
            match = next(((a, b) for a, b in combinations(sorted(parts, key=key), 2)
                          if len(a & b) == k - 1), None)
            if match is None:
                larger = (packing - owners) | parts
                check_packing(family, larger)
                need(len(larger) > len(packing), "bad augmentation")
                return "grow", larger
            a, b = match
            paid.add(a & b)
            parts.difference_update(match)
        for t in parts:
            paid.add(min(faces(t), key=key))
    check_cover(family, paid, k, (k - 1) * len(packing))
    return "done", paid
