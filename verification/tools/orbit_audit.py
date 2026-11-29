"""Bounded audit: count distinct S8 orbits among the 732 preserved supports.
Matching enumeration identical to verify_pool.py (recursive, first vertex paired)."""
import json, sys, time, hashlib
from itertools import permutations
import numpy as np
from math import factorial
pool_path = sys.argv[1]
def pm(v):
    if not v: yield (); return
    for b in v[1:]:
        for t in pm(tuple(x for x in v[1:] if x != b)):
            yield ((v[0], b),) + t
M = list(pm(tuple(range(8))))
idx = {frozenset(frozenset(e) for e in m): i for i, m in enumerate(M)}
assert len(M) == 105
t0 = time.time()
perms = list(permutations(range(8)))
P = np.empty((len(perms), 105), dtype=np.int16)
for r, p in enumerate(perms):
    for i, m in enumerate(M):
        P[r, i] = idx[frozenset(frozenset((p[a], p[b])) for a, b in m)]
pool = json.load(open(pool_path))
canon = []; orbit_sizes = []
for s in pool:
    img = np.sort(P[:, np.array(s)], axis=1)
    u = np.unique(img, axis=0)
    orbit_sizes.append(len(u))
    canon.append(tuple(int(x) for x in u[0]))
distinct = {}
for i, c in enumerate(canon): distinct.setdefault(c, []).append(i)
reps = [v[0] for v in distinct.values()]
res = {
  'pool_sha256': hashlib.sha256(open(pool_path,'rb').read()).hexdigest(),
  'supports': len(pool),
  'distinct_supports_as_sets': len({tuple(sorted(s)) for s in pool}),
  'distinct_S8_orbits': len(distinct),
  'sum_orbit_sizes_all_732': sum(orbit_sizes),
  'labelled_supports_in_union_of_distinct_orbits': sum(orbit_sizes[i] for i in reps),
  'max_class_multiplicity': max(len(v) for v in distinct.values()),
  'seconds': round(time.time() - t0, 2),
}
print(json.dumps(res, indent=2))
