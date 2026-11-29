"""Independently replay all bundled 732 colored-graph realizations, stdlib only."""
from pathlib import Path
from itertools import combinations
import json


def pm(v):
    if not v:
        yield ()
    else:
        for b in v[1:]:
            for tail in pm(tuple(x for x in v[1:] if x != b)):
                yield ((v[0], b), *tail)


def main():
    here = Path(__file__).resolve().parent
    pool = json.loads((here / 'certificates/pool-732-supports.json').read_text())
    records = json.loads((here / 'certificates/pool-732-realizations.json').read_text())
    if len(records) != len(pool) or len(records) != 732:
        raise ValueError('Expected all 732 preserved supports and realizations')
    edges = set(combinations(range(8), 2))
    matchings = tuple(pm(tuple(range(8))))
    for index, (s, rec) in enumerate(zip(pool, records)):
        r = {tuple(e) for e in rec['red']}
        b = {tuple(e) for e in rec['blue']}
        if rec['index'] != index or r & b or not (r | b) <= edges:
            raise ValueError(('Invalid colored graph', index))
        actual = [j for j, m in enumerate(matchings)
                  if set(m) <= r | b and len(set(m) & r) == 2]
        if not actual or actual != s or actual != rec['support']:
            raise ValueError(('Accepted-set mismatch', index))
    print('PASS: all 732 bundled colored graphs have exactly the preserved nonempty accepted sets.')
    print('This verifies realizability, not the impossibility of every 35-order universal family.')


if __name__ == '__main__':
    main()
