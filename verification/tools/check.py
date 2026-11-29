"""Independent bounded final-publication arithmetic checks, no research imports."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json
import time
import argparse

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CAND = ROOT / 'results/DISC-005-U/r15/candidate'

def matchings(v):
    if not v:
        yield ()
    else:
        for b in v[1:]:
            for tail in matchings(tuple(x for x in v[1:] if x != b)):
                yield ((v[0], b), *tail)

def signs(o, ms):
    p = {v: i for i, v in enumerate(o)}
    result = []
    for m in ms:
        word = [v for a,b in m for v in sorted((p[a],p[b]))]
        result.append(1 if sum(word[i]>word[j] for i in range(len(word)) for j in range(i+1,len(word)))%2==0 else -1)
    return result

def rank2(vs):
    b = {}
    for x in vs:
        while x:
            k = x.bit_length()-1
            if k not in b:
                b[k] = x
                break
            x ^= b[k]
    return len(b)

def snf_mod16(a):
    """Smith valuations over Z/16 via least-valuation pivot elimination.

    Every pivot p=2^v*u has odd unit u. Since p has minimum remaining
    valuation, its 2^v divides every remaining entry. Row elimination uses
    f=(entry/2^v)*u^(-1) modulo 16/2^v and is unimodular. The pivot row can
    then be cleared by column operations; these leave the trailing block
    unchanged because the pivot column there is zero. Thus explicitly doing
    only the row stage yields exactly the next Smith trailing block.
    """
    a = [[x % 16 for x in r] for r in a]
    m,n = len(a),len(a[0])
    vals = []
    for k in range(n):
        best = 16
        loc = None
        for i in range(k,m):
            for j in range(k,n):
                z = a[i][j]
                v = (z & -z) if z else 16
                if v < best:
                    best,loc = v,(i,j)
                    if best == 1: break
            if best == 1: break
        if loc is None:
            break
        i,j = loc
        a[k],a[i] = a[i],a[k]
        if j != k:
            for r in a:
                r[k],r[j] = r[j],r[k]
        modulus = 16//best
        inv = pow(a[k][k]//best,-1,modulus)
        pivot = a[k]
        for i in range(k+1,m):
            if a[i][k]:
                f = ((a[i][k]//best)*inv) % modulus
                a[i][k:] = [(x-f*y)%16 for x,y in zip(a[i][k:],pivot[k:])]
        vals.append(best)
    return dict(Counter(vals))

def main():
    global CAND
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate',type=Path,help='Portable package root containing certificates/. Explicit mode checks arithmetic but does not claim a complete frozen manifest check unless --manifest is also supplied.')
    parser.add_argument('--manifest',type=Path,help='Optional complete r15 manifest to verify against --candidate; its pinned SHA256 must match.')
    args=parser.parse_args()
    if args.candidate is not None:
        CAND=args.candidate.resolve()
    t = time.perf_counter()
    manifest = args.manifest or (ROOT / 'results/DISC-005-U/r15/manifest.json' if args.candidate is None else None)
    sha = hashlib.sha256(manifest.read_bytes()).hexdigest() if manifest else None
    actual = {p.relative_to(CAND).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(CAND.rglob('*')) if p.is_file()}
    if manifest:
        if sha != 'aa6677629aa82aea957c0c8e5455c055a630e71ea359b41d7a8f62ad00d1dd19':
            raise ValueError('manifest hash')
        if json.loads(manifest.read_text()) != actual:
            raise ValueError('manifest content')
        print('r15 manifest entries verified',len(actual),flush=True)
    else:
        print('portable arithmetic mode; no complete frozen manifest verification claimed',flush=True)
    pb_count=0
    variant_nonunique=[]
    for m in range(1,33):
        for r in range(2*m+1):
            for b in range(2*m-r+1):
                expected=(1,0) if r==b==m else ((0,1) if r>=m+1 else (0,0))
                sol=[]; var=[]
                for a in (0,1):
                    for w in (0,1):
                        common=r-m*a>=0 and b-m*a>=0 and r-(m+1)*w>=0
                        if common and -(m+1)*r-b+a+(m*m+1)*w>=-(m*m+2*m-1): sol.append((a,w))
                        if common and -2*r-b+a+(m+1)*w>=-(3*m-1): var.append((a,w))
                if sol != [expected]: raise ValueError(('PB',m,r,b,sol))
                if set(x[0] for x in var)!={expected[0]}: raise ValueError(('variant projection',m,r,b,var))
                if m<=2 and len(var)!=1: raise ValueError('small variant uniqueness')
                if len(var)>1 and not variant_nonunique: variant_nonunique=[m,r,b,var]
                pb_count+=1
    print('PB aggregate-count cases',pb_count,'all correct; first nonunique variant',variant_nonunique,flush=True)
    ms=list(matchings(tuple(range(8))))
    orders=[(0,*p) for p in permutations(range(1,8)) if p[0]<p[-1]]
    inc={e:sum(1<<j for j,m in enumerate(ms) if e in m) for e in combinations(range(8),2)}
    dims={}
    for restricted in (False,True):
        es=[e for e in inc if not restricted or e[0]!=0]
        d0=[(1<<105)-1]
        d1=d0+[inc[e] for e in es]
        d2=d1+[inc[e]&inc[f] for e,f in combinations(es,2)]
        d3=d2+[inc[e]&inc[f]&inc[g] for e,f,g in combinations(es,3)]
        dims['Eprime' if restricted else 'all_edges']=[rank2(d) for d in (d0,d1,d2,d3)]
    print('filtration dimensions',dims,flush=True)
    if dims['Eprime'] != [1,21,91,105]: raise ValueError('Eprime filtration')
    matrix=[signs(o,ms) for o in orders]
    diagonal=snf_mod16(matrix)
    print('SNF modulo16',diagonal,flush=True)
    if diagonal!={1:1,2:20,4:70,8:14}: raise ValueError('SNF valuations')
    # Negative control for the modular diagonalizer: the same row repeated
    # has rank1, so it must never reproduce the full 105-pivot claim.
    neg=snf_mod16([matrix[0]]*120)
    if neg!={1:1}: raise ValueError('negative control')
    weighted=[]
    for line in (CAND/'certificates/fam53_position_to_vertex.txt').read_text().splitlines():
        if line.strip() and not line.startswith('#'):
            w,o=line.split()
            weighted.append((int(w),tuple(map(int,o))))
    totals=[sum(w*signs(o,[m])[0] for w,o in weighted) for m in ms]
    if len(weighted)!=53 or min(w for w,o in weighted)!=4070 or (min(totals),max(totals))!=(40,32676):
        raise ValueError('positive certificate')
    print('fam53 exact positive column totals',min(totals),max(totals),flush=True)
    def parse(raw):
        words=raw.split(); rel=words[-3]; rhs=int(words[-2])
        co={words[i+1]:int(words[i]) for i in range(0,len(words)-3,2)}
        return co,rel,rhs
    opb=[parse(l) for l in (CAND/'certificates/fam49.opb').read_text().splitlines()[1:]]
    emap={e:(f'x{2*j+1}',f'x{2*j+2}') for j,e in enumerate(combinations(range(8),2))}
    a_names=[f'x{57+4*j}' for j in range(105)]
    def norm(rec,m,j):
        table={name:label for k,e in enumerate(m) for name,label in zip(emap[e],(f'r{k}',f'b{k}'))}
        table.update({f'x{57+4*j+k}':s for k,s in enumerate('aqzw')})
        co,rel,rhs=rec
        return ({table[v]:c for v,c in co.items()},rel,rhs)
    first=[norm(x,ms[0],0) for x in opb[28:42]]
    for j,m in enumerate(ms):
        block=[norm(x,m,j) for x in opb[28+14*j:28+14*(j+1)]]
        if block!=first: raise ValueError('link block shape')
    for colors in product(range(3),repeat=4):
        rb={f'r{k}':int(c==1) for k,c in enumerate(colors)}|{f'b{k}':int(c==2) for k,c in enumerate(colors)}
        values=set()
        for bits in product(range(2),repeat=4):
            env=rb|dict(zip('aqzw',bits))
            if all(sum(env[v]*c for v,c in co.items())>=rhs for co,rel,rhs in first):
                values.add(bits[0])
        if values!={int(colors.count(1)==colors.count(2)==2)}:raise ValueError('link truth table')
    fam49=json.loads((CAND/'certificates/fam49.json').read_text())
    if len(opb)!=1549 or len(fam49)!=49:raise ValueError('OPB shape')
    for j,e in enumerate(emap):
        if opb[j]!=({emap[e][0]:-1,emap[e][1]:-1},'>=',-1):raise ValueError('disjointness')
    if opb[1498]!=({v:1 for v in a_names},'>=',1) or opb[1499]!=({'x2':-1},'>=',0):raise ValueError('global links')
    for o,rec in zip(fam49,opb[1500:]):
        if rec!=({v:s for v,s in zip(a_names,signs(o,ms))},'=',0):raise ValueError('OPB sign equality')
    print('fam49 all105 local blocks,81 color truth table,49*105 signs and globals verified',flush=True)
    # Under the adjacent-pair isolator proof the integral row-lattice
    # quotient exponent divides8, excluding odd or >=16 factors; hence these
    # local-ring factors determine the entire integer SNF, not only mod16.
    result={'manifest_sha256':sha,'manifest_files_verified':len(actual) if manifest else None,
            'pb_count_pairs_checked_m1_to32':pb_count,'pb_mismatches':0,
            'variant_first_nonunique':variant_nonunique,'filtration_dimensions':dims,
            'smith_mod16_diagonal':diagonal,'smith_repeated_row_negative_control':neg,
            'fam53_positive_column_range':[min(totals),max(totals)],
            'fam49_exact_blocks_checked':105,'fam49_local_colorings_checked':81,
            'fam49_equality_signs_checked':49*105,
            'seconds':round(time.perf_counter()-t,3)}
    (HERE/'checks.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)

if __name__=='__main__':main()
