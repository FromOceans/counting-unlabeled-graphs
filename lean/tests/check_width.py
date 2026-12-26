"""Exhaust the smooth-partition witnesses and check projected cut coordinates."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, gcd, prod
from check_bulk import prime_word
from check_decoder import partitions, weight

word = lru_cache(None)(prime_word)


def largest(i):
    return word(i)[0] if i > 1 else 1


def smooth(i,p):
    return prod(q for q in word(i) if q < p)


def projected(cycles,p,j):
    assert largest(j) <= p
    total = 0
    for x in cycles:
        a = largest(x)
        assert a >= p
        t = x//a
        u = smooth(t,p)
        if largest(j) < p:
            total += gcd(u,j)
            continue
        v = j//p
        total += gcd(u,v)
        if a == p:
            total += (p-1)*gcd(t,v)
        if t%p == 0:
            w = prod(q for q in word(t//p) if q <= p)
            assert p*p*w <= x
            total += gcd(p*w, v if a == p else j)-gcd(u,v)
    return total


def partitions_dp(n,p):
    table = [1]+[0]*n
    for i in range(1,n+1):
        if largest(i) < p:
            for j in range(i,n+1):
                table[j] += table[j-i]
    return table


def full_rank(rows,cols,n=None,entry=weight):
    # Nonsingularity mod a prime certifies it over the rationals.
    mod = 1000000007
    a = [[entry(row+col)%mod if n is None or sum(row)+sum(col) == n else 0
          for col in cols] for row in rows]
    for i in range(len(a)):
        b = next(j for j in range(i,len(a)) if a[j][i])
        a[b],a[i] = a[i],a[b]
        inv = pow(a[i][i],-1,mod)
        for j in range(i+1,len(a)):
            v = a[j][i]*inv%mod
            for k in range(i,len(a)):
                a[j][k] = (a[j][k]-v*a[i][k])%mod


@lru_cache(None)
def paired_block(a,b,parts):
    # The two orientations exercise padding on either side of the cut.
    n = (a+b)*sum(parts)
    rows,cols = [],[]
    for mask in range(1<<len(parts)):
        s = [t for i,t in enumerate(parts) if mask>>i&1]
        rows.append(tuple(a*t for t in s))
        cols.append(tuple(b*t for t in s)+(1,)*(n-(a+b)*sum(s)))
    full_rank(rows,cols,n)
    return len(rows)


def grid_cuts(axes):
    grid = list(product(*axes))
    assert len(set(map(prod,grid))) == len(grid)
    cuts = checks = largest_minor = 0
    for mask in range(1,(1<<len(grid))-1):
        red = {x for i,x in enumerate(grid) if mask>>i&1}
        blue = set(grid)-red
        total = 0
        for i,axis in enumerate(axes):
            for a,b in product(axis,repeat=2):
                parts = tuple(sorted(prod(x)//a for x in red if x[i] == a and
                                     x[:i]+(b,)+x[i+1:] in blue))
                if parts:
                    assert all(gcd(a*t,b*u)==gcd(t,u) for t in parts for u in parts)
                    for left,right in ((a,b),(b,a)):
                        largest_minor = max(largest_minor,paired_block(left,right,parts))
                        checks += 1
                    total += len(parts)*len(grid)//len(axis)
        assert len(red)*len(blue) <= total
        cuts += 1
    return cuts,checks,largest_minor



def check_variable_pairs():
    """Exercise a nontrivial weight block with unequal prime multipliers."""
    parts = (1,5,7,11)
    A = (13,19,37,31)
    B = (17,23,29,41)
    left = tuple(a*t for a,t in zip(A,parts))
    right = tuple(b*t for b,t in zip(B,parts))
    assert left[0]+left[3]==left[1]+left[2]
    assert all(gcd(x,y)==gcd(t,u) for x,t in zip(left,parts) for y,u in zip(right,parts))
    mod = 1000000007
    base = 8*len(parts)*max(left+right)
    fact = [1]
    for i in range(1,base+6):
        fact.append(fact[-1]*i%mod)

    def entry(cycles):
        counts = Counter(cycles)
        orbits = 0
        center = 1
        for i,r in counts.items():
            orbits += r*(i//2)+comb(r,2)*i
            orbits += sum(gcd(i,j)*r*s for j,s in counts.items() if j<i)
            center = center*pow(i,r,mod)*fact[r]%mod
        return fact[sum(cycles)]*pow(2,orbits,mod)*pow(center,-1,mod)%mod

    checks = 0
    for n in range(base,base+6):
        for i,j,r in ((1,2,(n+1)//2),(1,3,n-2*(n//4)),(2,3,(n+2)//3)):
            for X,Y in ((left,right),(right,left)):
                rows,cols = [],[]
                for mask in range(1<<len(parts)):
                    row = tuple(x for k,x in enumerate(X) if mask>>k&1)
                    col = tuple(y for k,y in enumerate(Y) if mask>>k&1)
                    b,rem = divmod(n-sum(row)-sum(col)-i*r,j-i)
                    assert not rem and 0<=b<=r
                    rows.append(row)
                    cols.append(col+(i,)*(r-b)+(j,)*b)
                full_rank(rows,cols,n,entry)
                checks += 1
    return checks


def check_paths(k,top,total):
    """Exhaust the two sign orders at fixed bin sum, including half steps."""
    states = [x for x in product(range(top+1),repeat=k) if sum(x)==total]
    paths = steps = 0
    records = {}
    for x,y in product(states,repeat=2):
        pos = [i for i in range(k) if y[i]>x[i]]
        neg = [i for i in range(k) if y[i]<x[i]]
        for plus,minus in product(permutations(pos),permutations(neg)):
            z = list(x)
            paths += 1
            for mid in range(1+2*sum(y[i]-x[i] for i in pos)):
                if mid:
                    todo = minus if mid%2 else plus
                    i = next(i for i in todo if z[i]!=y[i])
                    z[i] += -1 if mid%2 else 1
                steps += 1
                assert sum(z)==total-mid%2
                v = tuple(l+r-t for l,r,t in zip(x,y,z))
                active = tuple((i,x[i]) for i in range(k) if z[i]!=x[i] and z[i]!=y[i])
                assert len(active)<=2 and min(v)>=0 and max(v)<=top
                a = sum(z[i]==y[i] for i in plus)
                b = sum(z[i]==y[i] for i in minus)
                c = sum(z[i]==x[i] for i in plus)
                d = sum(z[i]==x[i] for i in minus)
                key = (tuple(z),v,active,a,b,c,d)
                records.setdefault(key,set()).add(x)
    peak = 0
    for (*_,a,b,c,d),xs in records.items():
        p,q = a+c,b+d
        choices = comb(a+d,a)*comb(b+c,b)
        prefix = comb(p,a)*comb(q,b)
        assert len(xs)<=choices
        assert choices*factorial(p)*factorial(q)==prefix*factorial(a+d)*factorial(b+c)
        r = max(abs(a-b),abs(c-d))
        width = min(a+d,b+c)+1
        fee = (r*r+width-1)//width
        assert choices<=prefix*4**fee
        peak = max(peak,len(xs))
    return len(states),paths,steps,len(records),peak


def check_distortion():
    # Include comparable residuals (47 divides 235) and equal-weight
    # subsets of different cardinalities and different gcd profiles.
    parts = (47,53,59,61,73,173,235)
    m = len(parts)
    assert min(sum(gcd(i,t)==1 for i in range(t)) for t in parts) >= 6*m+1
    subsets = [tuple(t for i,t in enumerate(parts) if mask>>i&1)
               for mask in range(1<<m)]
    def gram(x,y):
        return sum(gcd(t,u) for t in x for u in y)
    diag = {x:gram(x,x) for x in subsets}
    shift = max(diag.values())
    active = 0
    for y in subsets:
        total = 0
        for x in subsets:
            if x == y:
                continue
            v = gram(x,y)
            assert diag[x]+diag[y]-2*v >= 6*m+1
            if sum(x) == sum(y):
                active += 1
                # Divide out row and column factors. Scale diagonal down
                # and every off-diagonal up. Clear all denominators.
                total += 1 << (v + 2*m + diag[y]//2 + shift - diag[x]//2)
        assert total < 1 << (diag[y] + shift)
    assert active and any(len(x)!=len(y) and sum(x)==sum(y) for x in subsets for y in subsets)
    return len(subsets),active


def parity_code():
    # Include proper multiples in the residual alphabet. Work directly
    # with divisibility bits and compare to the gcd quadratic form.
    t = (67,71,73,79,83,89,97,101,335,497)
    m,r = len(t),2
    assert min(sum(gcd(i,j)==1 for i in range(j)) for j in t) >= 6*m+1
    cube = {}
    for bits in product(range(2),repeat=m):
        x = [a for a,b in zip(t,bits) if b]
        key = sum((sum(a%b==0 for a in x)%2)<<j for j,b in enumerate(t))
        assert key not in cube
        cube[key] = x
    assert len(cube)==2**m
    code = []
    for key in range(2**m):
        if all(bin(key^y).count("1")>r for y in code):
            code.append(key)
    assert len(code)>=2**r
    def g(x,y):
        return sum(gcd(i,j) for i in x for j in y)
    for i,j in product(code,repeat=2):
        if i==j:
            continue
        x,y = cube[i],cube[j]
        gap = g(x,x)+g(y,y)-2*g(x,y)
        assert gap >= (6*m+1)*bin(i^j).count("1") >= 2*r+4*m*r+1
    return len(cube),len(code)


def test_products(top):
    checks = terms = 0
    for n in range(1,top+1):
        axis = range(1,n+1)
        phi = {d:sum(gcd(i,d)==1 for i in range(1,d+1)) for d in axis}

        def vectors(d,cap):
            if d>n:
                yield ()
                return
            for z in range(cap//phi[d]+1):
                for tail in vectors(d+1,cap-phi[d]*z):
                    yield (z,)+tail

        for q in range(1,n+1):
            table = []
            for z in vectors(1,n//q):
                cost = sum(phi[d]*(q*z[d-1])**2 for d in axis)//2
                slopes = [sum(phi[d]*q*z[d-1] for d in axis if i%d==0) for i in axis]
                table.append((cost,slopes))
            terms += len(table)
            shift = max(c for c,_ in table)
            error = max(n*q//2,(len(table)-1).bit_length()+(n+1)//2)
            for cycles in partitions(n):
                checks += 1
                central = prod(i**r*factorial(r) for i,r in Counter(cycles).items())
                exact = (weight(cycles)*central//factorial(n))<<shift
                estimate = sum(1<<(shift-c+sum(s[i-1] for i in cycles)) for c,s in table)
                assert exact <= estimate<<error
                assert estimate <= exact<<error
    return checks,terms


@lru_cache(None)
def precision_tree(limit):
    def build(items,g,depth):
        if len(items)==1:
            return items[0],1
        groups = {}
        for i in items:
            p = word(i)[depth] if depth<len(word(i)) else 1
            groups.setdefault(p,[]).append(i)

        def split(keys):
            if len(keys)==1:
                p = keys[0]
                return build(groups[p],g*p,depth+1)
            j = len(keys)//2
            left,h = split(keys[:j])
            right,k = split(keys[j:])
            return (g,keys[j-1],left,right),1+max(h,k)
        return split(sorted(groups,reverse=True))
    return build(list(range(1,limit+1)),1,0)


@lru_cache(None)
def totient(d):
    return sum(gcd(i,d)==1 for i in range(1,d+1))


def check_precision(counts,u):
    # Use integer arithmetic even when n is much larger than u.
    n = sum(i*c for i,c in counts.items())
    limit = min(n,2*u)
    root,height = precision_tree(limit)
    unit = max(1,n//(2*u))
    Q = 32*height*u
    rounded = 0

    def visit(node,ancestors):
        nonlocal rounded
        if isinstance(node,int):
            m = counts.get(node,0)
            B = ((node*m+unit-1)//unit)*unit
            raw = []
            for g,p,alpha in ancestors:
                assert node%g==0
                raw.append({d:m for d in range(1,node//g+1)
                            if (node//g)%d==0 and largest(d)<p and m})
            estimate = 0
        else:
            g,p,x,y = node
            b,l,t = visit(x,ancestors+[(g,p,1)])
            c,r,v = visit(y,ancestors+[(g,p,p)])
            B = b+c
            estimate = t+v+g*sum(totient(d)*z*r[-1].get(d,0) for d,z in l[-1].items())
            raw = [dict(Counter(a)+Counter(b)) for a,b in zip(l[:-1],r[:-1])]
        assert B<=2*n and B//unit<=8*u
        for row,(g,p,alpha) in zip(raw,ancestors):
            step = max(1,alpha*B//Q)
            for d,value in row.items():
                row[d] = value//step*step
                rounded += int(row[d]!=value)
            assert sum(g*p*totient(d)*(z//step) for d,z in row.items())<=2*Q
        return B,raw,estimate

    _,_,estimate = visit(root,[])
    exact = sum(gcd(i,j)*v*w for i,v in counts.items() for j,w in counts.items() if i<j)
    kept = sum(gcd(i,j)*v*w for i,v in counts.items() for j,w in counts.items()
               if i<j<=limit)
    assert 0<=8*u*(kept-estimate)<=n*n
    assert 0<=4*u*(exact-kept)<=n*n
    assert 0<=exact-estimate<=n*n//u
    return rounded,kept-estimate,exact-kept


def test_precision():
    from random import Random
    rng = Random(271828)
    checks = active = dropped = changes = 0
    for n in range(1,11):
        for cycles in partitions(n):
            for u in range(1,n+1):
                k,a,b = check_precision(Counter(cycles),u)
                checks += 1
                changes += k
                active += int(a>0)
                dropped += int(b>0)
    for u in (2,5,13,32,63,100):
        for _ in range(40):
            counts = {i:rng.randrange(10**rng.randrange(1,10)) for i in range(1,3*u+1)}
            counts[1] += 1000
            k,a,b = check_precision(counts,u)
            changes += k
            checks += 1
            active += int(a>0)
            dropped += int(b>0)
    assert changes and active and dropped
    return checks,changes,active,dropped


def test_power_cost():
    """Recover all rows independently by exact rational Vandermonde elimination."""
    from fractions import Fraction as Q
    cases = 0
    for n in range(3,15):
        nodes = [0,*range(1,n-1),-sum(range(1,n-1))]
        degrees = [0,*range(2,n+1)]
        rows = [[Q(x**s) for x in nodes]+[Q(k+s==n) for k in range(n+1)]
                for s in degrees]
        for i in range(n):
            j = next(j for j in range(i,n) if rows[j][i])
            rows[i],rows[j] = rows[j],rows[i]
            rows[i] = [t/rows[i][i] for t in rows[i]]
            for j in range(n):
                if i != j:
                    rows[j] = [a-rows[j][i]*b for a,b in zip(rows[j],rows[i])]
        weights = [row[n:] for row in rows]
        # A superset of the surviving weights suffices for the uniform test.
        limit = sum(n//i*i for i in range(2,n+1))
        for k in range(n+1):
            for s in [0,*range(2,limit+1)]:
                y = sum(w[k]*x**s for w,x in zip(weights,nodes))
                if k+s <= n+1:
                    assert y == int(k+s==n)
                if k == 0 and s == n+2:
                    assert 2*y == sum(x*x for x in nodes)
                cases += 1
        # The first nonzero leakage and the empty-input mass scale exactly.
        def probe(q):
            coeff = [w[0]*q**n for w in weights]
            mass = sum(map(abs,coeff))
            leak = sum(c*Q(x,q)**(n+2) for c,x in zip(coeff,nodes))
            assert sum(coeff)==0 and leak>0 and mass>0
            return mass,leak
        b,e = probe(10**6)
        c,f = probe(2*10**6)
        assert c == 2**n*b and e == 4*f
    return cases


def check(n):
    blocks = rows = pairs = 0
    for p in range(5,n+1):
        if largest(p) != p:
            continue
        t = partitions_dp(n//p,p)
        keys = set()
        for b in range(n//(p+1)+1):
            parts = [s for s in partitions(b) if all(largest(x)<p for x in s)]
            assert len(parts) == t[b]
            r = [tuple(p*x for x in s) for s in parts]
            c = [s+(1,)*(n-(p+1)*b) for s in parts]
            full_rank(r,c)
            for row in r:
                rem = n-sum(row)
                keys.add((rem,tuple(sum(gcd(x,j) for x in row)
                                    for j in range(1,rem+1) if largest(j)<p)))
            blocks += 1
        assert len(keys) == sum(t[:n//(p+1)+1])
        rows += len(keys)
    # Check each cycle independently. Contributions add across histories.
    for p in range(2,n+1):
        if largest(p) == p:
            for i in range(5,n+1):
                if largest(i) < p:
                    continue
                for j in range(5,n+1):
                    if largest(j)<=p and word(j)<word(i):
                        assert projected([i],p,j) == gcd(i,j)
                        pairs += 1
    return blocks,rows,pairs


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,nargs="?",default=60)
    args = parser.parse_args()
    if args.n < 5:
        parser.error("Choose n at least five")
    totals = [0,0,0]
    for n in range(5,args.n+1):
        for k,x in enumerate(check(n)):
            totals[k] += x
    print("Through order",args.n,"verified blocks, distinct rows, coordinate tests:",*totals)
    for axes in (((2,3),(5,7,11,13)),((2,3),(5,7),(11,13))):
        print("Grid cuts, oriented minors and largest dimension:",*grid_cuts(axes))
    print("States, paths, time slices, records, peak preimages:",*check_paths(5,2,5))
    print("Variable multiplier minors with short padding:",check_variable_pairs())
    print("Distorted minor dimension and nonzero off-diagonals:",*check_distortion())
    print("Parity words and separated subfamily:",*parity_code())
    print("Partitions with step sizes and tangent terms:",*test_products(10))
    print("Tree cases, changed coordinates, rounding losses, truncation losses:",*test_precision())
    print("Centered power moments and scaling checks:",test_power_cost())
