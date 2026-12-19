#!/usr/bin/env python3
"""Independent arithmetic checks and two vector figures. Python standard library."""
from fractions import Fraction as F
from itertools import product
from functools import cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
ROOT = Path(__file__).resolve().parent


def split(a, b):
    return (1-b)/(1-a*b)


def backward(a, b, c, rounds):
    # Keep both proposer roles. Update simultaneously, one offer at a time.
    x = y = F(0)
    values = [x]
    for _ in range(rounds):
        x, y = 1-max(c, b*y), 1-a*x
        values.append(x)
    return values


@cache
def exp_neg(z):
    # Alternating Taylor sums at an argument in [0,1], then interval squaring.
    assert z >= 0
    if z > 1:
        low, high = exp_neg(z/2)
        return low*low, high*high
    term = total = F(1)
    for j in range(1, 26):
        term *= -z/j
        total += term
    return total, total-term


def ratio(u, v, t):
    # x increases in a and decreases in b. Use outward interval endpoints.
    al, ah = exp_neg(u*t)
    bl, bh = exp_neg(v*t)
    p = v/(u+v)
    K = u*p*t
    low, high = split(al, bh)-p, split(ah, bl)-p
    assert 0 < low <= high <= (1-p)*(1-bh) <= (1-p)*(1-bl) <= K
    assert (high-low)/K < F(1, 10**15)
    return low/K, high/K


def decimal(x, digits=5):
    n = round(x*10**digits)
    return f"{n//10**digits}.{n%10**digits:0{digits}d}"


def plot(filename, n, curves, labels, xlabel):
    lines = [r'\begin{tikzpicture}[x='+decimal(F(11,n))+r'cm,y=4.4cm,font=\small\sffamily]',
             r'\foreach \j in {0,0.2,0.4,0.6,0.8,1}{\draw[gridline] (0,\j) node[left,ink]{\j} -- ('+str(n)+r',\j);}']
    for k, label in labels:
        lines.append(r'\node[below,ink] at ('+str(k)+',0) {'+label+'};')
    for style, points in curves:
        coords = ' '.join(f'({j},{decimal(y)})' for j, y in enumerate(points))
        lines.append(r'\draw['+style+r',line width=1.1pt,line join=round] plot coordinates {'+coords+'};')
    lines += [r'\node[below=6mm,ink] at ('+str(n//2)+',0) {'+xlabel+'};',r'\end{tikzpicture}']
    (ROOT/filename).write_text('\n'.join(lines)+'\n')


def verify():
    grid = [F(i,12) for i in range(1,12)]
    count = joint = 0
    for a, b in product(grid, repeat=2):
        x, q = split(a,b), a*b
        assert x == 1-b*split(b,a)
        for c in [F(0), *grid, 1-x]:
            C = 1-c
            y = min(C, x)
            assert y == 1-max(c,b*(1-a*y))
            assert a*a*y <= y and b*(1-y) <= 1-a*y
            values = backward(a,b,c,41)
            for n in range(21):
                even, odd = values[2*n:2*n+2]
                assert even == min(C, (1-q**n)*x)
                assert odd == min(C, x+q**n*(C-x))
                assert (even == C) == (q**n*x <= x-C)
                if c == 0:
                    assert odd-even == q**n and even <= x <= odd
                    for p in [F(1,3), F(1,2), x]:
                        for tol in [F(1,20), abs(odd-p), abs(even-p)]:
                            joint += 1
                            assert (max(abs(even-p), abs(odd-p)) <= tol) == (
                                q**n*x <= tol+x-p and q**n*(1-x) <= tol-x+p)
                count += 1
    print(f"PASS  {count} exact deadline pairs with exit thresholds, including equality")
    print(f"PASS  {joint} joint-tolerance comparisons including endpoint ties")
    points = 0
    for m, n in product(range(1,9), repeat=2):
        p = F(m,m+n)
        for j in range(61):
            z = F(j,60)
            assert (z**m*(1-z)**n < p**m*(1-p)**n) == (z != p)
            points += 1
    print(f"PASS  {points} weighted product tests by integer powers")
    rates = [F(1,4),F(1,2),F(1),F(2),F(4)]
    for u, v, t in product(rates,rates,[F(2)**(-i) for i in range(-1,10)]):
        ratio(u,v,t)
    print("PASS  275 rational enclosures for the continuous-time bound")
    for n in (2,4,8,16,32):
        low, high = ratio(F(2*n),F(1,2*n),F(1))
        assert low > 1-F(1,n) and decimal(low)==decimal(high)
        print(f"PASS  epsilon=1/{n}  normalized premium={decimal(low)}")
    values = backward(F(4,5), F(4,5), F(0), 21)
    rows = []
    for j in (3, 5, 7, 10):
        e, o = values[2*j:2*j+2]
        cols = [decimal(z,4) for z in (e,o,abs(e-F(1,2)),abs(o-F(1,2)))]
        rows.append(' & '.join([str(j),*cols])+r'\\')
    (ROOT/'example.tex').write_text('\n'.join(rows)+'\n')
    a,b,c = F(9,10),F(4,5),F(2,5)
    base = backward(a,b,F(0),25)
    floor = backward(a,b,c,25)
    assert next(n for n in range(13) if floor[2*n] == 1-c) == 6
    plot('deadlines.tex',12,[('tealblue',base[::2]),('rust',base[1::2]),
        ('ink,dashed',floor[::2])],[(k,str(k)) for k in range(0,13,2)],'Completed pairs of offers, $n$')
    curves = []
    for style, u, v in [('tealblue',1,1),('rust',4,1),('ink,dashed',1,4)]:
        coords = []
        for k in range(1,82):
            low, high = ratio(F(u),F(v),F(k,40))
            assert decimal(low) == decimal(high)
            coords.append(low)
        curves.append((style,coords))
    plot('rates.tex',80,curves,[(k,decimal(F(k+1,40),3)) for k in range(0,81,20)],
         r'Interval between offers, $\Delta$')
    print("PASS  two deterministic TikZ figures, first binding pair n=6")


if __name__ == '__main__':
    verify()
