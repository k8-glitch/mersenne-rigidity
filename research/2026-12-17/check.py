"""Finite checks accompanying the note. No inference about infinitude."""
import cmath
import math

def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))

def factors(n):
    out = []
    q = 2
    while q * q <= n:
        a = 0
        while n % q == 0:
            n //= q
            a += 1
        if a:
            out.append((q, a))
        q += 1
    if n > 1:
        out.append((n, 1))
    return out

def leg(a, q):
    t = pow(a % q, (q-1)//2, q)
    return -1 if t == q-1 else t

def check_fourier(p):
    M = (1 << p) - 1
    # Direct prefix sums, no factorization in the weight calculation.
    ks = (1, 2*p + 1)
    g = [0j, 0j]
    sign = 1
    for n in range(M):
        if n and ((math.gcd(n, M)-1)//2) % 2:
            sign = -sign
        for j, k in enumerate(ks):
            g[j] += sign * cmath.exp(1j*math.pi*k*n/M)
    ratios = [g[j] / (2/(1-cmath.exp(1j*math.pi*k/M))) for j,k in enumerate(ks)]
    value = abs(ratios[0]*ratios[1])**2
    I = int(prime(M))
    bound = (math.pi/2)**4 / (2*p+1)**2
    assert -1e-9 <= value-I <= bound+1e-9
    print(f"p={p}: V={value:.12g}, I={I}, bound={bound:.12g} (floating point)")

def check_correlation(p):
    M = (1 << p) - 1
    fac = factors(M)
    def f(i):
        x = (1 << i) - 1
        L = [leg(x,q) for q,a in fac]
        return math.prod(1+t for t in L)-1-math.prod(t**a for t,(_,a) in zip(L,fac))
    def C(B):
        values = [f(i) for i in B] + [f(p-i) for i in B]
        return sum(values)**2-sum(v*v for v in values)
    n=(p-1)//4
    B1=list(range(1,n+1))
    B2=list(range(n+1,2*n+1))
    vals=[C(B1),C(B2),C(B1+B2)]
    assert (all(v==0 for v in vals) if prime(M)
            else 5*max(map(abs,vals))>=8*n)
    print(f"p={p}: correlations={vals} (exact integers)")

def representation_checks():
    q=179951
    assert prime(q) and (1<<59)-1==q*3203431780337
    assert pow(-3,(q-1)//2,q)==q-1
    for n,u,ps in [(59,7,[1063,74713,7258390081]),(37,1,[223,616318177])]:
        assert len(set(ps))==len(ps) and all(prime(p) and p%3==1 for p in ps)
        assert math.prod(ps)==(1<<n)-u*u
        print(f"n={n}, u={u}: distinct split primes {ps}")
    N=(1<<37)-1
    pairs=[]
    for b in range(1,math.isqrt(N//3)+1,2):
        a=math.isqrt((N-3*b*b)//4)
        if a%2 and 4*a*a+3*b*b==N and math.gcd(a,b)==1:
            pairs.append((a,b))
    assert pairs==[(185341,3357),(142357,137085)]
    print("H_37(1)=2:",pairs)
    print("H_59(1)=0 by the prime-divisor obstruction.")

if __name__ == "__main__":
    for p in [3,5,7,11,13,17,19]:
        check_fourier(p)
    for p in [5,7,11,13,17,19,23,29,31,37,41]:
        check_correlation(p)
    representation_checks()
    print("PASS: finite checks only.")
