# m3certificate.sage -- the program of the paper "Lifting modulo 4 and the Hankel determinants of Mahler products" (G.-N. Han).
# Standalone SageMath script.  Exact arithmetic only (Q(x), F_2(x), F_2(y), the algebra K, integers modulo 4 and 64).
#
#   sage m3certificate.sage              Theorem 1.3: the 30 polynomials of Table 1 and the equations of Table 2   (about 15 s)
#   sage m3certificate.sage stern        Proposition 10.4: the class of 1 + x + x^2 modulo 4                      (a few seconds)
#   sage m3certificate.sage example      Section 9: the intermediate results of the hand computation for 1 - x^2 - 2x^3
#   sage m3certificate.sage classify     Theorem 1.4: the 256 classes modulo 4 of degree <= 6                     (about 5 min)
#   PART=i/n sage m3certificate.sage [classify]    only the polynomials number i, i+n, i+2n, ... (to run n parts in parallel)
#
# Notation of the paper.  rho is given by its list of coefficients, rho(0) = 1, r = rho mod 2 of degree <= 2, h = 1 if deg r <= 1,
# h = 2 if deg r = 2.  G = prod_k rho(x^(2^k)); the grafted series Phi (Lemma 4.1) satisfies A0 + A1 Phi + A2 Phi(x^2) + 2 A3 Phi Phi(x^2) = 0
# (Lemma 4.2, computed by mahler()), and Phibar solves x^(2h) F^2 + r F + C = 0 with C = A0 mod 2.  The law is
#   nu_2(H_n(G)) = n - h + [n - h is a gap]   (n >= h).
# The H-fraction of Phibar is computed from finitely many coefficients and its period is GUESSED (find_H); the guess is then PROVED:
# certify() checks that the periodic H-fraction satisfies the equation of Phibar (this is equivalent to the relations of Lemma 5.1(a)),
# and the mode for Table 1 also checks the three relations of Lemma 5.1(a) themselves.
# certify() computes, for every gap class c: m_c, nu_c of (7.7), the relation (7.8) defining Pi_c, the injectivity test of Lemma 7.3,
# and Theta_c(rho) of (7.9); in the algebra K = F_2(y)[X]/(V), V = (1+y)^2 X^T' + y a_1(X), with Gammabar replaced by its value
# (theta(xi) + Q_p(xi)) / (xi^(2h) Q_{p-1}(xi)), theta(xi) = xi^T / y^m (Proposition 6.1).
# certificate() is the second criterion (Theorem 1.2): the finite automaton of Section 8 and the numbers D_j, j < 2^k0, computed modulo 4.
import os, sys, itertools

# ================================================================ the H-fraction of a power series over a field (Han, Adv. Math. 2016)
def h_fraction(F, deg, delta=2):
    """the H-fraction data (v_j, k_j, U_{j+1}) of the power series F, as far as the precision `deg` allows."""
    ring = F.parent(); q = ring.gen()
    Gi, Gj = ring(1), F
    vkU = []
    di = Gi.valuation(); ci = Gi.add_bigoh(di + 1)[di]
    while True:
        dj = Gj.valuation(); cj = Gj.add_bigoh(dj + 1)[dj]
        k, v = dj - di, cj / ci
        c = v * q ** k
        gi = Gi.add_bigoh(dj + delta); gj = Gj.add_bigoh(k + dj + delta)
        U = (c * gi / gj).truncate()
        Gk = (U * Gj - Gi * c) / (q ** (k + delta))
        deg = deg - 2 * k - delta
        if deg < 0: break
        vkU.append((v, k, U))
        if deg == 0 or Gk.is_zero(): break
        di, ci, Gi, Gj = dj, cj, Gj, Gk
    return vkU

# ================================================================ rings
F2 = GF(2)
Px = PolynomialRing(F2, 'x'); x = Px.gen(); Fx = Px.fraction_field()
Py = PolynomialRing(F2, 'y'); y = Py.gen(); Fy = Py.fraction_field()
PX = PolynomialRing(Fy, 'X'); X = PX.gen()
PQ = PolynomialRing(QQ, 't'); t = PQ.gen(); FQ = PQ.fraction_field()          # t plays the role of x over Q
ZX = PolynomialRing(ZZ, 'x')


def red2(f):
    """reduction modulo 2 of f in Q(t), integral for the Gauss valuation."""
    f = FQ(f)
    if f == 0: return Fx(0)
    N, D = f.numerator(), f.denominator()
    vN, vD = min(c.valuation(2) for c in N if c), min(c.valuation(2) for c in D if c)
    assert vN >= vD, "not 2-integral"
    N, D = N / QQ(2) ** vD, D / QQ(2) ** vD
    return Fx(Px([F2(c) for c in N])) / Fx(Px([F2(c) for c in D]))


# ================================================================ Lemmas 4.1, 4.2: the Mahler equation of the grafted series
def mahler(rho):
    """h, r and (A0, A1, A2, A3) of Lemma 4.2, formulas (4.3) and (4.4)."""
    rh = PQ(rho)
    r = Px([F2(c) for c in rho])
    assert rh[0] == 1 and r.degree() <= 2
    c1 = rh[1]
    B = PQ((1 - c1 * t ** 2 - rh * (1 - c1 * t)) / t ** 2)
    if r.degree() <= 1:
        return 1, r, (B / 2, rh, -t ** 2, PQ(0))
    g = PowerSeriesRing(QQ, 's', default_prec=4); s = g.gen()
    Gi = ~(g(list(rh)[:4]).add_bigoh(4) * (1 + c1 * s ** 2).add_bigoh(4))       # 1/G modulo x^4
    f0, f1 = -Gi[2], -Gi[3]                                                    # 1/G = 1 - c1 x - x^2 f
    u = -f1 / f0                                                               # f0/f = 1 + u x - 2 x^2 Phi
    l, l2 = 1 + u * t, 1 + u * t ** 2
    A2 = t ** 2 * (rh * f0 + B * l)
    A0 = PQ((t ** 2 * f0 * l - l2 * (rh * f0 + B * l)) / (2 * t ** 2))
    return 2, r, (A0, l2 * B - t ** 2 * f0, A2, -t ** 4 * B)


def phibar(h, r, C, N):
    """the first N coefficients of the solution of x^(2h) F^2 + r F + C = 0 over F_2."""
    f = []
    for n in range(N):
        v = C[n]
        if n >= 2 * h and (n - 2 * h) % 2 == 0: v += f[(n - 2 * h) // 2]
        for i in (1, 2):
            if n >= i: v += r[i] * f[n - i]
        f.append(F2(v))
    return f


# ================================================================ Section 5: the periodic H-fraction and its lift Gamma
class HF:
    def __init__(self, data, p):
        self.p = p
        self.k = k = [data[j][0] for j in range(p)]
        self.U = [PQ([ZZ(c) for c in data[j][1]]) for j in range(p)]                  # the lift: coefficients 0 and 1, v_0 = 1, v_j = -1
        self.e = [k[j - 1] + k[j] + 2 for j in range(p)]
        self.T = sum(k) + p
        self.s = [sum(k[:j]) + j for j in range(p + 1)]
        self.gaps = [c for c in range(p) if k[c] >= 1]                                 # the gap classes
        self.kp = k[p - 1] + 2
        Q, P = {-1: PQ(0), 0: PQ(1)}, {0: PQ(0), 1: t ** k[0]}
        for j in range(2 * p):
            Q[j + 1] = self.U[j % p] * Q[j] + t ** self.e[j % p] * Q[j - 1]
            if j >= 1: P[j + 1] = self.U[j % p] * P[j] + t ** self.e[j % p] * P[j - 1]
        Pm = P[p - 1]
        self.q = (-P[p], Q[p] - t ** self.kp * Pm, t ** self.kp * Q[p - 1])           # q2 Gamma^2 + q1 Gamma + q0 = 0  (5.2)
        b = lambda A: Px([F2(c) for c in A])
        self.Q = {j: b(Q[j]) for j in Q}
        self.P = {j: b(P[j]) for j in P}
        self.qb = tuple(b(A) for A in self.q)
        self.a = self.qb[1]
        assert self.a == b(Q[p] + t ** self.kp * Pm) and self.a[0] == 1
        E = 0
        while all(i % 2 ** (E + 1) == 0 for i in self.a.exponents()) and self.T % 2 ** (E + 1) == 0: E += 1
        self.E, self.m = E, 2 ** E
        self.T1 = self.T // self.m                                                     # T'
        self.a1 = Px({i // self.m: 1 for i in self.a.exponents()})


def find_H(h, r, C, N=600):
    """GUESS of the periodic H-fraction of Phibar (proved afterwards in certify())."""
    R2 = PowerSeriesRing(F2, 'q', default_prec=N)
    data = [(ZZ(k), list(U.padded_list(k + 2))) for (v, k, U) in h_fraction(R2(phibar(h, r, C, N), prec=N), N)]
    n = len(data)
    for p in range(1, n // 3 + 1):
        if all(data[j] == data[j + p] for j in range(n - p)): return HF(data, p)
    return None


# ================================================================ L = F_2(x) + F_2(x) Gammabar; an element u + v Gammabar is the pair (u, v)
class Lfield:
    def __init__(self, H):
        self.c0 = Fx(H.qb[0]) / H.qb[2]                      # Gammabar^2 = c0 + c1 Gammabar
        self.c1 = Fx(H.qb[1]) / H.qb[2]

    def half(self, u, b):
        """u^[b], by (7.4)."""
        return (half(u[0] + u[1] * self.c0 / self.c1, b), half(u[1] / self.c1, b))


def half(f, b):
    """f^[b] for f in F_2(x):  f = (f^[0])^2 + x (f^[1])^2."""
    f = Fx(f); D = f.denominator(); g = f.numerator() * D
    return Fx(Px({(i - b) // 2: 1 for i in g.exponents() if i % 2 == b})) / D


def add(u, v):
    return (u[0] + v[0], u[1] + v[1])


# ================================================================ Lemma 7.1: S in  r Deltabar + x^(2h) Deltabar^2 = S
def rhs(H, L, A):
    q0, q1, q2 = [FQ(c) for c in H.q]
    red = lambda pol: _reduce(pol, q0, q1, q2)               # polynomial in Gamma -> pair over Q(t), with (5.2)
    sq = lambda f: PQ(f)(t ** 2)
    A0, A1, A2, A3 = A
    first = red([A0, A1, A2])                                # (A0 + A1 Gamma + A2 Gamma^2)/2
    S = (red2(first[0] / 2), red2(first[1] / 2))
    fro = red([sq(H.q[0]), 0, sq(H.q[1]), 0, sq(H.q[2])])    # a^2 Omegabar = (q0(x^2) + q1(x^2) Gamma^2 + q2(x^2) Gamma^4)/2   (7.1)
    Om = tuple(red2(c / 2) / Fx(H.a) ** 2 for c in fro)
    A2b = red2(A2)
    S = add(S, (A2b * Om[0], A2b * Om[1]))
    cub = red([0, 0, 0, A3])                                 # A3 Gammabar^3
    return add(S, (red2(cub[0]), red2(cub[1])))


def _reduce(pol, q0, q1, q2):
    pol = [FQ(c) for c in pol]
    while len(pol) > 2:
        c = pol.pop(); pol[-1] -= c * q1 / q2; pol[-2] -= c * q0 / q2
    return tuple(pol + [FQ(0)] * (2 - len(pol)))


# ================================================================ Lemma 7.3: injectivity test for Pi_c(w) = sum alpha_k w^(2^k)
def injective(al):
    v = [None if c == 0 else c.numerator().valuation() - c.denominator().valuation() for c in al]
    idx = [k for k in range(len(v)) if v[k] is not None]
    for k in idx:
        for l in idx:
            if k < l and (v[k] - v[l]) % (2 ** l - 2 ** k) == 0:
                d = (v[k] - v[l]) // (2 ** l - 2 ** k)
                if d >= 0:
                    vals = [v[i] + 2 ** i * d for i in idx]
                    if vals.count(min(vals)) > 1: return False
    return True


# ================================================================ Theorem 1.1: Theta_c(rho)
def certify(rho, H=None, relation=True):
    """None if no period is found; else a dictionary with H, h, r, ok (= hypothesis (H)), and, for every gap class c,
    m_c, nu_c, alpha (the coefficients of Pi_c), inj (Lemma 7.3) and Theta_c(rho)."""
    h, r, A = mahler(rho)
    Cb = red2(A[0]).numerator()
    assert red2(A[1]) == r and red2(A[2]) == x ** (2 * h)
    if H is None: H = find_H(h, r, Cb)
    if H is None: return None
    L = Lfield(H)
    # PROOF of the guessed period: Gammabar satisfies x^(2h) F^2 + r F + C = 0, whose solution in F_2[[x]] is unique (Lemma 4.2)
    assert (Cb + x ** (2 * h) * L.c0, r + x ** (2 * h) * L.c1) == (0, 0), "the guessed H-fraction is wrong"
    res = dict(h=h, r=r, H=H, A=A, C=Cb)
    if max(H.k) > 2:
        res['ok'] = False; return res
    T1, m = H.T1, H.m
    V = (1 + y) ** 2 * X ** T1 + y * H.a1(X)                                         # (5.4)
    if H.a1.degree() >= T1 or gcd(V, V.derivative()) != 1:
        res['ok'] = False; return res
    res['ok'] = True
    K = PX.quotient(V)
    ev0 = lambda f: K(f.numerator()(X)) * ~K(f.denominator()(X))
    GbK = (K(X) ** H.T / Fy(y) ** m + ev0(Fx(H.Q[H.p]))) * ~ev0(Fx(H.qb[2]))         # Proposition 6.1
    ev = lambda u: ev0(u[0]) + ev0(u[1]) * GbK
    tr = lambda u: Fy(u.matrix().trace())
    S = rhs(H, L, A)
    kap = tuple(x ** (2 * h) * c / Fx(r) ** 2 for c in S)                             # kappa (7.3)
    kapK = ev(kap)
    IJ = {}                                                                            # Z^<eps> = I_eps Lambda + J_eps   (7.6)
    for ep in range(m):
        Ia, Jb = Fx(r) / x ** (2 * h), (Fx(0), Fx(0))
        for b in [0] + [(ep >> i) & 1 for i in range(H.E)]:
            Jb = add(L.half((Ia * kap[0], Ia * kap[1]), b), L.half(Jb, b))
            Ia = half(Ia, b)
        IJ[ep] = (Ia, Jb)
    res.update(alpha={}, inj={}, Theta={}, m={}, nu={}, kapK=kapK, V=V, tr=tr, K=K, L=L, kap=kap, S=S, IJ=IJ, GbK=GbK, ev=ev)
    dVi = ~K(V.derivative())
    for c in H.gaps:
        sc = H.s[c]; eps = sc % m; sp = sc // m
        Rc = H.Q[c + H.p] + H.a * H.Q[c]
        assert Rc == 0 or Rc.valuation() >= sc + 1                                    # Lemma 5.2
        g = {}                                                                         # g_c = x^T Q_c + y R_c
        for n in (x ** H.T * H.Q[c]).exponents(): g[n] = g.get(n, Fy(0)) + 1
        for n in Rc.exponents(): g[n] = g.get(n, Fy(0)) + y
        den = ~K(X ** (sp + 1)) * dVi
        mc, nc = K(0), K(0)
        for ep in range(m):
            w = K(sum((gn * X ** ((n + ep - eps) // m) for n, gn in g.items() if (n + ep - eps) % m == 0), PX(0))) * den   # w_{c,eps} (5.6)
            mc += w * ev0(IJ[ep][0]); nc += w * ev(IJ[ep][1])
        nu = tr(nc) + 1 / Fy(1 + y)
        res['m'][c], res['nu'][c] = mc, nu
        if not relation: continue
        vecs, u = [], mc                                                               # the relation (7.8)
        while True:
            vecs.append(vector(Fy, [u.lift()[i] for i in range(T1)]))
            Mx = matrix(Fy, vecs)
            if Mx.rank() < len(vecs):
                al = list(Mx.left_kernel().basis()[0]); break
            u = u ** 2
        al = [Fy(b) / al[-1] for b in al]
        Th, mk, ks, kl = Fy(0), mc, K(0), kapK                                         # Theta_c (7.9)
        for k, b in enumerate(al):
            Th += b * (tr(mk * ks) + nu ** (2 ** k))
            mk, ks, kl = mk ** 2, ks + kl, kl ** 2
        res['alpha'][c], res['inj'][c], res['Theta'][c] = al, injective(al), Th
    return res


# ================================================================ Theorem 1.2: the finite automaton of Section 8
def yhalf(f, b):
    """f^[b] for f in F_2(y):  f = (f^[0])^2 + y (f^[1])^2."""
    D = f.denominator(); g = f.numerator() * D
    return Fy(Py({(i - b) // 2: 1 for i in g.exponents() if i % 2 == b})) / D


def automaton(D, c, maxstates=20000):
    """the set A_c: the pairs (u, v) reached from (m_c, nu_c) by the maps (u, v) -> (u_b, (v + Tr(u kappa))^[b]) (Lemma 8.1).
    Returns (number of elements, k0 = the depth)."""
    K, kapK, T1 = D['K'], D['kapK'], D['H'].T1
    X0 = K(X)
    Bm = matrix(Fy, [[(X0 ** (2 * i)).lift()[j] for j in range(T1)] for i in range(T1)])      # x^(2i) in the basis x^j
    Bi = ~Bm
    trv = vector(Fy, [D['tr'](X0 ** j * kapK) for j in range(T1)])                            # Tr(x^j kappa)
    start = (tuple(Fy(D['m'][c].lift()[j]) for j in range(T1)), Fy(D['nu'][c]))
    seen, level, depth = {start}, [start], 0
    while level:
        new = []
        for u, v in level:
            uu = vector(Fy, u); co = uu * Bi; w = v + uu * trv
            for b in (0, 1):
                st = (tuple(yhalf(z, b) for z in co), yhalf(w, b))
                if st not in seen: seen.add(st); new.append(st)
        assert len(seen) < maxstates
        level = new
        if new: depth += 1
    return len(seen), depth


def phi_mod4(rho, h, N):
    """Phi modulo 4, coefficients 0..N-1, from 1/G modulo 64."""
    RP = PowerSeriesRing(Integers(64), 's', default_prec=N + 12); s = RP.gen()
    G = RP(1); k = 0
    while 2 ** k < N + 12:
        G *= RP(sum(Integers(64)(c) * s ** (i * 2 ** k) for i, c in enumerate(rho)), prec=N + 12); k += 1
    Gi = [ZZ(c) for c in (~G).padded_list(N + 8)]
    if h == 1: return [(-Gi[k + 2]) % 64 // 2 % 4 for k in range(N)]
    f = RP([-c for c in Gi[2:]], N + 5)
    P = [ZZ(c) for c in (f[0] * ~f).padded_list(N + 4)]
    return [(-P[k + 2]) % 64 // 2 % 4 for k in range(N)]


def Dvalues(rho, H, h, J):
    """{c: [D_0^(c), ..., D_{J-1}^(c)]} of Proposition 5.3 (exact: Phi and Gamma modulo 4)."""
    N = 2 * H.T * (J + 1) + 2
    R4 = PowerSeriesRing(Integers(4), 's', default_prec=N + 4); s = R4.gen()
    G = R4(0)
    for it in range(N // H.T + 3):
        for j in range(H.p - 1, -1, -1):
            G = s ** H.k[j] / (R4(H.U[j].list()) + s ** (H.k[j] + 2) * G)
    Ph = phi_mod4(rho, h, N); Gm = [ZZ(c) for c in G.padded_list(N)]
    assert all((a - b) % 2 == 0 for a, b in zip(Ph, Gm))
    Z = Px([F2(((a - b) % 4) // 2) for a, b in zip(Ph, Gm)][0::2])                  # Z = Deltabar^[0]
    q = [Px(0), Px(1)]
    vals = {c: [] for c in H.gaps}
    U = [Px([F2(z) for z in u]) for u in H.U]; sj = 0
    for j in range(H.p * J):
        if j % H.p in vals:
            M = q[1] * Z.truncate(sj + 1); vals[j % H.p].append(ZZ(M[sj]))
        sj += H.k[j % H.p] + 1
        q = [q[1], U[j % H.p] * q[1] + x ** H.e[j % H.p] * q[0]]
    return vals


def certificate(rho, H=None):
    """(True/False, {c: (|A_c|, depth)}): the law holds for rho iff D_j^(c) = 1 for j < 2^k0 (Theorem 1.2); (H) is checked."""
    D = certify(rho, H, relation=False)
    if D is None or not D['ok']: return None, 'hypothesis (H) not satisfied'
    au = {c: automaton(D, c) for c in D['H'].gaps}
    if not au: return True, {}
    val = Dvalues(rho, D['H'], D['h'], 2 ** max(d for n, d in au.values()))
    return all(all(val[c][:2 ** au[c][1]]) for c in au), au


# ================================================================ helpers for the output
def plus(rho, S):
    """rho + 4 sum_{i in S} x^i."""
    n = max([len(rho)] + [i + 1 for i in S]); L = list(rho) + [0] * (n - len(rho))
    return [L[i] + (4 if i in S else 0) for i in range(n)]


def lawstr(H, h):
    """the law (1.3) written with residues: the gaps are the s_c + i, 1 <= i <= k_c, so n - h is a gap iff n mod T is in the list."""
    res = sorted(set((H.s[c] + i + h) % H.T for c in H.gaps for i in range(1, H.k[c] + 1)))
    if not res: return 'n-%d' % h
    return 'n-%d+[n mod %d in {%s}]' % (h, H.T, ','.join(map(str, res)))


def system(D0, rho0, I, H):
    """the equations over F_2 of Remark 7.4: sum_{i<=I} sigma_i M_{c,i} = Theta_c(rho0), one row per power of y (reduced echelon form);
    the last column is the right-hand side."""
    rows = []
    col = [certify(plus(rho0, [i]), H)['Theta'] for i in range(1, I + 1)]
    for c in H.gaps:
        ent = [col[i][c] + D0['Theta'][c] for i in range(I)] + [D0['Theta'][c]]
        den = lcm([z.denominator() for z in ent]); nums = [Py(z * den) for z in ent]
        for d in range(max([z.degree() for z in nums] + [0]) + 1): rows.append([z[d] for z in nums])
    return [row for row in matrix(F2, rows).echelon_form() if row != 0]


def eqstr(row, I, name):
    lhs = '+'.join('%s%d' % (name, i + 1) for i in range(I) if row[i])
    return lhs + ('' if row[I] == 0 else ' = 1')


PART, NPART = [int(c) for c in os.environ.get('PART', '0/1').split('/')]
MODE = sys.argv[1] if len(sys.argv) > 1 else 'table'

# ================================================================ Theorem 1.3: the 30 polynomials of Table 1
# (family, rho_0 modulo 4, S): rho_* = rho_0 + 4 sum_{i in S} x^i, in the order of Table 1
TABLE = [(1, [1,0,-1,-2], []), (1, [1,2,1,0,2], []), (1, [1,2,-1,2], [2,4,5,6]), (1, [1,0,1,0,2], [3,5]),
 (2, [1,-1,-2], []), (3, [1,0,0,2], [2,4]), (3, [1,2,2,2], [2,5]),
 (4, [1,2,1,2], []), (4, [1,0,-1,0,2], [2]), (4, [1,0,1,2], [6]), (4, [1,2,-1,0,2], [2,4,6]), (5, [1,2,1,0,0,0,2], [3,4]),
 (6, [1,0,0,0,2], [1]), (6, [1,2,2,0,2], [2,5]), (7, [1,-1,2,2], [2,4]),
 (8, [1,2,-1], []), (8, [1,0,1,2,2], [1,2,3,4,5]), (8, [1,0,-1], [4,7]), (8, [1,2,1,2,2], [5,7]),
 (9, [1,0,1,0,2,2], []), (9, [1,2,-1,2,0,2], [2,3,4,7]), (9, [1,0,-1,2,0,2], [5,11]), (9, [1,2,1,0,2,2], [3,5,6,7,11]),
 (10, [1,1,2,2], []), (11, [1,1,2,0,2,2], []), (12, [1,2,0,2], [4]), (12, [1,0,2,2], [5]), (13, [1,-1,-1,2,2], [2,3]),
 (14, [1,0,-1,0,0,2], []), (15, [1,2,2,0,2,0,2,0,2], [1])]

if MODE == 'table':
    print('Theorem 1.3. For each rho_*: the data of Table 2, the law of Table 1, and the equations for sigma_1, ..., sigma_8.', flush=True)
    num = 0
    for idx in range(PART, len(TABLE), NPART):
        fam, rho0, star = TABLE[idx]
        rs = plus(rho0, star)
        D = certify(rs); H = D['H']; h = D['h']
        rel = H.k[-1] == 2 * h - 2 and H.a == D['r'] * H.Q[H.p - 1] and H.P[H.p] == D['C'] * H.Q[H.p - 1]     # Lemma 5.1(a)
        assert rel and D['ok'] and all(D['inj'].values()) and all(v == 0 for v in D['Theta'].values())
        cert, au = certificate(rs, H)                    # second proof, by Theorem 1.2
        assert cert
        eqs = [eqstr(row, 8, 's') for row in system(D, rs, 8, H)]
        assert all(not e.endswith('= 1') for e in eqs)
        print('family %d: rho_* = %s' % (fam, ZX(rs)))
        print('   h = %d, (k_0..k_{p-1}) = %s, U = %s, a = %s, E = %d, T = %d, d_c = %s' % (h, tuple(H.k), [Px([F2(c) for c in u]) for u in H.U],
              H.a, H.E, H.T, [len(D['alpha'][c]) - 1 for c in H.gaps]))
        print('   law: nu_2(H_n(G)) = %s for n >= %d' % (lawstr(H, h), h))
        print('   Lemma 5.1(a), (H), Lemma 7.3 for every Pi_c, Theta_c(rho_*) = 0 for every c: OK;  Theorem 1.2: (|A_c|, k_0) = %s, OK' % au)
        print('   equations (s_i = sigma_i):', ' ; '.join(eqs), flush=True)
        num += 1
    print('%d polynomials certified' % num)

# ================================================================ Proposition 10.4: the class of 1 + x + x^2
elif MODE == 'stern':
    rho0 = [1, 1, 1]
    D = certify(rho0); H = D['H']; h = D['h']
    rel = H.k[-1] == 2 * h - 2 and H.a == D['r'] * H.Q[H.p - 1] and H.P[H.p] == D['C'] * H.Q[H.p - 1]
    assert rel and D['ok'] and all(D['inj'].values())
    print('rho = 1 + x + x^2 + 4 tau:  h = %d, (k_0, k_1) = %s, U = %s, a = %s, E = %d, T = %d, gap classes %s, d_c = %s' % (h, tuple(H.k),
          [Px([F2(c) for c in u]) for u in H.U], H.a, H.E, H.T, H.gaps, [len(D['alpha'][c]) - 1 for c in H.gaps]))
    print('law (10.1): nu_2(H_n(G)) = %s;  Lemma 5.1(a), (H), Lemma 7.3: OK' % lawstr(H, h))
    print('Theta_1(1 + x + x^2) =', D['Theta'][1].factor())
    print('the law holds for rho = 1 + x + x^2 + 4 tau, deg tau <= 8, iff (t_i = tau_i mod 2):')
    for row in system(D, rho0, 8, H): print('   ', eqstr(row, 8, 't'))
    rs = plus(rho0, [6, 7]); cert, au = certificate(rs, H); assert cert
    print('example 1 + x + x^2 + 4x^6 + 4x^7: the law holds (checked again by Theorem 1.2, (|A_c|, k_0) = %s)' % au)

# ================================================================ Section 9: the Stern-like series
elif MODE == 'example':
    rho = [1, 0, -1, -2]
    D = certify(rho); H = D['H']; K = D['K']
    print('A_0, A_1, A_2, A_3 =', [f.change_variable_name('x') for f in D['A']], ';  C =', D['C'])
    print('(k_0, k_1) =', tuple(H.k), ' U =', [Px([F2(c) for c in u]) for u in H.U], ' Q_0..Q_3 =', [H.Q[j] for j in range(4)],
          ' P_1, P_2 =', [H.P[1], H.P[2]], ' a =', H.a, ' E =', H.E, ' V =', D['V'])
    print('Gammabar(xi) =', D['GbK'])
    print('kappa = (%s) + (%s) Gammabar' % tuple(f.factor() for f in D['kap']))
    I1, J1 = D['IJ'][1]
    print('I_1 =', I1, ';  J_1 = (%s) + (%s) Gammabar' % tuple(f.factor() for f in J1))
    print('m_1 =', D['m'][1], ';  Pi_1 coefficients (alpha_0, alpha_1) =', D['alpha'][1], ';  injective:', D['inj'][1])
    print('Tr(kappa) =', D['tr'](D['kapK']).factor())
    print('Tr(x J_1) =', D['tr'](K(X) * D['ev'](J1)).factor())
    print('nu_1 =', D['nu'][1].factor())
    print('Theta_1 =', D['Theta'][1])

# ================================================================ Theorem 1.4: the 256 classes modulo 4 of degree <= 6
elif MODE == 'classify':
    S = 200; N = 2 * S + 2                                   # the equations D_i^(c) = 1 are used for s_c + T i <= S
    R4 = PowerSeriesRing(Integers(4), 's', default_prec=N + 6); t4 = R4.gen()
    RB = PowerSeriesRing(F2, 'q', default_prec=2 * N + 20); qb = RB.gen()

    def lift4(data):
        """the lift Gamma modulo 4 of the (computed) H-fraction."""
        n = 0; tot = 0
        while tot <= N + 4 and n < len(data): tot += data[n][0] + 1; n += 1
        G = R4(0)
        for j in range(n - 1, -1, -1):
            G = t4 ** data[j][0] / (R4([ZZ(c) for c in data[j][1]]) + t4 ** (data[j][0] + 2) * G)
        return [ZZ(c) for c in G.padded_list(N)]

    def delta0(i, r, h):
        """delta_tau^[0] (Lemma 4.3) for tau = x^i, coefficients 0..S."""
        M = N + 8
        f = (qb ** i / RB(r.list())).add_bigoh(M); lam = [F2(0)] * M; e = 1
        fl = f.padded_list(M)
        while e < M:
            for a in range((M - 1) // e + 1):
                if fl[a]: lam[a * e] += 1
            e *= 2
        c = (RB(lam).add_bigoh(M) * RB(r.list())).padded_list(M)
        return [c[2 * k + 2 * h] for k in range(S + 1)]

    def analyse(rho):
        h, r, A = mahler(rho); Cb = red2(A[0]).numerator()
        Z_ = PolynomialRing(Px, 'z'); z = Z_.gen()
        # Phibar rational  <=>  z^2 + r z + x^(2h) C has a root in F_2[x]  (z = x^(2h) Phibar)
        if (z ** 2 + r * z + x ** (2 * h) * Cb).roots(): return ('c', 'rational')
        M = 2 * N + 16
        data = [(ZZ(k), list(U.padded_list(k + 2))) for (v, k, U) in h_fraction(RB(phibar(h, r, Cb, M), prec=M), M - 12)]
        if max(d[0] for d in data) > 2: return ('c', 'some k_j >= 3')
        H = find_H(h, r, Cb)
        assert H is not None
        certify(rho, H, relation=False)                                              # proves the period
        if not H.gaps: return ('b', 'no gap', H)
        Ph, Gm = phi_mod4(rho, h, N), lift4(data)
        assert all((a - b) % 2 == 0 for a, b in zip(Ph, Gm))
        Z0 = [((a - b) % 4) // 2 for a, b in zip(Ph, Gm)][0::2]
        Q = [Px(1), Px(data[0][1])]; sj = [0]; rows = []; j = 0
        while sj[j] <= S:
            if data[j][0] >= 1: rows.append((sj[j], Q[j]))
            sj.append(sj[j] + data[j][0] + 1)
            Q.append(Px(data[j + 1][1]) * Q[j + 1] + x ** (data[j][0] + data[j + 1][0] + 2) * Q[j]); j += 1
        MQ = matrix(F2, [[q[s - l] if s >= l else 0 for l in range(S + 1)] for s, q in rows])
        I = 2 * S + 2 * h                                    # delta_{x^i}^[0] has order >= (i - 2h)/2: larger i do not occur
        MD = matrix(F2, [delta0(i, r, h) for i in range(1, I + 1)]).transpose()
        sysm = MQ * MD; rhs_ = vector(F2, [1] * len(rows)) + MQ * vector(F2, Z0[:S + 1])
        ok = lambda d: sysm[:, :d].augment(rhs_).rank() == sysm[:, :d].rank()
        if not ok(I): return ('c', 'the equations D_i = 1 have no solution tau', H)
        d = next(d for d in range(0, I + 1) if ok(d))
        if d > 40: return ('d', 'no solution tau of degree <= 40', H)
        v = sysm[:, :d].solve_right(rhs_) if d else []
        tau = [i + 1 for i in range(d) if v[i]]
        rs = plus(rho, tau)
        cert, au = certificate(rs, H)
        assert cert, 'certificate fails'
        return ('a', 'law', H, tau, au)

    L = [(r, e) for r in ([0, 0], [1, 0], [0, 1], [1, 1]) for e in itertools.product([0, 1], repeat=6)]
    LR = [[1] + [(r[i] if i < 2 else 0) + 2 * e[i] for i in range(6)] for r, e in L]
    print('Theorem 1.4. rho_0 = [coefficients of 1, x, ..., x^6] | type | the data of the H-fraction | for type (a): tau^* and {c: (|A_c|, k_0)}', flush=True)
    count = {}
    for rho in LR[PART::NPART]:
        a = analyse(rho)
        rr = str(Px([F2(c) for c in rho]))
        count[(rr, a[0])] = count.get((rr, a[0]), 0) + 1
        out = [str(rho).replace(' ', ''), '(%s) %s' % (a[0], a[1])]
        if len(a) > 2:
            H = a[2]; out += ['k %s' % H.k, 'U %s' % [Px([F2(c) for c in u]) for u in H.U], 'T %d' % H.T, 'a %s' % H.a, 'E %d' % H.E]
        if a[0] == 'a': out += ['tau^* = %s' % ZX(sum(ZX.gen() ** i for i in a[3])), str(a[4])]
        print(*out, sep=' | ', flush=True)
    print('number of classes of each type:')
    for rr in ('1', 'x + 1', 'x^2 + 1', 'x^2 + x + 1'):
        print('   r = %-12s' % rr, '  '.join('(%s) %d' % (ty, count.get((rr, ty), 0)) for ty in 'abcd'))
    print('   total           ', '  '.join('(%s) %d' % (ty, sum(v for (rr, t_), v in count.items() if t_ == ty)) for ty in 'abcd'))

else:
    print('unknown mode', MODE)
