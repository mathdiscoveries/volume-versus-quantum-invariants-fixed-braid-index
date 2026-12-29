"""Exact checks behind the word on four strands, the constant in the volume
bound, the conjugate ω = (uv)B(uv)⁻¹ of Bigelow's braid B and the two
tests described in the paper.

A braid word is a tuple of nonzero integers, i for sigma_i and -i for its
inverse. Floating point is used to find the largest ratio, to check that
it is below 15.22, and to print the decimal form of the constant. That
the constant is below 15.3 is checked with exact fractions.
"""

# Standard Library
import math
from fractions import Fraction
from itertools import product

# First Party
from ouropen_emit import Emitter

VOLUME = 3.6638623768  # 10-decimal upper bound on the volume v_8 = 3.663862376708876... of the regular ideal octahedron


def inv(w):
    return tuple(-x for x in reversed(w))


def comm(x, y):
    return tuple(x) + tuple(y) + inv(x) + inv(y)


def exponent_sum(w):
    return sum(1 if x > 0 else -1 for x in w)


def twist(n, m):
    """The word of m full twists on n strands."""
    word = tuple(range(1, n)) * n
    return word * m if m >= 0 else inv(word) * -m


def permutation(n, w):
    p = list(range(n))
    for x in w:
        i = abs(x) - 1
        p[i], p[i + 1] = p[i + 1], p[i]
    return p


def is_knot(n, w):
    p = permutation(n, w)
    j, size = p[0], 1
    while j:
        j, size = p[j], size + 1
    return size == n


# ------------------------------------------------------- Hecke algebra
class Root:
    """An element of Z[x] modulo a monic polynomial, lowest term first."""

    def __init__(self, modulus, v):
        deg, v = len(modulus) - 1, list(v)
        for k in reversed(range(deg, len(v))):
            c = v[k]
            for j in range(deg + 1):
                v[k - deg + j] -= c * modulus[j]
        self.modulus = modulus
        self.v = tuple(v[:deg]) + (0, ) * (deg - len(v))

    def __add__(self, o):
        return Root(self.modulus, [a + b for a, b in zip(self.v, o.v)])

    def __neg__(self):
        return Root(self.modulus, [-a for a in self.v])

    def __mul__(self, o):
        out = [0] * (2 * len(self.v))
        for i, a in enumerate(self.v):
            for j, b in enumerate(o.v):
                out[i + j] += a * b
        return Root(self.modulus, out)


def hecke_image(n, word, modulus, order):
    """The word in H_n(q) for a root q of the modulus, of this order.

    T_w sigma_i = T_ws if the length grows and T_ws + z T_w otherwise,
    and sigma_i^-1 = sigma_i - z. Zero coefficients are dropped."""
    q = Root(modulus, (0, 1))
    power = Root(modulus, (1, ))
    for _ in range(order - 1):
        power = power * q
    z = q + -power
    x = {tuple(range(n)): Root(modulus, (1, ))}
    for s in word:
        i, out = abs(s) - 1, {}
        for w, c in x.items():
            v = list(w)
            v[i], v[i + 1] = v[i + 1], v[i]
            v = tuple(v)
            out[v] = out[v] + c if v in out else c
            if (w[i] > w[i + 1]) == (s > 0):
                extra = z * c if s > 0 else -(z * c)
                out[w] = out[w] + extra if w in out else extra
        x = {w: c for w, c in out.items() if any(c.v)}
    return {w: c.v for w, c in x.items()}


def is_one(n, image):
    one = next(iter(image.values()), ())
    return set(image) == {tuple(range(n))} and one[0] == 1 and not any(
        one[1:])


# ------------------------------------------------ matrices of a braid
def poly_add(p, q):
    out = dict(p)
    for k, c in q.items():
        out[k] = out.get(k, 0) + c
    return {k: c for k, c in out.items() if c}


def poly_mul(p, q):
    out = {}
    for i, a in p.items():
        for j, b in q.items():
            out[i + j] = out.get(i + j, 0) + a * b
    return {k: c for k, c in out.items() if c}


def burau(n, word):
    """Unreduced Burau matrix, entries {power of t: coefficient}."""
    plus = ({0: 1, 1: -1}, {1: 1}, {0: 1}, {})
    minus = ({}, {0: 1}, {-1: 1}, {0: 1, -1: -1})
    m = [[{0: 1} if r == c else {} for c in range(n)] for r in range(n)]
    for s in word:
        i = abs(s) - 1
        a, b, c, d = plus if s > 0 else minus
        for row in m:
            x, y = row[i], row[i + 1]
            row[i] = poly_add(poly_mul(x, a), poly_mul(y, c))
            row[i + 1] = poly_add(poly_mul(x, b), poly_mul(y, d))
    return m


def colour(n, word):
    """The matrix of kappa(word), letters applied in order."""
    m = [[int(r == c) for c in range(n)] for r in range(n)]
    for s in word:
        i = abs(s) - 1
        a, b = m[i], m[i + 1]
        if s > 0:
            m[i], m[i + 1] = [2 * p - q for p, q in zip(a, b)], a
        else:
            m[i], m[i + 1] = b, [2 * q - p for p, q in zip(a, b)]
    return m


def integer_det(m):
    """Determinant by fraction-free elimination."""
    m, sign, prev = [r[:] for r in m], 1, 1
    for k in range(len(m) - 1):
        r = next((r for r in range(k, len(m)) if m[r][k]), None)
        if r is None:
            return 0
        if r != k:
            m[k], m[r], sign = m[r], m[k], -sign
        for i in range(k + 1, len(m)):
            for j in range(k + 1, len(m)):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
        prev = m[k][k]
    return sign * m[-1][-1]


def knot_det(n, word):
    """Greatest common divisor of the minors of kappa(word) - 1."""
    m, g = colour(n, word), 0
    for i in range(n):
        m[i][i] -= 1
    for i, j in product(range(n), repeat=2):
        g = math.gcd(g, integer_det(
            [[m[r][c] for c in range(n) if c != j]
             for r in range(n) if r != i]))
    return g


# ------------------------------------------------------------ constant
def constant_bounds():
    """Rational bounds below and above 2 v_8/log(phi).

    v_8 is four times Catalan's constant, an alternating series. The
    ratios 1597/987 and 987/610 of Fibonacci numbers enclose phi, and
    log r = 2 artanh((r - 1)/(r + 1))."""
    terms = [Fraction((-1)**k, (2 * k + 1)**2) for k in range(802)]
    low_v, high_v = 4 * sum(terms), 4 * sum(terms[:-1])

    def log_bounds(r):
        y = (r - 1) / (r + 1)
        part = 2 * sum(y**(2 * k + 1) / (2 * k + 1) for k in range(12))
        return part, part + 2 * y**25 / (25 * (1 - y * y))

    ratios = sorted((Fraction(1597, 987), Fraction(987, 610)))
    assert ratios[0]**2 < ratios[0] + 1 and ratios[1]**2 > ratios[1] + 1
    low_log, high_log = log_bounds(ratios[0])[0], log_bounds(ratios[1])[1]
    return 2 * low_v / high_log, 2 * high_v / low_log


def lucas(k):
    a, b = 2, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def three_braids():
    """The listed closed 3-braids, as (s, determinant).

    The bound det + 2 > phi^(2s) follows from det + 2 >= L_(2s), the
    Lucas number phi^(2s) + phi^(-2s)."""
    rows = []
    for s in (1, 2, 3):
        for ex in product((1, 2, 3), repeat=2 * s):
            word, a, b, c, d = (), 1, 0, 0, 1
            for p, q in zip(ex[::2], ex[1::2]):
                word += (1, ) * p + (-2, ) * q
                a, b, c, d = (a * (1 + p * q) + b * q, a * p + b,
                              c * (1 + p * q) + d * q, c * p + d)
            if not is_knot(3, word):
                continue
            for k in (0, 1):
                det = abs(2 - (-1)**k * (a + d))
                assert det == knot_det(3, twist(3, k) + word)
                assert det + 2 >= lucas(2 * s)
                rows.append((s, det))
    return rows


def main():
    out = Emitter()

    x = (1, -3)
    y = (2, ) + x + (-2, )
    word = comm(x, y)
    for _ in range(3):
        word = comm(word, x)
    out.check('word: exponent sum', exponent_sum(word) == 0)
    out.check('word: one in H_4 at q^2 = -1',
              is_one(4, hecke_image(4, word, (1, 0, 1), 4)))
    out.check('word: Burau matrix', burau(4, word) != burau(4, ()))
    out.emit('wordLength', len(word), note='Letters of h_*')

    psi1 = (-3, 2, 1, 1, 2, 4, 4, 4, 3, 2)
    psi2 = (-4, 3, 2, -1, -1, 2, 1, 1, 2, 2, 1, 4, 4, 4, 4, 4)
    omega = comm(inv(psi1) + (4, ) + psi1,
                 inv(psi2) + (4, 3, 2, 1, 1, 2, 3, 4) + psi2)
    out.check('omega: Burau matrix', burau(5, omega) == burau(5, ()))
    out.check('omega: not one in H_5 at order 5', not is_one(
        5, hecke_image(5, omega, (1, 1, 1, 1, 1), 5)))

    low, high = constant_bounds()
    cut = math.floor(low * 10**4)
    out.check('constant', cut == math.floor(high * 10**4)
              and high < Fraction(153, 10))
    out.emit('constant', f'{cut / 10**4:.4f}', note='2 v_8/log(phi), cut')

    reach = 6
    for n in (2, 4, 6):
        for signs in product((1, -1), repeat=n - 1):
            beta = tuple(i * e for i, e in enumerate(signs, 1))
            for m in range(-reach, reach + 1):
                want = abs(1 + 2 * m * sum(signs[::2]))
                assert knot_det(n, beta + twist(n, m)) == want
    out.check('determinants of twisted unknots', True)
    out.emit('twistRange', reach, note='Largest |m| in the sign test')

    rows = three_braids()
    ratio = max(4 * VOLUME * s / math.log(det + 2) for s, det in rows)
    out.check('ratio below the constant', ratio < 15.22)
    out.emit('tableKnots', len(rows), note='Listed closed 3-braids')
    out.emit('tableRatio', f'{ratio:.4f}', note='Largest ratio')
    out.save()


if __name__ == '__main__':
    main()
