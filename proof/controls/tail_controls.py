"""Exact checks for interval masses of weighted scalar block series."""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, comb, floor, log2
from itertools import product


def max_window(atoms, width):
    points = sorted(atoms.items())
    left = 0
    total = peak = F(0)
    for x, mass in points:
        total += mass
        while x - points[left][0] > width:
            total -= points[left][1]
            left += 1
        peak = max(peak, total)
    return peak


def check(name, b, radius, rules):
    # Track the actual probability, bin-mass product and the tilted mass.
    paths = [(F(0), F(1), F(1))]
    wrong_fails = False
    windows = 0
    nontrivial = 0
    for n, rule in enumerate(rules, 1):
        assert sum(p for _, p in rule) == 1
        assert all(abs(d) <= radius*(1-b) and p > 0 for d, p in rule)
        bins = defaultdict(F)
        for d, p in rule:
            bins[floor(d/b)] += p
        paths = [(x+b**(n-1)*d, w*p, v*bins[floor(d/b)])
                 for x, w, v in paths for d, p in rule]
        tilted, raw, count = defaultdict(F), defaultdict(F), defaultdict(F)
        for x, w, v in paths:
            tilted[x] += w/v
            raw[x] += w
            count[x] += 1  # tilt by each individual word weight
        width = 2*radius*b**n
        limit = (2*radius+1)**n
        assert sum(raw.values()) == 1
        assert max_window(tilted, width) <= limit
        wrong_fails |= max_window(count, width) > limit
        # Check every realized threshold, including the full law.
        for threshold in sorted({v for _, _, v in paths}):
            good = defaultdict(F)
            for x, w, v in paths:
                if v <= threshold:
                    good[x] += w
            cap = threshold*limit
            assert max_window(good, width) <= cap
            nontrivial += cap < sum(good.values())
            windows += len(good)
    assert wrong_fails and nontrivial
    print(f"{name}: {windows} target/threshold checks, {nontrivial} bounds below "
          f"retained mass. Weighting by symbol instead of bin fails.")



def component_check(name, denominator, shift, weights):
    # Exact finite law with a normalized good tail and a massive bad atom.
    # Prefix and tail are independent. Both signed offsets cross coarse bins.
    Q = F(1, denominator)
    good = [(F(i, denominator), F(7, 8)*Q) for i in range(denominator)]
    tail = [(x, w, True) for x, w in good] + [(F(1, 3), F(1, 8), False)]
    prefixes = list(zip(shift, weights))
    assert sum(weights) == 1
    coarse, fine = F(1, 2), Q
    joint = defaultdict(F)
    partial = defaultdict(F)
    rows_reached = defaultdict(set)
    for z, p in prefixes:
        for x, v, keep in tail:
            i, j = floor((x+z)/coarse), floor((x+z)/fine)
            joint[i, j] += p*v
            if keep:
                partial[z, i, j] += v
                rows_reached[z].add(i)
    row = defaultdict(F)
    for (i, j), mass in joint.items():
        row[i] += mass
    u = max(partial.values())
    C = max(map(len, rows_reached.values()))
    e = F(1, 8)
    cuts = [F(1, 4), F(1, 25), F(1, 80)]
    strict = 0
    for t in cuts:
        heavy = sum(mass for (i, j), mass in joint.items() if mass > t*row[i])
        assert heavy <= e + C*u/t
        strict += e+C*u/t < 1
    assert strict
    print(f"{name}: {len(joint)} actual coarse/fine cell pairs; all {len(cuts)} heavy-mass "
          f"bounds pass ({strict} below one).")


def component_controls():
    component_check("components primary", 512, [F(-2, 3), F(1, 17)],
                    [F(2, 7), F(5, 7)])
    component_check("components held-out", 729, [F(-1, 5), F(3, 7), F(7, 6)],
                    [F(1, 2), F(2, 7), F(3, 14)])
    # A low average does not imply low component entropy outside a tiny set.
    # Bind the masses to actual points on [0,2) before quantization.
    fine = [(F(0), F(1, 2))] + [(1+F(j, 256), F(1, 512)) for j in range(256)]
    counts = defaultdict(lambda: defaultdict(F))
    for x, p in fine:
        counts[floor(x)][floor(256*x)] += p
    components = [set(v/sum(row.values()) for v in row.values()) for row in counts.values()]
    assert {F(1)} in components and {F(1, 256)} in components
    assert all(sum(row.values()) == F(1, 2) for row in counts.values())
    print("global-only control: the mean conditional entropy is 4 bits at 8 levels, "
          "but a full 1/2 of points have 8-bit components.")



def physical_clock_check(name, b, systems, ages, signs, coefficients):
    """Compare the same finite scalar output at several time cuts.

    A block is entered with a signed affine multiplier. It contributes once,
    at completion. All time comparisons use rational contraction products.
    """
    nblocks = 100
    paths = []
    for i, system in enumerate(systems):
        # The test word is fixed before computing its physical observations.
        words = [system[(j*j+3*j+i+j//3) % len(system)] for j in range(nblocks)]
        factors = [F(signs[i])]
        for ratio, _ in words:
            factors.append(factors[-1]*ratio)
        vals = [d*f for (_, d), f in zip(words, factors)]
        paths.append((factors, vals))
    def cut(i, j):
        factors, _ = paths[i]
        # S(n) <= jT + age is equivalent to |f_n|*exp(age) >= b^j.
        return max(n for n, f in enumerate(factors) if abs(f)*ages[i] >= b**j)
    def remain(i, j):
        factors, vals = paths[i]
        n = cut(i, j)
        return ((ages[i]*abs(factors[n])/b**j) * (sum(vals[n:], F(0))/abs(factors[n])))
    assert all(cut(i, 0) == 0 for i in range(len(paths)))
    initial = sum(c*age*sum(val) for c, age, (_, val) in zip(coefficients, ages, paths))
    prefix = F(0)
    gaps = set()
    lost_age = lost_sign = False
    for j in range(21):
        digit = F(0)
        for i, (factors, vals) in enumerate(paths):
            u, v = cut(i, j), cut(i, j+1)
            gaps.add(v-u)
            assert v < nblocks
            digit += coefficients[i]*ages[i]/b**j * sum(vals[u:v], F(0))
        exact = sum(c*remain(i, j) for i, c in enumerate(coefficients))
        assert prefix + b**j*exact == initial
        no_age = sum(c*sum(paths[i][1][cut(i,j):])/abs(paths[i][0][cut(i,j)])
                     for i, c in enumerate(coefficients))
        no_sign = sum(c*remain(i,j)*(1 if paths[i][0][cut(i,j)] > 0 else -1)
                      for i, c in enumerate(coefficients))
        lost_age |= prefix + b**j*no_age != initial
        lost_sign |= prefix + b**j*no_sign != initial
        prefix += b**j*digit
    assert lost_age and lost_sign and len(gaps) > 1
    print(f"{name}: 21 exact scalar reconstructions, completions per coordinate/step "
          f"{sorted(gaps)}. Resetting age or orientation changes the output.")


def clock_controls():
    physical_clock_check("mixed clocks", F(1, 7),
                         [[(F(-1,2), F(1,3)), (F(1,3), F(-2,7))],
                          [(F(1,5), F(3,8)), (F(-1,25), F(4,11))]],
                         [F(4,3), F(5,4)], [-1, 1], [F(3,4), F(7,9)])
    physical_clock_check("mixed clocks held-out", F(1, 11),
                         [[(F(1,4), F(2,7)), (F(-1,8), F(-1,5))],
                          [(F(-1,3), F(-1,4)), (F(-1,9), F(2,9))],
                          [(F(1,5), F(1,7)), (F(1,7), F(3,5))]],
                         [F(7,6), F(6,5), F(9,8)], [1, -1, 1], [F(1,2), F(4,5), F(8,11)])


def window_controls(q):
    """Productive levels give a fair binary digit. Erased levels give zero."""
    equality_seen = endpoint_matters = zero_cells_seen = False
    for rules in product(range(2), repeat=6):
        coarse_steps = 2
        rows = defaultdict(list)
        digits = [range(2) if rule else (0,) for rule in rules]
        for path in product(*digits):
            fine = sum(x << (5-i) for i, x in enumerate(path))
            rows[fine >> 4].append(fine)
        assert all(len(set(row)) == len(row) == 2**sum(rules[coarse_steps:]) for row in rows.values())
        outputs = [x for row in rows.values() for x in row]
        level_low = []
        for level in range(3):
            cells = [defaultdict(int) for _ in range(2**level)]
            for x in outputs:
                cells[x >> (6-level)][x >> (6-level-4)] += 1
            low_mass = F(0)
            for cells_in_row in cells:
                total = sum(cells_in_row.values())
                if not total:
                    zero_cells_seen = True
                    continue
                conditional = {v: F(c, total) for v, c in cells_in_row.items()}
                expected_count = 2**sum(rules[level:level+4])
                assert set(conditional.values()) == {F(1, expected_count)}
                if expected_count == 8:
                    equality_seen = True
                if expected_count < 8:
                    low_mass += F(total, len(outputs))
            assert low_mass == int(sum(rules[level:level+4]) < 3)
            level_low.append(low_mass)
        endpoint_matters |= sum(level_low)/3 != sum(level_low[:2])/2
    assert equality_seen and endpoint_matters and zero_cells_seen
    previous = 1
    for m in (8, 16, 32, 64):
        weights = [F(comb(m, k))*q**k*(1-q)**(m-k) for k in range(m+1)]
        rates = [F(k, m) for k in range(m+1)]
        low, high = q - F(1, 8), F(3, 4)
        assert sum(weights) == 1 and sum(w*r for w, r in zip(weights, rates)) == q
        top = sum(w for w, r in zip(weights, rates) if r >= high)
        shortfall = sum(w*max(F(0), low-r) for w, r in zip(weights, rates))
        assert top*(high-low) <= q-low+shortfall
        assert shortfall < (1-q)*low
        assert top < previous
        previous = top
    # Drawing one single rule forever gives the same one-level mean, at all widths.
    persistent_top = q
    assert previous < persistent_top/100
    # Apply the actual finite theorem to this same input. The bounds below are
    # rational: 5**k <= 2**(3*k) and the exponential remainder is <= 2**(-20).
    block, k = 1024, 10**7
    m = (k+1)*block
    lrate, delta = q-F(3, 100), F(1, 200)
    exponent = 2*k*block*delta - k*block*q + 3*k + m*lrate
    assert exponent <= -20
    error = F(5, 4)/(k*delta**2) + F(3, 2**20)
    theorem_bound = (q-lrate+lrate*error)/(F(3, 4)-lrate)
    assert 0 < theorem_bound < F(1, 8) < q
    print(f"Finite upper estimate for q={q}, model above: {float(theorem_bound):.8f}.")
    print(f"Binary rule probability {q}: 64 path tables, 4 exact binomial windows. "
          f"At width 64, iid high-component mass {float(previous):.8f}, persistent {q}.")


def inverse_coordinates(name, sigma, coarse, tail_step, final_step, prefix, tail):
    rows = defaultdict(list)
    for x, mass in prefix:
        rows[floor(x/coarse)].append((x, mass))
    direct, restored = defaultdict(F), defaultdict(F)
    wrong = defaultdict(F)
    for x, mass in prefix:
        for y, tail_mass in tail:
            direct[x+sigma*y] += mass*tail_mass
    def grouped(outcomes, step):
        result = defaultdict(F)
        for x, mass in outcomes.items():
            result[floor(x/step)] += mass
        return result
    def bits(cells):
        return sum(float(p)*log2(1/float(p)) for p in cells.values() if p)
    strict_diff = False
    mean_increment = 0.0
    mean_final = 0.0
    for i, words in rows.items():
        left = i*coarse
        prior = sum(mass for _, mass in words)
        scaled, physical = defaultdict(F), defaultdict(F)
        for x, mass in words:
            z = (x-left)/sigma
            assert 0 <= z < coarse/sigma
            for y, tail_mass in tail:
                w = mass*tail_mass/prior
                scaled[z+y] += w
                physical[x+sigma*y] += w
                restored[left+sigma*(z+y)] += prior*w
                wrong[left+sigma*(z+sigma*y)] += prior*w
        assert {left+sigma*z: w for z,w in scaled.items()} == physical
        # A tail bin maps to an interval of length sigma*tail_step.
        cmax, pmax = ceil(sigma*tail_step/final_step)+1, ceil(final_step/(sigma*tail_step))+1
        c_to_p, p_to_c = defaultdict(set), defaultdict(set)
        for z in scaled:
            c, d = floor(z/tail_step), floor((left+sigma*z)/final_step)
            c_to_p[c].add(d)
            p_to_c[d].add(c)
        assert max(map(len, c_to_p.values())) <= cmax and max(map(len, p_to_c.values())) <= pmax
        final_bits = bits(grouped(physical,final_step))
        mean_increment += float(prior)*(final_bits-bits(grouped(physical,coarse)))
        mean_final += float(prior)*final_bits
        delta = bits(grouped(physical,final_step))-bits(grouped(scaled,tail_step))
        assert -log2(pmax)-1e-12 <= delta <= log2(cmax)+1e-12
        strict_diff |= abs(delta)>1e-6
    assert direct == restored and wrong != restored and strict_diff
    out_fine = bits(grouped(direct,final_step))
    out_coarse = bits(grouped(direct,coarse))
    prefix_coarse = bits({i:sum(m for _,m in words) for i,words in rows.items()})
    assert out_fine-out_coarse+1e-12 >= mean_increment
    assert out_fine <= prefix_coarse+mean_final+1e-12
    print(f"{name}: actual restored law matches all {len(direct)} atoms across {len(rows)} prefix cells; "
          "applying the stopped dilation twice changes the law.")


def inverse_controls():
    inverse_coordinates("inverse units", F(3,10), F(1,2),F(1,8),F(1,32),
        [(F(x,13),F(w,11)) for x,w in [(-14,1),(-11,1),(-11,2),(-7,2),(0,2),(4,1),(8,2)]],
        [(F(x,17),F(w,8)) for x,w in [(-8,1),(-1,2),(0,2),(1,1),(9,2)]])
    inverse_coordinates("inverse units held-out", F(5,28), F(1,4),F(1,16),F(1,64),
        [(F(x,23),F(w,10)) for x,w in [(-8,1),(-6,2),(-3,1),(1,1),(3,2),(5,1),(9,2)]],
        [(F(x,19),F(w,9)) for x,w in [(-14,1),(-1,3),(0,1),(2,2),(8,2)]])


def prefix_ambiguity_control():
    # Fair X and fair Y, each at {0,1}, give X+Y=1 from two distinct cells of X.
    joint = {(i,j): F(1,4) for i in [0,1] for j in [0,1]}
    out = defaultdict(F)
    for (i,j), mass in joint.items():
        out[i+j] += mass
    assert list(out.values()) == [F(1,4),F(1,2),F(1,4)]
    bits = sum(float(w)*log2(1/float(w)) for w in out.values())
    assert bits == 1.5 < 2
    print("Ambiguous prefix control: revealing its coarse cell costs an extra 1/2 bit.")

def mean_rate_controls(q):
    persistent = 2*q*(1-q)
    previous = None
    for n in [4,16,64,256]:
        # In bits, H_n is the exact number of fair levels on this infinite rule path.
        # The iid environments with k fair levels have binomial probability.
        weights = [F(comb(n,k))*q**k*(1-q)**(n-k) for k in range(n+1)]
        assert sum(weights) == 1
        center = sum((F(k,n)*w for k,w in enumerate(weights)), F(0))
        assert center == q
        distance = sum(abs(F(k,n)-center)*w for k,w in enumerate(weights))
        assert distance**2 <= q*(1-q)/n
        if previous is not None:
            assert distance < previous
        previous = distance
    assert previous < persistent/8
    print(f"Mean rate q={q}: exact iid mean absolute error {float(previous):.8f} at n=256; "
          f"persistent error {float(persistent):.8f}.")

def prefix_surplus_controls():
    for label, shifts, p, erase in [
        ("ternary prefix", (F(0), F(2,3)), F(1,3), 0),
        ("ternary held-out", (F(-1,3), F(1,3)), F(3,5), 5),
    ]:
        nonzero = 0
        maximum = 0.0
        for j in range(3,17):
            k, s = 0, F(1)
            while s > F(1,2**j):
                k, s = k+1, s/3
            assert s <= F(1,2**j) < 3*s
            law = {F(0):F(1)}
            for u in range(k):
                nxt = defaultdict(F)
                choices = [(shifts[0],F(1))] if erase and u%erase==erase-1 else [(shifts[0],p),(shifts[1],1-p)]
                for x,w in law.items():
                    for digit,prob in choices:
                        nxt[x+digit/F(3**u)] += w*prob
                law = nxt
            rows = defaultdict(list)
            for x,w in law.items():
                rows[floor(x*2**j)].append(w)
            assert max(map(len,rows.values())) <= 2
            assert len({floor(x*2**(2*j)) for x in law}) == len(law)
            entropy = lambda masses: sum(float(w)*log2(1/float(w)) for w in masses)
            extra = entropy(law.values())-entropy([sum(row) for row in rows.values()])
            assert -1e-10 <= extra <= 1+1e-10
            nonzero += extra>1e-8
            maximum = max(maximum,extra)
        assert nonzero
        print(f"{label}: {nonzero}/14 positive fine-minus-coarse surpluses; maximum {maximum:.8f} bits, bound 1.")
    for n in [4**k for k in [2,3,4]]:
        # Make fair levels [4^k,2*4^k) and erase the others.
        def entropy_at(m):
            return sum(min(max(m-4**i,0),4**i) for i in range(8))
        residual = F(entropy_at(2*n)-2*entropy_at(n),n)
        assert residual > F(2,3)
    print("Nonstationary binary control: the normalized two-scale entropy budget exceeds 2/3 at all three checkpoints.")

def path_information_control(label, a, b, cutoff):
    # Two alternating binary laws. Compare independent samples with two
    # draws from the same uniform seed, repeated at every pair of positions.
    assert 0 < a < F(1,2) and 0 < b <= F(1,2)
    assert (1-a)*(1-b) > cutoff**2
    persistent = 1-max(a,b)
    def rows(p, width):
        return [(p**i*(1-p)**(width-i), comb(width,i))
                for i in range(width+1)]
    errors = []
    for width in [8,32,128]:
        threshold = cutoff**(2*width)
        bad = sum((u*v*i*j for u,i in rows(a,width) for v,j in rows(b,width)
                   if u*v > threshold), F(0))
        errors.append(bad)
    assert 0 < errors[-1] < errors[1] < errors[0] and errors[-1] < persistent/5
    print(f"{label}: iid bad-prefix probability {float(errors[0]):.7f} at 16 and "
          f"{float(errors[-1]):.8g} at 256; persistent lower bound {float(persistent):.4f}.")

def tick_control(label, lengths, flip, weights):
    total = 2*sum(w*l for w,l in zip(weights,lengths))
    law = {(r,i,s): w/total for r,(l,w) in enumerate(zip(lengths,weights))
           for i in range(l) for s in (False,True)}
    def advance(dist, reset=False):
        new = defaultdict(F)
        for (r,i,s), mass in dist.items():
            if i+1 < lengths[r]:
                new[r,i+1,s] += mass
            else:
                for t,w in enumerate(weights):
                    new[t,0,False if reset else s ^ flip[r]] += mass*w
        return dict(new)
    assert sum(law.values()) == 1 and advance(law) == law
    den = sum(v for (r,i,s),v in law.items() if i == 0 and not s)
    posterior = [law[r,0,False]/den for r in range(len(weights))]
    assert posterior == weights
    wrong = {(r,i,s): weights[r]/(2*lengths[r]) for r,i,s in law}
    assert advance(wrong) != wrong and advance(law,reset=True) != law
    if len(lengths) == 2 and lengths == [1,2] and flip == [True,False]:
        path = {(r,0,False): w for r,w in enumerate(weights)}
        for k in range(17):
            assert all(s == bool((k-i)%2) for (r,i,s),v in path.items() if v)
            path = advance(path)
    print(f"{label}: {len(law)} states; stationary tick law exact; "
          f"fresh positive probability {den}; fresh rule weights recovered.")


def stride_class_control(label, coords):
    from itertools import product
    from math import lcm
    stride = 2*lcm(*(l for lengths,_,_ in coords for l in lengths))
    coord_states, coord_rows = [], []
    for lengths,flips,q in coords:
        states = [(r,i,s) for r,l in enumerate(lengths) for i in range(l) for s in (False,True)]
        rows = {}
        for start in states:
            dist = {start:F(1)}
            for _ in range(stride):
                new = defaultdict(F)
                for (r,i,s),m in dist.items():
                    if i+1 < lengths[r]:
                        new[r,i+1,s] += m
                    else:
                        for t,w in enumerate(q):
                            new[t,0,s ^ flips[r]] += m*w
                dist = new
            assert sum(dist.values()) == 1
            rows[start] = dist
        coord_states.append(states)
        coord_rows.append(rows)
    states = list(product(*coord_states))
    hub = tuple((0,0,False) for _ in coords)
    edges = {s:{t for t in states if all(row[x].get(y,0) for row,x,y in zip(coord_rows,s,t))} for s in states}
    fresh = {x for x in states if all(i==0 and not sign for _,i,sign in x)}
    assert all(fresh <= edges[s] for s in fresh)
    def reachable(s):
        reached = {s}
        while True:
            more = reached.union(*(edges[v] for v in reached))
            if more == reached:
                return more
            reached = more
    cls = reachable(hub)
    assert all(reachable(s) == cls for s in cls) and not any(edges[s] & cls for s in set(states)-cls)
    powers = {s:{s} for s in cls}
    n = 0
    while not all(row==cls for row in powers.values()):
        assert n < len(cls)
        powers = {s:set().union(*(edges[u] for u in row)) for s,row in powers.items()}
        n += 1
    print(f"{label}: stride {stride}, {len(cls)}/{len(states)} reachable joint states; "
          f"all {len(fresh)} fresh positive tuples communicate in one stride; common buffer {n}.")


def marked_clock_control(label, lengths, flips, weights):
    from itertools import product
    from math import lcm
    stride = 2*lcm(*lengths)
    states = [(r,i,b) for r,l in enumerate(lengths) for i in range(l) for b in (False,True)]
    rows = {}
    for s in states:
        dist = {s:F(1)}
        for _ in range(stride):
            new = defaultdict(F)
            for (r,i,b),m in dist.items():
                if i+1 < lengths[r]:
                    new[r,i+1,b] += m
                else:
                    for t,w in enumerate(weights):
                        new[t,0,b ^ flips[r]] += m*w
            dist = new
        rows[s] = dist
    hub = (0,0,False)
    cls = set(rows[hub])
    assert all(set(rows[s]) == cls for s in cls)
    stationary_mass = sum(weights[r] for r,_,_ in cls)
    pi = {s:weights[s[0]]/stationary_mass for s in cls}
    a = min(rows[s][u]/pi[u] for s in cls for u in cls)/2
    assert 0 < a < 1
    anchor = (hub,hub)
    law = [1-a,a*pi[hub]*rows[hub][hub]]
    law.append(1-sum(law))
    kernel = {}
    for s in cls:
        tags = [defaultdict(F) for _ in law]
        for u,buffer_mass in rows[s].items():
            accept = a*pi[u]/buffer_mass
            for t,step_mass in rows[u].items():
                prob = buffer_mass*step_mass
                keep, erase = prob*accept, prob*(1-accept)
                assert keep+erase == prob
                tags[0][t] += erase
                tags[1 if (u,t)==anchor else 2][t] += keep
        assert [sum(k.values()) for k in tags] == law
        assert set(tags[1]) == {hub}
        kernel[s] = tags
    for word in product(range(3),repeat=3):
        continuation = {s:F(1) for s in cls}
        expected = F(1)
        for z in reversed(word):
            continuation = {s:sum(v*continuation[t] for t,v in kernel[s][z].items()) for s in cls}
            expected *= law[z]
        assert all(v == expected for v in continuation.values())
    shared = sum(buf*step*buf2*min(a*pi[u]/buf,a*pi[v]/buf2)
                 for u,buf in rows[hub].items() for t,step in rows[u].items() for v,buf2 in rows[t].items())
    assert shared > a*a
    print(f"{label}: {len(cls)} class states, 27 three-tag cylinders from each entrance; "
          f"accept twice independently {float(a*a):.8f}, reused uniform {float(shared):.8f}.")

def retirement_control(label, b, lengths, flips, offsets, word, initial_age, initial_sign):
    # Original renewal starts are measured from the left edge of the initial rule.
    starts = [0]
    orientation = [initial_sign]
    for r in word:
        starts.append(starts[-1]+lengths[r])
        orientation.append(orientation[-1]*(-1 if flips[r] else 1))
    rno = 0
    age = initial_age
    sign = initial_sign
    value = F(0)
    early_value = F(0)
    wrong_early, wrong_sign = 0, 0
    for j in range(starts[-1]-initial_age):
        r = word[rno]
        if age == 0:
            early_value += b**j*sign*offsets[r]
        if age+1 == lengths[r]:
            value += b**j*sign*b**(-age)*offsets[r]
            rno += 1
            sign *= (-1 if flips[r] else 1)
            age = 0
        else:
            age += 1
        idx = [h for h in range(len(word)) if starts[h+1] <= j+1+initial_age]
        expected = sum(orientation[h]*b**(starts[h]-initial_age)*offsets[word[h]] for h in idx)
        assert expected == value and len(idx) == rno
        wrong_early += early_value != expected
        reset = sum(initial_sign*b**(starts[h]-initial_age)*offsets[word[h]] for h in idx)
        wrong_sign += reset != expected
    assert wrong_early > 0 and wrong_sign > 0
    print(f"{label}: {starts[-1]-initial_age} exact unit prefixes; start-time control disagrees at "
          f"{wrong_early}, sign-reset control disagrees at {wrong_sign}.")

def renewal_reward_control(label, lengths, flip, q, rewards):
    from math import lcm
    states = [(r,i,s) for r,l in enumerate(lengths) for i in range(l) for s in (False,True)]
    stride = 2*lcm(*lengths)
    rate = sum(w*v for w,v in zip(q,rewards))/sum(qi*l for qi,l in zip(q,lengths))
    def potential(s):
        r,i,_ = s
        return rewards[r]-rate*(lengths[r]-i)
    def transition(s):
        r,i,b = s
        if i+1 < lengths[r]:
            return {(r,i+1,b):F(1)},F(0)
        return {(t,0,b ^ flip[r]):w for t,w in enumerate(q)},rewards[r]
    for s in states:
        row,reward = transition(s)
        assert reward+sum(v*potential(t) for t,v in row.items())-potential(s) == rate
    def drive(dist):
        total = F(0)
        for _ in range(stride):
            new = defaultdict(F)
            for s,w in dist.items():
                row,reward = transition(s)
                total += w*reward
                for t,v in row.items():
                    new[t] += w*v
            dist = new
        return dict(dist),total
    cls = drive({(0,0,False):F(1)})[0].keys()
    baseline = {s:q[s[0]] for s in cls}
    den = sum(baseline.values())
    baseline = {s:w/den for s,w in baseline.items()}
    after,total = drive(baseline)
    assert after == baseline and total == stride*rate
    fresh = {(r,0,False):w for r,w in enumerate(q)}
    assert drive(fresh)[1] != total
    print(f"{label}: all {len(states)} one-step reward balances hold; {stride}-tick class reward {total}; "
          f"fresh-state expectation {drive(fresh)[1]}.")

def retained_scalar_control(label, ratio, buffer, payload, keep, rows):
    # Each outcome is a signed physical displacement and its conditional weight.
    width = buffer + payload
    assert len(rows) == width * len(keep)
    assert all(sum((p for _, p in row), F(0)) == 1 for row in rows)
    indices = [t for t in range(len(rows)) if keep[t // width] and t % width >= buffer]
    physical, projected, compressed = defaultdict(F), defaultdict(F), defaultdict(F)
    for outcome in product(*rows):
        prob = F(1)
        for _, p in outcome:
            prob *= p
        physical[sum((ratio**t * outcome[t][0] for t in indices), F(0))] += prob
    for outcome in product(*(rows[t] for t in indices)):
        prob = F(1)
        for _, p in outcome:
            prob *= p
        seen = dict(zip(indices, outcome))
        total = sum((ratio**(m*width) * ratio**buffer *
                     sum((ratio**i * seen[m*width+buffer+i][0] for i in range(payload)), F(0))
                     for m, marked in enumerate(keep) if marked), F(0))
        projected[total] += prob
        compressed[sum((ratio**i*a for i, (a, _) in enumerate(outcome)), F(0))] += prob
    assert physical == projected and sum(physical.values()) == 1
    assert physical != compressed
    print(f"{label}: all {len(physical)} retained scalar atoms and masses match. "
          f"Compressing the physical clock changes the law.")

def stationary_window_control(label, mod_x, mod_y, dx, dy, length):
    # A finite rotation with three phases. The third phase equals the sum
    # of the first two modulo one. Its conditional binary digit has entropy
    # one bit exactly when its two translations occupy different unit cells.
    period = mod_x * mod_y
    rewards = []
    for j in range(period):
        x, y = ((dx*j) % mod_x)*mod_y, ((dy*j) % mod_y)*mod_x
        third = (x+y) % period
        right = 4*period + 24*x + 2*y + third
        rewards.append(int(right >= 16*period))
    average = F(sum(rewards),period)
    assert 0 < average < 1
    doubled = rewards + rewards
    prefix = [0]
    for v in doubled:
        prefix.append(prefix[-1]+v)
    for j in range(period):
        assert prefix[j+period]-prefix[j] == prefix[period]
    tol = F(1,4)
    bad = sum(F(prefix[j+length]-prefix[j],length) < average-tol for j in range(period))
    actual = F(bad,period)
    iid_bound = 1/(length*tol**2)
    assert actual > iid_bound
    frozen = F(rewards.count(0),period)
    assert frozen > 0 and average > tol
    print(f"{label}: {period} starting phases, true short-window loss probability "
          f"{float(actual):.5f} exceeds iid bound {float(iid_bound):.5f}; "
          f"one full cycle has zero loss; frozen-phase loss {float(frozen):.5f}.")

def dependent_selector_rate(label, base, phase_weight, letter_weight, selected, steps):
    # The next selector uses one of the same two phase bits. Letter draws
    # remain independent after fixing the source path.
    weights = [1-phase_weight, phase_weight]
    mark_mean = weights[selected[0]]*weights[selected[1]]
    digit_bits = -sum(float(c)*log2(float(c)) for c in (1-letter_weight, letter_weight))
    observed = 0.0
    adjacent = F(0)
    for path in product(range(2), repeat=steps+1):
        phase_mass = phase_weight**sum(path)*(1-phase_weight)**(len(path)-sum(path))
        marks = [path[t:t+2] == selected for t in range(steps)]
        if marks[0] and marks[1]:
            adjacent += phase_mass
        atoms = {0: F(1)}
        for t, mark in enumerate(marks):
            if not mark:
                continue
            place = base**(steps-1-t)
            sign = -1 if path[t] else 1
            out = defaultdict(F)
            for z, mass in atoms.items():
                out[z] += mass*(1-letter_weight)
                out[z+sign*place] += mass*letter_weight
            atoms = out
        assert sum(atoms.values()) == 1
        # The physical digit is z/base**(steps-1). Observe its own cells.
        coarse = defaultdict(F)
        fine = defaultdict(F)
        for z, mass in atoms.items():
            coarse[floor(F(z,base**(steps-1))*base**steps)] += mass
            fine[floor(F(z,base**(steps-1))*base**(2*steps))] += mass
        assert sorted(coarse.values()) == sorted(fine.values())
        bits = -sum(float(c)*log2(float(c)) for c in coarse.values())
        observed += float(phase_mass)*bits
    actual = observed/(steps*log2(base))
    predicted = float(mark_mean)*digit_bits/log2(base)
    assert abs(actual-predicted) < 1e-11
    assert adjacent != mark_mean**2
    print(f"{label}: observed finite scalar rate {actual:.8f}, predicted "
          f"{predicted:.8f}; adjacent marks {adjacent}, iid control {mark_mean**2}.")


def gradient_phase_control(label, boxes):
    # Freeze the phase distribution obtained from an independent input copy.
    # Coupling that same phase to the tested gradient forces cancellation.
    gradients = [tuple(1/F(x) for x in v) for v in product(*boxes)]
    phases = [sum(e[:-1])/e[-1] for e in gradients]
    width = F(1,500)
    independent = sum(abs(sum(e[:-1])-theta*e[-1]) < width for theta in phases for e in gradients)
    coupled = sum(abs(sum(e[:-1])-theta*e[-1]) < width for theta, e in zip(phases, gradients))
    prob = F(independent,len(phases)*len(gradients))
    assert coupled == len(gradients) and 0 < prob < F(1,4)
    print(f"{label}: independent phase near-cancellation {prob}, gradient-coupled phase 1.")


def main():
    # An erasure, negative translations, unequal weights, exact coincidences
    # and distinct translations sharing a cell occur in the fixed rule path.
    dup = [(F(-1, 8), F(i, 72)) for i in range(1, 9)]
    mixed = dup + [(F(-1, 8)+F(1, 64), F(1, 8)), (F(3, 4), F(3, 8))]
    spread = [(F(j, 16), F(1, 16)) for j in range(-8, 8)]
    check("primary", F(1, 16), 1, [mixed, [(F(0), F(1))], spread, spread])
    dup2 = [(F(2, 13), F(1, 12))]*6
    other = [(F(-5, 7), F(1, 6)), (F(3, 11), F(1, 3))] + dup2
    wide = [(F(j, 13), F(1, 11)) for j in range(-5, 6)]
    check("held-out", F(1, 13), 1, [other, wide, [(F(-1, 19), F(1))], wide])
    component_controls()
    clock_controls()
    window_controls(F(1, 2))
    window_controls(F(2, 5))
    inverse_controls()
    prefix_ambiguity_control()
    mean_rate_controls(F(1,2))
    mean_rate_controls(F(2,5))
    prefix_surplus_controls()
    path_information_control("conditional path", F(1,4), F(1,2), F(3,5))
    path_information_control("conditional path held-out", F(1,5), F(1,3), F(5,8))
    tick_control("signed lattice clock", [1,2], [True,False], [F(1,3),F(2,3)])
    tick_control("clock held-out", [2,3,5], [False,True,True], [F(1,7),F(2,7),F(4,7)])
    stride_class_control("signed group", [([1,2],[True,False],[F(1,3),F(2,3)]),([1,3],[False,True],[F(2,5),F(3,5)])])
    stride_class_control("stride group held-out", [([2,3],[True,False],[F(2,7),F(5,7)]),([2,4],[False,True],[F(1,4),F(3,4)])])

    marked_clock_control("marked signed clock", [1,2], [True,False], [F(1,3),F(2,3)])
    marked_clock_control("marked clock held-out", [2,3], [False,True], [F(2,7),F(5,7)])

    retirement_control("retiring tick",F(1,2),[1,3],[True,False],[F(2,7),-F(3,5)],[1,0,0,1,0,1],2,-1)
    retirement_control("retiring tick held-out",F(2,3),[2,1,4],[True,False,True],[-F(1,5),F(5,13),F(3,8)],[0,2,1,1,0,2],1,1)

    renewal_reward_control("reward balance",[1,2],[True,False],[F(1,3),F(2,3)],[F(2),F(3)])
    renewal_reward_control("reward held-out",[2,3],[False,True],[F(2,7),F(5,7)],[F(5,2),F(1)])

    two = [(F(-1, 3), F(1, 4)), (F(2, 5), F(3, 4))]
    three = [(F(0), F(1, 5)), (F(0), F(1, 5)), (F(1, 7), F(3, 5))]
    idle = [(F(0), F(1))]
    retained_scalar_control("retained scalar", F(1, 4), 1, 2, [True, False, True],
                            [two, three, two, idle, two, idle, three, two, idle])
    retained_scalar_control("retained scalar held-out", F(2, 5), 2, 1, [False, True, True, False],
                            [three, idle, two, two, three, two, idle, two, three, idle, three, idle])

    stationary_window_control("dependent phase rotation", 1009, 5, 1, 2, 100)
    stationary_window_control("phase rotation held-out", 809, 7, 2, 3, 80)
    dependent_selector_rate("overlapping selectors", 4, F(1,2), F(1,2), (1,1), 8)
    dependent_selector_rate("selector held-out", 3, F(2,5), F(1,3), (0,1), 9)
    gradient_phase_control("independent reciprocal", [range(2,8),range(3,10)])
    gradient_phase_control("reciprocal held-out", [range(2,6),range(3,7),range(5,9)])


if __name__ == "__main__":
    main()
