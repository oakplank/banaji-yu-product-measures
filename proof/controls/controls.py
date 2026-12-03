"""Exact checks of the signed completion convention, on words before and after disclosure."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb, cos, exp, floor, log, pi, prod, sin, sqrt


def compose(f, g):
    a, t = f
    b, u = g
    return a*b, t + a*u


def affine(maps, word):
    f = (F(1), F(0))
    for letter in word:
        f = compose(f, maps[letter])
    return f


def labels(maps, n, q):
    by_type = defaultdict(list)
    for w in product(range(len(maps)), repeat=n):
        by_type[tuple(sorted(w))].append(w)
    fibers = defaultdict(list)
    rankless = defaultdict(list)
    exact = 0
    tested_buckets = 0
    for kind, words in by_type.items():
        data = {w: affine(maps, w) for w in words}
        slopes = {a for a, _ in data.values()}
        assert len(slopes) == 1
        exact += len(words) - len(set(data.values()))
        cells = {w: floor(t/abs(a)) for w, (a, t) in data.items()}
        size, next_rank = Counter(cells.values()), Counter()
        groups = defaultdict(list)
        for cell, count in size.items():
            groups[cell % q, count.bit_length()-1].append(count)
        for counts in groups.values():
            choices_at_rank = [sum(m > j for m in counts) for j in range(max(counts))]
            for limit in {0, *choices_at_rank}:
                low = sum(a for a in choices_at_rank if a <= limit)
                assert len(counts)*low <= 2*limit*sum(counts)
                tested_buckets += 1
        for w in words:
            k = cells[w]
            label = (kind, k % q, size[k].bit_length()-1)
            rankless[label].append(w)
            fibers[label + (next_rank[k],)].append(w)
            next_rank[k] += 1
    witness = next((u, v) for words in rankless.values() for u, v in combinations(words, 2)
                   if affine(maps, u) == affine(maps, v))
    assert exact and witness[0] != witness[1]
    assert sum(map(len, fibers.values())) == len(maps)**n
    for words in fibers.values():
        for u, v in combinations(words, 2):
            a, t = affine(maps, u)
            b, s = affine(maps, v)
            assert a == b and abs(t-s) >= (q-1)*abs(a)
    return sorted((ws for ws in fibers.values() if len(ws) > 1),
                  key=lambda ws: (-len(ws), ws)), exact, witness, tested_buckets


def finite_cover_check(maps, n):
    # Full weighted prefix measure on the original words, with a fixed legal tail.
    # Its atoms can coincide. Check each union of the h most occupied grid cells.
    weights = [F(1, 2), F(1, 3), F(1, 6)]
    points = Counter()
    for w in product(range(len(maps)), repeat=n):
        a, t = affine(maps, w)
        points[a*F(3, 2)+t] += prod(weights[j] for j in w)
    assert sum(points.values()) == 1
    r = F(1, 64)
    close_pair_mass = sum(m*v for x, m in points.items() for y, v in points.items() if abs(x-y) < r)
    bins = Counter()
    for x, m in points.items():
        bins[floor(x/r)] += m
    mass = F(0)
    wrong = False
    for number, m in enumerate(sorted(bins.values(), reverse=True), start=1):
        mass += m
        assert mass**2 <= number*close_pair_mass
        wrong |= mass**2 > close_pair_mass
    assert wrong
    return len(bins)


def ticks(a):
    b = abs(a)
    assert b.numerator == 1 and b.denominator & (b.denominator-1) == 0
    return b.denominator.bit_length()-1


def sample(name, maps, n, initial_age, stride):
    # The ambient interval [1,2] is forward invariant. Its diameter is 1.
    for a, t in maps:
        assert all(1 <= t + a*x <= 2 for x in (1, 2))
    choices, repeats, witness, bucket_tests = labels(maps, n, 5)
    cover_tests = finite_cover_check(maps, n)
    assert len(choices) >= 2
    thin = [(0, 2), (2, 2), (2, 0)]
    rules = [(thin[j], choices[j % len(choices)]) for j in range(3)]
    lengths = [ticks(affine(maps, u + ws[0])[0]) for u, ws in rules]
    starts = [0, lengths[0], sum(lengths[:2])]
    assert 0 < initial_age < lengths[0]
    empty = partial = False
    last_count = 0
    pairs = 0
    wrong_sign = False
    for m in range(1, (sum(lengths) - initial_age + stride-1)//stride+1):
        h = m*stride + initial_age
        count = sum(start+d <= h for start, d in zip(starts, lengths))
        empty |= last_count == count
        partial |= 0 < count < 3 and starts[count-1]+lengths[count-1] < h
        last_count = count
        pts = []
        for history in product(*(ws for _, ws in rules[:count])):
            thick = defective = F(0)
            f, initial_sign = (F(1), F(0)), -1
            for (u, _), w in zip(rules, history):
                b, _ = affine(maps, u)
                _, t = affine(maps, w)
                thick += initial_sign * 2**initial_age * f[0]*b*t
                defective += initial_sign * 2**initial_age * abs(f[0])*b*t
                f = compose(f, affine(maps, u+w))
            x = f[1] + f[0]*F(11, 7)
            pts.append((history, thick, defective, x, f[0]))
        for a, b in combinations(pts, 2):
            assert a[4] == b[4] and a[0] != b[0]
            diff = -2**initial_age*(a[3]-b[3])
            assert a[1]-b[1] == diff
            assert abs(diff) >= 2**initial_age*abs(a[4]) >= F(1, 2**(m*stride))
            wrong_sign |= a[2]-b[2] != diff
            pairs += 1
    assert empty and partial and wrong_sign and pairs > 0
    # Swapping two histories in identical coordinates collides at the diagonal coefficient.
    u, v = pts[:2]
    assert u[1]+v[1] == v[1]+u[1] and u[1]+2*v[1] != v[1]+2*u[1]
    print(f"{name}: {len(maps)**n} thick words, {repeats} exact repeats within type, "
          f"rankless duplicate {witness}, block ticks {lengths}, age {initial_age}, "
          f"stride {stride}, {pairs} legal pairs at the tested cuts; "
          "rankless, missing-sign and diagonal controls detected.")
    print(f"{name}: {bucket_tests} exact branch-threshold checks, {cover_tests} weighted "
          "short-interval covers; omitting the cover size failed.")


def natural_scale_obstruction():
    # P uses two copies of the increasing left half and one reflected right half.
    # Their weights are 1/4, 1/4, 1/2. (P+P²)/2 adds legal unequal ratios and keeps
    # the uniform law on [1,2]. Both factors therefore have correlation dimension 1.
    left, right = (F(1, 2), F(1, 2)), (F(-1, 2), F(5, 2))
    primitive = [left, left, right]
    maps = primitive + [compose(a, b) for a, b in product(primitive, repeat=2)]
    assert maps[0] == maps[1] and abs(maps[-1][0]) == F(1, 4)
    cells = defaultdict(list)
    for rs in combinations(range(12), 6):
        remaining = set(range(12)) - set(rs)
        for duplicate in remaining:
            w = tuple(2 if j in rs else int(j == duplicate) for j in range(12))
            a, t = affine(maps, w)
            assert a == F(1, 2**12)
            cells[floor(t / a)].append((w, t))
    assert len(cells) == 924 and all(len(words) == 6 for words in cells.values())
    # All 5,544 word identities entered the label construction before rank zero was taken.
    fibers = defaultdict(list)
    for cell, words in cells.items():
        for rank, (w, t) in enumerate(sorted(words)):
            fibers[cell % 5, 2, rank].append(t)
    retained = max((vals for (res, bucket, rank), vals in fibers.items() if rank == 0),
                   key=len)
    thin_scale = affine(maps, (0, 2))[0]
    grid = F(1, 2**14)
    e = F(2, 3), F(8191, 10007)
    points = sorted(thin_scale * (e[0]*u + e[1]*v) for u, v in product(retained, repeat=2))
    smallest = min(y-x for x, y in zip(points, points[1:]))
    assert 0 < smallest < grid
    assert len(points) > 2**14 and points[-1]-points[0] <= F(1, 2)
    print(f"two active coordinates: 5544 raw words, 924 physical words before residue/rank; "
          f"{len(retained)} retained per coordinate, {len(points)} distinct projected histories; "
          f"minimum gap {smallest} < natural grid {grid}. Repeating this legal rule gives "
          f"{len(points)}^m histories in a bounded interval at grid 1/{2**14}^m.")


def markov_extraction(name, k, pi, buffer, payload):
    """Exact payload and erasure probabilities, starting from both boundary states."""
    states = range(2)
    assert all(sum(row) == 1 for row in k)
    assert all(sum(pi[s]*k[s][t] for s in states) == pi[t] for t in states)
    power = [[F(s == t) for t in states] for s in states]
    for _ in range(buffer):
        power = [[sum(power[s][u]*k[u][t] for u in states) for t in states] for s in states]
    a = min(power[s][t]/pi[t] for s in states for t in states)
    assert 0 < a < 1
    words = list(product(states, repeat=payload+1))
    tags = [None, *words]
    cut = {z: [[F(0) for t in states] for s in states] for z in tags}
    weights = {None: 1-a}
    constant_fails = False
    for w in words:
        likelihood = prod(k[i][j] for i, j in zip(w, w[1:]))
        target = a*pi[w[0]]*likelihood
        weights[w] = target
        for s in states:
            m = power[s][w[0]]*likelihood
            accept = target/m
            assert 0 < accept <= 1
            # Recover each buffer path separately, including its intermediate states.
            subtotal = F(0)
            for inner in product(states, repeat=buffer-1):
                prefix = (s, *inner, w[0])
                joint = prod(k[i][j] for i, j in zip(prefix, prefix[1:]))*likelihood
                kept, erased = joint*accept, joint*(1-accept)
                assert kept + erased == joint and min(kept, erased) >= 0
                cut[w][s][w[-1]] += kept
                cut[None][s][w[-1]] += erased
                subtotal += joint
            assert subtotal == m
            constant_fails |= a*m != target
    assert sum(weights.values()) == 1 and constant_fails
    checked = 0
    for s in states:
        for z in product(tags, repeat=3):
            dist = [F(j == s) for j in states]
            for label in z:
                dist = [sum(dist[j]*cut[label][j][t] for j in states) for t in states]
            assert sum(dist) == prod(weights[label] for label in z)
            checked += 1
    print(f"Markov {name}: buffer {buffer}, payload {payload}, acceptance {a}; "
          f"all {checked} three-label cylinders match the iid law, from both starts. "
          "Every raw path mass restored; constant acceptance failed.")


def real_clock_path(name, maps, n, age_factor, stride_factor):
    """Compare moving-step digits with original affine composition at real times.

    Time is represented by its exponential. This keeps every test and
    every boundary comparison exact, including the prescribed residual age.
    """
    families, _, _, _ = labels(maps, n, 5)
    assert all(1 <= a*x+t <= 2 for a, t in maps for x in (1, 2))
    rules = []
    for j, family in enumerate(families[:3]):
        negative = j != 1
        # The thin pair has a disclosed sign. The thick word type fixes its own sign.
        thin = next(u for u in product(range(len(maps)), repeat=2)
                    if (affine(maps, u+family[0])[0] < 0) == negative)
        rules.append((thin, family))
    assert len(rules) == 3
    paths = [[family[0] for _, family in rules],
             [family[0] if j == 0 else family[-1] for j, (_, family) in enumerate(rules)]]
    slopes = [affine(maps, u+family[0])[0] for u, family in rules]
    ends = [1/prod(abs(a) for a in slopes[:j+1]) for j in range(len(rules))]
    assert 1 < age_factor < ends[0] and 1 < stride_factor
    # A cut at the exact first completion includes the retiring first rule.
    assert sum(y <= ends[0] for y in ends) == 1 and sum(y < ends[0] for y in ends) == 0
    sign0, tail = -1, F(9, 7)
    physical = [(F(1), F(0)) for _ in paths]
    totals = [F(0), F(0)]
    signless = [F(0), F(0)]
    retired, j, empty, premature, after_difference = 0, 0, 0, False, 0
    while retired < len(rules):
        start_factor = age_factor*stride_factor**j
        stop_factor = start_factor*stride_factor
        cut = sum(y <= stop_factor for y in ends)
        started = sum(y < stop_factor for y in [F(1), *ends[:-1]])
        premature |= started != cut
        empty += retired == cut
        previous = prod(slopes[:retired], start=F(1))
        local_age = start_factor*abs(previous)
        assert local_age >= 1
        for h, path in enumerate(paths):
            local = F(1)
            digit = F(0)
            for i in range(retired, cut):
                thin = rules[i][0]
                a, _ = affine(maps, thin)
                _, t = affine(maps, path[i])
                digit += sign0*(1 if previous > 0 else -1)*local_age*local*a*t
                signless[h] += sign0*age_factor*abs(physical[h][0])*a*t
                physical[h] = compose(physical[h], affine(maps, thin+path[i]))
                local *= slopes[i]
            totals[h] += digit/stride_factor**j
        endpoints = [a*tail+t for a, t in physical]
        gap = sign0*age_factor*(endpoints[0]-endpoints[1])
        assert totals[0]-totals[1] == gap
        if cut >= 2:
            assert abs(gap) >= age_factor*abs(physical[0][0]) >= 1/stride_factor**(j+1)
            after_difference += 1
        j, retired = j+1, cut
    assert empty and premature and after_difference and signless[0]-signless[1] != gap
    print(f"{name}: true signed endpoint difference {gap}, age factor {age_factor}, "
          f"{j} physical steps, {empty} empty. Starting a word early, losing its sign, "
          "and excluding the exact completion boundary each failed.")


def ranked_mean_control(name, sizes, type_weights):
    """Test rank cost with exact cell, label and raw word probabilities."""
    raw = []
    cell_mass = {}
    disclosed = Counter()
    classes = set()
    for group, (buckets, total) in enumerate(zip(sizes, type_weights)):
        cells = [m for multiplicity, population in buckets for m in [multiplicity]*population]
        per_word = total/sum(cells)
        for cell, m in enumerate(cells):
            cell_mass[group, cell] = per_word*m
            for rank in range(m):
                bucket = m.bit_length()-1
                key = group, 0, bucket, rank
                classes.add(key[:3])
                raw.append((per_word, key, m))
                disclosed[key] += 1
    assert sum(cell_mass.values()) == sum(p for p, _, _ in raw) == 1
    kraft = sum(F(1, m*disclosed[key]) for _, key, m in raw)
    entropy = -sum(float(p)*log(float(p)) for p in cell_mass.values())
    retained = sum(float(p)*log(disclosed[key]) for p, key, _ in raw)
    loss = entropy-retained
    assert 0 < kraft <= 2*len(classes)
    assert loss <= log(float(kraft))+1e-10
    assert loss > log(2*len(type_weights))
    print(f"{name}: {len(raw)} raw words, inverse-count sum {kraft}, charge {2*len(classes)}, "
          f"actual entropy loss {loss:.7f} nats. Dropping the bucket count failed.")


def matched_collision_control(name, split, depth, h):
    """Compare two original word samples with the known continuous difference law."""
    left = (split, 1-split)
    right = (-(1-split), 3-split)
    primitive = [left, left, right]
    raw = [split/3, 2*split/3, 1-split]
    maps = primitive+[compose(a, b) for a,b in product(primitive, repeat=2)]
    weights = [p/2 for p in raw]+[a*b/2 for a,b in product(raw, repeat=2)]
    assert sum(weights) == 1
    # The two branch lengths are their combined weights. The repeated one-step
    # kernel, and its equal mixture with the one-step kernel, preserve Uniform[1,2].
    assert (left[1]+left[0],left[1]+2*left[0]) == (1,1+split)
    assert (right[1]+2*right[0],right[1]+right[0]) == (1+split,2)
    classes = defaultdict(list)
    types = defaultdict(list)
    for word in product(range(len(maps)), repeat=depth):
        a, t = affine(maps, word)
        if abs(a) <= h:
            interval = sorted((t+a,t+2*a))
            mass = prod(weights[i] for i in word)
            g = tuple(sorted(word))
            classes[g,floor(t/abs(a))].append((mass, *interval))
            types[g].append((mass, *interval))
    r = 5*h
    assert 0 < r < 1
    def span(group):
        return max(row[2] for row in group)-min(row[1] for row in group)
    assert all(span(group) < r for group in classes.values())
    assert any(span(group) > r for group in types.values())
    collision = sum(sum(row[0] for row in group)**2 for group in classes.values())
    continuous = 2*r-r*r
    assert 0 < collision <= continuous
    good = sum(row[0] for group in classes.values() for row in group)
    assert 0 < good < 1
    print(f"{name}: actual matched-cell collision {collision}, continuous close-pair "
          f"mass {continuous} at radius {r}, good word mass {good}. Dropping the cell failed.")


def occupation_control(name, lengths, weights, flips, steps):
    """Each microcell is an equal-length interval of continuous physical ages."""
    mean = sum(length*weight for length, weight in zip(lengths, weights))
    cells = [(r, age, sign) for r, length in enumerate(lengths)
             for age in range(length) for sign in (0, 1)]
    palm = {state: weights[state[0]]/(2*mean) for state in cells}
    uniform_rule = {state: weights[state[0]]/(2*lengths[state[0]]) for state in cells}
    fixed_sign = {state: 2*palm[state] for state in cells if state[2] == 0}

    def advance(law, ticks):
        for _ in range(ticks):
            result = defaultdict(F)
            for (r, age, sign), mass in law.items():
                if age+1 < lengths[r]:
                    result[r, age+1, sign] += mass
                else:
                    for s, weight in enumerate(weights):
                        result[s, 0, sign ^ flips[r]] += mass*weight
            law = dict(result)
        return law

    assert sum(palm.values()) == sum(uniform_rule.values()) == sum(fixed_sign.values()) == 1
    assert advance(palm, steps) == palm
    fresh_bias = sum(abs(advance(uniform_rule, 1).get(cell, 0)-value)
                     for cell, value in uniform_rule.items())/2
    wrong = advance(fixed_sign, steps)
    sign_bias = sum(abs(wrong.get(cell, 0)-fixed_sign.get(cell, 0)) for cell in cells)/2
    assert fresh_bias > 0 and sign_bias > 0
    print(f"{name}: all {len(cells)} physical cells invariant after {steps} ticks; "
          f"incorrect current rule weights and fixed signs give total variation "
          f"{fresh_bias} and {sign_bias}.")


def cadence_control(name, period, width, stride):
    """Compare raw moving-orbit samples with the integrated covariance formula."""
    H, width = F(period), F(width)
    assert 0 < width <= H/2

    def conditional(n, t):
        times = [(stride*j+offset)*t for j in range(n) for offset in (0, 1)]
        points = sorted({F(0), H, *[(edge-v) % H for v in times for edge in (0, width)]})
        result = F(0)
        for left, right in zip(points, points[1:]):
            x = (left+right)/2
            events = [int((x+v) % H < width) for v in times]
            diff = sum(events[::2])-sum(events[1::2])
            result += (right-left)/H*F(diff*diff, n*n)
        return result

    def integrated_raw(n):
        # The conditional second moment is affine between crossings of cell edges.
        slopes = [stride*j+offset for j in range(n) for offset in (0, 1)]
        cuts = {F(1), F(2)}
        for a in slopes:
            for b in slopes:
                if a <= b:
                    continue
                d = a-b
                for e in (-width, F(0), width):
                    for k in range(floor((d-e)/H), floor((2*d-e)/H)+2):
                        t = (k*H+e)/d
                        if 1 < t < 2:
                            cuts.add(t)
        cuts = sorted(cuts)
        return sum((b-a)*conditional(n, (a+b)/2) for a,b in zip(cuts,cuts[1:]))

    def primitive(v):
        j, r = divmod(v, H)
        # Autocorrelation is triangular on the two edges and zero in the middle.
        return j*width*width/H + (width*min(width,r)-min(width,r)**2/2
                                 +max(F(0), r-(H-width))**2/2)/H

    def average(k):
        return (primitive(2*k)-primitive(k))/k if k else width/H

    def variance(n):
        out = n*2*(average(0)-average(1))
        for k in range(1, n):
            j = stride*k
            out += 2*(n-k)*(2*average(j)-average(j-1)-average(j+1))
        return out/(n*n)

    small, large = variance(4), variance(128)
    assert small == integrated_raw(4)
    fixed = conditional(4, F(1))
    assert fixed == conditional(128, F(1))
    assert 0 < large < small < fixed
    for k in range(1, 128):
        assert abs(average(k+1)-average(k)) <= 4*width/(H*(k+1))
    print(f"{name}: exact integrated mean-square discrepancy {small} at four samples, "
          f"{float(large):.9f} at 128. Fixed resonant cadence stays at {fixed}.")


def conditional_swap_control(name, maps, weights, thin, spacing):
    candidates = [i for i, pair in enumerate(thin)
                  if i % spacing == 0 and set(pair) == {0, 1}]
    assert len(candidates) >= 4
    # Replacing the two orders by a fresh fair coin preserves their iid masses.
    original, reconstructed = Counter(), Counter()
    for pair in product(range(len(maps)), repeat=2):
        mass = weights[pair[0]] * weights[pair[1]]
        original[pair] += mass
        if set(pair) == {0, 1}:
            reconstructed[(0, 1)] += mass / 2
            reconstructed[(1, 0)] += mass / 2
        else:
            reconstructed[pair] += mass
    assert original == reconstructed and sum(original.values()) == 1
    commutator = affine(maps, (1, 0))[1] - affine(maps, (0, 1))[1]
    assert commutator != 0
    charge = F(3, 4)
    for thick in [[(i % len(maps),) for i in range(len(thin))],
                  [((i+1) % len(maps), i % len(maps)) for i in range(len(thin))]]:
        prefix_slope = F(1)
        coefficients = []
        for i, (pair, word) in enumerate(zip(thin, thick)):
            if i in candidates:
                coefficients.append(commutator * prefix_slope)
            prefix_slope *= affine(maps, pair + word)[0]
        assert all(4*abs(b) <= abs(a) for a, b in zip(coefficients, coefficients[1:]))
        points, reciprocals = {}, []
        for bits in product((0, 1), repeat=len(candidates)):
            flips = dict(zip(candidates, bits))
            word = []
            for i, (pair, payload) in enumerate(zip(thin, thick)):
                chosen = ((1, 0) if flips[i] else (0, 1)) if i in flips else pair
                word.extend(chosen + payload)
            scale, shift = affine(maps, word)
            x = shift + scale * F(3, 2)
            assert 1 <= x <= 2
            points[bits] = x
            reciprocals.append(charge / x)
        for (u, x), (v, z) in combinations(points.items(), 2):
            first = next(i for i in range(len(u)) if u[i] != v[i])
            assert 3*abs(x-z) >= 2*abs(coefficients[first])
            assert abs(charge/x-charge/z) >= charge*abs(x-z)/4
        reciprocals.sort()
        diameter = charge * abs(coefficients[-1]) / 7
        assert all(z-x > diameter for x, z in zip(reciprocals, reciprocals[1:]))
        fair_mass = F(1, len(points))
        assert fair_mass == F(1, 2**len(candidates)) < 1
        # If the realized swaps are revealed, an interval around the result has mass one.
        revealed = [charge/x for u, x in points.items() if u == tuple(i % 2 for i in range(len(candidates)))]
        center = revealed[0]
        revealed_mass = F(sum(abs(x-center) <= diameter/2 for x in revealed), len(revealed))
        assert revealed_mass == 1 and revealed_mass > fair_mass
    print(f"{name}: {len(candidates)} undisclosed fair swaps, {len(points)} actual reciprocal "
          f"values under each of two thick histories, maximum interval mass {fair_mass}. "
          "Revealing realized swaps raises the mass to one.")


def heavy_flag_control(name, radix, heavy, direction):
    # Digit zero is heavy. All other raw words have equal probability.
    light_count = (radix - 4) // 2
    light_mass = (1-heavy) / light_count
    cutoff = radix ** (-2/3)
    assert light_mass < cutoff < heavy
    entropy = -float(heavy)*log(float(heavy)) - light_count*float(light_mass)*log(float(light_mass))
    assert entropy > 2/3*log(radix)
    upper = float(heavy)*(2/3)*log(radix) + float(1-heavy)*log((light_count+1)/float(1-heavy))
    assert entropy <= upper
    def many_flags(n):
        return sum(F(comb(n, i)) * heavy**i * (1-heavy)**(n-i) for i in range(n+1)
                   if F(i, n) > heavy+F(1, 8))
    assert 0 < many_flags(256) < many_flags(64) < F(1, 8)
    smallest = None
    for offset in (-1, 0, 1):
        digits = [32*direction*j+offset*((7*j+3) % 5-2) for j in range(light_count+1)]
        counts = Counter((d // 16) for d in digits[1:])
        assert max(counts.values()) == 1
        for flags in ((1,1,1,1), (1,0,1,1), (0,1,1,0)):
            # Units are 1/(16*radix**4), so interval length four is 1/(4*radix**4).
            vals = [0]
            for light in flags:
                options = digits[1:] if light else digits[:1]
                vals = [x*radix+y for x in vals for y in options]
            vals.sort()
            min_gap = min(y-x for x, y in zip(vals, vals[1:]))
            assert min_gap > 4
            smallest = min_gap if smallest is None else min(smallest, min_gap)
            assert F(1, len(vals)) == F(1, light_count**sum(flags))
    assert heavy**4 > F(1, light_count**3)
    print(f"{name}: normalized entropy {entropy/log(radix):.5f}, heavy mass {heavy}, "
          f"moving heavy-flag excess probability {float(many_flags(64)):.6f} at 64 to "
          f"{float(many_flags(256)):.9f} at 256. All three perturbed charts gave maximum "
          f"four-step interval mass 1/{light_count} per light step. Undisclosed all-heavy "
          f"mass {heavy**4} exceeds {F(1, light_count**3)}.")


def local_information_control(name, reference, changed, masses):
    # Physical distances are measured in units of one master mesh cell.
    assert sum(masses) == 1 and all(abs(a-b) <= 1 for a, b in zip(reference, changed))
    def cell_mass(positions):
        return [sum(p for z, p in zip(positions, masses) if floor(z) == floor(x)) for x in positions]
    original = cell_mass(reference)
    physical = cell_mass(changed)
    local = [sum(p for z, p in zip(reference, masses) if abs(x-z) <= 3) for x in reference]
    assert all(p <= m for p, m in zip(physical, local))
    assert any(p > q for p, q in zip(physical, original))
    nats = lambda law: -sum(float(p)*log(float(q)) for p, q in zip(masses, law))
    cost = sum(p*m/q for p, m, q in zip(masses, local, original))
    assert 0 <= nats(original)-nats(local) <= float(cost) and cost <= 7
    print(f"{name}: local mass contains every perturbed physical cell; information cost "
          f"{nats(original)-nats(local):.6f} nats, tilted bound {cost}. "
          "Using only the reference cell missed a merge.")


def all_swap_spacing(name, maps, pairs, coarse_collision=False):
    differences = {(a, b): affine(maps, (b, a))[1]-affine(maps, (a, b))[1]
                   for a, b in product(range(len(maps)), repeat=2)}
    sizes = [abs(d) for d in differences.values() if d]
    max_ratio = max(abs(slope) for slope, _ in maps)
    thick_length = 0
    while max_ratio**(thick_length+2) > min(sizes)/(4*max(sizes)):
        thick_length += 1

    def histories(n, tested):
        thick = [tuple((i+j) % len(maps) for j in range(n)) for i in range(len(tested))]
        stages = [(affine(maps, (a,b)+z), affine(maps, (b,a)+z))
                  for (a,b), z in zip(tested, thick)]
        values = {}
        coefficients = []
        contraction = F(1)
        for original, flip in stages:
            assert original[0] == flip[0]
            coefficients.append(contraction*(flip[1]-original[1]))
            contraction *= original[0]
        for bits in product(range(2), repeat=len(tested)):
            tail = F(3,2)
            for stage, bit in reversed(list(zip(stages,bits))):
                slope, offset = stage[bit]
                tail = slope*tail+offset
            values[bits] = tail
        return values, coefficients

    if coarse_collision:
        vals, coeff = histories(4, [(0,1),(0,2)])
        assert coeff[0] == coeff[1] != 0 and vals[0,1] == vals[1,0]
    values, coeff = histories(thick_length, pairs)
    gap = None
    for (u,x), (v,y) in combinations(values.items(),2):
        first = next((j for j,c in enumerate(coeff) if c and u[j] != v[j]), None)
        if first is None:
            assert x == y
            continue
        ratio = abs(x-y)/abs(coeff[first])
        assert ratio >= F(2,3)
        gap = ratio if gap is None else min(gap,ratio)
    assert len(set(values.values())) == 2**sum(bool(c) for c in coeff)
    print(f"{name}: full raw swaps gave {len(set(values.values()))} distinct points in "
          f"{len(values)} histories at thick length {thick_length}, relative gap {float(gap):.6f}."
          + (" The quarter-only control had an exact collision at length 4." if coarse_collision else ""))


def variable_peaks(name, ratios, marked):
    nearest = lambda z: floor(z+F(1,2))
    bound = max(ratios)
    eta = 1/(3*(1+bound))
    error_limit = ceil((bound+2)/2)
    budget = 2
    threshold = cos(pi*float(eta))**(budget+1)
    peaks = 0
    largest_error = 0
    for m in range(2049):
        z = [1+F(m,2048)]
        for ratio in ratios:
            z.append(ratio*z[-1])
        k = list(map(nearest,z))
        forbidden = [abs(v-i)>eta for v,i in zip(z,k)]
        fourier = prod(abs(cos(pi*float(v-i))) for i,v,t in zip(k,z,marked) if t)
        if fourier > threshold+1e-12:
            peaks += 1
            assert sum(b for b,t in zip(forbidden,marked) if t) <= budget
        for j,alpha in enumerate(ratios):
            err = k[j+1]-nearest(alpha*k[j])
            largest_error = max(largest_error,abs(err))
            assert abs(err) <= error_limit
            if marked[j] and marked[j+1] and not forbidden[j] and not forbidden[j+1]:
                assert err == 0
    assert peaks > 0 and largest_error > 0
    assert nearest(2*nearest(F(3,2))) != nearest(3)
    assert 2**3 != 2*3*2
    print(f"{name}: {peaks} high products among 2049 frequencies; all forced "
          f"rounding transitions matched, maximum integer correction {largest_error}."
          " Ignoring an empty anchor and guessing a common ratio both missed a center.")


def retired_thick_law(name, scales, signed_ages, cadence, steps):
    def add(law, x, mass):
        law[x] = law.get(x, F(0)) + mass

    def convolution(left, right):
        result = {}
        for x, px in left.items():
            for y, py in right.items():
                add(result, x+y, px*py)
        return result

    coords = range(len(scales))
    weights, cuts = [], []
    for i in coords:
        weights.append([F(1)])
        for ratio in scales[i]:
            weights[i].append(weights[i][-1]*ratio)
        cuts.append([max(a for a,w in enumerate(weights[i])
                         if abs(w)*abs(signed_ages[i]) >= cadence**j)
                     for j in range(steps+1)])
        assert cuts[i][0] == 0 and cuts[i][-1] < len(scales[i])

    def offset(i, r, bit):
        return (F(i+2*r, 7) if not bit else F(3+i+4*r, 5))

    slots = [(i,r) for i in coords for r in range(cuts[i][-1])]
    assert 1 < len(slots) <= 9
    raw, repeated, unsigned = {}, {}, {}
    for bits in product(range(2), repeat=len(slots)):
        pick = dict(zip(slots,bits))
        x = sum(signed_ages[i]*weights[i][r]*offset(i,r,pick[i,r]) for i,r in slots)
        y = sum(signed_ages[i]*weights[i][r]*offset(i,r,pick[i,max(0,r-1)]) for i,r in slots)
        u = sum(abs(signed_ages[i])*weights[i][r]*offset(i,r,pick[i,r]) for i,r in slots)
        for law, val in [(raw,x),(repeated,y),(unsigned,u)]:
            add(law, val, F(1, 2**len(slots)))
    packed = {F(0): F(1)}
    for j in range(steps):
        row = {F(0): F(1)}
        for i in coords:
            start, end = cuts[i][j:j+2]
            # This is the signed state at the physical sampling time.
            calibrate = signed_ages[i]*weights[i][start]/cadence**j
            for r in range(start,end):
                rel = prod(scales[i][start:r])
                row = convolution(row,{calibrate*rel*offset(i,r,b): F(1,2) for b in range(2)})
        packed = convolution(packed,{cadence**j*x:p for x,p in row.items()})
    assert any(row[j] == row[j+1] for row in cuts for j in range(steps))
    assert packed == raw and packed != repeated and packed != unsigned
    print(f"{name}: {2**len(slots)} raw histories; all {len(raw)} scalar masses matched "
          f"independent retirement rows at cuts {cuts}. Reused-choice and lost-sign controls failed.")


def single_scale_fourier(name, atoms, weights, radius):
    assert sum(weights) == 1 and all(p > 0 for p in weights)
    peak_cell = max(sum(p for x,p in zip(atoms,weights) if a <= x <= a+2*radius) for a in atoms)
    differences = [(x-y,float(p*q)) for x,p in zip(atoms,weights) for y,q in zip(atoms,weights)]
    universal = sqrt(2*pi)*exp(1.5)*(1+2/(exp(1)-1))
    largest = 0
    for multiple in [1,3,16,128,4096,65536]:
        R = F(multiple,2)/radius
        gaussian, band = 0, 0
        cells = Counter()
        for z,p in differences:
            t = float(R*z)
            cells[floor(R*z+F(1,2))] += p
            gaussian += p*exp(-t*t/2)
            band += 2*float(R)*p*(sin(t)/t if t else 1)
        assert max(cells.values()) <= float(peak_cell)+1e-12
        assert band <= sqrt(2*pi)*exp(.5)*float(R)*gaussian+1e-8
        assert band <= universal*float(R)*float(peak_cell)
        largest = max(largest, band/(float(R)*float(peak_cell)))
    assert band > 10*float(R)**.1
    print(f"{name}: one-scale interval mass {peak_cell}, maximum band/(R*mass) {largest:.5f}; "
          "the extrapolated finer-scale power bound failed on the atomic law.")


def moving_output_bands(name, duration, clocks):
    block = ceil(12*duration/log(2))
    visited = []
    comparisons = 0
    for m in range(1, 5):
        lo, hi, start = 3*duration*m, 5*duration*m, 8*duration*m
        assert 8*m <= 3*(5*m)
        for ell in range(block):
            band = block*m+ell
            visited.append(band)
            log_u = band*log(2)-start
            assert log_u >= 4*duration*m-1e-12
            assert log_u <= block*log(2)+(4*duration+log(2))*m+1e-12
            assert lo < log_u
            assert log_u-hi <= block*log(2)-(duration-log(2))*m+1e-12
            assert band*log(2)-2*start <= block*log(2)-(4*duration-log(2))*m+1e-12
        families = []
        for roofs in clocks:
            sample, clock, raw = {(F(1), F(0)): F(1)}, 0, 0
            while clock + abs(roofs[raw % len(roofs)])*log(2) <= start:
                bits = roofs[raw % len(roofs)]
                slope = F(1 if bits>0 else -1, 2**abs(bits))
                next_sample = defaultdict(F)
                for prefix, mass in sample.items():
                    for fixed, weight in [(F(5,4),F(1,6)),(F(5,4),F(1,3)),(F(7,4),F(1,2))]:
                        next_sample[compose(prefix,(slope,(1-slope)*fixed))] += mass*weight
                sample = next_sample
                clock += abs(bits)*log(2)
                raw += 1
            families.append([(a+b, a*x+b, abs(a), p*t)
                             for (a,b),p in sample.items() for x,t in [(F(4,3),F(1,3)),(F(5,3),F(2,3))]])
        bad, enlarged = F(0), F(0)
        for p,x,sx,mx in families[0]:
            for q,y,sy,my in families[1]:
                comparisons += 1
                assert 1 <= min(x,y,p,q) and max(x,y,p,q) <= 2
                error = sx+2*sy
                assert abs(p/q-x/y) <= error
                test = abs(p/q-1) <= F(1,100)
                actual = abs(x/y-1) <= F(1,100)+error
                assert not test or actual
                bad += mx*my*test
                enlarged += mx*my*actual
        assert 0 < bad <= enlarged <= 1 and bad < 1
        assert (7*duration*m-start) < 4*duration*m
    assert visited == list(range(block,5*block))
    print(f"{name}: {len(visited)} consecutive dyadic bands, {comparisons} coupled address pairs; "
          "interval enlargement covered every bad prefix; undersized output schedule failed.")


def localized_log_transfer(name, systems, depths, tails):
    """Compare the signed tangent and the finite true log law on the same samples."""
    families = []
    for maps, depth in zip(systems, depths):
        weights = [F(1, 6), F(1, 3), F(1, 2)]
        raw = []
        for word in product(range(len(maps)), repeat=depth):
            a, b = affine(maps, word)
            y = a + b
            mass = prod(weights[w] for w in word)
            raw.append((a, y, mass))
        assert sum(p for _, _, p in raw) == 1
        families.append(raw)
    probes = [(-10., 10.)] + [(j / 20, (j + 3) / 20) for j in range(3, 31)]
    def box(x, r, interval):
        lo, hi = interval
        return max(0., min(x + r, hi) - max(x - r, lo)) / (2 * r)
    # Place the lower face at an increasing prefix. Its completions cross this face.
    cuts = sorted(set(y for slope, y, _ in families[0] if slope > 0))
    cutoff = cuts[len(cuts) // 2]
    histories = []
    wrong = []
    for (i, u), (j, w) in product(enumerate(families[0]), enumerate(families[1])):
        a, y, pu = u
        b, z, pw = w
        keep = y > cutoff
        for (q, pq), (t, pt) in product(tails[0], tails[1]):
            x, v = y + a * (q - 1), z + b * (t - 1)
            assert min(x, v, y, z) > 1
            dx, dv = a * (q - 1), b * (t - 1)
            log_product = log(float(x * v))
            linear = log(float(y)) + log(float(z)) + float(dx/y + dv/z)
            err = float(dx**2 + dv**2)
            assert abs(log_product - linear) <= err + 2e-15
            unsigned = log(float(y)) + log(float(z)) + float(abs(a)*(q-1)/y + abs(b)*(t-1)/z)
            wrong.append(abs(log_product - unsigned) > err + 1e-10)
            histories.append(((i, j), pu*pw, pq*pt, keep, x>cutoff, log_product, linear, err, abs(x-cutoff)<=abs(dx)))
    assert any(wrong) and sum(row[1]*row[2] for row in histories) == 1
    delta = sum(p*q for _, p, q, keep, real, *_ in histories if keep != real)
    faces = sum(p*q for _, p, q, *rest in histories if rest[-1])
    assert 0 < delta <= faces
    kept = sum(p*q for _,p,q,k,*_ in histories if k)
    actual = sum(p*q for _,p,q,_,v,*_ in histories if v)
    assert kept != actual
    bad = {(u,v) for (u,v),_,_,k,*_ in histories if k and (u+2*v)%5 == 0}
    badmass = sum(p*q for key,p,q,*_ in histories if key in bad)
    for r in (1/11, 1/17):
        for interval in probes:
            tangent = defaultdict(float)
            gain = {}
            change = 0.
            for key,p,q,keep,real,nonlinear,linear,err,_ in histories:
                delta_box = box(nonlinear,r/2,interval)-box(nonlinear,r,interval)
                change += float(p*q)*real*delta_box
                if keep and key not in bad:
                    tangent[key] += float(q)*(box(linear,r/2,interval)-box(linear,r,interval))
                    gain[key] = max(gain.get(key, 0.), 3*err/(2*r))
            bound = max((abs(tangent[k])+gain[k] for k in tangent), default=0.)
            assert change <= bound+float(badmass+2*delta)+2e-13
    print(f"{name}: {len(histories)} weighted completions, {2*len(probes)} box tests; "
          f"face disagreement {delta}, mask mass gap {abs(actual-kept)}, "
          f"{sum(wrong)} unsigned tangent controls failed.")


def main():
    small = [(F(3, 2), F(1, 3)), (F(7, 4), F(2, 3))]
    held = [(F(9, 8), F(4, 7)), (F(13, 8), F(3, 7))]
    def maps(pairs):
        return [(slope, (1-slope)*point) for slope, point in pairs]
    pair = [(F(-1, 8), F(11, 8)), (F(-1, 8), F(11, 8)), (F(1, 13), F(7, 4))]
    other = [(F(1, 11), F(3, 2)), (F(-1, 16), F(5, 3)), (F(1, 6), F(13, 8))]
    localized_log_transfer("positive logarithmic transfer", [maps(pair), maps(other)], [2, 2], [small, held])
    localized_log_transfer("logarithmic transfer held-out", [maps(other), maps(pair)], [2, 1], [held, small])
    moving_output_bands("physical output schedule", 11, [(-91,108,124),(107,-115,94)])
    moving_output_bands("output schedule held-out", 13, [(132,-89,97),(-101,132,145)])
    first = [(F(-1, 2), F(2)), (F(-1, 2), F(2)), (F(1, 4), F(3, 2))]
    sample("primary", first, 5, 2, 4)
    a, b = (F(-1, 4), F(3, 2)), (F(1, 2), F(1))
    sample("held-out (distinct maps, A^2 present)", [a, compose(a, a), b], 4, 1, 3)
    negative = (F(-1,3),F(5,3))
    real_clock_path("real roofs", [negative,negative,(F(1,5),F(8,5))], 4, F(4,3), F(17,5))
    flip = (F(-2,5),F(9,5))
    real_clock_path("real roofs held-out", [flip,compose(flip,flip),(F(1,7),F(12,7))], 5, F(6,5), F(11,4))
    levels = [(1,256),(4,64),(16,16),(64,4),(256,1)]
    mixed_levels = [(1,256),(4,16),(6,32),(16,7),(24,6),(64,1),(96,2),(256,1)]
    ranked_mean_control("weighted rank", [levels,mixed_levels], [F(1,3),F(2,3)])
    ranked_mean_control("weighted rank held-out", [mixed_levels,levels,mixed_levels], [F(1,7),F(2,7),F(4,7)])
    matched_collision_control("original word collision", F(1,3), 3, F(1,72))
    matched_collision_control("word collision held-out", F(1,4), 3, F(1,80))
    occupation_control("stationary physical ages", [2,5,7], [F(1,5),F(1,2),F(3,10)], [1,0,1], 19)
    occupation_control("physical ages held-out", [3,4,8], [F(3,8),F(1,6),F(11,24)], [0,1,1], 23)
    cadence_control("periodic sampling", 2, 1, 2)
    cadence_control("cadence held-out", 3, 1, 3)
    conditional_swap_control("conditional signed slopes", [(F(1,3),F(2,3)), (F(-1,2),F(5,2))],
                             [F(2,5),F(3,5)], [(0,1),(1,1),(1,0),(0,0)]*3, 2)
    conditional_swap_control("slope held-out", [(F(-2,5),F(9,5)), (F(1,2),F(1)), (F(1,4),F(7,8))],
                             [F(1,7),F(2,7),F(4,7)], [(1,0),(2,1),(0,1),(0,1),(1,2),(2,0)]*3, 3)
    local_information_control("neighborhood information", [F(-1,8),F(1,7),F(1,2),F(5,2),F(10)],
                              [F(1,8),F(1,7),F(-1,4),F(3),F(10)], [F(1,8),F(2,8),F(1,8),F(3,8),F(1,8)])
    local_information_control("information held-out", [F(-7),F(-15,7),F(-19,10),F(1),F(13,6)],
                              [F(-7),F(-13,7),F(-19,10),F(2),F(13,6)], [F(2,11),F(1,11),F(3,11),F(1,11),F(4,11)])
    retired_thick_law("raw-to-physical thick law", [[F(-1,3),F(1,2),F(-1,4)]*4,
        [F(1,5),F(-1,3),F(1,2)]*4], [F(-4,3),F(5,4)], F(1,2), 5)
    retired_thick_law("thick law held-out", [[F(1,4),F(-1,5),F(-2,7)]*4,
        [F(-2,5),F(1,3),F(1,7)]*4], [F(7,5),F(-8,7)], F(1,3), 5)
    single_scale_fourier("single-scale Fourier energy", [F(k,32) for k in range(32)],
                         [F(1,32)]*32,F(1,65))
    single_scale_fourier("Fourier energy held-out", [F(k,13)+F(k%3,771) for k in range(27)],
                         [F(1+k%3,54) for k in range(27)],F(1,25))
    variable_peaks("variable Fourier peaks", [F(2),F(3),F(2),F(4),F(2)], [True,True,False,True,True,True])
    variable_peaks("variable peaks held-out", [F(3,2),F(2),F(5,3),F(3),F(2)], [True,False,True,True,False,True])
    all_swap_spacing("all thin orientations", [(F(1,2),x/2) for x in (F(1), F(65,64), F(2))],
                     [(0,1),(0,2),(2,2),(2,0),(1,2),(1,0)], True)
    all_swap_spacing("all orientations held-out", [(F(-2,5),F(9,5)), (F(1,2),F(1)), (F(1,4),F(7,8))],
                     [(2,0),(1,0),(0,0),(0,2),(2,1),(0,1),(1,2)])
    heavy_flag_control("finite projected flags", 32, F(1,4), 1)
    heavy_flag_control("projected flags held-out", 48, F(3,16), -1)
    natural_scale_obstruction()
    markov_extraction("primary", [[F(3,4), F(1,4)], [F(1,2), F(1,2)]],
                      [F(2,3), F(1,3)], 2, 1)
    markov_extraction("held-out", [[F(1,3), F(2,3)], [F(1,4), F(3,4)]],
                      [F(3,11), F(8,11)], 3, 2)


if __name__ == "__main__":
    main()
