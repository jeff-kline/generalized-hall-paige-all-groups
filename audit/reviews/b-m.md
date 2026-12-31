# Cold logical audit of B and M

Model gpt-6.3-astra, effort high. Scope covers the proposed residual constructions and their local lists. The earlier theorem, named group and action data, and stated finite verification inputs are premises. No computation, source verification or reproduction is claimed. References below shorten next2 and last to B and M. Acceptance of a step means it follows under these premises.

| ID | Claim | Outcome | Decisive evidence | Must fix |
|---|---|---|---|---|
| 01 B packets 3–16 | Spoke placement | PASS | On five, forward distances 1,2 choose each undirected edge once. On eight the cyclic distances 1,2,3 and the star do so. Base edges occur once in their designated cycle or star. | No |
| 02 B packets 10–16 | Spoke multiplicities | PASS | The projection from a doubled group gives degree two in every role, and only the two spoke roles require a perfect matching for each tuple. At the shared vertex the X positions coincide. Base tuples may be chosen separately for every base element. | No |
| 03 B packets 18–40 | Ordinary completion | PASS | The two triangle classes at five give weights 2A+B and A+2B. At eight the starters give 2h on the star and distance one, h+3z elsewhere. The reserve at eight and one position precedes halving. The remaining tuple allocations use no cross-edge constraints. | No |
| 04 B objects 3–9 | Color lists | PASS | Two vertices recover the readings at their incidences and the remaining readings by subtraction. Every ordered pair of the prescribed color extends uniquely. On product fields this applies factorwise, including the order-eight field. | No |
| 05 B objects 11–13 | Join | PASS | In each of the three choices of small vertex, the opposite relation factors into perfect matchings. Every cross pair specifies the small vertex position and its matching, hence its unique completion. | No |
| 06 B objects 15–32 | V indices | PASS | The small-side active rotations give different directions at every incidence. Multiplication by −2 permutes the odd lift fiber. Centered triples cover the two sum parities and rotate on the large side. The retained colors and offsets are disjoint from the join, and trit translations work independently. | No |
| 07 B objects 34–50 | U indices | PASS | Negation permits reversal and doubling permutes each chosen orbit. Nonzero bit offsets rotate, T forces agreement, and W has unrestricted bits. Thus toggling both output indices preserves every projection set, while either single toggle preserves W. The withdrawal with unrestricted bits has constant in- and outdegree. | No |

Pending at this stage are B assembly, B local interfaces and the M arguments.

## B local and residual checks

| ID | Claim | Outcome | Decisive evidence | Must fix |
|---|---|---|---|---|
| 08 B README 7–22 | Ordinary free cells | PASS | A power of two at least the matrix size kills the nilpotent term of a unipotent matrix in characteristic two. Passing to sections preserves the order bound. The two commuting kernels correspond to distinct central involutions, while noncommutation makes both kernels trivial. The effective stabilizers exceed the bound in their two-parts. | No |
| 09 B README 24–28 | X and V exchange | PASS | The paired-target X graph is regular by transitivity. The remaining V graph has minimum degree above half on both sides. A full state matching contracts to degree two under the two X partitions. Conversely two effective matchings lift to one full matching by independently separating incidences at each end. Simultaneous translation preserves the partitions since a is central in H. A cyclic action of order divisible by four with point stabilizers of order at most two has even orbits. | No |
| 10 B README 32–36 | U normal form | PASS | A pair of distinct reflections generates the order-six dihedral group. The intersection is P and commutes with w. Matching middle indices leaves w squared, which moves the two outer representatives by a and preserves the P product. Inversion also swaps endpoints. | No |
| 11 B README 38–40 | V local reduction | PASS | Equivariance and divisibility identify the t orbit. The two transports send the projected indices to the fixed object, making the reduced label centralize it. Equivariance makes the fiber one orbit. Overlapping neighborhoods yield a seed. Noncommutation kills the two kernels, and the original stabilizer fixes t. | No |
| 12 B README 44–48 | Exceptional and ordinary lists | PASS | Refining a V index to its full targets multiplies both degrees by the local target count. At each allowed index pair the stabilizer matching exhausts the label fiber. Factoring the regular graph joins these bijections into full H matchings. The relative product of the two chosen spoke labels is precisely the assigned base label. | No |
| 13 B assembly 3–16 | Pattern reduction and counts | PASS | The cited reduction gives cyclic Z, so the component multipliers imply exponent at most two and any surviving involution is fixed. For every admissible k all inner parts occur independently. Multiplication by the object count restores the index of the pattern stabilizer. Translated differences specify the object pair uniquely. With no special position the only odd case has K trivial and one V remainder. | No |
| 14 B assembly 18–27 | Central shift | PASS | A common endpoint involution remains common after removal of quotient potentials. On U ordinary fibers conjugation by the endpoint representative is unchanged by its toggle since a centralizes P. V fibers retain both indices, W tolerates one toggle, and full exceptional spokes allow a. The shift lemma therefore applies to full paired fibers even when the lift has order four. | No |
| 15 B assembly 29–39 | All H and T patterns | PASS | Taking the full preimage once preserves composition. The two signs correspond bijectively to the omitted common bit, and two equal powers of w give the opposite sign. Exactly one of two lifts has order three, forcing equivariance under transport. Fixed endpoint lifts make each edge expansion a bijection independent of the other vertex. | No |
| 16 B assembly 41–48 | Odd case | PASS | Each component of the face graph has equal counts per face by the pairwise matchings. Identical reference lists cancel discrepancy sums in the two face pairs. The edge count is even, giving the required parity. Expansion after this step allows the pair-dependent palette, since a fixed local occurrence receives every object pair once. | No |

The cited reduction, shift and biset statements were available in the checked sibling directories. The remaining checks concern M.

## M residual and local checks

| ID | Claim | Outcome | Decisive evidence | Must fix |
|---|---|---|---|---|
| 17 M README 24–26 | Simple cases | PASS | Distinct commuting axes give disjoint order-two kernels. The other incidences have trivial kernels. Even m and b suffice except for 2B, where the simple Co2 quotient ensures noncyclic Sylow two in the effective stabilizer. The right action modulo a has stabilizers of order at most two. | No |
| 18 M README 32–38 | Product 2A | PASS | Every ordered pair in the triangle determines the third element. Transitivity therefore realizes all six permutations and the pointwise kernel is P. Matching middle bits leaves c squared. With k the bit sum, each of the three bit-pair columns is bijective, including the flipped output. Kernel cosets admit a full matching. | No |
| 19 M README 40–46 | Products 3C, 4A, 6A | PASS | The order-three calculation of 10 retains the P product after the simultaneous toggle. The remaining matched indices cancel their transports. The equal trit fibers at 4A permit independent Latin squares, including a zero part on which a commutes with all transports. | No |
| 20 M local 3–5 | Local index reduction | PASS | Multiplying a reflection by the central involution gives another reflection, so the commuting-pair orbit controls the image. Transitivity gives one orbit in a fixed fiber. Reversing a product leaves its central involution unchanged, ensuring a transport in J with the same point-pair stabilizer. | No |
| 21 M local 9–11 | Triangle in 4A | PASS | Under triangle-freeness two components would require at least four times the degree in vertices. Any shortest odd cycle would meet every outside vertex in at most two neighbors, violating the incidence bound. A connected bipartition would then induce a nontrivial action on two sides. The stated subgroup indices put a in Q, and a and at have a shared neighbor, so Q fixes the sides. Simple Co1 cannot interchange them. | No |
| 22 M local 17–25 | Triangle in 6A | PASS | Every nonzero spectral subspace perpendicular to constants is faithful by transitivity and simplicity. On the negative central eigenspace the coset matrices are pairwise trace-orthogonal, yielding the dimension bound. The sum of squares controls the magnitude of all negative cubes by the stated error, strictly less than the constant cube under the given inequality. | No |
| 23 M local 13,27 | Local fillings | PASS | The pair stabilizers have noncyclic Sylow two by their simple quotients. Noncommutation at 4A gives trivial kernels for the cell list, as required for the odd residual. | No |
| 24 M layers 7–19 | Common odd-order indices | PASS | H conjugates w to its square by transitivity on the chosen orbit. The kernel of the induced power action is P, so right multiplication by h has the asserted uniform cycle lengths. Inversion swaps the two indices and applies the halfway power. The output reparametrization at fixed indices is bijective even when the representatives differ by P. The exceptional matching uses the same stabilizer argument as 12. | No |
| 25 M layers 21–31 | 2B and 3A | PASS | Scalar multiplication by the primitive cube root permutes selected nonzero line vectors and the complement separately. The three scalar multiples sum to zero, including at zero. Characteristic two preserves differences on reversal. Translation of both output indices cancels, and h=a preserves the unused formal color product. | No |
| 26 M layers 33–49 | 4B and 5A | PASS | The chosen residues and their complement are preserved under doubling, and negation preserves the selection. The three line vectors give distinct directions in both planes. No direction is needed at zero off E. The four-cycle action changes only the free factor, so inversion negates the cyclic color on the unused union. | No |
| 27 M README 48–56 | Assembly | PASS | Every stabilizing k lifts to any prescribed endpoint choices. The isotropy kernel supplies the inside and color factors, while cyclic translations restore the index counts and pattern orbit. The packet positions contribute one each. Without them every contribution is divisible by three and only the trit can be odd. Trivial K forces one position, leaving exactly the described odd case. | No |

## Verdict

- Checked 27 of 27 logical claims in scope.
- PASS 27, GAP 0, FATAL 0, must-fix 0.
- Unchecked IDs in scope — none.
- Excluded inputs — earlier theorem and general reduction, external group facts, arithmetic and finite certificates including adjacency values, orbit inventories and trit rows. The verdict depends on these premises.
- No faulty sentence or refuted claim identified.

PASS
