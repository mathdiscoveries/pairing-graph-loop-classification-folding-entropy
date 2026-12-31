# Pairing-Graph and Loop Classification of Folding Entropy

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

This is a Lean 4 formalization of the [companion paper](https://mathdiscoveries.org/results/pairing-graph-loop-classification-folding-entropy).

## Model

Fix a finite alphabet of size q ≥ 2 and a nonempty symmetric pairing relation R. Self-pairs are allowed. Let D count ordered allowed pairs. Fix a natural number ℓ. For m pairs and s gaps, count each word of length 2m + s once if it admits a disjoint noncrossing matching of size m whose paired letters satisfy R and whose arcs each enclose at least ℓ positions. There are no energy weights. Set s = ⌊tm⌋ for t > 0 and take the limit of the natural logarithm of the count divided by m as m tends to infinity. Endpoint limits and expansions are for t approaching zero from above with R and ℓ fixed.

## Scope

All ten declarations listed in `comparator.json` have proofs in the library.

| Proved declaration in `PolymerFolding` | Result |
| --- | --- |
| `rate_properties` | Equivalence with a budget of at most s gaps, convergence and a supremum formula, bounds, monotonicity, concavity and existence of the right limit |
| `graph_classes` | Structural and spectral classification into complete pairing, a proper nonempty clique with isolates and rank at least two |
| `clique_rate` | In the proper clique case, the exact rate at every positive density, the endpoint and expansion through cubic order |
| `resolvent_invariants` | In rank at least two, positivity and invertibility of the matrix operator, the convergent trace series and rationality of the invariants |
| `jump_criterion` | For b > 0, the zero-loop endpoint exceeds log D exactly in rank at least two, with the fourth-trace bound in that case |
| `blowUp_law` | Equal replication by a positive integer, including coefficient invariance in rank at least two |
| `involutive_coefficients` | Coefficient formulas for involutive pairing, allowing fixed points |
| `complete_simple_coefficients` | Coefficient formulas for the complete graph without self-pairs |
| `dna_folding_entropy_rate_loop_trichotomy` | The rate, rank-one formulas and six small-gap regimes in rank at least two |
| `dna_specializations` | Matrix properties, D, b, c₃, c₄, c, loop-three right limits and small-gap expansions at loops one and two for Watson–Crick and wobble pairing (wobble S is proved in an internal helper; the DNA values of kappa and the Table 1 jump constants 28, 58 are not stated in Challenge.lean) |

For rank at least two the zero-loop rate jumps above log D. At loop one the leading correction is 2t log(1/t). At loop two the term inside the logarithm changes from 4b to 4b + 2q in the expression t log(4be/t) for longer loops. Here b is the single-bulge parameter. Loop three contributes a term of order t^(3/2). The quadratic coefficients for loop three, loop four and loops of at least five are rational. The last of these coefficients is 1/18 for Watson–Crick pairing and −920/6517 for wobble pairing.

The [proof map](sources/lean-proof.md) explains how finite weighted counts and recovery of binary trees from words yield the branching corrections.

## Files and build

The project uses Lean and Mathlib v4.35.0. Run `lake build CompletePairingGraphMinimumLoopClassification` for the library and `lake build CompletePairingGraphMinimumLoopClassification.Verify` for the axiom queries. The latter covers each declaration explicitly listed there. `Challenge.lean` is the standalone specification with placeholder proofs. `Solution.lean` imports the proved library. The library uses no proof placeholders and requires no external mathematical hypotheses.

The source code is distributed under the Apache License 2.0.

## Prior work

Tyler B. Hughes, *Exact Asymptotic Count of Foldable DNA Strands with Few Unpaired Bases and Minimum Loop Three* (not published), treats Watson–Crick and wobble pairing at minimum loop three. The written proof in `sources/proof.md` adapts its two-matching estimate and its tree recovery method. The library uses local changes to letters in `contraction` and proves the finite counting bound `frame_bound`. The shared endpoint limits are proved in `dna_limits`.

Known counts of folds, multiplied by the number of words for one fold, already give the endpoint log D for minimum loops of at least one. The library proves the endpoints log 4 and log 6 in `dna_specializations` by another count.

- **Jose A. Cuesta and Susanna Manrubia**, *"Enumerating secondary structures and structural moieties for circular RNAs"* (`arXiv:1607.04435`) — Generating function by length and number of pairs.
- **Defne Surujon, Yann Ponty, and Peter Clote**, *"Small-world networks and RNA secondary structures"* (`arXiv:1807.03911`) — Grammar for structures with a minimum loop, and pair probabilities.
- **Yuri Bakhtin and Christine E. Heitsch**, *"Large Deviations for Random Trees and the Branching of RNA Secondary Structures"* (`arXiv:0803.3990`) — Number of plane trees with given degrees.

### Background

- **Olga V. Valba, Mikhail V. Tamm, and Sergei K. Nechaev**, *"New alphabet-dependent morphological transition in a random RNA alignment"* (`arXiv:1109.5410`) — Background on alphabet size and the typical paired fraction.
- **Éric Fusy and Peter Clote**, *"Combinatorics of locally optimal RNA secondary structures"* (`arXiv:1112.4610`) — Background on counting locally optimal RNA structures.
- **Andrey Y. Lokhov, Sergei K. Nechaev, Mikhail V. Tamm, and Olga V. Valba**, *"New phase transition in random planar diagrams and RNA-type matching"* (`arXiv:1307.2170`) — Background on random planar diagrams with independent contacts.
- **Balaji Venkatachalam, Dan Gusfield, and Yelena Frid**, *"Faster Algorithms for RNA-folding using the Four-Russians method"* (`arXiv:1307.7820`) — Background on algorithms for optimizing a fold of one sequence.
- **Frances Black, Elizabeth Drellich, and Julianna Tymoczko**, *"Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs"* (`arXiv:1501.03238`) — Background on plane trees representing Watson–Crick folds.
- **Jozef Haleš, Alice Héliou, Ján Maňuch, Yann Ponty, and Ladislav Stacho**, *"Combinatorial RNA Design: Designability and Structure-Approximating Algorithm in Watson-Crick and Nussinov-Jacobson Energy Models"* (`arXiv:1603.03577`) — Background on designability of RNA structures.
- **Beth Bjorkman, Garner Cochran, Wei Gao, Lauren Keough, Rachel Kirsch, Mitch Phillipson, Danny Rorabaugh, Heather Smith, and Jennifer Wise**, *"$k$-Foldability of Words"* (`arXiv:1710.10616`) — Background on counting perfectly foldable words over complementary alphabets.
- **Jason Bell and Marni Mishna**, *"On the Complexity of the Cogrowth Sequence"* (`arXiv:1805.08118`) — Background on counting words representing the identity in a group.
- **Adam Zsolt Wagner**, *"A note on some conjectures about combinatorial models for RNA secondary structures"* (`arXiv:1901.10238`) — Background on counting valid plane trees for given primary sequences.
- **Siddhartha Gadgil and Manjunath Krishnapur**, *"Random words in free groups, non-crossing matchings and RNA secondary structures"* (`arXiv:2007.12109`) — Background on the free group model of complete noncrossing matchings.
- **Ricky X. F. Chen, Christian M. Reidys, and Michael S. Waterman**, *"Exact enumeration of RNA secondary structures by helices and loops"* (`arXiv:2407.06220`) — Background on enumerating structures by helices and loops.
- **Yashodhan Kanoria and Andrea Montanari**, *"Optimal coding for the deletion channel with small deletion probability"* (`arXiv:1104.5546`) — Background on a related expansion for the deletion channel.
- **Lila Kari, Stavros Konstantinidis, Elena Losseva, Petr Sosík, and Gabriel Thierrin**, *"Hairpin Structures in DNA Words"* (`doi:10.1007/11753681_12`) — Background on algebraic properties of hairpins in DNA words.
- **Peter Clote, Evangelos Kranakis, Danny Krizanc, and Ladislav Stacho**, *"Asymptotic expected number of base pairs in optimal secondary structure for random RNA using the Nussinov–Jacobson energy model"* (`doi:10.1016/j.dam.2005.04.022`) — Background on the mean optimum number of base pairs in random RNA.
- **Juan Antonio Garcia-Martin, Amir H. Bayegan, Ivan Dotu, and Peter Clote**, *"RNAdualPF: software to compute the dual partition function with sample applications in molecular evolution theory"* (`doi:10.6084/m9.figshare.c.3633344.v1`) — Background on summing sequence weights for a fixed target structure.

## Prior Work and Antecedents

- Siddhartha Gadgil, "Watson-Crick pairing, the Heisenberg group and Milnor invariants" ([arXiv:0809.3110](https://arxiv.org/abs/0809.3110)).
- Andrey Y. Lokhov, Olga V. Valba, Sergei K. Nechaev, Mikhail V. Tamm, "Topological transition in disordered planar matching: combinatorial arcs expansion" ([arXiv:1406.5537](https://arxiv.org/abs/1406.5537)).
- Christopher L. Barrett, Thomas J. X. Li, Christian M. Reidys, "RNA secondary structures having a compatible sequence of certain nucleotide ratios" ([arXiv:1603.03653](https://arxiv.org/abs/1603.03653)).
- AJ Bu, Manuel Kauers, Doron Zeilberger, "Statistical Analysis of Hairpins and BasePairs in RNA Secondary Structures" ([arXiv:2602.19255](https://arxiv.org/abs/2602.19255)).
- Olgica Milenkovic, Navin Kashyap, "DNA Codes that Avoid Secondary Structures" ([arXiv:cs/0508055](https://arxiv.org/abs/cs/0508055)).

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
