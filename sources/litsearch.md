# Search log

> This package omits the external scripts described here.

Claim: Complete Pairing-Graph and Minimum-Loop Classification of the Polymer Folding Entropy Rate
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-28T04:36:14Z | oeis |  |  | A035610 | 7 | 7 | records/20261228T043614Z-oeis-a035610.json |
| 2026-12-28T04:36:14Z | hexagon |  |  | folding entropy RNA minimum loop | 0 | 0 | records/20261228T043614Z-hexagon-folding-entropy-rna-minimum-loop.json |
| 2026-12-28T04:36:14Z | core |  | novelty | ambiguous context-free languages growth rate distinct words deletion distance | 27530774 | 10 | records/20261228T043614Z-core-ambiguous-context-free-languages-growth.json |
| 2026-12-28T04:36:14Z | datacite |  |  | Clote AND (conjecture OR RNA) | 30 | 10 | records/20261228T043614Z-datacite-clote-and-conjecture-or-rna.json |
| 2026-12-28T04:36:14Z | arxiv |  |  | RNA folding non-crossing matchings | 2 | 2 | records/20261228T043614Z-arxiv-rna-folding-non-crossing-matchings.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | web / Semantic Scholar abstract | Random words in free groups, non-crossing matchings and RNA secondary structures | relative | §3, equation (3), p. 10 — “M gives a complete non-crossing matching on Z” https://arxiv.org/abs/2007.12109 The deletion bound counts choices of unmatched indices above free-group return words. It controls the zero-loop endpoint for complementary alphabets but overcounts distinct positive-gap words and has no arc separation. |
| C2 | web | zbMATH Zbl 1108.92016 | Asymptotic expected number of base pairs in optimal secondary structure for random RNA using the Nussinov-Jacobson energy model | relative | Abstract, p. 759 — “we study asymptotics of the expected maximum number of base pairs” https://people.scs.carleton.ca/~kranakis/Papers/journals/DAM6519.pdf Their general limit and binary threshold estimates concern moments of optimal scores. Those moments do not specify exponential probabilities of near-perfect scores. |
| C3 | web | zbMATH | RNA secondary structures having a compatible sequence of certain nucleotide ratios | relative | Abstract — “Given a random RNA secondary structure” https://arxiv.org/abs/1603.03653 Their convex region tests whether a sampled structure has any compatible sequence of prescribed composition. Here the sampled object is a word and the witness varies. |
| C4 | web | DataCite | Asymptotics of Canonical and Saturated RNA Secondary Structures | relative | Abstract — “Here we compute the asymptotic number of saturated structures” https://arxiv.org/abs/0908.4003 Saturation restricts the structures being enumerated. A word can support many such structures, so their asymptotic counts cannot give the required union size. |
| C5 | web | Google Scholar (keyed) | Combinatorics of saturated secondary structures of RNA | relative | Abstract, p. 1640 — “the number of saturated secondary structures having k base pairs” https://kleidi.bc.edu/clotelab/pub/locOptJCBreprint.pdf Maximality under insertion of one pair defines a local optimum. Counting these folds by pair number leaves multiplicity across sequences unresolved. |
| C6 | web | OEIS | OEIS A035610: cogrowth of the free group of rank 2, g.f. 3/(1+2*sqrt(1-12x)) | relative | A035610, name and Elder comment — “is the cogrowth function of the free group of rank 2” https://oeis.org/A035610 The generating function gives growth 12 per pair for perfect Watson–Crick words at zero loop length. It has no variable for unmatched positions or minimum span. |
| C7 | web | web | DNA codes that avoid secondary structures | relative | §III.A, Theorems 3.3–3.4 — “the number of indices” https://arxiv.org/pdf/cs/0508055 The statistic counts complementary positions at prescribed offsets. The generating function imposes shift restrictions without optimizing disjoint noncrossing pairs over all offsets. |
| C8 | web | arXiv:2007.12109 / Zbl 1519.92159 (Indian J. Pure Appl. Math. 54, 2023) | Random words in free groups, non-crossing matchings and RNA secondary structures | relative | Theorem 1 and §3, pp. 9–11 — “represents the trivial element in the free group” https://arxiv.org/abs/2007.12109 The same paper uses return probabilities for a free group to bound a lower tail and prove positive typical unmatched density. Arbitrary symmetric relations and positive hairpin lengths are outside this reduction. |
| C9 | web | Zbl 1108.92016 / doi:10.1016/j.dam.2005.04.022 (Discrete Appl. Math. 155, 2007) | Asymptotic expected number of base pairs in optimal secondary structure for random RNA using the Nussinov-Jacobson energy model | relative | Abstract, p. 759 — “we provide estimates of the limit for the binary alphabet” https://people.scs.carleton.ca/~kranakis/Papers/journals/DAM6519.pdf This second citation concerns the same mean optimum for random sequences with a threshold. It gives no distinct-word entropy expansion at vanishing gap density. |
| C10 | web | arXiv:1603.03577 / Zbl 1432.68374 (CPM 2015; Algorithmica 79, 2017) | Combinatorial RNA design: designability and structure-approximating algorithm | relative | Abstract — “a complete characterization for designable structures without unpaired bases” https://arxiv.org/abs/1603.03577 Designability asks for a sequence realizing a specified target as its optimum. Counting words with any sufficiently large compatible fold drops the prescribed target and uniqueness conditions. |
| C11 | web | Zbl 1234.68216 / doi:10.1007/11753681_12 (2006) | Hairpin structures in DNA words | relative | Abstract — “We study their algebraic properties and their computational complexity.” https://cs.uwaterloo.ca/~lila/pdfs/Hairpin%20structures%20in%20DNA%20words.pdf Language tests for hairpin avoidance and maximal sets under involutions do not enumerate distinct strings by the best total size of a planar matching. |
| C12 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/fominykh-1205.2174-road-coloring-game/TARGET.md | fominykh 1205.2174 road coloring game | irrelevant | TARGET.md, problem statement — “Alice who plays first wins if the resulting DFA is synchronizing” The game labels outgoing edges to synchronize an automaton. Its winning strategy problem gives no count of strings with planar pairings. |
| C13 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/fortnow-1012.2034-linear-robust-simulations/TARGET.md | fortnow 1012.2034 linear robust simulations | irrelevant | TARGET.md, problem statement — “arbitrarily large linear stretches of inputs” These intervals specify input lengths where complexity simulations agree. They impose no compatibility constraints or enumeration of foldable strings. |
| C14 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/kuivinen-0606057-maxones-is12-is10/TARGET.md | kuivinen 0606057 maxones is12 is10 | irrelevant | TARGET.md, problem statement — “the open questions in the two occurrence case are certain constraint languages” The bounded-occurrence Boolean optimization concerns weighted satisfying assignments. Occurrence bounds on variables supply no noncrossing word matching model. |
| C15 | web | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/schridde-1205.4124-bdc-dji-conjecture/TARGET.md | schridde 1205.4124 bdc dji conjecture | irrelevant | TARGET.md, problem statement — “The bipartite double cover graph” Circular planarity constrains permanent minors of a graph gadget. Those signatures do not count distinct labels admitting a fold on ordered positions. |
| C16 | arxiv | arXiv:1710.10616 | k-Foldability of Words | relative | §3.2, equation (1) — “the number of foldable words of length 2n as n approaches infinity is asymptotically” https://arxiv.org/abs/1710.10616 For q=2h complementary symbols with h≥2, equation (1) gives growth 8h−4 per pair at s=ℓ=0. Their closed walks and quoted tree series do not encode positive minimum spans or general compatibility graphs. |
| C17 | arxiv | arXiv:1501.03238 | Valid plane trees: Combinatorial models for RNA secondary structures with Watson-Crick base pairs | relative | Abstract — “the proportion of words with at least one valid plane tree goes to zero” https://arxiv.org/abs/1501.03238 The vanishing proportion for perfectly matched complementary sequences does not fix its exponential rate or allow a prescribed density of unmatched positions. |
| C18 | arxiv | arXiv:1901.10238 | A note on some conjectures about combinatorial models for RNA secondary structures | relative | Abstract — “numbers of valid plane trees for given primary sequences” https://arxiv.org/abs/1901.10238 These conjectures count tree witnesses for individual sequences. Determining how many sequences admit any witness at a positive gap density requires different information. |
| C19 | arxiv | arXiv:1109.5410 | New alphabet-dependent morphological transition in a random RNA alignment | relative | Abstract — “The strict upper and lower bounds” https://arxiv.org/abs/1109.5410 The critical alphabet bounds concern the typical paired fraction as alphabet size varies. They do not determine rare near-perfect word counts at fixed alphabet and loop length. |
| C20 | arxiv | arXiv:1307.2170 | New phase transition in random planar diagrams and RNA-type matching | relative | Abstract — “a symmetric random matrix with independent identically distributed entries” https://arxiv.org/abs/1307.2170 Independent positional contacts differ from contacts induced by shared random letters. A critical contact probability cannot determine rates for each fixed pairing graph. |
| C21 | arxiv | arXiv:1112.4610 | Combinatorics of locally optimal RNA secondary structures | relative | Abstract — “the asymptotic number of secondary structures that are locally optimal” https://arxiv.org/abs/1112.4610 A local optimum under stacking energy is a structural object. Its count retains multiple possible folds for the same word. |
| C22 | arxiv | arXiv:2407.06220 | Exact enumeration of RNA secondary structures by helices and loops | relative | Abstract — “a given joint size distribution of helices and loops” https://arxiv.org/abs/2407.06220 Their structural refinements could help count witnesses but supply no correction for overlaps among words compatible with different witnesses. |
| C23 | arxiv | arXiv:1805.08118 | On the Complexity of the Cogrowth Sequence | relative | Abstract — “the number of words of length $n$ over the alphabet $S$ that are equal to one” https://arxiv.org/abs/1805.08118 The recursion obstruction for amenable groups of superpolynomial growth concerns exact identity words. It provides no deletion-density expansion or loop restriction. |
| C24 | arxiv | arXiv:1307.7820 | Faster Algorithms for RNA-folding using the Four-Russians method | relative | Abstract — “We call this the two-vector method” https://arxiv.org/abs/1307.7820 Preprocessing speeds optimization on one sequence. A running time bound does not control the distribution of optima across all input words. |
| C25 | oeis | https://oeis.org/A183135 | A183135 — Words built by inserting doublets | relative | A183135, name and comments — “that can be built by repeatedly inserting doublets into the initially empty word” https://oeis.org/A183135 Doublet insertion gives the perfect equal-letter model, and the free-group comment covers complementary letters. Neither enumeration has gaps or a minimum hairpin constraint. |
| C26 | core | https://core.ac.uk/works/6088805 | Ambiguity of context-free languages as a function of the word length | relative | Abstract — “die Anzahl der Ableitungsbäume in Abhängigkeit von der Länge” https://core.ac.uk/works/6088805 The degree of ambiguity tracks derivation trees per word. It does not give the number of different yields at each pair of production counts. |
| C27 | core | https://core.ac.uk/works/18177371 | Context-free languages of sub-exponential growth | relative | Abstract — “context-free languages of intermediate growth were nonexistent” https://core.ac.uk/works/18177371 The growth dichotomy for a whole language does not evaluate exponential growth constants on slices of fixed singleton density. |
| C28 | web | https://www.its.caltech.edu/~matilde/GrowthErgodicityLanguages.pdf | Growth and ergodicity of context-free languages | relative | Abstract — “if growth is considered with respect to the ambiguity degrees, then the assumption of unambiguity may be dropped” https://www.its.caltech.edu/~matilde/GrowthErgodicityLanguages.pdf For ambiguous grammars their extension weights ambiguity. Forbidding subwords also differs from constraining the span within an existentially chosen parse. |
| C29 | datacite | https://doi.org/10.6084/m9.figshare.c.3633344.v1 | RNAdualPF: software to compute the dual partition function with sample applications in molecular evolution theory | relative | Abstract — “of all RNA nucleotide sequences a compatible with target structure s 0” https://doi.org/10.6084/m9.figshare.c.3633344.v1 This partition function sums sequence weights for one fixed target. Summing those quantities over eligible targets would repeatedly count shared sequences. |
| C30 | datacite | https://doi.org/10.5281/zenodo.594068 | RNAentropy: Two cubic time algorithms to compute the RNA thermodynamic structural entropy | relative | Abstract — “It computes structural entropy (H) for a given sequence S” https://doi.org/10.5281/zenodo.594068 Thermodynamic entropy measures uncertainty over structures conditional on a sequence. The requested rate measures growth of a set of sequences. |

## Unavailable

- scholar: the external script exit 3 at 2026-12-28T04:36:14Z: "refused: cap SERPER_DAY_STOP: 1500 Serper searches in the last 24 hours (stop at 1500)"

## Not searched
 
- Scholar was unavailable at the daily cap. The free web was used for A. Unindexed seminar notes and print-only monographs were not searched.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

A. Probability. For iid uniform letters on any q ≥ 2 symbols, any fixed nonempty symmetric compatibility matrix A (loops allowed), and fixed minimum interior length ℓ ≥ 0, let U be the minimum unmatched count over planar partial matchings. At n=2m+floor(tm), every t>0, the log probability of U≤floor(tm) divided by m tends to G(t)−(2+t)log q. Seek a lower-tail large deviation theorem through quadratic order where specified as t decreases to zero after this limit, including the rank-one binomial tail and the jump for unrestricted pairing.

B. Formal languages. Use S → ε | aS | aSbS for every terminal a and each allowed ordered pair ab, requiring the enclosed yield to have length at least ℓ in the last production. Grade by paired productions m and singleton productions floor(tm). For every fixed grammar of this form and t>0 count the support of the yield series, collapsing all parses of each string at that grade. Its natural log growth per m should have the stated concavity, three graph classes and six small-t expansions with the same coefficients and errors. Search for broader results on growth of ambiguous languages with bounded deletions.

A. Scholar attempted `"non-crossing matchings" "random words" large deviations RNA` and refused at the daily cap. The same query on the free web returned Gadgil and Krishnapur (C1/C8). Their §3 inequality (3) is a one-sided counting bound. For the complementary alphabet it combines with C16 to determine the zero-loop endpoint, but the deletion multiplicity is significant at fixed positive t.

B. CORE returned ten records for `ambiguous context-free languages growth rate distinct words deletion distance`, including C26–27. The same web query located C28. The grammar may have many parses, so the growth theorem with ambiguity weights does not specialize to its support. The span condition applies to a chosen derivation, not to a forbidden substring.

## Additional web searches

- `"non-crossing matchings" "random words" large deviations RNA` — C1 and C8.
- `ambiguous context-free languages growth rate distinct words deletion distance` — C28.
- `site:arxiv.org RNA folding non-crossing matchings entropy random sequences` — structure and thermodynamic models.
- `"foldable" "words" noncrossing perfect matchings enumeration RNA` — C16 and C17.
- `"RNA" "perfect matching" random sequences phase transition alphabet planar matching` — C20.
- `"folding entropy" "minimum loop" DNA "6517"` — no results.
- `site:arxiv.org "foldable words" "asymptotic" valid plane trees` — C16.
- `"matching" "random RNA" "unmatched" large deviations alphabet Nechaev words perfect` — C1 and independent-contact models.
- `"foldable words" partial matchings unmatched letters enumeration generalizations` — tree multiplicities.
- `"cogrowth" free group "deletion" random words cancellation norm large deviations` — subgroup cogrowth, no matching-density theorem.
- `"RNA" "minimum hairpin" asymptotic number distinct sequences folding base pairs` — fold prediction and neighboring structures.
- `Black Drellich Tymoczko "Valid plane trees" site:arxiv.org RNA` and `Nechaev alphabet random RNA phase transition perfect matching site:arxiv.org alphabet size` — C17–20.
- `"alphabet" "perfect" matching random RNA alphabet size planar matchings Pagnani Nechaev arxiv` — typical matched fraction and critical alphabet studies.

## Scope and direct implications

The eleven supplied citations are retained in order, including two repeated papers. The four repository targets are C12–15. C2/C9 additionally checked against Theorems 9, 11 and 15 in the author copy. Their superadditive expectation argument does not estimate an exponentially small tail. C6 and C25 count perfect words. The quoted regular-tree return formula in C16 and the return bound in C1 concern complementary letters and allow adjacent matches. Requiring a positive loop prevents a nonempty perfect fold, so returning to the tree root cannot implement that constraint. C7 counts fixed shifts that can share indices. Neither the coding results nor their use of the Nussinov algorithm supplies a distinct-word count over optimal matchings. The graph gadget in C15 concerns minors of one permanent and offers no operation to collapse several witnesses for each label string. No stated or cited result reviewed gives a short specialization to the entire theorem.

