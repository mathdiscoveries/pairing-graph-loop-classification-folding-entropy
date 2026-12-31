# Proof obligations and scope

All statements in the comparison have library proofs. There are no external theorem hypotheses or open problems required by the library.

The principal counting difficulty is multiplicity. A word can admit several matchings, so separate lower bounds for the possible folds need a decoding argument. For a fixed finite alphabet of size at least two and a nonempty symmetric relation of rank at least two, the library counts distinct aligned strand pairs. It admits a restricted set of concatenations with uniquely recoverable cuts. For minimum loops one through four it builds binary trees with straight stacks at both ends of each edge. The proof bounds the loss from words with misleading runs and recovers the tree from the other words. For longer loops a single chain suffices.

The estimates are asymptotic as the positive gap density tends to zero with the graph and minimum loop fixed. The zero-loop jump bound in rank at least two does not identify the exact right limit in general. The computational examples in the companion paper are separate from the proofs.
