# Fuglede's conjecture in the cyclic group of order P²Q²R

**Author and responsible maintainer:** 鼠田源五郎.

For all distinct primes P, Q and R, a nonempty subset of the cyclic group of
order P²Q²R is spectral if and only if it admits a unique translational tiling.
The claim covers every ordering of the primes and all positions of 2.

`MainStatement.lean` defines the actual Fourier and tiling predicates.
`Challenge.lean` states the problem; its intentional placeholder is not imported
by `Solution.lean`. The latter proves the same statement. Its only axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

To build: `lake exe cache get`, then `lake build Solution`. To reproduce the
isolated comparison on a compatible Linux host: `./verify.sh`.
A Lean build is not the same as Palomar registry acceptance.

AI systems produced the mathematical arguments and formalization under human
direction. No independent human verification is claimed. The primary code
retains the repository's Apache-2.0 license; the separately identified
`FugledeAudit/` material retains its upstream MIT notice.
