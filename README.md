# Fuglede's Conjecture on $\mathbb{Z}_{P^2 Q^2 R}$ (Lean 4 Formalization)

Lean 4 formalization accompanying:

- **Paper**: *Unconditional Resolution of Fuglede's Conjecture on $\mathbb{Z}_{P^2 Q^2 R}$ for All Distinct Primes and All Orderings* (`hexagon:2612.00680v1`, https://hexagonmath.org/2612.00680v1)
- **Complete Archive (PDF + LaTeX + SymPy + Lean 4)**: https://doi.org/10.5281/zenodo.24932500

## Structure

- `Challenge.lean`: Mathlib-only headline structural, spectral-avoidance, and Regime-3 Positivstellensatz statements.
- `Solution.lean`: Proves every `Challenge` declaration by importing `Fuglede.Zp2q2r`.
- `Fuglede/Zp2q2r/`: Complete 12-module formalization (4,094 lines, 208 theorems/lemmas, 0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `comparator.json` & `formalization.yaml`: Palomar Comparator and metadata configuration.
