# Erdős Problem #885 (negative answer) from a uniform bound for points on curves of genus 5: Palomar snapshot

This branch is the snapshot submitted to the Palomar registry. The `main` branch holds the full release.

**Result.** `Challenge.lean` states, and `Solution.lean` proves, that a uniform bound for the rational points of the curves y_j² = d_j² + 4x (j = 1, …, 4; distinct natural numbers d_j) implies the negation of Erdős Problem 885 in its formal-conjectures form (`Erdos885.erdos_885`, commit 599cfdf). Axioms: propext, Classical.choice, Quot.sound.

**Proof.** If d ∈ D(N) with N = ab, then d² + 4N = (a + b)². Four common elements of the sets D(N) therefore give rational points with x = N on one such curve, and the bound limits the number of N. The bound follows from the Bombieri–Lang conjecture by Caporaso, Harris and Mazur (J. Amer. Math. Soc. 10 (1997)); Alon, Angel, Benjamini and Lubetzky (Israel J. Math. 188 (2012)) use the same consequence.

**Build.** Lean v4.37.0-rc1, Mathlib `31ce06ea`: `lake exe cache get && lake build`.

**License.** Apache-2.0 for the whole snapshot (`LICENSE`). Definitions and statements copied from formal-conjectures (Google DeepMind) are under its Apache-2.0 licence, as noted in each file.

Max Guillabert (CRX), 8 December 2026.
