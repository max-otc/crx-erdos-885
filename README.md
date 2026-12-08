# Erdős Problem #885 from L. Alpöge's uniform Bombieri–Lang statement

**Credit.** Alon, Angel, Benjamini and Lubetzky (Israel J. Math. 188 (2012)) showed in substance that uniform bounds for rational points on curves, which Caporaso, Harris and Mazur derive from the Bombieri–Lang conjecture, give a negative answer. The link to Problem 885 was written on 20 November 2026 in `1337isnot1337/solved-conjectures` (`docs/erdos-rosenfeld-research.md`). This repository adds a Lean 4 proof of the negative answer from Alpöge's statement.

**Statement.** Erdős Problem #885, copied verbatim from formal-conjectures (`ErdosProblems/885.lean`) as `FCStatement` (`AbcCond/Erdos885.lean`). The Lean proves `¬ FCStatement`.

**Hypothesis.** `UniformBombieriLang.Statement`, released by L. Alpöge on 7 December 2026 (`Alpoge/`, fetched by `fetch-alpoge.sh` and checked by SHA-256; its proof is not yet released). Only its `Count` part is used.

**Method.** If `d ∈ D(N)` with `N = ab`, then `d² + 4N = (a + b)²`. Four common elements `d_j` therefore give rational points on `{y_j² = x + d_j²}` in `ℂ⁵`. `AbcCond/FourSquaresUBL.lean` checks the *general type* condition of `Count` directly. The derivation `d/dy₀` extends from `ℂ(y₀)` to the function field, and the forms `1/(y₁y₂y₃)` and `y₀/(y₁y₂y₃)` are regular at every valuation ring that contains `ℂ`. No genus is computed. The count is at most `ack 23 6`.

**Theorems** (namespace `AbcCond.Erdos885UBL`):

| Theorem | Statement | Axioms |
|---|---|---|
| `uniformSquares4_of_uniformBombieriLang` | `UniformBombieriLang.Statement → UniformSquares4` | propext, Classical.choice, Quot.sound |
| `erdos_885_of_uniformBombieriLang` | `UniformBombieriLang.Statement → ¬ FCStatement` | propext, Classical.choice, Quot.sound |
| `erdos_885` | `¬ FCStatement` from Alpöge's statement | also `sorryAx` until his proof is released |

**Build.** Lean v4.37.0-rc1, Mathlib `31ce06ea`: `./fetch-alpoge.sh && lake exe cache get && lake build`.

**License.** Apache-2.0 for `AbcCond/`. The files in `Alpoge/` belong to their author (`Alpoge/SOURCE.md`).

Max Guillabert (CRX), 8 December 2026.
