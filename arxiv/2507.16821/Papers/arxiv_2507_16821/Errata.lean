module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Imbalance Prime
   Sieving: Every Prime Gap Is a Result of a Möbius Imbalance Obstruction", arXiv:2507.16821
   (v1), https://arxiv.org/abs/2507.16821v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16821.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples (`arXiv:2507.16821v1`)

Machine-checked counterexamples documenting the statement discrepancies recorded in
`README.md#formalization-notes`:

1. **Theorem 2 (`main.tex:120, 155`)**: the literal claim that for all $x, y, u, v \in
   \mathbb{Z}_{\ge 0}$, $\delta(x, y) = \delta(u, v)$ implies $(x, y) = \alpha (u, v)$ for some
   $\alpha \in \mathbb{Z}_{\ge 0}$ fails for non-integral rational ratios (e.g., $(6, 4)$ and
   $(9, 6)$ both have imbalance $1/5$, with ratio $2/3 \notin \mathbb{Z}$), for swapped pairs
   (e.g., $(5, 3)$ and $(3, 5)$ both have imbalance $1/4$), and along the boundary $x = 0$
   (e.g., $(0, 1)$ and $(0, 2)$ both have imbalance $1$).
2. **Euclidean-plane norm remark (`main.tex:85`)**: the function $\|(x, y)\| = |x - y| / (x + y)$
   is not homogeneous of degree $1$ (nor defined on $x + y = 0$) and therefore is not a norm on
   $\mathbb{R}^2$.

## Main declarations

- `Papers.arxiv_2507_16821.errata_injectivity_non_integral_counterexample`: $(6, 4)$ and $(9, 6)$
  have equal imbalance $1/5$ without an integer scalar factor in either direction.
- `Papers.arxiv_2507_16821.errata_injectivity_symmetry_counterexample`: $(5, 3)$ and $(3, 5)$
  have equal imbalance $1/4$ without being rational scalar multiples.
- `Papers.arxiv_2507_16821.errata_injectivity_zero_counterexample`: $(0, 1)$ and $(0, 2)$ have
  equal imbalance $1$ without being rational scalar multiples.
- `Papers.arxiv_2507_16821.errata_real_plane_not_norm_counterexample`: failure of positive
  homogeneity for $|x - y| / (x + y)$ on $\mathbb{R}^2$.

## Source correspondence

- Theorem 2 (`main.tex:120, 155`): `errata_injectivity_non_integral_counterexample`,
  `errata_injectivity_symmetry_counterexample`, `errata_injectivity_zero_counterexample`.
- Euclidean-plane norm remark (`main.tex:85`): `errata_real_plane_not_norm_counterexample`.

## Formalization Notes

All items in this file correspond directly to `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2507_16821

public section

/-- Counterexample to the integer-multiplier claim in Theorem 2 (`main.tex:120, 155`):
the pairs $(6, 4)$ and $(9, 6)$ have equal imbalance $1/5$, yet neither is an integer multiple
of the other. -/
theorem errata_injectivity_non_integral_counterexample :
    imbalanceNat 6 4 = imbalanceNat 9 6 ∧
      (¬ ∃ α : ℕ, 6 = α * 9 ∧ 4 = α * 6) ∧
      (¬ ∃ α : ℕ, 9 = α * 6 ∧ 6 = α * 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [imbalanceNat_of_le (by decide), imbalanceNat_of_le (by decide)]
    norm_num
  · rintro ⟨α, h1, _⟩
    omega
  · rintro ⟨α, h1, _⟩
    omega

/-- Counterexample to unoriented scaling in Theorem 2 (`main.tex:120`): the pairs $(5, 3)$ and
$(3, 5)$ have equal imbalance $1/4$, yet $(5, 3)$ is not a rational scalar multiple of $(3, 5)$. -/
theorem errata_injectivity_symmetry_counterexample :
    imbalanceNat 5 3 = imbalanceNat 3 5 ∧
      ¬ ∃ α : ℚ, (5 : ℚ) = α * (3 : ℚ) ∧ (3 : ℚ) = α * (5 : ℚ) := by
  refine ⟨imbalanceNat_comm 5 3, ?_⟩
  rintro ⟨α, h1, h2⟩
  linarith

/-- Boundary counterexample at $0$ for Theorem 2 (`main.tex:120`): $(0, 1)$ and $(0, 2)$ have
equal imbalance $1$, yet $(0, 1)$ is not a nonnegative integer multiple of $(0, 2)$. -/
theorem errata_injectivity_zero_counterexample :
    imbalanceNat 0 1 = imbalanceNat 0 2 ∧
      ¬ ∃ α : ℕ, 0 = α * 0 ∧ 1 = α * 2 := by
  refine ⟨?_, ?_⟩
  · rw [imbalanceNat_comm 0 1, imbalanceNat_comm 0 2,
      imbalanceNat_of_le (by decide), imbalanceNat_of_le (by decide)]
    norm_num
  · rintro ⟨α, _, h2⟩
    omega

/-- Counterexample to the remark (`main.tex:85`) calling $\|(x, y)\| = |x - y| / (x + y)$ a norm
on $\mathbb{R}^2$: scaling $(1, 1/2)$ by $2$ leaves $\delta_{\mathbb{R}}(2, 1) = 1/3$ unchanged
instead of doubling it. -/
theorem errata_real_plane_not_norm_counterexample :
    imbalanceReal (2 * 1) (2 * (1 / 2)) ≠ 2 * imbalanceReal 1 (1 / 2) := by
  rw [imbalanceReal_scale_invariant (by norm_num : (0 : ℝ) < 2),
    imbalanceReal_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  norm_num

end

end Papers.arxiv_2507_16821
