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
   (e.g., $(5, 3)$ and $(3, 5)$ both have imbalance $1/4$), along the boundary $x = 0$ for integer
   multiples (e.g., $(0, 1)$ and $(0, 2)$ both have imbalance $1$ and satisfy
   $(0, 1) = \frac{1}{2}(0, 2)$ over $\mathbb{Q}_{>0}$ without being integer multiples), and at
   $(0, 0)$ / $\alpha = 0$ (where $|0 - 0| / (0 + 0)$ is indeterminate and $(0, 0) = 0 \cdot (2, 1)$
   breaks the converse).
2. **Euclidean-plane norm and $\mathbb{P}^2$ metric remark (`main.tex:85-91`)**: the function
   $\|(x, y)\| = |x - y| / (x + y)$ is neither positively homogeneous of degree $1$ nor definite
   (nor defined on $x + y = 0$ or nonnegative when $x + y < 0$), and therefore is not a norm on
   $\mathbb{R}^2$; likewise $d(x, y) = \|y - x\|$ fails definiteness and nonnegativity on
   $\mathbb{P}^2$.

## Main declarations

- `Papers.arxiv_2507_16821.errata_injectivity_non_integral_counterexample`: $(6, 4)$ and $(9, 6)$
  have equal imbalance $1/5$ without an integer scalar factor in either direction.
- `Papers.arxiv_2507_16821.errata_injectivity_symmetry_counterexample`: $(5, 3)$ and $(3, 5)$
  have equal imbalance $1/4$ without being rational scalar multiples.
- `Papers.arxiv_2507_16821.errata_injectivity_zero_counterexample`: $(0, 1)$ and $(0, 2)$ have
  equal imbalance $1$ without $(0, 1)$ being an integer scalar multiple of $(0, 2)$ (though
  $(0, 1) = \frac{1}{2}(0, 2)$ over $\mathbb{Q}_{>0}$).
- `Papers.arxiv_2507_16821.errata_injectivity_zero_pair_counterexample`: $(0, 0) = 0 \cdot (2, 1)$
  violates the converse of Theorem 2 even under totalized division, and $(0, 0)$ is not a positive
  rational multiple of $(1, 1)$.
- `Papers.arxiv_2507_16821.errata_real_plane_not_norm_counterexample`: failure of positive
  homogeneity for $|x - y| / (x + y)$ on $\mathbb{R}^2$.
- `Papers.arxiv_2507_16821.errata_real_plane_not_norm_definite_counterexample`: failure of
  definiteness for $|x - y| / (x + y)$ at $(1, 1) \ne (0, 0)$.
- `Papers.arxiv_2507_16821.errata_primes_prod_naive_dist_counterexample`: failure of definiteness
  and nonnegativity for $d((p_1, q_1), (p_2, q_2)) = \|(p_2 - p_1, q_2 - q_1)\|$ on $\mathbb{P}^2$.

## Source correspondence

- Theorem 2 (`main.tex:120, 155`): `errata_injectivity_non_integral_counterexample`,
  `errata_injectivity_symmetry_counterexample`, `errata_injectivity_zero_counterexample`,
  `errata_injectivity_zero_pair_counterexample`.
- Euclidean-plane norm and $\mathbb{P}^2$ metric remark (`main.tex:85-91`):
  `errata_real_plane_not_norm_counterexample`, `errata_real_plane_not_norm_definite_counterexample`,
  `errata_primes_prod_naive_dist_counterexample`.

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

/-- Boundary counterexample at $0$ for integer scaling in Theorem 2 (`main.tex:120`): $(0, 1)$
and $(0, 2)$ have equal imbalance $1$, yet $(0, 1)$ is not a nonnegative integer multiple of
$(0, 2)$ (over $\mathbb{Q}_{>0}$, $(0, 1) = \frac{1}{2}(0, 2)$). -/
theorem errata_injectivity_zero_counterexample :
    imbalanceNat 0 1 = imbalanceNat 0 2 ∧
      ¬ ∃ α : ℕ, 0 = α * 0 ∧ 1 = α * 2 := by
  refine ⟨?_, ?_⟩
  · rw [imbalanceNat_comm 0 1, imbalanceNat_comm 0 2,
      imbalanceNat_of_le (by decide), imbalanceNat_of_le (by decide)]
    norm_num
  · rintro ⟨α, _, h2⟩
    omega

/-- Counterexample at $(0, 0)$ and $\alpha = 0$ for Theorem 2 (`main.tex:120`): $(0, 0) =
0 \cdot (2, 1)$ with $\alpha = 0 \in \mathbb{Z}_{\ge 0}$ while $\delta(0, 0) \ne \delta(2, 1)$
(even under totalized division), and $\delta(0, 0) = \delta(1, 1)$ without $(0, 0)$ being a
positive rational multiple of $(1, 1)$. -/
theorem errata_injectivity_zero_pair_counterexample :
    (0 = 0 * 2 ∧ 0 = 0 * 1 ∧ imbalanceNat 0 0 ≠ imbalanceNat 2 1) ∧
      (imbalanceNat 0 0 = imbalanceNat 1 1 ∧
        ¬ ∃ α : ℚ, 0 < α ∧ (0 : ℚ) = α * (1 : ℚ) ∧ (0 : ℚ) = α * (1 : ℚ)) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [imbalanceNat_self, imbalanceNat_of_le (by decide)]
    norm_num
  · rw [imbalanceNat_self, imbalanceNat_self]
  · rintro ⟨α, hα, h0, _⟩
    linarith

/-- Counterexample to the remark (`main.tex:85`) calling $\|(x, y)\| = |x - y| / (x + y)$ a norm
on $\mathbb{R}^2$: scaling $(1, 1/2)$ by $2$ leaves $\delta_{\mathbb{R}}(2, 1) = 1/3$ unchanged
instead of doubling it. -/
theorem errata_real_plane_not_norm_counterexample :
    imbalanceReal (2 * 1) (2 * (1 / 2)) ≠ 2 * imbalanceReal 1 (1 / 2) := by
  rw [imbalanceReal_scale_invariant (by norm_num : (0 : ℝ) < 2),
    imbalanceReal_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  norm_num

/-- Definiteness counterexample to the norm remark (`main.tex:85`): $(1, 1) \ne (0, 0)$ satisfies
$\|(1, 1)\|_{\delta_{\mathbb{R}}} = 0$. -/
theorem errata_real_plane_not_norm_definite_counterexample :
    imbalanceReal 1 1 = 0 ∧ ((1 : ℝ), (1 : ℝ)) ≠ (0, 0) := by
  refine ⟨imbalanceReal_self 1, ?_⟩
  intro h
  have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
  norm_num at h1

/-- Counterexample to the remark (`main.tex:89-91`) claiming $d(x, y) = \|y - x\|$ defines a
metric on $\mathbb{P}^2$: $(2, 2) \ne (3, 3)$ in $\mathbb{P}^2$ yields $d((2, 2), (3, 3)) = 0$,
and $(5, 3), (2, 2) \in \mathbb{P}^2$ yield $d((5, 3), (2, 2)) < 0$. -/
theorem errata_primes_prod_naive_dist_counterexample :
    (Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5) ∧
      imbalanceReal ((3 : ℝ) - 2) ((3 : ℝ) - 2) = 0 ∧
      imbalanceReal ((2 : ℝ) - 5) ((2 : ℝ) - 3) < 0 := by
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · norm_num [imbalanceReal_def]
  · rw [imbalanceReal_def]
    norm_num

end

end Papers.arxiv_2507_16821
