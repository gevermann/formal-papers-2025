module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noémie C. Combe, "Quantum Geometry insights
   in Deep Learning", arXiv:2503.02655 (v1), https://arxiv.org/abs/2503.02655. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02655.WishartGeometry

/-!
# Counterexamples for `arXiv:2503.02655v1`

Provides a compiling counterexample demonstrating that for $1 \le m < n$ (specifically $n = 2$,
$m = 1$), the set $\mathcal{W}_{n,m} = \{ W W^T \mid W \in \mathbb{R}^{n \times m} \}$ is **not**
closed under matrix addition (and therefore not a convex cone), refuting the unquantified
additivity step in the proof of Theorem 1 (`main.tex`, lines 57,
342, and 389–401) unless $m \ge n$ (or $n = 0$).

## Main declarations

* `Papers.arxiv_2503_02655.errataCounterexampleSigma₁`: Rank-1 PSD matrix
  $S_1 = \mathrm{diag}(1, 0) \in \mathcal{W}_{2,1}$.
* `Papers.arxiv_2503_02655.errataCounterexampleSigma₂`: Rank-1 PSD matrix
  $S_2 = \mathrm{diag}(0, 1) \in \mathcal{W}_{2,1}$.
* `Papers.arxiv_2503_02655.errataCounterexample_wishartCone_not_add_closed`:
  Proof that $S_1 \in \mathcal{W}_{2,1}$ and $S_2 \in \mathcal{W}_{2,1}$, whereas
  $S_1 + S_2 = I_2 \notin \mathcal{W}_{2,1}$ because $\mathrm{rank}(I_2) = 2 > 1 = \min(2, 1)$.

## Source correspondence

* `main.tex`, Section 1.1 (`Theorem 1`, line 57) and Section 3.2
  (`Theorem 1`, line 342; proof lines 389–401).
-/

public section

open Matrix

namespace Papers.arxiv_2503_02655

/-- Rank-1 matrix $S_1 = \mathrm{diag}(1, 0) = w_1 w_1^T$ with
$w_1 = (1, 0)^T \in \mathbb{R}^{2 \times 1}$. -/
@[expose] def errataCounterexampleSigma₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 0]

/-- Rank-1 matrix $S_2 = \mathrm{diag}(0, 1) = w_2 w_2^T$ with
$w_2 = (0, 1)^T \in \mathbb{R}^{2 \times 1}$. -/
@[expose] def errataCounterexampleSigma₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, 1]

lemma errataCounterexampleSigma₁_mem :
    errataCounterexampleSigma₁ ∈ wishartCone 2 1 := by
  refine ⟨Matrix.of fun i _ ↦ ![1, 0] i, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataCounterexampleSigma₁, Matrix.mul_apply]

lemma errataCounterexampleSigma₂_mem :
    errataCounterexampleSigma₂ ∈ wishartCone 2 1 := by
  refine ⟨Matrix.of fun i _ ↦ ![0, 1] i, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataCounterexampleSigma₂, Matrix.mul_apply]

lemma errataCounterexampleSigma_sum_eq_one :
    errataCounterexampleSigma₁ + errataCounterexampleSigma₂ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errataCounterexampleSigma₁, errataCounterexampleSigma₂]

/-- **Counterexample to unquantified convexity of $\mathcal{W}_{n,m}$ (`Theorem 1`, `main.tex`
lines 57, 342, 389–401)**: for $n = 2, m = 1$, both $S_1 = \mathrm{diag}(1, 0)$ and
$S_2 = \mathrm{diag}(0, 1)$ lie in $\mathcal{W}_{2,1}$, yet their sum
$S_1 + S_2 = I_2$ has rank $2 > 1 = \min(2, 1)$ and therefore does not belong to
$\mathcal{W}_{2,1}$. -/
theorem errataCounterexample_wishartCone_not_add_closed :
    errataCounterexampleSigma₁ ∈ wishartCone 2 1 ∧
      errataCounterexampleSigma₂ ∈ wishartCone 2 1 ∧
      errataCounterexampleSigma₁ + errataCounterexampleSigma₂ ∉ wishartCone 2 1 := by
  refine ⟨errataCounterexampleSigma₁_mem, errataCounterexampleSigma₂_mem, fun hmem ↦ ?_⟩
  rw [errataCounterexampleSigma_sum_eq_one] at hmem
  have hrank := rank_le_min_of_mem_wishartCone hmem
  rw [Matrix.rank_one, Fintype.card_fin] at hrank
  omega

end Papers.arxiv_2503_02655
