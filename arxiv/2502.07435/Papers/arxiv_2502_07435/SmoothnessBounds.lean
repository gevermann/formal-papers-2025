module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothé Taminiau, Estelle Massart, Geovani
   Nunes Grapiglia, "Enhancing finite-difference based derivative-free optimization methods with
   machine learning", arXiv:2502.07435, https://arxiv.org/abs/2502.07435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07435.Defs

import PaperLib.Optimization.FirstOrder.Zoutendijk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Difference Accuracy, Inner-Loop Termination, and Descent Bounds

Error bounds for forward finite-difference gradient approximations `fwdDiffGrad`, inner-loop
termination and step-size control for `baseInnerIdx`, uniform scale-parameter bounds
`σ_k ≤ σ_max`, and per-iteration sufficient decrease `f(x_k) - f(x_k⁺) ≥ ‖∇f(x_k)‖₂² / (2 C_f)`
for the Base Method with Surrogate Heuristic (`\label{lem:2}`, `\label{eq:3}` in
Taminiau, Massart, and Grapiglia, `arXiv:2502.07435`).

## Main declarations

- `Papers.arxiv_2502_07435.abs_fwdDiffGrad_sub_inner_le`: coordinatewise finite-difference error
  bound `|[g_h(x)]_j - ⟪∇f(x), e_j⟫| ≤ (L / 2) |h|`.
- `Papers.arxiv_2502_07435.norm_fwdDiffGrad_sub_gradient_le`: Euclidean norm error bound
  `‖g_h(x) - ∇f(x)‖₂ ≤ (√n L / 2) |h|`.
- `Papers.arxiv_2502_07435.norm_fwdDiffGrad_sub_gradient_fdStepSize_le`: error bound at the
  adaptive finite-difference spacing `h_i`, `‖g_{h_i}(x) - ∇f(x)‖₂ ≤ L ε / (5 · 2^i σ)`.
- `Papers.arxiv_2502_07435.baseInnerAccept_of_le_pow_mul`,
  `Papers.arxiv_2502_07435.exists_baseInnerAccept`,
  `Papers.arxiv_2502_07435.baseInnerIdx_spec`,
  `Papers.arxiv_2502_07435.two_pow_baseInnerIdx_mul_le`: inner-loop acceptance whenever
  `2^i σ ≥ L`, well-definedness of `baseInnerIdx`, and upper bound `2^{i_k} σ_k ≤ max { σ_k, 2L }`.
- `Papers.arxiv_2502_07435.alg5State_scale_ge_min`,
  `Papers.arxiv_2502_07435.alg5State_scale_le_sigmaMax`,
  `Papers.arxiv_2502_07435.alg5State_two_pow_baseInnerIdx_mul_scale_le_sigmaMax`: uniform bounds
  `σ_min ≤ σ_k ≤ σ_max` and `2^{i_k} σ_k ≤ σ_max`.
- `Papers.arxiv_2502_07435.alg5State_base_decrease`: per-iteration base-step decrease bound
  `f(x_k) - f(x_k⁺) ≥ (1 / (2 C_f)) ‖∇f(x_k)‖₂²`.

## Source correspondence

- `preprint.tex:388-414`: well-definedness of
  outer iterations, scale parameter upper bound `σ_k ≤ σ_max`, and base-step decrease bound.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_07435

open scoped InnerProductSpace NNReal

private lemma differentiableAt_univ_of_hasLipschitzGradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hf : HasLipschitzGradient f L) :
    ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ f z :=
  fun z _ ↦ ((hasLipschitzGradient_iff f L).mp hf).1 z

private lemma gradient_lip_univ_of_hasLipschitzGradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hf : HasLipschitzGradient f L) :
    ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient f u - gradient f v‖ ≤ (L : ℝ) * ‖u - v‖ := by
  intro u _ v _
  simpa [dist_eq_norm] using ((hasLipschitzGradient_iff f L).mp hf).2.dist_le_mul u v

/-- Coordinatewise forward finite-difference error bound under `L`-Lipschitz gradient:
`|[g_h(x)]_j - ⟪∇f(x), e_j⟫| ≤ (L / 2) |h|` for `h ≠ 0`. -/
theorem abs_fwdDiffGrad_sub_inner_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |fwdDiffGrad f h x j - ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ| ≤
      ((L : ℝ) / 2) * |h| := by
  let y := x + h • EuclideanSpace.single j (1 : ℝ)
  have htaylor := Optimization.abs_sub_sub_inner_le_of_lipschitzOn convex_univ
    (differentiableAt_univ_of_hasLipschitzGradient hf)
    (gradient_lip_univ_of_hasLipschitzGradient hf)
    (Set.mem_univ x) (Set.mem_univ y)
  have hyx : y - x = h • EuclideanSpace.single j (1 : ℝ) := add_sub_cancel_left x _
  have hnorm_sq : ‖y - x‖ ^ 2 = |h| ^ 2 := by
    rw [hyx, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
  have hinner : ⟪gradient f x, y - x⟫_ℝ = h * ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ := by
    rw [hyx, inner_smul_right]
  rw [hnorm_sq, hinner] at htaylor
  have hdiff_eq : fwdDiffGrad f h x j - ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ =
      (f y - f x - h * ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ) / h := by
    dsimp only [y]
    rw [fwdDiffGrad_apply]
    field_simp [hh]
  have habs_h : 0 < |h| := abs_pos.mpr hh
  rw [hdiff_eq, abs_div]
  calc |f y - f x - h * ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ| / |h|
      ≤ (((L : ℝ) / 2) * |h| ^ 2) / |h| := div_le_div_of_nonneg_right htaylor habs_h.le
    _ = ((L : ℝ) / 2) * |h| := by
      field_simp [habs_h.ne']

/-- Euclidean norm error bound for the forward finite-difference gradient approximation:
`‖g_h(x) - ∇f(x)‖₂ ≤ (√n L / 2) |h|` for `h ≠ 0`. -/
theorem norm_fwdDiffGrad_sub_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) {h : ℝ} (hh : h ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fwdDiffGrad f h x - gradient f x‖ ≤ (Real.sqrt n * (L : ℝ) / 2) * |h| := by
  have hcoord : ∀ j : Fin n,
      ((fwdDiffGrad f h x - gradient f x) j) ^ 2 ≤ (((L : ℝ) / 2) * |h|) ^ 2 := by
    intro j
    have hj_inner : gradient f x j = ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right]
      simp
    have hj_abs : |(fwdDiffGrad f h x - gradient f x) j| ≤ ((L : ℝ) / 2) * |h| := by
      simpa [hj_inner] using abs_fwdDiffGrad_sub_inner_le hf hh x j
    exact sq_le_sq.mpr (by
      simpa [abs_of_nonneg (by positivity : 0 ≤ (L : ℝ) / 2 * |h|)] using hj_abs)
  have hnorm_sq : ‖fwdDiffGrad f h x - gradient f x‖ ^ 2 ≤
      ((Real.sqrt n * (L : ℝ) / 2) * |h|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖(fwdDiffGrad f h x - gradient f x) j‖ ^ 2
        = ∑ j : Fin n, ((fwdDiffGrad f h x - gradient f x) j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _j : Fin n, (((L : ℝ) / 2) * |h|) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (n : ℝ) * (((L : ℝ) / 2) * |h|) ^ 2 := by
          simp
      _ = (Real.sqrt n) ^ 2 * (((L : ℝ) / 2) * |h|) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      _ = ((Real.sqrt n * (L : ℝ) / 2) * |h|) ^ 2 := by
          ring
  exact le_of_sq_le_sq hnorm_sq (by positivity)

/-- Error bound at the Step 1.1 finite-difference spacing `h_i = 2ε / (5 √n · 2^i σ)`:
`‖g_{h_i}(x) - ∇f(x)‖₂ ≤ L ε / (5 · 2^i σ)`. -/
theorem norm_fwdDiffGrad_sub_gradient_fdStepSize_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (i : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fwdDiffGrad f (fdStepSize n ε σ i) x - gradient f x‖ ≤
      (L : ℝ) * ε / (5 * ((2 : ℝ) ^ i * σ)) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hstep_pos : 0 < fdStepSize n ε σ i := by
    rw [fdStepSize_def]
    positivity
  calc ‖fwdDiffGrad f (fdStepSize n ε σ i) x - gradient f x‖
      ≤ (Real.sqrt n * (L : ℝ) / 2) * |fdStepSize n ε σ i| :=
        norm_fwdDiffGrad_sub_gradient_le hf hstep_pos.ne' x
    _ = (Real.sqrt n * (L : ℝ) / 2) * (2 * ε / (5 * Real.sqrt n * ((2 : ℝ) ^ i * σ))) := by
        rw [abs_of_pos hstep_pos, fdStepSize_def]
    _ = (L : ℝ) * ε / (5 * ((2 : ℝ) ^ i * σ)) := by
        field_simp [hsqrt_pos.ne', hσ.ne']

/-- Whenever `2^i σ ≥ L` and `‖∇f(x)‖₂ > ε`, inner index `i` satisfies both acceptance conditions
`BaseInnerAccept f x σ ε i` in Steps 1.2–1.3 of Algorithms 4 and 5. -/
theorem baseInnerAccept_of_le_pow_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : ε < ‖gradient f x‖)
    {i : ℕ} (hi : (L : ℝ) ≤ (2 : ℝ) ^ i * σ) :
    BaseInnerAccept f x σ ε i := by
  set h := fdStepSize n ε σ i
  set g := fwdDiffGrad f h x
  set α_inv := (2 : ℝ) ^ i * σ
  have hα_inv_pos : 0 < α_inv := by positivity
  have herr_le : ‖g - gradient f x‖ ≤ ε / 5 := by
    calc ‖g - gradient f x‖
        ≤ (L : ℝ) * ε / (5 * α_inv) :=
          norm_fwdDiffGrad_sub_gradient_fdStepSize_le hf hn hε hσ i x
      _ ≤ α_inv * ε / (5 * α_inv) := by
          gcongr
      _ = ε / 5 := by
          field_simp [hα_inv_pos.ne']
  have htri : ‖gradient f x‖ ≤ ‖g‖ + ‖g - gradient f x‖ := by
    calc ‖gradient f x‖ = ‖g - (g - gradient f x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g‖ + ‖g - gradient f x‖ := norm_sub_le g (g - gradient f x)
  have hg_ge_grad : (4 / 5 : ℝ) * ‖gradient f x‖ ≤ ‖g‖ := by linarith
  have hg_ge_eps : 4 * ε / 5 ≤ ‖g‖ := by linarith
  have herr_le_g : ‖g - gradient f x‖ ≤ (1 / 4 : ℝ) * ‖g‖ := by linarith
  refine ⟨hg_ge_eps, ?_⟩
  set α := 1 / α_inv
  set y := x - α • g
  have hα_pos : 0 < α := by positivity
  have hαL_le : (L : ℝ) * α ≤ 1 := by
    rw [show (L : ℝ) * α = (L : ℝ) / α_inv by simp [α, div_eq_mul_inv]]
    exact (div_le_one hα_inv_pos).mpr hi
  have hdesc := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn convex_univ
    (differentiableAt_univ_of_hasLipschitzGradient hf)
    (gradient_lip_univ_of_hasLipschitzGradient hf)
    (Set.mem_univ x) (Set.mem_univ y)
  have hyx : y - x = (-α) • g := by
    simp [y, sub_eq_add_neg, neg_smul, add_comm]
  have hinner_yx : ⟪gradient f x, y - x⟫_ℝ = -α * ⟪gradient f x, g⟫_ℝ := by
    rw [hyx, inner_smul_right]
  have hnorm_yx_sq : ‖y - x‖ ^ 2 = α ^ 2 * ‖g‖ ^ 2 := by
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
    ring
  rw [hinner_yx, hnorm_yx_sq] at hdesc
  have hinner_split : ⟪gradient f x, g⟫_ℝ = ‖g‖ ^ 2 + ⟪gradient f x - g, g⟫_ℝ := by
    have h1 : gradient f x = g + (gradient f x - g) := by abel
    calc ⟪gradient f x, g⟫_ℝ
        = ⟪g + (gradient f x - g), g⟫_ℝ := by conv_lhs => rw [h1]
      _ = ⟪g, g⟫_ℝ + ⟪gradient f x - g, g⟫_ℝ := inner_add_left g (gradient f x - g) g
      _ = ‖g‖ ^ 2 + ⟪gradient f x - g, g⟫_ℝ := by rw [real_inner_self_eq_norm_sq]
  have hcs : -⟪gradient f x - g, g⟫_ℝ ≤ (1 / 4 : ℝ) * ‖g‖ ^ 2 := by
    calc -⟪gradient f x - g, g⟫_ℝ
        ≤ |⟪gradient f x - g, g⟫_ℝ| := neg_le_abs _
      _ ≤ ‖gradient f x - g‖ * ‖g‖ := abs_real_inner_le_norm (gradient f x - g) g
      _ = ‖g - gradient f x‖ * ‖g‖ := by rw [norm_sub_rev]
      _ ≤ ((1 / 4 : ℝ) * ‖g‖) * ‖g‖ := mul_le_mul_of_nonneg_right herr_le_g (norm_nonneg g)
      _ = (1 / 4 : ℝ) * ‖g‖ ^ 2 := by ring
  have hinner_ge : (3 / 4 : ℝ) * ‖g‖ ^ 2 ≤ ⟪gradient f x, g⟫_ℝ := by linarith
  have hquad_le : ((L : ℝ) / 2) * (α ^ 2 * ‖g‖ ^ 2) ≤ (1 / 2 : ℝ) * α * ‖g‖ ^ 2 := by
    have h1 : ((L : ℝ) / 2) * (α ^ 2 * ‖g‖ ^ 2) = ((L : ℝ) * α) * ((1 / 2 : ℝ) * α * ‖g‖ ^ 2) := by
      ring
    rw [h1]
    exact mul_le_of_le_one_left (by positivity) hαL_le
  have hmul_inner : (3 / 4 : ℝ) * α * ‖g‖ ^ 2 ≤ α * ⟪gradient f x, g⟫_ℝ := by
    calc (3 / 4 : ℝ) * α * ‖g‖ ^ 2
        = α * ((3 / 4 : ℝ) * ‖g‖ ^ 2) := by ring
      _ ≤ α * ⟪gradient f x, g⟫_ℝ := mul_le_mul_of_nonneg_left hinner_ge hα_pos.le
  have hlhs_eq : 1 / (8 * α_inv) * ‖g‖ ^ 2 = (1 / 8 : ℝ) * α * ‖g‖ ^ 2 := by
    simp only [α]
    ring
  rw [hlhs_eq]
  linarith [sq_nonneg ‖g‖, mul_nonneg hα_pos.le (sq_nonneg ‖g‖)]

/-- Existence of an accepted inner-loop index `i` whenever `‖∇f(x)‖₂ > ε`. -/
theorem exists_baseInnerAccept {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : ε < ‖gradient f x‖) :
    ∃ i : ℕ, BaseInnerAccept f x σ ε i := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((L : ℝ) / σ) one_lt_two
  refine ⟨i, baseInnerAccept_of_le_pow_mul hf hn hε hσ hgrad ?_⟩
  exact ((div_lt_iff₀ hσ).mp hi).le

/-- The inner-loop index `baseInnerIdx f x σ ε` satisfies `BaseInnerAccept` whenever
`‖∇f(x)‖₂ > ε`. -/
theorem baseInnerIdx_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : ε < ‖gradient f x‖) :
    BaseInnerAccept f x σ ε (baseInnerIdx f x σ ε) := by
  classical
  have hex := exists_baseInnerAccept hf hn hε hσ hgrad
  have heq : baseInnerIdx f x σ ε = Nat.find hex :=
    dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact Nat.find_spec hex

private lemma not_baseInnerAccept_of_lt_baseInnerIdx {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {σ ε : ℝ} {m : ℕ}
    (hm : m < baseInnerIdx f x σ ε) :
    ¬ BaseInnerAccept f x σ ε m := by
  classical
  by_cases hex : ∃ i : ℕ, BaseInnerAccept f x σ ε i
  · have heq : baseInnerIdx f x σ ε = Nat.find hex :=
      dite_eq_left_of_eq_true (eq_true hex)
    rw [heq] at hm
    exact Nat.find_min hex hm
  · have heq : baseInnerIdx f x σ ε = 0 :=
      dite_eq_right_of_eq_false (eq_false hex)
    rw [heq] at hm
    omega

/-- Upper bound `2^{i_k} σ ≤ max { σ, 2L }` on the accepted inverse step size in Step 1 of
Algorithms 4 and 5. -/
theorem two_pow_baseInnerIdx_mul_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin n)} (hgrad : ε < ‖gradient f x‖) :
    (2 : ℝ) ^ (baseInnerIdx f x σ ε) * σ ≤ max σ (2 * (L : ℝ)) := by
  cases hi : baseInnerIdx f x σ ε with
  | zero =>
    simp
  | succ m =>
    have hm_lt : m < baseInnerIdx f x σ ε := by omega
    have hnot : ¬ BaseInnerAccept f x σ ε m := not_baseInnerAccept_of_lt_baseInnerIdx hm_lt
    have hlt_L : (2 : ℝ) ^ m * σ < (L : ℝ) := by
      by_contra hge
      push Not at hge
      exact hnot (baseInnerAccept_of_le_pow_mul hf hn hε hσ hgrad hge)
    calc (2 : ℝ) ^ (m + 1) * σ
        = 2 * ((2 : ℝ) ^ m * σ) := by ring
      _ ≤ 2 * (L : ℝ) := by linarith
      _ ≤ max σ (2 * (L : ℝ)) := le_max_right σ (2 * (L : ℝ))

/-- Lower bound `σ_min ≤ σ_k` along all outer iterations of Algorithm 5. -/
theorem alg5State_scale_ge_min {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min : ℝ} (hσ₀ : σ_min ≤ σ₀) (ρ γ ε : ℝ) (k : ℕ) :
    σ_min ≤ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale := by
  induction k with
  | zero =>
    exact hσ₀
  | succ k _ =>
    exact le_max_right _ _

/-- Upper bound `σ_k ≤ σ_max = 2 max { σ₀, 2L }` along outer iterations `k ≤ T` of Algorithm 5. -/
theorem alg5State_scale_le_sigmaMax {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    {T : ℕ}
    (hgrad : ∀ k < T, ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖)
    {k : ℕ} (hk : k ≤ T) :
    (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale ≤ sigmaMax σ₀ L := by
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσ_min hσ₀
  have hσ₀_le : σ₀ ≤ sigmaMax σ₀ L := by
    rw [sigmaMax_def]
    have hmax : σ₀ ≤ max σ₀ (2 * (L : ℝ)) := le_max_left _ _
    linarith
  have h2L_le : 2 * (L : ℝ) ≤ sigmaMax σ₀ L := by
    rw [sigmaMax_def]
    have hmax : 2 * (L : ℝ) ≤ max σ₀ (2 * (L : ℝ)) := le_max_right _ _
    have hL_nonneg : 0 ≤ (L : ℝ) := L.coe_nonneg
    linarith
  have hσ_min_le : σ_min ≤ sigmaMax σ₀ L := le_trans hσ₀ hσ₀_le
  induction k with
  | zero =>
    exact hσ₀_le
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_le hk
    have hst_le : (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale ≤ sigmaMax σ₀ L :=
      ih (Nat.le_of_lt hk_lt)
    have hst_ge : σ_min ≤ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale :=
      alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε k
    have hst_pos : 0 < (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale :=
      lt_of_lt_of_le hσ_min hst_ge
    set st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
    set i_k := baseInnerIdx f st.point st.scale ε
    have hpow_le : (2 : ℝ) ^ i_k * st.scale ≤ sigmaMax σ₀ L := by
      calc (2 : ℝ) ^ i_k * st.scale
          ≤ max st.scale (2 * (L : ℝ)) :=
            two_pow_baseInnerIdx_mul_le hf hn hε hst_pos (hgrad k hk_lt)
        _ ≤ sigmaMax σ₀ L := max_le hst_le h2L_le
    have hhalf_le : (2 : ℝ) ^ ((i_k : ℤ) - 1) * st.scale ≤ sigmaMax σ₀ L := by
      have hzpow : (2 : ℝ) ^ ((i_k : ℤ) - 1) = (2 : ℝ) ^ i_k / 2 := by
        rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv]
      have hpos_prod : 0 < (2 : ℝ) ^ i_k * st.scale := by positivity
      calc (2 : ℝ) ^ ((i_k : ℤ) - 1) * st.scale
          = ((2 : ℝ) ^ i_k * st.scale) / 2 := by rw [hzpow]; ring
        _ ≤ (2 : ℝ) ^ i_k * st.scale := by linarith
        _ ≤ sigmaMax σ₀ L := hpow_le
    exact max_le hhalf_le hσ_min_le

/-- Upper bound `2^{i_k} σ_k ≤ σ_max` on the accepted inverse step size for every `k < T` in
Algorithm 5. -/
theorem alg5State_two_pow_baseInnerIdx_mul_scale_le_sigmaMax {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    {T : ℕ}
    (hgrad : ∀ k < T, ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖)
    {k : ℕ} (hk : k < T) :
    let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
    (2 : ℝ) ^ (baseInnerIdx f st.point st.scale ε) * st.scale ≤ sigmaMax σ₀ L := by
  dsimp only
  set st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
  have hst_ge : σ_min ≤ st.scale := alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε k
  have hst_pos : 0 < st.scale := lt_of_lt_of_le hσ_min hst_ge
  have hst_le : st.scale ≤ sigmaMax σ₀ L :=
    alg5State_scale_le_sigmaMax hf hn trainer x₀ hε hσ_min hσ₀ hgrad (Nat.le_of_lt hk)
  have h2L_le : 2 * (L : ℝ) ≤ sigmaMax σ₀ L := by
    rw [sigmaMax_def]
    have hmax : 2 * (L : ℝ) ≤ max σ₀ (2 * (L : ℝ)) := le_max_right _ _
    have hL_nonneg : 0 ≤ (L : ℝ) := L.coe_nonneg
    linarith
  calc (2 : ℝ) ^ (baseInnerIdx f st.point st.scale ε) * st.scale
      ≤ max st.scale (2 * (L : ℝ)) :=
        two_pow_baseInnerIdx_mul_le hf hn hε hst_pos (hgrad k hk)
    _ ≤ sigmaMax σ₀ L := max_le hst_le h2L_le

/-- Base-step sufficient decrease `f(x_k) - f(x_k⁺) ≥ (1 / (2 C_f)) ‖∇f(x_k)‖₂²` for every
`k < T` in Algorithm 5. -/
theorem alg5State_base_decrease {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    {T : ℕ}
    (hgrad : ∀ k < T, ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖)
    {k : ℕ} (hk : k < T) :
    let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
    (1 / (2 * constCf σ₀ σ_min L)) * ‖gradient f st.point‖ ^ 2 ≤
      f st.point - f (baseTrialPoint f st.point st.scale ε) := by
  dsimp only
  set st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
  set x := st.point
  set σ := st.scale
  set i := baseInnerIdx f x σ ε
  set h := fdStepSize n ε σ i
  set g := fwdDiffGrad f h x
  set α_inv := (2 : ℝ) ^ i * σ
  have hσ_ge : σ_min ≤ σ := alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε k
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ_min hσ_ge
  have hα_inv_ge_min : σ_min ≤ α_inv := by
    have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    calc σ_min ≤ 1 * σ := by linarith
      _ ≤ (2 : ℝ) ^ i * σ := mul_le_mul_of_nonneg_right hone_le hσ_pos.le
  have hα_inv_pos : 0 < α_inv := lt_of_lt_of_le hσ_min hα_inv_ge_min
  have hα_inv_le_max : α_inv ≤ sigmaMax σ₀ L :=
    alg5State_two_pow_baseInnerIdx_mul_scale_le_sigmaMax hf hn trainer x₀ hε hσ_min hσ₀ hgrad hk
  have haccept : BaseInnerAccept f x σ ε i :=
    baseInnerIdx_spec hf hn hε hσ_pos (hgrad k hk)
  rcases haccept with ⟨hg_ge_eps, hdec_g⟩
  have herr_le : ‖g - gradient f x‖ ≤ (L : ℝ) * ε / (5 * α_inv) :=
    norm_fwdDiffGrad_sub_gradient_fdStepSize_le hf hn hε hσ_pos i x
  have herr_le_g : ‖g - gradient f x‖ ≤ ((L : ℝ) / (4 * α_inv)) * ‖g‖ := by
    have heps_le : ε ≤ (5 / 4 : ℝ) * ‖g‖ := by linarith
    calc ‖g - gradient f x‖
        ≤ (L : ℝ) * ε / (5 * α_inv) := herr_le
      _ ≤ (L : ℝ) * ((5 / 4 : ℝ) * ‖g‖) / (5 * α_inv) := by gcongr
      _ = ((L : ℝ) / (4 * α_inv)) * ‖g‖ := by
          field_simp [hα_inv_pos.ne']
  have hgrad_le_g : ‖gradient f x‖ ≤ (1 + (L : ℝ) / (4 * α_inv)) * ‖g‖ := by
    have htri : ‖gradient f x‖ ≤ ‖g‖ + ‖g - gradient f x‖ := by
      calc ‖gradient f x‖ = ‖g - (g - gradient f x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖g‖ + ‖g - gradient f x‖ := norm_sub_le g (g - gradient f x)
    linarith
  have hgrad_sq_le : ‖gradient f x‖ ^ 2 ≤ (1 + (L : ℝ) / (4 * α_inv)) ^ 2 * ‖g‖ ^ 2 := by
    have hnonneg : 0 ≤ (1 + (L : ℝ) / (4 * α_inv)) * ‖g‖ := by positivity
    calc ‖gradient f x‖ ^ 2
        ≤ ((1 + (L : ℝ) / (4 * α_inv)) * ‖g‖) ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg])
      _ = (1 + (L : ℝ) / (4 * α_inv)) ^ 2 * ‖g‖ ^ 2 := by ring
  have hfactor_le : 8 * α_inv * (1 + (L : ℝ) / (4 * α_inv)) ^ 2 ≤ 2 * constCf σ₀ σ_min L := by
    rw [constCf_def]
    by_cases hcase : (L : ℝ) / 2 ≤ α_inv
    · have hratio_le : (L : ℝ) / (4 * α_inv) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hsq_le : (1 + (L : ℝ) / (4 * α_inv)) ^ 2 ≤ 9 / 4 := by
        have hnonneg : 0 ≤ 1 + (L : ℝ) / (4 * α_inv) := by positivity
        nlinarith
      calc 8 * α_inv * (1 + (L : ℝ) / (4 * α_inv)) ^ 2
          ≤ 8 * α_inv * (9 / 4 : ℝ) := mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 18 * α_inv := by ring
        _ ≤ 18 * sigmaMax σ₀ L := by linarith
        _ ≤ (81 / 4 : ℝ) * sigmaMax σ₀ L := by
            have hmax_pos : 0 < sigmaMax σ₀ L := lt_of_lt_of_le hα_inv_pos hα_inv_le_max
            linarith
        _ ≤ (81 / 4 : ℝ) * max (sigmaMax σ₀ L) ((L : ℝ) ^ 2 / σ_min) := by
            gcongr
            exact le_max_left _ _
        _ = 2 * ((81 / 8 : ℝ) * max (sigmaMax σ₀ L) ((L : ℝ) ^ 2 / σ_min)) := by ring
    · push Not at hcase
      have hone_le_ratio : 1 ≤ (L : ℝ) / (2 * α_inv) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsum_le : 1 + (L : ℝ) / (4 * α_inv) ≤ 3 * (L : ℝ) / (4 * α_inv) := by
        have h1 : (L : ℝ) / (2 * α_inv) + (L : ℝ) / (4 * α_inv) = 3 * (L : ℝ) / (4 * α_inv) := by
          field_simp [hα_inv_pos.ne']
          ring
        linarith
      have hsq_le : (1 + (L : ℝ) / (4 * α_inv)) ^ 2 ≤ (3 * (L : ℝ) / (4 * α_inv)) ^ 2 := by
        have hnonneg : 0 ≤ 1 + (L : ℝ) / (4 * α_inv) := by positivity
        nlinarith
      have hdiv_le : (L : ℝ) ^ 2 / α_inv ≤ (L : ℝ) ^ 2 / σ_min :=
        div_le_div_of_nonneg_left (sq_nonneg _) hσ_min hα_inv_ge_min
      calc 8 * α_inv * (1 + (L : ℝ) / (4 * α_inv)) ^ 2
          ≤ 8 * α_inv * (3 * (L : ℝ) / (4 * α_inv)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = (9 / 2 : ℝ) * ((L : ℝ) ^ 2 / α_inv) := by
            field_simp [hα_inv_pos.ne']
            ring
        _ ≤ (9 / 2 : ℝ) * ((L : ℝ) ^ 2 / σ_min) := by linarith
        _ ≤ (81 / 4 : ℝ) * ((L : ℝ) ^ 2 / σ_min) := by
            have hquot_nonneg : 0 ≤ (L : ℝ) ^ 2 / σ_min := by positivity
            linarith
        _ ≤ (81 / 4 : ℝ) * max (sigmaMax σ₀ L) ((L : ℝ) ^ 2 / σ_min) := by
            gcongr
            exact le_max_right _ _
        _ = 2 * ((81 / 8 : ℝ) * max (sigmaMax σ₀ L) ((L : ℝ) ^ 2 / σ_min)) := by ring
  have hCf_pos : 0 < 2 * constCf σ₀ σ_min L := by
    have hmax_pos : 0 < sigmaMax σ₀ L := lt_of_lt_of_le hα_inv_pos hα_inv_le_max
    rw [constCf_def]
    have hmax_ge : sigmaMax σ₀ L ≤ max (sigmaMax σ₀ L) ((L : ℝ) ^ 2 / σ_min) := le_max_left _ _
    linarith
  have hstep1 : (1 / (2 * constCf σ₀ σ_min L)) * ‖gradient f x‖ ^ 2 ≤
      (1 / (8 * α_inv)) * ‖g‖ ^ 2 := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hCf_pos (by positivity)]
    calc ‖gradient f x‖ ^ 2 * (8 * α_inv)
        ≤ ((1 + (L : ℝ) / (4 * α_inv)) ^ 2 * ‖g‖ ^ 2) * (8 * α_inv) :=
          mul_le_mul_of_nonneg_right hgrad_sq_le (by positivity)
      _ = (8 * α_inv * (1 + (L : ℝ) / (4 * α_inv)) ^ 2) * ‖g‖ ^ 2 := by ring
      _ ≤ (2 * constCf σ₀ σ_min L) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor_le (sq_nonneg _)
      _ = ‖g‖ ^ 2 * (2 * constCf σ₀ σ_min L) := by ring
  exact hstep1.trans hdec_g

end Papers.arxiv_2502_07435
