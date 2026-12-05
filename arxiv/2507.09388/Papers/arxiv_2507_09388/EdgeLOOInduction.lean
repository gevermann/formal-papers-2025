module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.EdgeHessian
public import Papers.arxiv_2507_09388.EdgeLOOObjective
public import Papers.arxiv_2507_09388.IndivLOOInduction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Edge-DP Leave-One-Out Induction and Multi-Step Union Bound

Formalizes `EdgeUpperConsts`, edge-DP step size `edgeEta` (`edgeEta_def`) and rates `edgeRate₁`
(`edgeRate₁_def`), `edgeRate₂` (`edgeRate₂_def`), full GD iterates `edgeGDIter` (`edgeGDIter_def`),
base regularity events `EdgeBaseEvents`, inductive hypothesis `EdgeIndHyp`, deterministic
single-step bounds `edge_step1`–`edge_step4`, and the multi-step union bound
`edge_indHyp_all_steps` (and `edge_indHyp_at_step`) for `arXiv:2507.09388v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2507_09388.EdgeUpperConsts`, `edgeUpperConsts`, `edgeEta`, `edgeRate₂`,
  `edgeRate₁`, `edgeGDIter`, `EdgeBaseEvents`, `EdgeIndHyp`, `EdgeStepGradDiffEvent`.
- `Papers.arxiv_2507_09388.sum_edgeGDIter_eq_zero`, `sum_edgeLOOGDIter_eq_zero`,
  `norm_ofLp_edgeGDIter_sub_le_half`, `norm_ofLp_edgeLOOGDIter_sub_le_half`, `edgeEta_bounds`,
  `edge_seg_gdStep_contraction`.
- `Papers.arxiv_2507_09388.edgeIndHyp_zero`, `edge_step1`, `edge_step4`, `edge_step3`,
  `edge_step2`, `edge_step_succ`, `edge_indHyp_all_steps`, `edge_indHyp_at_step`.

## Source correspondence

From `arXiv:2507.09388v1`:
- `6_Proofs_Edge_Privacy.tex`, Propositions `\label{prop: inductive step 1}`, and
  `\label{prop: inductive step 4}` in the proof of Proposition `\label{prop: ranking MLE accuracy}`
  and Theorem `\label{thm: ranking upper bound}`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

private lemma le_of_sq_le_sq_nn {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := le_of_sq_le_sq_nn (by
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg x)

private lemma norm_le_sqrt_mul_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt n * ‖WithLp.ofLp x‖ := le_of_sq_le_sq_nn (by
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  refine (Finset.sum_le_sum (g := fun _ ↦ ‖WithLp.ofLp x‖ ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) i) 2) (by positivity)

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_perpNoise {n : ℕ} : Continuous (@perpNoise n) := by
  have heq : (@perpNoise n) = fun w ↦
      w - ((∑ i : Fin n, w i) / (n : ℝ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) :=
    funext perpNoise_def
  rw [heq]
  exact continuous_id.sub (((continuous_sum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous).div_const (n : ℝ)).smul continuous_const)

private lemma exists_deriv_eq_sub {F : ℝ → ℝ} (hF : Differentiable ℝ F) (a b : ℝ) :
    ∃ c : ℝ, min a b ≤ c ∧ c ≤ max a b ∧ F a - F b = deriv F c * (a - b) := by
  have h1 {x y : ℝ} (hxy : x < y) : ∃ c, x ≤ c ∧ c ≤ y ∧ F x - F y = deriv F c * (x - y) := by
    obtain ⟨c, hc, hs⟩ :=
      exists_deriv_eq_slope F hxy hF.continuous.continuousOn hF.differentiableOn
    exact ⟨c, hc.1.le, hc.2.le, by have := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hs; linarith⟩
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, p1, p2, p3⟩ := h1 h; exact ⟨c, by simp [h.le, p1], by simp [h.le, p2], p3⟩
  · exact ⟨a, by simp⟩
  · obtain ⟨c, p1, p2, p3⟩ := h1 h
    exact ⟨c, by simp [h.le, p1], by simp [h.le, p2], by linear_combination -p3⟩

private lemma eta_mul_sqrt_le {η M S L c : ℝ} (hS : 0 < S) (hc : 0 ≤ c) (hη : η ≤ (M * S)⁻¹) :
    η * (c * Real.sqrt (S * L)) ≤ (c / M) * Real.sqrt (L / S) :=
  (mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq <| by
    have hinv : S⁻¹ * Real.sqrt (S * L) = Real.sqrt (L / S) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hS.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hS.ne']
    rw [mul_inv, show M⁻¹ * S⁻¹ * (c * Real.sqrt (S * L)) =
      (c / M) * (S⁻¹ * Real.sqrt (S * L)) by ring, hinv]

private lemma eta_mul_le_div {η M S c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hη : η ≤ (M * S)⁻¹) :
    η * (c * x) ≤ (c / M) * (x / S) :=
  (mul_le_mul_of_nonneg_right hη (mul_nonneg hc hx)).trans_eq (by rw [mul_inv]; ring)

/-! ### 1. Explicit constants bundle `EdgeUpperConsts` -/

/-- Explicit positive constants for the edge-DP $\ell_\infty$ induction, depending only on
`(F, κ₁, κ₂, c₀)`. -/
structure EdgeUpperConsts (F : ℝ → ℝ) (κ₁ κ₂ c₀ : ℝ) : Type where
  /-- Strictly positive lower bound on `deriv F` over `[-3, 3]`. -/ cF : ℝ
  /-- Hessian smoothness coefficient `κ₁ ^ 2 / 4 + 4 * κ₂`. -/ Mcoef : ℝ
  /-- Contraction rate in Steps 1 and 4. -/ ρ₁ : ℝ
  /-- Contraction rate in coordinatewise MVT Step 3. -/ ρ₂ : ℝ
  /-- Induction constant `C₁` for `‖θ_⊥^t - θ*‖₂`. -/ C₁ : ℝ
  /-- Induction constant `C₃` for `‖θ^{(m), t} - θ_⊥^t‖₂`. -/ C₃ : ℝ
  /-- Induction constant `C₂` for `|θ^{(m), t}_m - θ*_m|`. -/ C₂ : ℝ
  /-- Induction constant `C₄ = C₂ + C₃` for `‖θ_⊥^t - θ*‖_∞`. -/ C₄ : ℝ
  /-- Sample-complexity threshold `c₁` for `n * p ≥ c₁ * max 1 lam * log n`. -/ c₁_thresh : ℝ
  /-- Positivity of `cF`. -/ cF_pos : 0 < cF
  /-- Lower bound `cF ≤ deriv F x` on `|x| ≤ 3`. -/ cF_le : ∀ x : ℝ, |x| ≤ 3 → cF ≤ deriv F x
  /-- Exact definition of `Mcoef`. -/ Mcoef_eq : Mcoef = κ₁ ^ 2 / 4 + 4 * κ₂
  /-- Exact definition of `ρ₁`. -/ ρ₁_eq : ρ₁ = (2 * κ₂ * (1 + Mcoef))⁻¹
  /-- Exact definition of `ρ₂`. -/ ρ₂_eq : ρ₂ = (8 / 3) * cF ^ 2 / (1 + Mcoef)
  /-- Positivity of `C₁`. -/ C₁_pos : 0 < C₁
  /-- Positivity of `C₃`. -/ C₃_pos : 0 < C₃
  /-- Positivity of `C₂`. -/ C₂_pos : 0 < C₂
  /-- `C₄ = C₂ + C₃`. -/ C₄_eq : C₄ = C₂ + C₃
  /-- `c₁_thresh ≥ max (c₀ ^ 2) 176`. -/ c₁_ge : max (c₀ ^ 2) 176 ≤ c₁_thresh
  /-- Small-radius condition ensuring `‖θ^{(m), t} - θ*‖_∞ ≤ 1 / 2`. -/
  half_cond : (C₃ + C₄) * (1 / Real.sqrt c₁_thresh + 1 / c₁_thresh) ≤ 1 / 2
  /-- Step 1 closure inequality for `C₁`. -/
  step1_cond : (1 - ρ₁) * C₁ + max (3 * κ₁ + c₀) 9 / Mcoef ≤ C₁
  /-- Step 4 closure inequality for `C₃`. -/
  step4_cond : (1 - ρ₁) * C₃ + 11 * (κ₁ + κ₁ ^ 2) / Mcoef ≤ C₃
  /-- Step 3 closure inequality for `C₂`. -/
  step3_cond : (1 - ρ₂) * C₂ + (Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (C₃ + C₁) + (c₀ + 17) / Mcoef) ≤ C₂

lemma EdgeUpperConsts.Mcoef_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : EdgeUpperConsts F κ₁ κ₂ c₀) : 0 < c.Mcoef := by
  rw [c.Mcoef_eq]; positivity [hF.κ₁_pos, hF.κ₂_pos]

lemma EdgeUpperConsts.C₄_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (c : EdgeUpperConsts F κ₁ κ₂ c₀) : 0 < c.C₄ := by
  rw [c.C₄_eq]; linarith [c.C₂_pos, c.C₃_pos]

lemma EdgeUpperConsts.c₁_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (c : EdgeUpperConsts F κ₁ κ₂ c₀) : 0 < c.c₁_thresh := by
  linarith [le_max_right (c₀ ^ 2) 176, c.c₁_ge]

/-- Contraction rate `ρ₁` in `EdgeUpperConsts` is strictly less than `1`. -/
lemma edge_ρ₁_lt_one {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : EdgeUpperConsts F κ₁ κ₂ c₀) : c.ρ₁ < 1 := by
  have : 1 < κ₂ * κ₂ := (div_lt_iff₀ hF.κ₂_pos).mp
    ((hF.negLog_hess_gt_on 0 (by simp)).trans (hF.negLog_hess_lt 0))
  have hκ₂ : 1 < κ₂ := by nlinarith [hF.κ₂_pos]
  have hM := c.Mcoef_pos hF
  rw [c.ρ₁_eq]; exact inv_lt_one_of_one_lt₀ (by nlinarith)

private lemma edge_ρ₂_lt_one {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : EdgeUpperConsts F κ₁ κ₂ c₀) : c.ρ₂ < 1 := by
  have hM := c.Mcoef_pos hF
  have h4 : (8 / 3 : ℝ) * c.cF ^ 2 ≤ κ₁ ^ 2 / 4 := by
    have hsq := pow_le_pow_left₀ c.cF_pos.le ((c.cF_le 0 (by norm_num)).trans (hF.deriv_le 0)) 2
    nlinarith [sq_nonneg c.cF]
  rw [c.ρ₂_eq, div_lt_one (by linarith), c.Mcoef_eq]; linarith [hF.κ₂_pos]

/-- Construct the explicit `EdgeUpperConsts` bundle from `hF : IsRegularLink F κ₁ κ₂` and
`hc₀ : 0 < c₀`. -/
noncomputable def edgeUpperConsts {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) : EdgeUpperConsts F κ₁ κ₂ c₀ :=
  let hEx := exists_pos_deriv_le_on_Icc hF 3
  let cF : ℝ := Classical.choose hEx
  have hcF : 0 < cF ∧ ∀ x : ℝ, |x| ≤ 3 → cF ≤ deriv F x := Classical.choose_spec hEx
  let Mcoef : ℝ := κ₁ ^ 2 / 4 + 4 * κ₂
  let ρ₁ : ℝ := (2 * κ₂ * (1 + Mcoef))⁻¹
  let ρ₂ : ℝ := (8 / 3) * cF ^ 2 / (1 + Mcoef)
  have hM : 0 < Mcoef := by dsimp [Mcoef]; positivity [hF.κ₁_pos, hF.κ₂_pos]
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity [hF.κ₂_pos]
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; positivity [hcF.1]
  let C₁ : ℝ := max (3 * κ₁ + c₀) 9 / (Mcoef * ρ₁)
  let C₃ : ℝ := 11 * (κ₁ + κ₁ ^ 2) / (Mcoef * ρ₁)
  let C₂ : ℝ := (Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (C₃ + C₁) + (c₀ + 17) / Mcoef) / ρ₂
  let C₄ : ℝ := C₂ + C₃
  let A : ℝ := C₃ + C₄
  let c₁ : ℝ := max (max (c₀ ^ 2) 176) (16 * A ^ 2)
  have hA : 0 < A := by dsimp [A, C₄, C₂, C₃, C₁]; positivity [hF.κ₁_pos]
  have hc₁ : 176 ≤ c₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hhalf : A * (1 / Real.sqrt c₁ + 1 / c₁) ≤ 1 / 2 := by
    have hrt : Real.sqrt c₁ ≤ c₁ :=
      le_of_sq_le_sq_nn (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith)
    have h4A : 4 * A ≤ Real.sqrt c₁ := Real.le_sqrt_of_sq_le (by
      have hsq : (4 * A) ^ 2 = 16 * A ^ 2 := by ring
      linarith [le_max_right (max (c₀ ^ 2) 176) (16 * A ^ 2), hsq])
    have h1 := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hrt
    have h2 := one_div_le_one_div_of_le (by positivity) h4A
    calc A * (1 / Real.sqrt c₁ + 1 / c₁)
        ≤ A * (1 / (4 * A) + 1 / (4 * A)) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 (h1.trans h2)) hA.le
      _ = 1 / 2 := by field_simp [hA.ne']; ring
  { cF, Mcoef, ρ₁, ρ₂, C₁, C₃, C₂, C₄, c₁_thresh := c₁, cF_pos := hcF.1, cF_le := hcF.2,
    Mcoef_eq := rfl, ρ₁_eq := rfl, ρ₂_eq := rfl, C₁_pos := div_pos (by positivity) (mul_pos hM hρ₁),
    C₃_pos := div_pos (mul_pos (by norm_num) (by positivity [hF.κ₁_pos])) (mul_pos hM hρ₁),
    C₂_pos := div_pos (by positivity [hF.κ₁_pos]) hρ₂, C₄_eq := rfl, c₁_ge := le_max_left _ _,
    half_cond := hhalf,
    step1_cond := le_of_eq (by dsimp [C₁]; field_simp [hM.ne', hρ₁.ne']; ring),
    step4_cond := le_of_eq (by dsimp [C₃]; field_simp [hM.ne', hρ₁.ne']; ring),
    step3_cond := le_of_eq (by dsimp [C₂]; field_simp [hρ₂.ne']; ring) }

/-! ### 2. Trajectories, rates, base events, and inductive hypothesis -/

/-- Step size `η = (γ + Mcoef * (n * p))⁻¹` for the edge-DP perturbed GD trajectory. -/
noncomputable def edgeEta (n : ℕ) (p γ Mcoef : ℝ) : ℝ := (γ + Mcoef * ((n : ℝ) * p))⁻¹

lemma edgeEta_def (n : ℕ) (p γ Mcoef : ℝ) :
    edgeEta n p γ Mcoef = (γ + Mcoef * ((n : ℝ) * p))⁻¹ := by rfl

/-- Per-coordinate $\ell_\infty$ rate `r₂ = √(log n / (n * p)) + lam * log n / (n * p)`. -/
noncomputable def edgeRate₂ (n : ℕ) (p lam : ℝ) : ℝ :=
  Real.sqrt (Real.log n / ((n : ℝ) * p)) + lam * Real.log n / ((n : ℝ) * p)

lemma edgeRate₂_def (n : ℕ) (p lam : ℝ) :
    edgeRate₂ n p lam =
      Real.sqrt (Real.log n / ((n : ℝ) * p)) + lam * Real.log n / ((n : ℝ) * p) := by rfl

/-- Nonnegativity of `edgeRate₂` when `1 ≤ n`, `0 ≤ p`, and `0 ≤ lam`. -/
lemma edgeRate₂_nonneg {n : ℕ} (hn : 1 ≤ n) {p lam : ℝ} (hp0 : 0 ≤ p) (hlam : 0 ≤ lam) :
    0 ≤ edgeRate₂ n p lam := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [edgeRate₂_def]; positivity

/-- Sample-size bound on `edgeRate₂` in terms of `consts.c₁_thresh`. -/
lemma edgeRate₂_le_of_hS {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (consts : EdgeUpperConsts F κ₁ κ₂ c₀) (hn3 : 3 ≤ n) (hp0 : 0 < p)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p) :
    edgeRate₂ n p lam ≤ 1 / Real.sqrt consts.c₁_thresh + 1 / consts.c₁_thresh := by
  set S : ℝ := (n : ℝ) * p
  have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := mul_pos hn_pos hp0
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc₁ := consts.c₁_pos
  have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left 1 lam) hc₁.le) hlog.le).trans_eq' (by ring)).trans hnp
  have hS2 : consts.c₁_thresh * lam * Real.log n ≤ S := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right 1 lam) hc₁.le) hlog.le).trans hnp
  have hr1 : Real.log n / S ≤ 1 / consts.c₁_thresh := (div_le_div_iff₀ hS_pos hc₁).mpr (by linarith)
  have hr2 : lam * Real.log n / S ≤ 1 / consts.c₁_thresh :=
    (div_le_div_iff₀ hS_pos hc₁).mpr (by linarith)
  rw [edgeRate₂_def]
  exact add_le_add ((Real.sqrt_le_sqrt hr1).trans_eq
    (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])) hr2

/-- Euclidean $\ell_2$ rate `r₁ = √n * r₂`. -/
noncomputable def edgeRate₁ (n : ℕ) (p lam : ℝ) : ℝ := Real.sqrt n * edgeRate₂ n p lam

lemma edgeRate₁_def (n : ℕ) (p lam : ℝ) :
    edgeRate₁ n p lam = Real.sqrt n * edgeRate₂ n p lam := by rfl

/-- `t`-th perturbed GD iterate on `edgeNegLogLik F Y` with noise `wPerp` from `θs`. -/
noncomputable def edgeGDIter {n : ℕ} (F : ℝ → ℝ) (Y : EdgeDataset n) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  perturbedGDIter (edgeNegLogLik F Y) γ η wPerp θs t

lemma edgeGDIter_def {n : ℕ} (F : ℝ → ℝ) (Y : EdgeDataset n) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    edgeGDIter F Y γ η wPerp θs t = perturbedGDIter (edgeNegLogLik F Y) γ η wPerp θs t := by rfl

@[simp] lemma edgeGDIter_zero {n : ℕ} (F : ℝ → ℝ) (Y : EdgeDataset n) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) : edgeGDIter F Y γ η wPerp θs 0 = θs := by
  rw [edgeGDIter_def, perturbedGDIter_zero]

lemma edgeGDIter_succ {n : ℕ} (F : ℝ → ℝ) (Y : EdgeDataset n) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) : edgeGDIter F Y γ η wPerp θs (t + 1) =
    perturbedGDStep (edgeNegLogLik F Y) γ η wPerp (edgeGDIter F Y γ η wPerp θs t) := by
  rw [edgeGDIter_def, perturbedGDIter_succ, edgeGDIter_def]

/-- Combined high-probability base regularity events for the edge-DP upper bound. -/
def EdgeBaseEvents {n : ℕ} (F : ℝ → ℝ) (κ₁ p lam : ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (Y : EdgeDataset n) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  EdgeDegreeEvent p Y ∧ EdgeHessianEvent p Y ∧ EdgeGradEvent F κ₁ p θs Y ∧ LaplaceEvent lam w

@[simp] lemma edgeBaseEvents_iff {n : ℕ} {F : ℝ → ℝ} {κ₁ p lam : ℝ}
    {θs : EuclideanSpace ℝ (Fin n)} {Y : EdgeDataset n} {w : EuclideanSpace ℝ (Fin n)} :
    EdgeBaseEvents F κ₁ p lam θs Y w ↔ EdgeDegreeEvent p Y ∧ EdgeHessianEvent p Y ∧
      EdgeGradEvent F κ₁ p θs Y ∧ LaplaceEvent lam w := Iff.rfl

/-- Four-part induction hypothesis at iteration `t` for `edgeGDIter` and `edgeLOOGDIter`. -/
def EdgeIndHyp {n : ℕ} (F : ℝ → ℝ) (p γ Mcoef lam : ℝ) (Y : EdgeDataset n)
    (θs wPerp : EuclideanSpace ℝ (Fin n)) (C₁ C₂ C₃ C₄ : ℝ) (t : ℕ) : Prop :=
  let η := edgeEta n p γ Mcoef
  let r₂ := edgeRate₂ n p lam
  let r₁ := edgeRate₁ n p lam
  ‖edgeGDIter F Y γ η wPerp θs t - θs‖ ≤ C₁ * r₁ ∧
    ‖WithLp.ofLp (edgeGDIter F Y γ η wPerp θs t - θs)‖ ≤ C₄ * r₂ ∧
    (∀ m : Fin n, |edgeLOOGDIter F p m θs Y γ η wPerp t m - θs m| ≤ C₂ * r₂) ∧
    ∀ m : Fin n, ‖edgeLOOGDIter F p m θs Y γ η wPerp t - edgeGDIter F Y γ η wPerp θs t‖ ≤
      C₃ * r₂

@[simp] lemma edgeIndHyp_iff {n : ℕ} {F : ℝ → ℝ} {p γ Mcoef lam : ℝ} {Y : EdgeDataset n}
    {θs wPerp : EuclideanSpace ℝ (Fin n)} {C₁ C₂ C₃ C₄ : ℝ} {t : ℕ} :
    EdgeIndHyp F p γ Mcoef lam Y θs wPerp C₁ C₂ C₃ C₄ t ↔
      ‖edgeGDIter F Y γ (edgeEta n p γ Mcoef) wPerp θs t - θs‖ ≤ C₁ * edgeRate₁ n p lam ∧
        ‖WithLp.ofLp (edgeGDIter F Y γ (edgeEta n p γ Mcoef) wPerp θs t - θs)‖ ≤
          C₄ * edgeRate₂ n p lam ∧
        (∀ m : Fin n, |edgeLOOGDIter F p m θs Y γ (edgeEta n p γ Mcoef) wPerp t m - θs m| ≤
          C₂ * edgeRate₂ n p lam) ∧
        ∀ m : Fin n, ‖edgeLOOGDIter F p m θs Y γ (edgeEta n p γ Mcoef) wPerp t -
          edgeGDIter F Y γ (edgeEta n p γ Mcoef) wPerp θs t‖ ≤ C₃ * edgeRate₂ n p lam :=
  Iff.rfl

/-- Per-step leave-one-out gradient-difference event across all items `m` at step `t`. -/
abbrev EdgeStepGradDiffEvent {n : ℕ} (F : ℝ → ℝ) (κ₁ p γ Mcoef : ℝ)
    (θs : EuclideanSpace ℝ (Fin n)) (Y : EdgeDataset n) (w : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : Prop :=
  ∀ m : Fin n, EdgeLOOGradDiffEvent F κ₁ p m θs Y
    (edgeLOOGDIter F p m θs Y γ (edgeEta n p γ Mcoef) (perpNoise w) t)

/-! ### 3. Public zero-sum, small-radius, step-size, and contraction lemmas -/

/-- Under `perpNoise w`, the full edge-DP GD iterates have zero coordinate sum for all `t`. -/
theorem sum_edgeGDIter_eq_zero {n : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (Y : EdgeDataset n) {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hηγ : η * γ ≤ 1) (w : EuclideanSpace ℝ (Fin n)) {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : ∑ i : Fin n, θs i = 0) (t : ℕ) :
    ∑ i : Fin n, edgeGDIter F Y γ η (perpNoise w) θs t i = 0 := by
  have h := abs_sum_perturbedGDIter_le (sum_gradient_edgeNegLogLik_eq_zero hF Y)
    hγ hη0 hηγ hθs t (w := perpNoise w)
  rw [sum_perpNoise_eq_zero hn w, abs_zero, zero_div] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Under `perpNoise w`, the edge-DP LOO GD iterates have zero coordinate sum for all `t`. -/
theorem sum_edgeLOOGDIter_eq_zero {n : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (p : ℝ) (Y : EdgeDataset n) (m : Fin n) {γ η : ℝ} (hγ : 0 < γ)
    (hη0 : 0 ≤ η) (hηγ : η * γ ≤ 1) (w : EuclideanSpace ℝ (Fin n))
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : ∑ i : Fin n, θs i = 0) (t : ℕ) :
    ∑ i : Fin n, edgeLOOGDIter F p m θs Y γ η (perpNoise w) t i = 0 := by
  have h := abs_sum_edgeLOOGDIter_le hF p m hθs Y hγ hη0 hηγ (perpNoise w) t
  rw [sum_perpNoise_eq_zero hn w, abs_zero, zero_div] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Under `EdgeIndHyp` and the sample-size condition, `‖θ_⊥^t - θ*‖_∞ ≤ 1 / 2`. -/
theorem norm_ofLp_edgeGDIter_sub_le_half {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam γ : ℝ}
    (consts : EdgeUpperConsts F κ₁ κ₂ c₀) (hn3 : 3 ≤ n) (hp0 : 0 < p) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {Y : EdgeDataset n} {θs wPerp : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hind : EdgeIndHyp F p γ consts.Mcoef lam Y θs wPerp
      consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) :
    ‖WithLp.ofLp (edgeGDIter F Y γ (edgeEta n p γ consts.Mcoef) wPerp θs t - θs)‖ ≤ 1 / 2 :=
  (edgeIndHyp_iff.mp hind).2.1.trans ((mul_le_mul (by linarith [consts.C₃_pos])
    (edgeRate₂_le_of_hS consts hn3 hp0 hnp) (edgeRate₂_nonneg (by omega) hp0.le hlam.le)
    (by linarith [consts.C₃_pos, consts.C₄_pos])).trans consts.half_cond)

/-- Under `EdgeIndHyp` and the sample-size condition, `‖θ^{(m), t} - θ*‖_∞ ≤ 1 / 2`. -/
theorem norm_ofLp_edgeLOOGDIter_sub_le_half {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam γ : ℝ}
    (consts : EdgeUpperConsts F κ₁ κ₂ c₀) (hn3 : 3 ≤ n) (hp0 : 0 < p) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {Y : EdgeDataset n} {θs wPerp : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hind : EdgeIndHyp F p γ consts.Mcoef lam Y θs wPerp
      consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) (m : Fin n) :
    ‖WithLp.ofLp (edgeLOOGDIter F p m θs Y γ (edgeEta n p γ consts.Mcoef) wPerp t - θs)‖ ≤
      1 / 2 := by
  set η := edgeEta n p γ consts.Mcoef
  have htri : ‖WithLp.ofLp (edgeLOOGDIter F p m θs Y γ η wPerp t - θs)‖ ≤
      ‖WithLp.ofLp (edgeLOOGDIter F p m θs Y γ η wPerp t - edgeGDIter F Y γ η wPerp θs t)‖ +
        ‖WithLp.ofLp (edgeGDIter F Y γ η wPerp θs t - θs)‖ := by
    simpa only [← WithLp.ofLp_add, sub_add_sub_cancel] using norm_add_le
      (WithLp.ofLp (edgeLOOGDIter F p m θs Y γ η wPerp t - edgeGDIter F Y γ η wPerp θs t))
      (WithLp.ofLp (edgeGDIter F Y γ η wPerp θs t - θs))
  have h3 : ‖WithLp.ofLp (edgeLOOGDIter F p m θs Y γ η wPerp t -
      edgeGDIter F Y γ η wPerp θs t)‖ ≤ consts.C₃ * edgeRate₂ n p lam :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg consts.C₃_pos.le
      (edgeRate₂_nonneg (by omega) hp0.le hlam.le))).mpr fun i ↦
        (Real.norm_eq_abs _).symm ▸ (abs_apply_le_norm _ i).trans ((edgeIndHyp_iff.mp hind).2.2.2 m)
  have hle := (mul_le_mul_of_nonneg_left (edgeRate₂_le_of_hS consts hn3 hp0 hnp)
    (by linarith [consts.C₃_pos, consts.C₄_pos])).trans consts.half_cond
  linarith [(edgeIndHyp_iff.mp hind).2.1]

/-- Step-size identities and contraction bounds for `edgeEta` under `EdgeUpperConsts`. -/
theorem edgeEta_bounds {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p) :
    let S := (n : ℝ) * p
    let γ := c₀ * Real.sqrt (S * Real.log n)
    let η := edgeEta n p γ consts.Mcoef
    0 < S ∧ 0 < γ ∧ 0 < η ∧ η * (γ + consts.Mcoef * S) = 1 ∧ η * γ ≤ 1 ∧
      η ≤ (consts.Mcoef * S)⁻¹ ∧ ((1 + consts.Mcoef) * S)⁻¹ ≤ η ∧
      1 - η * (S / (2 * κ₂)) ≤ 1 - consts.ρ₁ := by
  set S : ℝ := (n : ℝ) * p
  set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := edgeEta n p γ consts.Mcoef
  have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := mul_pos hn_pos hp0
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog))
  have hc₀_le : c₀ ^ 2 ≤ consts.c₁_thresh := (le_max_left _ _).trans consts.c₁_ge
  have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left 1 lam) consts.c₁_pos.le) hlog.le).trans_eq'
    (by ring)).trans hnp
  have hγ_le : γ ≤ S := le_of_sq_le_sq_nn
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [mul_pos hS_pos hlog]) hS_pos.le
  have hM := consts.Mcoef_pos hF
  have hden : 0 < γ + consts.Mcoef * S := by positivity
  have hη_pos : 0 < η := inv_pos.mpr hden
  have hη_mul : η * (γ + consts.Mcoef * S) = 1 := inv_mul_cancel₀ hden.ne'
  have hη_ge : ((1 + consts.Mcoef) * S)⁻¹ ≤ η := inv_anti₀ hden (by linarith)
  have hρ₁ : consts.ρ₁ ≤ η * (S / (2 * κ₂)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hη_ge
      (div_nonneg hS_pos.le (by linarith [hF.κ₂_pos])))
    rw [consts.ρ₁_eq]; field_simp [hS_pos.ne', hF.κ₂_pos.ne', (show 1 + consts.Mcoef ≠ 0 by
      linarith)]
  exact ⟨hS_pos, hγ_pos, hη_pos, hη_mul, by nlinarith [hη_pos, mul_pos hM hS_pos],
    inv_anti₀ (mul_pos hM hS_pos) (by linarith), hη_ge, by linarith⟩

/-- One-step `(1 - consts.ρ₁)` contraction on zero-sum vectors within `ℓ_∞` radius `1 / 2` of
`θ*`. -/
theorem edge_seg_gdStep_contraction {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) {Y : EdgeDataset n}
    (hdeg : EdgeDegreeEvent p Y) (hhess : EdgeHessianEvent p Y)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : ‖WithLp.ofLp (a - θs)‖ ≤ 1 / 2)
    (hb : ‖WithLp.ofLp (b - θs)‖ ≤ 1 / 2) (hsuma : ∑ i, a i = 0) (hsumb : ∑ i, b i = 0) :
    let S := (n : ℝ) * p
    let γ := c₀ * Real.sqrt (S * Real.log n)
    let η := edgeEta n p γ consts.Mcoef
    ‖(a - η • (gradient (edgeNegLogLik F Y) a + γ • a)) -
      (b - η • (gradient (edgeNegLogLik F Y) b + γ • b))‖ ≤ (1 - consts.ρ₁) * ‖a - b‖ := by
  set S : ℝ := (n : ℝ) * p
  set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := edgeEta n p γ consts.Mcoef
  obtain ⟨hS_pos, hγ_pos, hη_pos, hη_mul, _, _, _, hcontr⟩ :=
    edgeEta_bounds hF hc₀ consts hn3 hp0 hnp
  have hμM : S / (2 * κ₂) ≤ consts.Mcoef * S := by
    have : 1 < κ₂ * κ₂ := (div_lt_iff₀ hF.κ₂_pos).mp
      ((hF.negLog_hess_gt_on 0 (by simp)).trans (hF.negLog_hess_lt 0))
    have h1 : (2 * κ₂)⁻¹ ≤ 4 * κ₂ := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith [hF.κ₂_pos])]; nlinarith [hF.κ₂_pos]
    rw [div_eq_mul_inv, mul_comm S]
    refine mul_le_mul_of_nonneg_right ?_ hS_pos.le
    rw [consts.Mcoef_eq]; linarith [h1, sq_nonneg κ₁]
  have hgd := norm_gdStep_sub_le_of_hessian_bounds (contDiff_edgeNegLogLik hF Y)
    (by positivity [hF.κ₂_pos]) hμM hη_pos hη_mul.le a b (fun τ hτ u hu ↦ by
      have hz : ‖WithLp.ofLp ((b + τ • (a - b)) - θs)‖ ≤ 1 := by
        rw [show (b + τ • (a - b)) - θs = (1 - τ) • (b - θs) + τ • (a - θs) by module,
          WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg hτ.1]; nlinarith [ha, hb, hτ.1, hτ.2]
      exact edgeNegLogLik_hessian_lower_of_edgeHessianEvent hF hθs hhess hz hu)
    (fun τ _ u ↦ (edgeNegLogLik_hessian_upper_of_edgeDegreeEvent hF hdeg
      (b + τ • (a - b)) u).trans <| by
      rw [show 3 * κ₂ * (n : ℝ) * p * ‖u‖ ^ 2 = (3 * κ₂ * S) * ‖u‖ ^ 2 by dsimp [S]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by rw [consts.Mcoef_eq]; linarith [sq_nonneg κ₁, hF.κ₂_pos]) hS_pos.le) (sq_nonneg _))
    (sum_gradient_edgeNegLogLik_eq_zero hF Y)
  rw [show ∑ i : Fin n, (a i - b i) = 0 by simp [Finset.sum_sub_distrib, hsuma, hsumb]] at hgd
  simp only [abs_zero, mul_zero, zero_div, add_zero] at hgd
  exact hgd.trans (mul_le_mul_of_nonneg_right (by linarith only [hcontr, mul_pos hη_pos hγ_pos])
    (norm_nonneg _))

/-! ### 4. Deterministic induction base and single-step bounds -/

/-- Base case `t = 0` of the induction hypothesis `EdgeIndHyp`. -/
theorem edgeIndHyp_zero {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (consts : EdgeUpperConsts F κ₁ κ₂ c₀) (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hlam : 0 ≤ lam)
    (γ : ℝ) (Y : EdgeDataset n) (θs wPerp : EuclideanSpace ℝ (Fin n)) :
    EdgeIndHyp F p γ consts.Mcoef lam Y θs wPerp consts.C₁ consts.C₂ consts.C₃ consts.C₄ 0 := by
  have hr₂ := edgeRate₂_nonneg hn hp0 hlam
  have hr₁ : 0 ≤ edgeRate₁ n p lam := mul_nonneg (Real.sqrt_nonneg _) hr₂
  simp only [edgeIndHyp_iff, edgeGDIter_zero, edgeLOOGDIter_zero, sub_self, norm_zero,
    WithLp.ofLp_zero, abs_zero]
  exact ⟨mul_nonneg consts.C₁_pos.le hr₁, mul_nonneg consts.C₄_pos.le hr₂,
    fun _ ↦ mul_nonneg consts.C₂_pos.le hr₂, fun _ ↦ mul_nonneg consts.C₃_pos.le hr₂⟩

/-- **Proposition 6.1** (`\label{prop: inductive step 1}`, `6_Proofs_Edge_Privacy.tex:176-181`),
deterministic event-conditioned step (combined with high-probability base events in
`edge_indHyp_all_steps`): Euclidean $\ell_2$ bound `‖θ_⊥^{t+1} - θ*‖ ≤ C₁ * r₁`. -/
theorem edge_step1 {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {Y : EdgeDataset n} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : EdgeBaseEvents F κ₁ p lam θs Y w) {t : ℕ}
    (hind : EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
      consts.Mcoef lam Y θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) :
    ‖edgeGDIter F Y (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
        (edgeEta n p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef)
        (perpNoise w) θs (t + 1) - θs‖ ≤ consts.C₁ * edgeRate₁ n p lam := by
  set S : ℝ := (n : ℝ) * p
  set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := edgeEta n p γ consts.Mcoef
  set θt := edgeGDIter F Y γ η (perpNoise w) θs t
  obtain ⟨hS_pos, hγ_pos, hη_pos, _, hηγ, hη_le, _, _⟩ :=
    edgeEta_bounds hF hc₀ consts hn3 hp0 hnp
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₁ : 0 ≤ edgeRate₁ n p lam :=
    mul_nonneg (Real.sqrt_nonneg _) (edgeRate₂_nonneg (by omega) hp0.le hlam.le)
  have hgd := edge_seg_gdStep_contraction hF hc₀ consts hn3 hp0 hnp hθs hbase.1 hbase.2.1
    (norm_ofLp_edgeGDIter_sub_le_half consts hn3 hp0 hlam hnp hind) (by simp)
    (sum_edgeGDIter_eq_zero (by omega) hF Y hγ_pos hη_pos.le hηγ w
      (mem_paramBall_iff.mp hθs).2 t) (mem_paramBall_iff.mp hθs).2
  have h1 : (1 - consts.ρ₁) * ‖θt - θs‖ ≤ (1 - consts.ρ₁) * (consts.C₁ * edgeRate₁ n p lam) :=
    mul_le_mul_of_nonneg_left (edgeIndHyp_iff.mp hind).1 (by linarith [edge_ρ₁_lt_one hF consts])
  have hgrad_bd : ‖gradient (edgeNegLogLik F Y) θs‖ ≤ 3 * κ₁ * √n * √(S * Real.log n) := by
    have hg := edgeGradEvent_iff.mp hbase.2.2.1
    rw [show (n : ℝ) ^ 2 * p * Real.log n = (n : ℝ) * (S * Real.log n) by dsimp [S]; ring,
      Real.sqrt_mul (Nat.cast_nonneg n)] at hg
    exact hg.trans_eq (by ring)
  have hθs_bd : ‖θs‖ ≤ Real.sqrt n := le_of_sq_le_sq_nn (by
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ (sq_abs _).symm.le.trans
      ((pow_le_pow_left₀ (abs_nonneg _) ((mem_paramBall_iff.mp hθs).1 i) 2).trans_eq
        (one_pow 2))).trans_eq (by simp)) (Real.sqrt_nonneg _)
  have hw_bd : ‖perpNoise w‖ ≤ 9 * Real.sqrt n * lam * Real.log n :=
    (norm_perpNoise_le w).trans ((norm_le_sqrt_mul_ofLp w).trans ((mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ (Real.norm_eq_abs _).symm ▸
        (laplaceEvent_iff.mp hbase.2.2.2).2 i) (Real.sqrt_nonneg _)).trans_eq (by ring)))
  set K := max (3 * κ₁ + c₀) 9
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 9).trans (le_max_right _ _)
  have htri : ‖gradient (edgeNegLogLik F Y) θs + γ • θs + perpNoise w‖ ≤
      (K * √n) * √(S * Real.log n) + (K * √n) * (lam * Real.log n) := by
    have hn := (norm_add_le (gradient (edgeNegLogLik F Y) θs + γ • θs) (perpNoise w)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos] at hn
    have p1 : (3 * κ₁ + c₀) * √n * √(S * Real.log n) ≤ (K * √n) * √(S * Real.log n) := by
      have := le_max_left (3 * κ₁ + c₀) 9; gcongr
    have p2 : 9 * √n * lam * Real.log n ≤ (K * √n) * (lam * Real.log n) := by
      rw [show 9 * √n * lam * Real.log n = (9 * √n) * (lam * Real.log n) by ring]
      have := le_max_right (3 * κ₁ + c₀) 9; gcongr
    linarith only [hn, hgrad_bd, hw_bd, mul_le_mul_of_nonneg_left hθs_bd hγ_pos.le, p1, p2]
  have hterm2 : η * ‖gradient (edgeNegLogLik F Y) θs + γ • θs + perpNoise w‖ ≤
      (K / consts.Mcoef) * edgeRate₁ n p lam := by
    refine ((mul_le_mul_of_nonneg_left htri hη_pos.le).trans_eq (mul_add _ _ _)).trans ?_
    refine (add_le_add (eta_mul_sqrt_le hS_pos (mul_nonneg hK0 (Real.sqrt_nonneg n)) hη_le)
      (eta_mul_le_div (mul_nonneg hK0 (Real.sqrt_nonneg n)) (mul_nonneg hlam.le hlog_nn)
        hη_le)).trans_eq ?_
    rw [edgeRate₁_def, edgeRate₂_def]; ring
  have hfinal : ‖edgeGDIter F Y γ η (perpNoise w) θs (t + 1) - θs‖ ≤
      ‖(θt - η • (gradient (edgeNegLogLik F Y) θt + γ • θt)) -
        (θs - η • (gradient (edgeNegLogLik F Y) θs + γ • θs))‖ +
      η * ‖gradient (edgeNegLogLik F Y) θs + γ • θs + perpNoise w‖ := by
    rw [edgeGDIter_succ, perturbedGDStep_def, show (θt - η • (gradient (edgeNegLogLik F Y) θt +
      γ • θt + perpNoise w)) - θs = ((θt - η • (gradient (edgeNegLogLik F Y) θt + γ • θt)) -
      (θs - η • (gradient (edgeNegLogLik F Y) θs + γ • θs))) -
      η • (gradient (edgeNegLogLik F Y) θs + γ • θs + perpNoise w) by module]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos])
  linarith only [hfinal, hgd, h1, hterm2, mul_le_mul_of_nonneg_right consts.step1_cond hr₁]

/-- **Proposition 6.3** (`\label{prop: inductive step 4}`, `6_Proofs_Edge_Privacy.tex:310-315`),
deterministic event-conditioned step (combined with `edgeLOOGradDiff_concentration` in
`edge_indHyp_all_steps`): leave-one-out $\ell_2$ stability
`‖θ^{(m), t+1} - θ_⊥^{t+1}‖ ≤ C₃ * r₂`. -/
theorem edge_step4 {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {Y : EdgeDataset n} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : EdgeBaseEvents F κ₁ p lam θs Y w) {t : ℕ}
    (hind : EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
      consts.Mcoef lam Y θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t)
    (hgradDiff : EdgeStepGradDiffEvent F κ₁ p
      (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef θs Y w t)
    (m : Fin n) :
    ‖edgeLOOGDIter F p m θs Y (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
        (edgeEta n p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef)
        (perpNoise w) (t + 1) -
      edgeGDIter F Y (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
        (edgeEta n p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef)
        (perpNoise w) θs (t + 1)‖ ≤ consts.C₃ * edgeRate₂ n p lam := by
  set S : ℝ := (n : ℝ) * p
  set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := edgeEta n p γ consts.Mcoef
  set θt := edgeGDIter F Y γ η (perpNoise w) θs t
  set v := edgeLOOGDIter F p m θs Y γ η (perpNoise w) t
  obtain ⟨hS_pos, hγ_pos, hη_pos, _, hηγ, hη_le, _, _⟩ :=
    edgeEta_bounds hF hc₀ consts hn3 hp0 hnp
  have hr₂ : 0 ≤ edgeRate₂ n p lam := edgeRate₂_nonneg (by omega) hp0.le hlam.le
  have hv_half := norm_ofLp_edgeLOOGDIter_sub_le_half consts hn3 hp0 hlam hnp hind m
  have hgd := edge_seg_gdStep_contraction hF hc₀ consts hn3 hp0 hnp hθs hbase.1 hbase.2.1
    hv_half (norm_ofLp_edgeGDIter_sub_le_half consts hn3 hp0 hlam hnp hind)
    (sum_edgeLOOGDIter_eq_zero (by omega) hF p Y m hγ_pos hη_pos.le hηγ w
      (mem_paramBall_iff.mp hθs).2 t)
    (sum_edgeGDIter_eq_zero (by omega) hF Y hγ_pos hη_pos.le hηγ w
      (mem_paramBall_iff.mp hθs).2 t)
  have h1 : (1 - consts.ρ₁) * ‖v - θt‖ ≤ (1 - consts.ρ₁) * (consts.C₃ * edgeRate₂ n p lam) :=
    mul_le_mul_of_nonneg_left ((edgeIndHyp_iff.mp hind).2.2.2 m)
      (by linarith [edge_ρ₁_lt_one hF consts])
  set Δ := gradient (edgeNegLogLik F Y) v - gradient (edgeLOONegLogLik F p m θs Y) v
  have hΔ_norm : ‖Δ‖ ≤ 11 * (κ₁ + κ₁ ^ 2) * Real.sqrt (S * Real.log n) := by
    have hdiff := edgeLOOGradDiffEvent_iff.mp (hgradDiff m)
    have hκ : (7 * κ₁ + 7 * κ₁ ^ 2) * (1 + ‖WithLp.ofLp (v - θs)‖) ≤ 11 * (κ₁ + κ₁ ^ 2) := by
      have hκ0 : 0 ≤ κ₁ + κ₁ ^ 2 := by positivity [hF.κ₁_pos]
      nlinarith [hv_half, hκ0]
    exact hdiff.trans (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))
  have hsqrt : Real.sqrt (Real.log n / S) ≤ edgeRate₂ n p lam := by
    rw [edgeRate₂_def]; exact le_add_of_nonneg_right (by positivity)
  have hterm2 : η * ‖Δ‖ ≤ (11 * (κ₁ + κ₁ ^ 2) / consts.Mcoef) * edgeRate₂ n p lam :=
    ((mul_le_mul_of_nonneg_left hΔ_norm hη_pos.le).trans (eta_mul_sqrt_le hS_pos
      (by positivity [hF.κ₁_pos]) hη_le)).trans (mul_le_mul_of_nonneg_left hsqrt
      (by positivity [hF.κ₁_pos, consts.Mcoef_pos hF]))
  have hfinal : ‖edgeLOOGDIter F p m θs Y γ η (perpNoise w) (t + 1) -
      edgeGDIter F Y γ η (perpNoise w) θs (t + 1)‖ ≤
      ‖(v - η • (gradient (edgeNegLogLik F Y) v + γ • v)) -
        (θt - η • (gradient (edgeNegLogLik F Y) θt + γ • θt))‖ + η * ‖Δ‖ := by
    rw [edgeLOOGDIter_succ, edgeGDIter_succ, perturbedGDStep_def, perturbedGDStep_def,
      show (v - η • (gradient (edgeLOONegLogLik F p m θs Y) v + γ • v + perpNoise w)) -
        (θt - η • (gradient (edgeNegLogLik F Y) θt + γ • θt + perpNoise w)) =
        ((v - η • (gradient (edgeNegLogLik F Y) v + γ • v)) -
          (θt - η • (gradient (edgeNegLogLik F Y) θt + γ • θt))) + η • Δ by dsimp [Δ]; module]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos])
  linarith only [hfinal, hgd, h1, hterm2, mul_le_mul_of_nonneg_right consts.step4_cond hr₂]

/-- **Proposition 6.2** (`\label{prop: inductive step 3}`, `6_Proofs_Edge_Privacy.tex:242-247`),
deterministic event-conditioned step (combined with high-probability events in
`edge_indHyp_all_steps`): coordinatewise MVT bound `|θ^{(m), t+1} m - θ*_m| ≤ C₂ * r₂`. -/
theorem edge_step3 {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {Y : EdgeDataset n} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : EdgeBaseEvents F κ₁ p lam θs Y w) {t : ℕ}
    (hind : EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
      consts.Mcoef lam Y θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t)
    (m : Fin n) :
    |edgeLOOGDIter F p m θs Y (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
        (edgeEta n p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef)
        (perpNoise w) (t + 1) m - θs m| ≤ consts.C₂ * edgeRate₂ n p lam := by
  set S : ℝ := (n : ℝ) * p
  set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := edgeEta n p γ consts.Mcoef
  set θt := edgeGDIter F Y γ η (perpNoise w) θs t
  set v := edgeLOOGDIter F p m θs Y γ η (perpNoise w) t
  obtain ⟨hS_pos, hγ_pos, hη_pos, hη_mul, _, hη_le, hη_ge, _⟩ :=
    edgeEta_bounds hF hc₀ consts hn3 hp0 hnp
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₂ : 0 ≤ edgeRate₂ n p lam := edgeRate₂_nonneg (by omega) hp0.le hlam.le
  have hM := consts.Mcoef_pos hF
  have hv_pt (k : Fin n) : |v k - θs k| ≤ 1 / 2 :=
    (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      norm_le_pi_norm (WithLp.ofLp (v - θs)) k : |v k - θs k| ≤ ‖WithLp.ofLp (v - θs)‖).trans
      (norm_ofLp_edgeLOOGDIter_sub_le_half consts hn3 hp0 hlam hnp hind m)
  have hmvt (j : Fin n) : ∃ bj : ℝ, min (v m - v j) (θs m - θs j) ≤ bj ∧
      bj ≤ max (v m - v j) (θs m - θs j) ∧ F (v m - v j) - F (θs m - θs j) =
        deriv F bj * ((v m - θs m) - (v j - θs j)) := by
    obtain ⟨c, hc1, hc2, hs⟩ := exists_deriv_eq_sub
      (hF.contDiff.differentiable (by norm_num)) (v m - v j) (θs m - θs j)
    exact ⟨c, hc1, hc2, hs.trans (by ring)⟩
  choose b hb1 hb2 hFdiff using hmvt
  let sc (j : Fin n) := deriv F (v m - v j) / (F (v m - v j) * (1 - F (v m - v j)))
  let wt (j : Fin n) := deriv F (b j) * sc j
  have hsc_pos (j) : 0 < sc j := div_pos (hF.deriv_pos _)
    (mul_pos (hF.range_open _).1 (sub_pos.mpr (hF.range_open _).2))
  have hwt_nn (j) : 0 ≤ wt j := mul_nonneg (hF.deriv_nonneg _) (hsc_pos j).le
  have hwt_le (j) : wt j ≤ κ₁ ^ 2 / 4 := (mul_le_mul (hF.deriv_le _) (hF.score_lt _).le
    (hsc_pos j).le (by linarith [hF.κ₁_pos])).trans_eq (by ring)
  have hθ_ij (j) : |θs m - θs j| ≤ 2 := (abs_sub _ _).trans
    (by linarith [(mem_paramBall_iff.mp hθs).1 m, (mem_paramBall_iff.mp hθs).1 j])
  have hbd_v (j) : |v m - v j| ≤ 3 := by
    have h1 := abs_add_le ((v m - θs m) - (v j - θs j)) (θs m - θs j)
    have h2 := abs_sub (v m - θs m) (v j - θs j)
    rw [show (v m - θs m) - (v j - θs j) + (θs m - θs j) = v m - v j by ring] at h1
    linarith [hv_pt m, hv_pt j, hθ_ij j]
  have hbd_b (j) : |b j| ≤ 3 := abs_le.mpr
    ⟨(le_min (neg_le_of_abs_le (hbd_v j)) (neg_le_of_abs_le ((hθ_ij j).trans (by norm_num)))).trans
      (hb1 j), (hb2 j).trans (max_le (le_of_abs_le (hbd_v j))
      (le_of_abs_le ((hθ_ij j).trans (by norm_num))))⟩
  have hwt_ge (j) : 4 * consts.cF ^ 2 ≤ wt j := by
    have hq : F (v m - v j) * (1 - F (v m - v j)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (F (v m - v j) - 1 / 2)]
    have hsc : 4 * consts.cF ≤ sc j := (le_div_iff₀ (mul_pos (hF.range_open _).1
      (sub_pos.mpr (hF.range_open _).2))).mpr (by nlinarith only [hq, consts.cF_le _ (hbd_v j),
        consts.cF_pos])
    change 4 * consts.cF ^ 2 ≤ deriv F (b j) * sc j
    nlinarith only [consts.cF_le _ (hbd_b j), hsc, consts.cF_pos]
  have hgrad_eq : gradient (edgeLOONegLogLik F p m θs Y) v m =
      p * ∑ j ∈ Finset.univ.erase m, wt j * ((v m - θs m) - (v j - θs j)) := by
    rw [gradient_edgeLOONegLogLik_apply_self hF p m θs Y v]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp [wt, sc]; rw [hFdiff j]; ring)
  set coeff := 1 - η * γ - η * p * ∑ j ∈ Finset.univ.erase m, wt j
  have hcard : ((Finset.univ.erase m).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hdecomp : edgeLOOGDIter F p m θs Y γ η (perpNoise w) (t + 1) m - θs m =
      coeff * (v m - θs m) + η * p * ∑ j ∈ Finset.univ.erase m, wt j * (v j - θs j) -
        η * γ * θs m - η * perpNoise w m := by
    have hv_eq : edgeLOOGDIter F p m θs Y γ η (perpNoise w) t = v := rfl
    rw [edgeLOOGDIter_succ, perturbedGDStep_def, hv_eq]; simp only [PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hgrad_eq, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]; dsimp [coeff]; ring
  have hcoeff_nn : 0 ≤ coeff := by
    have hsum_le : ∑ j ∈ Finset.univ.erase m, wt j ≤ (n : ℝ) * (κ₁ ^ 2 / 4) := by
      have h := (Finset.sum_le_sum fun j _ ↦ hwt_le j).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hs : p * ∑ j ∈ Finset.univ.erase m, wt j ≤ (κ₁ ^ 2 / 4) * S :=
      (mul_le_mul_of_nonneg_left hsum_le hp0.le).trans_eq (by dsimp [S]; ring)
    have h2 : 1 - η * (γ + (κ₁ ^ 2 / 4) * S) = η * (4 * κ₂ * S) := by
      calc 1 - η * (γ + (κ₁ ^ 2 / 4) * S) = η * (γ + consts.Mcoef * S) -
          η * (γ + (κ₁ ^ 2 / 4) * S) := by rw [hη_mul]
        _ = η * (4 * κ₂ * S) := by rw [consts.Mcoef_eq]; ring
    have h3 := mul_le_mul_of_nonneg_left hs hη_pos.le
    have h4 : 0 ≤ η * (4 * κ₂ * S) := mul_nonneg hη_pos.le (by positivity [hF.κ₂_pos])
    dsimp [coeff]; linarith only [h2, h3, h4]
  have hcoeff_le : coeff ≤ 1 - consts.ρ₂ := by
    have hn_three : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3
    have hsum_ge : (2 / 3 : ℝ) * (n : ℝ) * (4 * consts.cF ^ 2) ≤
        ∑ j ∈ Finset.univ.erase m, wt j := by
      have h := Finset.sum_le_sum (s := Finset.univ.erase m) fun j _ ↦ hwt_ge j
      rw [Finset.sum_const, nsmul_eq_mul, hcard] at h
      exact (mul_le_mul_of_nonneg_right (by linarith : (2 / 3 : ℝ) * n ≤ n - 1)
        (by positivity)).trans h
    have hs : (8 / 3 : ℝ) * consts.cF ^ 2 * S ≤ p * ∑ j ∈ Finset.univ.erase m, wt j :=
      (mul_le_mul_of_nonneg_left hsum_ge hp0.le).trans_eq' (by dsimp [S]; ring)
    have hρ₂ : consts.ρ₂ ≤ η * ((8 / 3 : ℝ) * consts.cF ^ 2 * S) := by
      have h := mul_le_mul_of_nonneg_right hη_ge
        (by positivity [consts.cF_pos] : 0 ≤ (8 / 3 : ℝ) * consts.cF ^ 2 * S)
      rw [consts.ρ₂_eq]; refine h.trans_eq' ?_; dsimp [S]
      field_simp [hn_pos.ne', hp0.ne', (show 1 + consts.Mcoef ≠ 0 by linarith)]
    have h3 := mul_le_mul_of_nonneg_left hs hη_pos.le
    dsimp [coeff]; linarith only [h3, hρ₂, mul_pos hη_pos hγ_pos]
  have hterm1 : |coeff * (v m - θs m)| ≤
      (1 - consts.ρ₂) * (consts.C₂ * edgeRate₂ n p lam) := by
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    exact (mul_le_mul hcoeff_le ((edgeIndHyp_iff.mp hind).2.2.1 m) (abs_nonneg _)
      (by linarith [edge_ρ₂_lt_one hF consts])).trans_eq (by ring)
  have hcs_sum : ∑ j ∈ Finset.univ.erase m, |v j - θs j| ≤ √((n : ℝ) - 1) * ‖v - θs‖ := by
    refine le_of_sq_le_sq_nn ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase m)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j - θs j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [hcard] at hcs; rw [mul_pow, Real.sq_sqrt hn1.le, EuclideanSpace.real_norm_sq_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _) hn1.le)
  have hterm2 : η * p * |∑ j ∈ Finset.univ.erase m, wt j * (v j - θs j)| ≤
      consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + consts.C₁) * edgeRate₂ n p lam := by
    have habs : |∑ j ∈ Finset.univ.erase m, wt j * (v j - θs j)| ≤
        (κ₁ ^ 2 / 4) * (√((n : ℝ) - 1) * ‖v - θs‖) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hwt_nn j)]
        exact mul_le_mul_of_nonneg_right (hwt_le j) (abs_nonneg _)).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hcs_sum (by positivity))))
    have htri : ‖v - θs‖ ≤ (consts.C₃ + consts.C₁ * √n) * edgeRate₂ n p lam := by
      have h1 := (edgeIndHyp_iff.mp hind).1; rw [edgeRate₁_def] at h1
      linarith only
        [h1, norm_sub_le_norm_sub_add_norm_sub v θt θs, (edgeIndHyp_iff.mp hind).2.2.2 m]
    have hrt1 : √((n : ℝ) - 1) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.sqrt_le_iff.mpr
      ⟨hn_pos.le, by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith⟩) hn_pos.le
    have hrt2 : √((n : ℝ) - 1) * √n / (n : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hn_pos]; refine le_of_sq_le_sq_nn ?_ (by positivity)
      rw [mul_pow, one_mul, Real.sq_sqrt hn1.le, Real.sq_sqrt hn_pos.le]
      have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith
    have hcomb : (√((n : ℝ) - 1) / (n : ℝ)) * ‖v - θs‖ ≤
        (consts.C₃ + consts.C₁) * edgeRate₂ n p lam := by
      have hC₃ := consts.C₃_pos.le; have hC₁ := consts.C₁_pos.le
      calc (√((n : ℝ) - 1) / (n : ℝ)) * ‖v - θs‖
          ≤ (√((n : ℝ) - 1) / (n : ℝ)) *
              ((consts.C₃ + consts.C₁ * √n) * edgeRate₂ n p lam) := by gcongr
        _ = (consts.C₃ * (√((n : ℝ) - 1) / (n : ℝ)) +
              consts.C₁ * (√((n : ℝ) - 1) * √n / (n : ℝ))) * edgeRate₂ n p lam := by ring
        _ ≤ (consts.C₃ * 1 + consts.C₁ * 1) * edgeRate₂ n p lam := by gcongr
        _ = (consts.C₃ + consts.C₁) * edgeRate₂ n p lam := by ring
    have hηS : η * S ≤ consts.Mcoef⁻¹ := (mul_le_mul_of_nonneg_right hη_le hS_pos.le).trans_eq
      (by rw [mul_inv]; field_simp [hS_pos.ne'])
    have hηp_eq : η * p = (η * S) / (n : ℝ) := by dsimp [S]; field_simp [hn_pos.ne']
    calc η * p * |∑ j ∈ Finset.univ.erase m, wt j * (v j - θs j)|
        ≤ (η * S) * ((κ₁ ^ 2 / 4) * ((√((n : ℝ) - 1) / (n : ℝ)) * ‖v - θs‖)) :=
          hηp_eq ▸ ((mul_le_mul_of_nonneg_left habs (div_nonneg (mul_nonneg hη_pos.le hS_pos.le)
            hn_pos.le)).trans_eq (by ring)).trans_eq' (by ring)
      _ ≤ consts.Mcoef⁻¹ * ((κ₁ ^ 2 / 4) *
            ((consts.C₃ + consts.C₁) * edgeRate₂ n p lam)) := by gcongr
      _ = consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + consts.C₁) * edgeRate₂ n p lam := by ring
  have hterm3 : η * γ * |θs m| + η * |perpNoise w m| ≤
      ((c₀ + 17) / consts.Mcoef) * edgeRate₂ n p lam := by
    have hsqrt : Real.sqrt (Real.log n / S) ≤ edgeRate₂ n p lam := by
      rw [edgeRate₂_def]; exact le_add_of_nonneg_right (by positivity)
    have hlog : lam * Real.log n / S ≤ edgeRate₂ n p lam := by
      rw [edgeRate₂_def]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h1 := (mul_le_of_le_one_right (mul_nonneg hη_pos.le hγ_pos.le)
      ((mem_paramBall_iff.mp hθs).1 m)).trans ((eta_mul_sqrt_le hS_pos hc₀.le hη_le).trans
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)))
    have h2 := (((mul_le_mul_of_nonneg_left (abs_perpNoise_le_of_laplaceEvent hn3
      hbase.2.2.2 m) hη_pos.le).trans_eq (by ring)).trans (eta_mul_le_div (c := 17)
      (by norm_num) (mul_nonneg hlam.le hlog_nn) hη_le)).trans
      (mul_le_mul_of_nonneg_left hlog (by positivity))
    exact (add_le_add h1 h2).trans_eq (by ring)
  have htri : |edgeLOOGDIter F p m θs Y γ η (perpNoise w) (t + 1) m - θs m| ≤
      |coeff * (v m - θs m)| +
        η * p * |∑ j ∈ Finset.univ.erase m, wt j * (v j - θs j)| +
        η * γ * |θs m| + η * |perpNoise w m| := by
    rw [hdecomp]
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans_eq ?_
    rw [abs_mul (η * p), abs_of_pos (mul_pos hη_pos hp0),
      abs_mul (η * γ), abs_of_pos (mul_pos hη_pos hγ_pos), abs_mul η, abs_of_pos hη_pos]
  linarith only [htri, hterm1, hterm2, hterm3, mul_le_mul_of_nonneg_right consts.step3_cond hr₂]

/-- **Proposition 6.4** (`\label{prop: inductive step 2}`, `6_Proofs_Edge_Privacy.tex:368-373`),
combining `edge_step3` and `edge_step4` (combined with high-probability events in
`edge_indHyp_all_steps`): $\ell_\infty$ bound `‖WithLp.ofLp (θ_⊥^{t+1} - θ*)‖ ≤ C₄ * r₂`. -/
theorem edge_step2 {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam γ η : ℝ}
    (consts : EdgeUpperConsts F κ₁ κ₂ c₀) (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hlam : 0 ≤ lam)
    {Y : EdgeDataset n} {θs wPerp : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hstep3 : ∀ m : Fin n,
      |edgeLOOGDIter F p m θs Y γ η wPerp (t + 1) m - θs m| ≤
        consts.C₂ * edgeRate₂ n p lam)
    (hstep4 : ∀ m : Fin n,
      ‖edgeLOOGDIter F p m θs Y γ η wPerp (t + 1) -
        edgeGDIter F Y γ η wPerp θs (t + 1)‖ ≤ consts.C₃ * edgeRate₂ n p lam) :
    ‖WithLp.ofLp (edgeGDIter F Y γ η wPerp θs (t + 1) - θs)‖ ≤
      consts.C₄ * edgeRate₂ n p lam := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg consts.C₄_pos.le (edgeRate₂_nonneg hn hp0 hlam))).mpr fun m ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, consts.C₄_eq]
  have hdiff : |edgeGDIter F Y γ η wPerp θs (t + 1) m -
      edgeLOOGDIter F p m θs Y γ η wPerp (t + 1) m| ≤ consts.C₃ * edgeRate₂ n p lam := by
    rw [abs_sub_comm]; exact (abs_apply_le_norm _ m).trans (hstep4 m)
  have htri : |edgeGDIter F Y γ η wPerp θs (t + 1) m - θs m| ≤
      |edgeGDIter F Y γ η wPerp θs (t + 1) m -
        edgeLOOGDIter F p m θs Y γ η wPerp (t + 1) m| +
      |edgeLOOGDIter F p m θs Y γ η wPerp (t + 1) m - θs m| := by
    simpa only [sub_add_sub_cancel] using abs_sub_le _ _ _
  linarith only [htri, hdiff, hstep3 m]

/-- Combined single-step induction implication `t → t + 1`. -/
theorem edge_step_succ {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {Y : EdgeDataset n} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : EdgeBaseEvents F κ₁ p lam θs Y w) {t : ℕ}
    (hind : EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
      consts.Mcoef lam Y θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t)
    (hgradDiff : EdgeStepGradDiffEvent F κ₁ p
      (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)) consts.Mcoef θs Y w t) :
    EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
      consts.Mcoef lam Y θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ (t + 1) :=
  have hs3 := edge_step3 hF hc₀ consts hn3 hp0 hlam hnp hθs hbase hind
  have hs4 := edge_step4 hF hc₀ consts hn3 hp0 hlam hnp hθs hbase hind hgradDiff
  ⟨edge_step1 hF hc₀ consts hn3 hp0 hlam hnp hθs hbase hind,
    edge_step2 consts (by omega) hp0.le hlam.le hs3 hs4, hs3, hs4⟩

/-! ### 5. Multi-step union bound -/

private lemma measurableSet_pi_singleton {ι α : Type*} [Countable ι] [MeasurableSpace α]
    (hms : ∀ a : α, MeasurableSet ({a} : Set α)) (x : ι → α) :
    MeasurableSet ({x} : Set (ι → α)) := by
  rw [show ({x} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {x i} by
    ext f; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ (hms (x i)).preimage (measurable_pi_apply i)

private lemma measurableSet_edgeDataset {n : ℕ} (S : Set (EdgeDataset n)) : MeasurableSet S := by
  rw [show S = ⋃ Y ∈ S, ({Y} : Set (EdgeDataset n)) by ext; simp]
  exact MeasurableSet.biUnion S.toFinite.countable fun Y _ ↦
    measurableSet_pi_singleton measurableSet_singleton Y

private lemma measurableSet_not_laplaceEvent {n : ℕ} (lam : ℝ) :
    MeasurableSet { w : EuclideanSpace ℝ (Fin n) | ¬ LaplaceEvent lam w } := by
  have hcl : IsClosed { w : EuclideanSpace ℝ (Fin n) | LaplaceEvent lam w } := by
    rw [show { w : EuclideanSpace ℝ (Fin n) | LaplaceEvent lam w } =
        { w | |∑ i : Fin n, w i| ≤ 8 * lam * Real.sqrt ((n : ℝ) * Real.log n) } ∩
          ⋂ i : Fin n, { w | |w i| ≤ 9 * lam * Real.log n } by ext w; simp [laplaceEvent_iff]]
    exact (isClosed_le (continuous_sum Finset.univ fun i _ ↦
      (EuclideanSpace.proj i).continuous).abs continuous_const).inter (isClosed_iInter fun i ↦
        isClosed_le (EuclideanSpace.proj i).continuous.abs continuous_const)
  exact hcl.isOpen_compl.measurableSet

/-- **Multi-step union bound** combining Propositions 6.1–6.4 (`edge_step1`, `edge_step3`,
`edge_step4`, `edge_step2`) with the high-probability base events and per-step
`edgeLOOGradDiff_concentration`: for every `T : ℕ`, the joint failure probability of
`EdgeBaseEvents ∧ ∀ t ≤ T, EdgeIndHyp t` under `(edgeDataMeasure p _).prod
(laplaceEuclideanMeasure 0 lam)` is at most `(5 + 4 * T) * n ^ (-9 : ℤ) + 3 * n ^ (-8 : ℤ)`. -/
theorem edge_indHyp_all_steps {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hn_log : 16 * Real.log n ≤ n) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) (T : ℕ) :
    ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
      { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
        ¬ (EdgeBaseEvents F κ₁ p lam θs q.1 q.2 ∧
          ∀ t ≤ T, EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
            consts.Mcoef lam q.1 θs (perpNoise q.2)
            consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) } ≤
      (5 + 4 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) := by
  let ρ := parametricProbMatrix F θs
  have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ (Fin n))
  let μY := edgeDataMeasure p ρ
  let μw := laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam
  let P := μY.prod μw
  set γ : ℝ := c₀ * Real.sqrt ((n : ℝ) * p * Real.log n)
  set η : ℝ := edgeEta n p γ consts.Mcoef
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnp176 : 176 * Real.log n / n ≤ p := by
    have hS1 : consts.c₁_thresh * Real.log n ≤ (n : ℝ) * p := ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 lam) consts.c₁_pos.le) hlog_pos.le).trans_eq'
      (by ring)).trans hnp
    exact (div_le_iff₀' hn_pos).mpr (((mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans consts.c₁_ge) hlog_pos.le)).trans hS1)
  have hnp100 : 100 * Real.log n / n ≤ p :=
    (div_le_div_of_nonneg_right (by linarith) hn_pos.le).trans hnp176
  have hdet (Y : EdgeDataset n) (w : EuclideanSpace ℝ (Fin n))
      (hbase : EdgeBaseEvents F κ₁ p lam θs Y w)
      (hgd : ∀ t < T, EdgeStepGradDiffEvent F κ₁ p γ consts.Mcoef θs Y w t) :
      ∀ t ≤ T, EdgeIndHyp F p γ consts.Mcoef lam Y θs (perpNoise w)
        consts.C₁ consts.C₂ consts.C₃ consts.C₄ t := by
    intro t ht
    induction t with
    | zero => exact edgeIndHyp_zero consts (by omega) hp0.le hlam.le γ Y θs (perpNoise w)
    | succ t ih =>
      exact edge_step_succ hF hc₀ consts hn3 hp0 hlam hnp hθs hbase
        (ih (by omega)) (hgd t (by omega))
  let E_spec : Set (EdgeDataset n × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ (EdgeDegreeEvent p q.1 ∧ EdgeHessianEvent p q.1) }
  let E_grad : Set (EdgeDataset n × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ EdgeGradEvent F κ₁ p θs q.1 }
  let E_lap : Set (EdgeDataset n × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ LaplaceEvent lam q.2 }
  let E_step (t : ℕ) : Set (EdgeDataset n × EuclideanSpace ℝ (Fin n)) :=
    { q | EdgeDegreeEvent p q.1 ∧ ¬ EdgeStepGradDiffEvent F κ₁ p γ consts.Mcoef θs q.1 q.2 t }
  have hsub : { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
      ¬ (EdgeBaseEvents F κ₁ p lam θs q.1 q.2 ∧
        ∀ t ≤ T, EdgeIndHyp F p γ consts.Mcoef lam q.1 θs (perpNoise q.2)
          consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) } ⊆
      E_spec ∪ (E_grad ∪ (E_lap ∪ ⋃ t ∈ Finset.range T, E_step t)) := by
    intro ⟨Y, w⟩ hbad
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq,
      E_spec, E_grad, E_lap, E_step]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩
    exact hbad ⟨⟨h1.1, h1.2, h2, h3⟩, hdet Y w ⟨h1.1, h1.2, h2, h3⟩ fun t ht ↦ h4 t ht h1.1⟩
  have hpow10_9 : (n : ℝ) ^ (-10 : ℤ) ≤ (n : ℝ) ^ (-9 : ℤ) := by
    have hpow : (n : ℝ) ^ (9 : ℤ) ≤ (n : ℝ) ^ (10 : ℤ) := by
      norm_cast; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    simpa only [zpow_neg] using inv_anti₀ (by positivity) hpow
  have hfst (A : Set (EdgeDataset n)) : P.real (Prod.fst ⁻¹' A) = μY.real A :=
    (measurePreserving_fst (μ := μY) (ν := μw)).measureReal_preimage
      (measurableSet_edgeDataset A).nullMeasurableSet
  have hP_spec : P.real E_spec ≤ 3 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { Y | ¬ (EdgeDegreeEvent p Y ∧ EdgeHessianEvent p Y) }).symm ▸
      ((edgeSpectrum_concentration (by omega) hp0 hp1 hnp176 hρ).trans
        (mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)))
  have hP_grad : P.real E_grad ≤ 2 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { Y | ¬ EdgeGradEvent F κ₁ p θs Y }).symm ▸
      ((edgeGrad_concentration hF (by omega) hp0 hp1 hnp100 θs).trans
        (mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)))
  have hP_lap : P.real E_lap ≤ 3 * (n : ℝ) ^ (-8 : ℤ) := by
    rw [show E_lap = Prod.snd ⁻¹' { w | ¬ LaplaceEvent lam w } from rfl,
      (measurePreserving_snd (μ := μY) (ν := μw)).measureReal_preimage
        (measurableSet_not_laplaceEvent lam).nullMeasurableSet]
    exact laplace_tail_bound (by omega) hn_log hlam
  have hP_step (t : ℕ) : P.real (E_step t) ≤ 4 * (n : ℝ) ^ (-9 : ℤ) := by
    let vFun (m : Fin n) (q : EdgeOut n m × EuclideanSpace ℝ (Fin n)) :=
      edgeLOOGDIter F p m θs (edgeOutLift m q.1) γ η (perpNoise q.2) t
    let E_m (m : Fin n) : Set (EdgeDataset n × EuclideanSpace ℝ (Fin n)) :=
      { q | EdgeDegreeEvent p q.1 ∧ ¬ EdgeLOOGradDiffEvent F κ₁ p m θs q.1
        (vFun m ((edgeDatasetSplitEquiv m q.1).2, q.2)) }
    have hsplit : E_step t = ⋃ m : Fin n, E_m m := by
      ext ⟨Y, w⟩
      simp only [E_step, E_m, vFun, EdgeStepGradDiffEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
        ← edgeLOOGDIter_eq_outLift F p _ θs Y γ η (perpNoise w) t, not_forall]
      exact ⟨fun ⟨h1, m, h2⟩ ↦ ⟨m, h1, h2⟩, fun ⟨m, h1, h2⟩ ↦ ⟨h1, m, h2⟩⟩
    rw [hsplit]; refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun m _ ↦ edgeLOOGradDiff_concentration hF (by omega) hp0 hp1
      hnp100 θs m (vFun m) ((measurable_edgeLOOGDIter_outLift hF p m θs γ η t).comp
        (measurable_fst.prodMk (continuous_perpNoise.measurable.comp measurable_snd)))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      ← zpow_one_add₀ hn_pos.ne', show (1 : ℤ) + (-10 : ℤ) = (-9 : ℤ) by norm_num]
  have hP_steps : P.real (⋃ t ∈ Finset.range T, E_step t) ≤ 4 * (T : ℝ) * (n : ℝ) ^ (-9 : ℤ) :=
    (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum fun t _ ↦
      hP_step t).trans_eq <| by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hU := (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add hP_spec <| (measureReal_union_le _ _).trans <| add_le_add hP_grad <|
    (measureReal_union_le _ _).trans <| add_le_add hP_lap hP_steps
  linarith only [hU]

/-- Corollary of `edge_indHyp_all_steps` specializing `EdgeIndHyp` to the final step `T`. -/
theorem edge_indHyp_at_step {n : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ p lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : EdgeUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hn_log : 16 * Real.log n ≤ n) (hlam : 0 < lam)
    (hnp : consts.c₁_thresh * max 1 lam * Real.log n ≤ (n : ℝ) * p)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) (T : ℕ) :
    ((edgeDataMeasure p (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
      { q : EdgeDataset n × EuclideanSpace ℝ (Fin n) |
        ¬ (EdgeBaseEvents F κ₁ p lam θs q.1 q.2 ∧
          EdgeIndHyp F p (c₀ * Real.sqrt ((n : ℝ) * p * Real.log n))
            consts.Mcoef lam q.1 θs (perpNoise q.2)
            consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } ≤
      (5 + 4 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) := by
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 (isPairwiseProbMatrix_parametric hF θs)
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ (Fin n))
  refine (measureReal_mono ?_).trans
    (edge_indHyp_all_steps hF hc₀ consts hn3 hp0 hp1 hn_log hlam hnp hθs T)
  exact fun _ h h' ↦ h ⟨h'.1, h'.2 T le_rfl⟩

end Papers.arxiv_2507_09388
