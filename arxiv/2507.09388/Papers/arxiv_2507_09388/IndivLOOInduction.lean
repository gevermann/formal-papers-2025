module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.IndivHessian
public import Papers.arxiv_2507_09388.IndivLOOConcentration
public import Papers.arxiv_2507_09388.IndivLOOObjective

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.Compact

/-!
# Individual-DP Leave-One-Out Induction and Multi-Step Union Bound

Formalizes `perpNoise`, `IndivUpperConsts`, rates `indivRate₁` (`indivRate₁_def`) and `indivRate₂`
(`indivRate₂_def`), positive lower curvature of `F'` on `[-3, 3]`, deterministic single-step
bounds `indiv_step1`–`indiv_step4`, measurable factorization through `indivOutView`, and the
multi-step union bound `indiv_indHyp_at_step` for `arXiv:2507.09388` under standard Lean axioms.
Source discrepancies: none in this module.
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
private lemma deriv_pos_of_regularLink {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) : 0 < deriv F x := by
  refine lt_of_le_of_ne (hF.deriv_nonneg x) fun hz ↦ ?_
  have hmin : IsLocalMin (deriv F) x := Filter.Eventually.of_forall fun y ↦ hz ▸ hF.deriv_nonneg y
  have hdF := hF.contDiff.differentiable (by norm_num); have hpos (t) := (hF.range_open t).1.ne'
  have hd1 : deriv (fun t ↦ -Real.log (F t)) = -(deriv F / F) :=
    funext fun t ↦ ((hdF t).hasDerivAt.log (hpos t)).neg.deriv
  have hd2 := ((hF.contDiff.differentiable_deriv_two x).hasDerivAt.div
    (hdF x).hasDerivAt (hpos x)).neg.deriv
  rw [← hd1, ← hz, hmin.deriv_eq_zero] at hd2
  simp only [zero_mul, sub_zero, zero_div, neg_zero] at hd2; linarith [hF.negLog_hess_pos x]
private lemma exists_pos_deriv_le_on_Icc {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    (R : ℝ) : ∃ cF : ℝ, 0 < cF ∧ ∀ x : ℝ, |x| ≤ R → cF ≤ deriv F x := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith [le_max_right R 0] : -max R 0 ≤ max R 0))
    (hF.contDiff.continuous_deriv (by norm_num)).continuousOn
  exact ⟨deriv F x₀, deriv_pos_of_regularLink hF x₀,
    fun x hx ↦ hx₀ (abs_le.mp (hx.trans (le_max_left R 0)))⟩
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

/-! ### 1. Orthogonalized Laplace noise `perpNoise` -/

/-- Orthogonal projection `w - ((∑ i, w i) / n) • 1` onto the zero-sum subspace. -/
noncomputable def perpNoise {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w - ((∑ i : Fin n, w i) / (n : ℝ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
lemma perpNoise_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : perpNoise w =
    w - ((∑ i : Fin n, w i) / (n : ℝ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by rfl
@[simp] lemma perpNoise_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    perpNoise w i = w i - (∑ j : Fin n, w j) / (n : ℝ) := by simp [perpNoise_def]
private lemma continuous_perpNoise {n : ℕ} : Continuous (@perpNoise n) :=
  continuous_id.sub (((continuous_sum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous).div_const (n : ℝ)).smul continuous_const)

/-- The coordinate sum of `perpNoise w` vanishes identically when `1 ≤ n`. -/
theorem sum_perpNoise_eq_zero {n : ℕ} (hn : 1 ≤ n) (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, perpNoise w i = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [perpNoise_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn0, sub_self]

/-- Orthogonal projection does not increase Euclidean norm: `‖perpNoise w‖ ≤ ‖w‖`. -/
theorem norm_perpNoise_le {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ‖perpNoise w‖ ≤ ‖w‖ := by
  by_cases hn : n = 0
  · subst hn; simp [perpNoise_def]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    let p : EuclideanSpace ℝ (Fin n) := ((∑ i : Fin n, w i) / (n : ℝ)) • ones
    have horth : inner ℝ (perpNoise w) p = 0 := by
      rw [real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, ones, one_mul, sum_perpNoise_eq_zero hn1 w, mul_zero]
    have hsq : ‖perpNoise w‖ ^ 2 + ‖p‖ ^ 2 = ‖w‖ ^ 2 := by
      conv_rhs => rw [show w = perpNoise w + p from (sub_add_cancel w p).symm]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    exact le_of_sq_le_sq_nn (by nlinarith [sq_nonneg ‖p‖]) (norm_nonneg w)

/-- Under `LaplaceEvent lam w` and `3 ≤ n`, `|perpNoise w i| ≤ 17 * lam * Real.log n`. -/
theorem abs_perpNoise_le_of_laplaceEvent {n : ℕ} (hn3 : 3 ≤ n) {lam : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : LaplaceEvent lam w) (i : Fin n) :
    |perpNoise w i| ≤ 17 * lam * Real.log n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog1 : 1 < Real.log n := by
    have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn3)
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp
  have hlam0 : 0 ≤ lam := by
    have := (laplaceEvent_iff.mp hw).2 i; have : 0 < 9 * Real.log n := by positivity
    nlinarith [abs_nonneg (w i)]
  have hrt : Real.sqrt ((n : ℝ) * Real.log n) / n ≤ Real.log n := by
    refine le_of_sq_le_sq_nn ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have : (n : ℝ) * Real.log n ≤ (n : ℝ) * n :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hn_pos]) hn_pos.le
    nlinarith [sq_nonneg (n : ℝ), show 1 ≤ (Real.log n) ^ 2 by nlinarith]
  have hw_sum : |∑ j : Fin n, w j| / n ≤ 8 * lam * Real.log n :=
    ((div_le_div_of_nonneg_right (laplaceEvent_iff.mp hw).1 hn_pos.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hrt (by positivity))
  have htri : |perpNoise w i| ≤ |w i| + |∑ j : Fin n, w j| / n := by
    rw [perpNoise_apply]; exact (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos hn_pos])
  linarith [(laplaceEvent_iff.mp hw).2 i, htri, hw_sum]

/-! ### 2. Explicit constants bundle `IndivUpperConsts` -/

/-- Explicit positive constants for the individual-DP $\ell_\infty$ induction, depending only on
`(F, κ₁, κ₂, c₀)`. -/
structure IndivUpperConsts (F : ℝ → ℝ) (κ₁ κ₂ c₀ : ℝ) : Type where
  /-- Strictly positive lower bound on `deriv F` over `[-3, 3]`. -/ cF : ℝ
  /-- Hessian smoothness coefficient `κ₁ ^ 2 / 4 + 4 * κ₂`. -/ Mcoef : ℝ
  /-- Contraction rate in Steps 1 and 4. -/ ρ₁ : ℝ
  /-- Contraction rate in coordinatewise MVT Step 3. -/ ρ₂ : ℝ
  /-- Induction constant `C₁` for `‖θ_⊥^t - θ*‖₂`. -/ C₁ : ℝ
  /-- Induction constant `C₃` for `‖θ^{(m), t} - θ_⊥^t‖₂`. -/ C₃ : ℝ
  /-- Induction constant `C₂` for `|θ^{(m), t}_m - θ*_m|`. -/ C₂ : ℝ
  /-- Induction constant `C₄ = C₂ + C₃` for `‖θ_⊥^t - θ*‖_∞`. -/ C₄ : ℝ
  /-- Sample-complexity threshold `c₁` for `S ≥ c₁ * max 1 lam * log n`. -/ c₁_thresh : ℝ
  /-- Positivity of `cF`. -/ cF_pos : 0 < cF
  /-- Lower bound `cF ≤ deriv F x` on `|x| ≤ 3`. -/ cF_le : ∀ x : ℝ, |x| ≤ 3 → cF ≤ deriv F x
  /-- Exact definition of `Mcoef`. -/ Mcoef_eq : Mcoef = κ₁ ^ 2 / 4 + 4 * κ₂
  /-- Exact definition of `ρ₁`. -/ ρ₁_eq : ρ₁ = (2 * κ₂ * (1 + Mcoef))⁻¹
  /-- Exact definition of `ρ₂`. -/ ρ₂_eq : ρ₂ = 4 * cF ^ 2 / (1 + Mcoef)
  /-- Positivity of `C₁`. -/ C₁_pos : 0 < C₁
  /-- Positivity of `C₃`. -/ C₃_pos : 0 < C₃
  /-- Positivity of `C₂`. -/ C₂_pos : 0 < C₂
  /-- `C₄ = C₂ + C₃`. -/ C₄_eq : C₄ = C₂ + C₃
  /-- `c₁_thresh ≥ max (c₀ ^ 2) 240`. -/ c₁_ge : max (c₀ ^ 2) 240 ≤ c₁_thresh
  /-- Small-radius condition ensuring `‖θ^{(m), t} - θ*‖_∞ ≤ 1 / 2`. -/
  half_cond : (C₃ + C₄) * (1 / Real.sqrt c₁_thresh + 1 / c₁_thresh) ≤ 1 / 2
  /-- Step 1 closure inequality for `C₁`. -/
  step1_cond : (1 - ρ₁) * C₁ + max (6 * κ₁ + c₀) 9 / Mcoef ≤ C₁
  /-- Step 4 closure inequality for `C₃`. -/
  step4_cond : (1 - ρ₁) * C₃ + 28 * (κ₁ + κ₁ ^ 2) / Mcoef ≤ C₃
  /-- Step 3 closure inequality for `C₂`. -/
  step3_cond : (1 - ρ₂) * C₂ + (Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (C₃ + 2 * C₁) + (c₀ + 17) / Mcoef) ≤ C₂

lemma IndivUpperConsts.Mcoef_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : IndivUpperConsts F κ₁ κ₂ c₀) : 0 < c.Mcoef := by
  rw [c.Mcoef_eq]; positivity [hF.κ₁_pos, hF.κ₂_pos]
lemma IndivUpperConsts.C₄_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (c : IndivUpperConsts F κ₁ κ₂ c₀) : 0 < c.C₄ := by
  rw [c.C₄_eq]; linarith [c.C₂_pos, c.C₃_pos]
lemma IndivUpperConsts.c₁_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (c : IndivUpperConsts F κ₁ κ₂ c₀) : 0 < c.c₁_thresh := by
  linarith [le_max_right (c₀ ^ 2) 240, c.c₁_ge]
private lemma indiv_ρ₁_lt_one {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : IndivUpperConsts F κ₁ κ₂ c₀) : c.ρ₁ < 1 := by
  have : 1 < κ₂ * κ₂ := (div_lt_iff₀ hF.κ₂_pos).mp
    ((hF.negLog_hess_gt_on 0 (by simp)).trans (hF.negLog_hess_lt 0))
  have hκ₂ : 1 < κ₂ := by nlinarith [hF.κ₂_pos]
  have hM := c.Mcoef_pos hF; rw [c.ρ₁_eq]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
private lemma indiv_ρ₂_lt_one {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : IndivUpperConsts F κ₁ κ₂ c₀) : c.ρ₂ < 1 := by
  have hM := c.Mcoef_pos hF
  have : 4 * c.cF ^ 2 ≤ κ₁ ^ 2 / 4 := by
    have := pow_le_pow_left₀ c.cF_pos.le ((c.cF_le 0 (by norm_num)).trans (hF.deriv_le 0)) 2
    linarith
  rw [c.ρ₂_eq, div_lt_one (by linarith), c.Mcoef_eq]; linarith [hF.κ₂_pos]

/-- Construct the explicit `IndivUpperConsts` bundle from `hF : IsRegularLink F κ₁ κ₂` and
`hc₀ : 0 < c₀`. -/
noncomputable def indivUpperConsts {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) : IndivUpperConsts F κ₁ κ₂ c₀ :=
  let hEx := exists_pos_deriv_le_on_Icc hF 3; let cF : ℝ := Classical.choose hEx
  have hcF : 0 < cF ∧ ∀ x : ℝ, |x| ≤ 3 → cF ≤ deriv F x := Classical.choose_spec hEx
  let Mcoef : ℝ := κ₁ ^ 2 / 4 + 4 * κ₂; let ρ₁ : ℝ := (2 * κ₂ * (1 + Mcoef))⁻¹
  let ρ₂ : ℝ := 4 * cF ^ 2 / (1 + Mcoef)
  have hM : 0 < Mcoef := by dsimp [Mcoef]; positivity [hF.κ₁_pos, hF.κ₂_pos]
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity [hF.κ₂_pos]
  have hρ₂ : 0 < ρ₂ := by dsimp [ρ₂]; positivity [hcF.1]
  let C₁ : ℝ := max (6 * κ₁ + c₀) 9 / (Mcoef * ρ₁)
  let C₃ : ℝ := 28 * (κ₁ + κ₁ ^ 2) / (Mcoef * ρ₁)
  let C₂ : ℝ := (Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (C₃ + 2 * C₁) + (c₀ + 17) / Mcoef) / ρ₂
  let C₄ : ℝ := C₂ + C₃; let A : ℝ := C₃ + C₄; let c₁ : ℝ := max (max (c₀ ^ 2) 240) (16 * A ^ 2)
  have hA : 0 < A := by dsimp [A, C₄, C₂, C₃, C₁]; positivity [hF.κ₁_pos]
  have hc₁ : 240 ≤ c₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hhalf : A * (1 / Real.sqrt c₁ + 1 / c₁) ≤ 1 / 2 := by
    have hrt : Real.sqrt c₁ ≤ c₁ :=
      le_of_sq_le_sq_nn (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith)
    have h4A : 4 * A ≤ Real.sqrt c₁ := Real.le_sqrt_of_sq_le (by
      have hsq : (4 * A) ^ 2 = 16 * A ^ 2 := by ring
      linarith [le_max_right (max (c₀ ^ 2) 240) (16 * A ^ 2), hsq])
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

/-! ### 3. Trajectories, rates, base events, and inductive hypothesis -/

/-- Step size `η = (γ + Mcoef * S)⁻¹` (`S = 2 m L / n`) for the perturbed GD trajectory. -/
noncomputable def indivEta (n m L : ℕ) (γ Mcoef : ℝ) : ℝ := (γ + Mcoef * (2 * (m * L : ℝ) / n))⁻¹
lemma indivEta_def (n m L : ℕ) (γ Mcoef : ℝ) :
    indivEta n m L γ Mcoef = (γ + Mcoef * (2 * (m * L : ℝ) / n))⁻¹ := by rfl
/-- Per-coordinate $\ell_\infty$ rate `r₂ = √(log n / S) + lam * log n / S`. -/
noncomputable def indivRate₂ (n m L : ℕ) (lam : ℝ) : ℝ :=
  Real.sqrt (Real.log n / (2 * (m * L : ℝ) / n)) + lam * Real.log n / (2 * (m * L : ℝ) / n)
lemma indivRate₂_def (n m L : ℕ) (lam : ℝ) : indivRate₂ n m L lam =
    Real.sqrt (Real.log n / (2 * (m * L : ℝ) / n)) + lam * Real.log n / (2 * (m * L : ℝ) / n) := by
  rfl
/-- Euclidean $\ell_2$ rate `r₁ = √n * r₂`. -/
noncomputable def indivRate₁ (n m L : ℕ) (lam : ℝ) : ℝ := Real.sqrt n * indivRate₂ n m L lam
lemma indivRate₁_def (n m L : ℕ) (lam : ℝ) :
    indivRate₁ n m L lam = Real.sqrt n * indivRate₂ n m L lam := by rfl
/-- `t`-th perturbed GD iterate on `indivNegLogLik F D` with noise `wPerp` from `θs`. -/
noncomputable def indivGDIter {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  perturbedGDIter (indivNegLogLik F D) γ η wPerp θs t
lemma indivGDIter_def {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    indivGDIter F D γ η wPerp θs t = perturbedGDIter (indivNegLogLik F D) γ η wPerp θs t := by rfl
@[simp] lemma indivGDIter_zero {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) : indivGDIter F D γ η wPerp θs 0 = θs := by
  rw [indivGDIter_def, perturbedGDIter_zero]
lemma indivGDIter_succ {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) : indivGDIter F D γ η wPerp θs (t + 1) =
    perturbedGDStep (indivNegLogLik F D) γ η wPerp (indivGDIter F D γ η wPerp θs t) := by
  rw [indivGDIter_def, perturbedGDIter_succ, indivGDIter_def]
/-- `t`-th leave-one-out perturbed GD iterate on `indivLOONegLogLik F D item θs`. -/
noncomputable def indivLOOGDIter {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (item : Fin n)
    (γ η : ℝ) (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  perturbedGDIter (indivLOONegLogLik F D item θs) γ η wPerp θs t
lemma indivLOOGDIter_def {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (item : Fin n)
    (γ η : ℝ) (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    indivLOOGDIter F D item γ η wPerp θs t =
      perturbedGDIter (indivLOONegLogLik F D item θs) γ η wPerp θs t := by rfl
@[simp] lemma indivLOOGDIter_zero {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (item : Fin n)
    (γ η : ℝ) (wPerp θs : EuclideanSpace ℝ (Fin n)) :
    indivLOOGDIter F D item γ η wPerp θs 0 = θs := by rw [indivLOOGDIter_def, perturbedGDIter_zero]
lemma indivLOOGDIter_succ {n m L : ℕ} (F : ℝ → ℝ) (D : IndivDataset n m L) (item : Fin n)
    (γ η : ℝ) (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    indivLOOGDIter F D item γ η wPerp θs (t + 1) = perturbedGDStep (indivLOONegLogLik F D item θs)
      γ η wPerp (indivLOOGDIter F D item γ η wPerp θs t) := by
  rw [indivLOOGDIter_def, perturbedGDIter_succ, indivLOOGDIter_def]

/-- Combined high-probability base regularity events for the individual-DP upper bound. -/
def IndivBaseEvents {n m L : ℕ} (F : ℝ → ℝ) (κ₁ lam : ℝ) (θs : EuclideanSpace ℝ (Fin n))
    (D : IndivDataset n m L) (w : EuclideanSpace ℝ (Fin n)) : Prop :=
  IndivPairRegEvent n m L F θs D ∧ IndivDegreeEvent D ∧ IndivHessianEvent D ∧
    IndivGradEvent F κ₁ θs D ∧ LaplaceEvent lam w
@[simp] lemma indivBaseEvents_iff {n m L : ℕ} {F : ℝ → ℝ} {κ₁ lam : ℝ}
    {θs : EuclideanSpace ℝ (Fin n)} {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)} :
    IndivBaseEvents F κ₁ lam θs D w ↔ IndivPairRegEvent n m L F θs D ∧ IndivDegreeEvent D ∧
      IndivHessianEvent D ∧ IndivGradEvent F κ₁ θs D ∧ LaplaceEvent lam w := Iff.rfl
/-- Four-part induction hypothesis at iteration `t` for `indivGDIter` and `indivLOOGDIter`. -/
def IndivIndHyp {n m L : ℕ} (F : ℝ → ℝ) (γ Mcoef lam : ℝ) (D : IndivDataset n m L)
    (θs wPerp : EuclideanSpace ℝ (Fin n)) (C₁ C₂ C₃ C₄ : ℝ) (t : ℕ) : Prop :=
  let η := indivEta n m L γ Mcoef; let r₂ := indivRate₂ n m L lam; let r₁ := indivRate₁ n m L lam
  ‖indivGDIter F D γ η wPerp θs t - θs‖ ≤ C₁ * r₁ ∧
    ‖WithLp.ofLp (indivGDIter F D γ η wPerp θs t - θs)‖ ≤ C₄ * r₂ ∧
    (∀ item : Fin n, |indivLOOGDIter F D item γ η wPerp θs t item - θs item| ≤ C₂ * r₂) ∧
    ∀ item : Fin n, ‖indivLOOGDIter F D item γ η wPerp θs t -
      indivGDIter F D γ η wPerp θs t‖ ≤ C₃ * r₂
@[simp] lemma indivIndHyp_iff {n m L : ℕ} {F : ℝ → ℝ} {γ Mcoef lam : ℝ}
    {D : IndivDataset n m L} {θs wPerp : EuclideanSpace ℝ (Fin n)} {C₁ C₂ C₃ C₄ : ℝ} {t : ℕ} :
    IndivIndHyp F γ Mcoef lam D θs wPerp C₁ C₂ C₃ C₄ t ↔
      ‖indivGDIter F D γ (indivEta n m L γ Mcoef) wPerp θs t - θs‖ ≤ C₁ * indivRate₁ n m L lam ∧
        ‖WithLp.ofLp (indivGDIter F D γ (indivEta n m L γ Mcoef) wPerp θs t - θs)‖ ≤
          C₄ * indivRate₂ n m L lam ∧
        (∀ item : Fin n, |indivLOOGDIter F D item γ (indivEta n m L γ Mcoef) wPerp θs t item -
          θs item| ≤ C₂ * indivRate₂ n m L lam) ∧
        ∀ item : Fin n, ‖indivLOOGDIter F D item γ (indivEta n m L γ Mcoef) wPerp θs t -
          indivGDIter F D γ (indivEta n m L γ Mcoef) wPerp θs t‖ ≤ C₃ * indivRate₂ n m L lam :=
  Iff.rfl
/-- Per-step `item`-coordinate LOO gradient-difference event at step `t`. -/
abbrev IndivStepGradDiffEvent {n m L : ℕ} (F : ℝ → ℝ) (κ₁ γ Mcoef : ℝ)
    (θs : EuclideanSpace ℝ (Fin n)) (D : IndivDataset n m L) (w : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : Prop :=
  ∀ item : Fin n,
    let v := indivLOOGDIter F D item γ (indivEta n m L γ Mcoef) (perpNoise w) θs t
    |gradient (indivNegLogLik F D) v item - gradient (indivLOONegLogLik F D item θs) v item| ≤
      (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) *
        Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)

/-- Under `perpNoise w`, the full GD iterates have zero coordinate sum for all `t`. -/
theorem sum_indivGDIter_eq_zero {n m L : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hηγ : η * γ ≤ 1) (w : EuclideanSpace ℝ (Fin n)) {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : ∑ i : Fin n, θs i = 0) (t : ℕ) :
    ∑ i : Fin n, indivGDIter F D γ η (perpNoise w) θs t i = 0 := by
  have h := abs_sum_perturbedGDIter_le (sum_gradient_indivNegLogLik_eq_zero hF D)
    hγ hη0 hηγ hθs t (w := perpNoise w)
  rw [sum_perpNoise_eq_zero hn w, abs_zero, zero_div] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- Under `perpNoise w`, the LOO GD iterates have zero coordinate sum for all `t`. -/
theorem sum_indivLOOGDIter_eq_zero {n m L : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (D : IndivDataset n m L) (item : Fin n) {γ η : ℝ} (hγ : 0 < γ)
    (hη0 : 0 ≤ η) (hηγ : η * γ ≤ 1) (w : EuclideanSpace ℝ (Fin n)) {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : ∑ i : Fin n, θs i = 0) (t : ℕ) :
    ∑ i : Fin n, indivLOOGDIter F D item γ η (perpNoise w) θs t i = 0 := by
  have h := abs_sum_indivLOOGDIter_le hF D item hγ hη0 hηγ (perpNoise w) hθs t
  rw [sum_perpNoise_eq_zero hn w, abs_zero, zero_div] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

private lemma indivRate₂_nonneg {n m L : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ indivRate₂ n m L lam := by
  have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn); rw [indivRate₂_def]; positivity
private lemma indivRate₂_le_of_hS {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (consts : IndivUpperConsts F κ₁ κ₂ c₀) (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n) :
    indivRate₂ n m L lam ≤ 1 / Real.sqrt consts.c₁_thresh + 1 / consts.c₁_thresh := by
  set S : ℝ := 2 * (m * L : ℝ) / n; have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc₁ := consts.c₁_pos
  have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left 1 lam) hc₁.le) hlog.le).trans_eq' (by ring)).trans hS
  have hS2 : consts.c₁_thresh * lam * Real.log n ≤ S := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right 1 lam) hc₁.le) hlog.le).trans hS
  have hr1 : Real.log n / S ≤ 1 / consts.c₁_thresh := (div_le_div_iff₀ hS_pos hc₁).mpr (by linarith)
  have hr2 : lam * Real.log n / S ≤ 1 / consts.c₁_thresh :=
    (div_le_div_iff₀ hS_pos hc₁).mpr (by linarith)
  rw [indivRate₂_def]; exact add_le_add
    ((Real.sqrt_le_sqrt hr1).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])) hr2

/-- Under `IndivIndHyp` and the sample-size condition, `‖θ_⊥^t - θ*‖_∞ ≤ 1 / 2`. -/
theorem norm_ofLp_indivGDIter_sub_le_half {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam γ : ℝ}
    (consts : IndivUpperConsts F κ₁ κ₂ c₀) (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hlam : 0 < lam) (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {D : IndivDataset n m L} {θs wPerp : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hind : IndivIndHyp F γ consts.Mcoef lam D θs wPerp
      consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) :
    ‖WithLp.ofLp (indivGDIter F D γ (indivEta n m L γ consts.Mcoef) wPerp θs t - θs)‖ ≤ 1 / 2 :=
  (indivIndHyp_iff.mp hind).2.1.trans ((mul_le_mul (by linarith [consts.C₃_pos])
    (indivRate₂_le_of_hS consts hn3 hm hL hS) (indivRate₂_nonneg (by omega) hlam.le)
    (by linarith [consts.C₃_pos, consts.C₄_pos])).trans consts.half_cond)

/-- Under `IndivIndHyp` and the sample-size condition, `‖θ^{(item), t} - θ*‖_∞ ≤ 1 / 2`. -/
theorem norm_ofLp_indivLOOGDIter_sub_le_half {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam γ : ℝ}
    (consts : IndivUpperConsts F κ₁ κ₂ c₀) (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hlam : 0 < lam) (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {D : IndivDataset n m L} {θs wPerp : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hind : IndivIndHyp F γ consts.Mcoef lam D θs wPerp
      consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) (item : Fin n) :
    ‖WithLp.ofLp (indivLOOGDIter F D item γ (indivEta n m L γ consts.Mcoef) wPerp θs t - θs)‖ ≤
      1 / 2 := by
  set η := indivEta n m L γ consts.Mcoef
  have htri : ‖WithLp.ofLp (indivLOOGDIter F D item γ η wPerp θs t - θs)‖ ≤
      ‖WithLp.ofLp (indivLOOGDIter F D item γ η wPerp θs t - indivGDIter F D γ η wPerp θs t)‖ +
        ‖WithLp.ofLp (indivGDIter F D γ η wPerp θs t - θs)‖ := by
    simpa only [← WithLp.ofLp_add, sub_add_sub_cancel] using norm_add_le
      (WithLp.ofLp (indivLOOGDIter F D item γ η wPerp θs t - indivGDIter F D γ η wPerp θs t))
      (WithLp.ofLp (indivGDIter F D γ η wPerp θs t - θs))
  have h3 : ‖WithLp.ofLp (indivLOOGDIter F D item γ η wPerp θs t -
      indivGDIter F D γ η wPerp θs t)‖ ≤ consts.C₃ * indivRate₂ n m L lam :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg consts.C₃_pos.le
      (indivRate₂_nonneg (by omega) hlam.le))).mpr fun i ↦
        (Real.norm_eq_abs _).symm ▸
          (abs_apply_le_norm _ i).trans ((indivIndHyp_iff.mp hind).2.2.2 item)
  have hle := (mul_le_mul_of_nonneg_left (indivRate₂_le_of_hS consts hn3 hm hL hS)
    (by linarith [consts.C₃_pos, consts.C₄_pos])).trans consts.half_cond
  linarith [(indivIndHyp_iff.mp hind).2.1]

private lemma eta_bounds {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n) :
    let S := 2 * (m * L : ℝ) / n; let γ := c₀ * Real.sqrt (S * Real.log n)
    let η := indivEta n m L γ consts.Mcoef
    0 < S ∧ 0 < γ ∧ 0 < η ∧ η * (γ + consts.Mcoef * S) = 1 ∧ η * γ ≤ 1 ∧
      η ≤ (consts.Mcoef * S)⁻¹ ∧ ((1 + consts.Mcoef) * S)⁻¹ ≤ η ∧
      1 - η * (S / (2 * κ₂)) ≤ 1 - consts.ρ₁ := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef; have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog))
  have hc₀_le : c₀ ^ 2 ≤ consts.c₁_thresh := (le_max_left _ _).trans consts.c₁_ge
  have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left 1 lam) consts.c₁_pos.le) hlog.le).trans_eq'
    (by ring)).trans hS
  have hγ_le : γ ≤ S := le_of_sq_le_sq_nn
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [mul_pos hS_pos hlog]) hS_pos.le
  have hM := consts.Mcoef_pos hF; have hden : 0 < γ + consts.Mcoef * S := by positivity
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

private lemma seg_gdStep_contraction {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) {D : IndivDataset n m L}
    (hdeg : IndivDegreeEvent D) (hhess : IndivHessianEvent D)
    {a b : EuclideanSpace ℝ (Fin n)} (ha : ‖WithLp.ofLp (a - θs)‖ ≤ 1 / 2)
    (hb : ‖WithLp.ofLp (b - θs)‖ ≤ 1 / 2) (hsuma : ∑ i, a i = 0) (hsumb : ∑ i, b i = 0) :
    let S := 2 * (m * L : ℝ) / n; let γ := c₀ * Real.sqrt (S * Real.log n)
    let η := indivEta n m L γ consts.Mcoef
    ‖(a - η • (gradient (indivNegLogLik F D) a + γ • a)) -
      (b - η • (gradient (indivNegLogLik F D) b + γ • b))‖ ≤ (1 - consts.ρ₁) * ‖a - b‖ := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef
  obtain ⟨hS_pos, hγ_pos, hη_pos, hη_mul, _, _, _, hcontr⟩ := eta_bounds hF hc₀ consts hn3 hm hL hS
  have hS_eq : S = 2 * (m : ℝ) * (L : ℝ) / n := by dsimp [S]; ring
  have hμM : S / (2 * κ₂) ≤ consts.Mcoef * S := by
    have : 1 < κ₂ * κ₂ := (div_lt_iff₀ hF.κ₂_pos).mp
      ((hF.negLog_hess_gt_on 0 (by simp)).trans (hF.negLog_hess_lt 0))
    have h1 : (2 * κ₂)⁻¹ ≤ 4 * κ₂ := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith [hF.κ₂_pos])]; nlinarith [hF.κ₂_pos]
    rw [div_eq_mul_inv, mul_comm S]; refine mul_le_mul_of_nonneg_right ?_ hS_pos.le
    rw [consts.Mcoef_eq]; linarith [h1, sq_nonneg κ₁]
  have hgd := norm_gdStep_sub_le_of_hessian_bounds (contDiff_indivNegLogLik hF D)
    (by positivity [hF.κ₂_pos]) hμM hη_pos hη_mul.le a b (fun τ hτ u hu ↦ by
      have hz : ‖WithLp.ofLp ((b + τ • (a - b)) - θs)‖ ≤ 1 := by
        rw [show (b + τ • (a - b)) - θs = (1 - τ) • (b - θs) + τ • (a - θs) by module,
          WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg hτ.1]; nlinarith [ha, hb, hτ.1, hτ.2]
      rw [hS_eq]; exact indivNegLogLik_hessian_lower_of_indivHessianEvent hF hθs hhess hz hu)
    (fun τ _ u ↦ (indivNegLogLik_hessian_upper_of_indivDegreeEvent hF hdeg (by omega)
      (b + τ • (a - b)) u).trans <| by
      rw [← hS_eq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by rw [consts.Mcoef_eq]; linarith [sq_nonneg κ₁, hF.κ₂_pos]) hS_pos.le) (sq_nonneg _))
    (sum_gradient_indivNegLogLik_eq_zero hF D)
  rw [show ∑ i : Fin n, (a i - b i) = 0 by simp [Finset.sum_sub_distrib, hsuma, hsumb]] at hgd
  simp only [abs_zero, mul_zero, zero_div, add_zero] at hgd
  exact hgd.trans (mul_le_mul_of_nonneg_right (by linarith only [hcontr, mul_pos hη_pos hγ_pos])
    (norm_nonneg _))

/-! ### 4. Deterministic induction base and single-step bounds -/

/-- Base case `t = 0` of the induction hypothesis `IndivIndHyp`. -/
theorem indivIndHyp_zero {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (consts : IndivUpperConsts F κ₁ κ₂ c₀) (hn : 1 ≤ n) (hlam : 0 ≤ lam)
    (γ : ℝ) (D : IndivDataset n m L) (θs wPerp : EuclideanSpace ℝ (Fin n)) :
    IndivIndHyp F γ consts.Mcoef lam D θs wPerp consts.C₁ consts.C₂ consts.C₃ consts.C₄ 0 := by
  have hr₂ := indivRate₂_nonneg (m := m) (L := L) hn hlam
  have hr₁ : 0 ≤ indivRate₁ n m L lam := mul_nonneg (Real.sqrt_nonneg _) hr₂
  simp only [indivIndHyp_iff, indivGDIter_zero, indivLOOGDIter_zero, sub_self, norm_zero,
    WithLp.ofLp_zero, abs_zero]
  exact ⟨mul_nonneg consts.C₁_pos.le hr₁, mul_nonneg consts.C₄_pos.le hr₂,
    fun _ ↦ mul_nonneg consts.C₂_pos.le hr₂, fun _ ↦ mul_nonneg consts.C₃_pos.le hr₂⟩

/-- **Step 1**: Euclidean $\ell_2$ bound `‖θ_⊥^{t+1} - θ*‖ ≤ C₁ * r₁`. -/
theorem indiv_step1 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : IndivBaseEvents F κ₁ lam θs D w) {t : ℕ}
    (hind : IndivIndHyp F (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
      consts.Mcoef lam D θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t) :
    ‖indivGDIter F D (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
        (indivEta n m L (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) consts.Mcoef)
        (perpNoise w) θs (t + 1) - θs‖ ≤ consts.C₁ * indivRate₁ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef; set θt := indivGDIter F D γ η (perpNoise w) θs t
  obtain ⟨hS_pos, hγ_pos, hη_pos, _, hηγ, hη_le, _, _⟩ := eta_bounds hF hc₀ consts hn3 hm hL hS
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₁ : 0 ≤ indivRate₁ n m L lam :=
    mul_nonneg (Real.sqrt_nonneg _) (indivRate₂_nonneg (by omega) hlam.le)
  have hgd := seg_gdStep_contraction hF hc₀ consts hn3 hm hL hS hθs hbase.2.1 hbase.2.2.1
    (norm_ofLp_indivGDIter_sub_le_half consts hn3 hm hL hlam hS hind) (by simp)
    (sum_indivGDIter_eq_zero (by omega) hF D hγ_pos hη_pos.le hηγ w
      (mem_paramBall_iff.mp hθs).2 t) (mem_paramBall_iff.mp hθs).2
  have h1 : (1 - consts.ρ₁) * ‖θt - θs‖ ≤ (1 - consts.ρ₁) * (consts.C₁ * indivRate₁ n m L lam) :=
    mul_le_mul_of_nonneg_left (indivIndHyp_iff.mp hind).1 (by linarith [indiv_ρ₁_lt_one hF consts])
  have hgrad_bd : ‖gradient (indivNegLogLik F D) θs‖ ≤ 6 * κ₁ * √n * √(S * Real.log n) := by
    have hg := indivGradEvent_iff.mp hbase.2.2.2.1
    have h33 : Real.sqrt 33 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show 2 * (m : ℝ) * L * Real.log n = (n : ℝ) * (S * Real.log n) by
        dsimp [S]; field_simp [(by positivity : (n : ℝ) ≠ 0)],
      Real.sqrt_mul (Nat.cast_nonneg n)] at hg
    exact (hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h33 hF.κ₁_pos.le)
      (by positivity))).trans_eq (by ring)
  have hθs_bd : ‖θs‖ ≤ Real.sqrt n := le_of_sq_le_sq_nn (by
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ (sq_abs _).symm.le.trans
      ((pow_le_pow_left₀ (abs_nonneg _) ((mem_paramBall_iff.mp hθs).1 i) 2).trans_eq
        (one_pow 2))).trans_eq (by simp)) (Real.sqrt_nonneg _)
  have hw_bd : ‖perpNoise w‖ ≤ 9 * Real.sqrt n * lam * Real.log n :=
    (norm_perpNoise_le w).trans ((norm_le_sqrt_mul_ofLp w).trans ((mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ (Real.norm_eq_abs _).symm ▸
        (laplaceEvent_iff.mp hbase.2.2.2.2).2 i) (Real.sqrt_nonneg _)).trans_eq (by ring)))
  set K := max (6 * κ₁ + c₀) 9
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 9).trans (le_max_right _ _)
  have htri : ‖gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w‖ ≤
      (K * √n) * √(S * Real.log n) + (K * √n) * (lam * Real.log n) := by
    have hn := (norm_add_le (gradient (indivNegLogLik F D) θs + γ • θs) (perpNoise w)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos] at hn
    have p1 : (6 * κ₁ + c₀) * √n * √(S * Real.log n) ≤ (K * √n) * √(S * Real.log n) := by
      have := le_max_left (6 * κ₁ + c₀) 9; gcongr
    have p2 : 9 * √n * lam * Real.log n ≤ (K * √n) * (lam * Real.log n) := by
      rw [show 9 * √n * lam * Real.log n = (9 * √n) * (lam * Real.log n) by ring]
      have := le_max_right (6 * κ₁ + c₀) 9; gcongr
    linarith only [hn, hgrad_bd, hw_bd, mul_le_mul_of_nonneg_left hθs_bd hγ_pos.le, p1, p2]
  have hterm2 : η * ‖gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w‖ ≤
      (K / consts.Mcoef) * indivRate₁ n m L lam := by
    refine ((mul_le_mul_of_nonneg_left htri hη_pos.le).trans_eq (mul_add _ _ _)).trans ?_
    refine (add_le_add (eta_mul_sqrt_le hS_pos (mul_nonneg hK0 (Real.sqrt_nonneg n)) hη_le)
      (eta_mul_le_div (mul_nonneg hK0 (Real.sqrt_nonneg n)) (mul_nonneg hlam.le hlog_nn)
        hη_le)).trans_eq ?_
    rw [indivRate₁_def, indivRate₂_def]; ring
  have hfinal : ‖indivGDIter F D γ η (perpNoise w) θs (t + 1) - θs‖ ≤
      ‖(θt - η • (gradient (indivNegLogLik F D) θt + γ • θt)) -
        (θs - η • (gradient (indivNegLogLik F D) θs + γ • θs))‖ +
      η * ‖gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w‖ := by
    rw [indivGDIter_succ, perturbedGDStep_def, show (θt - η • (gradient (indivNegLogLik F D) θt +
      γ • θt + perpNoise w)) - θs = ((θt - η • (gradient (indivNegLogLik F D) θt + γ • θt)) -
      (θs - η • (gradient (indivNegLogLik F D) θs + γ • θs))) -
      η • (gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w) by module]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos])
  linarith only [hfinal, hgd, h1, hterm2, mul_le_mul_of_nonneg_right consts.step1_cond hr₁]

/-- **Step 4**: Leave-one-out $\ell_2$ stability `‖θ^{(item), t+1} - θ_⊥^{t+1}‖ ≤ C₃ * r₂`. -/
theorem indiv_step4 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : IndivBaseEvents F κ₁ lam θs D w) {t : ℕ}
    (hind : IndivIndHyp F (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
      consts.Mcoef lam D θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t)
    (hgradDiff : IndivStepGradDiffEvent F κ₁
      (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) consts.Mcoef θs D w t)
    (item : Fin n) :
    ‖indivLOOGDIter F D item (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
        (indivEta n m L (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) consts.Mcoef)
        (perpNoise w) θs (t + 1) -
      indivGDIter F D (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
        (indivEta n m L (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) consts.Mcoef)
        (perpNoise w) θs (t + 1)‖ ≤ consts.C₃ * indivRate₂ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η := indivEta n m L γ consts.Mcoef; set θt := indivGDIter F D γ η (perpNoise w) θs t
  set v := indivLOOGDIter F D item γ η (perpNoise w) θs t
  obtain ⟨hS_pos, hγ_pos, hη_pos, _, hηγ, hη_le, _, _⟩ := eta_bounds hF hc₀ consts hn3 hm hL hS
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₂ : 0 ≤ indivRate₂ n m L lam := indivRate₂_nonneg (by omega) hlam.le
  have hv_half := norm_ofLp_indivLOOGDIter_sub_le_half consts hn3 hm hL hlam hS hind item
  have hgd := seg_gdStep_contraction hF hc₀ consts hn3 hm hL hS hθs hbase.2.1 hbase.2.2.1
    hv_half (norm_ofLp_indivGDIter_sub_le_half consts hn3 hm hL hlam hS hind)
    (sum_indivLOOGDIter_eq_zero (by omega) hF D item hγ_pos hη_pos.le hηγ w
      (mem_paramBall_iff.mp hθs).2 t)
    (sum_indivGDIter_eq_zero (by omega) hF D hγ_pos hη_pos.le hηγ w
      (mem_paramBall_iff.mp hθs).2 t)
  have h1 : (1 - consts.ρ₁) * ‖v - θt‖ ≤ (1 - consts.ρ₁) * (consts.C₃ * indivRate₂ n m L lam) :=
    mul_le_mul_of_nonneg_left ((indivIndHyp_iff.mp hind).2.2.2 item)
      (by linarith [indiv_ρ₁_lt_one hF consts])
  set Δ := gradient (indivNegLogLik F D) v - gradient (indivLOONegLogLik F D item θs) v
  have hl2_off : ∑ j ∈ Finset.univ.erase item, Δ j ^ 2 ≤
      600 * (κ₁ ^ 2 + κ₁ ^ 4) * (S * Real.log n) := by
    have hv1 : 1 + ‖WithLp.ofLp (v - θs)‖ ^ 2 ≤ 2 := by
      nlinarith [norm_nonneg (WithLp.ofLp (v - θs)), hv_half]
    have hl := (indivPairLOOL2Event_iff F κ₁ θs D).mp
      (indivPairLOOL2Event_of_indivPairRegEvent hn3 hF hbase.1) item v
    rw [mul_assoc _ S (Real.log n)] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg κ₁, sq_nonneg (κ₁ ^ 2)]) (mul_nonneg hS_pos.le hlog_nn))
  have hcoord_sq : Δ item ^ 2 ≤ 162 * (κ₁ ^ 2 + κ₁ ^ 4) * (S * Real.log n) := by
    have hlin : (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) * Real.sqrt (S * Real.log n) ≤
        (9 * κ₁ + 6 * κ₁ ^ 2) * Real.sqrt (S * Real.log n) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ₁, hv_half]) (Real.sqrt_nonneg _)
    have hsq := (sq_abs (Δ item)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) ((hgradDiff item).trans hlin) 2)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (9 * κ₁ - 6 * κ₁ ^ 2), sq_nonneg κ₁, sq_nonneg (κ₁ ^ 2)])
      (mul_nonneg hS_pos.le hlog_nn))
  have hΔ_norm : ‖Δ‖ ≤ 28 * (κ₁ + κ₁ ^ 2) * Real.sqrt (S * Real.log n) := by
    refine le_of_sq_le_sq_nn ?_ (by positivity [hF.κ₁_pos])
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ item),
      mul_pow, Real.sq_sqrt (by positivity)]
    have hκ : 762 * (κ₁ ^ 2 + κ₁ ^ 4) ≤ (28 * (κ₁ + κ₁ ^ 2)) ^ 2 := by
      have : 0 ≤ κ₁ ^ 3 := pow_nonneg hF.κ₁_pos.le 3; nlinarith [sq_nonneg κ₁, sq_nonneg (κ₁ ^ 2)]
    linarith [mul_le_mul_of_nonneg_right hκ (mul_nonneg hS_pos.le hlog_nn)]
  have hsqrt : Real.sqrt (Real.log n / S) ≤ indivRate₂ n m L lam := by
    rw [indivRate₂_def]; exact le_add_of_nonneg_right (by positivity)
  have hterm2 : η * ‖Δ‖ ≤ (28 * (κ₁ + κ₁ ^ 2) / consts.Mcoef) * indivRate₂ n m L lam :=
    ((mul_le_mul_of_nonneg_left hΔ_norm hη_pos.le).trans (eta_mul_sqrt_le hS_pos
      (by positivity [hF.κ₁_pos]) hη_le)).trans (mul_le_mul_of_nonneg_left hsqrt
      (by positivity [hF.κ₁_pos, consts.Mcoef_pos hF]))
  have hfinal : ‖indivLOOGDIter F D item γ η (perpNoise w) θs (t + 1) -
      indivGDIter F D γ η (perpNoise w) θs (t + 1)‖ ≤
      ‖(v - η • (gradient (indivNegLogLik F D) v + γ • v)) -
        (θt - η • (gradient (indivNegLogLik F D) θt + γ • θt))‖ + η * ‖Δ‖ := by
    rw [indivLOOGDIter_succ, indivGDIter_succ, perturbedGDStep_def, perturbedGDStep_def,
      show (v - η • (gradient (indivLOONegLogLik F D item θs) v + γ • v + perpNoise w)) -
        (θt - η • (gradient (indivNegLogLik F D) θt + γ • θt + perpNoise w)) =
        ((v - η • (gradient (indivNegLogLik F D) v + γ • v)) -
          (θt - η • (gradient (indivNegLogLik F D) θt + γ • θt))) + η • Δ by dsimp [Δ]; module]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos])
  linarith only [hfinal, hgd, h1, hterm2, mul_le_mul_of_nonneg_right consts.step4_cond hr₂]

/-- **Step 3**: Coordinatewise MVT bound `|θ^{(item), t+1} item - θ*_item| ≤ C₂ * r₂`. -/
theorem indiv_step3 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : IndivBaseEvents F κ₁ lam θs D w) {t : ℕ}
    (hind : IndivIndHyp F (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
      consts.Mcoef lam D θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t)
    (item : Fin n) :
    |indivLOOGDIter F D item (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
        (indivEta n m L (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) consts.Mcoef)
        (perpNoise w) θs (t + 1) item - θs item| ≤ consts.C₂ * indivRate₂ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η := indivEta n m L γ consts.Mcoef; set θt := indivGDIter F D γ η (perpNoise w) θs t
  set v := indivLOOGDIter F D item γ η (perpNoise w) θs t
  obtain ⟨hS_pos, hγ_pos, hη_pos, hη_mul, _, hη_le, hη_ge, _⟩ :=
    eta_bounds hF hc₀ consts hn3 hm hL hS
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₂ : 0 ≤ indivRate₂ n m L lam := indivRate₂_nonneg (by omega) hlam.le
  have hM := consts.Mcoef_pos hF
  have hv_pt (k : Fin n) : |v k - θs k| ≤ 1 / 2 :=
    (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      norm_le_pi_norm (WithLp.ofLp (v - θs)) k : |v k - θs k| ≤ ‖WithLp.ofLp (v - θs)‖).trans
      (norm_ofLp_indivLOOGDIter_sub_le_half consts hn3 hm hL hlam hS hind item)
  have hmvt (j : Fin n) : ∃ bj : ℝ, min (v item - v j) (θs item - θs j) ≤ bj ∧
      bj ≤ max (v item - v j) (θs item - θs j) ∧ F (v item - v j) - F (θs item - θs j) =
        deriv F bj * ((v item - θs item) - (v j - θs j)) := by
    obtain ⟨c, hc1, hc2, hs⟩ := exists_deriv_eq_sub
      (hF.contDiff.differentiable (by norm_num)) (v item - v j) (θs item - θs j)
    exact ⟨c, hc1, hc2, hs.trans (by ring)⟩
  choose b hb1 hb2 hFdiff using hmvt
  let sc (j : Fin n) := deriv F (v item - v j) / (F (v item - v j) * (1 - F (v item - v j)))
  let wt (j : Fin n) := deriv F (b j) * sc j
  have hsc_pos (j) : 0 < sc j := div_pos (deriv_pos_of_regularLink hF _)
    (mul_pos (hF.range_open _).1 (sub_pos.mpr (hF.range_open _).2))
  have hwt_nn (j) : 0 ≤ wt j := mul_nonneg (hF.deriv_nonneg _) (hsc_pos j).le
  have hwt_le (j) : wt j ≤ κ₁ ^ 2 / 4 := (mul_le_mul (hF.deriv_le _) (hF.score_lt _).le
    (hsc_pos j).le (by linarith [hF.κ₁_pos])).trans_eq (by ring)
  have hθ_ij (j) : |θs item - θs j| ≤ 2 := (abs_sub _ _).trans
    (by linarith [(mem_paramBall_iff.mp hθs).1 item, (mem_paramBall_iff.mp hθs).1 j])
  have hbd_v (j) : |v item - v j| ≤ 3 := by
    have h1 := abs_add_le ((v item - θs item) - (v j - θs j)) (θs item - θs j)
    have h2 := abs_sub (v item - θs item) (v j - θs j)
    rw [show (v item - θs item) - (v j - θs j) + (θs item - θs j) = v item - v j by ring] at h1
    linarith [hv_pt item, hv_pt j, hθ_ij j]
  have hbd_b (j) : |b j| ≤ 3 := abs_le.mpr
    ⟨(le_min (neg_le_of_abs_le (hbd_v j)) (neg_le_of_abs_le ((hθ_ij j).trans (by norm_num)))).trans
      (hb1 j), (hb2 j).trans (max_le (le_of_abs_le (hbd_v j))
      (le_of_abs_le ((hθ_ij j).trans (by norm_num))))⟩
  have hwt_ge (j) : 4 * consts.cF ^ 2 ≤ wt j := by
    have hq : F (v item - v j) * (1 - F (v item - v j)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (F (v item - v j) - 1 / 2)]
    have hsc : 4 * consts.cF ≤ sc j := (le_div_iff₀ (mul_pos (hF.range_open _).1
      (sub_pos.mpr (hF.range_open _).2))).mpr (by nlinarith only [hq, consts.cF_le _ (hbd_v j),
        consts.cF_pos])
    change 4 * consts.cF ^ 2 ≤ deriv F (b j) * sc j
    nlinarith only [consts.cF_le _ (hbd_b j), hsc, consts.cF_pos]
  have hgrad_eq : gradient (indivLOONegLogLik F D item θs) v item = (S / ((n : ℝ) - 1)) *
      ∑ j ∈ Finset.univ.erase item, wt j * ((v item - θs item) - (v j - θs j)) := by
    rw [gradient_indivLOONegLogLik_item (by omega) hF D item θs v]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp [wt, sc]; rw [hFdiff j]; ring)
  set coeff := 1 - η * γ - η * (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j
  have hcard : ((Finset.univ.erase item).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ item), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hdecomp : indivLOOGDIter F D item γ η (perpNoise w) θs (t + 1) item - θs item =
      coeff * (v item - θs item) +
        η * (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j) -
        η * γ * θs item - η * perpNoise w item := by
    have hv_eq : indivLOOGDIter F D item γ η (perpNoise w) θs t = v := rfl
    rw [indivLOOGDIter_succ, perturbedGDStep_def, hv_eq]; simp only [PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hgrad_eq, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]; dsimp [coeff]; ring
  have hcoeff_nn : 0 ≤ coeff := by
    have hs : (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j ≤ (κ₁ ^ 2 / 4) * S :=
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ hwt_le j).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard])) (div_nonneg hS_pos.le hn1.le)).trans_eq
        (by dsimp [S]; field_simp [hn1.ne', hn_pos.ne'])
    have h2 : 1 - η * (γ + (κ₁ ^ 2 / 4) * S) = η * (4 * κ₂ * S) := by
      calc 1 - η * (γ + (κ₁ ^ 2 / 4) * S) = η * (γ + consts.Mcoef * S) -
          η * (γ + (κ₁ ^ 2 / 4) * S) := by rw [hη_mul]
        _ = η * (4 * κ₂ * S) := by rw [consts.Mcoef_eq]; ring
    have h3 := mul_le_mul_of_nonneg_left hs hη_pos.le
    have h4 : 0 ≤ η * (4 * κ₂ * S) := mul_nonneg hη_pos.le (by positivity [hF.κ₂_pos])
    dsimp [coeff]; linarith only [h2, h3, h4]
  have hcoeff_le : coeff ≤ 1 - consts.ρ₂ := by
    have hsum_ge : ((n : ℝ) - 1) * (4 * consts.cF ^ 2) ≤ ∑ j ∈ Finset.univ.erase item, wt j := by
      have h := Finset.sum_le_sum (s := Finset.univ.erase item) fun j _ ↦ hwt_ge j
      rwa [Finset.sum_const, nsmul_eq_mul, hcard] at h
    have hs : 4 * consts.cF ^ 2 * S ≤
        (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j :=
      (mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hS_pos.le hn1.le)).trans_eq'
        (by dsimp [S]; field_simp [hn1.ne', hn_pos.ne'])
    have hρ₂ : consts.ρ₂ ≤ η * (4 * consts.cF ^ 2 * S) := by
      have h := mul_le_mul_of_nonneg_right hη_ge
        (by positivity [consts.cF_pos] : 0 ≤ 4 * consts.cF ^ 2 * S)
      rw [consts.ρ₂_eq]; refine h.trans_eq' ?_; dsimp [S]
      field_simp [hn_pos.ne', (by positivity : (m : ℝ) * L ≠ 0),
        (show 1 + consts.Mcoef ≠ 0 by linarith)]
    have h3 := mul_le_mul_of_nonneg_left hs hη_pos.le
    dsimp [coeff]; linarith only [h3, hρ₂, mul_pos hη_pos hγ_pos]
  have hterm1 : |coeff * (v item - θs item)| ≤
      (1 - consts.ρ₂) * (consts.C₂ * indivRate₂ n m L lam) := by
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    exact (mul_le_mul hcoeff_le ((indivIndHyp_iff.mp hind).2.2.1 item) (abs_nonneg _)
      (by linarith [indiv_ρ₂_lt_one hF consts])).trans_eq (by ring)
  have hcs_sum : ∑ j ∈ Finset.univ.erase item, |v j - θs j| ≤ √((n : ℝ) - 1) * ‖v - θs‖ := by
    refine le_of_sq_le_sq_nn ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase item)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j - θs j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [hcard] at hcs; rw [mul_pow, Real.sq_sqrt hn1.le, EuclideanSpace.real_norm_sq_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _) hn1.le)
  have hterm2 : η * (S / ((n : ℝ) - 1)) * |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| ≤
      consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by
    have habs : |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| ≤
        (κ₁ ^ 2 / 4) * (√((n : ℝ) - 1) * ‖v - θs‖) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hwt_nn j)]
        exact mul_le_mul_of_nonneg_right (hwt_le j) (abs_nonneg _)).trans
        ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hcs_sum (by positivity))))
    have htri : ‖v - θs‖ ≤ (consts.C₃ + consts.C₁ * √n) * indivRate₂ n m L lam := by
      have h1 := (indivIndHyp_iff.mp hind).1; rw [indivRate₁_def] at h1
      linarith only
        [h1, norm_sub_le_norm_sub_add_norm_sub v θt θs, (indivIndHyp_iff.mp hind).2.2.2 item]
    have hrt1 : √((n : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (Real.sqrt_le_iff.mpr
      ⟨hn1.le, by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith⟩) hn1.le
    have hrt2 : √((n : ℝ) - 1) * √n / ((n : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hn1]; refine le_of_sq_le_sq_nn ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt hn1.le, Real.sq_sqrt hn_pos.le]
      have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith
    have hcomb : (√((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖ ≤
        (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by
      have hC₃ := consts.C₃_pos.le; have hC₁ := consts.C₁_pos.le
      calc (√((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖
          ≤ (√((n : ℝ) - 1) / ((n : ℝ) - 1)) *
              ((consts.C₃ + consts.C₁ * √n) * indivRate₂ n m L lam) := by gcongr
        _ = (consts.C₃ * (√((n : ℝ) - 1) / ((n : ℝ) - 1)) +
              consts.C₁ * (√((n : ℝ) - 1) * √n / ((n : ℝ) - 1))) * indivRate₂ n m L lam := by ring
        _ ≤ (consts.C₃ * 1 + consts.C₁ * 2) * indivRate₂ n m L lam := by gcongr
        _ = (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by ring
    have hηS : η * S ≤ consts.Mcoef⁻¹ := (mul_le_mul_of_nonneg_right hη_le hS_pos.le).trans_eq
      (by rw [mul_inv]; field_simp [hS_pos.ne'])
    calc η * (S / ((n : ℝ) - 1)) * |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)|
        ≤ (η * S) * ((κ₁ ^ 2 / 4) * ((√((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖)) :=
          ((mul_le_mul_of_nonneg_left habs (div_nonneg (mul_nonneg hη_pos.le hS_pos.le)
            hn1.le)).trans_eq (by ring)).trans_eq' (by ring)
      _ ≤ consts.Mcoef⁻¹ * ((κ₁ ^ 2 / 4) *
            ((consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam)) := by gcongr
      _ = consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by
          ring
  have hterm3 : η * γ * |θs item| + η * |perpNoise w item| ≤
      ((c₀ + 17) / consts.Mcoef) * indivRate₂ n m L lam := by
    have hsqrt : Real.sqrt (Real.log n / S) ≤ indivRate₂ n m L lam := by
      rw [indivRate₂_def]; exact le_add_of_nonneg_right (by positivity)
    have hlog : lam * Real.log n / S ≤ indivRate₂ n m L lam := by
      rw [indivRate₂_def]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h1 := (mul_le_of_le_one_right (mul_nonneg hη_pos.le hγ_pos.le)
      ((mem_paramBall_iff.mp hθs).1 item)).trans ((eta_mul_sqrt_le hS_pos hc₀.le hη_le).trans
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)))
    have h2 := (((mul_le_mul_of_nonneg_left (abs_perpNoise_le_of_laplaceEvent hn3
      hbase.2.2.2.2 item) hη_pos.le).trans_eq (by ring)).trans (eta_mul_le_div (c := 17)
      (by norm_num) (mul_nonneg hlam.le hlog_nn) hη_le)).trans
      (mul_le_mul_of_nonneg_left hlog (by positivity))
    exact (add_le_add h1 h2).trans_eq (by ring)
  have htri : |indivLOOGDIter F D item γ η (perpNoise w) θs (t + 1) item - θs item| ≤
      |coeff * (v item - θs item)| +
        η * (S / ((n : ℝ) - 1)) * |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| +
        η * γ * |θs item| + η * |perpNoise w item| := by
    rw [hdecomp]
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans_eq ?_
    rw [abs_mul (η * (S / ((n : ℝ) - 1))), abs_of_pos (mul_pos hη_pos (div_pos hS_pos hn1)),
      abs_mul (η * γ), abs_of_pos (mul_pos hη_pos hγ_pos), abs_mul η, abs_of_pos hη_pos]
  linarith only [htri, hterm1, hterm2, hterm3, mul_le_mul_of_nonneg_right consts.step3_cond hr₂]

/-- **Step 2**: $\ell_\infty$ bound `‖WithLp.ofLp (θ_⊥^{t+1} - θ*)‖ ≤ C₄ * r₂`. -/
theorem indiv_step2 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam γ η : ℝ}
    (consts : IndivUpperConsts F κ₁ κ₂ c₀) (hn : 1 ≤ n) (hlam : 0 ≤ lam)
    {D : IndivDataset n m L} {θs wPerp : EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hstep3 : ∀ item : Fin n,
      |indivLOOGDIter F D item γ η wPerp θs (t + 1) item - θs item| ≤
        consts.C₂ * indivRate₂ n m L lam)
    (hstep4 : ∀ item : Fin n,
      ‖indivLOOGDIter F D item γ η wPerp θs (t + 1) -
        indivGDIter F D γ η wPerp θs (t + 1)‖ ≤ consts.C₃ * indivRate₂ n m L lam) :
    ‖WithLp.ofLp (indivGDIter F D γ η wPerp θs (t + 1) - θs)‖ ≤
      consts.C₄ * indivRate₂ n m L lam := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg consts.C₄_pos.le (indivRate₂_nonneg hn hlam))).mpr fun item ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, consts.C₄_eq]
  have hdiff : |indivGDIter F D γ η wPerp θs (t + 1) item -
      indivLOOGDIter F D item γ η wPerp θs (t + 1) item| ≤ consts.C₃ * indivRate₂ n m L lam := by
    rw [abs_sub_comm]; exact (abs_apply_le_norm _ item).trans (hstep4 item)
  have htri : |indivGDIter F D γ η wPerp θs (t + 1) item - θs item| ≤
      |indivGDIter F D γ η wPerp θs (t + 1) item -
        indivLOOGDIter F D item γ η wPerp θs (t + 1) item| +
      |indivLOOGDIter F D item γ η wPerp θs (t + 1) item - θs item| := by
    simpa only [sub_add_sub_cancel] using abs_sub_le _ _ _
  linarith only [htri, hdiff, hstep3 item]

/-- Combined single-step induction implication `t → t + 1`. -/
theorem indiv_step_succ {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hbase : IndivBaseEvents F κ₁ lam θs D w) {t : ℕ}
    (hind : IndivIndHyp F (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
      consts.Mcoef lam D θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ t)
    (hgradDiff : IndivStepGradDiffEvent F κ₁
      (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) consts.Mcoef θs D w t) :
    IndivIndHyp F (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
      consts.Mcoef lam D θs (perpNoise w) consts.C₁ consts.C₂ consts.C₃ consts.C₄ (t + 1) :=
  have hs3 := indiv_step3 hF hc₀ consts hn3 hm hL hlam hS hθs hbase hind
  have hs4 := indiv_step4 hF hc₀ consts hn3 hm hL hlam hS hθs hbase hind hgradDiff
  ⟨indiv_step1 hF hc₀ consts hn3 hm hL hlam hS hθs hbase hind,
    indiv_step2 consts (by omega) hlam.le hs3 hs4, hs3, hs4⟩

/-! ### 5. `IndivOutView` reconstruction, measurability, and multi-step union bound -/

/-- Reconstruct a representative `IndivDataset` from `y : IndivOutView n m L item`. -/
noncomputable def indivOutReconstruct {n m L : ℕ} (hn : 2 ≤ n) (item : Fin n)
    (y : IndivOutView n m L item) : IndivDataset n m L :=
  fun k l ↦ match y (k, l) with
    | Sum.inl () => ((Classical.choice (nonempty_inPair hn item)).1, true)
    | Sum.inr p => (p.1.1, p.2)
lemma indivOutReconstruct_def {n m L : ℕ} (hn : 2 ≤ n) (item : Fin n)
    (y : IndivOutView n m L item) : indivOutReconstruct hn item y = fun k l ↦ match y (k, l) with
      | Sum.inl () => ((Classical.choice (nonempty_inPair hn item)).1, true)
      | Sum.inr p => (p.1.1, p.2) := by rfl

/-- `indivLOONegLogLik F D item θs` depends on `D` solely through `indivOutView item D`. -/
theorem indivLOONegLogLik_eq_of_indivOutView {n m L : ℕ} (F : ℝ → ℝ) (item : Fin n)
    (θs : EuclideanSpace ℝ (Fin n)) {D₁ D₂ : IndivDataset n m L}
    (hview : indivOutView item D₁ = indivOutView item D₂) :
    indivLOONegLogLik F D₁ item θs = indivLOONegLogLik F D₂ item θs := by
  ext v; simp only [indivLOONegLogLik_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hkl := congr_fun hview (k, l); simp only [indivOutView_def] at hkl
  by_cases h1 : (D₁ k l).1.fst = item ∨ (D₁ k l).1.snd = item <;>
    by_cases h2 : (D₂ k l).1.fst = item ∨ (D₂ k l).1.snd = item <;>
    simp only [h1, h2, ↓reduceDIte, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hkl ⊢
  · cases hkl
  · cases hkl
  · simp only [Sum.inr.injEq, Prod.ext_iff, Subtype.ext_iff] at hkl
    rw [show (D₁ k l).1 = (D₂ k l).1 from Subtype.ext (Prod.ext hkl.1.1 hkl.1.2), hkl.2]

private lemma indivOutView_indivOutReconstruct {n m L : ℕ} (hn : 2 ≤ n) (item : Fin n)
    (D : IndivDataset n m L) :
    indivOutView item (indivOutReconstruct hn item (indivOutView item D)) =
      indivOutView item D := by
  ext ⟨k, l⟩; simp only [indivOutView_def, indivOutReconstruct_def]
  by_cases h : (D k l).1.fst = item ∨ (D k l).1.snd = item
  · simp only [h, ↓reduceDIte, (Classical.choice (nonempty_inPair hn item)).2]
  · simp only [h, ↓reduceDIte]

/-- Replacing `D` by `indivOutReconstruct hn item (indivOutView item D)` preserves
`indivLOONegLogLik`. -/
theorem indivLOONegLogLik_indivOutReconstruct {n m L : ℕ} (hn : 2 ≤ n) (F : ℝ → ℝ)
    (item : Fin n) (θs : EuclideanSpace ℝ (Fin n)) (D : IndivDataset n m L) :
    indivLOONegLogLik F (indivOutReconstruct hn item (indivOutView item D)) item θs =
      indivLOONegLogLik F D item θs :=
  indivLOONegLogLik_eq_of_indivOutView F item θs (indivOutView_indivOutReconstruct hn item D)

/-- `indivLOOGDIter` factors exactly through `indivOutView item D` via `indivOutReconstruct`. -/
theorem indivLOOGDIter_eq_indivOutReconstruct {n m L : ℕ} (hn : 2 ≤ n) (F : ℝ → ℝ)
    (D : IndivDataset n m L) (item : Fin n) (γ η : ℝ)
    (wPerp θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    indivLOOGDIter F (indivOutReconstruct hn item (indivOutView item D)) item γ η wPerp θs t =
      indivLOOGDIter F D item γ η wPerp θs t := by
  simp only [indivLOOGDIter_def, indivLOONegLogLik_indivOutReconstruct hn F item θs D]

private lemma measurableSet_pi_singleton {ι α : Type*} [Countable ι] [MeasurableSpace α]
    (hms : ∀ a : α, MeasurableSet ({a} : Set α)) (x : ι → α) :
    MeasurableSet ({x} : Set (ι → α)) := by
  rw [show ({x} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {x i} by
    ext f; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ (hms (x i)).preimage (measurable_pi_apply i)
private lemma measurableSet_indivOutView_singleton {n m L : ℕ} (item : Fin n)
    (y : IndivOutView n m L item) : MeasurableSet ({y} : Set (IndivOutView n m L item)) :=
  measurableSet_pi_singleton (fun x ↦ by
    rw [measurableSet_sum_iff]; rcases x with ⟨⟩ | ⟨⟨⟨a, ha⟩, hna⟩, b⟩
    · exact ⟨MeasurableSet.univ.congr (by ext ⟨⟩; simp), MeasurableSet.empty.congr (by ext _; simp)⟩
    · refine ⟨MeasurableSet.empty.congr (by ext _; simp), ?_⟩
      rw [show Sum.inr ⁻¹' ({Sum.inr (⟨⟨a, ha⟩, hna⟩, b)} : Set _) =
        (fun q : OutPair n item × Bool ↦ (q.1.1.1, q.2)) ⁻¹' {(a, b)} by
          ext ⟨⟨⟨a', ha'⟩, hna'⟩, b'⟩; simp]
      exact (measurableSet_singleton (a, b)).preimage
        ((measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
          measurable_snd)) y

/-- Joint measurability of `(y, w) ↦ indivLOOGDIter F (indivOutReconstruct hn item y) item γ η
(perpNoise w) θs t`. -/
theorem measurable_indivLOOGDIter_outView {n m L : ℕ} (hn : 2 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (item : Fin n) (γ η : ℝ)
    (θs : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Measurable fun q : IndivOutView n m L item × EuclideanSpace ℝ (Fin n) ↦
      indivLOOGDIter F (indivOutReconstruct hn item q.1) item γ η (perpNoise q.2) θs t := by
  have hcont (y : IndivOutView n m L item) : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
      indivLOOGDIter F (indivOutReconstruct hn item y) item γ η (perpNoise w) θs t := by
    induction t with
    | zero => simpa only [indivLOOGDIter_zero] using continuous_const
    | succ t ih =>
      simp_rw [indivLOOGDIter_succ, perturbedGDStep_def]
      have hg := (contDiff_indivLOONegLogLik hF (indivOutReconstruct hn item y)
        item θs).continuous_gradient (by norm_num)
      exact ih.sub ((((hg.comp ih).add (ih.const_smul γ)).add continuous_perpNoise).const_smul η)
  intro s hs
  rw [show (fun q : IndivOutView n m L item × EuclideanSpace ℝ (Fin n) ↦ indivLOOGDIter F
      (indivOutReconstruct hn item q.1) item γ η (perpNoise q.2) θs t) ⁻¹' s =
      ⋃ y : IndivOutView n m L item, ({y} : Set _) ×ˢ { w | indivLOOGDIter F
        (indivOutReconstruct hn item y) item γ η (perpNoise w) θs t ∈ s } by ext ⟨y, w⟩; simp]
  exact MeasurableSet.iUnion fun y ↦ (measurableSet_indivOutView_singleton item y).prod
    (hs.preimage (hcont y).measurable)

private lemma measurableSet_indivDataset {n m L : ℕ} (S : Set (IndivDataset n m L)) :
    MeasurableSet S := by
  rw [show S = ⋃ D ∈ S, ({D} : Set (IndivDataset n m L)) by ext; simp]
  exact MeasurableSet.biUnion S.toFinite.countable fun D _ ↦
    measurableSet_pi_singleton (fun d ↦ measurableSet_pi_singleton measurableSet_singleton d) D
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

/-- **Multi-step union bound**: for every `T : ℕ`, the joint failure probability of
`IndivBaseEvents ∧ IndivIndHyp T` under `(indivDataMeasure m L _).prod
(laplaceEuclideanMeasure 0 lam)` is at most
`(8 + 3 + 2 + 2 * T) * n ^ (-9 : ℤ) + 3 * n ^ (-8 : ℤ)`. -/
theorem indiv_indHyp_at_step {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hn_log : 16 * Real.log n ≤ n) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) (T : ℕ) :
    ((indivDataMeasure m L (parametricProbMatrix F θs)).prod
        (laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam)).real
      { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
        ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
          IndivIndHyp F (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
            consts.Mcoef lam q.1 θs (perpNoise q.2)
            consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } ≤
      (8 + 3 + 2 + 2 * (T : ℝ)) * (n : ℝ) ^ (-9 : ℤ) + 3 * (n : ℝ) ^ (-8 : ℤ) := by
  let ρ := parametricProbMatrix F θs; have hρ := isPairwiseProbMatrix_parametric hF θs
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) (by omega) hρ
  have _ := isProbabilityMeasure_laplaceEuclideanMeasure hlam (0 : EuclideanSpace ℝ (Fin n))
  let μD := indivDataMeasure m L ρ
  let μw := laplaceEuclideanMeasure (0 : EuclideanSpace ℝ (Fin n)) lam; let P := μD.prod μw
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η := indivEta n m L γ consts.Mcoef; have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmL120 : 120 * (n : ℝ) * Real.log n ≤ (m * L : ℝ) := by
    have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 lam) consts.c₁_pos.le) hlog_pos.le).trans_eq'
      (by ring)).trans hS
    have := (le_div_iff₀ hn_pos).mp ((mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans consts.c₁_ge) hlog_pos.le).trans hS1)
    linarith
  have hmL100 : 100 * (n : ℝ) * Real.log n ≤ (m * L : ℝ) := by nlinarith [mul_pos hlog_pos hn_pos]
  have hdet (D : IndivDataset n m L) (w : EuclideanSpace ℝ (Fin n))
      (hbase : IndivBaseEvents F κ₁ lam θs D w)
      (hgd : ∀ t < T, IndivStepGradDiffEvent F κ₁ γ consts.Mcoef θs D w t) :
      IndivIndHyp F γ consts.Mcoef lam D θs (perpNoise w)
        consts.C₁ consts.C₂ consts.C₃ consts.C₄ T := by
    induction T with
    | zero => exact indivIndHyp_zero consts (by omega) hlam.le γ D θs (perpNoise w)
    | succ T ih =>
      exact indiv_step_succ hF hc₀ consts hn3 hm hL hlam hS hθs hbase
        (ih fun t ht ↦ hgd t (Nat.lt_succ_of_lt ht)) (hgd T (Nat.lt_succ_self T))
  let E_reg : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ IndivPairRegEvent n m L F θs q.1 }
  let E_spec : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ (IndivDegreeEvent q.1 ∧ IndivHessianEvent q.1) }
  let E_grad : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ IndivGradEvent F κ₁ θs q.1 }
  let E_lap : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | ¬ LaplaceEvent lam q.2 }
  let E_step (t : ℕ) : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
    { q | IndivPairRegEvent n m L F θs q.1 ∧
      ¬ IndivStepGradDiffEvent F κ₁ γ consts.Mcoef θs q.1 q.2 t }
  have hsub : { q : IndivDataset n m L × EuclideanSpace ℝ (Fin n) |
      ¬ (IndivBaseEvents F κ₁ lam θs q.1 q.2 ∧
        IndivIndHyp F γ consts.Mcoef lam q.1 θs (perpNoise q.2)
          consts.C₁ consts.C₂ consts.C₃ consts.C₄ T) } ⊆
      E_reg ∪ (E_spec ∪ (E_grad ∪ (E_lap ∪ ⋃ t ∈ Finset.range T, E_step t))) := by
    intro ⟨D, w⟩ hbad; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range,
      Set.mem_ofPred_eq, E_reg, E_spec, E_grad, E_lap, E_step]
    by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4, h5⟩
    exact hbad ⟨⟨h1, h2.1, h2.2, h3, h4⟩, hdet D w ⟨h1, h2.1, h2.2, h3, h4⟩ fun t ht ↦ h5 t ht h1⟩
  have hpow10_9 : (n : ℝ) ^ (-10 : ℤ) ≤ (n : ℝ) ^ (-9 : ℤ) := by
    have hpow : (n : ℝ) ^ (9 : ℤ) ≤ (n : ℝ) ^ (10 : ℤ) := by
      norm_cast; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    simpa only [zpow_neg] using inv_anti₀ (by positivity) hpow
  have hfst (A : Set (IndivDataset n m L)) : P.real (Prod.fst ⁻¹' A) = μD.real A :=
    (measurePreserving_fst (μ := μD) (ν := μw)).measureReal_preimage
      (measurableSet_indivDataset A).nullMeasurableSet
  have hP_reg : P.real E_reg ≤ 8 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { D | ¬ IndivPairRegEvent n m L F θs D }).symm ▸
      ((indivPairRegEvent_concentration hF hn3 hm hL hmL100 θs).trans
        (mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)))
  have hP_spec : P.real E_spec ≤ 3 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { D | ¬ (IndivDegreeEvent D ∧ IndivHessianEvent D) }).symm ▸
      (indivSpectrum_concentration (by omega) hm hL hmL120 hρ)
  have hP_grad : P.real E_grad ≤ 2 * (n : ℝ) ^ (-9 : ℤ) :=
    (hfst { D | ¬ IndivGradEvent F κ₁ θs D }).symm ▸
      ((indivGrad_concentration hF (by omega) hm hL hmL100 θs).trans
        (mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)))
  have hP_lap : P.real E_lap ≤ 3 * (n : ℝ) ^ (-8 : ℤ) := by
    rw [show E_lap = Prod.snd ⁻¹' { w | ¬ LaplaceEvent lam w } from rfl,
      (measurePreserving_snd (μ := μD) (ν := μw)).measureReal_preimage
        (measurableSet_not_laplaceEvent lam).nullMeasurableSet]
    exact laplace_tail_bound (by omega) hn_log hlam
  have hP_step (t : ℕ) : P.real (E_step t) ≤ 2 * (n : ℝ) ^ (-9 : ℤ) := by
    let vFun (item : Fin n) (q : IndivOutView n m L item × EuclideanSpace ℝ (Fin n)) :=
      indivLOOGDIter F (indivOutReconstruct (by omega) item q.1) item γ η (perpNoise q.2) θs t
    let E_item (item : Fin n) : Set (IndivDataset n m L × EuclideanSpace ℝ (Fin n)) :=
      { q | IndivPairRegEvent n m L F θs q.1 ∧
        (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (vFun item (indivOutView item q.1, q.2) - θs)‖) *
          Real.sqrt (S * Real.log n) <
          |gradient (indivNegLogLik F q.1) (vFun item (indivOutView item q.1, q.2)) item -
            gradient (indivLOONegLogLik F q.1 item θs)
              (vFun item (indivOutView item q.1, q.2)) item| }
    have hsplit : E_step t = ⋃ item : Fin n, E_item item := by
      ext ⟨D, w⟩; simp only [E_step, E_item, vFun, Set.mem_ofPred_eq, Set.mem_iUnion,
        indivLOOGDIter_eq_indivOutReconstruct (by omega : 2 ≤ n) F D _ γ η (perpNoise w) θs t,
        not_forall, not_le]
      exact ⟨fun ⟨h1, item, h2⟩ ↦ ⟨item, h1, h2⟩, fun ⟨item, h1, h2⟩ ↦ ⟨h1, item, h2⟩⟩
    rw [hsplit]; refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun item _ ↦ indivLOO_coord_gradDiff_concentration_data hF hn3 hm hL
      hmL100 θs item (vFun item)
      (measurable_indivLOOGDIter_outView (by omega) hF item γ η θs t)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      ← zpow_one_add₀ hn_pos.ne', show (1 : ℤ) + (-11 : ℤ) = (-10 : ℤ) by norm_num]
    exact mul_le_mul_of_nonneg_left hpow10_9 (by norm_num)
  have hP_steps : P.real (⋃ t ∈ Finset.range T, E_step t) ≤ 2 * (T : ℝ) * (n : ℝ) ^ (-9 : ℤ) :=
    (measureReal_biUnion_finset_le _ _).trans <| (Finset.sum_le_sum fun t _ ↦
      hP_step t).trans_eq <| by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hU := (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add hP_reg <| (measureReal_union_le _ _).trans <| add_le_add hP_spec <|
    (measureReal_union_le _ _).trans <| add_le_add hP_grad <|
    (measureReal_union_le _ _).trans <| add_le_add hP_lap hP_steps
  linarith only [hU]

end Papers.arxiv_2507_09388
