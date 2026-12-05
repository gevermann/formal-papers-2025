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

public import Papers.arxiv_2507_09388.IndivLOOInduction
public import Papers.arxiv_2507_09388.Privacy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Analysis.Convex.Strong

/-!
# Individual-DP Perturbed MLE Shift Identity and Large-Sample Fixed-Point Bound

Formalizes the measurability helpers, exact mean-shift coordinate-sum identity
`sum_indivPerturbedMLE_eq`, and large-sample ($n^4 < S$) fixed-point contractions
(`fixedPoint_norm_indivNegLogLik_le`, `fixedPoint_norm_indivLOONegLogLik_le`,
`fixedPoint_step1`, `fixedPoint_step4`) for *Optimal Differentially Private Ranking from
Pairwise Comparisons* (`arXiv:2507.09388`).

## Main declarations

- `Papers.arxiv_2507_09388.measurableSet_indivOutView_singleton`,
  `Papers.arxiv_2507_09388.measurableSet_indivDataset`,
  `Papers.arxiv_2507_09388.measurableSet_not_laplaceEvent`: measurability lemmas for
  individual-DP datasets, leave-one-out views, and Laplace events.
- `Papers.arxiv_2507_09388.indivPerturbedMLE_shift_perpNoise`,
  `Papers.arxiv_2507_09388.sum_indivPerturbedMLE_eq`: exact mean-shift identity relating
  `indivPerturbedMLE F γ D w` to `indivPerturbedMLE F γ D (perpNoise w)`.
- `Papers.arxiv_2507_09388.fixedPoint_norm_indivNegLogLik_le`,
  `Papers.arxiv_2507_09388.fixedPoint_norm_indivLOONegLogLik_le`,
  `Papers.arxiv_2507_09388.fixedPoint_step1`, `Papers.arxiv_2507_09388.fixedPoint_step4`:
  deterministic $\ell_2$/$\ell_\infty$ fixed-point contraction steps in the regime $n^4 < S$.

## Source correspondence

From `arXiv:2507.09388`:
- `3_Individual_Privacy.tex`: Theorem `\label{thm:idp-linf}`.
- `7_Proofs_Individual_Privacy.tex`: fixed-point leave-one-out bounds used in Theorem
  `\label{thm:idp-linf}`.

## Formalization Notes

None in this module (the literal-$\gamma$ disproof lives in `IndivPaleyZygmund.lean` and the
repaired Theorem 3.1 upper bound lives in `IndivParametricUpper.lean`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

/-! ### Private elementary, calculus, and local `IndivLOOInduction` helpers -/

private lemma le_of_sq_le_sq_nn {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

private lemma abs_apply_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := le_of_sq_le_sq_nn (by
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg x)

private lemma norm_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    rw [Real.norm_eq_abs]; exact abs_apply_le_norm x i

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
  rw [show (@perpNoise n) = fun w ↦
      w - ((∑ i : Fin n, w i) / (n : ℝ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) from
    funext perpNoise_def]
  exact continuous_id.sub (((continuous_sum Finset.univ fun i _ ↦
    (EuclideanSpace.proj i).continuous).div_const (n : ℝ)).smul continuous_const)

private lemma log_gt_one_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le
    (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn3)
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma sixteen_mul_log_le_of_160_le {n : ℕ} (hn160 : 160 ≤ n) :
    16 * Real.log n ≤ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn20 : (0 : ℝ) < (n : ℝ) / 20 := by positivity
  have hexp3 : (20 : ℝ) < Real.exp 3 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
  have hlog20 : Real.log 20 < 3 := by
    simpa only [Real.log_exp] using Real.log_lt_log (by norm_num) hexp3
  have hlog_n : Real.log n = Real.log 20 + Real.log ((n : ℝ) / 20) := by
    rw [← Real.log_mul (by norm_num) hn20.ne']; congr 1; ring
  have hsub := Real.log_le_sub_one_of_pos hn20
  have hn160r : (160 : ℝ) ≤ n := by exact_mod_cast hn160
  linarith

private lemma indivRate₂_nonneg {n m L : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ indivRate₂ n m L lam := by
  have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [indivRate₂_def]; positivity

private lemma rho1_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : IndivUpperConsts F κ₁ κ₂ c₀) : 0 < c.ρ₁ := by
  have hM := c.Mcoef_pos hF; rw [c.ρ₁_eq]; positivity [hF.κ₂_pos]

private lemma rho2_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : IndivUpperConsts F κ₁ κ₂ c₀) : 0 < c.ρ₂ := by
  have hM := c.Mcoef_pos hF; rw [c.ρ₂_eq]; positivity [c.cF_pos]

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
  have hη_eq : η = (γ + consts.Mcoef * S)⁻¹ := indivEta_def _ _ _ _ _
  have hη_pos : 0 < η := by rw [hη_eq]; exact inv_pos.mpr hden
  have hη_mul : η * (γ + consts.Mcoef * S) = 1 := by rw [hη_eq]; exact inv_mul_cancel₀ hden.ne'
  have hη_ge : ((1 + consts.Mcoef) * S)⁻¹ ≤ η := by rw [hη_eq]; exact inv_anti₀ hden (by linarith)
  have hρ₁ : consts.ρ₁ ≤ η * (S / (2 * κ₂)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hη_ge
      (div_nonneg hS_pos.le (by linarith [hF.κ₂_pos])))
    rw [consts.ρ₁_eq]; field_simp [hS_pos.ne', hF.κ₂_pos.ne', (show 1 + consts.Mcoef ≠ 0 by
      linarith)]
  refine ⟨hS_pos, hγ_pos, hη_pos, hη_mul, by nlinarith [hη_pos, mul_pos hM hS_pos],
    ?_, hη_ge, by linarith⟩
  rw [indivEta_def]; exact inv_anti₀ (mul_pos hM hS_pos) (by linarith)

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
  obtain ⟨hS_pos, hγ_pos, hη_pos, hη_mul, _, _, _, hcontr⟩ :=
    eta_bounds hF hc₀ consts hn3 hm hL hS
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

private lemma measurableSet_pi_singleton {ι α : Type*} [Countable ι] [MeasurableSpace α]
    (hms : ∀ a : α, MeasurableSet ({a} : Set α)) (x : ι → α) :
    MeasurableSet ({x} : Set (ι → α)) := by
  rw [show ({x} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {x i} by
    ext f; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ (hms (x i)).preimage (measurable_pi_apply i)

lemma measurableSet_indivOutView_singleton {n m L : ℕ} (item : Fin n)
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

lemma measurableSet_indivDataset {n m L : ℕ} (S : Set (IndivDataset n m L)) :
    MeasurableSet S := by
  rw [show S = ⋃ D ∈ S, ({D} : Set (IndivDataset n m L)) by ext; simp]
  exact MeasurableSet.biUnion S.toFinite.countable fun D _ ↦
    measurableSet_pi_singleton (fun d ↦ measurableSet_pi_singleton measurableSet_singleton d) D

lemma measurableSet_not_laplaceEvent {n : ℕ} (lam : ℝ) :
    MeasurableSet { w : EuclideanSpace ℝ (Fin n) | ¬ LaplaceEvent lam w } := by
  have hcl : IsClosed { w : EuclideanSpace ℝ (Fin n) | LaplaceEvent lam w } := by
    rw [show { w : EuclideanSpace ℝ (Fin n) | LaplaceEvent lam w } =
        { w | |∑ i : Fin n, w i| ≤ 8 * lam * Real.sqrt ((n : ℝ) * Real.log n) } ∩
          ⋂ i : Fin n, { w | |w i| ≤ 9 * lam * Real.log n } by ext w; simp [laplaceEvent_iff]]
    exact (isClosed_le (continuous_sum Finset.univ fun i _ ↦
      (EuclideanSpace.proj i).continuous).abs continuous_const).inter (isClosed_iInter fun i ↦
        isClosed_le (EuclideanSpace.proj i).continuous.abs continuous_const)
  exact hcl.isOpen_compl.measurableSet

/-! ### Part 1: Shift invariance and `n ^ 4 < S` fixed-point bound -/

/-- Exact mean-shift identity for `indivPerturbedMLE`: shifting the Laplace perturbation by its
coordinate average shifts the regularized MLE uniformly across coordinates by `-(∑ w_i)/(nγ)`. -/
theorem indivPerturbedMLE_shift_perpNoise {n m L : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {γ : ℝ} (hγ : 0 < γ) (D : IndivDataset n m L)
    (w : EuclideanSpace ℝ (Fin n)) :
    indivPerturbedMLE F γ D w = indivPerturbedMLE F γ D (perpNoise w) -
      ((∑ i : Fin n, w i) / ((n : ℝ) * γ)) • WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let ones : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let s : ℝ := (∑ i : Fin n, w i) / ((n : ℝ) * γ)
  let θp : EuclideanSpace ℝ (Fin n) := indivPerturbedMLE F γ D (perpNoise w)
  have hf_diff := (contDiff_indivNegLogLik hF D).differentiable (by norm_num)
  have hf_conv := convexOn_indivNegLogLik hF D
  rw [indivPerturbedMLE_def, objPerturbMinimizer_eq_iff hf_conv hf_diff hγ]
  have hgrad_shift : gradient (indivNegLogLik F D) (θp - s • ones) =
      gradient (indivNegLogLik F D) θp := by
    rw [gradient_indivNegLogLik hF D (θp - s • ones), gradient_indivNegLogLik hF D θp]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hdiff : (θp - s • ones) (D k l).1.fst - (θp - s • ones) (D k l).1.snd =
        θp (D k l).1.fst - θp (D k l).1.snd := by
      simp [ones]
    rw [hdiff]
  have hstat : objPerturbNoise (indivNegLogLik F D) γ θp = perpNoise w := by
    dsimp [θp]; rw [indivPerturbedMLE_def]
    exact objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ (perpNoise w)
  rw [objPerturbNoise_def, hgrad_shift]
  have hrew : -(gradient (indivNegLogLik F D) θp + γ • (θp - s • ones)) =
      objPerturbNoise (indivNegLogLik F D) γ θp + (γ * s) • ones := by
    rw [objPerturbNoise_def]; module
  rw [hrew, hstat]
  have hγs : γ * s = (∑ i : Fin n, w i) / (n : ℝ) := by
    dsimp [s]; field_simp [hγ.ne', hn0]
  rw [hγs, perpNoise_def]; module

private lemma sum_objPerturbMinimizer_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : Differentiable ℝ f) (hgrad : ∀ θ, ∑ i : Fin n, gradient f θ i = 0)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, objPerturbMinimizer f γ (perpNoise w) i = 0 := by
  let z := objPerturbMinimizer f γ (perpNoise w)
  have hstat := objPerturbNoise_objPerturbMinimizer hf_conv hf_diff hγ (perpNoise w)
  rw [objPerturbNoise_def] at hstat
  have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, x i) hstat
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_perpNoise_eq_zero hn w] at h0
  change -(∑ i : Fin n, gradient f z i + γ * ∑ i : Fin n, z i) = 0 at h0
  rw [hgrad z, zero_add] at h0
  have hmul : γ * ∑ i : Fin n, z i = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hγ.ne'

/-- Exact coordinate sum of `indivPerturbedMLE`: `∑ i, θ̃_i = -(∑ i, w_i) / γ`. -/
theorem sum_indivPerturbedMLE_eq {n m L : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) {γ : ℝ} (hγ : 0 < γ) (D : IndivDataset n m L)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, indivPerturbedMLE F γ D w i = -(∑ i : Fin n, w i) / γ := by
  let θp := objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w)
  have hsum_θp : ∑ i : Fin n, θp i = 0 := sum_objPerturbMinimizer_eq_zero hn
    (convexOn_indivNegLogLik hF D) ((contDiff_indivNegLogLik hF D).differentiable (by norm_num))
    (sum_gradient_indivNegLogLik_eq_zero hF D) hγ w
  rw [indivPerturbedMLE_shift_perpNoise hn hF hγ D w, indivPerturbedMLE_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  change ∑ i : Fin n, θp i - ((∑ i : Fin n, w i) / ((n : ℝ) * γ)) * ∑ _i : Fin n, (1 : ℝ) = _
  rw [hsum_θp, zero_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0, hγ.ne']

private lemma convexOn_grad_mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (a b : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ (gradient f a - gradient f b) (a - b) := by
  have h1 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt (strongConvexOn_zero.mpr hf_conv)
    (Set.mem_univ a) (Set.mem_univ b) (hf_diff a).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have h2 := StrongConvexOn.add_add_le_of_hasFDerivWithinAt (strongConvexOn_zero.mpr hf_conv)
    (Set.mem_univ b) (Set.mem_univ a) (hf_diff b).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at h1 h2
  rw [show b - a = -(a - b) by abel, inner_neg_right] at h1
  rw [inner_sub_left]; linarith only [h1, h2]

private lemma ray_strong_convex_lower_of_deriv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f)
    {θs z : EuclideanSpace ℝ (Fin n)} {μ t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1)
    (hφ' : ∀ s ∈ Set.Icc (0 : ℝ) t₀, ∃ v : ℝ,
      HasDerivAt (fun t : ℝ ↦ inner ℝ (z - θs) (gradient f (θs + t • (z - θs)))) v s ∧
        μ * ‖z - θs‖ ^ 2 ≤ v) :
    t₀ * μ * ‖z - θs‖ ^ 2 ≤ inner ℝ (z - θs) (gradient f z - gradient f θs) := by
  have hf_diff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  set d := z - θs
  rcases ht₀0.eq_or_lt with rfl | ht₀_pos
  · simp only [zero_mul]
    rw [real_inner_comm]
    exact convexOn_grad_mono hf_conv hf_diff z θs
  · set φ : ℝ → ℝ := fun t ↦ inner ℝ d (gradient f (θs + t • d))
    have hcont : Continuous φ := (innerSL ℝ d).continuous.comp
      ((hf_c2.continuous_gradient (by norm_num)).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have hdiffOn : DifferentiableOn ℝ φ (Set.Ioo 0 t₀) := fun s hs ↦ by
      obtain ⟨v, hv, _⟩ := hφ' s ⟨hs.1.le, hs.2.le⟩
      exact hv.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ ht₀_pos hcont.continuousOn hdiffOn
    obtain ⟨vc, hvc_deriv, hvc_ge⟩ := hφ' c ⟨hc.1.le, hc.2.le⟩
    have hray : t₀ * (μ * ‖d‖ ^ 2) ≤ φ t₀ - φ 0 := by
      have hdiv : μ * ‖d‖ ^ 2 ≤ (φ t₀ - φ 0) / (t₀ - 0) := by
        rw [← hslope, hvc_deriv.deriv]; exact hvc_ge
      rw [sub_zero, le_div_iff₀ ht₀_pos] at hdiv; linarith
    have hmono : φ t₀ ≤ inner ℝ d (gradient f z) := by
      rcases ht₀1.eq_or_lt with rfl | ht₁_lt
      · simp [φ, d]
      · have hm := convexOn_grad_mono hf_conv hf_diff z (θs + t₀ • d)
        have hdiff_z : z - (θs + t₀ • d) = (1 - t₀) • d := by dsimp [d]; module
        rw [hdiff_z, real_inner_smul_right, inner_sub_left] at hm
        have h1t : 0 < 1 - t₀ := sub_pos.mpr ht₁_lt
        have hm_eq : inner ℝ (gradient f z) d - inner ℝ (gradient f (θs + t₀ • d)) d =
            inner ℝ d (gradient f z) - φ t₀ := by
          dsimp [φ]
          rw [real_inner_comm d (gradient f z), real_inner_comm d (gradient f (θs + t₀ • d))]
        rw [hm_eq] at hm
        have hm' : 0 ≤ inner ℝ d (gradient f z) - φ t₀ :=
          nonneg_of_mul_nonneg_right hm h1t
        linarith
    have hφ0 : φ 0 = inner ℝ d (gradient f θs) := by simp [φ]
    rw [inner_sub_right, ← hφ0]; linarith

private lemma fixedPoint_min_norm_mul_le_of_ray {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_conv : ConvexOn ℝ Set.univ f) {γ μ : ℝ} (hγ : 0 < γ)
    (θs wPerp : EuclideanSpace ℝ (Fin n))
    (hray : ∀ s ∈ Set.Icc (0 : ℝ) (min 1 ((2 * ‖objPerturbMinimizer f γ wPerp - θs‖)⁻¹)),
      ∃ v : ℝ, HasDerivAt (fun t : ℝ ↦
          inner ℝ (objPerturbMinimizer f γ wPerp - θs)
            (gradient f (θs + t • (objPerturbMinimizer f γ wPerp - θs)))) v s ∧
        μ * ‖objPerturbMinimizer f γ wPerp - θs‖ ^ 2 ≤ v) :
    let z := objPerturbMinimizer f γ wPerp
    min ‖z - θs‖ (1 / 2) * μ ≤ ‖gradient f θs + γ • θs + wPerp‖ := by
  set z := objPerturbMinimizer f γ wPerp; set d := z - θs
  rcases (norm_nonneg d).eq_or_lt with hd0 | hd_pos
  · have hdz : z = θs := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
    subst hdz; simp [norm_nonneg]
  · set t₀ : ℝ := min 1 ((2 * ‖d‖)⁻¹)
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
    have ht₀_le : t₀ ≤ 1 := min_le_left _ _
    have hlow := ray_strong_convex_lower_of_deriv hf_c2 hf_conv ht₀_pos.le ht₀_le hray
    have hstat := objPerturbNoise_objPerturbMinimizer hf_conv
      (hf_c2.differentiable (by norm_num)) hγ wPerp
    rw [objPerturbNoise_def] at hstat
    have hgrad_z : gradient f z = -γ • z - wPerp := by
      have h0 : gradient f z + (γ • z + wPerp) = 0 := by rw [← hstat]; abel
      rw [eq_sub_of_add_eq h0]; module
    have hrew : gradient f z - gradient f θs =
        -(gradient f θs + γ • θs + wPerp) - γ • d := by
      rw [hgrad_z]; dsimp [d]; module
    have hup : inner ℝ d (gradient f z - gradient f θs) ≤
        ‖d‖ * ‖gradient f θs + γ • θs + wPerp‖ := by
      rw [hrew, inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hcs : -inner ℝ d (gradient f θs + γ • θs + wPerp) ≤
          ‖d‖ * ‖gradient f θs + γ • θs + wPerp‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      linarith [mul_nonneg hγ.le (sq_nonneg ‖d‖)]
    have hmul : (t₀ * ‖d‖) * μ * ‖d‖ ≤ ‖d‖ * ‖gradient f θs + γ • θs + wPerp‖ := by
      nlinarith [hlow, hup]
    have hcancel : (t₀ * ‖d‖) * μ ≤ ‖gradient f θs + γ • θs + wPerp‖ := by nlinarith
    have ht₀_mul : t₀ * ‖d‖ = min ‖d‖ (1 / 2) := by
      by_cases hle : ‖d‖ ≤ 1 / 2
      · have h1 : (1 : ℝ) ≤ (2 * ‖d‖)⁻¹ :=
          (one_le_inv₀ (by linarith : 0 < 2 * ‖d‖)).mpr (by linarith)
        dsimp [t₀]; rw [min_eq_left h1, one_mul, min_eq_left hle]
      · push Not at hle
        dsimp [t₀]
        rw [min_eq_right (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2 * ‖d‖)),
          min_eq_right hle.le]; field_simp [hd_pos.ne']
    rwa [ht₀_mul] at hcancel

private lemma indivPairCount_ge_of_reg {n m L : ℕ} {F : ℝ → ℝ} (hn160 : 160 ≤ n)
    (hm : 1 ≤ m) (hL : 1 ≤ L) (hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} {D : IndivDataset n m L}
    (hreg : IndivPairRegEvent n m L F θs D) (e : Pair n) :
    (2 * (m * L : ℝ) / n) / (2 * (n : ℝ)) ≤ indivPairCount D e := by
  set S : ℝ := 2 * (m * L : ℝ) / n; have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h16 := sixteen_mul_log_le_of_160_le hn160
  have hn160r : (160 : ℝ) ≤ n := by exact_mod_cast hn160
  have hlog_bd : 12 * Real.log n ≤ S / (2 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h24 : 24 * (n : ℝ) * Real.log n ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hn2_ge : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn4 : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      calc 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hn2_ge (sq_nonneg _)
        _ = (n : ℝ) ^ 4 := by ring
    linarith
  have hsqrt_bd : 12 * Real.sqrt ((S / n) * Real.log n) ≤ S / (2 * (n : ℝ)) := by
    refine le_of_sq_le_sq_nn ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, le_div_iff₀ (by positivity)]
    have h576 : 576 * (n : ℝ) * Real.log n ≤ 36 * (n : ℝ) ^ 2 := by nlinarith
    have hn2_ge36 : (36 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn4 : 36 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
      calc 36 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hn2_ge36 (sq_nonneg _)
        _ = (n : ℝ) ^ 4 := by ring
    have hSS : 576 * (n : ℝ) * Real.log n ≤ S := by linarith
    calc 12 ^ 2 * (S / (n : ℝ) * Real.log n) * (2 * (n : ℝ)) ^ 2
        = S * (576 * (n : ℝ) * Real.log n) := by field_simp [hn_pos.ne']; ring
      _ ≤ S * S := mul_le_mul_of_nonneg_left hSS hS_pos.le
      _ = S ^ 2 := (sq S).symm
  have hmax : 12 * max (Real.log n) (Real.sqrt ((2 * (m * L : ℝ) / n / n) * Real.log n)) ≤
      S / (2 * (n : ℝ)) := by
    rw [mul_max_of_nonneg _ _ (by norm_num)]; exact max_le hlog_bd hsqrt_bd
  have he := (abs_le.mp (((indivPairRegEvent_iff n m L F θs D).mp hreg).2.2 e).1).1
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hμ : S / (n : ℝ) ≤ (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹ := by
    rw [card_pair_real]
    have heq : (m * L : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2)⁻¹ = S / ((n : ℝ) - 1) := by
      dsimp [S]; field_simp [hn_pos.ne', hn1.ne']
    rw [heq]; exact div_le_div_of_nonneg_left hS_pos.le hn1 (by linarith)
  linarith [show S / (n : ℝ) - S / (2 * (n : ℝ)) = S / (2 * (n : ℝ)) by ring]

private lemma norm_paramBall_le_sqrt {n : ℕ} {θs : EuclideanSpace ℝ (Fin n)}
    (hθs : θs ∈ ParamBall n) : ‖θs‖ ≤ Real.sqrt n := by
  refine le_of_sq_le_sq_nn ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ (sq_abs _).symm.le.trans
    ((pow_le_pow_left₀ (abs_nonneg _) ((mem_paramBall_iff.mp hθs).1 i) 2).trans_eq
      (one_pow 2))).trans_eq (by simp)

private lemma norm_perpNoise_le_of_laplace {n : ℕ} (hn3 : 3 ≤ n) {lam : ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hlap : LaplaceEvent lam w) :
    0 ≤ lam ∧ ‖perpNoise w‖ ≤ 9 * Real.sqrt n * lam * Real.log n := by
  have hlog : 0 < Real.log n := lt_trans zero_lt_one (log_gt_one_of_three_le hn3)
  have hlam0 : 0 ≤ lam := by
    have h0 := (laplaceEvent_iff.mp hlap).2 ⟨0, by omega⟩
    have : 0 < 9 * Real.log n := by positivity
    nlinarith [abs_nonneg (w ⟨0, by omega⟩)]
  refine ⟨hlam0, (norm_perpNoise_le w).trans ((norm_le_sqrt_mul_ofLp w).trans
    ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      (Real.norm_eq_abs _).symm ▸ (laplaceEvent_iff.mp hlap).2 i) (Real.sqrt_nonneg _)).trans_eq
      (by ring)))⟩

private lemma fixedPoint_norm_close {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (hn160 : 160 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hN1 : (64 * (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀) * κ₂ : ℝ) ≤ n)
    (hN2 : (1152 * κ₁ * κ₂ * (L : ℝ) : ℝ) ≤ n)
    (hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n)
    (hlam_up : lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n))
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {w : EuclideanSpace ℝ (Fin n)} (hlap : LaplaceEvent lam w)
    {z gθs : EuclideanSpace ℝ (Fin n)} {K_g : ℝ}
    (hKg_le : K_g ≤ 6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2))
    (hg_bd : ‖gθs‖ ≤ K_g * Real.sqrt n * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n))
    (hmin : let S := 2 * (m * L : ℝ) / n; let γ := c₀ * Real.sqrt (S * Real.log n)
      min ‖z - θs‖ (1 / 2) * (S / (2 * κ₂)) ≤ ‖gθs + γ • θs + perpNoise w‖) :
    ‖z - θs‖ ≤ 1 / 4 := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog1 : 1 < Real.log n := log_gt_one_of_three_le (by omega)
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one hlog1
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog_pos))
  obtain ⟨hlam0, hw_bd⟩ := norm_perpNoise_le_of_laplace (by omega) hlap
  have h16 := sixteen_mul_log_le_of_160_le hn160
  have hrt_log : Real.sqrt (Real.log n) ≤ Real.sqrt n / 4 := by
    calc Real.sqrt (Real.log n) ≤ Real.sqrt ((n : ℝ) / 16) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt n / 4 := by
          rw [Real.sqrt_div hn_pos.le, show (16 : ℝ) =
            4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn2_sqrtS : (n : ℝ) ^ 2 ≤ Real.sqrt S := Real.le_sqrt_of_sq_le
    (by rw [← pow_mul]; exact hS_big.le)
  have hrt_S : Real.sqrt (S * Real.log n) = Real.sqrt S * Real.sqrt (Real.log n) :=
    Real.sqrt_mul hS_pos.le (Real.log n)
  set K : ℝ := 6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀
  have hK_pos : 0 < K := by positivity [hF.κ₁_pos]
  have hterm1 : (K_g + c₀) * Real.sqrt n * Real.sqrt (S * Real.log n) ≤ S / (16 * κ₂) := by
    have hκ₂ := hF.κ₂_pos
    have hnn : Real.sqrt n * Real.sqrt (Real.log n) ≤ (n : ℝ) / 4 := by
      calc Real.sqrt n * Real.sqrt (Real.log n) ≤ Real.sqrt n * (Real.sqrt n / 4) :=
            mul_le_mul_of_nonneg_left hrt_log (Real.sqrt_nonneg _)
        _ = (Real.sqrt n * Real.sqrt n) / 4 := by ring
        _ = (n : ℝ) / 4 := by rw [Real.mul_self_sqrt hn_pos.le]
    have hcoef : 16 * κ₂ * K * (Real.sqrt n * Real.sqrt (Real.log n)) ≤ Real.sqrt S := by
      calc 16 * κ₂ * K * (Real.sqrt n * Real.sqrt (Real.log n))
          ≤ 16 * κ₂ * K * ((n : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hnn (by positivity)
        _ = (4 * K * κ₂) * (n : ℝ) := by ring
        _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
        _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
        _ ≤ Real.sqrt S := hn2_sqrtS
    have hmul := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS_pos.le] at hmul
    have h16_pos : (0 : ℝ) < 16 * κ₂ := by positivity
    rw [le_div_iff₀' h16_pos]
    calc 16 * κ₂ * ((K_g + c₀) * Real.sqrt n * Real.sqrt (S * Real.log n))
        ≤ 16 * κ₂ * (K * Real.sqrt n * Real.sqrt (S * Real.log n)) := by
          gcongr; linarith
      _ = (16 * κ₂ * K * (Real.sqrt n * Real.sqrt (Real.log n))) * Real.sqrt S := by
          rw [hrt_S]; ring
      _ ≤ S := hmul
  have hterm2 : 9 * Real.sqrt n * lam * Real.log n ≤ S / (16 * κ₂) := by
    have hκ₁ := hF.κ₁_pos; have hκ₂ := hF.κ₂_pos
    have hprod_log : Real.sqrt n * Real.sqrt (Real.log n) * Real.log n ≤ (n : ℝ) ^ 2 / 64 := by
      calc Real.sqrt n * Real.sqrt (Real.log n) * Real.log n
          ≤ Real.sqrt n * (Real.sqrt n / 4) * ((n : ℝ) / 16) := by
            gcongr; linarith
        _ = (Real.sqrt n * Real.sqrt n) * (n : ℝ) / 64 := by ring
        _ = (n : ℝ) ^ 2 / 64 := by rw [Real.mul_self_sqrt hn_pos.le]; ring
    have hn3_n4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 :=
      pow_le_pow_right₀ hn1 (by norm_num : 3 ≤ 4)
    have h16_pos : (0 : ℝ) < 16 * κ₂ := by positivity
    rw [le_div_iff₀' h16_pos]
    calc 16 * κ₂ * (9 * Real.sqrt n * lam * Real.log n)
        ≤ 16 * κ₂ * (9 * Real.sqrt n * (8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n)) *
            Real.log n) := by gcongr
      _ = 1152 * κ₁ * κ₂ * (L : ℝ) * (Real.sqrt n * Real.sqrt (Real.log n) * Real.log n) := by
          ring
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 / 64) := mul_le_mul hN2 hprod_log (by positivity) hn_pos.le
      _ ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
      _ ≤ S := hn3_n4.trans hS_big.le
  have htri : ‖gθs + γ • θs + perpNoise w‖ ≤ S / (8 * κ₂) := by
    have hn := ((norm_add_le (gθs + γ • θs) (perpNoise w)).trans
      (add_le_add (norm_add_le _ _) le_rfl))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos] at hn
    have hγθ : γ * ‖θs‖ ≤ c₀ * Real.sqrt n * Real.sqrt (S * Real.log n) := by
      calc γ * ‖θs‖ ≤ γ * Real.sqrt n := mul_le_mul_of_nonneg_left (norm_paramBall_le_sqrt hθs)
            hγ_pos.le
        _ = c₀ * Real.sqrt n * Real.sqrt (S * Real.log n) := by dsimp [γ]; ring
    have h_eq1 : (K_g + c₀) * Real.sqrt n * Real.sqrt (S * Real.log n) =
        K_g * Real.sqrt n * Real.sqrt (S * Real.log n) +
        c₀ * Real.sqrt n * Real.sqrt (S * Real.log n) := by ring
    have h_eq2 : S / (16 * κ₂) + S / (16 * κ₂) = S / (8 * κ₂) := by ring
    linarith only [hn, hg_bd, hw_bd, hγθ, hterm1, hterm2, h_eq1, h_eq2]
  have hmu_pos : 0 < S / (2 * κ₂) := div_pos hS_pos (mul_pos two_pos hF.κ₂_pos)
  have hmin_le : min ‖z - θs‖ (1 / 2) * (S / (2 * κ₂)) ≤ (1 / 4) * (S / (2 * κ₂)) := by
    refine hmin.trans (htri.trans ?_)
    have h4 : (1 / 4 : ℝ) * (S / (2 * κ₂)) = S / (8 * κ₂) := by ring
    rw [h4]
  have hle_quarter : min ‖z - θs‖ (1 / 2) ≤ 1 / 4 :=
    le_of_mul_le_mul_right hmin_le hmu_pos
  rcases le_or_gt ‖z - θs‖ (1 / 2) with h | h
  · rwa [min_eq_left h] at hle_quarter
  · rw [min_eq_right h.le] at hle_quarter; linarith

lemma fixedPoint_norm_indivNegLogLik_le {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (hn160 : 160 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hN1 : (64 * (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀) * κ₂ : ℝ) ≤ n)
    (hN2 : (1152 * κ₁ * κ₂ * (L : ℝ) : ℝ) ≤ n)
    (hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n)
    (hlam_up : lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n))
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hhess : IndivHessianEvent D) (hgrad : IndivGradEvent F κ₁ θs D) (hlap : LaplaceEvent lam w) :
    let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
    ‖objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) - θs‖ ≤ 1 / 4 := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog1 : 1 < Real.log n := log_gt_one_of_three_le (by omega)
  have hγ_pos : 0 < γ :=
    mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos (lt_trans zero_lt_one hlog1)))
  set z := objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w)
  have hsum_z : ∑ i : Fin n, z i = 0 := sum_objPerturbMinimizer_eq_zero (by omega)
    (convexOn_indivNegLogLik hF D) ((contDiff_indivNegLogLik hF D).differentiable (by norm_num))
    (sum_gradient_indivNegLogLik_eq_zero hF D) hγ_pos w
  have hray := fixedPoint_min_norm_mul_le_of_ray (contDiff_indivNegLogLik hF D)
    (convexOn_indivNegLogLik hF D) hγ_pos θs (perpNoise w) fun s hs ↦ by
      set d := z - θs
      have hline : HasDerivAt (fun t : ℝ ↦ θs + t • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add θs
      have hd := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt s
        ((contDiff_indivNegLogLik hF D).contDiffAt.hasDerivAt_gradient_comp hline)
      refine ⟨_, hd, ?_⟩
      change (S / (2 * κ₂)) * ‖d‖ ^ 2 ≤ inner ℝ d (TauCeti.hessianOperator (indivNegLogLik F D)
        (θs + s • d) d)
      have hmat : TauCeti.hessianOperator (indivNegLogLik F D) (θs + s • d) d =
          Matrix.toEuclideanLin (TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin n) ℝ)
            (indivNegLogLik F D) (θs + s • d)) d := by
        rw [TauCeti.hessianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
          Matrix.toLin_toMatrix]; rfl
      rw [hmat, show S = 2 * (m : ℝ) * (L : ℝ) / n by dsimp [S]; ring]
      rcases eq_or_ne z θs with hzeq | hne
      · simp [d, hzeq]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hsd : ‖WithLp.ofLp ((θs + s • d) - θs)‖ ≤ 1 := by
          rw [add_sub_cancel_left]
          refine (norm_ofLp_le_norm _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          have hs_le : s ≤ (2 * ‖d‖)⁻¹ := hs.2.trans (min_le_right _ _)
          have h1 : s * ‖d‖ ≤ (2 * ‖d‖)⁻¹ * ‖d‖ := mul_le_mul_of_nonneg_right hs_le hd_pos.le
          rw [show (2 * ‖d‖)⁻¹ * ‖d‖ = 1 / 2 by field_simp [hd_pos.ne']] at h1
          linarith
        have hsum_d : ∑ i : Fin n, d i = 0 := by
          simp only [d, PiLp.sub_apply, Finset.sum_sub_distrib, (mem_paramBall_iff.mp hθs).2,
            hsum_z, sub_zero]
        exact indivNegLogLik_hessian_lower_of_indivHessianEvent hF hθs hhess hsd hsum_d
  have hgrad_bd : ‖gradient (indivNegLogLik F D) θs‖ ≤
      (6 * κ₁) * Real.sqrt n * Real.sqrt (S * Real.log n) := by
    have hg := indivGradEvent_iff.mp hgrad
    have h33 : Real.sqrt 33 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show 2 * (m : ℝ) * (L : ℝ) * Real.log n = (n : ℝ) * (S * Real.log n) by
        dsimp [S]; field_simp [hn_pos.ne'], Real.sqrt_mul hn_pos.le] at hg
    exact (hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h33 hF.κ₁_pos.le)
      (by positivity))).trans_eq (by ring)
  exact fixedPoint_norm_close hF hc₀ hn160 hm hL hN1 hN2 hS_big hlam_up hθs hlap
    (K_g := 6 * κ₁) (by have := hF.κ₁_pos; linarith [sq_nonneg κ₁]) hgrad_bd hray

private lemma indivLOONegLogLik_ray_lower {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hn160 : 160 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n)
    {θs d : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n) (hsum_d : ∑ i : Fin n, d i = 0)
    {D : IndivDataset n m L} (hreg : IndivPairRegEvent n m L F θs D) (item : Fin n)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (min 1 ((2 * ‖d‖)⁻¹))) :
    let S := 2 * (m * L : ℝ) / n
    ∃ v : ℝ, HasDerivAt (fun t : ℝ ↦
        inner ℝ d (gradient (indivLOONegLogLik F D item θs) (θs + t • d))) v s ∧
      (S / (2 * κ₂)) * ‖d‖ ^ 2 ≤ v := by
  set S : ℝ := 2 * (m * L : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (160 : ℝ) ≤ n := by exact_mod_cast hn160
    linarith
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  let f := indivLOONegLogLik F D item θs
  let c_ml : ℝ := (m * L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹
  let q_e : Pair n → ℝ := fun e ↦ F (θs e.fst - θs e.snd)
  let x_e : Pair n → ℝ → ℝ := fun e t ↦ (θs e.fst - θs e.snd) + t * (d e.fst - d e.snd)
  let φ_in : Pair n → ℝ → ℝ := fun e t ↦
    if e.fst = item ∨ e.snd = item then
      (q_e e * deriv (pairLoss F true) (x_e e t) +
        (1 - q_e e) * deriv (pairLoss F false) (x_e e t)) * (d e.fst - d e.snd) else 0
  let φ_out : Fin m × Fin L → ℝ → ℝ := fun kl t ↦
    if ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item) then
      deriv (pairLoss F (D kl.1 kl.2).2) (x_e (D kl.1 kl.2).1 t) *
        (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) else 0
  have hφ_eq : (fun t : ℝ ↦ inner ℝ d (gradient f (θs + t • d))) =
      fun t ↦ c_ml * ∑ e : Pair n, φ_in e t + ∑ kl : Fin m × Fin L, φ_out kl t := by
    ext t
    rw [show f = indivLOONegLogLik F D item θs from rfl, gradient_indivLOONegLogLik hF D item θs,
      inner_add_right, real_inner_smul_right, inner_sum, inner_sum]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hinc : e.fst = item ∨ e.snd = item
      · simp only [φ_in, hinc, ↓reduceIte]
        rw [real_inner_smul_right, real_inner_comm, inner_pairDiffVec,
          deriv_pairLoss hF true, deriv_pairLoss hF false]
        simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
        have hxt : (θs + t • d) e.fst - (θs + t • d) e.snd = x_e e t := by
          simp [x_e]; ring
        rw [hxt]; dsimp [q_e]; ring
      · simp only [φ_in, hinc, ↓reduceIte, inner_zero_right]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hinc : (D k l).1.fst = item ∨ (D k l).1.snd = item
        · simp only [φ_out, hinc, not_true_eq_false, ↓reduceIte, inner_zero_right]
        · simp only [φ_out, hinc, not_false_eq_true, ↓reduceIte]
          rw [real_inner_smul_right, real_inner_comm, inner_pairDiffVec]
          have hxt : (θs + t • d) (D k l).1.fst - (θs + t • d) (D k l).1.snd =
              x_e (D k l).1 t := by
            simp [x_e]; ring
          rw [hxt]
  let w_in : Pair n → ℝ := fun e ↦ if e.fst = item ∨ e.snd = item then
    q_e e * deriv (deriv (pairLoss F true)) (x_e e s) +
      (1 - q_e e) * deriv (deriv (pairLoss F false)) (x_e e s) else 0
  let w_out : Fin m × Fin L → ℝ := fun kl ↦
    if ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item) then
      deriv (deriv (pairLoss F (D kl.1 kl.2).2)) (x_e (D kl.1 kl.2).1 s) else 0
  have hx_deriv (e : Pair n) : HasDerivAt (x_e e) (d e.fst - d e.snd) s := by
    simpa [x_e] using (((hasDerivAt_id s).mul_const (d e.fst - d e.snd)).const_add
      (θs e.fst - θs e.snd))
  have hin_deriv (e : Pair n) : HasDerivAt (φ_in e) (w_in e * (d e.fst - d e.snd) ^ 2) s := by
    by_cases hinc : e.fst = item ∨ e.snd = item
    · have hfun : φ_in e = fun t ↦
          (q_e e * deriv (pairLoss F true) (x_e e t) +
            (1 - q_e e) * deriv (pairLoss F false) (x_e e t)) * (d e.fst - d e.snd) := by
        ext t; simp only [φ_in, hinc, ↓reduceIte]
      have hw_eq : w_in e = q_e e * deriv (deriv (pairLoss F true)) (x_e e s) +
          (1 - q_e e) * deriv (deriv (pairLoss F false)) (x_e e s) := by
        simp only [w_in, hinc, ↓reduceIte]
      rw [hfun, hw_eq]
      have ht := ((contDiff_pairLoss hF true).differentiable_deriv_two
        (x_e e s)).hasDerivAt.comp s (hx_deriv e)
      have hf := ((contDiff_pairLoss hF false).differentiable_deriv_two
        (x_e e s)).hasDerivAt.comp s (hx_deriv e)
      exact (((ht.const_mul (q_e e)).add (hf.const_mul (1 - q_e e))).mul_const
        (d e.fst - d e.snd)).congr_deriv (by ring)
    · have hfun : φ_in e = fun _ ↦ (0 : ℝ) := by ext t; simp only [φ_in, hinc, ↓reduceIte]
      have hw_eq : w_in e = 0 := by simp only [w_in, hinc, ↓reduceIte]
      rw [hfun, hw_eq, zero_mul]
      exact hasDerivAt_const s (0 : ℝ)
  have hout_deriv (kl : Fin m × Fin L) : HasDerivAt (φ_out kl)
      (w_out kl * (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2) s := by
    by_cases hno : ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item)
    · have hfun : φ_out kl = fun t ↦
          deriv (pairLoss F (D kl.1 kl.2).2) (x_e (D kl.1 kl.2).1 t) *
            (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) := by
        ext t; exact ite_eq_left_of_eq_true _ _ (eq_true hno)
      have hw_eq : w_out kl =
          deriv (deriv (pairLoss F (D kl.1 kl.2).2)) (x_e (D kl.1 kl.2).1 s) := by
        exact ite_eq_left_of_eq_true _ _ (eq_true hno)
      rw [hfun, hw_eq]
      exact (((((contDiff_pairLoss hF (D kl.1 kl.2).2).differentiable_deriv_two
        (x_e (D kl.1 kl.2).1 s)).hasDerivAt.comp s
        (hx_deriv (D kl.1 kl.2).1)).mul_const _)).congr_deriv (by ring)
    · have hfun : φ_out kl = fun _ ↦ (0 : ℝ) := by
        ext t; exact ite_eq_right_of_eq_false _ _ (eq_false hno)
      have hw_eq : w_out kl = 0 := ite_eq_right_of_eq_false _ _ (eq_false hno)
      rw [hfun, hw_eq, zero_mul]
      exact hasDerivAt_const s (0 : ℝ)
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ inner ℝ d (gradient f (θs + t • d)))
      (c_ml * ∑ e : Pair n, w_in e * (d e.fst - d e.snd) ^ 2 +
        ∑ kl : Fin m × Fin L, w_out kl * (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2)
      s := by
    rw [hφ_eq]
    have hsum1 : HasDerivAt (fun t ↦ ∑ e : Pair n, φ_in e t)
        (∑ e : Pair n, w_in e * (d e.fst - d e.snd) ^ 2) s := by
      have h := HasDerivAt.sum (u := Finset.univ) fun e _ ↦ hin_deriv e
      convert h using 1
      ext t; simp
    have hsum2 : HasDerivAt (fun t ↦ ∑ kl : Fin m × Fin L, φ_out kl t)
        (∑ kl : Fin m × Fin L, w_out kl * (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2)
        s := by
      have h := HasDerivAt.sum (u := Finset.univ) fun kl _ ↦ hout_deriv kl
      convert h using 1
      ext t; simp
    exact (hsum1.const_mul c_ml).add hsum2
  refine ⟨_, hsum_deriv, ?_⟩
  have hsd_half : ‖WithLp.ofLp (s • d)‖ ≤ 1 / 2 := by
    refine (norm_ofLp_le_norm _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    rcases (norm_nonneg d).eq_or_lt with hd0 | hd_pos
    · rw [← hd0, mul_zero]; norm_num
    · have hs_le : s ≤ (2 * ‖d‖)⁻¹ := hs.2.trans (min_le_right _ _)
      have h1 : s * ‖d‖ ≤ (2 * ‖d‖)⁻¹ * ‖d‖ := mul_le_mul_of_nonneg_right hs_le hd_pos.le
      rwa [show (2 * ‖d‖)⁻¹ * ‖d‖ = 1 / 2 by field_simp [hd_pos.ne']] at h1
  have hx_bd (e : Pair n) : |x_e e s| ≤ 4 := by
    have hpt (k : Fin n) : |s * d k| ≤ 1 / 2 := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (WithLp.ofLp (s • d)) k).trans hsd_half
    have hθk (k : Fin n) : |θs k| ≤ 1 := (mem_paramBall_iff.mp hθs).1 k
    have h1 : |x_e e s| ≤ |θs e.fst| + |θs e.snd| + |s * d e.fst| + |s * d e.snd| := by
      have : x_e e s = (θs e.fst - θs e.snd) + (s * d e.fst - s * d e.snd) := by
        dsimp [x_e]; ring
      rw [this]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _)) |>.trans (by
        linarith)
    linarith [hθk e.fst, hθk e.snd, hpt e.fst, hpt e.snd]
  have hc_ge : S / (2 * (n : ℝ)) ≤ c_ml := by
    have hcm : c_ml = S / ((n : ℝ) - 1) := by
      dsimp [c_ml, S]; rw [card_pair_real]; field_simp [hn_pos.ne', hn1.ne']
    rw [hcm]; exact div_le_div_of_nonneg_left hS_pos.le hn1 (by linarith)
  have hcnt_ge (e : Pair n) : S / (2 * (n : ℝ)) ≤ indivPairCount D e :=
    indivPairCount_ge_of_reg hn160 hm hL hS_big hreg e
  have hwin_ge (e : Pair n) (hinc : e.fst = item ∨ e.snd = item) : 1 / κ₂ ≤ w_in e := by
    simp only [w_in, hinc, ↓reduceIte]
    have hq0 := (hF.range_open (θs e.fst - θs e.snd)).1.le
    have hq1 := sub_nonneg.mpr (hF.range_open (θs e.fst - θs e.snd)).2.le
    have ht := (inv_lt_deriv2_pairLoss hF true (hx_bd e)).le
    have hf := (inv_lt_deriv2_pairLoss hF false (hx_bd e)).le
    nlinarith
  have hin_low : (S / (2 * (n : ℝ))) * (1 / κ₂) *
      (∑ e : Pair n, if e.fst = item ∨ e.snd = item then (d e.fst - d e.snd) ^ 2 else 0) ≤
      c_ml * ∑ e : Pair n, w_in e * (d e.fst - d e.snd) ^ 2 := by
    have hsum : (1 / κ₂) * (∑ e : Pair n, if e.fst = item ∨ e.snd = item then
        (d e.fst - d e.snd) ^ 2 else 0) ≤ ∑ e : Pair n, w_in e * (d e.fst - d e.snd) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hinc : e.fst = item ∨ e.snd = item
      · simp only [hinc, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (hwin_ge e hinc) (sq_nonneg _)
      · simp only [hinc, ↓reduceIte, w_in, mul_zero, zero_mul, le_refl]
    have hsum_nn : 0 ≤ (1 / κ₂) * (∑ e : Pair n, if e.fst = item ∨ e.snd = item then
        (d e.fst - d e.snd) ^ 2 else 0) := by
      refine mul_nonneg (one_div_nonneg.mpr hF.κ₂_pos.le) (Finset.sum_nonneg fun e _ ↦ ?_)
      split_ifs <;> positivity
    calc (S / (2 * (n : ℝ))) * (1 / κ₂) * _
        = (S / (2 * (n : ℝ))) * ((1 / κ₂) * _) := by ring
      _ ≤ c_ml * ∑ e : Pair n, w_in e * (d e.fst - d e.snd) ^ 2 :=
          mul_le_mul hc_ge hsum hsum_nn (div_nonneg hS_pos.le (by positivity) |>.trans hc_ge)
  have hout_low : (S / (2 * (n : ℝ))) * (1 / κ₂) *
      (∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then (d e.fst - d e.snd) ^ 2 else 0) ≤
      ∑ kl : Fin m × Fin L, w_out kl * (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2 := by
    have h1 : (1 / κ₂) * (∑ kl : Fin m × Fin L,
        if ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item) then
          (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2 else 0) ≤
        ∑ kl : Fin m × Fin L,
          w_out kl * (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun kl _ ↦ ?_
      by_cases hno : ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hno),
          show w_out kl = deriv (deriv (pairLoss F (D kl.1 kl.2).2)) (x_e (D kl.1 kl.2).1 s) from
            ite_eq_left_of_eq_true _ _ (eq_true hno)]
        have hinv : 1 / κ₂ ≤ deriv (deriv (pairLoss F (D kl.1 kl.2).2))
            (x_e (D kl.1 kl.2).1 s) := (inv_lt_deriv2_pairLoss hF _ (hx_bd _)).le
        exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hno),
          show w_out kl = 0 from ite_eq_right_of_eq_false _ _ (eq_false hno), mul_zero, zero_mul]
    have hgroup : (∑ kl : Fin m × Fin L,
        if ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item) then
          (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2 else 0) =
        ∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then
          indivPairCount D e * (d e.fst - d e.snd) ^ 2 else 0 := by
      have hpt (kl : Fin m × Fin L) : (if ¬((D kl.1 kl.2).1.fst = item ∨
          (D kl.1 kl.2).1.snd = item) then
          (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2 else 0) =
          ∑ e : Pair n, if (D kl.1 kl.2).1 = e ∧ ¬(e.fst = item ∨ e.snd = item) then
            (d e.fst - d e.snd) ^ 2 else 0 := by
        rw [Finset.sum_eq_single (D kl.1 kl.2).1
          (fun e _ hne ↦ ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hne h.1.symm))
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hno : ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hno),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hno⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hno),
            ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hno h.2)]
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hno : ¬(e.fst = item ∨ e.snd = item)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hno), indivPairCount_def, Fintype.sum_prod_type,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with h1 h2 h2
        · rw [one_mul]
        · exact absurd h1.1 h2
        · exact absurd ⟨h2, hno⟩ h1
        · rw [zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
        exact Finset.sum_eq_zero fun kl _ ↦
          ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hno h.2)
    have h2 : (S / (2 * (n : ℝ))) * (∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then
        (d e.fst - d e.snd) ^ 2 else 0) ≤
        ∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then
          indivPairCount D e * (d e.fst - d e.snd) ^ 2 else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hno : ¬(e.fst = item ∨ e.snd = item)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hno),
          ite_eq_left_of_eq_true _ _ (eq_true hno)]
        exact mul_le_mul_of_nonneg_right (hcnt_ge e) (sq_nonneg _)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hno),
          ite_eq_right_of_eq_false _ _ (eq_false hno), mul_zero]
    calc (S / (2 * (n : ℝ))) * (1 / κ₂) *
          (∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then
            (d e.fst - d e.snd) ^ 2 else 0)
        = (1 / κ₂) * ((S / (2 * (n : ℝ))) * (∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item)
            then (d e.fst - d e.snd) ^ 2 else 0)) := by ring
      _ ≤ (1 / κ₂) * (∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then
            indivPairCount D e * (d e.fst - d e.snd) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left h2 (by positivity [hF.κ₂_pos])
      _ = (1 / κ₂) * (∑ kl : Fin m × Fin L,
            if ¬((D kl.1 kl.2).1.fst = item ∨ (D kl.1 kl.2).1.snd = item) then
              (d (D kl.1 kl.2).1.fst - d (D kl.1 kl.2).1.snd) ^ 2 else 0) := by rw [← hgroup]
      _ ≤ _ := h1
  have hsplit : (∑ e : Pair n, if e.fst = item ∨ e.snd = item then
        (d e.fst - d e.snd) ^ 2 else 0) +
      (∑ e : Pair n, if ¬(e.fst = item ∨ e.snd = item) then
        (d e.fst - d e.snd) ^ 2 else 0) = (n : ℝ) * ‖d‖ ^ 2 := by
    have hsum_items : (∑ e : Pair n, ((if e.fst = item ∨ e.snd = item then
        (d e.fst - d e.snd) ^ 2 else 0) + (if ¬(e.fst = item ∨ e.snd = item) then
        (d e.fst - d e.snd) ^ 2 else 0))) = ∑ e : Pair n, (d e.fst - d e.snd) ^ 2 :=
      Finset.sum_congr rfl fun e _ ↦ by
        by_cases h : e.fst = item ∨ e.snd = item
        · simp only [h, ↓reduceIte, not_true_eq_false, add_zero]
        · simp only [h, ↓reduceIte, not_false_eq_true, zero_add]
    rw [← Finset.sum_add_distrib, hsum_items, sum_pair_sub_sq_eq_mul_norm_sq d hsum_d]
  calc (S / (2 * κ₂)) * ‖d‖ ^ 2
      = (S / (2 * (n : ℝ))) * (1 / κ₂) * ((n : ℝ) * ‖d‖ ^ 2) := by
        field_simp [hn_pos.ne']
    _ = (S / (2 * (n : ℝ))) * (1 / κ₂) * _ + (S / (2 * (n : ℝ))) * (1 / κ₂) * _ := by
        rw [← hsplit]; ring
    _ ≤ _ := add_le_add hin_low hout_low

lemma fixedPoint_norm_indivLOONegLogLik_le {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (hn160 : 160 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hN1 : (64 * (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2) + c₀) * κ₂ : ℝ) ≤ n)
    (hN2 : (1152 * κ₁ * κ₂ * (L : ℝ) : ℝ) ≤ n)
    (hS_big : (n : ℝ) ^ 4 < 2 * (m * L : ℝ) / n)
    (hlam_up : lam ≤ 8 * (L : ℝ) * κ₁ * Real.sqrt (Real.log n))
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hreg : IndivPairRegEvent n m L F θs D) (hgrad : IndivGradEvent F κ₁ θs D)
    (hlap : LaplaceEvent lam w) (item : Fin n) :
    let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
    ‖objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) - θs‖ ≤ 1 / 4 := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog1 : 1 < Real.log n := log_gt_one_of_three_le (by omega)
  have hγ_pos : 0 < γ :=
    mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos (lt_trans zero_lt_one hlog1)))
  set f := indivLOONegLogLik F D item θs
  set z := objPerturbMinimizer f γ (perpNoise w)
  set d := z - θs
  have hsum_z : ∑ i : Fin n, z i = 0 := sum_objPerturbMinimizer_eq_zero (by omega)
    (convexOn_indivLOONegLogLik hF D item θs)
    ((contDiff_indivLOONegLogLik hF D item θs).differentiable (by norm_num))
    (sum_gradient_indivLOONegLogLik_eq_zero hF D item θs) hγ_pos w
  have hsum_d : ∑ i : Fin n, d i = 0 := by
    simp only [d, PiLp.sub_apply, Finset.sum_sub_distrib, (mem_paramBall_iff.mp hθs).2,
      hsum_z, sub_zero]
  have hray := fixedPoint_min_norm_mul_le_of_ray (contDiff_indivLOONegLogLik hF D item θs)
    (convexOn_indivLOONegLogLik hF D item θs) hγ_pos θs (perpNoise w) fun s hs ↦
      indivLOONegLogLik_ray_lower hF hn160 hm hL hS_big hθs hsum_d hreg item hs
  have hgrad_bd : ‖gradient f θs‖ ≤
      (6 * κ₁ + 18 * (κ₁ + κ₁ ^ 2)) * Real.sqrt n * Real.sqrt (S * Real.log n) := by
    let g₁ := gradient (indivNegLogLik F D) θs
    let g₂ := gradient f θs
    have hg₂_item : g₂ item = 0 := by
      dsimp [g₂, f]; rw [gradient_indivLOONegLogLik_item (by omega) hF D item θs θs]
      simp
    let u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j = item then 0 else g₁ j)
    let u₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j = item then 0 else g₁ j - g₂ j)
    have hg₂_eq : g₂ = u₁ - u₂ := by
      ext j; simp only [PiLp.sub_apply, u₁, u₂]; split_ifs with hj
      · rw [hj, hg₂_item, sub_zero]
      · ring
    have hu₁_le : ‖u₁‖ ≤ 6 * κ₁ * Real.sqrt n * Real.sqrt (S * Real.log n) := by
      have hle_g₁ : ‖u₁‖ ≤ ‖g₁‖ := le_of_sq_le_sq_nn (by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [u₁]; split_ifs <;> simp [sq_nonneg]) (norm_nonneg _)
      have hg₁ := indivGradEvent_iff.mp hgrad
      have h33 : Real.sqrt 33 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [show 2 * (m : ℝ) * (L : ℝ) * Real.log n = (n : ℝ) * (S * Real.log n) by
          dsimp [S]; field_simp [hn_pos.ne'], Real.sqrt_mul hn_pos.le] at hg₁
      exact hle_g₁.trans ((hg₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h33 hF.κ₁_pos.le) (by positivity))).trans_eq (by ring))
    have hu₂_le : ‖u₂‖ ≤ 18 * (κ₁ + κ₁ ^ 2) * Real.sqrt n * Real.sqrt (S * Real.log n) := by
      refine le_of_sq_le_sq_nn ?_ (by positivity [hF.κ₁_pos])
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ item)]
      have h0 : u₂ item ^ 2 = 0 := by simp [u₂]
      rw [h0, zero_add]
      have hl2 := (indivPairLOOL2Event_iff F κ₁ θs D).mp
        (indivPairLOOL2Event_of_indivPairRegEvent (by omega) hF hreg) item θs
      simp only [sub_self, WithLp.ofLp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, mul_one] at hl2
      have hsum_eq : ∑ j ∈ Finset.univ.erase item, u₂ j ^ 2 =
          ∑ j ∈ Finset.univ.erase item, (g₁ j - g₂ j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [u₂, Finset.ne_of_mem_erase hj]
      rw [hsum_eq]; refine hl2.trans ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
      have hκ : 300 * (κ₁ ^ 2 + κ₁ ^ 4) ≤ 18 ^ 2 * (κ₁ + κ₁ ^ 2) ^ 2 := by
        have : 0 ≤ κ₁ ^ 3 := pow_nonneg hF.κ₁_pos.le 3; nlinarith [sq_nonneg κ₁, sq_nonneg (κ₁ ^ 2)]
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hmul : 300 * (κ₁ ^ 2 + κ₁ ^ 4) * (S * Real.log n) ≤
          18 ^ 2 * (κ₁ + κ₁ ^ 2) ^ 2 * (n : ℝ) * (S * Real.log n) := by
        have hSlog : 0 ≤ S * Real.log n := mul_nonneg hS_pos.le (lt_trans zero_lt_one hlog1).le
        calc 300 * (κ₁ ^ 2 + κ₁ ^ 4) * (S * Real.log n)
            ≤ (18 ^ 2 * (κ₁ + κ₁ ^ 2) ^ 2 * 1) * (S * Real.log n) :=
              mul_le_mul_of_nonneg_right (by linarith only [hκ]) hSlog
          _ ≤ (18 ^ 2 * (κ₁ + κ₁ ^ 2) ^ 2 * (n : ℝ)) * (S * Real.log n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1n (by positivity)) hSlog
          _ = 18 ^ 2 * (κ₁ + κ₁ ^ 2) ^ 2 * (n : ℝ) * (S * Real.log n) := by ring
      linarith
    have htri : ‖g₂‖ ≤ ‖u₁‖ + ‖u₂‖ := by rw [hg₂_eq]; exact norm_sub_le _ _
    linarith [hu₁_le, hu₂_le]
  exact fixedPoint_norm_close hF hc₀ hn160 hm hL hN1 hN2 hS_big hlam_up hθs hlap le_rfl
    hgrad_bd hray

lemma fixedPoint_step1 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hdeg : IndivDegreeEvent D) (hhess : IndivHessianEvent D)
    (hgrad : IndivGradEvent F κ₁ θs D) (hlap : LaplaceEvent lam w)
    (hbd : ‖objPerturbMinimizer (indivNegLogLik F D)
        (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w) - θs‖ ≤ 1 / 4) :
    let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
    ‖objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w) - θs‖ ≤
      consts.C₁ * indivRate₁ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef
  set θp := objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w)
  obtain ⟨hS_pos, hγ_pos, hη_pos, _, _, hη_le, _, _⟩ := eta_bounds hF hc₀ consts hn3 hm hL hS
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₁ : 0 ≤ indivRate₁ n m L lam := by
    rw [indivRate₁_def]; exact mul_nonneg (Real.sqrt_nonneg _)
      (indivRate₂_nonneg (by omega) hlam.le)
  have hsum_θp : ∑ i : Fin n, θp i = 0 := sum_objPerturbMinimizer_eq_zero (by omega)
    (convexOn_indivNegLogLik hF D) ((contDiff_indivNegLogLik hF D).differentiable (by norm_num))
    (sum_gradient_indivNegLogLik_eq_zero hF D) hγ_pos w
  have hθp_half : ‖WithLp.ofLp (θp - θs)‖ ≤ 1 / 2 :=
    (norm_ofLp_le_norm _).trans (hbd.trans (by norm_num))
  have hgd := seg_gdStep_contraction hF hc₀ consts hn3 hm hL hS hθs hdeg hhess
    hθp_half (by simp) hsum_θp (mem_paramBall_iff.mp hθs).2
  have hstat := objPerturbNoise_objPerturbMinimizer (convexOn_indivNegLogLik hF D)
    ((contDiff_indivNegLogLik hF D).differentiable (by norm_num)) hγ_pos (perpNoise w)
  rw [objPerturbNoise_def] at hstat
  have hfix : θp - η • (gradient (indivNegLogLik F D) θp + γ • θp + perpNoise w) = θp := by
    have h0 : gradient (indivNegLogLik F D) θp + γ • θp + perpNoise w = 0 := by
      rw [← hstat]; abel
    rw [h0, smul_zero, sub_zero]
  have hfinal : ‖θp - θs‖ ≤
      ‖(θp - η • (gradient (indivNegLogLik F D) θp + γ • θp)) -
        (θs - η • (gradient (indivNegLogLik F D) θs + γ • θs))‖ +
      η * ‖gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w‖ := by
    have hrew : θp - θs =
        ((θp - η • (gradient (indivNegLogLik F D) θp + γ • θp)) -
          (θs - η • (gradient (indivNegLogLik F D) θs + γ • θs))) -
        η • (gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w) := by
      conv_lhs => rw [← hfix]
      module
    rw [hrew]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos])
  have hgrad_bd : ‖gradient (indivNegLogLik F D) θs‖ ≤
      6 * κ₁ * Real.sqrt n * Real.sqrt (S * Real.log n) := by
    have hg := indivGradEvent_iff.mp hgrad
    have h33 : Real.sqrt 33 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [show 2 * (m : ℝ) * (L : ℝ) * Real.log n = (n : ℝ) * (S * Real.log n) by
        dsimp [S]; field_simp [hn_pos.ne'], Real.sqrt_mul hn_pos.le] at hg
    exact (hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h33 hF.κ₁_pos.le)
      (by positivity))).trans_eq (by ring)
  obtain ⟨_, hw_bd⟩ := norm_perpNoise_le_of_laplace hn3 hlap
  set K := max (6 * κ₁ + c₀) 9
  have hK0 : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 9).trans (le_max_right _ _)
  have htri : ‖gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w‖ ≤
      (K * Real.sqrt n) * Real.sqrt (S * Real.log n) + (K * Real.sqrt n) * (lam * Real.log n) := by
    have hn := (norm_add_le (gradient (indivNegLogLik F D) θs + γ • θs) (perpNoise w)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ_pos] at hn
    have p1 : (6 * κ₁ + c₀) * Real.sqrt n * Real.sqrt (S * Real.log n) ≤
        (K * Real.sqrt n) * Real.sqrt (S * Real.log n) := by
      have := le_max_left (6 * κ₁ + c₀) 9; gcongr
    have p2 : 9 * Real.sqrt n * lam * Real.log n ≤ (K * Real.sqrt n) * (lam * Real.log n) := by
      rw [show 9 * Real.sqrt n * lam * Real.log n = (9 * Real.sqrt n) * (lam * Real.log n) by ring]
      have := le_max_right (6 * κ₁ + c₀) 9; gcongr
    linarith only [hn, hgrad_bd, hw_bd, mul_le_mul_of_nonneg_left (norm_paramBall_le_sqrt hθs)
      hγ_pos.le, p1, p2]
  have hterm2 : η * ‖gradient (indivNegLogLik F D) θs + γ • θs + perpNoise w‖ ≤
      (K / consts.Mcoef) * indivRate₁ n m L lam := by
    refine ((mul_le_mul_of_nonneg_left htri hη_pos.le).trans_eq (mul_add _ _ _)).trans ?_
    refine (add_le_add (eta_mul_sqrt_le hS_pos (mul_nonneg hK0 (Real.sqrt_nonneg n)) hη_le)
      (eta_mul_le_div (mul_nonneg hK0 (Real.sqrt_nonneg n)) (mul_nonneg hlam.le hlog_nn)
        hη_le)).trans_eq ?_
    rw [indivRate₁_def, indivRate₂_def]; ring
  have hρ₁_mul : consts.ρ₁ * ‖θp - θs‖ ≤ consts.ρ₁ * (consts.C₁ * indivRate₁ n m L lam) := by
    have hK_le : K / consts.Mcoef ≤ consts.ρ₁ * consts.C₁ := by linarith [consts.step1_cond]
    have h1 : ‖θp - θs‖ ≤ (1 - consts.ρ₁) * ‖θp - θs‖ + (K / consts.Mcoef) * indivRate₁ n m L lam :=
      by linarith only [hfinal, hgd, hterm2]
    have h2 : (K / consts.Mcoef) * indivRate₁ n m L lam ≤
        (consts.ρ₁ * consts.C₁) * indivRate₁ n m L lam :=
      mul_le_mul_of_nonneg_right hK_le hr₁
    linarith
  exact le_of_mul_le_mul_left hρ₁_mul (rho1_pos hF consts)

lemma fixedPoint_step4 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)}
    (hreg : IndivPairRegEvent n m L F θs D) (hdeg : IndivDegreeEvent D)
    (hhess : IndivHessianEvent D) (item : Fin n)
    (hθp_bd : ‖objPerturbMinimizer (indivNegLogLik F D)
        (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w) - θs‖ ≤ 1 / 4)
    (hv_bd : ‖objPerturbMinimizer (indivLOONegLogLik F D item θs)
        (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w) - θs‖ ≤ 1 / 4)
    (hgdDiff : let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
      let v := objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w)
      |gradient (indivNegLogLik F D) v item - gradient (indivLOONegLogLik F D item θs) v item| ≤
        (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) *
          Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) :
    let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
    ‖objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) -
        objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w)‖ ≤
      consts.C₃ * indivRate₂ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef
  set θp := objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w)
  set v := objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w)
  obtain ⟨hS_pos, hγ_pos, hη_pos, _, _, hη_le, _, _⟩ := eta_bounds hF hc₀ consts hn3 hm hL hS
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₂ : 0 ≤ indivRate₂ n m L lam := indivRate₂_nonneg (by omega) hlam.le
  have hsum_θp : ∑ i : Fin n, θp i = 0 := sum_objPerturbMinimizer_eq_zero (by omega)
    (convexOn_indivNegLogLik hF D) ((contDiff_indivNegLogLik hF D).differentiable (by norm_num))
    (sum_gradient_indivNegLogLik_eq_zero hF D) hγ_pos w
  have hsum_v : ∑ i : Fin n, v i = 0 := sum_objPerturbMinimizer_eq_zero (by omega)
    (convexOn_indivLOONegLogLik hF D item θs)
    ((contDiff_indivLOONegLogLik hF D item θs).differentiable (by norm_num))
    (sum_gradient_indivLOONegLogLik_eq_zero hF D item θs) hγ_pos w
  have hv_half : ‖WithLp.ofLp (v - θs)‖ ≤ 1 / 2 := (norm_ofLp_le_norm _).trans (hv_bd.trans (by
    norm_num))
  have hθp_half : ‖WithLp.ofLp (θp - θs)‖ ≤ 1 / 2 :=
    (norm_ofLp_le_norm _).trans (hθp_bd.trans (by norm_num))
  have hgd := seg_gdStep_contraction hF hc₀ consts hn3 hm hL hS hθs hdeg hhess
    hv_half hθp_half hsum_v hsum_θp
  set Δ := gradient (indivNegLogLik F D) v - gradient (indivLOONegLogLik F D item θs) v
  have hl2_off : ∑ j ∈ Finset.univ.erase item, Δ j ^ 2 ≤
      600 * (κ₁ ^ 2 + κ₁ ^ 4) * (S * Real.log n) := by
    have hv1 : 1 + ‖WithLp.ofLp (v - θs)‖ ^ 2 ≤ 2 := by
      nlinarith [norm_nonneg (WithLp.ofLp (v - θs)), hv_half]
    have hl := (indivPairLOOL2Event_iff F κ₁ θs D).mp
      (indivPairLOOL2Event_of_indivPairRegEvent hn3 hF hreg) item v
    rw [mul_assoc _ S (Real.log n)] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg κ₁, sq_nonneg (κ₁ ^ 2)]) (mul_nonneg hS_pos.le hlog_nn))
  have hcoord_sq : Δ item ^ 2 ≤ 162 * (κ₁ ^ 2 + κ₁ ^ 4) * (S * Real.log n) := by
    have hlin : (9 * κ₁ + 6 * κ₁ ^ 2 * ‖WithLp.ofLp (v - θs)‖) * Real.sqrt (S * Real.log n) ≤
        (9 * κ₁ + 6 * κ₁ ^ 2) * Real.sqrt (S * Real.log n) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ₁, hv_half]) (Real.sqrt_nonneg _)
    have hsq := (sq_abs (Δ item)).symm.le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hgdDiff.trans hlin) 2)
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
  have hstat_θp := objPerturbNoise_objPerturbMinimizer (convexOn_indivNegLogLik hF D)
    ((contDiff_indivNegLogLik hF D).differentiable (by norm_num)) hγ_pos (perpNoise w)
  have hstat_v := objPerturbNoise_objPerturbMinimizer (convexOn_indivLOONegLogLik hF D item θs)
    ((contDiff_indivLOONegLogLik hF D item θs).differentiable (by norm_num)) hγ_pos (perpNoise w)
  rw [objPerturbNoise_def] at hstat_θp hstat_v
  have h0_θp : gradient (indivNegLogLik F D) θp + γ • θp + perpNoise w = 0 := by
    rw [← hstat_θp]; abel
  have h0_v : gradient (indivLOONegLogLik F D item θs) v + γ • v + perpNoise w = 0 := by
    rw [← hstat_v]; abel
  have hfinal : ‖v - θp‖ ≤
      ‖(v - η • (gradient (indivNegLogLik F D) v + γ • v)) -
        (θp - η • (gradient (indivNegLogLik F D) θp + γ • θp))‖ + η * ‖Δ‖ := by
    have hrew : v - θp =
        ((v - η • (gradient (indivNegLogLik F D) v + γ • v)) -
          (θp - η • (gradient (indivNegLogLik F D) θp + γ • θp))) + η • Δ := by
      have hdiff0 : v - η • (gradient (indivLOONegLogLik F D item θs) v + γ • v + perpNoise w) -
          (θp - η • (gradient (indivNegLogLik F D) θp + γ • θp + perpNoise w)) = v - θp := by
        rw [h0_v, h0_θp, smul_zero, sub_zero, sub_zero]
      conv_lhs => rw [← hdiff0]
      dsimp [Δ]; module
    rw [hrew]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos hη_pos])
  have hρ₁_mul : consts.ρ₁ * ‖v - θp‖ ≤ consts.ρ₁ * (consts.C₃ * indivRate₂ n m L lam) := by
    have h_le : 28 * (κ₁ + κ₁ ^ 2) / consts.Mcoef ≤ consts.ρ₁ * consts.C₃ := by
      linarith [consts.step4_cond]
    have h1 : ‖v - θp‖ ≤ (1 - consts.ρ₁) * ‖v - θp‖ +
        (28 * (κ₁ + κ₁ ^ 2) / consts.Mcoef) * indivRate₂ n m L lam := by linarith
    have h2 : (28 * (κ₁ + κ₁ ^ 2) / consts.Mcoef) * indivRate₂ n m L lam ≤
        (consts.ρ₁ * consts.C₃) * indivRate₂ n m L lam := mul_le_mul_of_nonneg_right h_le hr₂
    linarith
  exact le_of_mul_le_mul_left hρ₁_mul (rho1_pos hF consts)

end Papers.arxiv_2507_09388
