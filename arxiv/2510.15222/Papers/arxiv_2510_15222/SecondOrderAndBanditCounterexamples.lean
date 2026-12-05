module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15222.SecondOrderAndBandit

import Mathlib.Analysis.Matrix.PosDef

/-!
# Dynamic-Regret Counterexamples for Second-Order ONS and Bandit TD-MD

Formalizes the switching-adversary and second-order counterexamples showing that the
static-comparator regret bounds of `\label{thm:ons}`, and `\label{app:bandit}` do not extend to
dynamic regret (or eliminate
`O(log T)` static dependence when switching or alternating losses are present).

## Main declarations

- `ons_dynamic_regret_counterexample`: single-switch
  `Ω(T)` dynamic-regret lower bound for both exp-concave and strongly-convex Trust-Decayed ONS.
- `ons_static_regret_log_T_lower_bound`: zero-drift alternating-loss
  `Ω(log T)` static-regret lower bound for strongly-convex Trust-Decayed ONS.
- `ons_second_order_drift_quadratic_witness`: exact quadratic drift
  identity `η ⟨g + λ σ, H⁻¹ (g + λ σ)⟩ = (2 η κ² / α) ε` for `H = α I`, `g = 0`, `σ = ![1, -1]`.
- `bandit_tdmd_dynamic_regret_counterexample`:
  single-switch `Ω(T)` expected dynamic-regret lower bound for EXP3-explored Bandit TD-MD.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Shared two-point switching drift and 2-simplex ONS step helpers -/

private noncomputable def twoPointBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one])

private lemma twoPointBoolPMF_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPointBoolPMF p hp0 hp1).toMeasure.real {true} = p ∧
      (twoPointBoolPMF p hp0 hp1).toMeasure.real {false} = 1 - p := by
  simp [Measure.real, twoPointBoolPMF, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma pmf_ac_and_rnDeriv {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hsupp : ∀ x, Q x = 0 → P x = 0) :
    P.toMeasure ≪ Q.toMeasure ∧
      ∀ x, Q x ≠ 0 → P.toMeasure.rnDeriv Q.toMeasure x = P x / Q x := by
  have _ := Fintype.ofFinite α
  have hac : P.toMeasure ≪ Q.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ by
    rw [PMF.toMeasure_apply_fintype P s]
    rw [PMF.toMeasure_apply_fintype Q s, Finset.sum_eq_zero_iff] at hQs
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hxs : x ∈ s
    · have hQx : Q x = 0 := by simpa [hxs] using hQs x hx
      rw [Set.indicator_of_mem hxs, hsupp x hQx]
    · rw [Set.indicator_of_notMem hxs]
  refine ⟨hac, fun x hQx ↦ (ENNReal.eq_div_iff hQx (Q.apply_ne_top x)).mpr ?_⟩
  calc Q x * P.toMeasure.rnDeriv Q.toMeasure x
      = P.toMeasure.rnDeriv Q.toMeasure x * Q.toMeasure {x} := by
        rw [mul_comm, PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    _ = (Q.toMeasure.withDensity (P.toMeasure.rnDeriv Q.toMeasure)) {x} := by
        rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
    _ = P x := by
        rw [Measure.withDensity_rnDeriv_eq _ _ hac,
          PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]

private lemma klDiv_pmf_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) (hsupp : ∀ x, Q x = 0 → P x = 0) :
    klDiv P.toMeasure Q.toMeasure ≠ ∞ ∧ (klDiv P.toMeasure Q.toMeasure).toReal =
      discreteKLDiv (fun x ↦ (P x).toReal) (fun x ↦ (Q x).toReal) := by
  obtain ⟨hac, hrn⟩ := pmf_ac_and_rnDeriv P Q hsupp
  refine ⟨klDiv_ne_top hac Integrable.of_finite, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype Integrable.of_finite,
    discreteKLDiv_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, Measure.real, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]
  by_cases hPx : P x = 0
  · simp [hPx]
  · simp only [llr_def]; rw [hrn x fun h ↦ hPx (hsupp x h), ENNReal.toReal_div]

private lemma switch_klDrift_bounds {m : ℕ} (hm : 1 ≤ m) :
    let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
    let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
    let D : ℕ → Measure Bool := fun t ↦ if t < m then p0.toMeasure else p1.toMeasure
    (∀ t, IsProbabilityMeasure (D t)) ∧
      (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
      klDriftPathLength D (2 * m) ≤ 1 ∧
      (∑ t ∈ Finset.range (2 * m - 1), Real.sqrt (klDrift D t)) ≤ 1 := by
  dsimp only
  let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
  let D : ℕ → Measure Bool := fun t ↦ if t < m then p0.toMeasure else p1.toMeasure
  obtain ⟨hkl10_fin, hkl10_real⟩ := klDiv_pmf_eq p1 p0 fun b hb ↦ by
    cases b <;> simp [p0, twoPointBoolPMF] at hb; linarith
  have hkl10_le : (klDiv p1.toMeasure p0.toMeasure).toReal ≤ 1 := by
    rw [hkl10_real, discreteKLDiv_eq_sum, Fintype.sum_bool]
    have h0t : (p0 true).toReal = 1 / 4 := by simp [p0, twoPointBoolPMF]
    have h0f : (p0 false).toReal = 3 / 4 := by simp [p0, twoPointBoolPMF]; norm_num
    have h1t : (p1 true).toReal = 3 / 4 := by simp [p1, twoPointBoolPMF]; norm_num
    have h1f : (p1 false).toReal = 1 / 4 := by simp [p1, twoPointBoolPMF]; norm_num
    rw [h0t, h0f, h1t, h1f, show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ by norm_num, Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hD_prob : ∀ t, IsProbabilityMeasure (D t) := fun t ↦ by
    dsimp [D]; split_ifs <;> infer_instance
  have hD_fin : ∀ t, klDiv (D (t + 1)) (D t) ≠ ∞ := fun t ↦ by
    by_cases h1 : t + 1 < m
    · simp only [D, h1, show t < m by omega, ↓reduceIte, klDiv_self]; exact ENNReal.zero_ne_top
    · by_cases h2 : t < m
      · simp only [D, h1, h2, ↓reduceIte]; exact hkl10_fin
      · simp only [D, h1, h2, ↓reduceIte, klDiv_self]; exact ENNReal.zero_ne_top
  have hdrift_zero : ∀ t, t ≠ m - 1 → klDrift D t = 0 := fun t ht ↦ by
    rw [klDrift_def]; dsimp [D]; split_ifs <;> first | simp [klDiv_self] | omega
  have hdrift_le1 : ∀ t, klDrift D t ≤ 1 := fun t ↦ by
    by_cases ht : t = m - 1
    · subst ht; rw [klDrift_def]
      simpa [D, show ¬ (m - 1 + 1 < m) by omega, show m - 1 < m by omega] using hkl10_le
    · rw [hdrift_zero t ht]; norm_num
  have hpath_le : klDriftPathLength D (2 * m) ≤ 1 := by
    rw [klDriftPathLength_def, Finset.sum_eq_single (m - 1)
      (fun t _ ht ↦ by simp [hdrift_zero t ht])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    exact (Real.sqrt_le_sqrt (by linarith [hdrift_le1 (m - 1)])).trans_eq Real.sqrt_one
  have hsum_sqrt_le : ∑ t ∈ Finset.range (2 * m - 1), Real.sqrt (klDrift D t) ≤ 1 := by
    rw [Finset.sum_eq_single (m - 1) (fun t _ ht ↦ by simp [hdrift_zero t ht])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    exact (Real.sqrt_le_sqrt (hdrift_le1 (m - 1))).trans_eq Real.sqrt_one
  exact ⟨hD_prob, hD_fin, hpath_le, hsum_sqrt_le⟩

private noncomputable def mkSimplex2 (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![1 - w, w]
  nonneg i := by
    fin_cases i
    · simp [sub_nonneg.mpr hw1]
    · simp [hw0]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp

private lemma mkSimplex2_weights {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (mkSimplex2 w hw0 hw1).weights 0 = 1 - w ∧ (mkSimplex2 w hw0 hw1).weights 1 = w := by
  simp [mkSimplex2]

private lemma fin2_quad_inner_eq (H : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : StdSimplex ℝ (Fin 2)) :
    inner ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ v.weights i - u.weights i))
      (H.toEuclideanLin
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ v.weights i - u.weights i))) =
      (H 0 0 - H 0 1 - H 1 0 + H 1 1) * (v.weights 1 - u.weights 1) ^ 2 := by
  have hu := u.total_of_fintype; have hv := v.total_of_fintype
  rw [Fin.sum_univ_two] at hu hv
  have h0 : v.weights 0 - u.weights 0 = -(v.weights 1 - u.weights 1) := by linarith
  change (∑ i : Fin 2, (∑ j : Fin 2, H i j * (v.weights j - u.weights j)) *
    (v.weights i - u.weights i)) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h0]
  ring

private lemma fin2_ons_step (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH_pos : 0 < H 0 0 - H 0 1 - H 1 0 + H 1 1)
    (x xNext : StdSimplex ℝ (Fin 2)) (g : Fin 2 → ℝ) (η lam : ℝ)
    (hxNext : xNext.weights 1 =
      max 0 (min 1 (x.weights 1 - η * (g 1 - g 0) / (H 0 0 - H 0 1 - H 1 0 + H 1 1)))) :
    IsTdOnsStep H x xNext g 0 η lam := by
  intro q
  let hH := H 0 0 - H 0 1 - H 1 0 + H 1 1
  let v := xNext.weights 1
  let r := q.weights 1
  let u := x.weights 1
  let vRaw := u - η * (g 1 - g 0) / hH
  have hv_eq : v = max 0 (min 1 vRaw) := hxNext
  have hq0 : q.weights 0 = 1 - r := by
    have hq := q.total_of_fintype; rw [Fin.sum_univ_two] at hq; linarith
  have hx0 : xNext.weights 0 = 1 - v := by
    have hx := xNext.total_of_fintype; rw [Fin.sum_univ_two] at hx; linarith
  have hlin_x : ∑ i : Fin 2, (g i + lam * (0 : Fin 2 → ℝ) i) * xNext.weights i =
      g 0 + (g 1 - g 0) * v := by
    rw [Fin.sum_univ_two]; simp only [Pi.zero_apply, mul_zero, add_zero]; rw [hx0]; ring
  have hlin_q : ∑ i : Fin 2, (g i + lam * (0 : Fin 2 → ℝ) i) * q.weights i =
      g 0 + (g 1 - g 0) * r := by
    rw [Fin.sum_univ_two]; simp only [Pi.zero_apply, mul_zero, add_zero]; rw [hq0]; ring
  rw [hlin_x, hlin_q, fin2_quad_inner_eq H x xNext, fin2_quad_inner_eq H x q]
  change η * (g 0 + (g 1 - g 0) * v) + (1 / 2 : ℝ) * (hH * (v - u) ^ 2) ≤
    η * (g 0 + (g 1 - g 0) * r) + (1 / 2 : ℝ) * (hH * (r - u) ^ 2)
  have hr0 : 0 ≤ r := q.weights_nonneg 1
  have hr1 : r ≤ 1 := q.weights_apply_le_one 1
  have hlin_term : 0 ≤ (r - v) * (η * (g 1 - g 0) + hH * (v - u)) := by
    by_cases hv0 : vRaw ≤ 0
    · have hvz : v = 0 := by
        rw [hv_eq, min_eq_right (hv0.trans zero_le_one), max_eq_left hv0]
      have hgrad : 0 ≤ η * (g 1 - g 0) + hH * (v - u) := by
        rw [hvz, zero_sub]
        have h1 : hH * vRaw ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH_pos.le hv0
        have h2 : hH * vRaw = hH * u - η * (g 1 - g 0) := by
          dsimp [vRaw]; rw [mul_sub, mul_div_cancel₀ _ hH_pos.ne']
        linarith
      exact mul_nonneg (by linarith) hgrad
    · by_cases hv1 : 1 ≤ vRaw
      · have hvo : v = 1 := by
          rw [hv_eq, min_eq_left hv1, max_eq_right zero_le_one]
        have hgrad : η * (g 1 - g 0) + hH * (v - u) ≤ 0 := by
          rw [hvo]
          have h1 : hH ≤ hH * vRaw := le_mul_of_one_le_right hH_pos.le hv1
          have h2 : hH * vRaw = hH * u - η * (g 1 - g 0) := by
            dsimp [vRaw]; rw [mul_sub, mul_div_cancel₀ _ hH_pos.ne']
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hgrad
      · push Not at hv0 hv1
        have hvm : v = vRaw := by
          rw [hv_eq, min_eq_right hv1.le, max_eq_right hv0.le]
        have hgrad : η * (g 1 - g 0) + hH * (v - u) = 0 := by
          rw [hvm]
          have h3 : hH * (vRaw - u) = -(η * (g 1 - g 0)) := by
            have hsub : vRaw - u = -(η * (g 1 - g 0) / hH) := by dsimp [vRaw]; ring
            rw [hsub, mul_neg, mul_div_cancel₀ _ hH_pos.ne']
          linarith
        rw [hgrad, mul_zero]
  have hquad_nn : 0 ≤ (hH / 2) * (r - v) ^ 2 := by positivity
  linarith

/-! ### Appendix E: Second-order quadratic drift witness -/

/-- Exact quadratic stress-drift scaling witness (`\label{app:secondorder}`, `main.tex:1058`):
for `H = α I`, `g = 0`, `σ = ![1, -1]`, and `λ = κ √ε`,
`η ⟨g + λ σ, H⁻¹ (g + λ σ)⟩ = (2 η κ² / α) ε`. -/
theorem ons_second_order_drift_quadratic_witness {α η κ ε : ℝ}
    (hα : 0 < α) (hη : 0 < η) (hε : 0 ≤ ε) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := α • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let g : Fin 2 → ℝ := 0
    let σ : Fin 2 → ℝ := ![1, -1]
    let lam : ℝ := κ * Real.sqrt ε
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    η * inner ℝ (e (fun i ↦ g i + lam * σ i))
        (H⁻¹.toEuclideanLin (e (fun i ↦ g i + lam * σ i))) =
      (2 * η * κ ^ 2 / α) * ε := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 2) ℝ := α • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let σ : Fin 2 → ℝ := ![1, -1]
  let lam : ℝ := κ * Real.sqrt ε
  have hHinv : H⁻¹ = α⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    let k : ℝˣ := Units.mk0 α hα.ne'
    dsimp only [H]
    rw [show α • (1 : Matrix (Fin 2) (Fin 2) ℝ) = k • 1 from (Units.smul_def k 1).symm,
      Matrix.inv_smul' 1 k (by simp), inv_one, Units.smul_def]
    rfl
  have hid : ∀ z : EuclideanSpace ℝ (Fin 2),
      inner ℝ z (H⁻¹.toEuclideanLin z) = α⁻¹ * ∑ i : Fin 2, (z.ofLp i) ^ 2 := fun z ↦ by
    rw [hHinv]
    have hsmul : (α⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z = α⁻¹ • z := by
      ext i
      change (∑ j : Fin 2, (α⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * z.ofLp j) = α⁻¹ * z.ofLp i
      simp [Matrix.one_apply]
    rw [hsmul, inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  rw [hid]
  change η * (α⁻¹ * ∑ i : Fin 2, ((0 : Fin 2 → ℝ) i + lam * σ i) ^ 2) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Pi.zero_apply, zero_add, σ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_neg, neg_sq]
  dsimp only [lam]
  rw [mul_pow, Real.sq_sqrt hε]
  field_simp [hα.ne']
  ring

/-! ### Static `Ω(log T)` lower bound for strongly-convex ONS -/

private noncomputable def onsAltStepSize (α η : ℝ) (t : ℕ) : ℝ :=
  η / (2 * α + η * ((t : ℝ) + 1))

private noncomputable def onsAltWeight (α η : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | t + 1 =>
      let s := onsAltStepSize α η t
      (1 - s) * onsAltWeight α η t + s * (if Even t then 1 else 0)

private lemma onsAltStepSize_mem {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (t : ℕ) :
    0 < onsAltStepSize α η t ∧ onsAltStepSize α η t < 1 := by
  have hden : η < 2 * α + η * ((t : ℝ) + 1) := by nlinarith
  have hden_pos : 0 < 2 * α + η * ((t : ℝ) + 1) := by positivity
  exact ⟨div_pos hη hden_pos, (div_lt_one hden_pos).mpr hden⟩

private lemma onsAltWeight_mem {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (t : ℕ) :
    onsAltWeight α η t ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | zero => simp [onsAltWeight]; norm_num
  | succ t ih =>
    obtain ⟨hs0, hs1⟩ := onsAltStepSize_mem hα hη t
    have h1ms : 0 ≤ 1 - onsAltStepSize α η t := sub_nonneg.mpr hs1.le
    have hb0 : 0 ≤ (if Even t then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hb1 : (if Even t then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    dsimp [onsAltWeight]
    exact ⟨by nlinarith [ih.1, hs0, h1ms, hb0], by nlinarith [ih.2, hs0, h1ms, hb1]⟩

private lemma onsAltWeight_even_odd {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (k : ℕ) :
    onsAltWeight α η (2 * k) = 1 / 2 ∧
      onsAltWeight α η (2 * k + 1) = 1 / 2 + onsAltStepSize α η (2 * k) / 2 := by
  induction k with
  | zero =>
    have hw0 : onsAltWeight α η 0 = 1 / 2 := rfl
    refine ⟨hw0, ?_⟩
    change (1 - onsAltStepSize α η 0) * onsAltWeight α η 0 +
      onsAltStepSize α η 0 * (if Even 0 then 1 else 0) = _
    rw [hw0, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨0, rfl⟩ h)]; ring
  | succ k ih =>
    have hodd : ¬ Even (2 * k + 1) := fun ⟨m, hm⟩ ↦ by omega
    have hw_odd : onsAltWeight α η (2 * k + 1) = 1 / 2 + onsAltStepSize α η (2 * k) / 2 := ih.2
    have hden0 : 2 * α + η * (((2 * k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hden1 : 2 * α + η * (((2 * k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hprod : (1 - onsAltStepSize α η (2 * k + 1)) * (1 + onsAltStepSize α η (2 * k)) = 1 := by
      dsimp [onsAltStepSize]
      push_cast
      field_simp [hden0, hden1]
      linarith
    have hw_next : onsAltWeight α η (2 * (k + 1)) = 1 / 2 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      change (1 - onsAltStepSize α η (2 * k + 1)) * onsAltWeight α η (2 * k + 1) +
        onsAltStepSize α η (2 * k + 1) * (if Even (2 * k + 1) then 1 else 0) = 1 / 2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), hw_odd, mul_zero, add_zero]
      linarith [hprod]
    refine ⟨hw_next, ?_⟩
    change (1 - onsAltStepSize α η (2 * (k + 1))) * onsAltWeight α η (2 * (k + 1)) +
      onsAltStepSize α η (2 * (k + 1)) * (if Even (2 * (k + 1)) then 1 else 0) = _
    rw [hw_next, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨k + 1, by ring⟩ h)]; ring

/-- Zero-drift `Ω(log T)` static-regret lower bound for strongly-convex Trust-Decayed ONS
(`\label{thm:ons}`, `main.tex:540-546`): even with `D t ≡ Measure.dirac ()`
(`klDriftPathLength = 0`) and static comparator `u = uniformSimplex 2`,
`O(log d + ∑ √ε_t)` bounds fail. -/
theorem ons_static_regret_log_T_lower_bound :
    ∀ {α η κ : ℝ}, 0 < α → 0 < η → 0 ≤ κ → ∀ C₀ C₁ : ℝ,
      ∃ (T : ℕ) (D : ℕ → Measure Unit) (f : ℕ → StdSimplex ℝ (Fin 2) → ℝ)
        (grad : ℕ → StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
        (σ : ℕ → Fin 2 → ℝ) (x : ℕ → StdSimplex ℝ (Fin 2)) (u : StdSimplex ℝ (Fin 2)),
        1 ≤ T ∧ (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
        klDriftPathLength D T = 0 ∧
        (∀ t x y, |f t x - f t y| ≤ 2 * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
        (∀ t x y, f t x - f t y ≤
          (∑ i : Fin 2, grad t x i * (x.weights i - y.weights i)) -
            ((1 / 2 : ℝ) / 2) * ∑ i : Fin 2, (x.weights i - y.weights i) ^ 2) ∧
        (∀ t x y, f t x - f t y ≤
          (∑ i : Fin 2, grad t x i * (x.weights i - y.weights i)) -
            ((1 / 2 : ℝ) / 2) * (∑ i : Fin 2, grad t x i * (x.weights i - y.weights i)) ^ 2) ∧
        (∀ t x, ∑ i : Fin 2, (grad t x i) ^ 2 ≤ 1 ^ 2) ∧
        (∀ t i, |σ t i| ≤ 0) ∧
        x 0 = uniformSimplex 2 ∧
        (∀ t : ℕ, IsTdOnsStep
          ((α + η * (1 / 2) * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (x t) (x (t + 1)) (grad t (x t)) (σ t) η
          (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1)))) ∧
        C₀ * Real.log (2 : ℝ) +
          C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          Optimization.dynamicRegret f x (fun _ ↦ u) T := by
  intro α η κ hα hη _ C₀ C₁
  let c : ℝ := α / η + 1
  have hc_pos : 0 < c := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (c * Real.exp (8 * (|C₀| * Real.log 2 + 1)))
  have hK_pos : 1 ≤ K := by
    have hexp1 : 1 ≤ Real.exp (8 * (|C₀| * Real.log 2 + 1)) :=
      Real.one_le_exp (by positivity [Real.log_nonneg one_le_two])
    have hc1 : (1 : ℝ) < c := by dsimp [c]; linarith [div_pos hα hη]
    have hlt : (1 : ℝ) < (K : ℝ) := (by nlinarith : (1 : ℝ) < c * Real.exp _).trans hK
    exact_mod_cast hlt.le
  let T : ℕ := 2 * K
  let D : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
  let b : ℕ → ℝ := fun t ↦ if Even t then 1 else 0
  let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun t z ↦
    (1 / 4 : ℝ) * ((z.weights 1 - b t) ^ 2 + (z.weights 0 - (1 - b t)) ^ 2)
  let grad : ℕ → StdSimplex ℝ (Fin 2) → Fin 2 → ℝ := fun t z ↦
    ![(z.weights 0 - (1 - b t)) / 2, (z.weights 1 - b t) / 2]
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let x : ℕ → StdSimplex ℝ (Fin 2) := fun t ↦
    mkSimplex2 (onsAltWeight α η t) (onsAltWeight_mem hα hη t).1 (onsAltWeight_mem hα hη t).2
  let u : StdSimplex ℝ (Fin 2) := uniformSimplex 2
  have hD_prob : ∀ t, IsProbabilityMeasure (D t) := fun _ ↦ inferInstance
  have hD_fin : ∀ t, klDiv (D (t + 1)) (D t) ≠ ∞ := fun _ ↦ by
    dsimp [D]; rw [klDiv_self]; exact ENNReal.zero_ne_top
  have hdrift0 : ∀ t, klDrift D t = 0 := fun _ ↦ by
    rw [klDrift_def]; dsimp [D]; rw [klDiv_self, ENNReal.toReal_zero]
  have hpath0 : klDriftPathLength D T = 0 := by
    rw [klDriftPathLength_def]; simp [hdrift0]
  have hb_mem : ∀ t, b t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    dsimp [b]; split_ifs <;> norm_num
  have hlip : ∀ t x y, |f t x - f t y| ≤ 2 * ∑ i : Fin 2, |x.weights i - y.weights i| :=
    fun t z y ↦ by
      have hb := hb_mem t
      have hfactor : f t z - f t y =
          (1 / 4 : ℝ) * ((z.weights 1 - y.weights 1) * (z.weights 1 + y.weights 1 - 2 * b t) +
            (z.weights 0 - y.weights 0) * (z.weights 0 + y.weights 0 - 2 * (1 - b t))) := by
        dsimp [f]; ring
      have hbd1 : |z.weights 1 + y.weights 1 - 2 * b t| ≤ 2 := abs_le.mpr
        ⟨by linarith [z.weights_nonneg 1, y.weights_nonneg 1, hb.2],
         by linarith [z.weights_apply_le_one 1, y.weights_apply_le_one 1, hb.1]⟩
      have hbd0 : |z.weights 0 + y.weights 0 - 2 * (1 - b t)| ≤ 2 := abs_le.mpr
        ⟨by linarith [z.weights_nonneg 0, y.weights_nonneg 0, hb.1],
         by linarith [z.weights_apply_le_one 0, y.weights_apply_le_one 0, hb.2]⟩
      rw [hfactor, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), Fin.sum_univ_two]
      have h1 : |(z.weights 1 - y.weights 1) * (z.weights 1 + y.weights 1 - 2 * b t) +
            (z.weights 0 - y.weights 0) * (z.weights 0 + y.weights 0 - 2 * (1 - b t))| ≤
          |z.weights 1 - y.weights 1| * 2 + |z.weights 0 - y.weights 0| * 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hbd1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hbd0 (abs_nonneg _))
      linarith [abs_nonneg (z.weights 0 - y.weights 0), abs_nonneg (z.weights 1 - y.weights 1)]
  have hsc : ∀ t z y, f t z - f t y ≤
      (∑ i : Fin 2, grad t z i * (z.weights i - y.weights i)) -
        ((1 / 2 : ℝ) / 2) * ∑ i : Fin 2, (z.weights i - y.weights i) ^ 2 := fun t z y ↦ by
    dsimp [f, grad]; rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp
    linarith [sq_nonneg (z.weights 0 - y.weights 0), sq_nonneg (z.weights 1 - y.weights 1)]
  have hg_sq : ∀ t z, ∑ i : Fin 2, (grad t z i) ^ 2 ≤ 1 ^ 2 := fun t z ↦ by
    have hz0 := z.weights_nonneg 0; have hz1 := z.weights_nonneg 1
    have hz0' := z.weights_apply_le_one 0; have hz1' := z.weights_apply_le_one 1
    have hb0 := (hb_mem t).1; have hb1 := (hb_mem t).2
    dsimp [grad]; rw [Fin.sum_univ_two]; simp
    have h0 : (z.weights 0 - (1 - b t)) ^ 2 ≤ 1 := by nlinarith
    have h1 : (z.weights 1 - b t) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hexp : ∀ t z y, f t z - f t y ≤
      (∑ i : Fin 2, grad t z i * (z.weights i - y.weights i)) -
        ((1 / 2 : ℝ) / 2) * (∑ i : Fin 2, grad t z i * (z.weights i - y.weights i)) ^ 2 :=
    fun t z y ↦ by
      have hcs : (∑ i : Fin 2, grad t z i * (z.weights i - y.weights i)) ^ 2 ≤
          (∑ i : Fin 2, (grad t z i) ^ 2) * ∑ i : Fin 2, (z.weights i - y.weights i) ^ 2 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        nlinarith [sq_nonneg (grad t z 0 * (z.weights 1 - y.weights 1) -
          grad t z 1 * (z.weights 0 - y.weights 0))]
      have h1 : (∑ i : Fin 2, grad t z i * (z.weights i - y.weights i)) ^ 2 ≤
          ∑ i : Fin 2, (z.weights i - y.weights i) ^ 2 := by
        calc _ ≤ (∑ i : Fin 2, (grad t z i) ^ 2) * ∑ i : Fin 2, (z.weights i - y.weights i) ^ 2 :=
              hcs
          _ ≤ 1 ^ 2 * ∑ i : Fin 2, (z.weights i - y.weights i) ^ 2 :=
              mul_le_mul_of_nonneg_right (hg_sq t z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = _ := by ring
      linarith [hsc t z y]
  have hx0 : x 0 = uniformSimplex 2 := by
    ext i; fin_cases i <;> simp [x, mkSimplex2, onsAltWeight,
      uniformSimplex_weights_apply]; norm_num
  have hons : ∀ t : ℕ, IsTdOnsStep
      ((α + η * (1 / 2) * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (x t) (x (t + 1)) (grad t (x t)) (σ t) η
      (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) := fun t ↦ by
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      (α + η * (1 / 2) * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hH_eq : H 0 0 - H 0 1 - H 1 0 + H 1 1 = 2 * α + η * ((t : ℝ) + 1) := by
      simp [H]; ring
    have hH_pos : 0 < H 0 0 - H 0 1 - H 1 0 + H 1 1 := by rw [hH_eq]; positivity
    have hx_w : ∀ r : ℕ, (x r).weights 1 = onsAltWeight α η r ∧
        (x r).weights 0 = 1 - onsAltWeight α η r := fun r ↦
      ⟨(mkSimplex2_weights (onsAltWeight_mem hα hη r).1 (onsAltWeight_mem hα hη r).2).2,
       (mkSimplex2_weights (onsAltWeight_mem hα hη r).1 (onsAltWeight_mem hα hη r).2).1⟩
    have hg_diff : grad t (x t) 1 - grad t (x t) 0 = onsAltWeight α η t - b t := by
      dsimp [grad]; simp [(hx_w t).1, (hx_w t).2]; ring
    have hraw : (x t).weights 1 - η * (grad t (x t) 1 - grad t (x t) 0) /
        (H 0 0 - H 0 1 - H 1 0 + H 1 1) = onsAltWeight α η (t + 1) := by
      rw [(hx_w t).1, hg_diff, hH_eq]
      dsimp [onsAltWeight, onsAltStepSize, b]
      ring
    have hclip : (x (t + 1)).weights 1 = max 0 (min 1 ((x t).weights 1 -
        η * (grad t (x t) 1 - grad t (x t) 0) / (H 0 0 - H 0 1 - H 1 0 + H 1 1))) := by
      rw [hraw, (hx_w (t + 1)).1, min_eq_right (onsAltWeight_mem hα hη (t + 1)).2,
        max_eq_right (onsAltWeight_mem hα hη (t + 1)).1]
    exact fin2_ons_step H hH_pos (x t) (x (t + 1)) (grad t (x t)) η _ hclip
  have hlog_sum : (1 / 8 : ℝ) * Real.log ((c + (K : ℝ)) / c) ≤
      Optimization.dynamicRegret f x (fun _ ↦ u) T := by
    have hpair : ∀ k : ℕ, (1 / 4 : ℝ) * onsAltStepSize α η (2 * k) ≤
        (f (2 * k) (x (2 * k)) - f (2 * k) u) +
          (f (2 * k + 1) (x (2 * k + 1)) - f (2 * k + 1) u) := fun k ↦ by
      obtain ⟨hev, hodd⟩ := onsAltWeight_even_odd hα hη k
      have hx_even : x (2 * k) = u := by
        ext i; fin_cases i <;> simp [x, mkSimplex2, hev, u, uniformSimplex_weights_apply]; norm_num
      have hno : ¬ Even (2 * k + 1) := fun ⟨m, hm⟩ ↦ by omega
      have hfu : f (2 * k + 1) u = 1 / 8 := by
        dsimp [f, b, u]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno)]
        simp [uniformSimplex_weights_apply]; norm_num
      have hfx : f (2 * k + 1) (x (2 * k + 1)) =
          (1 / 2 : ℝ) * (1 / 2 + onsAltStepSize α η (2 * k) / 2) ^ 2 := by
        have hx' := mkSimplex2_weights (onsAltWeight_mem hα hη (2 * k + 1)).1
          (onsAltWeight_mem hα hη (2 * k + 1)).2
        dsimp [f, b, x]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hno), hx'.1, hx'.2, hodd]; ring
      rw [hx_even, sub_self, zero_add, hfx, hfu]
      nlinarith [sq_nonneg (onsAltStepSize α η (2 * k))]
    have hlog_step : ∀ k : ℕ, Real.log ((c + (k : ℝ) + 1) / (c + (k : ℝ))) ≤
        2 * onsAltStepSize α η (2 * k) := fun k ↦ by
      have hck : 0 < c + (k : ℝ) := by positivity
      have hck1 : 0 < c + (k : ℝ) + 1 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hck1 hck)
      have hdiff : (c + (k : ℝ) + 1) / (c + (k : ℝ)) - 1 = (c + (k : ℝ))⁻¹ := by
        field_simp [hck.ne']; ring
      have hs_lb : (c + (k : ℝ))⁻¹ ≤ 2 * onsAltStepSize α η (2 * k) := by
        dsimp [onsAltStepSize, c]
        have hden : 0 < 2 * α + η * (((2 * k : ℕ) : ℝ) + 1) := by positivity
        rw [inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ hck hden]
        push_cast; nlinarith [div_mul_cancel₀ α hη.ne']
      linarith
    have htele : ∑ k ∈ Finset.range K, Real.log ((c + (k : ℝ) + 1) / (c + (k : ℝ))) =
        Real.log ((c + (K : ℝ)) / c) := by
      have hdiv : ∀ k : ℕ, Real.log ((c + (k : ℝ) + 1) / (c + (k : ℝ))) =
          Real.log (c + ((k + 1 : ℕ) : ℝ)) - Real.log (c + (k : ℝ)) := fun k ↦ by
        rw [Real.log_div (by positivity) (by positivity)]; push_cast; ring_nf
      simp_rw [hdiv]
      rw [Finset.sum_range_sub (fun k ↦ Real.log (c + (k : ℝ))) K, Nat.cast_zero, add_zero,
        Real.log_div (by positivity) hc_pos.ne']
    have hsum_even_odd : ∀ N : ℕ, Optimization.dynamicRegret f x (fun _ ↦ u) (2 * N) =
        ∑ k ∈ Finset.range N, ((f (2 * k) (x (2 * k)) - f (2 * k) u) +
          (f (2 * k + 1) (x (2 * k + 1)) - f (2 * k + 1) u)) := fun N ↦ by
      rw [Optimization.dynamicRegret_def]
      induction N with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
    rw [hsum_even_odd K]
    have h1 : Real.log ((c + (K : ℝ)) / c) ≤
        ∑ k ∈ Finset.range K, (2 * onsAltStepSize α η (2 * k)) :=
      htele ▸ Finset.sum_le_sum fun k _ ↦ hlog_step k
    have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hpair k
    have h3 : (1 / 8 : ℝ) * ∑ k ∈ Finset.range K, (2 * onsAltStepSize α η (2 * k)) =
        ∑ k ∈ Finset.range K, (1 / 4 : ℝ) * onsAltStepSize α η (2 * k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  refine ⟨T, D, f, grad, σ, x, u, by omega, hD_prob, hD_fin, hpath0, hlip, hsc, hexp, hg_sq,
    fun _ _ ↦ by simp [σ], hx0, hons, ?_⟩
  simp only [hdrift0, Real.sqrt_zero, Finset.sum_const_zero, mul_zero, add_zero]
  have hC0 : C₀ * Real.log 2 ≤ |C₀| * Real.log 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C₀) (Real.log_nonneg one_le_two)
  have hlog_gt : 8 * (|C₀| * Real.log 2 + 1) < Real.log ((c + (K : ℝ)) / c) := by
    rw [← Real.log_exp (8 * (|C₀| * Real.log 2 + 1))]
    exact Real.log_lt_log (Real.exp_pos _) ((lt_div_iff₀ hc_pos).mpr (by linarith [hK, hc_pos]))
  linarith

/-! ### Dynamic `Ω(T)` lower bound for exp-concave and strongly-convex ONS -/

private noncomputable def onsSwitchEll (x : StdSimplex ℝ (Fin 2)) (b : Bool) : ℝ :=
  if b then (1 / 16 : ℝ) * (x.weights 0 - x.weights 1 + 3) ^ 2
  else (1 / 16 : ℝ) * (x.weights 1 - x.weights 0 + 3) ^ 2

private noncomputable def onsSwitchGrad (m t : ℕ) (x : StdSimplex ℝ (Fin 2)) : Fin 2 → ℝ :=
  if t < m then
    ![(2 * (x.weights 0 - x.weights 1) - 3) / 16, (2 * (x.weights 1 - x.weights 0) + 3) / 16]
  else
    ![(2 * (x.weights 0 - x.weights 1) + 3) / 16, (2 * (x.weights 1 - x.weights 0) - 3) / 16]

private lemma onsSwitchGrad_diff (m t : ℕ) (x : StdSimplex ℝ (Fin 2)) :
    onsSwitchGrad m t x 1 - onsSwitchGrad m t x 0 =
      if t < m then (4 * x.weights 1 + 1) / 8 else -(5 - 4 * x.weights 1) / 8 := by
  have hx := x.total_of_fintype; rw [Fin.sum_univ_two] at hx
  dsimp [onsSwitchGrad]
  split_ifs <;> simp <;> linarith

private lemma onsSwitch_expectedLoss_eq (m t : ℕ) (x : StdSimplex ℝ (Fin 2)) :
    let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
    let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
    let D : ℕ → Measure Bool := fun s ↦ if s < m then p0.toMeasure else p1.toMeasure
    expectedLoss onsSwitchEll (D t) x =
      if t < m then (1 / 16 : ℝ) * ((x.weights 1 - x.weights 0) ^ 2 +
          3 * (x.weights 1 - x.weights 0) + 9)
      else (1 / 16 : ℝ) * ((x.weights 1 - x.weights 0) ^ 2 -
          3 * (x.weights 1 - x.weights 0) + 9) := by
  have hp0 := twoPointBoolPMF_real (p := 1 / 4) (by norm_num) (by norm_num)
  have hp1 := twoPointBoolPMF_real (p := 3 / 4) (by norm_num) (by norm_num)
  dsimp only
  rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  by_cases ht : t < m
  · simp only [ht, ↓reduceIte, smul_eq_mul]
    rw [hp0.1, hp0.2]
    dsimp [onsSwitchEll]; ring
  · simp only [ht, ↓reduceIte, smul_eq_mul]
    rw [hp1.1, hp1.2]
    dsimp [onsSwitchEll]; ring

private lemma onsSwitch_loss_props (m : ℕ) :
    let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
    let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
    let D : ℕ → Measure Bool := fun s ↦ if s < m then p0.toMeasure else p1.toMeasure
    let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
      fun s ↦ if s < m then StdSimplex.single 0 else StdSimplex.single 1
    (∀ x, Measurable (onsSwitchEll x)) ∧
      (∀ x z, onsSwitchEll x z ∈ Icc (0 : ℝ) 1) ∧
      (∀ t x y, |expectedLoss onsSwitchEll (D t) x - expectedLoss onsSwitchEll (D t) y| ≤
        1 * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
      (∀ t x u, expectedLoss onsSwitchEll (D t) x - expectedLoss onsSwitchEll (D t) u ≤
        (∑ i : Fin 2, onsSwitchGrad m t x i * (x.weights i - u.weights i)) -
          ((1 / 4 : ℝ) / 2) * ∑ i : Fin 2, (x.weights i - u.weights i) ^ 2) ∧
      (∀ t x u, expectedLoss onsSwitchEll (D t) x - expectedLoss onsSwitchEll (D t) u ≤
        (∑ i : Fin 2, onsSwitchGrad m t x i * (x.weights i - u.weights i)) -
          ((1 : ℝ) / 2) * (∑ i : Fin 2, onsSwitchGrad m t x i * (x.weights i - u.weights i)) ^ 2) ∧
      (∀ t x, ∑ i : Fin 2, (onsSwitchGrad m t x i) ^ 2 ≤ 1 ^ 2) ∧
      (∀ t, IsMinOn (expectedLoss onsSwitchEll (D t)) Set.univ (xStar t)) ∧
      (∀ t x, m ≤ t → x.weights 1 ≤ 3 / 4 →
        (1 / 32 : ℝ) ≤
          expectedLoss onsSwitchEll (D t) x - expectedLoss onsSwitchEll (D t) (xStar t)) := by
  dsimp only
  let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
  let D : ℕ → Measure Bool := fun s ↦ if s < m then p0.toMeasure else p1.toMeasure
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun s ↦ if s < m then StdSimplex.single 0 else StdSimplex.single 1
  have hz_mem : ∀ x : StdSimplex ℝ (Fin 2), x.weights 1 - x.weights 0 ∈ Icc (-1 : ℝ) 1 := fun x ↦ by
    have h0 := x.weights_nonneg 0; have h1 := x.weights_nonneg 1
    have hsum := x.total_of_fintype; rw [Fin.sum_univ_two] at hsum; exact ⟨by linarith, by linarith⟩
  have hexact : ∀ t x u, expectedLoss onsSwitchEll (D t) x - expectedLoss onsSwitchEll (D t) u =
      (∑ i : Fin 2, onsSwitchGrad m t x i * (x.weights i - u.weights i)) -
        (1 / 16 : ℝ) * ((x.weights 1 - x.weights 0) - (u.weights 1 - u.weights 0)) ^ 2 :=
    fun t x u ↦ by
      rw [onsSwitch_expectedLoss_eq m t x, onsSwitch_expectedLoss_eq m t u, Fin.sum_univ_two]
      dsimp [onsSwitchGrad]; split_ifs <;> simp <;> ring
  have hgrad_sq : ∀ t x, ∑ i : Fin 2, (onsSwitchGrad m t x i) ^ 2 ≤ 1 ^ 2 := fun t x ↦ by
    have hzx := hz_mem x; rw [Fin.sum_univ_two]; dsimp [onsSwitchGrad]
    split_ifs <;> simp <;> nlinarith [hzx.1, hzx.2]
  refine ⟨fun _ ↦ measurable_of_finite _, fun x z ↦ ?_, fun t x y ↦ ?_, fun t x u ↦ ?_,
    fun t x u ↦ ?_, hgrad_sq, fun t x _ ↦ ?_, fun t x ht hxw ↦ ?_⟩
  · have h0 := x.weights_nonneg 0; have h1 := x.weights_nonneg 1
    have hsum := x.total_of_fintype; rw [Fin.sum_univ_two] at hsum
    cases z <;> dsimp [onsSwitchEll] <;> constructor <;> nlinarith
  · have hzx := hz_mem x; have hzy := hz_mem y
    rw [onsSwitch_expectedLoss_eq m t x, onsSwitch_expectedLoss_eq m t y, Fin.sum_univ_two, one_mul]
    let zx := x.weights 1 - x.weights 0; let zy := y.weights 1 - y.weights 0
    have hz_abs : |zx - zy| ≤ |x.weights 0 - y.weights 0| + |x.weights 1 - y.weights 1| := by
      have hid : zx - zy = (x.weights 1 - y.weights 1) - (x.weights 0 - y.weights 0) := by
        dsimp [zx, zy]; ring
      rw [hid, add_comm]; exact abs_sub _ _
    have hfac : expectedLoss onsSwitchEll (D t) x - expectedLoss onsSwitchEll (D t) y =
        (zx - zy) * ((zx + zy + if t < m then (3 : ℝ) else -3) / 16) := by
      rw [onsSwitch_expectedLoss_eq m t x, onsSwitch_expectedLoss_eq m t y]
      dsimp [zx, zy]; split_ifs <;> ring
    have hbd : |(zx + zy + if t < m then (3 : ℝ) else -3) / 16| ≤ 1 := by
      rw [abs_le]; split_ifs <;> constructor <;> linarith [hzx.1, hzx.2, hzy.1, hzy.2]
    rw [← onsSwitch_expectedLoss_eq m t x, ← onsSwitch_expectedLoss_eq m t y, hfac, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hbd).trans hz_abs
  · have hx := x.total_of_fintype; have hu := u.total_of_fintype
    rw [Fin.sum_univ_two] at hx hu
    have hx0 : x.weights 0 = 1 - x.weights 1 := by linarith
    have hu0 : u.weights 0 = 1 - u.weights 1 := by linarith
    rw [hexact t x u, show ((1 / 4 : ℝ) / 2) * ∑ i : Fin 2, (x.weights i - u.weights i) ^ 2 =
      (1 / 16 : ℝ) * ((x.weights 1 - x.weights 0) - (u.weights 1 - u.weights 0)) ^ 2 by
      rw [Fin.sum_univ_two, hx0, hu0]; ring]
  · have hzx := hz_mem x; have hx := x.total_of_fintype; have hu := u.total_of_fintype
    rw [Fin.sum_univ_two] at hx hu
    have hx0 : x.weights 0 = 1 - x.weights 1 := by linarith
    have hu0 : u.weights 0 = 1 - u.weights 1 := by linarith
    let g1 := if t < m then (2 * (x.weights 1 - x.weights 0) + 3) / 16
      else (2 * (x.weights 1 - x.weights 0) - 3) / 16
    have hinner : ∑ i : Fin 2, onsSwitchGrad m t x i * (x.weights i - u.weights i) =
        g1 * ((x.weights 1 - x.weights 0) - (u.weights 1 - u.weights 0)) := by
      rw [Fin.sum_univ_two]; dsimp [onsSwitchGrad, g1]
      split_ifs <;> simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> [rw [hx0, hu0]; rw [hx0, hu0]] <;> ring
    rw [hexact t x u, hinner]
    have hcoef : g1 ^ 2 ≤ 1 / 8 := by dsimp [g1]; split_ifs <;> nlinarith [hzx.1, hzx.2]
    have hle := mul_le_mul_of_nonneg_right hcoef
      (sq_nonneg ((x.weights 1 - x.weights 0) - (u.weights 1 - u.weights 0)))
    rw [mul_pow]; linarith
  · change expectedLoss onsSwitchEll (D t) (xStar t) ≤ expectedLoss onsSwitchEll (D t) x
    have hzx := hz_mem x; rw [onsSwitch_expectedLoss_eq m t (xStar t),
      onsSwitch_expectedLoss_eq m t x]
    by_cases ht : t < m
    · simp only [ht, ↓reduceIte, xStar, StdSimplex.weights_single, Finsupp.single_eq_same,
        ne_eq, one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne]; nlinarith [hzx.1]
    · simp only [ht, ↓reduceIte, xStar, StdSimplex.weights_single, Finsupp.single_eq_same,
        ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne]; nlinarith [hzx.2]
  · have hnt : ¬ t < m := by omega
    have hsum := x.total_of_fintype; rw [Fin.sum_univ_two] at hsum
    rw [onsSwitch_expectedLoss_eq m t x, onsSwitch_expectedLoss_eq m t (xStar t)]
    simp only [hnt, ↓reduceIte, xStar, StdSimplex.weights_single, Finsupp.single_eq_same,
      ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne]; nlinarith

private noncomputable def onsExpState (α η : ℝ) (m : ℕ) : ℕ → ℝ × ℝ
  | 0 => (1 / 2, 2 * α)
  | t + 1 =>
      let (w, hPre) := onsExpState α η m t
      let gd := if t < m then (4 * w + 1) / 8 else -(5 - 4 * w) / 8
      let hH := hPre + η * gd ^ 2
      (max 0 (min 1 (w - η * gd / hH)), hH)

private lemma onsExpState_mem {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (m t : ℕ) :
    (onsExpState α η m t).1 ∈ Icc (0 : ℝ) 1 ∧ 0 < (onsExpState α η m t).2 := by
  induction t with
  | zero => dsimp [onsExpState]; exact ⟨⟨by norm_num, by norm_num⟩, by positivity⟩
  | succ t ih =>
    dsimp [onsExpState]
    have hH : 0 < (onsExpState α η m t).2 +
        η * (if t < m then (4 * (onsExpState α η m t).1 + 1) / 8
          else -(5 - 4 * (onsExpState α η m t).1) / 8) ^ 2 := by
      have := ih.2; positivity
    exact ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hH⟩

private lemma onsExpState_hH_eq {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (m t : ℕ) :
    let x_exp : ℕ → StdSimplex ℝ (Fin 2) := fun s ↦ mkSimplex2 (onsExpState α η m s).1
      (onsExpState_mem hα hη m s).1.1 (onsExpState_mem hα hη m s).1.2
    let H := onsDesignMatrix α (η * 1) (fun s ↦ onsSwitchGrad m s (x_exp s)) t
    H 0 0 - H 0 1 - H 1 0 + H 1 1 = (onsExpState α η m (t + 1)).2 := by
  dsimp only
  let x_exp : ℕ → StdSimplex ℝ (Fin 2) := fun s ↦ mkSimplex2 (onsExpState α η m s).1
    (onsExpState_mem hα hη m s).1.1 (onsExpState_mem hα hη m s).1.2
  let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    (η * 1) • Matrix.vecMulVec (onsSwitchGrad m s (x_exp s)) (onsSwitchGrad m s (x_exp s))
  let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun N ↦ α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + ∑ s ∈ Finset.range N, M s
  have hsum : ∀ N : ℕ, A N 0 0 - A N 0 1 - A N 1 0 + A N 1 1 = (onsExpState α η m N).2 := fun N ↦ by
    induction N with
    | zero => simp [A, onsExpState]; ring
    | succ k ih =>
      have hA : A (k + 1) = A k + M k := by
        dsimp [A]; rw [Finset.sum_range_succ, add_assoc]
      have hx1 : (x_exp k).weights 1 = (onsExpState α η m k).1 :=
        (mkSimplex2_weights (onsExpState_mem hα hη m k).1.1 (onsExpState_mem hα hη m k).1.2).2
      have hgd : onsSwitchGrad m k (x_exp k) 1 - onsSwitchGrad m k (x_exp k) 0 =
          if k < m then (4 * (onsExpState α η m k).1 + 1) / 8
          else -(5 - 4 * (onsExpState α η m k).1) / 8 := by rw [onsSwitchGrad_diff, hx1]
      have hM : M k 0 0 - M k 0 1 - M k 1 0 + M k 1 1 =
          η * (onsSwitchGrad m k (x_exp k) 1 - onsSwitchGrad m k (x_exp k) 0) ^ 2 := by
        simp only [M, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]; ring
      rw [hA]; simp only [Matrix.add_apply]; dsimp [onsExpState]; rw [← ih, ← hgd]
      linarith [hM]
  rw [onsDesignMatrix_def]; exact hsum (t + 1)

private lemma onsExpState_hH_ge_m {α η : ℝ} (hα : 0 < α) (hη : 0 < η) (m j : ℕ) :
    (m : ℝ) * η / 64 ≤ (onsExpState α η m (m + j + 1)).2 := by
  have hmono : ∀ t : ℕ, (onsExpState α η m t).2 ≤ (onsExpState α η m (t + 1)).2 := fun t ↦ by
    dsimp [onsExpState]; linarith [mul_nonneg hη.le (sq_nonneg
      (if t < m then (4 * (onsExpState α η m t).1 + 1) / 8
      else -(5 - 4 * (onsExpState α η m t).1) / 8))]
  have hge_add : ∀ a b : ℕ, (onsExpState α η m a).2 ≤ (onsExpState α η m (a + b)).2 := fun a b ↦ by
    induction b with | zero => simp | succ b ih => rw [← add_assoc]; exact ih.trans (hmono _)
  have hm_lb : ∀ k ≤ m, (k : ℝ) * η / 64 ≤ (onsExpState α η m k).2 := fun k hk ↦ by
    induction k with
    | zero => dsimp [onsExpState]; rw [Nat.cast_zero, zero_mul, zero_div]; positivity
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hw0 := (onsExpState_mem hα hη m k).1.1
      have hsq : (1 / 64 : ℝ) ≤ ((4 * (onsExpState α η m k).1 + 1) / 8) ^ 2 := by nlinarith
      have hadd := mul_le_mul_of_nonneg_left hsq hη.le
      dsimp [onsExpState]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
      push_cast; linarith [ih hk_lt.le]
  exact (hm_lb m le_rfl).trans (by rw [add_assoc]; exact hge_add m (j + 1))

private lemma fin2_switch_pre_le {η : ℝ} (hη : 0 < η) (m : ℕ) (w hH : ℕ → ℝ)
    (hw0 : w 0 = 1 / 2) (hw_mem : ∀ t, w t ∈ Icc (0 : ℝ) 1) (hH_pos : ∀ t, 0 < hH t)
    (hstep : ∀ t < m, w (t + 1) = max 0 (min 1 (w t - η * ((4 * w t + 1) / 8) / hH t)))
    {t : ℕ} (ht : t ≤ m) : w t ≤ 1 / 2 := by
  induction t with
  | zero => rw [hw0]
  | succ t ih =>
    have ht_lt : t < m := Nat.lt_of_succ_le ht
    have h1 := (hw_mem t).1; have h2 := hH_pos t
    have hsub : 0 ≤ η * ((4 * w t + 1) / 8) / hH t := by positivity
    rw [hstep t ht_lt]
    exact max_le (by norm_num) ((min_le_right _ _).trans (by linarith [ih ht_lt.le]))

private lemma fin2_switch_post_le {η hPost : ℝ} (hη : 0 < η) (hhPost : 0 < hPost) (m : ℕ)
    (w hH : ℕ → ℝ) (hw_mem : ∀ t, w t ∈ Icc (0 : ℝ) 1) (hwm : w m ≤ 1 / 2)
    (hH_lb : ∀ j, hPost ≤ hH (m + j))
    (hstep : ∀ j,
      w (m + (j + 1)) = max 0 (min 1 (w (m + j) - η * (-(5 - 4 * w (m + j)) / 8) / hH (m + j))))
    (j : ℕ) : w (m + j) ≤ 1 / 2 + (j : ℝ) * (5 * η / (8 * hPost)) := by
  induction j with
  | zero => simpa using hwm
  | succ j ih =>
    have hwj := hw_mem (m + j)
    have hHj_lb := hH_lb j
    have hHj_pos : 0 < hH (m + j) := lt_of_lt_of_le hhPost hHj_lb
    have hnum : η * (5 - 4 * w (m + j)) / 8 ≤ 5 * η / 8 := by nlinarith [hwj.1]
    have hdiv : η * (5 - 4 * w (m + j)) / 8 / hH (m + j) ≤ (5 * η / 8) / hPost :=
      div_le_div₀ (by positivity) hnum hhPost hHj_lb
    have heq : (5 * η / 8) / hPost = 5 * η / (8 * hPost) := by ring
    have hrew : w (m + j) - η * (-(5 - 4 * w (m + j)) / 8) / hH (m + j) =
        w (m + j) + η * (5 - 4 * w (m + j)) / 8 / hH (m + j) := by ring
    have hnn : 0 ≤ w (m + j) + η * (5 - 4 * w (m + j)) / 8 / hH (m + j) := by
      have : 0 ≤ 5 - 4 * w (m + j) := by linarith [hwj.2]
      have : 0 ≤ η * (5 - 4 * w (m + j)) / 8 / hH (m + j) := by positivity
      linarith [hwj.1]
    rw [hstep j, hrew]
    have hmax := max_le hnn (min_le_right (1 : ℝ) _)
    push_cast; linarith

private lemma onsExpState_post_le {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m)
    (j : ℕ) : (onsExpState α η m (m + j)).1 ≤ 1 / 2 + (j : ℝ) * (40 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let w := fun t ↦ (onsExpState α η m t).1
  let hH := fun t ↦ (onsExpState α η m (t + 1)).2
  have hpre : w m ≤ 1 / 2 := fin2_switch_pre_le hη m w hH rfl
    (fun t ↦ (onsExpState_mem hα hη m t).1) (fun t ↦ (onsExpState_mem hα hη m (t + 1)).2)
    (fun t ht ↦ by dsimp [w, hH, onsExpState]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)])
    le_rfl
  have hpost := fin2_switch_post_le hη (by positivity : 0 < (m : ℝ) * η / 64) m w hH
    (fun t ↦ (onsExpState_mem hα hη m t).1) hpre (fun r ↦ onsExpState_hH_ge_m hα hη m r)
    (fun r ↦ by
      have hnot : ¬ m + r < m := by omega
      rw [show m + (r + 1) = (m + r) + 1 by omega]
      dsimp [w, hH, onsExpState]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]) j
  have heq : 5 * η / (8 * ((m : ℝ) * η / 64)) = 40 / (m : ℝ) := by
    field_simp [hη.ne', hm_pos.ne']; ring
  exact hpost.trans_eq (by rw [heq])

private noncomputable def onsScWeight (α η : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | t + 1 =>
      let w := onsScWeight α η m t
      let gd := if t < m then (4 * w + 1) / 8 else -(5 - 4 * w) / 8
      let hH := 2 * (α + η * (1 / 4 : ℝ) * ((t : ℝ) + 1))
      max 0 (min 1 (w - η * gd / hH))

private lemma onsScWeight_mem (m t : ℕ) (α η : ℝ) : onsScWeight α η m t ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | zero => dsimp [onsScWeight]; norm_num
  | succ t _ => exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma onsScWeight_post_le {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m)
    (j : ℕ) : onsScWeight α η m (m + j) ≤ 1 / 2 + (j : ℝ) * (5 / (4 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let w := onsScWeight α η m
  let hH := fun t : ℕ ↦ 2 * (α + η * (1 / 4 : ℝ) * ((t : ℝ) + 1))
  have hpre : w m ≤ 1 / 2 := fin2_switch_pre_le hη m w hH rfl
    (fun t ↦ onsScWeight_mem m t α η) (fun t ↦ by dsimp [hH]; positivity)
    (fun t ht ↦ by dsimp [w, hH, onsScWeight]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h)])
    le_rfl
  have hpost := fin2_switch_post_le hη (by positivity : 0 < (m : ℝ) * η / 2) m w hH
    (fun t ↦ onsScWeight_mem m t α η) hpre
    (fun r ↦ by dsimp [hH]; push_cast; nlinarith)
    (fun r ↦ by
      have hnot : ¬ m + r < m := by omega
      rw [show m + (r + 1) = (m + r) + 1 by omega]
      dsimp [w, hH, onsScWeight]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]) j
  have heq : 5 * η / (8 * ((m : ℝ) * η / 2)) = 5 / (4 * (m : ℝ)) := by
    field_simp [hη.ne', hm_pos.ne']; ring
  exact hpost.trans_eq (by rw [heq])

/-- Counterexample to dynamic-regret extensions of `\label{thm:ons}` and `\label{app:secondorder}`
(`main.tex:540-546`, Appendix E `1040-1065`): for all `α > 0`, `η > 0`, `κ ≥ 0`, and claimed
constants `C₀, C₁ : ℝ`, both exp-concave ONS (`onsDesignMatrix α (η * 1)`) and strongly-convex ONS
(`(α + η * (1/4) * (t + 1)) • 1`) incur `Ω(T)` dynamic regret under a single switch (`S_T ≤ 1`),
violating `O(log T + ∑ √ε_t)` and `O(log d + ∑ √ε_t)`. -/
theorem ons_dynamic_regret_counterexample :
    ∀ {α η κ : ℝ}, 0 < α → 0 < η → 0 ≤ κ → ∀ C₀ C₁ : ℝ,
      ∃ (T : ℕ) (D : ℕ → Measure Bool) (ell : StdSimplex ℝ (Fin 2) → Bool → ℝ)
        (grad : ℕ → StdSimplex ℝ (Fin 2) → Fin 2 → ℝ)
        (σ : ℕ → Fin 2 → ℝ) (x_exp x_sc xStar : ℕ → StdSimplex ℝ (Fin 2)),
        2 ≤ T ∧ (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
        klDriftPathLength D T ≤ 1 ∧
        (∀ x, Measurable (ell x)) ∧ (∀ x z, ell x z ∈ Icc (0 : ℝ) 1) ∧
        (∀ t x y, |expectedLoss ell (D t) x - expectedLoss ell (D t) y| ≤
          1 * ∑ i : Fin 2, |x.weights i - y.weights i|) ∧
        (∀ t x u, expectedLoss ell (D t) x - expectedLoss ell (D t) u ≤
          (∑ i : Fin 2, grad t x i * (x.weights i - u.weights i)) -
            ((1 / 4 : ℝ) / 2) * ∑ i : Fin 2, (x.weights i - u.weights i) ^ 2) ∧
        (∀ t x u, expectedLoss ell (D t) x - expectedLoss ell (D t) u ≤
          (∑ i : Fin 2, grad t x i * (x.weights i - u.weights i)) -
            ((1 : ℝ) / 2) * (∑ i : Fin 2, grad t x i * (x.weights i - u.weights i)) ^ 2) ∧
        (∀ t x, ∑ i : Fin 2, (grad t x i) ^ 2 ≤ 1 ^ 2) ∧
        (∀ t i, |σ t i| ≤ 0) ∧
        (∀ t, IsMinOn (expectedLoss ell (D t)) Set.univ (xStar t)) ∧
        x_exp 0 = uniformSimplex 2 ∧
        (∀ t, IsTdOnsStep (onsDesignMatrix α (η * 1) (fun s ↦ grad s (x_exp s)) t)
          (x_exp t) (x_exp (t + 1)) (grad t (x_exp t)) (σ t) η
          (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1)))) ∧
        x_sc 0 = uniformSimplex 2 ∧
        (∀ t : ℕ, IsTdOnsStep
          ((α + η * (1 / 4) * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (x_sc t) (x_sc (t + 1)) (grad t (x_sc t)) (σ t) η
          (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1)))) ∧
        C₀ * Real.log (T : ℝ) +
          C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) x_exp xStar T ∧
        C₀ * Real.log (T : ℝ) +
          C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) x_sc xStar T ∧
        C₀ * Real.log (2 : ℝ) +
          C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) x_exp xStar T ∧
        C₀ * Real.log (2 : ℝ) +
          C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) x_sc xStar T := by
  intro α η κ hα hη _ C₀ C₁
  obtain ⟨r, hr⟩ := exists_nat_gt (64 * |C₀| + 32 * (320 * |C₀| + |C₁| + 1) + 2)
  have hr1 : 1 ≤ r := by
    exact_mod_cast (show (1 : ℝ) ≤ (r : ℝ) by linarith [abs_nonneg C₀, abs_nonneg C₁])
  let k : ℕ := r ^ 2; let m : ℕ := 160 * k; let T : ℕ := 2 * m
  have hm1 : 1 ≤ m := by dsimp [m, k]; nlinarith
  let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
  let D : ℕ → Measure Bool := fun t ↦ if t < m then p0.toMeasure else p1.toMeasure
  let ell := onsSwitchEll; let grad := onsSwitchGrad m; let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t < m then StdSimplex.single 0 else StdSimplex.single 1
  let x_exp : ℕ → StdSimplex ℝ (Fin 2) := fun t ↦ mkSimplex2 (onsExpState α η m t).1
    (onsExpState_mem hα hη m t).1.1 (onsExpState_mem hα hη m t).1.2
  let x_sc : ℕ → StdSimplex ℝ (Fin 2) := fun t ↦ mkSimplex2 (onsScWeight α η m t)
    (onsScWeight_mem m t α η).1 (onsScWeight_mem m t α η).2
  obtain ⟨hD_prob, hD_fin, hpath_le, hsum_sqrt_le⟩ := switch_klDrift_bounds hm1
  obtain ⟨hmeas, hmem, hlip, hsc, hexp, hgrad_sq, hmin, hlb⟩ := onsSwitch_loss_props m
  have hx_exp0 : x_exp 0 = uniformSimplex 2 := by
    ext i; fin_cases i <;> simp [x_exp, mkSimplex2, onsExpState, uniformSimplex_weights_apply]
    norm_num
  have hx_sc0 : x_sc 0 = uniformSimplex 2 := by
    ext i; fin_cases i <;> simp [x_sc, mkSimplex2, onsScWeight, uniformSimplex_weights_apply]
    norm_num
  have hons_exp : ∀ t : ℕ, IsTdOnsStep (onsDesignMatrix α (η * 1) (fun s ↦ grad s (x_exp s)) t)
      (x_exp t) (x_exp (t + 1)) (grad t (x_exp t)) (σ t) η
      (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) := fun t ↦ by
    let H := onsDesignMatrix α (η * 1) (fun s ↦ grad s (x_exp s)) t
    have hH_eq : H 0 0 - H 0 1 - H 1 0 + H 1 1 = (onsExpState α η m (t + 1)).2 :=
      onsExpState_hH_eq hα hη m t
    refine fin2_ons_step H (hH_eq ▸ (onsExpState_mem hα hη m (t + 1)).2)
      (x_exp t) (x_exp (t + 1)) (grad t (x_exp t)) η _ ?_
    have hx1 : (x_exp t).weights 1 = (onsExpState α η m t).1 :=
      (mkSimplex2_weights (onsExpState_mem hα hη m t).1.1 (onsExpState_mem hα hη m t).1.2).2
    have hx1' : (x_exp (t + 1)).weights 1 = (onsExpState α η m (t + 1)).1 :=
      (mkSimplex2_weights (onsExpState_mem hα hη m (t + 1)).1.1
        (onsExpState_mem hα hη m (t + 1)).1.2).2
    rw [hx1', hx1, hH_eq, show grad t (x_exp t) 1 - grad t (x_exp t) 0 =
      if t < m then (4 * (onsExpState α η m t).1 + 1) / 8
      else -(5 - 4 * (onsExpState α η m t).1) / 8 by rw [onsSwitchGrad_diff, hx1]]; rfl
  have hons_sc : ∀ t : ℕ, IsTdOnsStep
      ((α + η * (1 / 4) * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (x_sc t) (x_sc (t + 1)) (grad t (x_sc t)) (σ t) η
      (if t = 0 then 0 else κ * Real.sqrt (klDrift D (t - 1))) := fun t ↦ by
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      (α + η * (1 / 4) * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hH_eq : H 0 0 - H 0 1 - H 1 0 + H 1 1 =
        2 * (α + η * (1 / 4 : ℝ) * ((t : ℝ) + 1)) := by simp [H]; ring
    refine fin2_ons_step H (by rw [hH_eq]; positivity)
      (x_sc t) (x_sc (t + 1)) (grad t (x_sc t)) η _ ?_
    have hx1 : (x_sc t).weights 1 = onsScWeight α η m t :=
      (mkSimplex2_weights (onsScWeight_mem m t α η).1 (onsScWeight_mem m t α η).2).2
    have hx1' : (x_sc (t + 1)).weights 1 = onsScWeight α η m (t + 1) :=
      (mkSimplex2_weights (onsScWeight_mem m (t + 1) α η).1 (onsScWeight_mem m (t + 1) α η).2).2
    rw [hx1', hx1, hH_eq, show grad t (x_sc t) 1 - grad t (x_sc t) 0 =
      if t < m then (4 * onsScWeight α η m t + 1) / 8
      else -(5 - 4 * onsScWeight α η m t) / 8 by rw [onsSwitchGrad_diff, hx1]]; rfl
  have hreg_ge : ∀ xSeq : ℕ → StdSimplex ℝ (Fin 2),
      (∀ j < k, (xSeq (m + j)).weights 1 ≤ 3 / 4) →
      (k : ℝ) / 32 ≤ Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) xSeq xStar T :=
    fun xSeq hx_w ↦ by
      have hnn : ∀ t, 0 ≤ expectedLoss ell (D t) (xSeq t) - expectedLoss ell (D t) (xStar t) :=
        fun t ↦ sub_nonneg.mpr (hmin t (Set.mem_univ _))
      have hsub : (k : ℝ) / 32 ≤ ∑ j ∈ Finset.range k,
          (expectedLoss ell (D (m + j)) (xSeq (m + j)) -
            expectedLoss ell (D (m + j)) (xStar (m + j))) :=
        (by simp; ring : (k : ℝ) / 32 = ∑ _j ∈ Finset.range k, (1 / 32 : ℝ)).symm ▸
          Finset.sum_le_sum fun j hj ↦ hlb (m + j) (xSeq (m + j)) (by omega)
            (hx_w j (Finset.mem_range.mp hj))
      have hk_le : k ≤ m := by dsimp [m]; omega
      have hpost : ∑ j ∈ Finset.range k, (expectedLoss ell (D (m + j)) (xSeq (m + j)) -
            expectedLoss ell (D (m + j)) (xStar (m + j))) ≤
          ∑ j ∈ Finset.range m, (expectedLoss ell (D (m + j)) (xSeq (m + j)) -
            expectedLoss ell (D (m + j)) (xStar (m + j))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) fun j _ _ ↦ hnn (m + j)
      have hpre := Finset.sum_nonneg fun t (_ : t ∈ Finset.range m) ↦ hnn t
      rw [Optimization.dynamicRegret_def, show T = m + m by dsimp [T]; ring, Finset.sum_range_add]
      linarith
  have hexp_reg : (k : ℝ) / 32 ≤
      Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) x_exp xStar T :=
    hreg_ge x_exp fun j hj ↦ by
      have hx1 : (x_exp (m + j)).weights 1 = (onsExpState α η m (m + j)).1 :=
        (mkSimplex2_weights (onsExpState_mem hα hη m (m + j)).1.1
          (onsExpState_mem hα hη m (m + j)).1.2).2
      have hbd : (j : ℝ) * (40 / (m : ℝ)) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < m),
          show (m : ℝ) = 160 * (k : ℝ) by dsimp [m]; push_cast; ring]
        linarith [show (j : ℝ) ≤ (k : ℝ) by exact_mod_cast hj.le]
      linarith [onsExpState_post_le hα hη hm1 j]
  have hsc_reg : (k : ℝ) / 32 ≤
      Optimization.dynamicRegret (fun t ↦ expectedLoss ell (D t)) x_sc xStar T :=
    hreg_ge x_sc fun j hj ↦ by
      have hx1 : (x_sc (m + j)).weights 1 = onsScWeight α η m (m + j) :=
        (mkSimplex2_weights (onsScWeight_mem m (m + j) α η).1
          (onsScWeight_mem m (m + j) α η).2).2
      have hbd : (j : ℝ) * (5 / (4 * (m : ℝ))) ≤ 1 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 4 * (m : ℝ)),
          show (m : ℝ) = 160 * (k : ℝ) by dsimp [m]; push_cast; ring]
        linarith [show (j : ℝ) ≤ (k : ℝ) by exact_mod_cast hj.le]
      linarith [onsScWeight_post_le hα hη hm1 j]
  have hbound_lt : ∀ L : ℝ, 0 ≤ L → L ≤ 320 + 2 * (r : ℝ) →
      C₀ * L + C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) < (k : ℝ) / 32 :=
    fun L hL0 hL_ub ↦ by
      have hC0 : C₀ * L ≤ |C₀| * (320 + 2 * (r : ℝ)) := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hL0]; exact mul_le_mul_of_nonneg_left hL_ub (abs_nonneg _))
      have hC1 : C₁ * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) ≤ |C₁| :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
          exact (mul_le_mul_of_nonneg_left hsum_sqrt_le (abs_nonneg _)).trans_eq (mul_one _))
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_right hr hr_pos
      have h1 : 32 * (320 * |C₀| + |C₁| + 1) ≤ (32 * (320 * |C₀| + |C₁| + 1)) * (r : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr1)
      have hk_eq : (k : ℝ) = (r : ℝ) ^ 2 := by dsimp [k]; push_cast; ring
      nlinarith [sq (r : ℝ)]
  have hlogT : Real.log (T : ℝ) ≤ 320 + 2 * (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [show (T : ℝ) = 320 * (r : ℝ) ^ 2 by dsimp [T, m, k]; push_cast; ring,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hr_pos.ne'), Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 320),
      Real.log_le_sub_one_of_pos hr_pos]
  have hlog2 : Real.log (2 : ℝ) ≤ 320 + 2 * (r : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      show (0 : ℝ) ≤ (r : ℝ) by positivity]
  refine ⟨T, D, ell, grad, σ, x_exp, x_sc, xStar, by dsimp [T]; omega, hD_prob, hD_fin, hpath_le,
    hmeas, hmem, hlip, hsc, hexp, hgrad_sq, fun _ _ ↦ by simp [σ], hmin, hx_exp0, hons_exp,
    hx_sc0, hons_sc,
    (hbound_lt _ (Real.log_nonneg (by exact_mod_cast hm1.trans (by dsimp [T]; omega)))
      hlogT).trans_le hexp_reg,
    (hbound_lt _ (Real.log_nonneg (by exact_mod_cast hm1.trans (by dsimp [T]; omega)))
      hlogT).trans_le hsc_reg,
    (hbound_lt _ (Real.log_nonneg one_le_two) hlog2).trans_le hexp_reg,
    (hbound_lt _ (Real.log_nonneg one_le_two) hlog2).trans_le hsc_reg⟩

/-! ### Appendix F: Dynamic-regret lower bound for EXP3-explored Bandit TD-MD -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [← inv_inv (Real.exp (1 / 2)), ← one_div,
      one_div_lt (inv_pos.mpr (Real.exp_pos _)) (by norm_num), ← Real.exp_neg]; linarith
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) h2)

private lemma logRatio_tdmdStep_zero_stress {x : StdSimplex ℝ (Fin 2)}
    (hx : ∀ i : Fin 2, 0 < x.weights i) (g : Fin 2 → ℝ) (η lam : ℝ) :
    Real.log ((tdmdStep x g 0 η lam).weights 1 / (tdmdStep x g 0 η lam).weights 0) =
      Real.log (x.weights 1 / x.weights 0) + η * (g 0 - g 1) := by
  have hZ := tdmdPartition_pos x g 0 η lam
  have hratio : (tdmdStep x g 0 η lam).weights 1 / (tdmdStep x g 0 η lam).weights 0 =
      (x.weights 1 / x.weights 0) * Real.exp (η * (g 0 - g 1)) := by
    rw [tdmdStep_weights_apply, tdmdStep_weights_apply]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    rw [show (x.weights 1 * Real.exp (-η * g 1) / tdmdPartition x g 0 η lam) /
          (x.weights 0 * Real.exp (-η * g 0) / tdmdPartition x g 0 η lam) =
        (x.weights 1 / x.weights 0) * (Real.exp (-η * g 1) / Real.exp (-η * g 0)) by
        field_simp [hZ.ne', (hx 0).ne'], ← Real.exp_sub]
    congr 2; ring
  rw [hratio, Real.log_mul (div_pos (hx 1) (hx 0)).ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma bandit_logOdds_second_moment_le (ell : ℕ → Fin 2 → ℝ)
    (hell : ∀ t i, ell t i ∈ Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : ℝ) (lam : ℕ → ℝ) (t : ℕ) :
    let p := banditState ell (fun _ _ ↦ 0) hγ0.le hγ1 η lam
    let P := banditHistPMF ell (fun _ _ ↦ 0) hγ0.le hγ1 η lam
    let μ := fun s ↦ ∑ u ∈ Finset.range s, η * (ell u 0 - ell u 1)
    ∑ ω : Fin t → Fin 2, (P t ω).toReal *
        (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ t) ^ 2 ≤
      (t : ℝ) * (8 * η ^ 2 / γ) := by
  dsimp only
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let p := banditState ell σ hγ0.le hγ1 η lam
  let x := banditAction ell σ hγ0.le hγ1 η lam
  let P := banditHistPMF ell σ hγ0.le hγ1 η lam
  let μ : ℕ → ℝ := fun s ↦ ∑ u ∈ Finset.range s, η * (ell u 0 - ell u 1)
  let M : (s : ℕ) → (Fin s → Fin 2) → ℝ :=
    fun s ω ↦ Real.log ((p s ω).weights 1 / (p s ω).weights 0) - μ s
  induction t with
  | zero =>
    rw [sum_banditHistPMF_zero, banditState_zero]
    dsimp [μ]
    simp [uniformSimplex_weights_apply]
  | succ t ih =>
    let U : (Fin t → Fin 2) → Fin 2 → ℝ := fun ω i₀ ↦
      banditImportanceEstimator (x t ω) (ell t) i₀ 0 -
        banditImportanceEstimator (x t ω) (ell t) i₀ 1
    let mU : ℝ := ell t 0 - ell t 1
    let δ : (Fin t → Fin 2) → Fin 2 → ℝ := fun ω i₀ ↦ η * (U ω i₀ - mU)
    have hx_ge : ∀ ω i, γ / 2 ≤ (x t ω).weights i := fun ω i ↦ by
      have h := exp3Mix_weights_ge (p t ω) hγ0.le hγ1 i
      simpa [x, banditAction_def] using h
    have hx_pos : ∀ ω i, 0 < (x t ω).weights i := fun ω i ↦
      lt_of_lt_of_le (by positivity) (hx_ge ω i)
    have hM_succ : ∀ ω (i₀ : Fin 2), M (t + 1) (Fin.snoc ω i₀) = M t ω + δ ω i₀ := fun ω i₀ ↦ by
      have hsn := banditState_snoc ell σ hγ0.le hγ1 η lam t ω i₀
      rw [show exp3Mix (banditState ell σ hγ0.le hγ1 η lam t ω) hγ0.le hγ1 = x t ω from
        (banditAction_def ell σ hγ0.le hγ1 η lam t ω).symm, show σ t = 0 from rfl] at hsn
      have hlog :=
        logRatio_tdmdStep_zero_stress (banditState_weights_pos ell σ hγ0.le hγ1 η lam t ω)
          (banditImportanceEstimator (x t ω) (ell t) i₀) η (lam t)
      have hμ : μ (t + 1) = μ t + η * (ell t 0 - ell t 1) := Finset.sum_range_succ _ t
      dsimp only [M]
      rw [show p (t + 1) (Fin.snoc ω i₀) = tdmdStep (p t ω)
        (banditImportanceEstimator (x t ω) (ell t) i₀) 0 η (lam t) from hsn, hlog, hμ]
      dsimp [δ, U, mU]; ring
    have hU_mean : ∀ ω, ∑ i₀ : Fin 2, (x t ω).weights i₀ * U ω i₀ = mU := fun ω ↦ by
      simp_rw [U, mul_sub, Finset.sum_sub_distrib,
        banditImportanceEstimator_unbiased (ell t) (hx_pos ω 0),
        banditImportanceEstimator_unbiased (ell t) (hx_pos ω 1)]; rfl
    have hmean : ∀ ω, ∑ i₀ : Fin 2, (x t ω).weights i₀ * δ ω i₀ = 0 := fun ω ↦ by
      have hd_eq : ∀ i₀, (x t ω).weights i₀ * δ ω i₀ =
          η * ((x t ω).weights i₀ * U ω i₀ - mU * (x t ω).weights i₀) := fun _ ↦ by
        dsimp [δ]; ring
      simp_rw [hd_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hU_mean ω, (x t ω).total_of_fintype, mul_one, sub_self, mul_zero]
    have hsec : ∀ ω, ∑ i₀ : Fin 2, (x t ω).weights i₀ * (δ ω i₀) ^ 2 ≤ 8 * η ^ 2 / γ := fun ω ↦ by
      have hvar_le : ∑ i₀ : Fin 2, (x t ω).weights i₀ * (U ω i₀ - mU) ^ 2 ≤
          ∑ i₀ : Fin 2, (x t ω).weights i₀ * (U ω i₀) ^ 2 := by
        have hid : ∀ i₀, (x t ω).weights i₀ * (U ω i₀ - mU) ^ 2 =
            (x t ω).weights i₀ * (U ω i₀) ^ 2 - 2 * mU * ((x t ω).weights i₀ * U ω i₀) +
              mU ^ 2 * (x t ω).weights i₀ := fun _ ↦ by ring
        simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hU_mean ω, (x t ω).total_of_fintype, mul_one]; linarith [sq_nonneg mU]
      have hsm := banditImportanceEstimator_second_moment_le (ell t) (hell t) hγ0
        (fun i ↦ by simpa using hx_ge ω i)
      have hU_sq : ∑ i₀ : Fin 2, (x t ω).weights i₀ * (U ω i₀) ^ 2 ≤
          2 * ∑ i₀ : Fin 2, (x t ω).weights i₀ *
            ∑ i : Fin 2, (banditImportanceEstimator (x t ω) (ell t) i₀ i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i₀ _ ↦ ?_
        have h1 : (U ω i₀) ^ 2 ≤ 2 * ∑ i : Fin 2,
            (banditImportanceEstimator (x t ω) (ell t) i₀ i) ^ 2 := by
          rw [Fin.sum_univ_two]; dsimp [U]
          nlinarith [sq_nonneg (banditImportanceEstimator (x t ω) (ell t) i₀ 0 +
            banditImportanceEstimator (x t ω) (ell t) i₀ 1)]
        exact (mul_le_mul_of_nonneg_left h1 ((x t ω).weights_nonneg i₀)).trans_eq (by ring)
      have hδ_sq : ∑ i₀ : Fin 2, (x t ω).weights i₀ * (δ ω i₀) ^ 2 =
          η ^ 2 * ∑ i₀ : Fin 2, (x t ω).weights i₀ * (U ω i₀ - mU) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [δ]; ring
      rw [hδ_sq]
      have hle := hvar_le.trans (hU_sq.trans (mul_le_mul_of_nonneg_left hsm (by norm_num)))
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg η)).trans_eq (by ring)
    have hstep_ω : ∀ ω, ∑ i₀ : Fin 2, (x t ω).weights i₀ * (M (t + 1) (Fin.snoc ω i₀)) ^ 2 ≤
        (M t ω) ^ 2 + 8 * η ^ 2 / γ := fun ω ↦ by
      have hexp : ∀ i₀, (x t ω).weights i₀ * (M (t + 1) (Fin.snoc ω i₀)) ^ 2 =
          (x t ω).weights i₀ * (M t ω) ^ 2 + 2 * M t ω * ((x t ω).weights i₀ * δ ω i₀) +
            (x t ω).weights i₀ * (δ ω i₀) ^ 2 := fun i₀ ↦ by rw [hM_succ ω i₀]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        (x t ω).total_of_fintype, one_mul, hmean ω, mul_zero, add_zero]; linarith [hsec ω]
    rw [sum_banditHistPMF_succ]
    have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hstep_ω ω) (ENNReal.toReal_nonneg (a := P t ω))
    have h2 : ∑ ω : Fin t → Fin 2, (P t ω).toReal * ((M t ω) ^ 2 + 8 * η ^ 2 / γ) =
        (∑ ω : Fin t → Fin 2, (P t ω).toReal * (M t ω) ^ 2) + 8 * η ^ 2 / γ := by
      have htot : ∑ ω : Fin t → Fin 2, (P t ω).toReal = 1 :=
        sum_banditHistPMF_toReal_eq_one ell σ hγ0.le hγ1 η lam t
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htot, one_mul]
    push_cast; linarith

private lemma sum_banditHistPMF_restrict {d : ℕ} [NeZero d] (ell σ : ℕ → Fin d → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : ℝ) (lam : ℕ → ℝ)
    {t T : ℕ} (ht : t ≤ T) (F : (Fin t → Fin d) → ℝ) :
    ∑ ω : Fin T → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam T ω).toReal *
        F (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 ht⟩) =
      ∑ ω : Fin t → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam t ω).toReal * F ω := by
  have hmain : ∀ k : ℕ,
      ∑ ω : Fin (t + k) → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam (t + k) ω).toReal *
          F (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right t k)⟩) =
        ∑ ω : Fin t → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam t ω).toReal * F ω := by
    intro k
    induction k with
    | zero => exact Finset.sum_congr rfl fun _ _ ↦ rfl
    | succ k ih =>
      have hstep : ∑ ω : Fin ((t + k) + 1) → Fin d,
          (banditHistPMF ell σ hγ0 hγ1 η lam ((t + k) + 1) ω).toReal *
            F (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right t (k + 1))⟩) =
          ∑ ω : Fin (t + k) → Fin d, (banditHistPMF ell σ hγ0 hγ1 η lam (t + k) ω).toReal *
            F (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right t k)⟩) := by
        rw [sum_banditHistPMF_succ]
        have hsnoc : ∀ (ω : Fin (t + k) → Fin d) (i₀ : Fin d),
            (fun j : Fin t ↦ (Fin.snoc ω i₀ : Fin ((t + k) + 1) → Fin d)
              ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right t (k + 1))⟩) =
              (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right t k)⟩) := by
          intro ω i₀; ext j; dsimp only [Fin.snoc]; split_ifs with hlt
          · rw [cast_eq]; rfl
          · exact absurd (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right t k)) hlt
        simp_rw [hsnoc, ← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
      exact hstep.trans ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hmain k

/-- Counterexample to dynamic-regret extensions of `\label{thm:bandit}` and `\label{app:bandit}`
(`main.tex:548-555`, Appendix F `1068-1095`): for all `B ≥ 0`, `κ ≥ 0`, and claimed constants
`C₀, C₁ : ℝ`, EXP3-explored Bandit TD-MD suffers `Ω(T)` expected dynamic regret under a single
switch (`S_T ≤ 1`), refuting `O(d √T + κ B ∑ √ε_t)` for dynamic comparators. -/
theorem bandit_tdmd_dynamic_regret_counterexample :
    ∀ {B κ : ℝ}, 0 ≤ B → 0 ≤ κ → ∀ C₀ C₁ : ℝ,
      ∃ (T : ℕ) (D : ℕ → Measure Bool) (ell_raw : StdSimplex ℝ (Fin 2) → Bool → ℝ)
        (ell σ : ℕ → Fin 2 → ℝ) (xStar : ℕ → StdSimplex ℝ (Fin 2))
        (η γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (lam : ℕ → ℝ),
        1 ≤ T ∧ (∀ t, IsProbabilityMeasure (D t)) ∧ (∀ t, klDiv (D (t + 1)) (D t) ≠ ∞) ∧
        klDriftPathLength D T ≤ 1 ∧
        (∀ x, Measurable (ell_raw x)) ∧ (∀ x z, ell_raw x z ∈ Icc (0 : ℝ) 1) ∧
        (∀ t i, ell t i = expectedLoss ell_raw (D t) (StdSimplex.single i)) ∧
        (∀ t x, expectedLoss ell_raw (D t) x = ∑ i : Fin 2, ell t i * x.weights i) ∧
        (∀ t i, ell t i ∈ Icc (0 : ℝ) 1) ∧
        (∀ t i, |σ t i| ≤ B) ∧
        (∀ t, IsMinOn (expectedLoss ell_raw (D t)) Set.univ (xStar t)) ∧
        η = Real.sqrt (Real.log (2 : ℝ) / ((2 : ℝ) * (T : ℝ))) ∧
        γ = Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / (T : ℝ)) ∧
        0 < γ ∧ γ ≤ 1 / 2 ∧
        γ ≤ Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / (T : ℝ)) ∧
        lam = (fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))) ∧
        C₀ * (2 : ℝ) * Real.sqrt (T : ℝ) +
          C₁ * (2 : ℝ) * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) <
          (∑ ω : Fin T → Fin 2, (banditHistPMF ell σ hγ0 hγ1 η lam T ω).toReal *
            Optimization.dynamicRegret (fun t ↦ expectedLoss ell_raw (D t))
              (fun t ↦ banditAction ell σ hγ0 hγ1 η lam (min t T)
                (fun j ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right t T)⟩))
              xStar T) := by
  intro B κ hB _ C₀ C₁
  obtain ⟨k, hk⟩ := exists_nat_gt (32 * |C₀| + 16 * |C₁| + 512)
  have hk512 : 512 ≤ k := by
    exact_mod_cast (show (512 : ℝ) ≤ (k : ℝ) by linarith [abs_nonneg C₀, abs_nonneg C₁])
  let r : ℕ := k ^ 2; let m : ℕ := 2 * r; let T : ℕ := 4 * r
  have hm1 : 1 ≤ m := by dsimp [m, r]; nlinarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by dsimp [r]; positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by dsimp [T]; positivity
  let p0 := twoPointBoolPMF (1 / 4) (by norm_num) (by norm_num)
  let p1 := twoPointBoolPMF (3 / 4) (by norm_num) (by norm_num)
  let D : ℕ → Measure Bool := fun t ↦ if t < m then p0.toMeasure else p1.toMeasure
  let ell_raw : StdSimplex ℝ (Fin 2) → Bool → ℝ := fun x b ↦ if b then x.weights 0 else x.weights 1
  let ell : ℕ → Fin 2 → ℝ := fun t ↦ if t < m then ![1 / 4, 3 / 4] else ![3 / 4, 1 / 4]
  let σ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let xStar : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t < m then StdSimplex.single 0 else StdSimplex.single 1
  obtain ⟨hD_prob, hD_fin, hpath_le, hsum_sqrt_le⟩ := switch_klDrift_bounds hm1
  have hpath_le' : klDriftPathLength D T ≤ 1 := by
    rw [show T = 2 * m by dsimp [T, m]; ring]; exact hpath_le
  have hsum_sqrt_le' : ∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t) ≤ 1 := by
    rw [show T = 2 * m by dsimp [T, m]; ring]; exact hsum_sqrt_le
  have hexp : ∀ t x, expectedLoss ell_raw (D t) x = ∑ i : Fin 2, ell t i * x.weights i :=
    fun t x ↦ by
      have hp0 := twoPointBoolPMF_real (p := 1 / 4) (by norm_num) (by norm_num)
      have hp1 := twoPointBoolPMF_real (p := 3 / 4) (by norm_num) (by norm_num)
      rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool,
        Fin.sum_univ_two, show ell_raw x true = x.weights 0 from rfl,
        show ell_raw x false = x.weights 1 from rfl]
      by_cases ht : t < m
      · simp only [ht, ↓reduceIte, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, D, ell]
        rw [hp0.1, hp0.2]; ring
      · simp only [ht, ↓reduceIte, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, D, ell]
        rw [hp1.1, hp1.2]; ring
  have hell_mem : ∀ t i, ell t i ∈ Icc (0 : ℝ) 1 := fun t i ↦ by
    dsimp [ell]; split_ifs <;> fin_cases i <;> simp <;> norm_num
  have hmin : ∀ t, IsMinOn (expectedLoss ell_raw (D t)) Set.univ (xStar t) := fun t x _ ↦ by
    change expectedLoss ell_raw (D t) (xStar t) ≤ expectedLoss ell_raw (D t) x
    rw [hexp, hexp, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsum := x.total_of_fintype; rw [Fin.sum_univ_two] at hsum
    by_cases ht : t < m <;>
      simp only [ht, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, xStar, StdSimplex.weights_single, Finsupp.single_eq_same,
        mul_one, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
        mul_zero, add_zero, zero_add, ell] <;>
      nlinarith [x.weights_nonneg 0, x.weights_nonneg 1]
  let η : ℝ := Real.sqrt (Real.log (2 : ℝ) / ((2 : ℝ) * (T : ℝ)))
  let γ : ℝ := Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / (T : ℝ))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos (by positivity) hT_pos)
  have hγ_half : γ ≤ 1 / 2 := by
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 :=
      (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    have hT_ge : (8 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by dsimp [T, r]; nlinarith : 8 ≤ T)
    have hdiv : (2 : ℝ) * Real.log (2 : ℝ) / (T : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hT_pos]; nlinarith
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hγ1 : γ ≤ 1 := hγ_half.trans (by norm_num)
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else κ * Real.sqrt (klDrift D (s - 1))
  let P := banditHistPMF ell σ hγ0 hγ1 η lam
  let x := banditAction ell σ hγ0 hγ1 η lam
  let p := banditState ell σ hγ0 hγ1 η lam
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hlog2_pos (by positivity))
  have hrγ_ge : (256 : ℝ) < (r : ℝ) * γ := by
    have hγ_lb : 1 / (2 * (k : ℝ)) < γ := by
      have hlt : (1 / (2 * (k : ℝ))) ^ 2 < (2 : ℝ) * Real.log 2 / (T : ℝ) := by
        rw [show (T : ℝ) = 4 * (k : ℝ) ^ 2 by dsimp [T, r]; push_cast; ring, div_pow, one_pow,
          show (2 * (k : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 by ring]
        exact div_lt_div_of_pos_right (by linarith [half_lt_log_two]) (by positivity)
      exact (Real.sqrt_sq (by positivity)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hlt)
    have hmul := mul_lt_mul_of_pos_left hγ_lb (sq_pos_of_pos hk_pos)
    have hsimp : (k : ℝ) ^ 2 * (1 / (2 * (k : ℝ))) = (k : ℝ) / 2 := by field_simp [hk_pos.ne']
    have hk_r : (512 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk512
    rw [show (r : ℝ) = (k : ℝ) ^ 2 by dsimp [r]; push_cast; ring]; linarith
  have hpost_round : ∀ j < r, (1 / 8 : ℝ) ≤ ∑ ω : Fin (m + j) → Fin 2,
      (P (m + j) ω).toReal *
        ∑ i : Fin 2, ell (m + j) i * ((x (m + j) ω).weights i - (xStar (m + j)).weights i) :=
    fun j hj ↦ by
      let t := m + j; let thr : ℝ := ((r : ℝ) / 2) * η
      have hthr_pos : 0 < thr := by positivity
      let μ : ℝ := ∑ u ∈ Finset.range t, η * (ell u 0 - ell u 1)
      have hμ_le : μ ≤ -thr := by
        have hpre : ∑ u ∈ Finset.range m, η * (ell u 0 - ell u 1) = (m : ℝ) * (-η / 2) := by
          have hterm : ∀ u ∈ Finset.range m, η * (ell u 0 - ell u 1) = -η / 2 := fun u hu ↦ by
            have hum : u < m := Finset.mem_range.mp hu
            dsimp [ell]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hum h)]
            simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hpost : ∑ s ∈ Finset.range j, η * (ell (m + s) 0 - ell (m + s) 1) =
            (j : ℝ) * (η / 2) := by
          have hterm : ∀ s ∈ Finset.range j, η * (ell (m + s) 0 - ell (m + s) 1) = η / 2 :=
            fun s _ ↦ by
              have hn : ¬ m + s < m := by omega
              dsimp [ell]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
              simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [μ, thr]; rw [show t = m + j from rfl, Finset.sum_range_add, hpre, hpost]
        have hj_le : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj.le
        rw [show (m : ℝ) = 2 * (r : ℝ) by dsimp [m]; push_cast; ring]; nlinarith
      have hpw : ∀ ω : Fin t → Fin 2, (1 / 2 : ℝ) * (1 -
            (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ) ^ 2 / thr ^ 2) ≤
          (x t ω).weights 0 := fun ω ↦ by
        let L := Real.log ((p t ω).weights 1 / (p t ω).weights 0)
        by_cases hL : L ≤ 0
        · have hp_pos := banditState_weights_pos ell σ hγ0 hγ1 η lam t ω
          have h1le0 := (div_le_one (hp_pos 0)).mp
            ((Real.log_nonpos_iff (div_pos (hp_pos 1) (hp_pos 0)).le).mp hL)
          have hsum := (p t ω).total_of_fintype; rw [Fin.sum_univ_two] at hsum
          have hx0_ge : 1 / 2 ≤ (x t ω).weights 0 := by
            dsimp only [x]; rw [banditAction_def, exp3Mix_weights_apply]
            dsimp only [p] at hsum; nlinarith
          have hsq_nn : 0 ≤ (L - μ) ^ 2 / thr ^ 2 := by positivity
          linarith
        · push Not at hL
          have hrat : 1 < (L - μ) ^ 2 / thr ^ 2 := (one_lt_div (sq_pos_of_pos hthr_pos)).mpr
            (by nlinarith)
          linarith [(x t ω).weights_nonneg 0]
      have hmoment := bandit_logOdds_second_moment_le ell hell_mem hγ_pos hγ1 η lam t
      have hexp_x0 : (1 / 4 : ℝ) ≤ ∑ ω : Fin t → Fin 2, (P t ω).toReal * (x t ω).weights 0 := by
        have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) ↦
          mul_le_mul_of_nonneg_left (hpw ω) (ENNReal.toReal_nonneg (a := P t ω))
        have h2 : ∑ ω : Fin t → Fin 2, (P t ω).toReal * ((1 / 2 : ℝ) * (1 -
              (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ) ^ 2 / thr ^ 2)) =
            (1 / 2 : ℝ) * (1 - (∑ ω : Fin t → Fin 2, (P t ω).toReal *
              (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ) ^ 2) / thr ^ 2) := by
          have htot : ∑ ω : Fin t → Fin 2, (P t ω).toReal = 1 :=
            sum_banditHistPMF_toReal_eq_one ell σ hγ0 hγ1 η lam t
          have hrew : ∀ ω : Fin t → Fin 2, (P t ω).toReal * ((1 / 2 : ℝ) * (1 -
                (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ) ^ 2 / thr ^ 2)) =
              (1 / 2 : ℝ) * (P t ω).toReal - (1 / 2 / thr ^ 2) *
                ((P t ω).toReal * (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ) ^ 2) :=
            fun _ ↦ by ring
          simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, htot]; ring
        have h3 : (1 / 2 : ℝ) * (1 - ((t : ℝ) * (8 * η ^ 2 / γ)) / thr ^ 2) ≤
            (1 / 2 : ℝ) * (1 - (∑ ω : Fin t → Fin 2, (P t ω).toReal *
              (Real.log ((p t ω).weights 1 / (p t ω).weights 0) - μ) ^ 2) / thr ^ 2) := by
          linarith [div_le_div_of_nonneg_right hmoment (sq_nonneg thr)]
        have hfrac : ((t : ℝ) * (8 * η ^ 2 / γ)) / thr ^ 2 ≤ 1 / 2 := by
          have ht_le : (t : ℝ) ≤ 4 * (r : ℝ) := by
            exact_mod_cast (by dsimp [t, m]; omega : t ≤ 4 * r)
          rw [show ((t : ℝ) * (8 * η ^ 2 / γ)) / thr ^ 2 = 32 * (t : ℝ) / ((r : ℝ) ^ 2 * γ) by
            dsimp [thr]; field_simp [hη_pos.ne', hγ_pos.ne', hr_pos.ne']; ring]
          calc 32 * (t : ℝ) / ((r : ℝ) ^ 2 * γ) ≤ 32 * (4 * (r : ℝ)) / ((r : ℝ) ^ 2 * γ) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = 128 / ((r : ℝ) * γ) := by field_simp [hr_pos.ne', hγ_pos.ne']; ring
            _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        linarith
      have hreg_ω : ∀ ω : Fin t → Fin 2,
          ∑ i : Fin 2, ell t i * ((x t ω).weights i - (xStar t).weights i) =
            (1 / 2 : ℝ) * (x t ω).weights 0 := fun ω ↦ by
        have hnot : ¬ t < m := by dsimp [t]; omega
        have hsum := (x t ω).total_of_fintype; rw [Fin.sum_univ_two] at hsum
        rw [Fin.sum_univ_two]
        simp only [hnot, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, xStar, StdSimplex.weights_single, ne_eq, zero_ne_one,
          not_false_eq_true, Finsupp.single_eq_of_ne, sub_zero, Finsupp.single_eq_same, ell]
        linarith
      change (1 / 8 : ℝ) ≤ ∑ ω : Fin t → Fin 2, (P t ω).toReal *
        ∑ i : Fin 2, ell t i * ((x t ω).weights i - (xStar t).weights i)
      simp_rw [hreg_ω, mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum]; linarith
  have hround_nn : ∀ t, 0 ≤ ∑ ω : Fin t → Fin 2, (P t ω).toReal *
      ∑ i : Fin 2, ell t i * ((x t ω).weights i - (xStar t).weights i) := fun t ↦
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
      have hm := hmin t (Set.mem_univ (x t ω))
      change expectedLoss ell_raw (D t) (xStar t) ≤ expectedLoss ell_raw (D t) (x t ω) at hm
      rw [hexp, hexp] at hm
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith)
  have htotal_lb : (r : ℝ) / 8 ≤ ∑ t ∈ Finset.range T, ∑ ω : Fin t → Fin 2, (P t ω).toReal *
      ∑ i : Fin 2, ell t i * ((x t ω).weights i - (xStar t).weights i) := by
    rw [show T = (m + r) + r by dsimp [T, m]; ring, Finset.sum_range_add, Finset.sum_range_add]
    have hmid : (r : ℝ) / 8 ≤ ∑ j ∈ Finset.range r, ∑ ω : Fin (m + j) → Fin 2,
        (P (m + j) ω).toReal *
          ∑ i : Fin 2, ell (m + j) i * ((x (m + j) ω).weights i - (xStar (m + j)).weights i) :=
      (by simp; ring : (r : ℝ) / 8 = ∑ _j ∈ Finset.range r, (1 / 8 : ℝ)).symm ▸
        Finset.sum_le_sum fun j hj ↦ hpost_round j (Finset.mem_range.mp hj)
    have h1 := Finset.sum_nonneg fun t (_ : t ∈ Finset.range m) ↦ hround_nn t
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ Finset.range r) ↦ hround_nn (m + r + j)
    linarith
  have hfinal_eq :
      ∑ ω : Fin T → Fin 2, (P T ω).toReal *
        Optimization.dynamicRegret (fun t ↦ expectedLoss ell_raw (D t))
          (fun t ↦ x (min t T)
            (fun j ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right t T)⟩))
          xStar T =
      ∑ t ∈ Finset.range T, ∑ ω : Fin t → Fin 2, (P t ω).toReal *
        ∑ i : Fin 2, ell t i * ((x t ω).weights i - (xStar t).weights i) := by
    have hreg_rew : ∀ ω : Fin T → Fin 2,
        Optimization.dynamicRegret (fun t ↦ expectedLoss ell_raw (D t))
          (fun t ↦ x (min t T)
            (fun j ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right t T)⟩))
          xStar T =
        ∑ t ∈ Finset.range T, ∑ i : Fin 2, ell t i *
          ((x (min t T)
            (fun j ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right t T)⟩)).weights i -
              (xStar t).weights i) := fun ω ↦ by
      rw [Optimization.dynamicRegret_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hexp, hexp, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hreg_rew, show ∀ (a : ℝ) (g : ℕ → ℝ),
      a * ∑ t ∈ Finset.range T, g t = ∑ t ∈ Finset.range T, a * g t from
      fun _ _ ↦ by rw [Finset.mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ T := (Finset.mem_range.mp ht).le
    have hx_cast : ∀ {s : ℕ} (hs : s ≤ T), s = t → ∀ (ω : Fin T → Fin 2),
        x s (fun j : Fin s ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) =
          x t (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 ht_le⟩) := by
      rintro s hs rfl ω; rfl
    have hpt : ∀ ω : Fin T → Fin 2,
        (P T ω).toReal * ∑ i : Fin 2, ell t i *
          ((x (min t T)
            (fun j ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right t T)⟩)).weights i -
              (xStar t).weights i) =
        (P T ω).toReal * ∑ i : Fin 2, ell t i *
          ((x t (fun j : Fin t ↦ ω ⟨j.1, Nat.lt_of_lt_of_le j.2 ht_le⟩)).weights i -
            (xStar t).weights i) := fun ω ↦ by
      rw [hx_cast (Nat.min_le_right t T) (Nat.min_eq_left ht_le) ω]
    simp_rw [hpt]
    exact sum_banditHistPMF_restrict ell σ hγ0 hγ1 η lam ht_le
      (fun ω' ↦ ∑ i : Fin 2, ell t i * ((x t ω').weights i - (xStar t).weights i))
  have hbound_lt : C₀ * (2 : ℝ) * Real.sqrt (T : ℝ) +
      C₁ * (2 : ℝ) * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) < (r : ℝ) / 8 := by
    have hsqrtT : Real.sqrt (T : ℝ) = 2 * (k : ℝ) := by
      rw [show (T : ℝ) = (2 * (k : ℝ)) ^ 2 by dsimp [T, r]; push_cast; ring,
        Real.sqrt_sq (by positivity)]
    have hC0 : C₀ * (2 : ℝ) * Real.sqrt (T : ℝ) ≤ 4 * |C₀| * (k : ℝ) := by
      rw [hsqrtT]; exact (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]; linarith)
    have hC1 : C₁ * (2 : ℝ) * (∑ t ∈ Finset.range (T - 1), Real.sqrt (klDrift D t)) ≤ 2 * |C₁| :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
        linarith [mul_le_mul_of_nonneg_left hsum_sqrt_le' (by positivity : 0 ≤ |C₁| * 2)])
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hmul := mul_lt_mul_of_pos_right hk hk_pos
    have h16 : 16 * |C₁| ≤ 16 * |C₁| * (k : ℝ) := le_mul_of_one_le_right (by positivity) hk1
    have hr_eq : (r : ℝ) = (k : ℝ) ^ 2 := by dsimp [r]; push_cast; ring
    nlinarith [sq (k : ℝ)]
  refine ⟨T, D, ell_raw, ell, σ, xStar, η, γ, hγ0, hγ1, lam,
    by dsimp [T, r]; nlinarith, hD_prob, hD_fin, hpath_le',
    fun _ ↦ measurable_of_finite _, fun x z ↦ by
      cases z <;> dsimp [ell_raw] <;>
        [exact ⟨x.weights_nonneg 1, x.weights_apply_le_one 1⟩;
         exact ⟨x.weights_nonneg 0, x.weights_apply_le_one 0⟩],
    fun t i ↦ by rw [hexp, Fin.sum_univ_two]; fin_cases i <;> simp [StdSimplex.weights_single],
    hexp, hell_mem, fun _ _ ↦ by simp [σ, hB], hmin, rfl, rfl, hγ_pos, hγ_half, le_rfl, rfl,
    (hbound_lt.trans_le htotal_lb).trans_eq hfinal_eq.symm⟩

end Papers.arxiv_2510_15222
