module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2512_07870.StructureH

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Quadratic Examples of Statistical Structures H, Part I (`arXiv:2512.07870`, Lemma 3)

Provides reusable constructors (`mkStructureHIoi`, `mkStructureHUniv`) and the first three
quadratic families of Lemma 3 (`matstud__6_.tex:268-293`):
- Structure `(-1, 1, 0)`: Beta densities on `(0, 1)` (`betaStructureH`),
- Structure `(1, 1, 0)`: Beta-prime densities on `(0, ∞)` (`betaPrimeStructureH`),
- Structure `(0, 1, 0)`: Gamma densities on `(0, ∞)` (`gammaStructureH`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology Interval

public section

/-! ### Shared Calculus, Constructor & Integrability Builders -/

/-- Pointwise derivative of `Polynomial.eval P`. -/
lemma hasDerivAt_poly_eval (P : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun x ↦ P.eval x) ((Polynomial.derivative P).eval t) t := by
  induction P using Polynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => convert hp.add hq using 1 <;> simp [funext_iff]
  | monomial n a _ => simpa [Polynomial.derivative_C_mul_X_pow] using
      ((hasDerivAt_pow (n + 1) t).const_mul a)

/-- Continuity of `Polynomial.eval P` on `ℝ`. -/
lemma continuous_poly_eval (P : Polynomial ℝ) : Continuous (fun t ↦ P.eval t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_poly_eval P t).continuousAt

/-- Two real polynomials agreeing on `(0, ∞)` are equal. -/
private lemma poly_eq_of_eqOn_Ioi {P R : Polynomial ℝ}
    (h : ∀ t ∈ Set.Ioi (0 : ℝ), P.eval t = R.eval t) : P = R :=
  Polynomial.eq_of_infinite_eval_eq P R ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ h t ht)

/-- Characterization of `X * (X + 1)` from pointwise values on `(0, ∞)`. -/
lemma eq_X_mul_X_add_one {P : Polynomial ℝ}
    (h : ∀ t ∈ Set.Ioi (0 : ℝ), t * (1 + t) = P.eval t) :
    P = Polynomial.X * (Polynomial.X + 1) :=
  poly_eq_of_eqOn_Ioi fun t ht ↦ by
    simp only [← h t ht, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]; ring

/-- Characterization of `X ^ 2 + 1` from pointwise values on `ℝ`. -/
lemma eq_X_sq_add_one {P : Polynomial ℝ} (h : ∀ t, 1 + t ^ 2 = P.eval t) :
    P = Polynomial.X ^ 2 + 1 :=
  poly_eq_of_eqOn_Ioi fun t _ ↦ by
    simp only [← h t, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]; ring

/-- Degree bound `(Hpoly * Q).natDegree < n` when `Hpoly.natDegree ≤ 2` and
`Q.natDegree + 3 ≤ n`. -/
lemma natDegree_mul_lt {Hpoly Q : Polynomial ℝ} {n : ℕ}
    (hH : Hpoly.natDegree ≤ 2) (hdeg : Q.natDegree + 3 ≤ n) :
    (Hpoly * Q).natDegree < n := by
  have := Polynomial.natDegree_mul_le (p := Hpoly) (q := Q); omega

/-- Degree bound `(derivative (Hpoly * Q)).natDegree + 1 < n` when `Hpoly.natDegree ≤ 2` and
`Q.natDegree + 3 ≤ n`. -/
lemma natDegree_deriv_mul_lt {Hpoly Q : Polynomial ℝ} {n : ℕ}
    (hH : Hpoly.natDegree ≤ 2) (hdeg : Q.natDegree + 3 ≤ n) :
    (Polynomial.derivative (Hpoly * Q)).natDegree + 1 < n := by
  rcases Nat.eq_zero_or_pos (Hpoly * Q).natDegree with hd | hd
  · have := Polynomial.natDegree_derivative_le (p := Hpoly * Q); omega
  · have h1 := Polynomial.natDegree_derivative_lt hd.ne'
    have h2 := Polynomial.natDegree_mul_le (p := Hpoly) (q := Q)
    omega

/-- Elementary power identity `k * (t * t ^ (k - 1)) = k * t ^ k` for `k : ℕ`. -/
lemma pow_sub_one_mul (k : ℕ) (t : ℝ) : (k : ℝ) * (t * t ^ (k - 1)) = (k : ℝ) * t ^ k := by
  cases k with | zero => simp | succ _ => simp [pow_succ']

/-- Image of `(0, ∞)` under `Inv.inv`. -/
lemma inv_image_Ioi : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
  ext x; exact ⟨fun ⟨_, hy, heq⟩ ↦ heq ▸ inv_pos.mpr hy, fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩

/-- Coefficient-wise absolute polynomial evaluation `∑ i ≤ deg P, |P.coeff i| * x ^ i`. -/
noncomputable def absPolyEval (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * x ^ i

/-- Definitional unfolding of `absPolyEval`. -/
lemma absPolyEval_def (P : Polynomial ℝ) (x : ℝ) :
    absPolyEval P x = ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * x ^ i := by
  rw [absPolyEval]

/-- Pointwise bound `|P.eval t| ≤ absPolyEval P |t|`. -/
lemma abs_eval_le_absPolyEval (P : Polynomial ℝ) (t : ℝ) :
    |P.eval t| ≤ absPolyEval P |t| := by
  rw [P.eval_eq_sum_range, absPolyEval]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ by simp [abs_mul, abs_pow])

/-- Polynomial growth bound on `[1, ∞)`. -/
lemma abs_eval_le_sum_mul_pow (P : Polynomial ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |P.eval t| ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * t ^ P.natDegree := by
  have hP := abs_eval_le_absPolyEval P t; rw [abs_of_pos (by linarith : 0 < t), absPolyEval] at hP
  refine hP.trans ?_; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)

private lemma abs_eval_le_sum_mul_add_one_pow (P : Polynomial ℝ) {t : ℝ} (ht : 0 < t) :
    |P.eval t| ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * (t + 1) ^ P.natDegree := by
  have hP := abs_eval_le_absPolyEval P t; rw [abs_of_pos ht, absPolyEval] at hP
  refine hP.trans ?_; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ ht.le (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
    (abs_nonneg _)

private lemma integrable_sum_range_exH {μ : MeasureTheory.Measure ℝ} (m : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ≤ m, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun t ↦ ∑ i ∈ Finset.range (m + 1), f i t) μ := by
  induction m with
  | zero => simpa using hf 0 le_rfl
  | succ m ih =>
    refine ((ih fun i hi ↦ hf i (by omega)).add (hf (m + 1) le_rfl)).congr
      (Filter.Eventually.of_forall fun t ↦ ?_); simp [Finset.sum_range_succ]

/-- Integrability of `P.eval t * g t` on `(0, ∞)` dominated by a radial majorant `B`. -/
lemma integrableOn_poly_mul_of_le_Ioi {g B : ℝ → ℝ} (P : Polynomial ℝ)
    (hg_meas : ContinuousOn g (Set.Ioi 0)) (hg_abs : ∀ t : ℝ, 0 < t → |g t| ≤ B t)
    (hB : ∀ i ≤ P.natDegree, MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ i * B t) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun t ↦ P.eval t * g t) (Set.Ioi 0) := by
  have hfn : (fun t ↦ absPolyEval P t * B t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (t ^ i * B t) := by
    ext t; simp only [absPolyEval, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : MeasureTheory.IntegrableOn (fun t ↦ absPolyEval P t * B t) (Set.Ioi 0) := by
    rw [hfn]; exact integrable_sum_range_exH P.natDegree _ fun i hi ↦ (hB i hi).const_mul _
  refine hsum.mono' (((continuous_poly_eval P).continuousOn.mul hg_meas).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul]; have hP := abs_eval_le_absPolyEval P t; rw [abs_of_pos ht] at hP
  exact mul_le_mul hP (hg_abs t ht) (abs_nonneg _) ((abs_nonneg _).trans hP)

/-- Integrability of `P.eval t * g t` on `ℝ` dominated by a majorant `B`. -/
lemma integrable_poly_mul_of_le_univ {g B : ℝ → ℝ} (P : Polynomial ℝ)
    (hg_meas : Continuous g) (hg_abs : ∀ t : ℝ, |g t| ≤ B t)
    (hB : ∀ i ≤ P.natDegree, MeasureTheory.Integrable (fun t : ℝ ↦ |t| ^ i * B t)) :
    MeasureTheory.Integrable (fun t ↦ P.eval t * g t) := by
  have hfn : (fun t ↦ absPolyEval P |t| * B t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * (|t| ^ i * B t) := by
    ext t; simp only [absPolyEval, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : MeasureTheory.Integrable (fun t ↦ absPolyEval P |t| * B t) := by
    rw [hfn]; exact integrable_sum_range_exH P.natDegree _ fun i hi ↦ (hB i hi).const_mul _
  refine hsum.mono' ((continuous_poly_eval P).mul hg_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (abs_eval_le_absPolyEval P t) (hg_abs t)
    (abs_nonneg _) ((abs_nonneg _).trans (abs_eval_le_absPolyEval P t))

/-- Constructor for a statistical structure **H** supported on `(0, ∞)`. -/
noncomputable def mkStructureHIoi (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    (hcov : ∀ {t}, 0 < t → 0 ≤ covChar t)
    (hf_nonneg : ∀ {n k t}, minOrder ≤ n → 0 < t → 0 ≤ f n k t)
    (hint1 : ∀ {n k}, minOrder ≤ n → validIndex n k → ∫ t in Set.Ioi (0 : ℝ), f n k t = 1)
    (hf_deriv : ∀ {n k t}, minOrder ≤ n → 0 < t → HasDerivAt (f n k) (f' n k t) t)
    (hode : ∀ {n k t}, minOrder ≤ n → 0 < t →
      covChar t * f' n k t = ((k : ℝ) - (n : ℝ) * t) * f n k t)
    (hm1 : ∀ {n}, minOrder ≤ n → momentAdmissible n 1)
    (hm_anti : ∀ {n m₁ m₂}, m₁ ≤ m₂ → momentAdmissible n m₂ → momentAdmissible n m₁)
    (hmom : ∀ {n k m}, minOrder ≤ n → validIndex n k → momentAdmissible n m →
      MeasureTheory.IntegrableOn (fun t ↦ t ^ m * f n k t) (Set.Ioi 0))
    (huv' : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t ∈ Set.Ioi (0 : ℝ), covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      MeasureTheory.IntegrableOn (fun t ↦ (Hpoly * Q).eval t * f' n k t) (Set.Ioi 0))
    (hu'v : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t ∈ Set.Ioi (0 : ℝ), covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      MeasureTheory.IntegrableOn (fun t ↦ (Polynomial.derivative (Hpoly * Q)).eval t * f n k t)
        (Set.Ioi 0))
    (h0 : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t ∈ Set.Ioi (0 : ℝ), covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      Filter.Tendsto (fun t ↦ (Hpoly * Q).eval t * f n k t) (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t ∈ Set.Ioi (0 : ℝ), covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      Filter.Tendsto (fun t ↦ (Hpoly * Q).eval t * f n k t) Filter.atTop (𝓝 0)) :
    StatisticalStructureH where
  support := Set.Ioi 0; interior_nonempty := ⟨1, by rw [isOpen_Ioi.interior_eq]; norm_num⟩
  minOrder := minOrder; validIndex := validIndex; momentAdmissible := momentAdmissible
  density n k t := if 0 < t then f n k t else 0
  densityDeriv := f'; covChar := covChar
  density_eq_zero_of_notMem ht := ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)
  covChar_nonneg ht := hcov ht
  density_nonneg {_} {_} {t} hn := by
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]; exact hf_nonneg hn ht
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]
  integral_density_eq_one {n k} hn hk := by
    have h_ind : (fun t ↦ if 0 < t then f n k t else 0) = (Set.Ioi (0 : ℝ)).indicator (f n k) := by
      ext t; by_cases ht : 0 < t <;> simp [ht]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Ioi]; exact hint1 hn hk
  hasDerivAt_density {n k t} hn ht := by
    rw [isOpen_Ioi.interior_eq] at ht; refine (hf_deriv hn ht).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s); simp [hs]
  ode_eq {n k t} hn ht := by
    rw [isOpen_Ioi.interior_eq] at ht; have ht' : 0 < t := ht
    simp only [ht', ↓reduceIte]; exact hode hn ht'
  momentAdmissible_one := hm1; momentAdmissible_anti := hm_anti
  integrable_pow_mul_density {n k m} hn hk hm := by
    have h1 := hmom hn hk hm; rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi] at h1
    refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_); by_cases ht : 0 < t <;> simp [ht]
  integral_covChar_mul_poly_mul_densityDeriv {n k} hn hk Hpoly Q hcov' hdeg := by
    rw [isOpen_Ioi.interior_eq]
    have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_poly_eval (Hpoly * Q) t) (fun t ht ↦ hf_deriv hn ht)
      (huv' hn hk Hpoly Q hcov' hdeg) (hu'v hn hk Hpoly Q hcov' hdeg)
      (h0 hn hk Hpoly Q hcov' hdeg) (hinf hn hk Hpoly Q hcov' hdeg)
    simp only [sub_self, zero_sub] at hibp; refine hibp.trans ?_; congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      fun t (ht : 0 < t) ↦ by simp [ht]
  ae_eq_interior _ := by
    rw [isOpen_Ioi.interior_eq]
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))ᶜ, _ = 0
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi.compl]
    exact Filter.Eventually.of_forall fun t (ht : ¬ 0 < t) ↦ by simp [ht]

/-- Constructor for a statistical structure **H** supported on all of `ℝ`. -/
noncomputable def mkStructureHUniv (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    (hcov : ∀ t, 0 ≤ covChar t) (hf_nonneg : ∀ {n k t}, minOrder ≤ n → 0 ≤ f n k t)
    (hint1 : ∀ {n k}, minOrder ≤ n → validIndex n k → ∫ t, f n k t = 1)
    (hf_deriv : ∀ {n k t}, minOrder ≤ n → HasDerivAt (f n k) (f' n k t) t)
    (hode : ∀ {n k t}, minOrder ≤ n →
      covChar t * f' n k t = ((k : ℝ) - (n : ℝ) * t) * f n k t)
    (hm1 : ∀ {n}, minOrder ≤ n → momentAdmissible n 1)
    (hm_anti : ∀ {n m₁ m₂}, m₁ ≤ m₂ → momentAdmissible n m₂ → momentAdmissible n m₁)
    (hmom : ∀ {n k m}, minOrder ≤ n → validIndex n k → momentAdmissible n m →
      MeasureTheory.Integrable (fun t ↦ t ^ m * f n k t))
    (huv' : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t, covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      MeasureTheory.Integrable (fun t ↦ (Hpoly * Q).eval t * f' n k t))
    (hu'v : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t, covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      MeasureTheory.Integrable (fun t ↦ (Polynomial.derivative (Hpoly * Q)).eval t * f n k t))
    (hbot : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t, covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      Filter.Tendsto (fun t ↦ (Hpoly * Q).eval t * f n k t) Filter.atBot (𝓝 0))
    (htop : ∀ {n k}, minOrder ≤ n → validIndex n k → ∀ Hpoly Q : Polynomial ℝ,
      (∀ t, covChar t = Hpoly.eval t) → momentAdmissible n (Q.natDegree + 1) →
      Filter.Tendsto (fun t ↦ (Hpoly * Q).eval t * f n k t) Filter.atTop (𝓝 0)) :
    StatisticalStructureH where
  support := Set.univ; interior_nonempty := ⟨0, by simp⟩
  minOrder := minOrder; validIndex := validIndex; momentAdmissible := momentAdmissible
  density := f; densityDeriv := f'; covChar := covChar
  density_eq_zero_of_notMem ht := False.elim (ht (Set.mem_univ _))
  covChar_nonneg _ := hcov _; density_nonneg hn := hf_nonneg hn
  integral_density_eq_one hn hk := hint1 hn hk
  hasDerivAt_density hn _ := hf_deriv hn; ode_eq hn _ := hode hn
  momentAdmissible_one := hm1; momentAdmissible_anti := hm_anti
  integrable_pow_mul_density hn hk hm := hmom hn hk hm
  integral_covChar_mul_poly_mul_densityDeriv hn hk Hpoly Q hcov' hdeg := by
    rw [interior_univ, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ]
    simpa only [sub_zero, zero_sub] using MeasureTheory.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_poly_eval (Hpoly * Q) t) (fun t _ ↦ hf_deriv hn)
      (huv' hn hk Hpoly Q (fun t ↦ hcov' t (Set.mem_univ t)) hdeg)
      (hu'v hn hk Hpoly Q (fun t ↦ hcov' t (Set.mem_univ t)) hdeg)
      (hbot hn hk Hpoly Q (fun t ↦ hcov' t (Set.mem_univ t)) hdeg)
      (htop hn hk Hpoly Q (fun t ↦ hcov' t (Set.mem_univ t)) hdeg)
  ae_eq_interior _ := by simp [Filter.EventuallyEq]

/-- Support of `mkStructureHIoi` is `(0, ∞)`. -/
lemma mkStructureHIoi_support (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf :
    (mkStructureHIoi minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf).support =
      Set.Ioi 0 := by rw [mkStructureHIoi]

/-- Covariance characteristic of `mkStructureHIoi`. -/
lemma mkStructureHIoi_covChar (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf :
    (mkStructureHIoi minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf).covChar =
      covChar := by rw [mkStructureHIoi]

/-- Support of `mkStructureHUniv` is `ℝ`. -/
lemma mkStructureHUniv_support (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop :
    (mkStructureHUniv minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop).support =
      Set.univ := by rw [mkStructureHUniv]

/-- Covariance characteristic of `mkStructureHUniv`. -/
lemma mkStructureHUniv_covChar (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop :
    (mkStructureHUniv minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop).covChar =
      covChar := by rw [mkStructureHUniv]

/-- Minimum order of `mkStructureHIoi`. -/
lemma mkStructureHIoi_minOrder (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf :
    (mkStructureHIoi minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf).minOrder =
      minOrder := by rw [mkStructureHIoi]

/-- Valid-index predicate of `mkStructureHIoi`. -/
lemma mkStructureHIoi_validIndex (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf :
    (mkStructureHIoi minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf).validIndex =
      validIndex := by rw [mkStructureHIoi]

/-- Moment-admissibility predicate of `mkStructureHIoi`. -/
lemma mkStructureHIoi_momentAdmissible (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf :
    (mkStructureHIoi minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf).momentAdmissible =
      momentAdmissible := by rw [mkStructureHIoi]

/-- Density function of `mkStructureHIoi`. -/
lemma mkStructureHIoi_density (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf :
    (mkStructureHIoi minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v h0 hinf).density =
      fun n k t ↦ if 0 < t then f n k t else 0 := by rw [mkStructureHIoi]

/-- Minimum order of `mkStructureHUniv`. -/
lemma mkStructureHUniv_minOrder (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop :
    (mkStructureHUniv minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop).minOrder =
      minOrder := by rw [mkStructureHUniv]

/-- Valid-index predicate of `mkStructureHUniv`. -/
lemma mkStructureHUniv_validIndex (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop :
    (mkStructureHUniv minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop).validIndex =
      validIndex := by rw [mkStructureHUniv]

/-- Moment-admissibility predicate of `mkStructureHUniv`. -/
lemma mkStructureHUniv_momentAdmissible (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop :
    (mkStructureHUniv minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop).momentAdmissible =
      momentAdmissible := by rw [mkStructureHUniv]

/-- Density function of `mkStructureHUniv`. -/
lemma mkStructureHUniv_density (minOrder : ℕ)
    (validIndex momentAdmissible : ℕ → ℕ → Prop) (f f' : ℕ → ℕ → ℝ → ℝ) (covChar : ℝ → ℝ)
    hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop :
    (mkStructureHUniv minOrder validIndex momentAdmissible f f' covChar
      hcov hf_nonneg hint1 hf_deriv hode hm1 hm_anti hmom huv' hu'v hbot htop).density =
      f := by rw [mkStructureHUniv]

private lemma tendsto_rpow_mul_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ s * Real.exp (-r * t)) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hscale := (((Real.Gamma_integrand_isLittleO s).trans_tendsto h1).comp
    (Filter.tendsto_id.const_mul_atTop hr)).const_mul (r ^ (-s))
  rw [mul_zero] at hscale; refine hscale.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, id_eq]; rw [Real.mul_rpow hr.le ht.le]
  have hexp : Real.exp (-(r * t)) = Real.exp (-r * t) := by ring_nf
  rw [hexp]; calc r ^ (-s) * (Real.exp (-r * t) * (r ^ s * t ^ s)) =
        (r ^ (-s) * r ^ s) * (t ^ s * Real.exp (-r * t)) := by ring
    _ = t ^ s * Real.exp (-r * t) := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma tendsto_poly_mul_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) (k : ℕ) (P : Polynomial ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ P.eval t * (t ^ k * Real.exp (-r * t))) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  let C := ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|
  have hC : 0 ≤ C := by positivity
  have ht_lim : Filter.Tendsto (fun t : ℝ ↦ C * (t ^ (k : ℝ) * Real.exp (-r * t) +
      t ^ (((P.natDegree + k : ℕ) : ℝ)) * Real.exp (-r * t))) Filter.atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using ((tendsto_rpow_mul_exp_neg_mul_atTop hr k).add
      (tendsto_rpow_mul_exp_neg_mul_atTop hr (P.natDegree + k))).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_lim
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht1
  have hexp : 0 < t ^ k * Real.exp (-r * t) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hexp]
  calc |P.eval t| * (t ^ k * Real.exp (-r * t)) ≤
        (C * t ^ P.natDegree) * (t ^ k * Real.exp (-r * t)) :=
        mul_le_mul_of_nonneg_right (abs_eval_le_sum_mul_pow P ht1.le) hexp.le
    _ ≤ C * (t ^ (k : ℝ) * Real.exp (-r * t) +
          t ^ (((P.natDegree + k : ℕ) : ℝ)) * Real.exp (-r * t)) := by
        simp only [Real.rpow_natCast, pow_add]; nlinarith [mul_nonneg hC hexp.le]

private lemma integral_Ioo_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.add_zero, integral_pow,
      zero_pow (Nat.succ_ne_zero a), one_pow, sub_zero, Nat.cast_add, Nat.cast_one,
      Nat.factorial_succ, Nat.cast_mul]; field_simp
  | succ b ih =>
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t ↦ -(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t ↦ t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ a
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    have hu : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' t) t := fun t _ ↦ by
      refine ((((hasDerivAt_id t).const_sub (1 : ℝ)).pow (b + 1))).congr_deriv ?_; dsimp [u']; ring
    have hv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' t) t := fun t _ ↦ by
      convert ((hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ)) using 1
      dsimp [v']; field_simp [ha1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by dsimp [u']; fun_prop) 0 1)
      (Continuous.intervalIntegrable (by dsimp [v']; fun_prop) 0 1)
    rw [show (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) = ∫ t in (0 : ℝ)..1, u t * v' t from
        intervalIntegral.integral_congr fun t _ ↦ by dsimp [u, v']; ring, hibp]
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by simp [u, v, zero_pow (Nat.succ_ne_zero _)]
    have hsub_int : (∫ t in (0 : ℝ)..1, u' t * v t) = -((((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a + 1) * (1 - t) ^ b) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hfn : (fun t ↦ u' t * v t) = fun t ↦
          (-(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) * (t ^ (a + 1) * (1 - t) ^ b) := by
        ext t; dsimp [u', v]; ring
      rw [hfn, intervalIntegral.integral_const_mul, neg_mul]
    rw [hbnd, zero_sub, hsub_int, neg_neg, ih (a + 1),
      show ((a + (b + 1) + 1).factorial : ℝ) = ((a + 1 + b + 1).factorial : ℝ) by congr 2; omega]
    simp only [Nat.factorial_succ, Nat.cast_mul]; field_simp [ha1]

private lemma integrableOn_betaPrime_poly {n k : ℕ} (P : Polynomial ℝ) (hP : P.natDegree + 1 < n) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ P.eval t * (t ^ k * ((1 + t) ^ (n + k))⁻¹))
      (Set.Ioi 0) := by
  refine integrableOn_poly_mul_of_le_Ioi P
    (by fun_prop (disch := intro t (ht : 0 < t); positivity))
    (fun t ht ↦ by rw [abs_of_pos (by positivity), add_comm 1 t]) fun i hi ↦ ?_
  have hlt : (i : ℝ) - (n : ℝ) < -1 := by
    have : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (show i + 1 < n by omega)
    linarith
  refine (integrableOn_add_rpow_Ioi_of_lt hlt (by norm_num : (-1 : ℝ) < 0)).mono'
    (ContinuousOn.aestronglyMeasurable
      (by fun_prop (disch := intro t (ht : 0 < t); positivity)) measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hpos : 0 < t + 1 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow_le : t ^ i * t ^ k ≤ (t + 1) ^ (i + k) := by
    rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ ht.le (by linarith) i)
      (pow_le_pow_left₀ ht.le (by linarith) k) (by positivity) (by positivity)
  calc t ^ i * (t ^ k * ((t + 1) ^ (n + k))⁻¹) ≤ (t + 1) ^ (i + k) * ((t + 1) ^ (n + k))⁻¹ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = (t + 1) ^ ((i : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_natCast (t + 1) (i + k), ← Real.rpow_natCast (t + 1) (n + k),
          ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, Nat.cast_add, Nat.cast_add]; ring_nf

private lemma integrableOn_gamma_poly {n k : ℕ} (hn : 1 ≤ n) (P : Polynomial ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ P.eval t * (t ^ k * Real.exp (-(n : ℝ) * t)))
      (Set.Ioi 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine integrableOn_poly_mul_of_le_Ioi P (by fun_prop)
    (fun _ ht ↦ by rw [abs_of_pos (by positivity)]) fun i _ ↦ ?_
  have hle : (1 : ℝ) ≤ (i + k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ i + k + 1)
  have h1 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t ^ (((i + k + 1 : ℕ) : ℝ) - 1) * Real.exp (-(n : ℝ) * t ^ (1 : ℝ)))
      (Set.Ioi 0) := integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one hn_pos
  refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  have hpow : t ^ (((i + k + 1 : ℕ) : ℝ) - 1) = t ^ i * t ^ k := by
    rw [show ((i + k + 1 : ℕ) : ℝ) - 1 = ((i + k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_add]
  dsimp only; rw [hpow, Real.rpow_one]; ring

private lemma hasDerivAt_beta_kern (n k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * s ^ k * (1 - s) ^ (n - k))
      (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * ((k : ℝ) * t ^ (k - 1) * (1 - t) ^ (n - k) -
        ((n - k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (n - k - 1))) t := by
  convert (((hasDerivAt_pow k t).mul (((hasDerivAt_id t).const_sub 1).pow (n - k))).const_mul
    (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ))) using 1
  · ext s; simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; ring
  · simp only [Pi.pow_apply, id_eq]; ring

/-! ### Lemma 3, Structures 1–3 (`matstud__6_.tex:277-293`) -/

/-- Structure `(-1, 1, 0)` (`arXiv:2512.07870`, Lemma 3): Beta densities on `(0, 1)`. -/
noncomputable def betaStructureH : StatisticalStructureH where
  support := Set.Ioo 0 1; interior_nonempty := ⟨1 / 2, by rw [isOpen_Ioo.interior_eq]; norm_num⟩
  minOrder := 1; validIndex n k := k ≤ n; momentAdmissible _ _ := True
  density n k t := if t ∈ Set.Ioo (0 : ℝ) 1 then
    ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * t ^ k * (1 - t) ^ (n - k) else 0
  densityDeriv n k t := ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) *
    ((k : ℝ) * t ^ (k - 1) * (1 - t) ^ (n - k) - ((n - k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (n - k - 1))
  covChar t := t * (1 - t)
  density_eq_zero_of_notMem ht := ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)
  covChar_nonneg ht := mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)
  density_nonneg {_} {_} {t} _ := by
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
      have h0 : 0 ≤ t := ht.1.le; have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le; positivity
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]
  integral_density_eq_one {n k} _ hk := by
    have h_ind : (fun t ↦ if t ∈ Set.Ioo (0 : ℝ) 1 then
        ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * t ^ k * (1 - t) ^ (n - k) else 0) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun t ↦ (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ)) * (t ^ k * (1 - t) ^ (n - k))) := by
      ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [ht, mul_assoc]
    rw [h_ind, MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.integral_const_mul,
      integral_Ioo_pow_mul_one_sub_pow, Nat.choose_eq_factorial_div_factorial hk]
    have hkf : ((k.factorial * (n - k).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    rw [show k + (n - k) + 1 = n + 1 by omega,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk) hkf,
      show (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) by
        simp [Nat.factorial_succ], Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hn1, hnf, hkf1, hnkf]
  hasDerivAt_density {n k t} _ ht := by
    rw [isOpen_Ioo.interior_eq] at ht; refine (hasDerivAt_beta_kern n k t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)]
  ode_eq {n k t} _ ht := by
    rw [isOpen_Ioo.interior_eq] at ht; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    by_cases hkn : k ≤ n
    · have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      calc t * (1 - t) * (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * ((k : ℝ) * t ^ (k - 1) *
              (1 - t) ^ (n - k) - ((n - k : ℕ) : ℝ) * t ^ k * (1 - t) ^ (n - k - 1))) =
          ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * (((k : ℝ) * (t * t ^ (k - 1))) *
            (1 - t) ^ (n - k + 1) - ((n - k : ℕ) : ℝ) * ((1 - t) * (1 - t) ^ (n - k - 1)) *
            t ^ (k + 1)) := by rw [pow_succ', pow_succ']; ring
        _ = ((k : ℝ) - (n : ℝ) * t) * (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) *
              t ^ k * (1 - t) ^ (n - k)) := by
            rw [pow_sub_one_mul, pow_sub_one_mul, hcast, pow_succ', pow_succ']; ring
    · have hlt : n < k := Nat.not_le.mp hkn
      simp [Nat.sub_eq_zero_of_le hlt.le, Nat.choose_eq_zero_of_lt hlt]
  momentAdmissible_one _ := trivial; momentAdmissible_anti _ _ := trivial
  integrable_pow_mul_density {n k m} _ _ _ := by
    have hint_oo : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ m *
        (((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * t ^ k * (1 - t) ^ (n - k))) (Set.Ioo 0 1) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioo] at hint_oo
    refine hint_oo.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [ht]
  integral_covChar_mul_poly_mul_densityDeriv {n k} _ _ Hpoly Q hcov _ := by
    rw [isOpen_Ioo.interior_eq]
    have hH0 : Hpoly.eval 0 = 0 := tendsto_nhds_unique
      (((continuous_poly_eval Hpoly).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ (hcov t ht).symm))
      ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by norm_num))
    have hH1 : Hpoly.eval 1 = 0 := tendsto_nhds_unique
      (((continuous_poly_eval Hpoly).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ (hcov t ht).symm))
      ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by norm_num))
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hasDerivAt_poly_eval (Hpoly * Q) t) (fun t _ ↦ hasDerivAt_beta_kern n k t)
        (Continuous.intervalIntegrable (continuous_poly_eval _) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [Polynomial.eval_mul, hH0, hH1, zero_mul, sub_zero, zero_sub,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
  ae_eq_interior _ := by
    rw [isOpen_Ioo.interior_eq]
    change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)ᶜ, _ = 0
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo.compl]
    exact Filter.Eventually.of_forall fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)

/-- Structure `(1, 1, 0)` (`arXiv:2512.07870`, Lemma 3): Beta-prime densities on `(0, ∞)`. -/
noncomputable def betaPrimeStructureH : StatisticalStructureH :=
  mkStructureHIoi 4 (fun _ _ ↦ True) (fun n m ↦ m + 2 ≤ n)
    (fun n k t ↦ ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * t ^ k * ((1 + t) ^ (n + k))⁻¹)
    (fun n k t ↦ ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * ((k : ℝ) * t ^ (k - 1) *
      ((1 + t) ^ (n + k))⁻¹ - ((n + k : ℕ) : ℝ) * t ^ k * ((1 + t) ^ (n + k + 1))⁻¹))
    (fun t ↦ t * (1 + t)) (fun ht ↦ mul_nonneg ht.le (by linarith)) (fun _ ht ↦ by positivity)
    (by
      intro n k hn _; simp_rw [mul_assoc]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      let f : ℝ → ℝ := fun u ↦ u / (1 - u)
      have hf_img : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioi 0 := by
        ext t; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
        refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ div_pos hu.1 (sub_pos.mpr hu.2), fun ht ↦ ?_⟩
        refine ⟨t / (1 + t),
          ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        dsimp [f]; field_simp [show 1 + t ≠ 0 by linarith]; ring
      have hf_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (((1 - u) ^ 2)⁻¹) u := fun u hu ↦ by
        convert ((hasDerivAt_id u).div ((hasDerivAt_id u).const_sub (1 : ℝ))
          (sub_ne_zero.mpr hu.2.ne')) using 1
        · ext s; simp [f]
        · simp only [id_eq]; field_simp [sub_ne_zero.mpr hu.2.ne']; ring
      have hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1) := monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
        (fun u hu ↦ (hf_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by rw [(hf_deriv u (interior_subset hu)).deriv]; positivity)
      rw [← hf_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioo (fun u hu ↦ (hf_deriv u hu).hasDerivWithinAt) hf_mono]
      have hsub_eq :
          (∫ u in Set.Ioo (0 : ℝ) 1, ((1 - u) ^ 2)⁻¹ • (f u ^ k * ((1 + f u) ^ (n + k))⁻¹)) =
          ∫ u in Set.Ioo (0 : ℝ) 1, u ^ k * (1 - u) ^ (n - 2) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
        have h1f : 1 + f u = (1 - u)⁻¹ := by dsimp [f]; field_simp [h1u]; ring
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        dsimp [f]; rw [h1f, div_pow, inv_pow, inv_inv, pow_add, pow_add]
        simp only [Nat.add_sub_cancel, pow_two]; field_simp [h1u]
      rw [hsub_eq, integral_Ioo_pow_mul_one_sub_pow,
        Nat.choose_eq_factorial_div_factorial (by omega : k ≤ n + k - 1),
        show n + k - 1 - k = n - 1 by omega, show k + (n - 2) + 1 = n + k - 1 by omega]
      have hkf : ((k.factorial * (n - 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      have hdvd : k.factorial * (n - 1).factorial ∣ (n + k - 1).factorial := by
        simpa [show n + k - 1 - k = n - 1 by omega] using
          Nat.factorial_mul_factorial_dvd_factorial (by omega : k ≤ n + k - 1)
      rw [Nat.cast_div hdvd hkf]
      have hfac_n : (((n - 1).factorial : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) * (((n - 2).factorial : ℕ) : ℝ) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; simp [Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_mul, hfac_n]
      have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkf' : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hn2f : (((n - 2).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnkf : (((n + k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hn1, hkf', hn2f, hnkf])
    (by
      intro n k t _ ht; have h1t : 1 + t ≠ 0 := by linarith
      have hd2 : HasDerivAt (fun s : ℝ ↦ ((1 + s) ^ (n + k))⁻¹)
          (-((((n + k : ℕ) : ℝ) * (1 + t) ^ (n + k - 1)) / ((1 + t) ^ (n + k)) ^ 2)) t := by
        refine ((((hasDerivAt_id t).const_add 1).pow (n + k)).inv
          (pow_ne_zero _ h1t)).congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]; ring
      convert (((hasDerivAt_pow k t).mul hd2).const_mul
        (((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ))) using 1
      · ext s; simp only [Pi.mul_apply]; ring
      · obtain ⟨m, hm⟩ : ∃ m, n + k = m + 1 := ⟨n + k - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ (1 + t) m]; field_simp [h1t]; ring)
    (by
      intro n k t _ ht; have h1t : 1 + t ≠ 0 := by linarith
      calc t * (1 + t) * (((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) *
            ((k : ℝ) * t ^ (k - 1) * ((1 + t) ^ (n + k))⁻¹ -
              ((n + k : ℕ) : ℝ) * t ^ k * ((1 + t) ^ (n + k + 1))⁻¹)) =
          ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * (((k : ℝ) * (t * t ^ (k - 1))) *
            (1 + t) * ((1 + t) ^ (n + k))⁻¹ - ((n + k : ℕ) : ℝ) * t ^ (k + 1) *
            ((1 + t) * ((1 + t) ^ (n + k + 1))⁻¹)) := by rw [pow_succ']; ring
        _ = ((k : ℝ) - (n : ℝ) * t) * (((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) *
              t ^ k * ((1 + t) ^ (n + k))⁻¹) := by
            rw [pow_sub_one_mul, pow_succ' (1 + t) (n + k), mul_inv, mul_inv_cancel_left₀ h1t,
              Nat.cast_add, pow_succ']; ring)
    (fun hn ↦ by omega) (fun hle h ↦ by omega)
    (fun {n k m} _ _ hm ↦ by
      have hdegm : (Polynomial.X ^ m : Polynomial ℝ).natDegree + 1 < n := by
        have := Polynomial.natDegree_X_pow_le (R := ℝ) (n := m); omega
      exact MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_betaPrime_poly (k := k) (Polynomial.X ^ m) hdegm).const_mul
          (((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ)))
        (fun t _ ↦ by simp only [Polynomial.eval_pow, Polynomial.eval_X]; ring_nf)
        measurableSet_Ioi)
    (by
      intro n k _ _ Hpoly Q hcov hdeg
      let C := ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ)
      have hHq := eq_X_mul_X_add_one hcov
      have hdeg1 : (Polynomial.X * Q).natDegree + 1 < n := by
        have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := Q)
        have : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
        omega
      have h1 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ C * (k : ℝ) * ((Hpoly * Q).eval t *
          (t ^ (k - 1) * ((1 + t) ^ (n + k))⁻¹))) (Set.Ioi 0) := by
        cases k with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_mul]; exact MeasureTheory.integrableOn_zero
        | succ k' =>
          refine MeasureTheory.IntegrableOn.congr_fun
            ((integrableOn_betaPrime_poly (k := k') (Polynomial.X * Q) hdeg1).const_mul
              (C * ((k' + 1 : ℕ) : ℝ))) (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
          simp only [hHq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_one, Nat.succ_sub_one, Nat.add_succ,
            pow_succ' (1 + t) (n + k'), mul_inv]
          field_simp [show 1 + t ≠ 0 by linarith]; ring
      have h2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (Hpoly * Q).eval t *
          (t ^ k * ((1 + t) ^ (n + k + 1))⁻¹)) (Set.Ioi 0) := by
        refine (integrableOn_betaPrime_poly (k := k) (Polynomial.X * Q) hdeg1).congr_fun
          (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        simp only [hHq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one, pow_succ' (1 + t) (n + k), mul_inv]
        field_simp [show 1 + t ≠ 0 by linarith]; ring
      refine MeasureTheory.IntegrableOn.congr_fun
        (h1.sub (h2.const_mul (C * ((n + k : ℕ) : ℝ))))
        (fun t _ ↦ by simp only [Pi.sub_apply]; dsimp [C]; ring) measurableSet_Ioi)
    (fun {n k} _ _ Hpoly Q hcov hdeg ↦ by
      have hH : Hpoly.natDegree ≤ 2 := by
        rw [eq_X_mul_X_add_one hcov]
        have : (Polynomial.X + 1 : Polynomial ℝ).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (by simp)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      exact MeasureTheory.IntegrableOn.congr_fun
        ((integrableOn_betaPrime_poly (k := k) (Polynomial.derivative (Hpoly * Q))
          (natDegree_deriv_mul_lt hH hdeg)).const_mul
          (((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ)))
        (fun t _ ↦ by ring) measurableSet_Ioi)
    (by
      intro n k _ _ Hpoly Q hcov _
      have hHq := eq_X_mul_X_add_one hcov
      have hc : ContinuousAt (fun t ↦ (Hpoly * Q).eval t *
          (((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * t ^ k *
            ((1 + t) ^ (n + k))⁻¹)) 0 :=
        (continuous_poly_eval _).continuousAt.mul (((continuous_const.mul
          (continuous_pow k)).continuousAt).mul
          ((((continuous_const.add continuous_id).pow (n + k)).continuousAt).inv₀ (by norm_num)))
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).trans ?_; simp [hHq])
    (by
      intro n k _ _ Hpoly Q hcov hdeg
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      let C := ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ)
      let CQ := (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) * C
      have hC_nn : 0 ≤ C := by positivity
      have hlt : (Q.natDegree : ℝ) + 2 - (n : ℝ) < 0 := by
        have : (Q.natDegree : ℝ) + 2 < (n : ℝ) := by
          exact_mod_cast (show Q.natDegree + 2 < n by omega)
        linarith
      have ht_lim : Filter.Tendsto (fun t : ℝ ↦ CQ * (t + 1) ^ ((Q.natDegree : ℝ) + 2 - (n : ℝ)))
          Filter.atTop (𝓝 0) := by
        have h1 := tendsto_rpow_neg_atTop (by linarith : 0 < -((Q.natDegree : ℝ) + 2 - (n : ℝ)))
        simpa [neg_neg, mul_zero] using
          (h1.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)).const_mul CQ
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht_lim
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have hpos : 0 < t + 1 := by linarith
      have hinv_pos : 0 < ((1 + t) ^ (n + k))⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
      have hck_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * t ^ k := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Polynomial.eval_mul, abs_mul, ← hcov t ht,
        abs_of_pos (mul_pos ht (by linarith)), abs_of_nonneg hck_nn, abs_of_pos hinv_pos,
        add_comm 1 t]
      have hquad : t * (t + 1) ≤ (t + 1) ^ 2 := by nlinarith
      have hpowk : t ^ k ≤ (t + 1) ^ k := pow_le_pow_left₀ ht.le (by linarith) k
      have hn1 : 0 ≤ C * t ^ k * ((t + 1) ^ (n + k))⁻¹ := by positivity
      have hn2 : 0 ≤ (t + 1) ^ 2 * ((∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) *
          (t + 1) ^ Q.natDegree) := by positivity
      have hn3 : 0 ≤ ((t + 1) ^ (n + k))⁻¹ := by positivity
      calc (t * (t + 1)) * |Q.eval t| * (C * t ^ k * ((t + 1) ^ (n + k))⁻¹) ≤
            (t + 1) ^ 2 * ((∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) *
              (t + 1) ^ Q.natDegree) * (C * (t + 1) ^ k * ((t + 1) ^ (n + k))⁻¹) := by
              exact mul_le_mul (mul_le_mul hquad (abs_eval_le_sum_mul_add_one_pow Q ht)
                (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpowk hC_nn) hn3) hn1 hn2
        _ = CQ * (t + 1) ^ ((Q.natDegree : ℝ) + 2 - (n : ℝ)) := by
              dsimp [CQ]
              rw [← Real.rpow_natCast (t + 1) 2, ← Real.rpow_natCast (t + 1) Q.natDegree,
                ← Real.rpow_natCast (t + 1) k, ← Real.rpow_natCast (t + 1) (n + k),
                ← Real.rpow_neg hpos.le]
              calc (t + 1) ^ (2 : ℝ) * ((∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) *
                    (t + 1) ^ (Q.natDegree : ℝ)) * (C * (t + 1) ^ (k : ℝ) *
                    (t + 1) ^ (-((n + k : ℕ) : ℝ))) =
                  (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) * C *
                    (((t + 1) ^ (2 : ℝ) * (t + 1) ^ (Q.natDegree : ℝ)) *
                      ((t + 1) ^ (k : ℝ) * (t + 1) ^ (-((n + k : ℕ) : ℝ)))) := by ring
                _ = (∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i|) * C *
                    (t + 1) ^ ((Q.natDegree : ℝ) + 2 - (n : ℝ)) := by
                    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos,
                      Nat.cast_add]; ring_nf)

/-- Structure `(0, 1, 0)` (`arXiv:2512.07870`, Lemma 3): Gamma densities on `(0, ∞)`. -/
noncomputable def gammaStructureH : StatisticalStructureH :=
  mkStructureHIoi 1 (fun _ _ ↦ True) (fun _ _ ↦ True)
    (fun n k t ↦ ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k * Real.exp (-(n : ℝ) * t))
    (fun n k t ↦ ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
      ((k : ℝ) * t ^ (k - 1) - (n : ℝ) * t ^ k) * Real.exp (-(n : ℝ) * t))
    (fun t ↦ t) (fun ht ↦ ht.le) (fun _ ht ↦ by positivity)
    (by
      intro n k hn _; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h_int := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((k + 1 : ℕ) : ℝ)) (r := (n : ℝ))
        (Nat.cast_pos.mpr (Nat.succ_pos k)) hn_pos
      simp only [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial] at h_int
      have hcongr : (∫ t in Set.Ioi (0 : ℝ), ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k *
          Real.exp (-(n : ℝ) * t)) = ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
            ∫ t in Set.Ioi (0 : ℝ), t ^ ((k : ℝ) + 1 - 1) * Real.exp (-((n : ℝ) * t)) := by
        simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul]
        congr 1; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
      rw [hcongr, h_int, one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_natCast (n : ℝ) (k + 1),
        ← Real.rpow_neg hn_pos.le, Nat.cast_add, Nat.cast_one]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc ((n : ℝ) ^ ((k : ℝ) + 1) / (k.factorial : ℝ)) *
              ((n : ℝ) ^ (-((k : ℝ) + 1)) * (k.factorial : ℝ)) =
            ((k.factorial : ℝ) / (k.factorial : ℝ)) *
              ((n : ℝ) ^ ((k : ℝ) + 1) * (n : ℝ) ^ (-((k : ℝ) + 1))) := by ring
        _ = 1 := by
            rw [div_self hkf, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one])
    (by
      intro n k t _ _
      convert (((hasDerivAt_pow k t).mul (((hasDerivAt_id t).const_mul (-(n : ℝ))).exp)).const_mul
        ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ))) using 1
      · ext s; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring)
    (by
      intro n k t _ _
      calc t * (((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
              ((k : ℝ) * t ^ (k - 1) - (n : ℝ) * t ^ k) * Real.exp (-(n : ℝ) * t)) =
            ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
              ((k : ℝ) * (t * t ^ (k - 1)) - (n : ℝ) * t ^ (k + 1)) *
              Real.exp (-(n : ℝ) * t) := by rw [pow_succ']; ring
        _ = ((k : ℝ) - (n : ℝ) * t) * (((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k *
              Real.exp (-(n : ℝ) * t)) := by rw [pow_sub_one_mul, pow_succ']; ring)
    (fun _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun {n k m} hn _ _ ↦ MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_gamma_poly (k := k) hn (Polynomial.X ^ m)).const_mul
        ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)))
      (fun t _ ↦ by simp only [Polynomial.eval_pow, Polynomial.eval_X]; ring) measurableSet_Ioi)
    (by
      intro n k hn _ Hpoly Q _ _
      let C := (n : ℝ) ^ (k + 1) / (k.factorial : ℝ)
      have h1 := integrableOn_gamma_poly (k := k - 1) hn ((Hpoly * Q) * Polynomial.C (k : ℝ))
      have h2 := integrableOn_gamma_poly (k := k) hn ((Hpoly * Q) * Polynomial.C (n : ℝ))
      refine MeasureTheory.IntegrableOn.congr_fun ((h1.const_mul C).sub (h2.const_mul C))
        (fun t _ ↦ by
          simp only [Pi.sub_apply, Polynomial.eval_mul, Polynomial.eval_C]; dsimp [C]; ring)
        measurableSet_Ioi)
    (fun {n k} hn _ Hpoly Q _ _ ↦ MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_gamma_poly (k := k) hn (Polynomial.derivative (Hpoly * Q))).const_mul
        ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ))) (fun t _ ↦ by ring) measurableSet_Ioi)
    (by
      intro n k _ _ Hpoly Q hcov _
      have hHq : Hpoly = Polynomial.X := poly_eq_of_eqOn_Ioi fun t ht ↦ by simp [← hcov t ht]
      have hc : ContinuousAt (fun t ↦ (Hpoly * Q).eval t *
          (((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k * Real.exp (-(n : ℝ) * t))) 0 :=
        (continuous_poly_eval _).continuousAt.mul (by fun_prop)
      refine (hc.tendsto.mono_left nhdsWithin_le_nhds).trans ?_; simp [hHq])
    (fun {n k} hn _ Hpoly Q _ _ ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      simpa only [mul_zero] using
        ((tendsto_poly_mul_exp_neg_mul_atTop hn_pos k (Hpoly * Q)).const_mul
          ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ))).congr'
          (Filter.Eventually.of_forall fun t ↦ by ring))

/-! ### Public API Lemmas (`betaStructureH`, `betaPrimeStructureH`, `gammaStructureH`) -/

@[simp] theorem betaStructureH_support : betaStructureH.support = Set.Ioo 0 1 := by
  dsimp only [betaStructureH]
@[simp] theorem betaStructureH_covChar (t : ℝ) : betaStructureH.covChar t = t * (1 - t) := by
  dsimp only [betaStructureH]
@[simp] theorem betaStructureH_minOrder : betaStructureH.minOrder = 1 := by
  dsimp only [betaStructureH]
@[simp] theorem betaStructureH_validIndex (n k : ℕ) :
    betaStructureH.validIndex n k ↔ k ≤ n := by
  dsimp only [betaStructureH]; rfl
@[simp] theorem betaStructureH_momentAdmissible (n m : ℕ) :
    betaStructureH.momentAdmissible n m ↔ True := by
  dsimp only [betaStructureH]; rfl
@[simp] theorem betaStructureH_density (n k : ℕ) (t : ℝ) :
    betaStructureH.density n k t = if t ∈ Set.Ioo (0 : ℝ) 1 then
      ((n + 1 : ℕ) : ℝ) * (Nat.choose n k : ℝ) * t ^ k * (1 - t) ^ (n - k) else 0 := by
  dsimp only [betaStructureH]

@[simp] theorem betaPrimeStructureH_support : betaPrimeStructureH.support = Set.Ioi 0 := by
  dsimp only [betaPrimeStructureH, mkStructureHIoi]
@[simp] theorem betaPrimeStructureH_covChar (t : ℝ) :
    betaPrimeStructureH.covChar t = t * (1 + t) := by
  dsimp only [betaPrimeStructureH, mkStructureHIoi]
@[simp] theorem betaPrimeStructureH_minOrder : betaPrimeStructureH.minOrder = 4 := by
  dsimp only [betaPrimeStructureH, mkStructureHIoi]
@[simp] theorem betaPrimeStructureH_validIndex (n k : ℕ) :
    betaPrimeStructureH.validIndex n k ↔ True := by
  dsimp only [betaPrimeStructureH, mkStructureHIoi]; rfl
@[simp] theorem betaPrimeStructureH_momentAdmissible (n m : ℕ) :
    betaPrimeStructureH.momentAdmissible n m ↔ m + 2 ≤ n := by
  dsimp only [betaPrimeStructureH, mkStructureHIoi]; rfl
@[simp] theorem betaPrimeStructureH_density (n k : ℕ) (t : ℝ) :
    betaPrimeStructureH.density n k t = if 0 < t then
      ((n - 1 : ℕ) : ℝ) * (Nat.choose (n + k - 1) k : ℝ) * t ^ k * ((1 + t) ^ (n + k))⁻¹
    else 0 := by
  dsimp only [betaPrimeStructureH, mkStructureHIoi]

@[simp] theorem gammaStructureH_support : gammaStructureH.support = Set.Ioi 0 := by
  dsimp only [gammaStructureH, mkStructureHIoi]
@[simp] theorem gammaStructureH_covChar (t : ℝ) : gammaStructureH.covChar t = t := by
  dsimp only [gammaStructureH, mkStructureHIoi]
@[simp] theorem gammaStructureH_minOrder : gammaStructureH.minOrder = 1 := by
  dsimp only [gammaStructureH, mkStructureHIoi]
@[simp] theorem gammaStructureH_validIndex (n k : ℕ) :
    gammaStructureH.validIndex n k ↔ True := by
  dsimp only [gammaStructureH, mkStructureHIoi]; rfl
@[simp] theorem gammaStructureH_momentAdmissible (n m : ℕ) :
    gammaStructureH.momentAdmissible n m ↔ True := by
  dsimp only [gammaStructureH, mkStructureHIoi]; rfl
@[simp] theorem gammaStructureH_density (n k : ℕ) (t : ℝ) :
    gammaStructureH.density n k t = if 0 < t then
      ((n : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * t ^ k * Real.exp (-(n : ℝ) * t)
    else 0 := by
  dsimp only [gammaStructureH, mkStructureHIoi]

end

end Papers.arxiv_2512_07870
