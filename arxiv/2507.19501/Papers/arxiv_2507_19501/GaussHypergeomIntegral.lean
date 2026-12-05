module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GaussHypergeom

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Euler Integral Representation and Unit-Argument Gauss Summation for `{}_2F_1`

Formalization of Section 7 (`Special cases`, Euler integral representation and dual Gauss
summation at `\widehat{x} = 1`, TeX L671–677) of Dwivedi and Cortés, *On the dual valued
generalized hypergeometric function and its special cases* (`arXiv:2507.19501v1`), together with
the first-order jet calculus (`dualJet`, `jetParam`, `dualGauss_eq_dualJet`) used to lift real
hypergeometric identities to `DualNumber ℝ`.

## Main declarations

* `Papers.«arxiv-2507.19501».dualJet`, `Papers.«arxiv-2507.19501».jetParam`,
  `Papers.«arxiv-2507.19501».dualGauss_eq_dualJet`,
  `Papers.«arxiv-2507.19501».differentiableAt_jetParam_ordinaryHypergeometric`: first-order jet
  calculus (`dualJet_param`, `dualJet_mul`, `dualJet_inv`, `dualJet_div`, `dualJet_pow`,
  `dualJet_dualPowDual`, `dualJet_dualGamma`, `dualJet_dualGamma_prod`) and representation of
  `dualGauss` via `ordinaryHypergeometric`.
* `Papers.«arxiv-2507.19501».dualGauss_eq_integral_Ioo`: Euler integral representation on `(0, 1)`
  (TeX L671).
* `Papers.«arxiv-2507.19501».dualGauss_one`, `Papers.«arxiv-2507.19501».dualGauss_one_eq_integral`:
  unit-argument dual Gauss summation theorem and Beta-integral evaluation at `\widehat{x} = 1`
  (TeX L675–677).

## Source correspondence

* Section 7 (`Special cases`, `arXiv:2507.19501v1`, TeX L671–677): Euler integral and Gauss
  summation at `\widehat{x} = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter MeasureTheory Polynomial
open scoped DualNumber Nat Topology BigOperators

/-! ### 5. Euler Integral Representation and Dual Gauss Summation (TeX L671–677) -/

private lemma dualBeta_def (a b : DualNumber ℝ) :
    dualBeta a b = dualDiv (dualGamma a * dualGamma b) (dualGamma (a + b)) := rfl

/-- First-order real jet `f 0 + ε (deriv f 0)` in `DualNumber ℝ` of a real function. -/
noncomputable def dualJet (f : ℝ → ℝ) : DualNumber ℝ := inl (f 0) + inr (deriv f 0)
theorem dualJet_def (f : ℝ → ℝ) : dualJet f = inl (f 0) + inr (deriv f 0) := rfl
@[simp] theorem dualJet_fst (f : ℝ → ℝ) : (dualJet f).fst = f 0 := by simp [dualJet]
@[simp] theorem dualJet_snd (f : ℝ → ℝ) : (dualJet f).snd = deriv f 0 := by simp [dualJet]

/-- Linear real-parameter perturbation `t ↦ c.fst + t * c.snd` representing `c : DualNumber ℝ`. -/
def jetParam (c : DualNumber ℝ) (t : ℝ) : ℝ := c.fst + t * c.snd
theorem jetParam_def (c : DualNumber ℝ) (t : ℝ) : jetParam c t = c.fst + t * c.snd := rfl
/-- Derivative `c.snd` of `jetParam c` at any `t : ℝ`. -/
lemma hasDerivAt_jetParam (c : DualNumber ℝ) (t : ℝ) : HasDerivAt (jetParam c) c.snd t :=
  (((hasDerivAt_id t).mul_const c.snd).const_add c.fst).congr_deriv (one_mul c.snd)
/-- Differentiability of `jetParam c` at any `t : ℝ`. -/
lemma differentiableAt_jetParam (c : DualNumber ℝ) (t : ℝ) : DifferentiableAt ℝ (jetParam c) t :=
  (hasDerivAt_jetParam c t).differentiableAt
/-- Recovering `c : DualNumber ℝ` as `dualJet (jetParam c)`. -/
lemma dualJet_param (c : DualNumber ℝ) : dualJet (jetParam c) = c := by
  apply TrivSqZeroExt.ext <;> simp [dualJet, jetParam, (hasDerivAt_jetParam c 0).deriv]
/-- Local congruence of `dualJet` under eventual equality near `0`. -/
lemma dualJet_congr_eventuallyEq {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : dualJet f = dualJet g := by
  apply TrivSqZeroExt.ext <;> simp [dualJet, h.self_of_nhds, h.deriv_eq]
/-- Multiplicativity of `dualJet` at `0` for differentiable functions. -/
lemma dualJet_mul {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    dualJet f * dualJet g = dualJet (fun t ↦ f t * g t) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet]
  · simp only [dualJet, dual_snd_mul, fst_add, fst_inl, fst_inr, add_zero,
      snd_add, snd_inl, snd_inr, zero_add, deriv_fun_mul hf hg]; ring
/-- Inversion formula for `dualJet` at `0` when `g 0 ≠ 0`. -/
lemma dualJet_inv {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    (dualJet g)⁻¹ = dualJet (fun t ↦ (g t)⁻¹) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet]
  · simp [dualJet, deriv_fun_inv'' hg hg0, div_eq_mul_inv]; ring
/-- Quotient formula `dualDiv` for `dualJet` at `0` when `g 0 ≠ 0`. -/
lemma dualJet_div {f g : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 ≠ 0) :
    dualDiv (dualJet f) (dualJet g) = dualJet (fun t ↦ f t / g t) := by
  rw [dualDiv_def, dualJet_inv hg hg0, dualJet_mul (g := fun t ↦ (g t)⁻¹) hf (hg.inv hg0)]
  simp only [div_eq_mul_inv]
/-- Natural-power formula for `dualJet` at `0`. -/
lemma dualJet_pow (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) (k : ℕ) :
    (dualJet f) ^ k = dualJet (fun t ↦ (f t) ^ k) := by
  induction k with
  | zero => apply TrivSqZeroExt.ext <;> simp [dualJet]
  | succ k ih =>
    rw [pow_succ, ih, dualJet_mul (f := fun t ↦ (f t) ^ k) (hf.pow k) hf]; simp only [pow_succ]

private lemma differentiable_eval_poly (P : ℝ[X]) : Differentiable ℝ (fun s : ℝ ↦ P.eval s) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n r => simp [Polynomial.eval_monomial]

private lemma dualJet_ascPochhammer (c : DualNumber ℝ) (k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval c =
      dualJet (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) := by
  have hd := ((differentiable_eval_poly (ascPochhammer ℝ k)) (jetParam c 0)).hasDerivAt.comp 0
    (hasDerivAt_jetParam c 0)
  have hcomp : (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) =
      (fun s ↦ (ascPochhammer ℝ k).eval s) ∘ jetParam c := rfl
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add, dualAscPochhammer_snd]
    rw [hcomp, hd.deriv]; simp only [jetParam, zero_mul, add_zero]; ring

/-- Representation of `dualPowDual a b` (`0 < a.fst`) as `dualJet` along `jetParam`. -/
lemma dualJet_dualPowDual {a b : DualNumber ℝ} (ha : 0 < a.fst) :
    dualPowDual a b = dualJet (fun t ↦ (jetParam a t) ^ (jetParam b t)) := by
  have hd := (hasDerivAt_jetParam a 0).rpow (hasDerivAt_jetParam b 0) (by simpa [jetParam] using ha)
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add]
    rw [hd.deriv]
    simp only [dualPowDual_snd, jetParam, zero_mul, add_zero, Real.rpow_sub_one ha.ne']
    field_simp [ha.ne']

private lemma hasDerivAt_gamma_jetParam {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    HasDerivAt (fun t ↦ Real.Gamma (jetParam a t)) (deriv Real.Gamma (jetParam a 0) * a.snd) 0 := by
  have h0 : jetParam a 0 = a.fst := by simp [jetParam]
  exact (by rw [h0]; exact (Real.differentiableAt_Gamma ha).hasDerivAt :
    HasDerivAt Real.Gamma (deriv Real.Gamma (jetParam a 0)) (jetParam a 0)).comp
      (0 : ℝ) (hasDerivAt_jetParam a 0)

/-- Representation of `dualGamma a` as `dualJet` along `jetParam`. -/
lemma dualJet_dualGamma {a : DualNumber ℝ} (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) :
    dualGamma a = dualJet (fun t ↦ Real.Gamma (jetParam a t)) := by
  apply TrivSqZeroExt.ext
  · simp [dualJet, jetParam]
  · simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add, dualGamma_snd]
    rw [(hasDerivAt_gamma_jetParam ha).deriv]; simp only [jetParam, zero_mul, add_zero]; ring

/-- Product jet representation and differentiability at `0` for `dualGamma a * dualGamma b`. -/
lemma dualJet_dualGamma_prod {a b : DualNumber ℝ}
    (ha : ∀ j : ℕ, a.fst ≠ -(j : ℝ)) (hb : ∀ j : ℕ, b.fst ≠ -(j : ℝ)) :
    dualGamma a * dualGamma b =
      dualJet (fun t ↦ Real.Gamma (jetParam a t) * Real.Gamma (jetParam b t)) ∧
    DifferentiableAt ℝ (fun t ↦ Real.Gamma (jetParam a t) * Real.Gamma (jetParam b t)) 0 := by
  have hda := (hasDerivAt_gamma_jetParam ha).differentiableAt
  have hdb := (hasDerivAt_gamma_jetParam hb).differentiableAt
  rw [dualJet_dualGamma ha, dualJet_dualGamma hb,
    dualJet_mul (f := fun t ↦ Real.Gamma (jetParam a t)) hda hdb]
  exact ⟨rfl, hda.mul hdb⟩

/-- Uniform bound `|jetParam c t| ≤ |c.fst| + |c.snd|` for `|t| ≤ 1`. -/
lemma jetParam_abs_le (c : DualNumber ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |jetParam c t| ≤ |c.fst| + |c.snd| := by
  have h : |jetParam c t| ≤ |c.fst| + |t| * |c.snd| := by rw [← abs_mul]; exact abs_add_le _ _
  nlinarith [abs_nonneg c.snd]

private lemma abs_mul_snd_le_of_lt {s r t : ℝ} (ht : |t| ≤ r / (|s| + 1)) : |t| * |s| ≤ r := by
  have hpos : 0 < |s| + 1 := by positivity
  have hr : 0 ≤ r :=
    (div_nonneg_iff.mp ((abs_nonneg t).trans ht)).resolve_right (fun h ↦ by linarith) |>.1
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg s)).trans
    ((mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr hpos.le)).trans_eq
      (div_mul_cancel₀ r hpos.ne'))

private lemma exists_ball_jetParam_ge_half {c : DualNumber ℝ} (hc : 0 < c.fst) :
    ∃ δ > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, c.fst / 2 ≤ jetParam c t := by
  refine ⟨c.fst / (2 * (|c.snd| + 1)), by positivity, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, div_mul_eq_div_div] at ht
  have htc := abs_mul_snd_le_of_lt ht.le
  have := neg_abs_le (t * c.snd); rw [abs_mul] at this; dsimp only [jetParam]; linarith

private lemma exists_ball_jetParam_abs_le {c : DualNumber ℝ} {r : ℝ} (hc : |c.fst| < r) :
    ∃ δ > 0, ∀ t ∈ Metric.ball (0 : ℝ) δ, |jetParam c t| ≤ (|c.fst| + r) / 2 := by
  refine ⟨(r - |c.fst|) / (2 * (|c.snd| + 1)), div_pos (by linarith) (by positivity), fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, div_mul_eq_div_div] at ht
  have htc := abs_mul_snd_le_of_lt ht.le
  have h1 : |jetParam c t| ≤ |c.fst| + |t| * |c.snd| := by rw [← abs_mul]; exact abs_add_le _ _
  linarith

private lemma jetParam_add_nat_ge {c : DualNumber ℝ} {t : ℝ} (ht : |t| * |c.snd| ≤ 1) (j : ℕ) :
    (j : ℝ) - |c.fst| - 1 ≤ |jetParam c t + (j : ℝ)| := by
  have hrev : (j : ℝ) - |c.fst + t * c.snd| ≤ |jetParam c t + (j : ℝ)| := by
    have h := abs_sub_abs_le_abs_sub (j : ℝ) (-(c.fst + t * c.snd))
    rw [abs_neg, sub_neg_eq_add, add_comm (j : ℝ), Nat.abs_cast] at h; simpa [jetParam] using h
  have hc_abs : |c.fst + t * c.snd| ≤ |c.fst| + 1 := by
    have : |c.fst + t * c.snd| ≤ |c.fst| + |t| * |c.snd| := by rw [← abs_mul]; exact abs_add_le _ _
    linarith
  linarith

/-- Eventual strict contraction `|jetParam x t| < 1` near `0` when `dualAbs x < 1`. -/
lemma eventually_jetParam_abs_lt_one {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |jetParam x t| < 1 :=
  (ContinuousAt.abs (continuousAt_const.add
    (continuousAt_id.mul continuousAt_const))).eventually_lt continuousAt_const
    (by simpa [dualAbs_def, jetParam] using hx)

/-- Eventual non-vanishing of `jetParam b t + m` for all `m : ℕ` near `0`. -/
lemma eventually_jetParam_add_nat_ne_zero {b : DualNumber ℝ}
    (hb : ∀ m : ℕ, b.fst ≠ -(m : ℝ)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ m : ℕ, jetParam b t + (m : ℝ) ≠ 0 := by
  let M : ℕ := Nat.ceil (|b.fst| + 2) + 1
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 / (|b.snd| + 1) :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by rw [abs_zero]; positivity)
  have hfin : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j ∈ Finset.range M, jetParam b t + (j : ℝ) ≠ 0 :=
    (Filter.eventually_all_finset (Finset.range M)).mpr fun j _ ↦
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
        continuousAt_const).eventually_ne
        (by intro h0; dsimp [id] at h0; exact hb j (by linarith))
  filter_upwards [hsmall, hfin] with t ht hfj m hm
  by_cases hmM : m < M
  · exact hfj m (Finset.mem_range.mpr hmM) hm
  · push Not at hmM
    have hM_le : |b.fst| + 2 ≤ (M : ℝ) := by
      have : |b.fst| + 2 ≤ (Nat.ceil (|b.fst| + 2) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    have hge := jetParam_add_nat_ge (abs_mul_snd_le_of_lt ht.le) m
    have hm_cast : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmM
    rw [hm, abs_zero] at hge; linarith

private lemma dualGaussTerm_eq_dualJet (a₁ a₂ b₁ x : DualNumber ℝ) (k : ℕ)
    (hb : ∀ m < k, b₁.fst ≠ -(m : ℝ)) :
    dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k =
      dualJet (fun t ↦
        realHypergeomCoeff ![jetParam a₁ t, jetParam a₂ t] ![jetParam b₁ t] k *
          (jetParam x t) ^ k) := by
  let f1 : ℝ → ℝ := fun t ↦ (ascPochhammer ℝ k).eval (jetParam a₁ t)
  let f2 : ℝ → ℝ := fun t ↦ (ascPochhammer ℝ k).eval (jetParam a₂ t)
  let f3 : ℝ → ℝ := fun t ↦ (ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ)
  let f4 : ℝ → ℝ := fun t ↦ (jetParam x t) ^ k
  have hd (c : DualNumber ℝ) :
      DifferentiableAt ℝ (fun t ↦ (ascPochhammer ℝ k).eval (jetParam c t)) 0 :=
    (differentiable_eval_poly _ _).comp 0 (differentiableAt_jetParam c 0)
  have hden_d : DifferentiableAt ℝ f3 0 := (hd b₁).mul (differentiableAt_const _)
  have hden0 : f3 0 ≠ 0 := by
    refine mul_ne_zero ?_ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨m, hmk, hm⟩
    simp only [jetParam, zero_mul, add_zero] at hm; exact hb m hmk (by linarith)
  have hx_pow : x ^ k = dualJet f4 := by
    conv_lhs => rw [← dualJet_param x]
    exact dualJet_pow (jetParam x) (differentiableAt_jetParam x 0) k
  have hfac : (inl (k ! : ℝ) : DualNumber ℝ) = dualJet (fun _ ↦ (k ! : ℝ)) := by
    apply TrivSqZeroExt.ext <;> simp [dualJet]
  simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [dualJet_ascPochhammer a₁ k, dualJet_ascPochhammer a₂ k, dualJet_ascPochhammer b₁ k,
    hfac, hx_pow, dualJet_mul (f := f1) (g := f2) (hd a₁) (hd a₂),
    dualJet_mul (g := fun _ ↦ (k ! : ℝ)) (hd b₁) (differentiableAt_const _),
    dualJet_inv hden_d hden0,
    dualJet_mul (f := fun t ↦ f1 t * f2 t) (g := fun t ↦ (f3 t)⁻¹)
      ((hd a₁).mul (hd a₂)) (hden_d.inv hden0),
    dualJet_mul (f := fun t ↦ f1 t * f2 t * (f3 t)⁻¹) (g := f4)
      (((hd a₁).mul (hd a₂)).mul (hden_d.inv hden0)) ((differentiableAt_jetParam x 0).pow k)]
  refine congrArg dualJet (funext fun t ↦ ?_)
  simp [f1, f2, f3, f4, realHypergeomCoeff_def, Fin.prod_univ_two, div_eq_mul_inv]

private lemma nat_add_factorial_le_factorial_mul_pow (A k : ℕ) :
    (((A + k)! : ℕ) : ℝ) ≤ (k ! : ℝ) * ((A + k : ℝ) ^ A) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show A + 1 + k = (A + k) + 1 by omega, Nat.factorial_succ]; push_cast
    have hpow : (A + (k : ℝ)) ^ A ≤ (A + 1 + (k : ℝ)) ^ A :=
      pow_le_pow_left₀ (by positivity) (by linarith) A
    calc ((A : ℝ) + (k : ℝ) + 1) * (((A + k)! : ℕ) : ℝ)
        ≤ ((A : ℝ) + (k : ℝ) + 1) * ((k ! : ℝ) * ((A + k : ℝ) ^ A)) := by gcongr
      _ ≤ ((A : ℝ) + (k : ℝ) + 1) * ((k ! : ℝ) * ((A + 1 + (k : ℝ)) ^ A)) := by gcongr
      _ = (k ! : ℝ) * ((A + 1 + (k : ℝ)) ^ (A + 1)) := by rw [pow_succ']; ring

private lemma factorial_le_sub_factorial_mul_pow (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ (((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hkM : k ≤ M
    · rw [show k - (M + 1) = 0 by omega, Nat.factorial_zero, Nat.cast_one, one_mul]
      rw [show k - M = 0 by omega, Nat.factorial_zero, Nat.cast_one, one_mul] at ih
      exact ih.trans (pow_le_pow_right₀ hk1 (Nat.le_succ M))
    · push Not at hkM
      have hfac : (k - M)! = (k - M) * (k - (M + 1))! := by
        rw [show k - M = (k - (M + 1)) + 1 by omega, Nat.factorial_succ]
      have hle : ((k - M : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      calc (k ! : ℝ)
          ≤ (((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M) := ih
        _ = (((k - (M + 1))! : ℕ) : ℝ) * (((k - M : ℕ) : ℝ) * ((k : ℝ) ^ M)) := by
              rw [hfac, Nat.cast_mul]; ring
        _ ≤ (((k - (M + 1))! : ℕ) : ℝ) * ((k : ℝ) * ((k : ℝ) ^ M)) := by gcongr
        _ = (((k - (M + 1))! : ℕ) : ℝ) * ((k : ℝ) ^ (M + 1)) := by rw [pow_succ']

private lemma ascPochhammer_eval_eq_prod (k : ℕ) (w : ℝ) :
    (ascPochhammer ℝ k).eval w = ∏ r ∈ Finset.range k, (w + (r : ℝ)) := by
  induction k with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma hasDerivAt_ascPochhammer_eval (k : ℕ) (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (ascPochhammer ℝ k).eval s)
      (∑ r ∈ Finset.range k, ∏ s ∈ (Finset.range k).erase r, (w + (s : ℝ))) w := by
  have hprod : ∀ n : ℕ, (fun s : ℝ ↦ (ascPochhammer ℝ n).eval s) =
      fun s : ℝ ↦ ∏ r ∈ Finset.range n, (s + (r : ℝ)) :=
    fun n ↦ funext (ascPochhammer_eval_eq_prod n)
  induction k with
  | zero => simpa using hasDerivAt_const w (1 : ℝ)
  | succ n ih =>
    rw [hprod (n + 1)]; rw [hprod n] at ih
    have hsum : (∑ r ∈ Finset.range (n + 1), ∏ s ∈ (Finset.range (n + 1)).erase r, (w + (s : ℝ))) =
        1 * (∏ r ∈ Finset.range n, (w + (r : ℝ))) +
          (w + (n : ℝ)) * ∑ r ∈ Finset.range n, ∏ s ∈ (Finset.range n).erase r, (w + (s : ℝ)) := by
      rw [Finset.sum_range_succ, add_comm, one_mul, Finset.mul_sum]; congr 1
      · rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.range_add_one, Finset.erase_insert_of_ne (Finset.mem_range.mp hr).ne',
          Finset.prod_insert (fun h ↦ Finset.notMem_range_self (Finset.mem_of_mem_erase h))]
    rw [show (fun s : ℝ ↦ ∏ r ∈ Finset.range (n + 1), (s + (r : ℝ))) =
      fun s : ℝ ↦ (s + (n : ℝ)) * ∏ r ∈ Finset.range n, (s + (r : ℝ)) by
        funext s; rw [Finset.prod_range_succ, mul_comm], hsum]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + (n : ℝ)) 1 w := by
      simpa using (hasDerivAt_id w).add_const (n : ℝ)
    exact hd1.mul ih

/-- Polynomial-growth upper bounds on `(ascPochhammer ℝ k).eval w` and its derivative. -/
lemma ascPochhammer_and_deriv_abs_le (k N : ℕ) (hN1 : 1 ≤ N) {w : ℝ}
    (hwN : |w| + 1 ≤ (N : ℝ)) :
    |(ascPochhammer ℝ k).eval w| ≤ (k ! : ℝ) * ((N + k : ℝ) ^ N) ∧
      |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) w| ≤
        (k : ℝ) * (k ! : ℝ) * ((N + k : ℝ) ^ N) := by
  have hNk_bound : (ascPochhammer ℝ k).eval (N : ℝ) ≤ (k ! : ℝ) * ((N + k : ℝ) ^ N) := by
    have hfac := factorial_mul_ascPochhammer ℝ (N - 1) k
    have hNm : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [Nat.cast_sub hN1]; push_cast; ring
    have hNk : N - 1 + k = N + k - 1 := by omega
    rw [hNm, hNk] at hfac
    have hev : (ascPochhammer ℝ k).eval (N : ℝ) = (((N + k - 1)! / (N - 1)! : ℕ) : ℝ) := by
      have hdvd : (N - 1)! ∣ (N + k - 1)! := by
        rw [← hNk]; exact Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]; exact hfac
    exact (hev.trans_le (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans
      (Nat.factorial_le (by omega))))).trans (nat_add_factorial_le_factorial_mul_pow N k)
  have hws : ∀ s : ℕ, |w + (s : ℝ)| ≤ (N : ℝ) + (s : ℝ) := fun s ↦ by
    have := abs_add_le w (s : ℝ); rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)] at this; linarith
  refine ⟨?_, ?_⟩
  · rw [ascPochhammer_eval_eq_prod] at hNk_bound; rw [ascPochhammer_eval_eq_prod, Finset.abs_prod]
    exact (by gcongr; exact hws _ : ∏ s ∈ Finset.range k, |w + (s : ℝ)| ≤
      ∏ s ∈ Finset.range k, ((N : ℝ) + (s : ℝ))).trans hNk_bound
  · rw [(hasDerivAt_ascPochhammer_eval k w).deriv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (k ! : ℝ) * ((N + k : ℝ) ^ N)) fun r hr ↦ ?_).trans_eq
        (by simp [mul_assoc]))
    refine le_trans ?_ hNk_bound
    rw [ascPochhammer_eval_eq_prod, Finset.abs_prod,
      ← Finset.mul_prod_erase (Finset.range k) (fun s : ℕ ↦ (N : ℝ) + (s : ℝ)) hr]
    have hNr : (1 : ℝ) ≤ (N : ℝ) + (r : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith [Nat.cast_nonneg (α := ℝ) r]
    exact (by gcongr; exact hws _ : ∏ s ∈ Finset.range k, |w + (s : ℝ)| ≤
      ∏ s ∈ Finset.range k, ((N : ℝ) + (s : ℝ))) |> fun _ ↦
      (by gcongr; exact hws _ : ∏ s ∈ (Finset.range k).erase r, |w + (s : ℝ)| ≤
        ∏ s ∈ (Finset.range k).erase r, ((N : ℝ) + (s : ℝ))).trans
        (le_mul_of_one_le_left (Finset.prod_nonneg fun s _ ↦ by positivity) hNr)

/-- Uniform factorial lower bound on `|(ascPochhammer ℝ k).eval (jetParam c t)|` near `0`. -/
lemma exists_ascPochhammer_lower_bound (c : DualNumber ℝ)
    (hc : ∀ m : ℕ, c.fst ≠ -(m : ℝ)) :
    ∃ (M : ℕ) (μ C_b δ : ℝ), 0 < μ ∧ μ ≤ 1 ∧ 0 < C_b ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ t ∈ Metric.ball (0 : ℝ) δ,
        (∀ j : ℕ, μ ≤ |jetParam c t + (j : ℝ)|) ∧
        ∀ k : ℕ, C_b * (((k - M)! : ℕ) : ℝ) ≤ |(ascPochhammer ℝ k).eval (jetParam c t)| := by
  let M : ℕ := Nat.ceil (|c.fst| + 2) + 1
  let η : ℝ := Finset.inf' (Finset.range M) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun j ↦ |c.fst + (j : ℝ)|
  have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun j _ ↦ by
    rw [abs_pos]; exact fun h0 ↦ hc j (by linarith)
  let δ : ℝ := min (min (1 / (|c.snd| + 1)) (η / (2 * (|c.snd| + 1)))) 1
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (div_pos hη_pos (by positivity))) zero_lt_one
  let μ : ℝ := min (η / 2) 1
  have hμ_pos : 0 < μ := lt_min (by positivity) zero_lt_one; have hμ_le1 : μ ≤ 1 := min_le_right _ _
  refine ⟨M, μ, μ ^ M, δ, hμ_pos, hμ_le1, pow_pos hμ_pos M, hδ_pos, min_le_right _ _, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have htc1 : |t| * |c.snd| ≤ 1 :=
    abs_mul_snd_le_of_lt (ht.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have htc2 : |t| * |c.snd| ≤ η / 2 := by
    refine abs_mul_snd_le_of_lt ?_; rw [div_div]
    exact ht.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlt_M : ∀ j < M, η / 2 ≤ |jetParam c t + (j : ℝ)| := fun j hj ↦ by
    have hηj : η ≤ |c.fst + (j : ℝ)| := Finset.inf'_le _ (Finset.mem_range.mpr hj)
    have hrev : |c.fst + (j : ℝ)| - |t * c.snd| ≤ |jetParam c t + (j : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (c.fst + (j : ℝ)) (-(t * c.snd))
      simpa [sub_neg_eq_add, jetParam, add_assoc, add_comm, add_left_comm] using this
    rw [abs_mul] at hrev; linarith
  have hge_M : ∀ j : ℕ, M ≤ j → ((j - M + 1 : ℕ) : ℝ) ≤ |jetParam c t + (j : ℝ)| := fun j hj ↦ by
    have hM_le : |c.fst| + 2 ≤ (M : ℝ) := by
      have : |c.fst| + 2 ≤ (Nat.ceil (|c.fst| + 2) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    have hge := jetParam_add_nat_ge htc1 j
    rw [Nat.cast_add, Nat.cast_sub hj, Nat.cast_one]; linarith
  have hlow_le : ∀ k ≤ M, μ ^ k ≤ |(ascPochhammer ℝ k).eval (jetParam c t)| := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, abs_mul, pow_succ]
      exact mul_le_mul (ih (Nat.le_of_succ_le hk))
        ((min_le_left _ _).trans (hlt_M k hk)) hμ_pos.le (abs_nonneg _)
  have hlow_add : ∀ d : ℕ, μ ^ M * (d ! : ℝ) ≤ |(ascPochhammer ℝ (M + d)).eval (jetParam c t)| := by
    intro d; induction d with
    | zero => simpa using hlow_le M le_rfl
    | succ d ih =>
      rw [show M + (d + 1) = (M + d) + 1 by omega, ascPochhammer_succ_eval, abs_mul,
        Nat.factorial_succ, Nat.cast_mul]
      have hfac_ge : ((d + 1 : ℕ) : ℝ) ≤ |jetParam c t + ((M + d : ℕ) : ℝ)| := by
        have h := hge_M (M + d) (Nat.le_add_right M d); rwa [Nat.add_sub_cancel_left] at h
      exact (show μ ^ M * (((d + 1 : ℕ) : ℝ) * (d ! : ℝ)) =
        (μ ^ M * (d ! : ℝ)) * ((d + 1 : ℕ) : ℝ) by ring).trans_le
        (mul_le_mul ih hfac_ge (Nat.cast_nonneg _) (abs_nonneg _))
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · by_cases hjM : j < M
    · exact (min_le_left _ _).trans (hlt_M j hjM)
    · push Not at hjM; exact hμ_le1.trans ((Nat.one_le_cast.mpr (by omega)).trans (hge_M j hjM))
  · by_cases hkM : k ≤ M
    · rw [show k - M = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one]
      exact (pow_le_pow_of_le_one hμ_pos.le hμ_le1 hkM).trans (hlow_le k hkM)
    · push Not at hkM; simpa [Nat.add_sub_of_le hkM.le] using hlow_add (k - M)

/-- Polynomial-in-`k` upper bound on real `{}_2F_1` series coefficients. -/
lemma realHypergeomCoeff_gauss_bound {N₁ N₂ M k : ℕ} {C_b w₁ w₂ w₃ : ℝ}
    (hN1 : 1 ≤ N₁) (hN2 : 1 ≤ N₂) (hCb : 0 < C_b) (hk : 1 ≤ k)
    (hw1 : |w₁| + 1 ≤ (N₁ : ℝ)) (hw2 : |w₂| + 1 ≤ (N₂ : ℝ))
    (hw3 : C_b * (((k - M)! : ℕ) : ℝ) ≤ |(ascPochhammer ℝ k).eval w₃|) :
    |realHypergeomCoeff ![w₁, w₂] ![w₃] k| ≤
      C_b⁻¹ * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ M) := by
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hkm_pos : (0 : ℝ) < ((k - M)! : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_km := factorial_le_sub_factorial_mul_pow M hk
  simp only [realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_div, abs_mul, Nat.abs_cast]
  refine (div_le_div₀ (by positivity)
    (mul_le_mul (ascPochhammer_and_deriv_abs_le k N₁ hN1 hw1).1
      (ascPochhammer_and_deriv_abs_le k N₂ hN2 hw2).1 (abs_nonneg _) (by positivity))
    (by positivity) (mul_le_mul_of_nonneg_right hw3 (Nat.cast_nonneg _))).trans ?_
  rw [show ((k ! : ℝ) * (N₁ + k : ℝ) ^ N₁) * ((k ! : ℝ) * (N₂ + k : ℝ) ^ N₂) /
      (C_b * (((k - M)! : ℕ) : ℝ) * (k ! : ℝ)) =
      (k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂) / (C_b * (((k - M)! : ℕ) : ℝ)) by
    field_simp [hk_ne, hCb.ne', hkm_pos.ne']]
  exact (by gcongr : (k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂) /
    (C_b * (((k - M)! : ℕ) : ℝ)) ≤ ((((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M)) *
      ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂) / (C_b * (((k - M)! : ℕ) : ℝ))).trans_eq
    (by field_simp [hCb.ne', hkm_pos.ne'])

/-- Summability of `k ^ M * r ^ k` for `0 ≤ r < 1`. -/
lemma summable_rpow_mul_pow_of_lt_one (M : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ M * r ^ k) := by
  set ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_le_ρ : r ≤ ρ := by dsimp only [ρ]; linarith
  let K : ℕ := Nat.ceil (max M 0); have hMK : M ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have habs_lt : |r / ρ| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hρ_pos]; dsimp only [ρ]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ K * (r / ρ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one K habs_lt
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hρ_pos.le hρ_lt1) ?_
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds zero_lt_one)] with k hk _
  have hpow_eq : r ^ k = (r / ρ) ^ k * ρ ^ k := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hρ_pos.ne')]
  have hrpow_le : (k : ℝ) ^ M ≤ (k : ℝ) ^ K :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hMK).trans_eq (Real.rpow_natCast _ K)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow_eq,
    show (k : ℝ) ^ M * ((r / ρ) ^ k * ρ ^ k) = ((k : ℝ) ^ M * (r / ρ) ^ k) * ρ ^ k by ring]
  exact ((by gcongr : ((k : ℝ) ^ M * (r / ρ) ^ k) * ρ ^ k ≤
    ((k : ℝ) ^ K * (r / ρ) ^ k) * ρ ^ k).trans (by gcongr)).trans_eq (one_mul _)

/-- Jet identity and differentiability at `0` for `dualGauss a₁ a₂ b₁ x` on `dualAbs x < 1`. -/
lemma dualGauss_eq_dualJet_and_diff (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x = dualJet (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) ∧
    DifferentiableAt ℝ (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) 0 := by
  let F : ℝ → ℝ := fun t ↦
    ordinaryHypergeometric (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)
  let g : ℕ → ℝ → ℝ := fun k t ↦
    realHypergeomCoeff ![jetParam a₁ t, jetParam a₂ t] ![jetParam b₁ t] k * (jetParam x t) ^ k
  have hterm_jet : ∀ k : ℕ, dualHypergeomCoeff ![a₁, a₂] ![b₁] k * x ^ k = dualJet (g k) :=
    fun k ↦ dualGaussTerm_eq_dualJet a₁ a₂ b₁ x k fun m _ ↦ hb m
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  let r₀ : ℝ := (|x.fst| + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [abs_nonneg x.fst]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  obtain ⟨δ_x, hδx_pos, hx_ball⟩ := exists_ball_jetParam_abs_le hx1
  obtain ⟨M, μ, C_b, δ_b, hμ_pos, _, hCb_pos, hδb_pos, hδb_le1, hb_low⟩ :=
    exists_ascPochhammer_lower_bound b₁ hb
  let δ : ℝ := min δ_x δ_b
  have hδ_pos : 0 < δ := lt_min hδx_pos hδb_pos
  let N₁ : ℕ := Nat.ceil (|a₁.fst| + |a₁.snd| + 1)
  let N₂ : ℕ := Nat.ceil (|a₂.fst| + |a₂.snd| + 1)
  have hN1_pos : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hN2_pos : 1 ≤ N₂ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hb_ne_all : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ k : ℕ,
      (ascPochhammer ℝ k).eval (jetParam b₁ t) ≠ 0 := fun t ht k h0 ↦ by
    have hpos : 0 < C_b * (((k - M)! : ℕ) : ℝ) :=
      mul_pos hCb_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hle := (hb_low t (Metric.ball_subset_ball (min_le_right _ _) ht)).2 k
    rw [h0, abs_zero] at hle; linarith
  let C_tot : ℝ := (|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹ + |x.snd|) * C_b⁻¹
  let u : ℕ → ℝ := fun k ↦ C_tot *
    (((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ (M + 2)) * r₀ ^ (k - 1))
  have hu_sum : Summable u := by
    refine Summable.of_norm_bounded_eventually_nat
      ((summable_rpow_mul_pow_of_lt_one (N₁ + N₂ + M + 2 : ℕ) hr₀_pos.le hr₀_lt1).mul_left
        (C_tot * ((N₁ + 1 : ℝ) ^ N₁ * (N₂ + 1 : ℝ) ^ N₂) * r₀⁻¹)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have h1_le_k : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hp : ∀ N : ℕ, ((N : ℝ) + (k : ℝ)) ^ N ≤ ((N : ℝ) + 1) ^ N * (k : ℝ) ^ N := fun N ↦ by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) N
    have hp1 := hp N₁; have hp2 := hp N₂
    have hrk : r₀ ^ (k - 1) = r₀⁻¹ * r₀ ^ k := by
      rw [← mul_inv_cancel_left₀ hr₀_pos.ne' (r₀ ^ (k - 1)), mul_left_comm, ← pow_succ',
        Nat.sub_add_cancel hk]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [u]; positivity)]; dsimp only [u]
    calc C_tot * (((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ (M + 2)) * r₀ ^ (k - 1))
        ≤ C_tot * ((((N₁ + 1 : ℝ) ^ N₁ * (k : ℝ) ^ N₁) *
            ((N₂ + 1 : ℝ) ^ N₂ * (k : ℝ) ^ N₂) * (k : ℝ) ^ (M + 2)) * (r₀⁻¹ * r₀ ^ k)) := by
              rw [hrk]; gcongr
      _ = C_tot * ((N₁ + 1 : ℝ) ^ N₁ * (N₂ + 1 : ℝ) ^ N₂) * r₀⁻¹ *
            ((k : ℝ) ^ ((N₁ + N₂ + M + 2 : ℕ) : ℝ) * r₀ ^ k) := by
              rw [Real.rpow_natCast, show N₁ + N₂ + M + 2 = N₁ + N₂ + (M + 2) by omega,
                pow_add, pow_add]; ring
  have hg_deriv : ∀ k t, t ∈ Metric.ball (0 : ℝ) δ → HasDerivAt (g k) (deriv (g k) t) t :=
    fun k t ht ↦ by
      have ha (c : DualNumber ℝ) :=
        (differentiable_eval_poly (ascPochhammer ℝ k) _).comp t (differentiableAt_jetParam c t)
      rw [show g k = fun s ↦ ((ascPochhammer ℝ k).eval (jetParam a₁ s) *
          (ascPochhammer ℝ k).eval (jetParam a₂ s)) /
          ((ascPochhammer ℝ k).eval (jetParam b₁ s) * (k ! : ℝ)) * (jetParam x s) ^ k by
        funext s; simp [g, realHypergeomCoeff_def, Fin.prod_univ_two]]
      have hden_ne : (ascPochhammer ℝ k).eval (jetParam b₁ t) * (k ! : ℝ) ≠ 0 :=
        mul_ne_zero (hb_ne_all t ht k) (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
      exact ((((ha a₁).mul (ha a₂)).div ((ha b₁).mul (differentiableAt_const _)) hden_ne).mul
        ((differentiableAt_jetParam x t).pow k)).hasDerivAt
  have hg_bound : ∀ k t, t ∈ Metric.ball (0 : ℝ) δ → ‖deriv (g k) t‖ ≤ u k := by
    intro k t ht
    have hx_le : |jetParam x t| ≤ r₀ := hx_ball t (Metric.ball_subset_ball (min_le_left _ _) ht)
    obtain ⟨hb_fac, hb_poch⟩ := hb_low t (Metric.ball_subset_ball (min_le_right _ _) ht)
    have ht1 : |t| ≤ 1 := by
      have h := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) ht)
      rw [Real.dist_eq, sub_zero] at h; exact h.le.trans hδb_le1
    cases k with
    | zero =>
      rw [show g 0 = fun _ ↦ (1 : ℝ) by funext s; simp [g, realHypergeomCoeff_def],
        deriv_const, norm_zero]; dsimp only [u]; positivity
    | succ m =>
      let k := m + 1
      have h_eq : deriv (g k) t =
          (dualHypergeomCoeff
            ![inl (jetParam a₁ t) + inr a₁.snd, inl (jetParam a₂ t) + inr a₂.snd]
            ![inl (jetParam b₁ t) + inr b₁.snd] k *
            (inl (jetParam x t) + inr x.snd) ^ k).snd := by
        have h1 := congrArg snd (dualGaussTerm_eq_dualJet
          (inl (jetParam a₁ t) + inr a₁.snd) (inl (jetParam a₂ t) + inr a₂.snd)
          (inl (jetParam b₁ t) + inr b₁.snd) (inl (jetParam x t) + inr x.snd) k fun r _ ↦ by
            simp only [fst_add, fst_inl, fst_inr, add_zero]
            intro h0; exact (hb_fac r).not_gt (by simp [h0, hμ_pos]))
        rw [show (fun s : ℝ ↦ realHypergeomCoeff
              ![jetParam (inl (jetParam a₁ t) + inr a₁.snd) s,
                jetParam (inl (jetParam a₂ t) + inr a₂.snd) s]
              ![jetParam (inl (jetParam b₁ t) + inr b₁.snd) s] k *
              (jetParam (inl (jetParam x t) + inr x.snd) s) ^ k) =
            fun s : ℝ ↦ g k (s + t) by funext s; simp [g, jetParam]; ring_nf] at h1
        simpa [dualJet, deriv_comp_add_const] using h1.symm
      rw [Real.norm_eq_abs, h_eq]
      have hw1 : |jetParam a₁ t| + 1 ≤ (N₁ : ℝ) :=
        (by linarith [jetParam_abs_le a₁ ht1] : |jetParam a₁ t| + 1 ≤ |a₁.fst| + |a₁.snd| + 1).trans
          (Nat.le_ceil _)
      have hw2 : |jetParam a₂ t| + 1 ≤ (N₂ : ℝ) :=
        (by linarith [jetParam_abs_le a₂ ht1] : |jetParam a₂ t| + 1 ≤ |a₂.fst| + |a₂.snd| + 1).trans
          (Nat.le_ceil _)
      obtain ⟨hP1_le, hD1_le⟩ := ascPochhammer_and_deriv_abs_le k N₁ hN1_pos hw1
      obtain ⟨hP2_le, hD2_le⟩ := ascPochhammer_and_deriv_abs_le k N₂ hN2_pos hw2
      let P (c : DualNumber ℝ) := (ascPochhammer ℝ k).eval (jetParam c t)
      let D (c : DualNumber ℝ) := deriv (fun s ↦ (ascPochhammer ℝ k).eval s) (jetParam c t)
      have hPb_ne : P b₁ ≠ 0 := hb_ne_all t ht k
      have hk_fac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hpoch_deriv_b : |D b₁| ≤ (k : ℝ) * μ⁻¹ * |P b₁| := by
        dsimp only [D, P]; rw [(hasDerivAt_ascPochhammer_eval k (jetParam b₁ t)).deriv]
        have hterm_le : ∀ r ∈ Finset.range k,
            |∏ s ∈ (Finset.range k).erase r, (jetParam b₁ t + (s : ℝ))| ≤
              μ⁻¹ * |(ascPochhammer ℝ k).eval (jetParam b₁ t)| := fun r hr ↦ by
          have hmul := Finset.mul_prod_erase (Finset.range k)
            (fun s : ℕ ↦ jetParam b₁ t + (s : ℝ)) hr
          rw [← ascPochhammer_eval_eq_prod] at hmul
          have hwr_pos : 0 < |jetParam b₁ t + (r : ℝ)| := lt_of_lt_of_le hμ_pos (hb_fac r)
          rw [show |∏ s ∈ (Finset.range k).erase r, (jetParam b₁ t + (s : ℝ))| =
              |jetParam b₁ t + (r : ℝ)|⁻¹ * |(ascPochhammer ℝ k).eval (jetParam b₁ t)| by
            rw [← hmul, abs_mul, ← mul_assoc, inv_mul_cancel₀ hwr_pos.ne', one_mul]]
          gcongr; exact hb_fac r
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum hterm_le).trans_eq (by simp [mul_assoc]))
      have hsnd_expand :
          (dualHypergeomCoeff
            ![inl (jetParam a₁ t) + inr a₁.snd, inl (jetParam a₂ t) + inr a₂.snd]
            ![inl (jetParam b₁ t) + inr b₁.snd] k *
            (inl (jetParam x t) + inr x.snd) ^ k).snd =
          (a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂) -
            b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁))) / (P b₁ * (k ! : ℝ)) * (jetParam x t) ^ k +
          (P a₁ * P a₂) / (P b₁ * (k ! : ℝ)) * ((k : ℝ) * (jetParam x t) ^ (k - 1) * x.snd) := by
        simp only [dualHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, dual_snd_mul,
          dual_fst_mul, dualAscPochhammer_fst, dualAscPochhammer_snd, fst_add, fst_inl, fst_inr,
          add_zero, snd_add, snd_inl, snd_inr, zero_add, dual_fst_inv, dual_snd_inv,
          dual_fst_pow, dual_snd_pow]
        dsimp only [P, D] at hPb_ne ⊢; field_simp [hPb_ne, hk_fac_ne]; ring
      rw [hsnd_expand]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
      have hxk_le : |jetParam x t| ^ k ≤ (k : ℝ) * r₀ ^ (k - 1) := by
        have h2 : r₀ ^ k = r₀ * r₀ ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_pos m)]
        exact ((pow_le_pow_left₀ (abs_nonneg _) hx_le k).trans h2.le).trans
          (by gcongr; linarith [hr₀_lt1, hk_ge1])
      have hxk1_le : |jetParam x t| ^ (k - 1) ≤ r₀ ^ (k - 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hx_le (k - 1)
      let M1 := (k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁); let M2 := (k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)
      let K_fac := (N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ M
      let B_base := ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * (k : ℝ) ^ (M + 2)) * r₀ ^ (k - 1)
      have hpow_m2 : (k : ℝ) ^ M * (k : ℝ) * (k : ℝ) = (k : ℝ) ^ (M + 2) := by simp [pow_add]; ring
      have hdb_div : |D b₁ / P b₁| ≤ (k : ℝ) * μ⁻¹ := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hPb_ne)]; exact hpoch_deriv_b
      let N_num := a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂) -
        b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁))
      have htri : |N_num| ≤ (|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * ((k : ℝ) * (M1 * M2)) := by
        dsimp only [N_num]
        have h1 := abs_sub (a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂))
          (b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁)))
        have h2 := abs_add_le (a₁.snd * (D a₁ * P a₂)) (a₂.snd * (P a₁ * D a₂))
        simp only [abs_mul] at h1 h2
        dsimp only [M1, M2, P, D] at hP1_le hP2_le hD1_le hD2_le ⊢
        rw [mul_assoc] at hD1_le hD2_le
        calc |a₁.snd * (D a₁ * P a₂) + a₂.snd * (P a₁ * D a₂) -
              b₁.snd * (P a₁ * P a₂ * (D b₁ / P b₁))|
            ≤ |a₁.snd| * (|D a₁| * |P a₂|) + |a₂.snd| * (|P a₁| * |D a₂|) +
              |b₁.snd| * (|P a₁| * |P a₂| * |D b₁ / P b₁|) := by linarith only [h1, h2]
          _ ≤ |a₁.snd| * (((k : ℝ) * ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁))) *
                ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂))) +
              |a₂.snd| * (((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁)) *
                ((k : ℝ) * ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)))) +
              |b₁.snd| * (((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁)) *
                ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)) * ((k : ℝ) * μ⁻¹)) := by gcongr
          _ = (|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) *
                ((k : ℝ) * ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁) *
                  ((k ! : ℝ) * ((N₂ + k : ℝ) ^ N₂)))) := by ring
      have hratio_up : (M1 * M2) / (|P b₁| * (k ! : ℝ)) ≤ C_b⁻¹ * K_fac := by
        have hfk := factorial_le_sub_factorial_mul_pow M (Nat.succ_pos m)
        have hkM_ne : (((k - M)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        calc (M1 * M2) / (|P b₁| * (k ! : ℝ))
            = ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂)) / |P b₁| := by
                dsimp only [M1, M2]; field_simp [hk_fac_ne]
          _ ≤ ((k ! : ℝ) * ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂)) /
                (C_b * (((k - M)! : ℕ) : ℝ)) := by gcongr; exact hb_poch k
          _ ≤ ((((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M) *
                ((N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂)) / (C_b * (((k - M)! : ℕ) : ℝ)) := by
                gcongr
          _ = C_b⁻¹ * K_fac := by dsimp only [K_fac]; field_simp [hCb_pos.ne', hkM_ne]
      have hcoeff_b : |P a₁| * |P a₂| / (|P b₁| * (k ! : ℝ)) ≤ C_b⁻¹ * K_fac :=
        (div_le_div_of_nonneg_right (mul_le_mul hP1_le hP2_le (abs_nonneg _) (by positivity))
          (by positivity)).trans hratio_up
      have hterm1 : |N_num / (P b₁ * (k ! : ℝ)) * (jetParam x t) ^ k| ≤
          ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * C_b⁻¹) * B_base := by
        simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast]
        calc |N_num| / (|P b₁| * (k ! : ℝ)) * |jetParam x t| ^ k
            ≤ ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * ((k : ℝ) * (M1 * M2)) /
                (|P b₁| * (k ! : ℝ))) * ((k : ℝ) * r₀ ^ (k - 1)) := by gcongr
          _ = ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * (k : ℝ) *
                ((M1 * M2) / (|P b₁| * (k ! : ℝ)))) * ((k : ℝ) * r₀ ^ (k - 1)) := by ring
          _ ≤ ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * (k : ℝ) * (C_b⁻¹ * K_fac)) *
                ((k : ℝ) * r₀ ^ (k - 1)) := by gcongr
          _ = ((|a₁.snd| + |a₂.snd| + |b₁.snd| * μ⁻¹) * C_b⁻¹) * B_base := by
                dsimp only [B_base, K_fac]; rw [← hpow_m2]; ring
      have hterm2 : |(P a₁ * P a₂) / (P b₁ * (k ! : ℝ)) *
            ((k : ℝ) * (jetParam x t) ^ (k - 1) * x.snd)| ≤ (|x.snd| * C_b⁻¹) * B_base := by
        simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast]
        have hkm1_le : (k : ℝ) ^ M * (k : ℝ) ≤ (k : ℝ) ^ (M + 2) := by
          rw [← hpow_m2]; exact le_mul_of_one_le_right (by positivity) hk_ge1
        calc |P a₁| * |P a₂| / (|P b₁| * (k ! : ℝ)) *
              ((k : ℝ) * |jetParam x t| ^ (k - 1) * |x.snd|)
            ≤ (C_b⁻¹ * K_fac) * ((k : ℝ) * r₀ ^ (k - 1) * |x.snd|) := by gcongr
          _ = (C_b⁻¹ * (N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * |x.snd| * r₀ ^ (k - 1)) *
              ((k : ℝ) ^ M * (k : ℝ)) := by dsimp only [K_fac]; ring
          _ ≤ (C_b⁻¹ * (N₁ + k : ℝ) ^ N₁ * (N₂ + k : ℝ) ^ N₂ * |x.snd| * r₀ ^ (k - 1)) *
              (k : ℝ) ^ (M + 2) := mul_le_mul_of_nonneg_left hkm1_le (by positivity)
          _ = (|x.snd| * C_b⁻¹) * B_base := by dsimp only [B_base]; ring
      refine (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      dsimp only [u, C_tot, B_base]; ring
  have hg_sum_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasSum (fun k ↦ g k t) (F t) := fun t ht ↦ by
    have hxt : ‖jetParam x t‖ < 1 := by
      rw [Real.norm_eq_abs]
      exact (hx_ball t (Metric.ball_subset_ball (min_le_left _ _) ht)).trans_lt hr₀_lt1
    refine (hasSum_ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) hxt).congr_fun fun k ↦ ?_
    simp only [g, realHypergeomCoeff_def, ordinaryHypergeometricCoefficient, Fin.prod_univ_two,
      Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_eq_mul_inv, mul_inv]; ring
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) δ) (y₀ := 0) hu_sum
    Metric.isOpen_ball (convex_ball (0 : ℝ) δ).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hδ_pos) (hg_sum_ball 0 (Metric.mem_ball_self hδ_pos)).summable
    (Metric.mem_ball_self hδ_pos)
  have hfun_nhds : (fun t ↦ ∑' k, g k t) =ᶠ[𝓝 (0 : ℝ)] F :=
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)))
      fun t ht ↦ (hg_sum_ball t ht).tsum_eq
  refine ⟨?_, hd_tsum.differentiableAt.congr_of_eventuallyEq hfun_nhds.symm⟩
  apply TrivSqZeroExt.ext
  · rw [dualGauss_fst]; dsimp only [dualJet, F]
    simp only [fst_add, fst_inl, fst_inr, add_zero]
    dsimp only [F] at hg_sum_ball
    rw [← (hg_sum_ball 0 (Metric.mem_ball_self hδ_pos)).tsum_eq]
    exact tsum_congr fun k ↦ by
      have hk1 := congrArg fst (hterm_jet k)
      simpa only [dualJet, fst_add, fst_inl, fst_inr, add_zero] using hk1
  · rw [dualGauss_snd]
    simp only [dualJet, snd_add, snd_inl, snd_inr, zero_add]
    dsimp only [F] at hfun_nhds
    rw [← hfun_nhds.deriv_eq, hd_tsum.deriv]
    exact tsum_congr fun k ↦ by
      have hk2 := congrArg snd (hterm_jet k)
      simpa only [dualJet, snd_add, snd_inl, snd_inr, zero_add] using hk2

/-- Representation of `dualGauss a₁ a₂ b₁ x` as `dualJet` of `ordinaryHypergeometric`. -/
lemma dualGauss_eq_dualJet (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x = dualJet (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) :=
  (dualGauss_eq_dualJet_and_diff a₁ a₂ b₁ hb hx).1

/-- Differentiability at `t = 0` of `ordinaryHypergeometric` along `jetParam`. -/
lemma differentiableAt_jetParam_ordinaryHypergeometric (a₁ a₂ b₁ : DualNumber ℝ)
    (hb : ∀ m : ℕ, b₁.fst ≠ -(m : ℝ)) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    DifferentiableAt ℝ (fun t ↦ ordinaryHypergeometric
      (jetParam a₁ t) (jetParam a₂ t) (jetParam b₁ t) (jetParam x t)) 0 :=
  (dualGauss_eq_dualJet_and_diff a₁ a₂ b₁ hb hx).2

private lemma abs_log_le_rpow_div {u p : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hp : 0 < p) :
    |Real.log u| ≤ p⁻¹ * u ^ (-p) := by
  rw [abs_of_neg (Real.log_neg hu0 hu1)]
  have h1 := Real.neg_rpow_div_le_log hu0.le hp
  linarith [show -(u ^ (-p) / p) = -u ^ (-p) / p by ring,
    show u ^ (-p) / p = p⁻¹ * u ^ (-p) from div_eq_inv_mul _ _]

private lemma one_sub_mul_bounds {u y r : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hr1 : r ≤ 1)
    (hy : |y| ≤ r) : 1 - r ≤ 1 - u * y ∧ 1 - u * y ≤ 2 := by
  have hub : |u * y| ≤ r := by
    rw [abs_mul, abs_of_pos hu0]; exact (mul_le_of_le_one_left (abs_nonneg _) hu1).trans hy
  exact ⟨by linarith [(abs_le.mp hub).2], by linarith [(abs_le.mp hub).1, hr1]⟩

private lemma rpow_one_sub_mul_le {u y e B : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy : |y| ≤ r) (he : |e| ≤ B) :
    (1 - u * y) ^ e ≤ 2 ^ B * (1 - r) ^ (-B) := by
  have hB : 0 ≤ B := (abs_nonneg e).trans he
  obtain ⟨h1uy_ge, h1uy_le⟩ := one_sub_mul_bounds hu0 hu1 hr1.le hy
  have h1uy_pos : 0 < 1 - u * y := by linarith
  rcases le_total 1 (1 - u * y) with hge1 | hle1
  · have h1 := (Real.rpow_le_rpow_of_exponent_le hge1 ((le_abs_self e).trans he)).trans
      (Real.rpow_le_rpow h1uy_pos.le h1uy_le hB)
    have h3 : (1 : ℝ) ≤ (1 - r) ^ (-B) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith [hB])
    nlinarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) B]
  · have h1 := (Real.rpow_le_rpow_of_exponent_ge h1uy_pos hle1 (abs_le.mp he).1).trans
      (Real.rpow_le_rpow_of_nonpos (x := 1 - r) (y := 1 - u * y) (z := -B)
        (by linarith [hr1]) h1uy_ge (by linarith [hB]))
    have h3 : (1 : ℝ) ≤ 2 ^ B := Real.one_le_rpow (by norm_num) hB
    nlinarith [Real.rpow_nonneg (show 0 ≤ 1 - r by linarith) (-B)]

private lemma hasDerivAt_eulerIntegral (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst) (hba₁ : 0 < (b₁ - a₁).fst) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    ∃ δ > 0, (∀ t ∈ Metric.ball (0 : ℝ) δ,
        a₁.fst / 2 ≤ jetParam a₁ t ∧ (b₁ - a₁).fst / 2 ≤ jetParam (b₁ - a₁) t ∧
        |jetParam x t| ≤ (|x.fst| + 1) / 2) ∧
      HasDerivAt (fun t : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
          u ^ (jetParam a₁ t - 1) * (1 - u) ^ (jetParam (b₁ - a₁) t - 1) *
            (1 - u * jetParam x t) ^ (-jetParam a₂ t))
        (∫ u in Set.Ioo (0 : ℝ) 1, (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).snd) 0 := by
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  let r₀ : ℝ := (|x.fst| + 1) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith [abs_nonneg x.fst]
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := exists_ball_jetParam_ge_half ha₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := exists_ball_jetParam_ge_half hba₁
  obtain ⟨δ₃, hδ₃, hball₃⟩ := exists_ball_jetParam_abs_le hx1
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ 1)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ zero_lt_one)
  have hball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      a₁.fst / 2 ≤ jetParam a₁ t ∧ (b₁ - a₁).fst / 2 ≤ jetParam (b₁ - a₁) t ∧
      |jetParam x t| ≤ r₀ ∧ |jetParam a₂ t| ≤ |a₂.fst| + |a₂.snd| := fun t ht ↦ by
    have ht1 : |t| ≤ 1 := by
      have h := Metric.mem_ball.mp
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht)
      rw [Real.dist_eq, sub_zero] at h; exact h.le
    exact ⟨hball₁ t (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) ht),
      hball₂ t (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) ht),
      hball₃ t (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht),
      jetParam_abs_le a₂ ht1⟩
  let Φ : ℝ → ℝ → ℝ := fun t u ↦ u ^ (jetParam a₁ t - 1) *
    (1 - u) ^ (jetParam (b₁ - a₁) t - 1) * (1 - u * jetParam x t) ^ (-jetParam a₂ t)
  let DΦ : ℝ → ℝ → ℝ := fun t u ↦ (u ^ (jetParam a₁ t - 1) * (Real.log u * a₁.snd)) *
      (1 - u) ^ (jetParam (b₁ - a₁) t - 1) * (1 - u * jetParam x t) ^ (-jetParam a₂ t) +
    u ^ (jetParam a₁ t - 1) *
      ((1 - u) ^ (jetParam (b₁ - a₁) t - 1) * (Real.log (1 - u) * (b₁ - a₁).snd)) *
      (1 - u * jetParam x t) ^ (-jetParam a₂ t) +
    u ^ (jetParam a₁ t - 1) * (1 - u) ^ (jetParam (b₁ - a₁) t - 1) *
      (((1 - u * jetParam x t) ^ (-jetParam a₂ t - 1) * (-jetParam a₂ t * (-u * x.snd))) +
        ((1 - u * jetParam x t) ^ (-jetParam a₂ t) * (Real.log (1 - u * jetParam x t) * (-a₂.snd))))
  have hΦ_deriv_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun s ↦ Φ s u) (DΦ t u) t := fun u hu t ht ↦ by
    obtain ⟨_, _, hx_t, _⟩ := hball t ht
    have h1ux : 0 < 1 - u * jetParam x t := by
      have := (one_sub_mul_bounds hu.1 hu.2.le hr₀_lt1.le hx_t).1; linarith
    have hd1 := ((hasDerivAt_jetParam a₁ t).sub_const 1).const_rpow hu.1
    have hd2 := ((hasDerivAt_jetParam (b₁ - a₁) t).sub_const 1).const_rpow (sub_pos.mpr hu.2)
    have hbase : HasDerivAt (fun s ↦ 1 - u * jetParam x s) (-u * x.snd) t :=
      (((hasDerivAt_jetParam x t).const_mul u).const_sub 1).congr_deriv (by ring)
    exact ((hd1.mul hd2).mul (hbase.rpow (hasDerivAt_jetParam a₂ t).neg h1ux)).congr_deriv
      (by dsimp only [DΦ, Pi.mul_apply, Pi.neg_apply]; ring)
  let A₂ : ℝ := |a₂.fst| + |a₂.snd|; let C_ux : ℝ := 2 ^ (A₂ + 1) * (1 - r₀) ^ (-A₂ - 1)
  let C_dom : ℝ := C_ux * ((4 / a₁.fst) * |a₁.snd| + (4 / (b₁ - a₁).fst) * |(b₁ - a₁).snd| +
    A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd| + 1)
  have hC_dom_pos : 0 < C_dom := by dsimp only [C_dom, C_ux, A₂]; positivity
  let bound : ℝ → ℝ := fun u ↦ C_dom * (u ^ (a₁.fst / 4 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 4 - 1))
  have hΦ_dom : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖DΦ t u‖ ≤ bound u := by
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu t ht ↦ ?_
    obtain ⟨ha_t, hba_t, hx_t, ha2_t⟩ := hball t ht
    have hu0 : 0 < u := hu.1; have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    obtain ⟨h1ux_ge, h1ux_le⟩ := one_sub_mul_bounds hu0 hu.2.le hr₀_lt1.le hx_t
    have h1ux_pos : 0 < 1 - u * jetParam x t := by linarith
    have hlog_u : |Real.log u| ≤ (4 / a₁.fst) * u ^ (-(a₁.fst / 4)) := by
      convert abs_log_le_rpow_div hu0 hu.2 (show 0 < a₁.fst / 4 by positivity) using 2
      field_simp [ha₁.ne']
    have hlog_1u : |Real.log (1 - u)| ≤
        (4 / (b₁ - a₁).fst) * (1 - u) ^ (-((b₁ - a₁).fst / 4)) := by
      convert abs_log_le_rpow_div h1u (by linarith)
        (show 0 < (b₁ - a₁).fst / 4 by positivity) using 2
      field_simp [hba₁.ne']
    have hlog_1ux : |Real.log (1 - u * jetParam x t)| ≤ |Real.log (1 - r₀)| + 1 := by
      rcases le_total (1 - u * jetParam x t) 1 with hle1 | hge1
      · rw [abs_of_nonpos (Real.log_nonpos h1ux_pos.le hle1),
          abs_of_neg (Real.log_neg (by linarith) (by linarith [hr₀_pos]))]
        linarith [Real.log_le_log (by linarith : 0 < 1 - r₀) h1ux_ge]
      · rw [abs_of_nonneg (Real.log_nonneg hge1)]
        have h1 : Real.log (1 - u * jetParam x t) ≤ 1 := by
          simpa using Real.log_le_log h1ux_pos
            (by linarith [h1ux_le, Real.add_one_le_exp (1 : ℝ)] : 1 - u * jetParam x t ≤ Real.exp 1)
        linarith [abs_nonneg (Real.log (1 - r₀))]
    have hCux_eq : 2 ^ (A₂ + 1) * (1 - r₀) ^ (-(A₂ + 1)) = C_ux := by
      dsimp only [C_ux]; rw [show -(A₂ + 1) = -A₂ - 1 by ring]
    have hux0 : (1 - u * jetParam x t) ^ (-jetParam a₂ t) ≤ C_ux :=
      (rpow_one_sub_mul_le (r := r₀) (B := A₂ + 1) hu0 hu.2.le hr₀_pos.le hr₀_lt1 hx_t (by
        rw [abs_neg]; dsimp only [A₂]; linarith [abs_nonneg a₂.fst, abs_nonneg a₂.snd])).trans_eq
        hCux_eq
    have hux1 : (1 - u * jetParam x t) ^ (-jetParam a₂ t - 1) ≤ C_ux :=
      (rpow_one_sub_mul_le (r := r₀) (B := A₂ + 1) hu0 hu.2.le hr₀_pos.le hr₀_lt1 hx_t (by
        have := abs_sub (-jetParam a₂ t) 1; rw [abs_neg, abs_one] at this
        dsimp only [A₂]; linarith [abs_nonneg a₂.fst, abs_nonneg a₂.snd])).trans_eq hCux_eq
    let B0 := u ^ (a₁.fst / 4 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 4 - 1)
    have hB0_le : ∀ {α β : ℝ}, a₁.fst / 4 - 1 ≤ α → (b₁ - a₁).fst / 4 - 1 ≤ β →
        u ^ α * (1 - u) ^ β ≤ B0 := fun hα hβ ↦
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hu0 hu.2.le hα)
        (Real.rpow_le_rpow_of_exponent_ge h1u (by linarith) hβ) (by positivity) (by positivity)
    have hu_prod1 : u ^ (a₁.fst / 2 - 1) * u ^ (-(a₁.fst / 4)) *
        (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) ≤ B0 := by
      rw [← Real.rpow_add hu0]; exact hB0_le (by linarith) (by linarith)
    have hu_prod2 : u ^ (a₁.fst / 2 - 1) *
        ((1 - u) ^ ((b₁ - a₁).fst / 2 - 1) * (1 - u) ^ (-((b₁ - a₁).fst / 4))) ≤ B0 := by
      rw [← Real.rpow_add h1u]; exact hB0_le (by linarith) (by linarith)
    have hu_prod3 : u ^ (a₁.fst / 2 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) ≤ B0 :=
      hB0_le (by linarith) (by linarith)
    let U1 := u ^ (jetParam a₁ t - 1); let U2 := (1 - u) ^ (jetParam (b₁ - a₁) t - 1)
    let UX := (1 - u * jetParam x t) ^ (-jetParam a₂ t)
    let UX1 := (1 - u * jetParam x t) ^ (-jetParam a₂ t - 1)
    let L_x := |Real.log (1 - u * jetParam x t)|
    have hCux_nn : 0 ≤ C_ux := by dsimp only [C_ux]; positivity
    have htri : |DΦ t u| ≤ (U1 * |Real.log u| * U2 * UX) * |a₁.snd| +
        (U1 * (U2 * |Real.log (1 - u)|) * UX) * |(b₁ - a₁).snd| +
        U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|)) := by
      dsimp only [DΦ, U1, U2, UX, UX1, L_x]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
          abs_of_nonneg (Real.rpow_nonneg h1u.le _), abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
        exact le_of_eq (by ring)
      · simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
          abs_of_nonneg (Real.rpow_nonneg h1u.le _), abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
        exact le_of_eq (by ring)
      · have h_u1 : |U1| = U1 := abs_of_nonneg (Real.rpow_nonneg hu0.le _)
        have h_u2 : |U2| = U2 := abs_of_nonneg (Real.rpow_nonneg h1u.le _)
        rw [abs_mul, abs_mul, h_u1, h_u2]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
        · simp [abs_mul, abs_of_pos hu0, abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
        · simp [abs_mul, abs_of_nonneg (Real.rpow_nonneg h1ux_pos.le _)]
    have hu_pow : u ^ (jetParam a₁ t - 1) ≤ u ^ (a₁.fst / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hu0 hu.2.le (by linarith)
    have h1u_pow : (1 - u) ^ (jetParam (b₁ - a₁) t - 1) ≤ (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h1u (by linarith) (by linarith)
    have hb1 : U1 * |Real.log u| * U2 * UX ≤ C_ux * ((4 / a₁.fst) * B0) := by
      calc U1 * |Real.log u| * U2 * UX
          ≤ u ^ (a₁.fst / 2 - 1) * ((4 / a₁.fst) * u ^ (-(a₁.fst / 4))) *
            (1 - u) ^ ((b₁ - a₁).fst / 2 - 1) * C_ux := by dsimp only [U1, U2, UX]; gcongr
        _ = C_ux * ((4 / a₁.fst) *
            (u ^ (a₁.fst / 2 - 1) * u ^ (-(a₁.fst / 4)) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1))) := by
              ring
        _ ≤ C_ux * ((4 / a₁.fst) * B0) := by gcongr
    have hb2 : U1 * (U2 * |Real.log (1 - u)|) * UX ≤ C_ux * ((4 / (b₁ - a₁).fst) * B0) := by
      calc U1 * (U2 * |Real.log (1 - u)|) * UX
          ≤ u ^ (a₁.fst / 2 - 1) * ((1 - u) ^ ((b₁ - a₁).fst / 2 - 1) *
            ((4 / (b₁ - a₁).fst) * (1 - u) ^ (-((b₁ - a₁).fst / 4)))) * C_ux := by
              dsimp only [U1, U2, UX]; gcongr
        _ = C_ux * ((4 / (b₁ - a₁).fst) *
            (u ^ (a₁.fst / 2 - 1) * ((1 - u) ^ ((b₁ - a₁).fst / 2 - 1) *
              (1 - u) ^ (-((b₁ - a₁).fst / 4))))) := by ring
        _ ≤ C_ux * ((4 / (b₁ - a₁).fst) * B0) := by gcongr
    have hb3 : U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|)) ≤
        C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) * B0) := by
      calc U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|))
          ≤ (u ^ (a₁.fst / 2 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1)) *
            (C_ux * (A₂ * (1 * |x.snd|)) + C_ux * ((|Real.log (1 - r₀)| + 1) * |a₂.snd|)) := by
              dsimp only [U1, U2, UX1, UX, L_x]; gcongr; exact hu.2.le
        _ = C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) *
            (u ^ (a₁.fst / 2 - 1) * (1 - u) ^ ((b₁ - a₁).fst / 2 - 1))) := by ring
        _ ≤ C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) * B0) := by gcongr
    rw [Real.norm_eq_abs]
    calc |DΦ t u|
        ≤ U1 * |Real.log u| * U2 * UX * |a₁.snd| +
          U1 * (U2 * |Real.log (1 - u)|) * UX * |b₁.snd - a₁.snd| +
          U1 * U2 * (UX1 * (|jetParam a₂ t| * (u * |x.snd|)) + UX * (L_x * |a₂.snd|)) := htri
      _ ≤ C_ux * ((4 / a₁.fst) * B0) * |a₁.snd| +
          C_ux * ((4 / (b₁ - a₁).fst) * B0) * |b₁.snd - a₁.snd| +
          C_ux * ((A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd|) * B0) := by gcongr
      _ = C_ux * (4 / a₁.fst * |a₁.snd| + 4 / (b₁ - a₁).fst * |b₁.snd - a₁.snd| +
          A₂ * |x.snd| + (|Real.log (1 - r₀)| + 1) * |a₂.snd| + 0) * B0 := by ring
      _ ≤ bound u := by dsimp only [bound, C_dom]; simp only [dual_snd_sub]; gcongr; norm_num
  have h1ux0 : ∀ {u}, u ∈ Set.Ioo (0 : ℝ) 1 → 0 < 1 - u * x.fst := fun hu ↦ by
    have := (one_sub_mul_bounds hu.1 hu.2.le hx1.le (le_refl |x.fst|)).1; linarith
  have hΦ_int0 : Integrable (Φ 0) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha₁, hba₁⟩).const_mul
      (2 ^ |a₂.fst| * (1 - |x.fst|) ^ (-|a₂.fst|))).mono'
      (by fun_prop : Measurable (Φ 0)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Filter.Eventually.of_forall fun u hu ↦ ?_
    have hux_b := rpow_one_sub_mul_le (r := |x.fst|) hu.1 hu.2.le (abs_nonneg x.fst) hx1
      le_rfl (by rw [abs_neg] : |-a₂.fst| ≤ |a₂.fst|)
    dsimp only [Φ, jetParam]; simp only [zero_mul, add_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu.1.le _),
      abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _),
      abs_of_nonneg (Real.rpow_nonneg (h1ux0 hu).le _)]
    exact (mul_le_mul_of_nonneg_left hux_b (mul_nonneg (Real.rpow_nonneg hu.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))).trans_eq (by ring)
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball (0 : ℝ) δ)
    (F := Φ) (F' := DΦ) (bound := bound) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Measurable (Φ t)).aestronglyMeasurable)
    hΦ_int0 (by fun_prop : Measurable (DΦ 0)).aestronglyMeasurable hΦ_dom
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, by positivity⟩).const_mul
      C_dom)
    (by rw [ae_restrict_iff' measurableSet_Ioo]; exact Filter.Eventually.of_forall hΦ_deriv_u)
  refine ⟨δ, hδ_pos, fun t ht ↦ ⟨(hball t ht).1, (hball t ht).2.1, (hball t ht).2.2.1⟩,
    hd_int.2.congr_deriv (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_)⟩
  have h1ux := h1ux0 hu
  have hpow1 : (1 - u * x.fst) ^ (-a₂.fst - 1) * (1 - u * x.fst) = (1 - u * x.fst) ^ (-a₂.fst) := by
    rw [← Real.rpow_add_one h1ux.ne']; congr 1; ring
  dsimp only [DΦ, jetParam]
  simp only [zero_mul, add_zero, dual_snd_mul, dual_fst_mul, rpowDual_fst, rpowDual_snd,
    dualPowDual_fst, dualPowDual_snd, dual_fst_sub, dual_snd_sub, fst_one, snd_one, sub_zero,
    fst_inl, snd_inl, fst_neg, snd_neg]
  field_simp [h1ux.ne']
  linear_combination u ^ (a₁.fst - 1) * (1 - u) ^ (b₁.fst - a₁.fst - 1) *
    (u * a₂.fst * x.snd) * hpow1

/-- Euler integral representation of the dual Gauss hypergeometric function (TeX L671):
for `\Re(\widehat{a}_1) > 0`, `\Re(\widehat{b}_1 - \widehat{a}_1) > 0`, and `|\widehat{x}| < 1`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x}) =
 \frac{\Gamma_d(\widehat{b}_1)}{\Gamma_d(\widehat{a}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_1)}
 \int_0^1 u^{\widehat{a}_1 - 1} (1 - u)^{\widehat{b}_1 - \widehat{a}_1 - 1}
   (1 - u\widehat{x})^{-\widehat{a}_2} du`. -/
theorem dualGauss_eq_integral_Ioo (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst) (hba₁ : 0 < (b₁ - a₁).fst) {x : DualNumber ℝ} (hx : dualAbs x < 1) :
    dualGauss a₁ a₂ b₁ x =
      dualDiv (dualGamma b₁) (dualGamma a₁ * dualGamma (b₁ - a₁)) *
        (inl (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).fst) +
         inr (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).snd)) := by
  have hb1_pos : 0 < b₁.fst := by simp at hba₁; linarith
  have hpos_ne : ∀ {r : ℝ}, 0 < r → ∀ j : ℕ, r ≠ -(j : ℝ) := fun hr j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha₁_ne := hpos_ne ha₁; have hb₁_ne := hpos_ne hb1_pos; have hba₁_ne := hpos_ne hba₁
  have hx1 : |x.fst| < 1 := by simpa [dualAbs_def] using hx
  let r₀ : ℝ := (|x.fst| + 1) / 2; have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  obtain ⟨δ, hδ_pos, hball, hd_int⟩ := hasDerivAt_eulerIntegral a₁ a₂ b₁ ha₁ hba₁ hx
  obtain ⟨hGprod_eq, hGprod_d⟩ := dualJet_dualGamma_prod ha₁_ne hba₁_ne
  have hGb := hasDerivAt_gamma_jetParam hb₁_ne
  have hden0 : Real.Gamma (jetParam a₁ 0) * Real.Gamma (jetParam (b₁ - a₁) 0) ≠ 0 :=
    mul_ne_zero (Real.Gamma_ne_zero (by simpa [jetParam] using ha₁_ne))
      (Real.Gamma_ne_zero (by simpa [jetParam] using hba₁_ne))
  let gGamma : ℝ → ℝ := fun t ↦
    Real.Gamma (jetParam b₁ t) / (Real.Gamma (jetParam a₁ t) * Real.Gamma (jetParam (b₁ - a₁) t))
  let gInt : ℝ → ℝ := fun t ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
    u ^ (jetParam a₁ t - 1) * (1 - u) ^ (jetParam (b₁ - a₁) t - 1) *
      (1 - u * jetParam x t) ^ (-jetParam a₂ t)
  have hInt_jet :
      inl (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).fst) +
        inr (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - 1) *
            dualPowDual (1 - inl u * x) (-a₂)).snd) = dualJet gInt := by
    apply TrivSqZeroExt.ext
    · simp only [dualJet, gInt, fst_add, fst_inl, fst_inr, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
        simp [jetParam, rpowDual_fst, dualPowDual_fst]
    · simp only [dualJet, gInt, snd_add, snd_inl, snd_inr, zero_add]; exact hd_int.deriv.symm
  rw [dualGauss_eq_dualJet a₁ a₂ b₁ hb₁_ne hx, dualJet_dualGamma hb₁_ne, hGprod_eq,
    dualJet_div hGb.differentiableAt hGprod_d hden0, hInt_jet]
  dsimp only [gInt]
  rw [dualJet_mul (f := fun t ↦ Real.Gamma (jetParam b₁ t) /
        (Real.Gamma (jetParam a₁ t) * Real.Gamma (jetParam (b₁ - a₁) t)))
      (hGb.differentiableAt.div hGprod_d hden0) hd_int.differentiableAt]
  refine dualJet_congr_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with t ht
  obtain ⟨ha_t, hba_t, hx_t⟩ := hball t ht
  have hab_lt : jetParam a₁ t < jetParam b₁ t := by
    dsimp only [jetParam] at ha_t hba_t ⊢; simp only [dual_fst_sub, dual_snd_sub] at hba₁ hba_t
    linarith [show t * (b₁.snd - a₁.snd) = t * b₁.snd - t * a₁.snd by ring]
  have hsub_jp : jetParam b₁ t - jetParam a₁ t = jetParam (b₁ - a₁) t := by simp [jetParam]; ring
  rw [Real.ordinaryHypergeometric_eq_euler_integral (jetParam a₂ t) (by linarith) hab_lt
    (hx_t.trans_lt hr₀_lt1), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, hsub_jp]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [mul_comm (jetParam x t) u]

private lemma hasDerivAt_ascPochhammer_jetParam (c : DualNumber ℝ) (k : ℕ) (t : ℝ)
    (hne : ∀ j ∈ Finset.range k, jetParam c t + (j : ℝ) ≠ 0) :
    HasDerivAt (fun s ↦ (ascPochhammer ℝ k).eval (jetParam c s))
      ((ascPochhammer ℝ k).eval (jetParam c t) *
        (c.snd * ∑ j ∈ Finset.range k, (jetParam c t + (j : ℝ))⁻¹)) t := by
  refine ((hasDerivAt_ascPochhammer_eval k (jetParam c t)).comp t
    (hasDerivAt_jetParam c t)).congr_deriv ?_
  rw [ascPochhammer_eval_eq_prod, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range k,
      (∏ s ∈ (Finset.range k).erase j, (jetParam c t + (s : ℝ))) * c.snd =
      (∏ r ∈ Finset.range k, (jetParam c t + (r : ℝ))) *
        (c.snd * (jetParam c t + (j : ℝ))⁻¹) := fun j hj ↦ by
    rw [← Finset.mul_prod_erase (Finset.range k) (fun r : ℕ ↦ jetParam c t + (r : ℝ)) hj]
    have hjne := hne j hj; field_simp [hjne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_inv_nat_le_one_add_log (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < ((k : ℝ) + 1) / (k : ℝ) by positivity)
    rw [inv_div, Real.log_div (by positivity) (by positivity)] at hlog
    have hinv : ((k : ℝ) + 1)⁻¹ = 1 - (k : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
    linarith

private lemma ascPochhammer_eval_le_add_pow {k K : ℕ} (hk : k ≤ K) {w W : ℝ}
    (hw : 0 < w) (hwW : w ≤ W) :
    (ascPochhammer ℝ k).eval w ≤ (W + K) ^ K := by
  rw [ascPochhammer_eval_eq_prod]
  have hprod : ∏ j ∈ Finset.range k, (w + (j : ℝ)) ≤ ∏ _j ∈ Finset.range k, (W + (K : ℝ)) := by
    gcongr with j hj
    exact (Finset.mem_range.mp hj).le.trans hk
  refine hprod.trans ((by simp : ∏ _j ∈ Finset.range k, (W + (K : ℝ)) = (W + K) ^ k).trans_le ?_)
  by_cases hK0 : K = 0
  · subst K; simp at hk; subst k; simp
  · have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hK0)
    exact pow_le_pow_right₀ (by linarith) hk

private lemma abs_sum_jetParam_recip_le {a₁ a₂ b₁ : DualNumber ℝ} {t μ : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hd1 : μ ≤ jetParam a₁ t) (hd2 : μ ≤ jetParam a₂ t) (hd3 : μ ≤ jetParam b₁ t) (k : ℕ) :
    |∑ j ∈ Finset.range k, (a₁.snd / (jetParam a₁ t + j) + a₂.snd / (jetParam a₂ t + j) -
      b₁.snd / (jetParam b₁ t + j))| ≤
      (|a₁.snd| + |a₂.snd| + |b₁.snd|) * μ⁻¹ * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
  have hterm : ∀ j ∈ Finset.range k,
      |a₁.snd / (jetParam a₁ t + j) + a₂.snd / (jetParam a₂ t + j) -
        b₁.snd / (jetParam b₁ t + j)| ≤
        (|a₁.snd| + |a₂.snd| + |b₁.snd|) * μ⁻¹ * ((j : ℝ) + 1)⁻¹ := fun j _ ↦ by
    have hden : ∀ {w : ℝ}, μ ≤ w → μ * ((j : ℝ) + 1) ≤ w + (j : ℝ) :=
      fun hw ↦ by nlinarith only [hw, hμ1, hμ, Nat.cast_nonneg (α := ℝ) j]
    have hinv : ∀ {x : ℝ}, μ * ((j : ℝ) + 1) ≤ x → x⁻¹ ≤ μ⁻¹ * ((j : ℝ) + 1)⁻¹ :=
      fun hx ↦ (inv_anti₀ (by positivity) hx).trans_eq (mul_inv _ _)
    have hp1 : 0 < jetParam a₁ t + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hp2 : 0 < jetParam a₂ t + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hp3 : 0 < jetParam b₁ t + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have ht1 : |a₁.snd / (jetParam a₁ t + j) + a₂.snd / (jetParam a₂ t + j) -
        b₁.snd / (jetParam b₁ t + j)| ≤ |a₁.snd| * (jetParam a₁ t + j)⁻¹ +
        |a₂.snd| * (jetParam a₂ t + j)⁻¹ + |b₁.snd| * (jetParam b₁ t + j)⁻¹ := by
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
      simp only [div_eq_mul_inv, abs_mul, abs_inv, abs_of_pos hp1, abs_of_pos hp2, abs_of_pos hp3]
    linarith only [ht1, mul_le_mul_of_nonneg_left (hinv (hden hd1)) (abs_nonneg a₁.snd),
      mul_le_mul_of_nonneg_left (hinv (hden hd2)) (abs_nonneg a₂.snd),
      mul_le_mul_of_nonneg_left (hinv (hden hd3)) (abs_nonneg b₁.snd)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm)

/-- Dual Gauss summation theorem at unit argument `\widehat{x} = 1` (TeX L677):
for `\Re(\widehat{a}_1) > 0`, `\Re(\widehat{a}_2) > 0`, and
`\Re(\widehat{b}_1) > \Re(\widehat{a}_1) + \Re(\widehat{a}_2) + 1`,
`{}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; 1) =
 \frac{\Gamma_d(\widehat{b}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_1 - \widehat{a}_2)}
      {\Gamma_d(\widehat{b}_1 - \widehat{a}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_2)}`. -/
theorem dualGauss_one (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst) (ha₂ : 0 < a₂.fst) (hab : a₁.fst + a₂.fst + 1 < b₁.fst) :
    dualGauss a₁ a₂ b₁ 1 = dualDiv (dualGamma b₁ * dualGamma (b₁ - a₁ - a₂))
        (dualGamma (b₁ - a₁) * dualGamma (b₁ - a₂)) := by
  let ε₀ : ℝ := (b₁.fst - a₁.fst - a₂.fst - 1) / 2
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  let p : ℝ := 1 + ε₀ / 2; have hp1 : 1 < p := by dsimp only [p]; linarith
  obtain ⟨δ₁, hδ₁, hb₁⟩ := exists_ball_jetParam_ge_half ha₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := exists_ball_jetParam_ge_half ha₂
  obtain ⟨δ₃, hδ₃, hb₃⟩ := exists_ball_jetParam_ge_half (show 0 < (b₁ - a₁).fst by simp; linarith)
  obtain ⟨δ₄, hδ₄, hb₄⟩ := exists_ball_jetParam_ge_half (show 0 < (b₁ - a₂).fst by simp; linarith)
  obtain ⟨δ₅, hδ₅, hb₅⟩ :=
    exists_ball_jetParam_ge_half (show 0 < (b₁ - a₁ - a₂).fst by simp; linarith)
  let S_snd : ℝ := |a₁.snd| + |a₂.snd| + |b₁.snd| + 1
  have hS_pos : 0 < S_snd := by dsimp only [S_snd]; positivity
  let δ : ℝ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ₅ (min (ε₀ / S_snd) 1))
  have hδ_pos : 0 < δ := lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
    (lt_min hδ₅ (lt_min (by positivity) zero_lt_one))
  let W₁ := |a₁.fst| + |a₁.snd|; let W₂ := |a₂.fst| + |a₂.snd|; let W₃ := |b₁.fst| + |b₁.snd|
  let K₀ : ℕ := Nat.ceil (W₁ * W₂ + p * (W₃ + 1) + p * W₃ + 2) + 1
  let C₀ : ℝ := ((W₁ + K₀) ^ K₀ * (W₂ + K₀) ^ K₀ / ((b₁.fst / 2) ^ K₀ * (K₀ ! : ℝ))) * (K₀ : ℝ) ^ p
  let μ_min : ℝ := min (min (a₁.fst / 2) (a₂.fst / 2)) (min (b₁.fst / 2) 1)
  have hμ_pos : 0 < μ_min := lt_min (lt_min (half_pos ha₁) (half_pos ha₂))
    (lt_min (half_pos (by linarith only [ha₁, ha₂, hab])) zero_lt_one)
  have hμ_le1 : μ_min ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let C_der : ℝ := (|a₁.snd| + |a₂.snd| + |b₁.snd|) * μ_min⁻¹ * (1 + 4 / ε₀)
  let f : ℕ → ℝ → ℝ :=
    fun k t ↦ realHypergeomCoeff ![jetParam a₁ t, jetParam a₂ t] ![jetParam b₁ t] k
  let f' : ℕ → ℝ → ℝ := fun k t ↦ deriv (f k) t
  have hball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      a₁.fst / 2 ≤ jetParam a₁ t ∧ a₂.fst / 2 ≤ jetParam a₂ t ∧
      (b₁ - a₁).fst / 2 ≤ jetParam (b₁ - a₁) t ∧ (b₁ - a₂).fst / 2 ≤ jetParam (b₁ - a₂) t ∧
      (b₁ - a₁ - a₂).fst / 2 ≤ jetParam (b₁ - a₁ - a₂) t ∧
      jetParam a₁ t + jetParam a₂ t + 1 + ε₀ ≤ jetParam b₁ t ∧
      |jetParam a₁ t| ≤ W₁ ∧ |jetParam a₂ t| ≤ W₂ ∧ |jetParam b₁ t| ≤ W₃ := fun t ht ↦ by
    have ht_abs : |t| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    have ht1 : |t| ≤ 1 :=
      ht_abs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have ht_eps : |t| * S_snd ≤ ε₀ :=
      (mul_le_mul_of_nonneg_right (ht_abs.le.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))) hS_pos.le).trans_eq
        (div_mul_cancel₀ _ hS_pos.ne')
    have hdiff : jetParam a₁ t + jetParam a₂ t + 1 + ε₀ ≤ jetParam b₁ t := by
      have ha12 : |a₁.snd + a₂.snd - b₁.snd| ≤ |a₁.snd| + |a₂.snd| + |b₁.snd| := by
        have h := abs_add_le (a₁.snd + a₂.snd) (-b₁.snd); rw [abs_neg, ← sub_eq_add_neg] at h
        linarith only [h, abs_add_le a₁.snd a₂.snd]
      have h1 : t * (a₁.snd + a₂.snd - b₁.snd) ≤ |t| * (|a₁.snd| + |a₂.snd| + |b₁.snd|) :=
        (le_abs_self _).trans
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ha12 (abs_nonneg _)))
      have h_exp : |t| * (|a₁.snd| + |a₂.snd| + |b₁.snd| + 1) =
          |t| * (|a₁.snd| + |a₂.snd| + |b₁.snd|) + |t| := by ring
      dsimp only [jetParam, ε₀, S_snd] at ht_eps ⊢
      linarith only [ht_eps, h1, h_exp, abs_nonneg t,
        show t * (a₁.snd + a₂.snd - b₁.snd) = t * a₁.snd + t * a₂.snd - t * b₁.snd by ring]
    have hsub := fun {r : ℝ} (h : δ ≤ r) ↦ Metric.ball_subset_ball h ht
    exact ⟨hb₁ t (hsub ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
      hb₂ t (hsub ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
      hb₃ t (hsub ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      hb₄ t (hsub ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))),
      hb₅ t (hsub ((min_le_right _ _).trans (min_le_left _ _))),
      hdiff, jetParam_abs_le a₁ ht1, jetParam_abs_le a₂ ht1, jetParam_abs_le b₁ ht1⟩
  have hp_pos : ∀ {w : ℝ}, 0 < w → ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval w := fun hw n ↦ by
    rw [ascPochhammer_eval_eq_prod]; exact Finset.prod_pos fun j _ ↦ by positivity
  have hw_pos : ∀ {t}, t ∈ Metric.ball (0 : ℝ) δ →
      0 < jetParam a₁ t ∧ 0 < jetParam a₂ t ∧ 0 < jetParam b₁ t := fun ht ↦ by
    obtain ⟨h1, h2, _, _, _, hdiff, _, _, _⟩ := hball _ ht
    exact ⟨by linarith only [ha₁, h1], by linarith only [ha₂, h2],
      by linarith only [ha₁, ha₂, h1, h2, hdiff, hε₀]⟩
  have hf_pos : ∀ {t}, t ∈ Metric.ball (0 : ℝ) δ → ∀ k, 0 < f k t := fun ht k ↦ by
    obtain ⟨hw1, hw2, hw3⟩ := hw_pos ht
    simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact div_pos (mul_pos (hp_pos hw1 k) (hp_pos hw2 k))
      (mul_pos (hp_pos hw3 k) (Nat.cast_pos.mpr k.factorial_pos))
  have hf_deriv_eq : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ k,
      HasDerivAt (f k) (f k t * ∑ j ∈ Finset.range k,
        (a₁.snd / (jetParam a₁ t + j) + a₂.snd / (jetParam a₂ t + j) -
          b₁.snd / (jetParam b₁ t + j))) t := fun t ht k ↦ by
    obtain ⟨hw1, hw2, hw3⟩ := hw_pos ht
    have hP3_ne := (hp_pos hw3 k).ne'
    have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hprod := ((hasDerivAt_ascPochhammer_jetParam a₁ k t (fun _ _ ↦ by positivity)).mul
      (hasDerivAt_ascPochhammer_jetParam a₂ k t (fun _ _ ↦ by positivity))).div
      ((hasDerivAt_ascPochhammer_jetParam b₁ k t (fun _ _ ↦ by positivity)).mul_const (k ! : ℝ))
      (mul_ne_zero hP3_ne hfac_ne)
    rw [show f k = ((fun s ↦ (ascPochhammer ℝ k).eval (jetParam a₁ s)) *
        (fun s ↦ (ascPochhammer ℝ k).eval (jetParam a₂ s))) /
        (fun s ↦ (ascPochhammer ℝ k).eval (jetParam b₁ s) * (k ! : ℝ)) by
      ext s; simp [f, realHypergeomCoeff_def, Fin.prod_univ_two]]
    refine hprod.congr_deriv ?_
    simp only [Pi.div_apply, Pi.mul_apply]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [div_eq_mul_inv, ← Finset.mul_sum]; field_simp [hP3_ne, hfac_ne]
  have hf_deriv_norm_le : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ k,
      ‖f' k t‖ ≤ f k t * ((|a₁.snd| + |a₂.snd| + |b₁.snd|) * μ_min⁻¹ *
        ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹) := fun t ht k ↦ by
    obtain ⟨h1, h2, _, _, _, hdiff, _, _, _⟩ := hball t ht
    have h3 : b₁.fst / 2 ≤ jetParam b₁ t := by dsimp only [ε₀] at hdiff; linarith
    rw [show f' k t = f k t * ∑ j ∈ Finset.range k, (a₁.snd / (jetParam a₁ t + j) +
      a₂.snd / (jetParam a₂ t + j) - b₁.snd / (jetParam b₁ t + j)) from (hf_deriv_eq t ht k).deriv,
      Real.norm_eq_abs, abs_mul, abs_of_pos (hf_pos ht k)]
    exact mul_le_mul_of_nonneg_left (abs_sum_jetParam_recip_le hμ_pos hμ_le1
      (((min_le_left _ _).trans (min_le_left _ _)).trans h1)
      (((min_le_left _ _).trans (min_le_right _ _)).trans h2)
      (((min_le_right _ _).trans (min_le_left _ _)).trans h3) k) (hf_pos ht k).le
  have hf_bound : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ k ≥ K₀,
      ‖f' k t‖ ≤ (C₀ * C_der) * (k : ℝ) ^ (-(1 + ε₀ / 4)) := by
    intro t ht k hk
    obtain ⟨h1, h2, _, _, _, hdiff, hw1, hw2, hw3⟩ := hball t ht
    obtain ⟨hja1, hja2, hjb1⟩ := hw_pos ht
    have h3 : b₁.fst / 2 ≤ jetParam b₁ t :=
      by dsimp only [ε₀] at hdiff; linarith only [ha₁, ha₂, h1, h2, hdiff]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by dsimp only [K₀] at hk; omega)
    have hb1_pos : 0 < b₁.fst := by linarith only [ha₁, ha₂, hab]
    have hf_le : f k t ≤ C₀ * (k : ℝ) ^ (-p) := by
      have hK0 : f K₀ t * (K₀ : ℝ) ^ p ≤ C₀ := by
        have hp_ge : (b₁.fst / 2) ^ K₀ ≤ (ascPochhammer ℝ K₀).eval (jetParam b₁ t) := by
          have hconst : (b₁.fst / 2) ^ K₀ = ∏ _ ∈ Finset.range K₀, (b₁.fst / 2) := by
            simp only [Finset.prod_const, Finset.card_range]
          rw [ascPochhammer_eval_eq_prod, hconst]
          gcongr with j _; exact le_add_of_le_of_nonneg h3 (Nat.cast_nonneg _)
        simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, C₀]
        refine mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
          (mul_le_mul
            (ascPochhammer_eval_le_add_pow le_rfl hja1 ((le_abs_self _).trans hw1))
            (ascPochhammer_eval_le_add_pow le_rfl hja2 ((le_abs_self _).trans hw2))
            (hp_pos hja2 K₀).le (by dsimp only [W₁]; positivity))
          (by positivity) (mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg _))) (by positivity)
      have hmono : ∀ m ≥ K₀, f m t * (m : ℝ) ^ p ≤ f K₀ t * (K₀ : ℝ) ^ p := by
        intro m hm; induction m, hm using Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih =>
          refine le_trans ?_ ih
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by dsimp only [K₀] at hm; omega)
          have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (by dsimp only [K₀] at hm; omega)
          have hfm := hf_pos ht m
          have hratio : f (m + 1) t / f m t =
              (jetParam a₁ t + m) * (jetParam a₂ t + m) / ((jetParam b₁ t + m) * (m + 1)) := by
            simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
            field_simp [(hp_pos hja1 m).ne', (hp_pos hja2 m).ne', (hp_pos hjb1 m).ne',
              (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m ! : ℝ) ≠ 0)]
          have hlog1 := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / (m : ℝ) by positivity)
          have hlog2 := Real.one_sub_inv_le_log_of_pos
            (show 0 < ((jetParam b₁ t + m) * (m + 1)) / ((jetParam a₁ t + m) * (jetParam a₂ t + m))
              by positivity)
          rw [inv_div] at hlog2
          have hm_ge : W₁ * W₂ + p * (W₃ + 1) + p * W₃ + 1 ≤ (m : ℝ) := by
            have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr
              (show Nat.ceil (W₁ * W₂ + p * (W₃ + 1) + p * W₃ + 2) ≤ m by
                dsimp only [K₀] at hm; omega))
            linarith only [this]
          have hpoly : p * ((jetParam b₁ t + m) * (m + 1)) ≤ (m : ℝ) *
              ((jetParam b₁ t + m) * (m + 1) - (jetParam a₁ t + m) * (jetParam a₂ t + m)) := by
            have ha1 := (le_abs_self _).trans hw1; have ha2 := (le_abs_self _).trans hw2
            have hb1 := (le_abs_self _).trans hw3
            have h12 : jetParam a₁ t * jetParam a₂ t ≤ W₁ * W₂ :=
              mul_le_mul ha1 ha2 hja2.le (by positivity)
            have h3m : jetParam b₁ t ≤ W₃ * (m : ℝ) := by
              simpa using mul_le_mul hb1 hm1 zero_le_one (by positivity)
            have h31m : (jetParam b₁ t + 1) * (m : ℝ) ≤ (W₃ + 1) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hb1]) hm_pos.le
            have h_inner : (jetParam b₁ t + m) * (m + 1) ≤
                (m : ℝ) * (m : ℝ) + (W₃ + 1) * (m : ℝ) + W₃ * (m : ℝ) := by
              linarith only [show (jetParam b₁ t + m) * (m + 1) =
                (m : ℝ) * (m : ℝ) + (jetParam b₁ t + 1) * (m : ℝ) + jetParam b₁ t by ring,
                h3m, h31m]
            have h_lhs : p * ((jetParam b₁ t + m) * (m + 1)) ≤
                p * ((m : ℝ) * (m : ℝ)) + (p * (W₃ + 1) + p * W₃) * (m : ℝ) :=
              (mul_le_mul_of_nonneg_left h_inner (by dsimp only [p]; positivity)).trans_eq (by ring)
            have hq0 := mul_le_mul_of_nonneg_right (by linarith only [hm_ge] :
              W₁ * W₂ + p * (W₃ + 1) + p * W₃ ≤ (m : ℝ)) hm_pos.le
            have hq := mul_le_mul_of_nonneg_right (by dsimp only [p]; linarith only [hdiff, hε₀] :
              p + 1 ≤ jetParam b₁ t + 1 - jetParam a₁ t - jetParam a₂ t)
              (mul_nonneg hm_pos.le hm_pos.le)
            have hw := mul_le_mul_of_nonneg_right (by linarith only [h12, hjb1] :
              -W₁ * W₂ ≤ jetParam b₁ t - jetParam a₁ t * jetParam a₂ t) hm_pos.le
            rw [show (m : ℝ) *
              ((jetParam b₁ t + m) * (m + 1) - (jetParam a₁ t + m) * (jetParam a₂ t + m)) =
              (jetParam b₁ t + 1 - jetParam a₁ t - jetParam a₂ t) * ((m : ℝ) * (m : ℝ)) +
                (jetParam b₁ t - jetParam a₁ t * jetParam a₂ t) * (m : ℝ) by ring]
            linarith only [h_lhs, hq0, hq, hw,
              show (p + 1) * ((m : ℝ) * (m : ℝ)) =
                p * ((m : ℝ) * (m : ℝ)) + 1 * ((m : ℝ) * (m : ℝ)) by ring,
              show (W₁ * W₂ + p * (W₃ + 1) + p * W₃) * (m : ℝ) =
                (p * (W₃ + 1) + p * W₃) * (m : ℝ) + (W₁ * W₂) * (m : ℝ) by ring]
          have hrpow_le : (((m + 1 : ℕ) : ℝ) ^ p / (m : ℝ) ^ p) ≤
              ((jetParam b₁ t + m) * (m + 1)) / ((jetParam a₁ t + m) * (jetParam a₂ t + m)) := by
            rw [Nat.cast_add_one, ← Real.div_rpow (by positivity) hm_pos.le,
              Real.rpow_def_of_pos (by positivity)]
            refine (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlog1 (by positivity)).trans
              ?_)).trans (Real.exp_log (by positivity)).le
            have hdiv : p / (m : ℝ) ≤ 1 -
                ((jetParam a₁ t + m) * (jetParam a₂ t + m)) / ((jetParam b₁ t + m) * (m + 1)) := by
              rw [le_sub_iff_add_le, div_add_div _ _ hm_pos.ne' (by positivity),
                div_le_one (by positivity)]; linarith only [hpoly]
            linarith only [hdiv, hlog2,
              (show (((m : ℝ) + 1) / (m : ℝ) - 1) * p = p / (m : ℝ) by field_simp; ring)]
          have hlhs_eq : f (m + 1) t * (((m + 1 : ℕ) : ℝ) ^ p) =
              f (m + 1) t * ((((m + 1 : ℕ) : ℝ) ^ p / (m : ℝ) ^ p) * (m : ℝ) ^ p) := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos _).ne']
          have hrhs_eq : f (m + 1) t * (((jetParam b₁ t + m) * (m + 1)) /
              ((jetParam a₁ t + m) * (jetParam a₂ t + m)) * (m : ℝ) ^ p) = f m t * (m : ℝ) ^ p := by
            rw [← inv_div, ← hratio, inv_div, div_mul_eq_mul_div,
              mul_div_cancel₀ _ (hf_pos ht (m + 1)).ne']
          exact hlhs_eq.trans_le ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
            (hf_pos ht (m + 1)).le).trans_eq hrhs_eq)
      rw [show f k t = (f k t * (k : ℝ) ^ p) * (k : ℝ) ^ (-p) by
        rw [Real.rpow_neg hk_pos.le, mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hk_pos p).ne', mul_one]]
      exact mul_le_mul_of_nonneg_right ((hmono k hk).trans hK0) (Real.rpow_nonneg hk_pos.le _)
    have hlog_k : 1 + Real.log (k : ℝ) ≤ (1 + 4 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by
      have h1 : 1 ≤ (k : ℝ) ^ (ε₀ / 4) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr (by dsimp only [K₀] at hk; omega)) (by positivity)
      have h2 := Real.log_le_rpow_div hk_pos.le (show 0 < ε₀ / 4 by positivity)
      have h3 : (k : ℝ) ^ (ε₀ / 4) / (ε₀ / 4) = (4 / ε₀) * (k : ℝ) ^ (ε₀ / 4) := by field_simp
      linarith only [h1, h2, h3]
    have hsum_le : (|a₁.snd| + |a₂.snd| + |b₁.snd|) * μ_min⁻¹ *
        ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ C_der * (k : ℝ) ^ (ε₀ / 4) := by
      dsimp only [C_der]
      exact ((mul_le_mul_of_nonneg_left
        (sum_inv_nat_le_one_add_log k (by dsimp only [K₀] at hk; omega)) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hlog_k (by positivity))).trans_eq (by ring)
    have hC0_nn : 0 ≤ C₀ := by
      have hb1_pos : 0 < b₁.fst := by linarith only [ha₁, ha₂, hab]
      dsimp only [C₀, W₁, W₂]; positivity
    refine ((hf_deriv_norm_le t ht k).trans
      (mul_le_mul hf_le hsum_le (by positivity) (by positivity))).trans_eq ?_
    rw [show C₀ * (k : ℝ) ^ (-p) * (C_der * (k : ℝ) ^ (ε₀ / 4)) =
      (C₀ * C_der) * ((k : ℝ) ^ (-p) * (k : ℝ) ^ (ε₀ / 4)) by ring, ← Real.rpow_add hk_pos]
    congr 2; dsimp only [p]; ring
  let C_init : ℝ := ((W₁ + K₀) ^ K₀ * (W₂ + K₀) ^ K₀ / μ_min ^ K₀) *
    ((|a₁.snd| + |a₂.snd| + |b₁.snd|) * μ_min⁻¹ * K₀)
  let u : ℕ → ℝ := fun k ↦ if k < K₀ then C_init else (C₀ * C_der) * (k : ℝ) ^ (-(1 + ε₀ / 4))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff K₀,
      show (fun n ↦ u (n + K₀)) = fun n ↦ (C₀ * C_der) * ((n + K₀ : ℕ) : ℝ) ^ (-(1 + ε₀ / 4)) by
        ext n; simp [u]]
    exact (((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε₀ / 4)).comp_injective
      (add_left_injective K₀)).mul_left (C₀ * C_der)).congr fun n ↦ by
      rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
  have hf_bound_all : ∀ t ∈ Metric.ball (0 : ℝ) δ, ∀ k, ‖f' k t‖ ≤ u k := by
    intro t ht k; by_cases hk : k < K₀
    · simp only [u, hk, ↓reduceIte]
      obtain ⟨_, _, _, _, _, hdiff, hw1, hw2, _⟩ := hball t ht
      obtain ⟨hja1, hja2, _⟩ := hw_pos ht
      have h3 : b₁.fst / 2 ≤ jetParam b₁ t := by dsimp only [ε₀] at *; linarith
      have hp_ge : μ_min ^ K₀ ≤ (ascPochhammer ℝ k).eval (jetParam b₁ t) := by
        have hprod_ge : ∏ _ ∈ Finset.range k, μ_min ≤
            ∏ r ∈ Finset.range k, (jetParam b₁ t + (r : ℝ)) := by
          gcongr with j _; have : μ_min ≤ b₁.fst / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [ascPochhammer_eval_eq_prod]
        exact ((pow_le_pow_of_le_one hμ_pos.le hμ_le1 hk.le).trans_eq (by simp)).trans hprod_ge
      have hf_k_le : f k t ≤ (W₁ + K₀) ^ K₀ * (W₂ + K₀) ^ K₀ / μ_min ^ K₀ := by
        simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        refine (div_le_div₀ (by positivity)
          (mul_le_mul (ascPochhammer_eval_le_add_pow hk.le hja1 ((le_abs_self _).trans hw1))
            (ascPochhammer_eval_le_add_pow hk.le hja2 ((le_abs_self _).trans hw2))
            (hp_pos hja2 k).le (pow_nonneg (by dsimp only [W₁]; positivity) K₀))
          (pow_pos hμ_pos K₀) ((mul_le_mul_of_nonneg_right hp_ge (Nat.cast_nonneg _)).trans'
            ((mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr k.factorial_pos)
              (pow_nonneg hμ_pos.le K₀)).trans_eq' (mul_one _)))).trans_eq (by ring)
      have hsum_le_K : ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ K₀ :=
        (Finset.sum_le_sum fun j _ ↦
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans
          (by simp [Nat.cast_le.mpr hk.le])
      exact (hf_deriv_norm_le t ht k).trans
        (mul_le_mul hf_k_le (mul_le_mul_of_nonneg_left hsum_le_K (by positivity))
          (by positivity) (by positivity))
    · simp only [u, hk, ↓reduceIte]; exact hf_bound t ht k (Nat.not_lt.mp hk)
  have hterm_jet : ∀ k : ℕ,
      dualHypergeomCoeff ![a₁, a₂] ![b₁] k * (1 : DualNumber ℝ) ^ k = dualJet (f k) := fun k ↦ by
    simpa [f, jetParam] using
      dualGaussTerm_eq_dualJet a₁ a₂ b₁ 1 k (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hf_sum_ball : ∀ t ∈ Metric.ball (0 : ℝ) δ,
      HasSum (fun k ↦ f k t) (Real.Gamma (jetParam b₁ t) * Real.Gamma (jetParam (b₁ - a₁ - a₂) t) /
        (Real.Gamma (jetParam (b₁ - a₁) t) * Real.Gamma (jetParam (b₁ - a₂) t))) := by
    intro t ht; obtain ⟨_, _, h3, h4, _, hdiff, _, _, _⟩ := hball t ht
    obtain ⟨hw1, hw2, hw3⟩ := hw_pos ht
    have hsum := (Real.hasSum_gaussHypergeom_one hw1 hw2
      (show jetParam a₁ t + jetParam a₂ t < jetParam b₁ t by linarith)).mul_left
      (Real.Gamma (jetParam b₁ t) / (Real.Gamma (jetParam a₁ t) * Real.Gamma (jetParam a₂ t)))
    have hG1 := (Real.Gamma_pos_of_pos hw1).ne'; have hG2 := (Real.Gamma_pos_of_pos hw2).ne'
    have hG3 := (Real.Gamma_pos_of_pos hw3).ne'
    have hG31 := (Real.Gamma_pos_of_pos (show 0 < jetParam (b₁ - a₁) t by simp at h3; linarith)).ne'
    have hG32 := (Real.Gamma_pos_of_pos (show 0 < jetParam (b₁ - a₂) t by simp at h4; linarith)).ne'
    have harg : ∀ u v : DualNumber ℝ, jetParam u t - jetParam v t = jetParam (u - v) t :=
      fun u v ↦ by simp [jetParam]; ring
    rw [harg, harg, harg] at hsum
    convert hsum.congr_fun fun k ↦ ?_ using 1
    · field_simp [hG1, hG2, hG31, hG32]
    · simp only [f, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ascPochhammer_eval_eq_prod]
      rw [← Real.Gamma_add_nat_div hw1 k, ← Real.Gamma_add_nat_div hw2 k,
        ← Real.Gamma_add_nat_div hw3 k]
      field_simp [hG1, hG2, hG3,
        (Real.Gamma_pos_of_pos (show 0 < jetParam b₁ t + (k : ℝ) by positivity)).ne',
        (Nat.cast_pos (α := ℝ).mpr k.factorial_pos).ne']
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) δ) (y₀ := 0) hu_sum
    Metric.isOpen_ball (convex_ball (0 : ℝ) δ).isPreconnected
    (fun k t ht ↦ (hf_deriv_eq t ht k).congr_deriv (hf_deriv_eq t ht k).deriv.symm)
    (fun k t ht ↦ hf_bound_all t ht k) (Metric.mem_ball_self hδ_pos)
    (hf_sum_ball 0 (Metric.mem_ball_self hδ_pos)).summable (Metric.mem_ball_self hδ_pos)
  let G_rhs : ℝ → ℝ := fun t ↦ Real.Gamma (jetParam b₁ t) * Real.Gamma (jetParam (b₁ - a₁ - a₂) t) /
    (Real.Gamma (jetParam (b₁ - a₁) t) * Real.Gamma (jetParam (b₁ - a₂) t))
  have hfun_nhds : (fun t ↦ ∑' k, f k t) =ᶠ[𝓝 0] G_rhs :=
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)))
      fun t ht ↦ (hf_sum_ball t ht).tsum_eq
  have hjet_lhs : dualGauss a₁ a₂ b₁ 1 = dualJet G_rhs := by
    rw [← dualJet_congr_eventuallyEq hfun_nhds]; apply TrivSqZeroExt.ext
    · rw [dualGauss_fst]; dsimp only [dualJet]; simp only [fst_add, fst_inl, fst_inr, add_zero]
      exact tsum_congr fun k ↦ by
        simpa only [dualJet, fst_add, fst_inl, fst_inr, add_zero] using congrArg fst (hterm_jet k)
    · rw [dualGauss_snd]; dsimp only [dualJet]
      simp only [snd_add, snd_inl, snd_inr, zero_add, hd_tsum.deriv]
      exact tsum_congr fun k ↦ by
        simpa only [dualJet, snd_add, snd_inl, snd_inr, zero_add] using congrArg snd (hterm_jet k)
  have hp : ∀ {r : ℝ}, 0 < r → ∀ j : ℕ, r ≠ -(j : ℝ) :=
    fun hr j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hnum := dualJet_dualGamma_prod (a := b₁) (b := b₁ - a₁ - a₂)
    (hp (by linarith)) (hp (by simp; linarith))
  have hden := dualJet_dualGamma_prod (a := b₁ - a₁) (b := b₁ - a₂)
    (hp (by simp; linarith)) (hp (by simp; linarith))
  rw [hjet_lhs, hnum.1, hden.1]
  exact (dualJet_div hnum.2 hden.2 (by
    simp only [jetParam, zero_mul, add_zero, TrivSqZeroExt.fst_sub]
    exact mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')).symm

/-- Beta-integral evaluation of `{}_2F_1` at unit argument `\widehat{x} = 1` (TeX L675). -/
theorem dualGauss_one_eq_integral (a₁ a₂ b₁ : DualNumber ℝ)
    (ha₁ : 0 < a₁.fst) (ha₂ : 0 < a₂.fst) (hab : a₁.fst + a₂.fst + 1 < b₁.fst) :
    dualGauss a₁ a₂ b₁ 1 = dualDiv (dualGamma b₁) (dualGamma a₁ * dualGamma (b₁ - a₁)) *
        (inl (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - a₂ - 1)).fst) +
         inr (∫ u in Set.Ioo (0 : ℝ) 1,
          (rpowDual u (a₁ - 1) * rpowDual (1 - u) (b₁ - a₁ - a₂ - 1)).snd)) := by
  have hbab : 0 < (b₁ - a₁ - a₂).fst := by simp; linarith
  have hGa1 : (dualGamma a₁).fst ≠ 0 :=
    dualGamma_fst_ne_zero fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [← dualBeta_eq_integral ha₁ hbab, dualGauss_one a₁ a₂ b₁ ha₁ ha₂ hab, dualBeta_def,
    dualDiv_def, dualDiv_def, dualDiv_def, show a₁ + (b₁ - a₁ - a₂) = b₁ - a₂ by ring]
  calc dualGamma b₁ * dualGamma (b₁ - a₁ - a₂) * (dualGamma (b₁ - a₁) * dualGamma (b₁ - a₂))⁻¹
      = dualGamma b₁ * ((dualGamma a₁)⁻¹ * dualGamma a₁) * dualGamma (b₁ - a₁ - a₂) *
          ((dualGamma (b₁ - a₁))⁻¹ * (dualGamma (b₁ - a₂))⁻¹) := by
          rw [inv_mul_of_fst_ne_zero hGa1, mul_one, dual_mul_inv]
    _ = dualGamma b₁ * (dualGamma a₁ * dualGamma (b₁ - a₁))⁻¹ *
          (dualGamma a₁ * dualGamma (b₁ - a₁ - a₂) * (dualGamma (b₁ - a₂))⁻¹) := by
          rw [dual_mul_inv]; ring

end Papers.arxiv_2507_19501
