module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_11210.SpaceTimeSpaces

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heat Semigroups and Duhamel Operators on Wiener and Pseudomeasure Spaces

This module formalizes the forward and backward heat semigroups and the forward/backward
first-order Duhamel operators $I^+$ (`duhamelPlus`) and $I^-$ (`duhamelMinus`) together with
Lemmas 2 and 3 from Section
`functionSpacesOperatorEstimates` and Appendix `appendix` of `arXiv:2512.11210v1` under standard
Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 0. Interval Clamping and Exponential Integral Helpers -/

/-- Continuous retraction of $\mathbb{R}$ onto $[0, T]$ for $0 \le T$. -/
def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left 0 (min T s), max_le hT (min_le_left T s)⟩

theorem continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

@[simp] theorem clampIcc_coe {T : ℝ} (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    clampIcc hT (t : ℝ) = t := by
  ext; dsimp only [clampIcc]; rw [min_eq_right t.2.2, max_eq_right t.2.1]

theorem clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ :=
  clampIcc_coe hT ⟨s, hs⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_exp_mul {c a b : ℝ} (hc : c ≠ 0) :
    ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ Real.exp (c * x) / c) (Real.exp (c * s)) s := fun s _ ↦ by
    have hd := ((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)).div_const c
    simpa [mul_one, mul_div_cancel_right₀ _ hc] using hd
  have hint : IntervalIntegrable (fun s ↦ Real.exp (c * s)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma continuous_forwardExpIntegral (γ : ℝ) {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Continuous fun t : ℝ ↦
      ∫ s in (0 : ℝ)..t, (Real.exp (-γ * (t - s)) : ℂ) * ψ s := by
  let φ : ℝ → ℂ := fun s ↦ (Real.exp (γ * s) : ℂ) * ψ s
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hψ
  have hprim : Continuous fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, φ s :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) 0
  have heq : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, (Real.exp (-γ * (t - s)) : ℂ) * ψ s) =
      fun t : ℝ ↦ (Real.exp (-γ * t) : ℂ) * ∫ s in (0 : ℝ)..t, φ s := by
    ext t
    have hpt : (fun s : ℝ ↦ (Real.exp (-γ * (t - s)) : ℂ) * ψ s) =
        fun s : ℝ ↦ Real.exp (-γ * t) • φ s := by
      ext s; dsimp only [φ]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      exact congrArg (· * ψ s) (congrArg Complex.ofReal (congrArg Real.exp (by ring)))
    rw [hpt, intervalIntegral.integral_smul, Complex.real_smul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).mul hprim

private lemma continuous_backwardExpIntegral (γ T : ℝ) {ψ : ℝ → ℂ} (hψ : Continuous ψ) :
    Continuous fun t : ℝ ↦
      -(∫ s in t..T, (Real.exp (-γ * (s - t)) : ℂ) * ψ s) := by
  let φ : ℝ → ℂ := fun s ↦ (Real.exp (-γ * s) : ℂ) * ψ s
  have hφ : Continuous φ :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul hψ
  have hprim : Continuous fun t : ℝ ↦ ∫ s in T..t, φ s :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφ.intervalIntegrable a b) T
  have heq : (fun t : ℝ ↦ -(∫ s in t..T, (Real.exp (-γ * (s - t)) : ℂ) * ψ s)) =
      fun t : ℝ ↦ (Real.exp (γ * t) : ℂ) * ∫ s in T..t, φ s := by
    ext t
    have hpt : (fun s : ℝ ↦ (Real.exp (-γ * (s - t)) : ℂ) * ψ s) =
        fun s : ℝ ↦ Real.exp (γ * t) • φ s := by
      ext s; dsimp only [φ]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      exact congrArg (· * ψ s) (congrArg Complex.ofReal (congrArg Real.exp (by ring)))
    rw [hpt, intervalIntegral.integral_smul, intervalIntegral.integral_symm T t, smul_neg,
      neg_neg, Complex.real_smul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_id))).mul hprim

/-! ### 1. Forward and Backward Heat Semigroups -/

private def forwardHeatPMCoeff {d : ℕ} {T : ℝ} (m₀ : PseudomeasureSpace d 0)
    (k : Fin d → ℤ) : C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := (Real.exp (-freqNorm k ^ 2 * (t : ℝ)) : ℂ) * m₀.coeff k
  continuous_toFun := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_subtype_val))).mul continuous_const

private lemma exp_mul_norm_forwardHeatPMCoeff_le {d : ℕ} {T α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m₀ : PseudomeasureSpace d 0) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    Real.exp (α * (t : ℝ) * freqNorm k) * ‖forwardHeatPMCoeff m₀ k t‖ ≤ ‖m₀‖ := by
  dsimp only [forwardHeatPMCoeff, ContinuousMap.coe_mk]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc,
    ← Real.exp_add]
  have hexp_le : Real.exp (α * (t : ℝ) * freqNorm k + -freqNorm k ^ 2 * (t : ℝ)) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    by_cases hk : k = 0
    · simp [hk]
    · have hk1 : α ≤ freqNorm k := hα1.trans (one_le_freqNorm_of_ne_zero hk)
      have hmul : freqNorm k * α ≤ freqNorm k * freqNorm k :=
        mul_le_mul le_rfl hk1 hα0 (freqNorm_nonneg k)
      have ht := mul_le_mul_of_nonneg_right hmul t.2.1
      linarith [sq (freqNorm k)]
  exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (m₀.coeff k))).trans
    (by simpa only [one_mul] using m₀.norm_coeff_le_norm le_rfl k)

private def forwardHeatPMRaw {d : ℕ} {T α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m₀ : PseudomeasureSpace d 0) : SpaceTimePseudomeasure d T α :=
  SpaceTimePseudomeasure.ofPointwiseBound (forwardHeatPMCoeff m₀)
    (fun k t ↦ by
      dsimp only [forwardHeatPMCoeff, ContinuousMap.coe_mk]
      rw [freqNorm_neg, m₀.conj_coeff k, map_mul, conj_ofReal])
    (norm_nonneg m₀) (exp_mul_norm_forwardHeatPMCoeff_le hα0 hα1 m₀)

private lemma norm_forwardHeatPMRaw_eq {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m₀ : PseudomeasureSpace d 0) : ‖forwardHeatPMRaw (T := T) hα0 hα1 m₀‖ = ‖m₀‖ := by
  apply le_antisymm
  · refine (SpaceTimePseudomeasure.norm_le_iff (norm_nonneg m₀)).2 fun k t ↦ ?_
    rw [forwardHeatPMRaw, SpaceTimePseudomeasure.ofPointwiseBound_coeff]
    exact exp_mul_norm_forwardHeatPMCoeff_le hα0 hα1 m₀ k t
  · refine PseudomeasureSpace.norm_le_iff.2 fun k ↦ ?_
    rw [zero_mul, Real.exp_zero, one_mul]
    have h0 := (forwardHeatPMRaw (T := T) hα0 hα1 m₀).exp_mul_norm_coeff_le_norm k
      ⟨0, Set.left_mem_Icc.2 hT⟩
    simpa [forwardHeatPMRaw, forwardHeatPMCoeff] using h0

/-- Forward heat semigroup $m_0 \mapsto e^{t\Delta} m_0$ from $PM^0(\mathbb{T}^d)$ into
$\mathcal{PM}^\alpha$ for $0 \le T$ and $0 \le \alpha \le 1$. -/
def forwardHeatPM {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    PseudomeasureSpace d 0 →L[ℝ] SpaceTimePseudomeasure d T α :=
  LinearMap.mkContinuous
    { toFun := forwardHeatPMRaw hα0 hα1
      map_add' := fun m₁ m₂ ↦ by
        ext k t; simp [forwardHeatPMRaw, forwardHeatPMCoeff, mul_add]
      map_smul' := fun r m₀ ↦ by
        ext k t
        simp only [forwardHeatPMRaw, SpaceTimePseudomeasure.ofPointwiseBound_coeff,
          SpaceTimePseudomeasure.smul_coeff, ContinuousMap.smul_apply,
          PseudomeasureSpace.smul_coeff, Complex.real_smul, forwardHeatPMCoeff,
          ContinuousMap.coe_mk, RingHom.id_apply]
        ring }
    1 fun m₀ ↦ by simpa using (norm_forwardHeatPMRaw_eq hT hα0 hα1 m₀).le

@[simp] theorem forwardHeatPM_coeff {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m₀ : PseudomeasureSpace d 0) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    (forwardHeatPM hT hα0 hα1 m₀).coeff k t =
      (Real.exp (-freqNorm k ^ 2 * (t : ℝ)) : ℂ) * m₀.coeff k := by
  simp [forwardHeatPM, forwardHeatPMRaw, forwardHeatPMCoeff]

@[simp] theorem sliceZero_forwardHeatPM {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (m₀ : PseudomeasureSpace d 0) :
    (forwardHeatPM hT hα0 hα1 m₀).sliceZero hT = m₀ := by
  ext k; simp

theorem norm_forwardHeatPM_eq {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m₀ : PseudomeasureSpace d 0) : ‖forwardHeatPM hT hα0 hα1 m₀‖ = ‖m₀‖ :=
  norm_forwardHeatPMRaw_eq hT hα0 hα1 m₀

theorem norm_forwardHeatPM_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m₀ : PseudomeasureSpace d 0) : ‖forwardHeatPM hT hα0 hα1 m₀‖ ≤ ‖m₀‖ :=
  (norm_forwardHeatPM_eq hT hα0 hα1 m₀).le

theorem norm_sliceTerminal_forwardHeatPM_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (m₀ : PseudomeasureSpace d 0) :
    ‖(forwardHeatPM hT hα0 hα1 m₀).sliceTerminal hT‖ ≤ ‖m₀‖ :=
  ((forwardHeatPM hT hα0 hα1 m₀).norm_sliceTerminal_le hT).trans
    (norm_forwardHeatPM_le hT hα0 hα1 m₀)

private def backwardHeatWienerCoeff {d : ℕ} {T β : ℝ} (u : WienerSpace d β)
    (k : Fin d → ℤ) : C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := (Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ))) : ℂ) * torusFourierCoeff u k
  continuous_toFun := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_subtype_val)))).mul continuous_const

private lemma norm_backwardHeatWienerCoeff_eq {d : ℕ} {T β : ℝ} (hT : 0 ≤ T)
    (u : WienerSpace d β) (k : Fin d → ℤ) :
    ‖backwardHeatWienerCoeff (T := T) u k‖ = ‖torusFourierCoeff u k‖ := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
    dsimp only [backwardHeatWienerCoeff, ContinuousMap.coe_mk]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (freqNorm k), t.2.2])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  · have hT_eval :=
      (backwardHeatWienerCoeff (T := T) u k).norm_coe_le_norm ⟨T, Set.right_mem_Icc.2 hT⟩
    simpa [backwardHeatWienerCoeff] using hT_eval

private def backwardHeatWienerRaw {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (u : WienerSpace d β) : SpaceTimeWiener d T β :=
  SpaceTimeWiener.ofFourierCoeff hβ (backwardHeatWienerCoeff u)
    (fun k t ↦ by
      dsimp only [backwardHeatWienerCoeff, ContinuousMap.coe_mk]
      rw [freqNorm_neg, torusFourierCoeff_neg_freq, map_mul, conj_ofReal])
    (u.summable_exp_mul_fourierCoeff.congr fun k ↦ by
      rw [norm_backwardHeatWienerCoeff_eq hT u k])

private lemma norm_backwardHeatWienerRaw_eq {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (u : WienerSpace d β) : ‖backwardHeatWienerRaw hT hβ u‖ = ‖u‖ := by
  rw [SpaceTimeWiener.norm_def, WienerSpace.norm_def]
  congr 1 with k
  dsimp only [backwardHeatWienerRaw]
  rw [SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff, norm_backwardHeatWienerCoeff_eq hT u k]

/-- Backward heat semigroup $u \mapsto e^{(T-t)\Delta} u$ from $B_\beta(\mathbb{T}^d)$ into
$\mathcal{B}_\beta$ for $0 \le T$ and $0 \le \beta$. -/
def backwardHeatWiener {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) :
    WienerSpace d β →L[ℝ] SpaceTimeWiener d T β :=
  LinearMap.mkContinuous
    { toFun := backwardHeatWienerRaw hT hβ
      map_add' := fun u₁ u₂ ↦ SpaceTimeWiener.ext_fourierCoeff fun k ↦ by
        ext t
        simp only [backwardHeatWienerRaw, SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff,
          SpaceTimeWiener.toContinuousMap_add, spaceTimeFourierCoeff_add, ContinuousMap.add_apply,
          backwardHeatWienerCoeff, ContinuousMap.coe_mk]
        rw [WienerSpace.coe_add, torusFourierCoeff_add
          (u₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (u₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) k, mul_add]
      map_smul' := fun r u ↦ SpaceTimeWiener.ext_fourierCoeff fun k ↦ by
        ext t
        simp only [backwardHeatWienerRaw, SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff,
          SpaceTimeWiener.toContinuousMap_smul, spaceTimeFourierCoeff_smul,
          ContinuousMap.smul_apply, Complex.real_smul, backwardHeatWienerCoeff,
          ContinuousMap.coe_mk, WienerSpace.coe_smul, torusFourierCoeff_smul, RingHom.id_apply]
        ring }
    1 fun u ↦ by simpa using (norm_backwardHeatWienerRaw_eq hT hβ u).le

theorem spaceTimeFourierCoeff_backwardHeatWiener_apply {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (u : WienerSpace d β) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    spaceTimeFourierCoeff (backwardHeatWiener hT hβ u).toContinuousMap k t =
      (Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ))) : ℂ) * torusFourierCoeff u k := by
  change spaceTimeFourierCoeff (backwardHeatWienerRaw hT hβ u).toContinuousMap k t = _
  rw [backwardHeatWienerRaw, SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff]; rfl

@[simp] theorem slice_terminal_backwardHeatWiener {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (u : WienerSpace d β) :
    (backwardHeatWiener hT hβ u).slice ⟨T, Set.right_mem_Icc.2 hT⟩ = u :=
  WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
    rw [SpaceTimeWiener.torusFourierCoeff_slice, spaceTimeFourierCoeff_backwardHeatWiener_apply]
    simp

theorem norm_backwardHeatWiener_eq {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (u : WienerSpace d β) : ‖backwardHeatWiener hT hβ u‖ = ‖u‖ :=
  norm_backwardHeatWienerRaw_eq hT hβ u

theorem norm_backwardHeatWiener_le {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (u : WienerSpace d β) : ‖backwardHeatWiener hT hβ u‖ ≤ ‖u‖ :=
  (norm_backwardHeatWiener_eq hT hβ u).le

/-- Coordinatewise backward heat semigroup $w \mapsto e^{(T-t)\Delta} w$ from
$(B_\beta(\mathbb{T}^d))^d$ into $(\mathcal{B}_\beta)^d$. -/
def backwardHeatVecWiener {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) :
    VecWienerSpace d β →L[ℝ] VecSpaceTimeWiener d T β :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ VecSpaceTimeWiener.ofFn fun i ↦ backwardHeatWiener hT hβ (w i)
      map_add' := fun _ _ ↦ by ext i p; simp
      map_smul' := fun _ _ ↦ by ext i p; simp }
    1 fun w ↦ by
      rw [one_mul, VecSpaceTimeWiener.norm_eq_sum, VecWienerSpace.norm_eq_sum]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, VecSpaceTimeWiener.ofFn_apply]
      exact Finset.sum_le_sum fun i _ ↦ norm_backwardHeatWiener_le hT hβ (w i)

@[simp] theorem backwardHeatVecWiener_apply {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (w : VecWienerSpace d β) (i : Fin d) :
    backwardHeatVecWiener hT hβ w i = backwardHeatWiener hT hβ (w i) := by
  simp [backwardHeatVecWiener]

theorem slice_terminal_backwardHeatVecWiener {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (w : VecWienerSpace d β) (i : Fin d) :
    (backwardHeatVecWiener hT hβ w i).slice ⟨T, Set.right_mem_Icc.2 hT⟩ = w i := by simp

theorem norm_backwardHeatVecWiener_le {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (w : VecWienerSpace d β) : ‖backwardHeatVecWiener hT hβ w‖ ≤ ‖w‖ := by
  rw [VecSpaceTimeWiener.norm_eq_sum, VecWienerSpace.norm_eq_sum]
  simp_rw [backwardHeatVecWiener_apply]
  exact Finset.sum_le_sum fun i _ ↦ norm_backwardHeatWiener_le hT hβ (w i)

/-- Backward heat evolution of the spatial gradient $g \mapsto e^{(T-t)\Delta} Dg$ from
$B^1_\beta(\mathbb{T}^d)$ into $(\mathcal{B}_\beta)^d$. -/
def backwardHeatGrad {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) :
    WienerC1Space d β →L[ℝ] VecSpaceTimeWiener d T β :=
  (backwardHeatVecWiener hT hβ).comp (spatialGrad hβ)

@[simp] theorem backwardHeatGrad_apply {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (g : WienerC1Space d β) :
    backwardHeatGrad hT hβ g = backwardHeatVecWiener hT hβ (spatialGrad hβ g) := by rfl

theorem norm_backwardHeatGrad_le {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (g : WienerC1Space d β) : ‖backwardHeatGrad hT hβ g‖ ≤ Real.sqrt d * ‖g‖ :=
  (norm_backwardHeatVecWiener_le hT hβ (spatialGrad hβ g)).trans (norm_spatialGrad_le hβ g)

/-! ### 2. Forward Duhamel Operator $I^+$ (`duhamelPlus`, Lemma 2) -/

private def duhamelPlusIntegrand {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (s : ℝ) : ℂ :=
  ∑ n : Fin d, Complex.I * (k n : ℂ) *
    (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k (clampIcc hT s)

private lemma continuous_duhamelPlusIntegrand {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) :
    Continuous (duhamelPlusIntegrand hT hα0 f g k) :=
  continuous_sum_finset Finset.univ fun n _ ↦ continuous_const.mul
    (((mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k).continuous.comp
      (continuous_clampIcc hT))

private def duhamelPlusCoeff {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) : C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ),
    (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) : ℂ) * duhamelPlusIntegrand hT hα0 f g k s
  continuous_toFun :=
    (continuous_forwardExpIntegral (freqNorm k ^ 2)
      (continuous_duhamelPlusIntegrand hT hα0 f g k)).comp continuous_subtype_val

private lemma conj_duhamelPlusCoeff {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    duhamelPlusCoeff hT hα0 f g (-k) t = conj (duhamelPlusCoeff hT hα0 f g k t) := by
  dsimp only [duhamelPlusCoeff, ContinuousMap.coe_mk]
  rw [← intervalIntegral.intervalIntegral_conj, freqNorm_neg]
  congr 1 with s
  rw [map_mul, conj_ofReal]; congr 1
  dsimp only [duhamelPlusIntegrand]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Pi.neg_apply, Int.cast_neg, map_mul, map_mul, conj_I, map_intCast,
    (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).conj_coeff k (clampIcc hT s)]
  ring

private lemma duhamelPlusCoeff_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) :
    duhamelPlusCoeff hT hα0 f g 0 = 0 := by
  ext t; simp [duhamelPlusCoeff, duhamelPlusIntegrand]

private lemma norm_duhamelPlusIntegrand_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ‖duhamelPlusIntegrand hT hα0 f g k s‖ ≤
      freqNorm k * Real.exp (-α * s * freqNorm k) * ‖f‖ * ‖g‖ := by
  have hclamp : clampIcc hT s = ⟨s, hs⟩ := clampIcc_of_mem hT hs
  dsimp only [duhamelPlusIntegrand]
  rw [hclamp]
  calc ‖∑ n : Fin d, Complex.I * (k n : ℂ) *
        (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖
      ≤ ∑ n : Fin d, ‖Complex.I * (k n : ℂ) *
          (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ := norm_sum_le _ _
    _ ≤ ∑ n : Fin d, freqNorm k * (Real.exp (-α * s * freqNorm k) * (‖f n‖ * ‖g‖)) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_intCast]
        have hkn : |(k n : ℝ)| ≤ freqNorm k := abs_coord_le_freqNorm k n
        have hpm := ((mulWienerPseudomeasure hT hα0 le_rfl (f n) g).exp_mul_norm_coeff_le_norm k
          ⟨s, hs⟩).trans (norm_mulWienerPseudomeasure_le hT hα0 le_rfl (f n) g)
        have hcoeff : ‖(mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ ≤
            Real.exp (-α * s * freqNorm k) * (‖f n‖ * ‖g‖) := by
          have hm := mul_le_mul_of_nonneg_left hpm (Real.exp_nonneg (-α * s * freqNorm k))
          have hexp1 : Real.exp (-α * s * freqNorm k) *
              (Real.exp (α * s * freqNorm k) *
                ‖(mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖) =
              ‖(mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k ⟨s, hs⟩‖ := by
            rw [← mul_assoc, ← Real.exp_add]
            have : -α * s * freqNorm k + α * s * freqNorm k = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
          rwa [hexp1] at hm
        exact mul_le_mul hkn hcoeff (norm_nonneg _) (freqNorm_nonneg k)
    _ = freqNorm k * Real.exp (-α * s * freqNorm k) * ‖f‖ * ‖g‖ := by
        simp_rw [← mul_assoc, mul_assoc _ ‖f _‖ ‖g‖, ← Finset.mul_sum, ← Finset.sum_mul,
          ← VecSpaceTimeWiener.norm_eq_sum]
        ring

private lemma exp_mul_norm_duhamelPlusCoeff_le_of_ne_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (f : VecSpaceTimeWiener d T (α * T))
    (g : SpaceTimePseudomeasure d T α) {k : Fin d → ℤ} (hk : k ≠ 0) (t : Set.Icc (0 : ℝ) T) :
    Real.exp (α * (t : ℝ) * freqNorm k) * ‖duhamelPlusCoeff hT hα0 f g k t‖ ≤
      (1 / (freqNorm k - α)) * ‖f‖ * ‖g‖ := by
  have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
  have hk_pos : 0 < freqNorm k := lt_of_lt_of_le zero_lt_one hk1
  have hka_pos : 0 < freqNorm k - α := sub_pos.2 (hα1.trans_le hk1)
  let c : ℝ := freqNorm k ^ 2 - α * freqNorm k
  have hc_eq : c = freqNorm k * (freqNorm k - α) := by dsimp only [c]; ring
  have hc_pos : 0 < c := by rw [hc_eq]; exact mul_pos hk_pos hka_pos
  let K : ℝ := Real.exp (-freqNorm k ^ 2 * (t : ℝ)) * (freqNorm k * ‖f‖ * ‖g‖)
  have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ K * Real.exp (c * s)) volume 0 (t : ℝ) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 (t : ℝ)
  have hint_le : ‖duhamelPlusCoeff hT hα0 f g k t‖ ≤
      ∫ s in (0 : ℝ)..(t : ℝ), K * Real.exp (c * s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Filter.Eventually.of_forall fun s hs ↦ ?_) hmaj_int
    have hs_mem : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (norm_duhamelPlusIntegrand_le hT hα0 f g k hs_mem)
      (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [K, c]
    have hexp_eq : Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) * Real.exp (-α * s * freqNorm k) =
        Real.exp (-freqNorm k ^ 2 * (t : ℝ)) *
          Real.exp ((freqNorm k ^ 2 - α * freqNorm k) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) *
          (freqNorm k * Real.exp (-α * s * freqNorm k) * ‖f‖ * ‖g‖)
        = (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) * Real.exp (-α * s * freqNorm k)) *
            (freqNorm k * ‖f‖ * ‖g‖) := by ring
      _ = Real.exp (-freqNorm k ^ 2 * (t : ℝ)) * (freqNorm k * ‖f‖ * ‖g‖) *
            Real.exp ((freqNorm k ^ 2 - α * freqNorm k) * s) := by rw [hexp_eq]; ring
  have heval : ∫ s in (0 : ℝ)..(t : ℝ), K * Real.exp (c * s) =
      K * ((Real.exp (c * (t : ℝ)) - 1) / c) := by
    have hK : (fun s : ℝ ↦ K * Real.exp (c * s)) = fun s ↦ K • Real.exp (c * s) :=
      funext fun _ ↦ (smul_eq_mul _ _).symm
    rw [hK, intervalIntegral.integral_smul, integral_exp_mul hc_pos.ne', mul_zero, Real.exp_zero,
      smul_eq_mul]
  calc Real.exp (α * (t : ℝ) * freqNorm k) * ‖duhamelPlusCoeff hT hα0 f g k t‖
      ≤ Real.exp (α * (t : ℝ) * freqNorm k) *
          (K * ((Real.exp (c * (t : ℝ)) - 1) / c)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans_eq heval) (Real.exp_nonneg _)
    _ = ((1 - Real.exp (-c * (t : ℝ))) / (freqNorm k - α)) * ‖f‖ * ‖g‖ := by
        dsimp only [K]
        have hexp_prod : Real.exp (α * (t : ℝ) * freqNorm k) *
            Real.exp (-freqNorm k ^ 2 * (t : ℝ)) * (Real.exp (c * (t : ℝ)) - 1) =
            1 - Real.exp (-c * (t : ℝ)) := by
          have h1 : α * (t : ℝ) * freqNorm k + -freqNorm k ^ 2 * (t : ℝ) = -c * (t : ℝ) := by
            dsimp only [c]; ring
          have h2 : -c * (t : ℝ) + c * (t : ℝ) = 0 := by ring
          rw [← Real.exp_add, h1, mul_sub, ← Real.exp_add, h2, Real.exp_zero, mul_one]
        calc Real.exp (α * (t : ℝ) * freqNorm k) *
              (Real.exp (-freqNorm k ^ 2 * (t : ℝ)) * (freqNorm k * ‖f‖ * ‖g‖) *
                ((Real.exp (c * (t : ℝ)) - 1) / c))
            = (Real.exp (α * (t : ℝ) * freqNorm k) *
                Real.exp (-freqNorm k ^ 2 * (t : ℝ)) * (Real.exp (c * (t : ℝ)) - 1)) *
                (freqNorm k / c) * ‖f‖ * ‖g‖ := by ring
          _ = ((1 - Real.exp (-c * (t : ℝ))) / (freqNorm k - α)) * ‖f‖ * ‖g‖ := by
              rw [hexp_prod, hc_eq, div_mul_eq_div_div, div_self hk_pos.ne', div_eq_mul_inv,
                one_mul, ← div_eq_mul_inv]
    _ ≤ (1 / (freqNorm k - α)) * ‖f‖ * ‖g‖ := by
        have h1 : (1 - Real.exp (-c * (t : ℝ))) / (freqNorm k - α) ≤ 1 / (freqNorm k - α) :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-c * (t : ℝ))]) hka_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)) (norm_nonneg g)

private lemma exp_mul_norm_duhamelPlusCoeff_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (f : VecSpaceTimeWiener d T (α * T))
    (g : SpaceTimePseudomeasure d T α) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    Real.exp (α * (t : ℝ) * freqNorm k) * ‖duhamelPlusCoeff hT hα0 f g k t‖ ≤
      (1 / (1 - α)) * ‖f‖ * ‖g‖ := by
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  by_cases hk : k = 0
  · subst hk; rw [duhamelPlusCoeff_zero, ContinuousMap.zero_apply, norm_zero, mul_zero]; positivity
  · refine (exp_mul_norm_duhamelPlusCoeff_le_of_ne_zero hT hα0 hα1 f g hk t).trans ?_
    have hdiv : 1 / (freqNorm k - α) ≤ 1 / (1 - α) :=
      one_div_le_one_div_of_le h1a (sub_le_sub_right (one_le_freqNorm_of_ne_zero hk) α)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv (norm_nonneg f)) (norm_nonneg g)

private def duhamelPlusRaw {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) :
    SpaceTimePseudomeasure d T α :=
  SpaceTimePseudomeasure.ofPointwiseBound (duhamelPlusCoeff hT hα0 f g)
    (conj_duhamelPlusCoeff hT hα0 f g)
    (mul_nonneg (mul_nonneg (one_div_nonneg.2 (sub_nonneg.2 hα1.le)) (norm_nonneg f))
      (norm_nonneg g))
    (exp_mul_norm_duhamelPlusCoeff_le hT hα0 hα1 f g)

private lemma duhamelPlusIntegrand_add_left {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f₁ f₂ : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (s : ℝ) :
    duhamelPlusIntegrand hT hα0 (f₁ + f₂) g k s =
      duhamelPlusIntegrand hT hα0 f₁ g k s + duhamelPlusIntegrand hT hα0 f₂ g k s := by
  dsimp only [duhamelPlusIntegrand]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change _ * ((mulWienerPseudomeasure hT hα0 le_rfl (f₁ n + f₂ n) g).coeff k _) = _
  rw [map_add, add_apply, SpaceTimePseudomeasure.add_coeff, ContinuousMap.add_apply, mul_add]

private lemma duhamelPlusIntegrand_smul_left {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (r : ℝ) (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (s : ℝ) :
    duhamelPlusIntegrand hT hα0 (r • f) g k s = r • duhamelPlusIntegrand hT hα0 f g k s := by
  dsimp only [duhamelPlusIntegrand]; rw [Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change _ * ((mulWienerPseudomeasure hT hα0 le_rfl (r • f n) g).coeff k _) = _
  rw [map_smul, smul_apply, SpaceTimePseudomeasure.smul_coeff, ContinuousMap.smul_apply,
    Complex.real_smul]
  ring

private lemma duhamelPlusIntegrand_add_right {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (f : VecSpaceTimeWiener d T (α * T)) (g₁ g₂ : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (s : ℝ) :
    duhamelPlusIntegrand hT hα0 f (g₁ + g₂) k s =
      duhamelPlusIntegrand hT hα0 f g₁ k s + duhamelPlusIntegrand hT hα0 f g₂ k s := by
  dsimp only [duhamelPlusIntegrand]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_add, SpaceTimePseudomeasure.add_coeff, ContinuousMap.add_apply, mul_add]

private lemma duhamelPlusIntegrand_smul_right {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (r : ℝ) (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (s : ℝ) :
    duhamelPlusIntegrand hT hα0 f (r • g) k s = r • duhamelPlusIntegrand hT hα0 f g k s := by
  dsimp only [duhamelPlusIntegrand]; rw [Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, SpaceTimePseudomeasure.smul_coeff, ContinuousMap.smul_apply, Complex.real_smul]
  ring

/-- Forward Duhamel bilinear operator
$I^+(f, g)(t) = \int_0^t e^{(t-s)\Delta} \mathrm{div}(f g)\,ds$ mapping
$(\mathcal{B}_{\alpha T})^d \times \mathcal{PM}^\alpha \to \mathcal{PM}^\alpha$ for $0 \le T$ and
$0 \le \alpha < 1$. -/
def duhamelPlus {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    VecSpaceTimeWiener d T (α * T) →L[ℝ] SpaceTimePseudomeasure d T α →L[ℝ]
      SpaceTimePseudomeasure d T α :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (duhamelPlusRaw hT hα0 hα1)
      (fun f₁ f₂ g ↦ by
        ext k t; simp only [duhamelPlusRaw, SpaceTimePseudomeasure.add_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.add_apply, duhamelPlusCoeff,
          ContinuousMap.coe_mk]
        have h1 : IntervalIntegrable (fun s : ℝ ↦
            (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) : ℂ) *
              duhamelPlusIntegrand hT hα0 f₁ g k s) volume 0 (t : ℝ) :=
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul
            (continuous_duhamelPlusIntegrand hT hα0 f₁ g k)).intervalIntegrable 0 (t : ℝ)
        have h2 : IntervalIntegrable (fun s : ℝ ↦
            (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) : ℂ) *
              duhamelPlusIntegrand hT hα0 f₂ g k s) volume 0 (t : ℝ) :=
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul
            (continuous_duhamelPlusIntegrand hT hα0 f₂ g k)).intervalIntegrable 0 (t : ℝ)
        simp_rw [duhamelPlusIntegrand_add_left, mul_add]
        exact intervalIntegral.integral_add h1 h2)
      (fun r f g ↦ by
        ext k t; simp only [duhamelPlusRaw, SpaceTimePseudomeasure.smul_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.smul_apply, duhamelPlusCoeff,
          ContinuousMap.coe_mk]
        simp_rw [duhamelPlusIntegrand_smul_left, mul_smul_comm]
        exact intervalIntegral.integral_smul r _)
      (fun f g₁ g₂ ↦ by
        ext k t; simp only [duhamelPlusRaw, SpaceTimePseudomeasure.add_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.add_apply, duhamelPlusCoeff,
          ContinuousMap.coe_mk]
        have h1 : IntervalIntegrable (fun s : ℝ ↦
            (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) : ℂ) *
              duhamelPlusIntegrand hT hα0 f g₁ k s) volume 0 (t : ℝ) :=
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul
            (continuous_duhamelPlusIntegrand hT hα0 f g₁ k)).intervalIntegrable 0 (t : ℝ)
        have h2 : IntervalIntegrable (fun s : ℝ ↦
            (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) : ℂ) *
              duhamelPlusIntegrand hT hα0 f g₂ k s) volume 0 (t : ℝ) :=
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul
            (continuous_duhamelPlusIntegrand hT hα0 f g₂ k)).intervalIntegrable 0 (t : ℝ)
        simp_rw [duhamelPlusIntegrand_add_right, mul_add]
        exact intervalIntegral.integral_add h1 h2)
      (fun r f g ↦ by
        ext k t; simp only [duhamelPlusRaw, SpaceTimePseudomeasure.smul_coeff,
          SpaceTimePseudomeasure.ofPointwiseBound_coeff, ContinuousMap.smul_apply, duhamelPlusCoeff,
          ContinuousMap.coe_mk]
        simp_rw [duhamelPlusIntegrand_smul_right, mul_smul_comm]
        exact intervalIntegral.integral_smul r _))
    (1 / (1 - α)) fun f g ↦ by
      rw [LinearMap.mk₂_apply]
      refine (SpaceTimePseudomeasure.norm_le_iff
        (mul_nonneg (mul_nonneg (one_div_nonneg.2 (sub_nonneg.2 hα1.le)) (norm_nonneg f))
          (norm_nonneg g))).2 fun k t ↦ ?_
      rw [duhamelPlusRaw, SpaceTimePseudomeasure.ofPointwiseBound_coeff]
      exact exp_mul_norm_duhamelPlusCoeff_le hT hα0 hα1 f g k t

@[simp] theorem duhamelPlus_coeff {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α)
    (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    (duhamelPlus hT hα0 hα1 f g).coeff k t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        (Real.exp (-freqNorm k ^ 2 * ((t : ℝ) - s)) : ℂ) *
          ∑ n : Fin d, Complex.I * (k n : ℂ) *
            (mulWienerPseudomeasure hT hα0 le_rfl (f n) g).coeff k (clampIcc hT s) := by
  simp [duhamelPlus, duhamelPlusRaw, duhamelPlusCoeff, duhamelPlusIntegrand]

theorem exp_mul_norm_duhamelPlus_coeff_le_of_ne_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (f : VecSpaceTimeWiener d T (α * T))
    (g : SpaceTimePseudomeasure d T α) {k : Fin d → ℤ} (hk : k ≠ 0)
    (t : Set.Icc (0 : ℝ) T) :
    Real.exp (α * (t : ℝ) * freqNorm k) * ‖(duhamelPlus hT hα0 hα1 f g).coeff k t‖ ≤
      (1 / (freqNorm k - α)) * ‖f‖ * ‖g‖ := by
  have hcoeff : (duhamelPlus hT hα0 hα1 f g).coeff k t = duhamelPlusCoeff hT hα0 f g k t := by
    simp [duhamelPlus, duhamelPlusRaw]
  rw [hcoeff]
  exact exp_mul_norm_duhamelPlusCoeff_le_of_ne_zero hT hα0 hα1 f g hk t

/-- **Lemma 2** (`\label{I+Lemma}`, `arXiv:2512.11210v1`): bilinear estimate
$\|I^+(f, g)\|_{\mathcal{PM}^\alpha} \le \frac{1}{1-\alpha} \|f\|_{\mathcal{B}_{\alpha T}}
\|g\|_{\mathcal{PM}^\alpha}$. -/
theorem norm_duhamelPlus_apply_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) :
    ‖duhamelPlus hT hα0 hα1 f g‖ ≤ (1 / (1 - α)) * ‖f‖ * ‖g‖ := by
  refine (SpaceTimePseudomeasure.norm_le_iff
    (mul_nonneg (mul_nonneg (one_div_nonneg.2 (sub_nonneg.2 hα1.le)) (norm_nonneg f))
      (norm_nonneg g))).2 fun k t ↦ ?_
  have hcoeff : (duhamelPlus hT hα0 hα1 f g).coeff k t = duhamelPlusCoeff hT hα0 f g k t := by
    simp [duhamelPlus, duhamelPlusRaw]
  rw [hcoeff]
  exact exp_mul_norm_duhamelPlusCoeff_le hT hα0 hα1 f g k t

theorem norm_duhamelPlus_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ‖duhamelPlus (d := d) hT hα0 hα1‖ ≤ 1 / (1 - α) :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (one_div_nonneg.2 (sub_nonneg.2 hα1.le))
    (norm_duhamelPlus_apply_le hT hα0 hα1)

@[simp] theorem duhamelPlus_coeff_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) :
    (duhamelPlus hT hα0 hα1 f g).coeff 0 = 0 := by
  ext t; simp

@[simp] theorem sliceZero_duhamelPlus {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (f : VecSpaceTimeWiener d T (α * T)) (g : SpaceTimePseudomeasure d T α) :
    (duhamelPlus hT hα0 hα1 f g).sliceZero hT = 0 := by
  ext k; simp

/-! ### 3. Backward Duhamel Operator $I^-$ (`duhamelMinus`, Lemma 3) -/

private def duhamelMinusCoeff {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (h : SpaceTimeWiener d T β)
    (n : Fin d) (k : Fin d → ℤ) : C(Set.Icc (0 : ℝ) T, ℂ) where
  toFun t := -(∫ s in (t : ℝ)..T,
    (Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
      (Complex.I * (k n : ℂ) * spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)))
  continuous_toFun :=
    (continuous_backwardExpIntegral (freqNorm k ^ 2) T
      (continuous_const.mul
        ((spaceTimeFourierCoeff h.toContinuousMap k).continuous.comp
          (continuous_clampIcc hT)))).comp continuous_subtype_val

private lemma conj_duhamelMinusCoeff {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (h : SpaceTimeWiener d T β)
    (n : Fin d) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    duhamelMinusCoeff hT h n (-k) t = conj (duhamelMinusCoeff hT h n k t) := by
  dsimp only [duhamelMinusCoeff, ContinuousMap.coe_mk]
  rw [map_neg, ← intervalIntegral.intervalIntegral_conj, freqNorm_neg]
  congr 1; congr 1 with s
  rw [Pi.neg_apply, Int.cast_neg, map_mul, conj_ofReal, map_mul, map_mul, conj_I,
    map_intCast, spaceTimeFourierCoeff_neg_freq]
  ring

private lemma duhamelMinusCoeff_zero {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (h : SpaceTimeWiener d T β)
    (n : Fin d) : duhamelMinusCoeff hT h n 0 = 0 := by
  ext t; simp [duhamelMinusCoeff]

private lemma norm_duhamelMinusCoeff_le {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (h : SpaceTimeWiener d T β)
    (n : Fin d) (k : Fin d → ℤ) :
    ‖duhamelMinusCoeff hT h n k‖ ≤ ‖spaceTimeFourierCoeff h.toContinuousMap k‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ ?_
  by_cases hk : k = 0
  · subst hk; rw [duhamelMinusCoeff_zero]; simp
  · have hk1 : 1 ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
    have hk_pos : 0 < freqNorm k := lt_of_lt_of_le zero_lt_one hk1
    have hsq_pos : 0 < freqNorm k ^ 2 := sq_pos_of_pos hk_pos
    let M : ℝ := freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖
    have hmaj_int : IntervalIntegrable
        (fun s : ℝ ↦ M * Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ)))) volume (t : ℝ) T :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable (t : ℝ) T
    dsimp only [duhamelMinusCoeff, ContinuousMap.coe_mk]
    rw [norm_neg]
    have hint_le : ‖∫ s in (t : ℝ)..T,
        (Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
          (Complex.I * (k n : ℂ) *
            spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s))‖ ≤
        ∫ s in (t : ℝ)..T, M * Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) := by
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.2
        (Filter.Eventually.of_forall fun s _ ↦ ?_) hmaj_int
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul,
        norm_mul, norm_I, one_mul, Complex.norm_intCast]
      have hterm : |(k n : ℝ)| *
          ‖spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)‖ ≤ M :=
        mul_le_mul (abs_coord_le_freqNorm k n)
          ((spaceTimeFourierCoeff h.toContinuousMap k).norm_coe_le_norm (clampIcc hT s))
          (norm_nonneg _) (freqNorm_nonneg k)
      exact (mul_le_mul_of_nonneg_left hterm (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
    have heval : ∫ s in (t : ℝ)..T, M * Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) =
        M * ((1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) / freqNorm k ^ 2) := by
      have hpt : (fun s : ℝ ↦ M * Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ)))) =
          fun s : ℝ ↦ (M * Real.exp (freqNorm k ^ 2 * (t : ℝ))) •
            Real.exp ((-freqNorm k ^ 2) * s) := by
        ext s
        have hexp : Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) =
            Real.exp (freqNorm k ^ 2 * (t : ℝ)) * Real.exp ((-freqNorm k ^ 2) * s) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        rw [smul_eq_mul, hexp]; ring
      rw [hpt, intervalIntegral.integral_smul, integral_exp_mul (neg_ne_zero.2 hsq_pos.ne'),
        smul_eq_mul]
      have hexp_prod : Real.exp (freqNorm k ^ 2 * (t : ℝ)) *
          (Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t : ℝ))) =
          -(1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) := by
        have h1 : freqNorm k ^ 2 * (t : ℝ) + -freqNorm k ^ 2 * T =
            -freqNorm k ^ 2 * (T - (t : ℝ)) := by ring
        have h2 : freqNorm k ^ 2 * (t : ℝ) + -freqNorm k ^ 2 * (t : ℝ) = 0 := by ring
        rw [mul_sub, ← Real.exp_add, h1, ← Real.exp_add, h2, Real.exp_zero]; ring
      calc M * Real.exp (freqNorm k ^ 2 * (t : ℝ)) *
            ((Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t : ℝ))) /
              -freqNorm k ^ 2)
          = M * ((Real.exp (freqNorm k ^ 2 * (t : ℝ)) *
              (Real.exp (-freqNorm k ^ 2 * T) - Real.exp (-freqNorm k ^ 2 * (t : ℝ)))) /
              -freqNorm k ^ 2) := by ring
        _ = M * ((1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) / freqNorm k ^ 2) := by
            rw [hexp_prod, neg_div_neg_eq]
    refine (hint_le.trans_eq heval).trans ?_
    dsimp only [M]
    have hfrac : freqNorm k *
        ((1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) / freqNorm k ^ 2) ≤ 1 := by
      have hnum : 1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ))) ≤ 1 := by
        linarith [Real.exp_pos (-freqNorm k ^ 2 * (T - (t : ℝ)))]
      calc freqNorm k * ((1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) / freqNorm k ^ 2)
          ≤ freqNorm k * (1 / freqNorm k ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hsq_pos.le) hk_pos.le
        _ = 1 / freqNorm k := by field_simp [hk_pos.ne']
        _ ≤ 1 := div_le_one_of_le₀ hk1 hk_pos.le
    calc freqNorm k * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ *
          ((1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) / freqNorm k ^ 2)
        = (freqNorm k * ((1 - Real.exp (-freqNorm k ^ 2 * (T - (t : ℝ)))) / freqNorm k ^ 2)) *
            ‖spaceTimeFourierCoeff h.toContinuousMap k‖ := by ring
      _ ≤ 1 * ‖spaceTimeFourierCoeff h.toContinuousMap k‖ :=
          mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
      _ = ‖spaceTimeFourierCoeff h.toContinuousMap k‖ := one_mul _

private def duhamelMinusCoordRaw {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (h : SpaceTimeWiener d T β) (n : Fin d) : SpaceTimeWiener d T β :=
  SpaceTimeWiener.ofFourierCoeff hβ (duhamelMinusCoeff hT h n)
    (conj_duhamelMinusCoeff hT h n)
    (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (norm_duhamelMinusCoeff_le hT h n k)
        (Real.exp_nonneg _))
      h.summable_fourierCoeff)

private lemma norm_duhamelMinusCoordRaw_le {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β)
    (h : SpaceTimeWiener d T β) (n : Fin d) : ‖duhamelMinusCoordRaw hT hβ h n‖ ≤ ‖h‖ :=
  (duhamelMinusCoordRaw hT hβ h n).summable_fourierCoeff.tsum_le_tsum
    (fun k ↦ by
      rw [duhamelMinusCoordRaw, SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff]
      exact mul_le_mul_of_nonneg_left (norm_duhamelMinusCoeff_le hT h n k) (Real.exp_nonneg _))
    h.summable_fourierCoeff

private def duhamelMinusCoordCLM {d : ℕ} {T β : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) (n : Fin d) :
    SpaceTimeWiener d T β →L[ℝ] SpaceTimeWiener d T β :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ duhamelMinusCoordRaw hT hβ h n
      map_add' := fun h₁ h₂ ↦ SpaceTimeWiener.ext_fourierCoeff fun k ↦ by
        ext t
        simp only [duhamelMinusCoordRaw, SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff,
          SpaceTimeWiener.toContinuousMap_add, spaceTimeFourierCoeff_add, ContinuousMap.add_apply,
          duhamelMinusCoeff, ContinuousMap.coe_mk]
        have hi₁ : IntervalIntegrable (fun s : ℝ ↦
            (Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
              (Complex.I * (k n : ℂ) *
                spaceTimeFourierCoeff h₁.toContinuousMap k (clampIcc hT s))) volume (t : ℝ) T :=
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).mul
            (continuous_const.mul ((spaceTimeFourierCoeff h₁.toContinuousMap k).continuous.comp
              (continuous_clampIcc hT)))).intervalIntegrable (t : ℝ) T
        have hi₂ : IntervalIntegrable (fun s : ℝ ↦
            (Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
              (Complex.I * (k n : ℂ) *
                spaceTimeFourierCoeff h₂.toContinuousMap k (clampIcc hT s))) volume (t : ℝ) T :=
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const)))).mul
            (continuous_const.mul ((spaceTimeFourierCoeff h₂.toContinuousMap k).continuous.comp
              (continuous_clampIcc hT)))).intervalIntegrable (t : ℝ) T
        simp_rw [mul_add]
        rw [intervalIntegral.integral_add hi₁ hi₂, neg_add]
      map_smul' := fun r h ↦ SpaceTimeWiener.ext_fourierCoeff fun k ↦ by
        ext t
        simp only [duhamelMinusCoordRaw, SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff,
          SpaceTimeWiener.toContinuousMap_smul, spaceTimeFourierCoeff_smul,
          ContinuousMap.smul_apply, duhamelMinusCoeff, ContinuousMap.coe_mk, RingHom.id_apply]
        have hpt : (fun s : ℝ ↦ (Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
            (Complex.I * (k n : ℂ) *
              (r • spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s)))) =
            fun s : ℝ ↦ r • ((Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
              (Complex.I * (k n : ℂ) *
                spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s))) := by
          ext s; simp only [Complex.real_smul]; ring
        rw [hpt, intervalIntegral.integral_smul, smul_neg] }
    1 fun h ↦ by simpa using norm_duhamelMinusCoordRaw_le hT hβ h n

/-- Backward Duhamel operator $I^-(h)(t) = -\int_t^T e^{(s-t)\Delta} D h(\cdot, s)\,ds$ mapping
$\mathcal{B}_{\alpha T} \to (\mathcal{B}_{\alpha T})^d$ for $0 \le T$ and $0 \le \alpha$. -/
def duhamelMinus {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) :
    SpaceTimeWiener d T (α * T) →L[ℝ] VecSpaceTimeWiener d T (α * T) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ VecSpaceTimeWiener.ofFn fun n ↦
        duhamelMinusCoordCLM hT (mul_nonneg hα0 hT) n h
      map_add' := fun _ _ ↦ by ext n p; simp
      map_smul' := fun _ _ ↦ by ext n p; simp }
    d fun h ↦ by
      rw [VecSpaceTimeWiener.norm_eq_sum]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, VecSpaceTimeWiener.ofFn_apply]
      calc ∑ n : Fin d, ‖duhamelMinusCoordCLM hT (mul_nonneg hα0 hT) n h‖
          ≤ ∑ _n : Fin d, ‖h‖ :=
            Finset.sum_le_sum fun n _ ↦ norm_duhamelMinusCoordRaw_le hT (mul_nonneg hα0 hT) h n
        _ = (d : ℝ) * ‖h‖ := by simp

private lemma duhamelMinus_coord_eq {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (h : SpaceTimeWiener d T (α * T)) (n : Fin d) :
    duhamelMinus hT hα0 h n = duhamelMinusCoordRaw hT (mul_nonneg hα0 hT) h n := by
  simp [duhamelMinus, duhamelMinusCoordCLM]

theorem spaceTimeFourierCoeff_duhamelMinus_apply {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (h : SpaceTimeWiener d T (α * T)) (n : Fin d) (k : Fin d → ℤ) (t : Set.Icc (0 : ℝ) T) :
    spaceTimeFourierCoeff (duhamelMinus hT hα0 h n).toContinuousMap k t =
      -(∫ s in (t : ℝ)..T,
        (Real.exp (-freqNorm k ^ 2 * (s - (t : ℝ))) : ℂ) *
          (Complex.I * (k n : ℂ) *
            spaceTimeFourierCoeff h.toContinuousMap k (clampIcc hT s))) := by
  rw [duhamelMinus_coord_eq, duhamelMinusCoordRaw,
    SpaceTimeWiener.spaceTimeFourierCoeff_ofFourierCoeff]
  rfl

/-- **Lemma 3** (`\label{I-Lemma}`, `arXiv:2512.11210v1`), coordinate form:
$\|I^-(h)_n\|_{\mathcal{B}_{\alpha T}} \le \|h\|_{\mathcal{B}_{\alpha T}}$. -/
theorem norm_duhamelMinus_coord_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (h : SpaceTimeWiener d T (α * T)) (n : Fin d) :
    ‖duhamelMinus hT hα0 h n‖ ≤ ‖h‖ := by
  rw [duhamelMinus_coord_eq]
  exact norm_duhamelMinusCoordRaw_le hT (mul_nonneg hα0 hT) h n

/-- **Lemma 3** (`\label{I-Lemma}`, `arXiv:2512.11210v1`), vector form:
$\|I^-(h)\|_{(\mathcal{B}_{\alpha T})^d} \le d \|h\|_{\mathcal{B}_{\alpha T}}$. -/
theorem norm_duhamelMinus_apply_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (h : SpaceTimeWiener d T (α * T)) :
    ‖duhamelMinus hT hα0 h‖ ≤ (d : ℝ) * ‖h‖ := by
  rw [VecSpaceTimeWiener.norm_eq_sum]
  calc ∑ n : Fin d, ‖duhamelMinus hT hα0 h n‖
      ≤ ∑ _n : Fin d, ‖h‖ := Finset.sum_le_sum fun n _ ↦ norm_duhamelMinus_coord_le hT hα0 h n
    _ = (d : ℝ) * ‖h‖ := by simp

theorem norm_duhamelMinus_le {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α) :
    ‖duhamelMinus (d := d) hT hα0‖ ≤ d :=
  ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d) (norm_duhamelMinus_apply_le hT hα0)

@[simp] theorem spaceTimeFourierCoeff_duhamelMinus_zero {d : ℕ} {T α : ℝ} (hT : 0 ≤ T)
    (hα0 : 0 ≤ α) (h : SpaceTimeWiener d T (α * T)) (n : Fin d) :
    spaceTimeFourierCoeff (duhamelMinus hT hα0 h n).toContinuousMap 0 = 0 := by
  ext t; rw [spaceTimeFourierCoeff_duhamelMinus_apply]; simp

@[simp] theorem slice_terminal_duhamelMinus {d : ℕ} {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (h : SpaceTimeWiener d T (α * T)) (n : Fin d) :
    (duhamelMinus hT hα0 h n).slice ⟨T, Set.right_mem_Icc.2 hT⟩ = 0 :=
  WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
    rw [SpaceTimeWiener.torusFourierCoeff_slice, spaceTimeFourierCoeff_duhamelMinus_apply,
      WienerSpace.coe_zero, torusFourierCoeff_zero_fn]
    simp

end Papers.arxiv_2512_11210
