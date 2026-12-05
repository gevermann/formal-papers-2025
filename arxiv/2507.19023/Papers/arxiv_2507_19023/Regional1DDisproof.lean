module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, Sophie Chen, "Modulus of
   continuity for solutions of non-local heat equations", arXiv:2507.19023 (v5),
   https://arxiv.org/abs/2507.19023. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19023.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Box-Kernel Counterexample to the 1D Regional Modulus of Continuity Conjecture

Complementary box-kernel disproof of the 1D regional modulus-of-continuity conjecture of Andrews
and Chen, *Modulus of continuity for solutions of
non-local heat equations* (`arXiv:2507.19023v5`), strictly under standard Lean axioms. For the
paper's smooth mollified counterexample (`main.tex:1790-2432`), see
`Papers.arxiv_2507_19023.Regional1DSmoothDisproof`.

## Main declarations

* `Papers.arxiv_2507_19023.Regional1DModulusHyp`: strengthened bundle of the 1D regional
  modulus-of-continuity hypotheses on `I = [-D/2, D/2]` (including compactly supported kernel and
  asymptotic odd-extension limits `±1`).
* `Papers.arxiv_2507_19023.regional1DModulusHyp_iff`: definitional characterization of
  `Regional1DModulusHyp`.
* `Papers.arxiv_2507_19023.regional_1d_hypotheses_nonempty`: non-vacuity witness inhabiting
  `Regional1DModulusHyp`.
* `Papers.arxiv_2507_19023.thm_1d_mod_cont_reg_disproof`: explicit box-kernel counterexample
  proving that `Regional1DModulusHyp` does not imply preservation of the modulus of continuity for
  all `t ≥ 0`.
* `Papers.arxiv_2507_19023.thm_1d_mod_cont_reg_neg`: direct negation of the universal 1D regional
  modulus-of-continuity comparison statement.
* `Papers.arxiv_2507_19023.regional_1d_translation_gap`: explicit computation pinpointing the
  boundary-truncation discrepancy (`I` vs `I - m`) for asymmetric point pairs.

## Source correspondence

* `main.tex` (Section 3.1):
  * `\label{thm_1d_mod_cont_reg}` — `Regional1DModulusHyp`, `thm_1d_mod_cont_reg_disproof`, and
    `thm_1d_mod_cont_reg_neg` (complementing the smooth mollified construction in
    `Regional1DSmoothDisproof.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19023

open Filter MeasureTheory Set Topology

/-- Faithful bundle of all standing and local hypotheses of the 1D regional modulus-of-continuity
comparison statement for a nonlocal heat equation on `I = [-D/2, D/2]`. -/
def Regional1DModulusHyp (D : ℝ) (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ) : Prop :=
  let I : Set ℝ := Icc (-D / 2) (D / 2)
  let phiOdd : ℝ → ℝ → ℝ := fun r t ↦ oddExtension (fun s ↦ φ s t) r
  0 < D ∧
  IsRadialNonnegAntitoneKernel ρ ∧
  Integrable ρ ∧
  HasCompactSupport ρ ∧
  ContinuousOn (Function.uncurry u) (I ×ˢ Ici 0) ∧
  (∃ M < 1, ∀ x ∈ I, ∀ t ≥ 0, |u x t| ≤ M) ∧
  (∀ x ∈ I, ∀ t > 0, HasDerivAt (u x) (nonlocalOp I ρ (fun z ↦ u z t) x) t) ∧
  ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0) ∧
  (∀ t ≥ 0, φ 0 t = 0 ∧ Tendsto (fun r ↦ φ r t) (𝓝[>] 0) (𝓝 0)) ∧
  (∀ r ≥ 0, ∀ t ≥ 0, 0 ≤ φ r t) ∧
  (∀ t ≥ 0, ∃ φ_r : ℝ → ℝ,
    ∀ r ≥ 0, HasDerivWithinAt (fun s ↦ φ s t) (φ_r r) (Ici 0) r ∧ 0 < φ_r r) ∧
  IsModulusOfContinuity (fun r ↦ φ r 0) I (fun x ↦ u x 0) ∧
  (∀ t ≥ 0,
    Tendsto (fun r ↦ phiOdd r t) atTop (𝓝 1) ∧
    Tendsto (fun r ↦ phiOdd r t) atBot (𝓝 (-1))) ∧
  (∀ r ∈ I, ∀ t > 0,
    HasDerivAt (fun s ↦ phiOdd r s) (nonlocalOp I ρ (fun z ↦ phiOdd z t) r) t)

/-- Characterization of `Regional1DModulusHyp`. -/
theorem regional1DModulusHyp_iff (D : ℝ) (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ) :
    Regional1DModulusHyp D ρ u φ ↔
      let I : Set ℝ := Icc (-D / 2) (D / 2)
      let phiOdd : ℝ → ℝ → ℝ := fun r t ↦ oddExtension (fun s ↦ φ s t) r
      0 < D ∧
      IsRadialNonnegAntitoneKernel ρ ∧
      Integrable ρ ∧
      HasCompactSupport ρ ∧
      ContinuousOn (Function.uncurry u) (I ×ˢ Ici 0) ∧
      (∃ M < 1, ∀ x ∈ I, ∀ t ≥ 0, |u x t| ≤ M) ∧
      (∀ x ∈ I, ∀ t > 0, HasDerivAt (u x) (nonlocalOp I ρ (fun z ↦ u z t) x) t) ∧
      ContinuousOn (Function.uncurry φ) (Ici 0 ×ˢ Ici 0) ∧
      (∀ t ≥ 0, φ 0 t = 0 ∧ Tendsto (fun r ↦ φ r t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ r ≥ 0, ∀ t ≥ 0, 0 ≤ φ r t) ∧
      (∀ t ≥ 0, ∃ φ_r : ℝ → ℝ,
        ∀ r ≥ 0, HasDerivWithinAt (fun s ↦ φ s t) (φ_r r) (Ici 0) r ∧ 0 < φ_r r) ∧
      IsModulusOfContinuity (fun r ↦ φ r 0) I (fun x ↦ u x 0) ∧
      (∀ t ≥ 0,
        Tendsto (fun r ↦ phiOdd r t) atTop (𝓝 1) ∧
        Tendsto (fun r ↦ phiOdd r t) atBot (𝓝 (-1))) ∧
      (∀ r ∈ I, ∀ t > 0,
        HasDerivAt (fun s ↦ phiOdd r s) (nonlocalOp I ρ (fun z ↦ phiOdd z t) r) t) :=
  Iff.rfl

section KernelAndOperator

private def I₁ : Set ℝ := Icc (-1 : ℝ) 1

private def ρ₁ (z : ℝ) : ℝ := if |z| ≤ 1 then (1 / 2 : ℝ) else 0

private theorem ρ₁_radial : IsRadialNonnegAntitoneKernel ρ₁ := by
  rw [isRadialNonnegAntitoneKernel_iff]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · dsimp [ρ₁]
    split_ifs <;> norm_num
  · simp only [Real.norm_eq_abs] at hxy
    dsimp [ρ₁]
    split_ifs with hy hx hx
    · exact le_rfl
    · exact absurd (hxy.trans hy) hx
    · norm_num
    · exact le_rfl

private theorem ρ₁_eq_indicator :
    ρ₁ = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
  ext z
  simp only [ρ₁, indicator, mem_Icc, abs_le]

private theorem ρ₁_integrable : Integrable ρ₁ := by
  rw [ρ₁_eq_indicator]
  exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc

private theorem ρ₁_compactSupport : HasCompactSupport ρ₁ := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun z hz ↦ ?_
  rw [Function.mem_support, ρ₁] at hz
  by_contra hnot
  have hgt : ¬ |z| ≤ 1 := fun habs ↦ hnot (abs_le.mp habs)
  exact hz (ite_eq_right_iff.mpr fun habs ↦ (hgt habs).elim)

private abbrev C01 := C(Icc (0 : ℝ) 1, ℝ)

private def ext01 (f : C01) (z : ℝ) : ℝ := f (Set.projIcc 0 1 zero_le_one z)

private theorem continuous_ext01 (f : C01) : Continuous (ext01 f) :=
  f.continuous.comp continuous_projIcc

private theorem ext01_of_mem (f : C01) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ext01 f z = f ⟨z, hz⟩ := by
  simp [ext01, Set.projIcc_of_mem zero_le_one hz]

private theorem norm_ext01_le (f : C01) (z : ℝ) : |ext01 f z| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs, ext01] using ContinuousMap.norm_coe_le_norm f _

private theorem ext01_add (f g : C01) (z : ℝ) :
    ext01 (f + g) z = ext01 f z + ext01 g z := rfl

private theorem ext01_smul (c : ℝ) (f : C01) (z : ℝ) :
    ext01 (c • f) z = c * ext01 f z := rfl

private def revInt01 (f : C01) (r : ℝ) : ℝ :=
  ∫ z in (1 - r)..1, ext01 f z

private theorem revInt01_eq_sub (f : C01) (r : ℝ) :
    revInt01 f r = (∫ z in (0 : ℝ)..1, ext01 f z) - ∫ z in (0 : ℝ)..(1 - r), ext01 f z := by
  rw [revInt01]
  have hint : ∀ a b : ℝ, IntervalIntegrable (ext01 f) volume a b :=
    fun a b ↦ (continuous_ext01 f).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - r)) (hint (1 - r) 1)]
  ring

private theorem continuous_revInt01 (f : C01) : Continuous (revInt01 f) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (ext01 f) volume a b :=
    fun a b ↦ (continuous_ext01 f).intervalIntegrable a b
  have hfun : revInt01 f =
      fun r ↦ (∫ z in (0 : ℝ)..1, ext01 f z) - ∫ z in (0 : ℝ)..(1 - r), ext01 f z := by
    ext r
    exact revInt01_eq_sub f r
  rw [hfun]
  refine continuous_const.sub ?_
  exact (intervalIntegral.continuous_primitive hint 0).comp (continuous_const.sub continuous_id)

private def revInt01CLM (r : ℝ) : C01 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ revInt01 f r
      map_add' := fun f g ↦ by
        simp only [revInt01, ext01_add]
        exact intervalIntegral.integral_add
          ((continuous_ext01 f).intervalIntegrable _ _)
          ((continuous_ext01 g).intervalIntegrable _ _)
      map_smul' := fun c f ↦ by
        simp only [revInt01, ext01_smul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
    |r| fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, revInt01, Real.norm_eq_abs]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - r) (b := 1)
        (C := ‖f‖) (f := ext01 f) fun z _ ↦ by
          simpa [Real.norm_eq_abs] using norm_ext01_le f z
      have heq : |1 - (1 - r)| = |r| := by ring_nf
      rw [Real.norm_eq_abs, heq] at hle
      simpa [mul_comm] using hle

private theorem revInt01CLM_apply (r : ℝ) (f : C01) :
    revInt01CLM r f = revInt01 f r := rfl

private def P_op : C01 →L[ℝ] C01 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun r ↦ (1 / 2 : ℝ) * revInt01 f r + ((r : ℝ) / 2) * f r,
          (continuous_const.mul ((continuous_revInt01 f).comp continuous_subtype_val)).add
            ((continuous_subtype_val.div_const 2).mul f.continuous)⟩
      map_add' := fun f g ↦ by
        ext r
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, ← revInt01CLM_apply, map_add]
        ring
      map_smul' := fun c f ↦ by
        ext r
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, ← revInt01CLM_apply, map_smul]
        ring }
    1 fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro r
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs]
      have hr0 : 0 ≤ (r : ℝ) := r.2.1
      have hr1 : (r : ℝ) ≤ 1 := r.2.2
      have h1 : |revInt01 f r| ≤ (r : ℝ) * ‖f‖ := by
        simpa [revInt01CLM_apply, Real.norm_eq_abs, abs_of_nonneg hr0] using
          ((revInt01CLM r).le_opNorm f).trans
            (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _) (norm_nonneg f))
      have h2 : |f r| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f r
      have h12 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
      have hr2 : |(r : ℝ) / 2| = (r : ℝ) / 2 := abs_of_nonneg (by linarith)
      calc
        |(1 / 2 : ℝ) * revInt01 f r + ((r : ℝ) / 2) * f r|
            ≤ |(1 / 2 : ℝ) * revInt01 f r| + |((r : ℝ) / 2) * f r| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |revInt01 f r| + ((r : ℝ) / 2) * |f r| := by
            rw [abs_mul, abs_mul, h12, hr2]
        _ ≤ (1 / 2 : ℝ) * ((r : ℝ) * ‖f‖) + ((r : ℝ) / 2) * ‖f‖ := by
            gcongr
        _ = (r : ℝ) * ‖f‖ := by ring
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg f)
        _ = ‖f‖ := one_mul _

private theorem P_op_apply (f : C01) (r : Icc (0 : ℝ) 1) :
    P_op f r = (1 / 2 : ℝ) * revInt01 f r + ((r : ℝ) / 2) * f r := rfl

private theorem norm_P_op_le_one : ‖P_op‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def L_odd_op : C01 →L[ℝ] C01 :=
  P_op - ContinuousLinearMap.id ℝ C01

private theorem L_odd_op_apply (f : C01) (r : Icc (0 : ℝ) 1) :
    L_odd_op f r = (1 / 2 : ℝ) * revInt01 f r - (1 - (r : ℝ) / 2) * f r := by
  simp only [L_odd_op, sub_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousMap.sub_apply, P_op_apply]
  ring

private def f₀ : C01 :=
  ⟨fun r ↦ (r : ℝ) / 2, continuous_subtype_val.div_const 2⟩

private theorem f₀_apply (r : Icc (0 : ℝ) 1) : f₀ r = (r : ℝ) / 2 := rfl

private theorem norm_f₀_le : ‖f₀‖ ≤ 1 / 2 := by
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro r
  rw [f₀_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith [r.2.1])]
  linarith [r.2.2]

private def φ_core (t : ℝ) : C01 :=
  NormedSpace.exp (t • L_odd_op) f₀

private theorem φ_core_zero : φ_core 0 = f₀ := by
  simp [φ_core]

private theorem hasDerivAt_φ_core (t : ℝ) :
    HasDerivAt φ_core (L_odd_op (φ_core t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L_odd_op))
      (L_odd_op * NormedSpace.exp (t • L_odd_op)) t :=
    hasDerivAt_exp_smul_const' L_odd_op t
  have heval : ContinuousLinearMap.apply ℝ C01 f₀ (L_odd_op * NormedSpace.exp (t • L_odd_op)) =
      L_odd_op (φ_core t) := rfl
  rw [← heval]
  exact (ContinuousLinearMap.apply ℝ C01 f₀).hasFDerivAt.comp_hasDerivAt t hexp

private theorem continuous_φ_core : Continuous φ_core :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_φ_core t).continuousAt

private theorem P_op_nonneg {f : C01} (hf : ∀ r, 0 ≤ f r) (r : Icc (0 : ℝ) 1) :
    0 ≤ P_op f r := by
  rw [P_op_apply, revInt01]
  have hint : 0 ≤ ∫ z in (1 - (r : ℝ))..1, ext01 f z := by
    refine intervalIntegral.integral_nonneg (by linarith [r.2.1]) fun z _ ↦ ?_
    exact hf _
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∫ z in (1 - (r : ℝ))..1, ext01 f z :=
    mul_nonneg (by norm_num) hint
  have h2 : 0 ≤ ((r : ℝ) / 2) * f r := mul_nonneg (by linarith [r.2.1]) (hf r)
  exact add_nonneg h1 h2

private theorem P_op_pow_nonneg (n : ℕ) (f : C01) (hf : ∀ r, 0 ≤ f r) (r : Icc (0 : ℝ) 1) :
    0 ≤ ((P_op ^ n) f) r := by
  induction n generalizing f with
  | zero =>
      rw [pow_zero]
      exact hf r
  | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp]
      exact ih (P_op f) (P_op_nonneg hf)

private theorem φ_core_eq_exp_neg_smul_exp_P (t : ℝ) :
    φ_core t = Real.exp (-t) • NormedSpace.exp (t • P_op) f₀ := by
  let +nondep : NormedAlgebra ℚ (C01 →L[ℝ] C01) := .restrictScalars ℚ ℝ _
  have hsplit : t • L_odd_op = t • P_op + (-t) • (1 : C01 →L[ℝ] C01) := by
    change t • (P_op - 1) = _
    rw [smul_sub, sub_eq_add_neg, neg_smul]
  have hcomm : Commute (t • P_op) ((-t) • (1 : C01 →L[ℝ] C01)) :=
    ((Commute.one_right P_op).smul_left t).smul_right (-t)
  rw [φ_core, hsplit, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp,
    NormedSpace.exp_real_smul_one]
  change NormedSpace.exp (t • P_op) (Real.exp (-t) • f₀) = _
  exact map_smul (NormedSpace.exp (t • P_op)) (Real.exp (-t)) f₀

private def evalAtCLM (r : Icc (0 : ℝ) 1) : (C01 →L[ℝ] C01) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (A f₀) r
      map_add' := fun A B ↦ rfl
      map_smul' := fun c A ↦ rfl }
    ‖f₀‖ fun A ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc
        |(A f₀) r| ≤ ‖A f₀‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (A f₀) r
        _ ≤ ‖A‖ * ‖f₀‖ := A.le_opNorm f₀
        _ = ‖f₀‖ * ‖A‖ := mul_comm _ _

private theorem φ_core_nonneg {t : ℝ} (ht : 0 ≤ t) (r : Icc (0 : ℝ) 1) :
    0 ≤ φ_core t r := by
  let +nondep : NormedAlgebra ℚ (C01 →L[ℝ] C01) := .restrictScalars ℚ ℝ _
  rw [φ_core_eq_exp_neg_smul_exp_P, ContinuousMap.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos (-t)).le ?_
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • P_op) ^ n)
      (NormedSpace.exp (t • P_op)) := by
    have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • P_op)
    simpa [NormedSpace.expSeries_apply_eq] using hs
  have hmap := hsum.map (evalAtCLM r) (evalAtCLM r).continuous
  refine HasSum.nonneg (fun n ↦ ?_) hmap
  simp only [Function.comp_apply, evalAtCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_pow]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine mul_nonneg (pow_nonneg ht n) ?_
  exact P_op_pow_nonneg n f₀ (fun s ↦ by rw [f₀_apply]; linarith [s.2.1]) r

private theorem norm_φ_core_le {t : ℝ} (ht : 0 ≤ t) : ‖φ_core t‖ ≤ 1 / 2 := by
  rw [φ_core_eq_exp_neg_smul_exp_P, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos (-t)).le]
  have hone : ‖(1 : C01 →L[ℝ] C01)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hexp : ‖NormedSpace.exp (t • P_op)‖ ≤ Real.exp t := by
    refine (TauCeti.norm_exp_smul_le hone P_op t).trans ?_
    rw [Real.exp_le_exp, Real.norm_eq_abs, abs_of_nonneg ht]
    nlinarith [norm_P_op_le_one]
  calc
    Real.exp (-t) * ‖NormedSpace.exp (t • P_op) f₀‖
        ≤ Real.exp (-t) * (‖NormedSpace.exp (t • P_op)‖ * ‖f₀‖) := by
            gcongr
            exact (NormedSpace.exp (t • P_op)).le_opNorm f₀
    _ ≤ Real.exp (-t) * (Real.exp t * (1 / 2)) := by
            gcongr
            exact norm_f₀_le
    _ = (Real.exp (-t) * Real.exp t) * (1 / 2) := by ring
    _ = 1 / 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private theorem φ_core_le_half {t : ℝ} (ht : 0 ≤ t) (r : Icc (0 : ℝ) 1) :
    φ_core t r ≤ 1 / 2 := by
  calc
    φ_core t r ≤ |φ_core t r| := le_abs_self _
    _ ≤ ‖φ_core t‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (φ_core t) r
    _ ≤ 1 / 2 := norm_φ_core_le ht

private theorem φ_core_apply_zero (t : ℝ) :
    φ_core t ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  let r₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let ev₀ : C01 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f r₀
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by
        simpa [one_mul, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f r₀
  have hy : ∀ s : ℝ, HasDerivAt (fun τ ↦ φ_core τ r₀) (-φ_core s r₀) s := fun s ↦ by
    have h1 := ev₀.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_φ_core s)
    have heq : ev₀ (L_odd_op (φ_core s)) = -φ_core s r₀ := by
      change L_odd_op (φ_core s) r₀ = -φ_core s r₀
      rw [L_odd_op_apply]
      simp [r₀, revInt01]
    exact h1.congr_deriv heq
  have hw : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp τ * φ_core τ r₀) 0 s := fun s ↦ by
    have hmul := (Real.hasDerivAt_exp s).mul (hy s)
    have hz : Real.exp s * φ_core s r₀ + Real.exp s * (-φ_core s r₀) = 0 := by ring
    exact hmul.congr_deriv hz
  have hconst : Real.exp t * φ_core t r₀ = Real.exp 0 * φ_core 0 r₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0
  have h0 : φ_core 0 r₀ = 0 := by simp [φ_core_zero, f₀_apply, r₀]
  rw [h0, mul_zero] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_pos t).ne'

private theorem φ_core_duhamel (r : Icc (0 : ℝ) 1) (t : ℝ) :
    φ_core t r =
      Real.exp (-(1 - (r : ℝ) / 2) * t) * ((r : ℝ) / 2) +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          Real.exp (-(1 - (r : ℝ) / 2) * (t - s)) * revInt01 (φ_core s) r := by
  let lam : ℝ := 1 - (r : ℝ) / 2
  let evr : C01 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f r
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by
        simpa [one_mul, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f r
  have hy : ∀ s : ℝ, HasDerivAt (fun τ ↦ φ_core τ r)
      ((1 / 2 : ℝ) * revInt01 (φ_core s) r - lam * φ_core s r) s := fun s ↦ by
    have h1 := evr.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_φ_core s)
    have heq :
        evr (L_odd_op (φ_core s)) =
          (1 / 2 : ℝ) * revInt01 (φ_core s) r - lam * φ_core s r :=
      L_odd_op_apply (φ_core s) r
    exact h1.congr_deriv heq
  let g : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * ((1 / 2 : ℝ) * revInt01 (φ_core s) r)
  have hw : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (lam * τ) * φ_core τ r) (g s) s := fun s ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (lam * τ)) (Real.exp (lam * s) * lam) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ lam * τ) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      exact hlin.exp
    have hmul := hexp.mul (hy s)
    have hsimp :
        Real.exp (lam * s) * lam * φ_core s r +
          Real.exp (lam * s) * ((1 / 2 : ℝ) * revInt01 (φ_core s) r - lam * φ_core s r) =
            g s := by
      dsimp [g]
      ring
    exact hmul.congr_deriv hsimp
  have hg_cont : Continuous g := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    refine continuous_const.mul ?_
    exact (revInt01CLM r).continuous.comp continuous_φ_core
  have hftc : (∫ s in (0 : ℝ)..t, g s) =
      Real.exp (lam * t) * φ_core t r - Real.exp (lam * 0) * φ_core 0 r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw s)
      (hg_cont.intervalIntegrable 0 t)
  have h0 : φ_core 0 r = (r : ℝ) / 2 := by simp [φ_core_zero, f₀_apply]
  rw [mul_zero, Real.exp_zero, one_mul, h0] at hftc
  have hsub : Real.exp (lam * t) * φ_core t r = (r : ℝ) / 2 + ∫ s in (0 : ℝ)..t, g s := by
    linarith [hftc]
  have hmul_exp :
      Real.exp (-(lam * t)) * (Real.exp (lam * t) * φ_core t r) =
        Real.exp (-(lam * t)) * ((r : ℝ) / 2 + ∫ s in (0 : ℝ)..t, g s) := by
    rw [hsub]
  have hlhs : Real.exp (-(lam * t)) * (Real.exp (lam * t) * φ_core t r) = φ_core t r := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hlhs] at hmul_exp
  rw [hmul_exp, mul_add, ← intervalIntegral.integral_const_mul]
  have hint_eq :
      (∫ s in (0 : ℝ)..t, Real.exp (-(lam * t)) * g s) =
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
          Real.exp (-lam * (t - s)) * revInt01 (φ_core s) r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [g]
    have hexp_eq : Real.exp (-(lam * t)) * Real.exp (lam * s) = Real.exp (-lam * (t - s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-(lam * t)) * (Real.exp (lam * s) * ((1 / 2 : ℝ) * revInt01 (φ_core s) r))
          = (1 / 2 : ℝ) * ((Real.exp (-(lam * t)) * Real.exp (lam * s)) *
              revInt01 (φ_core s) r) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-lam * (t - s)) * revInt01 (φ_core s) r) := by
          rw [hexp_eq]
  rw [hint_eq]
  simp only [lam, neg_mul]

private def φ_ext (r t : ℝ) : ℝ :=
  Real.exp (-(1 - r / 2) * t) * (r / 2) +
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
      Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r

private def φ_ext_deriv (r t : ℝ) : ℝ :=
  (t * r / 4 + 1 / 2) * Real.exp (-(1 - r / 2) * t) +
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
      (((t - s) / 2) * Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r +
        Real.exp (-(1 - r / 2) * (t - s)) * ext01 (φ_core s) (1 - r))

private theorem φ_ext_eq_φ_core {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    φ_ext r t = φ_core t ⟨r, hr⟩ :=
  (φ_core_duhamel ⟨r, hr⟩ t).symm

private theorem hasDerivAt_revInt01 (f : C01) (r : ℝ) :
    HasDerivAt (revInt01 f) (ext01 f (1 - r)) r := by
  have hint : IntervalIntegrable (ext01 f) volume (1 - r) 1 :=
    (continuous_ext01 f).intervalIntegrable _ _
  have hmeas : StronglyMeasurableAtFilter (ext01 f) (𝓝 (1 - r)) volume :=
    (continuous_ext01 f).stronglyMeasurableAtFilter volume _
  have ha : ContinuousAt (ext01 f) (1 - r) := (continuous_ext01 f).continuousAt
  have hleft := intervalIntegral.integral_hasDerivAt_left hint hmeas ha
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
    have h0 := (hasDerivAt_id' r).neg.const_add (1 : ℝ)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [sub_eq_add_neg])
  have hcomp := hleft.comp r hlin
  exact hcomp.congr_deriv (by ring)

private theorem hasDerivAt_φ_ext (r₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun r ↦ φ_ext r t) (φ_ext_deriv r₀ t) r₀ := by
  have hterm1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 - r / 2) * t) * (r / 2))
      ((t * r₀ / 4 + 1 / 2) * Real.exp (-(1 - r₀ / 2) * t)) r₀ := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 - r / 2) * t))
        (Real.exp (-(1 - r₀ / 2) * t) * (t / 2)) r₀ := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -(1 - r / 2) * t) (t / 2) r₀ := by
        have h0 := (((hasDerivAt_id' r₀).div_const 2).sub_const 1).mul_const t
        exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by ring)).congr_deriv
          (by ring)
      exact hlin.exp
    have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) r₀ := by
      simpa using (hasDerivAt_id' r₀).div_const 2
    exact (hexp.mul hhalf).congr_deriv (by ring)
  let H : ℝ → ℝ → ℝ := fun r s ↦
    Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r
  let H' : ℝ → ℝ → ℝ := fun r s ↦
    ((t - s) / 2) * Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r +
      Real.exp (-(1 - r / 2) * (t - s)) * ext01 (φ_core s) (1 - r)
  have hH_deriv : ∀ s r : ℝ, HasDerivAt (fun x ↦ H x s) (H' r s) r := fun s r ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 - x / 2) * (t - s)))
        (Real.exp (-(1 - r / 2) * (t - s)) * ((t - s) / 2)) r := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(1 - x / 2) * (t - s)) ((t - s) / 2) r := by
        have h0 := (((hasDerivAt_id' r).div_const 2).sub_const 1).mul_const (t - s)
        exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)).congr_deriv
          (by ring)
      exact hlin.exp
    have hint := hasDerivAt_revInt01 (φ_core s) r
    exact (hexp.mul hint).congr_deriv (by dsimp [H, H']; ring)
  have hH_cont : ∀ r : ℝ, Continuous (H r) := fun r ↦ by
    refine (Real.continuous_exp.comp ?_).mul ((revInt01CLM r).continuous.comp continuous_φ_core)
    exact continuous_const.mul (continuous_const.sub continuous_id)
  have hH'_cont : Continuous (H' r₀) := by
    have hp : Continuous (fun s : ℝ ↦ ext01 (φ_core s) (1 - r₀)) := by
      let p₀ : Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one (1 - r₀)
      change Continuous (fun s : ℝ ↦ (φ_core s) p₀)
      exact (ContinuousMap.evalCLM ℝ p₀).continuous.comp continuous_φ_core
    have h1 : Continuous (fun s : ℝ ↦
        ((t - s) / 2) * Real.exp (-(1 - r₀ / 2) * (t - s)) * revInt01 (φ_core s) r₀) :=
      (((continuous_const.sub continuous_id).div_const 2).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id)))).mul
        ((revInt01CLM r₀).continuous.comp continuous_φ_core)
    have h2 : Continuous (fun s : ℝ ↦
        Real.exp (-(1 - r₀ / 2) * (t - s)) * ext01 (φ_core s) (1 - r₀)) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).mul hp
    exact h1.add h2
  let E₀ : ℝ := Real.exp ((1 + (|r₀| + 1) / 2) * t)
  let C : ℝ := (t / 2) * E₀ * ((|r₀| + 1) * (1 / 2)) + E₀ * (1 / 2)
  have hbound : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), ∀ r ∈ Metric.ball r₀ 1, ‖H' r s‖ ≤ C := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs r hr ↦ ?_
    have hs0 : 0 ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have hφnorm : ‖φ_core s‖ ≤ 1 / 2 := norm_φ_core_le hs0
    have hrabs : |r| ≤ |r₀| + 1 := by
      have hball : |r - r₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
      calc
        |r| = |(r - r₀) + r₀| := by ring_nf
        _ ≤ |r - r₀| + |r₀| := abs_add_le _ _
        _ ≤ 1 + |r₀| := by linarith
        _ = |r₀| + 1 := add_comm _ _
    have hexp_le : Real.exp (-(1 - r / 2) * (t - s)) ≤ E₀ := by
      rw [Real.exp_le_exp]
      have h1r : |1 - r / 2| ≤ 1 + (|r₀| + 1) / 2 := by
        calc
          |1 - r / 2| ≤ |(1 : ℝ)| + |r / 2| := abs_sub _ _
          _ = 1 + |r| / 2 := by rw [abs_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 1 + (|r₀| + 1) / 2 := by gcongr
      have hts_abs : |t - s| ≤ t := by
        rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith
      calc
        -(1 - r / 2) * (t - s) ≤ |-(1 - r / 2) * (t - s)| := le_abs_self _
        _ = |1 - r / 2| * |t - s| := by rw [abs_mul, abs_neg]
        _ ≤ (1 + (|r₀| + 1) / 2) * t := mul_le_mul h1r hts_abs (abs_nonneg _) (by positivity)
    have hexp_nonneg : 0 ≤ Real.exp (-(1 - r / 2) * (t - s)) := (Real.exp_pos _).le
    have hrev_le : |revInt01 (φ_core s) r| ≤ (|r₀| + 1) * (1 / 2) := by
      have h1 : |revInt01 (φ_core s) r| ≤ |r| * ‖φ_core s‖ := by
        simpa [revInt01CLM_apply, Real.norm_eq_abs] using
          ((revInt01CLM r).le_opNorm (φ_core s)).trans
            (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _) (norm_nonneg _))
      exact h1.trans (mul_le_mul hrabs hφnorm (norm_nonneg _) (by positivity))
    have hext_le : |ext01 (φ_core s) (1 - r)| ≤ 1 / 2 :=
      (norm_ext01_le (φ_core s) (1 - r)).trans hφnorm
    have hts : |(t - s) / 2| ≤ t / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [Real.norm_eq_abs]
    dsimp [H']
    calc
      |((t - s) / 2) * Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r +
          Real.exp (-(1 - r / 2) * (t - s)) * ext01 (φ_core s) (1 - r)|
          ≤ |((t - s) / 2) * Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r| +
              |Real.exp (-(1 - r / 2) * (t - s)) * ext01 (φ_core s) (1 - r)| := abs_add_le _ _
      _ = |(t - s) / 2| * Real.exp (-(1 - r / 2) * (t - s)) * |revInt01 (φ_core s) r| +
            Real.exp (-(1 - r / 2) * (t - s)) * |ext01 (φ_core s) (1 - r)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hexp_nonneg]
      _ ≤ (t / 2) * E₀ * ((|r₀| + 1) * (1 / 2)) + E₀ * (1 / 2) := by
          gcongr
  have hint_diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Filter.Eventually.of_forall fun r ↦ (hH_cont r).aestronglyMeasurable)
    ((hH_cont r₀).integrableOn_Ioc)
    (hH'_cont.aestronglyMeasurable)
    hbound
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ r _ ↦ hH_deriv s r)
  have heq_fun : (fun r ↦ ∫ s in Ioc 0 t, H r s) = fun r ↦ ∫ s in (0 : ℝ)..t, H r s :=
    funext fun r ↦ (intervalIntegral.integral_of_le ht).symm
  have heq_val : (∫ s in Ioc 0 t, H' r₀ s) = ∫ s in (0 : ℝ)..t, H' r₀ s :=
    (intervalIntegral.integral_of_le ht).symm
  have hdiff_i := hint_diff.2
  rw [heq_fun, heq_val] at hdiff_i
  have hterm2 := hdiff_i.const_mul (1 / 2 : ℝ)
  exact (hterm1.add hterm2).congr_deriv rfl

private theorem φ_ext_deriv_pos {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    0 < φ_ext_deriv r t := by
  have h1 : 0 ≤ (t * r / 4) * Real.exp (-(1 - r / 2) * t) :=
    mul_nonneg (div_nonneg (mul_nonneg ht hr.1) (by norm_num)) (Real.exp_pos _).le
  have h2 : 0 < (1 / 2 : ℝ) * Real.exp (-(1 - r / 2) * t) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t,
      (((t - s) / 2) * Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r +
        Real.exp (-(1 - r / 2) * (t - s)) * ext01 (φ_core s) (1 - r)) := by
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hst : s ≤ t := hs.2
    have hrev : 0 ≤ revInt01 (φ_core s) r := by
      refine intervalIntegral.integral_nonneg (by linarith [hr.1]) fun z _ ↦ ?_
      exact φ_core_nonneg hs0 _
    have hext : 0 ≤ ext01 (φ_core s) (1 - r) := φ_core_nonneg hs0 _
    refine add_nonneg ?_ (mul_nonneg (Real.exp_pos _).le hext)
    exact mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hrev
  have h3 : 0 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t,
      (((t - s) / 2) * Real.exp (-(1 - r / 2) * (t - s)) * revInt01 (φ_core s) r +
        Real.exp (-(1 - r / 2) * (t - s)) * ext01 (φ_core s) (1 - r)) :=
    mul_nonneg (by norm_num) hint
  dsimp [φ_ext_deriv]
  linarith

private def a_val (t : ℝ) : ℝ := φ_core t ⟨1, zero_le_one, le_rfl⟩

private def b_val (t : ℝ) : ℝ := φ_ext_deriv 1 t

private theorem continuous_a_val : Continuous a_val :=
  (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)).continuous.comp
    continuous_φ_core

private theorem continuous_b_val : Continuous b_val := by
  let K : ℝ → ℝ := fun s ↦ revInt01 (φ_core s) 1
  let J : ℝ → ℝ := fun s ↦ ext01 (φ_core s) 0
  have hK : Continuous K := (revInt01CLM 1).continuous.comp continuous_φ_core
  have hJ : Continuous J :=
    (ContinuousMap.evalCLM ℝ (Set.projIcc 0 1 zero_le_one 0)).continuous.comp continuous_φ_core
  let g₁ : ℝ → ℝ := fun s ↦ Real.exp (s / 2) * K s
  let g₂ : ℝ → ℝ := fun s ↦ Real.exp (s / 2) * J s - (s / 2) * Real.exp (s / 2) * K s
  have hg₁ : Continuous g₁ :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).mul hK
  have hg₂ : Continuous g₂ :=
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).mul hJ).sub
      (((continuous_id.div_const 2).mul
        (Real.continuous_exp.comp (continuous_id.div_const 2))).mul hK)
  have hprim₁ : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g₁ s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg₁.intervalIntegrable a b) 0
  have hprim₂ : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g₂ s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg₂.intervalIntegrable a b) 0
  have hfun : b_val = fun t : ℝ ↦
      (t * 1 / 4 + 1 / 2) * Real.exp (-(1 - 1 / 2) * t) +
        (1 / 2 : ℝ) * (((t / 2) * Real.exp (-t / 2)) * (∫ s in (0 : ℝ)..t, g₁ s) +
          Real.exp (-t / 2) * (∫ s in (0 : ℝ)..t, g₂ s)) := by
    ext t
    dsimp [b_val, φ_ext_deriv]
    congr 2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        ((hg₁.intervalIntegrable 0 t).const_mul _)
        ((hg₂.intervalIntegrable 0 t).const_mul _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-(1 - (1 : ℝ) / 2) * (t - s)) =
        Real.exp (-t / 2) * Real.exp (s / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [sub_self]
    rw [hexp]
    dsimp [K, J, g₁, g₂]
    ring
  rw [hfun]
  refine (((continuous_id.mul continuous_const).div_const 4).add continuous_const).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) |>.add ?_
  refine continuous_const.mul ?_
  refine (((continuous_id.div_const 2).mul
    (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).mul hprim₁).add ?_
  exact (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul hprim₂

private theorem a_val_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a_val t :=
  φ_core_nonneg ht _

private theorem a_val_le_half {t : ℝ} (ht : 0 ≤ t) : a_val t ≤ 1 / 2 :=
  φ_core_le_half ht _

private theorem one_sub_a_val_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 - a_val t := by
  linarith [a_val_le_half ht]

private theorem b_val_pos {t : ℝ} (ht : 0 ≤ t) : 0 < b_val t :=
  φ_ext_deriv_pos ⟨zero_le_one, le_rfl⟩ ht

private def φ_right (r t : ℝ) : ℝ :=
  1 - (1 - a_val t) * Real.exp (-(b_val t / (1 - a_val t)) * (r - 1))

private def φ₁ (r t : ℝ) : ℝ :=
  if r ≤ 1 then φ_ext r t else φ_right r t

private def φ₁_deriv (r t : ℝ) : ℝ :=
  if r ≤ 1 then φ_ext_deriv r t
  else b_val t * Real.exp (-(b_val t / (1 - a_val t)) * (r - 1))

private theorem φ_right_one (t : ℝ) : φ_right 1 t = a_val t := by
  simp [φ_right]

private theorem φ_ext_one (t : ℝ) : φ_ext 1 t = a_val t :=
  φ_ext_eq_φ_core ⟨zero_le_one, le_rfl⟩ t

private theorem φ₁_eq_φ_core {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    φ₁ r t = φ_core t ⟨r, hr⟩ := by
  rw [φ₁, ite_eq_left_iff.mpr fun hnot ↦ (hnot hr.2).elim]
  exact φ_ext_eq_φ_core hr t

private theorem φ₁_zero (t : ℝ) : φ₁ 0 t = 0 := by
  rw [φ₁_eq_φ_core ⟨le_rfl, zero_le_one⟩ t]
  exact φ_core_apply_zero t

private theorem φ₁_nonneg {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ φ₁ r t := by
  by_cases h1 : r ≤ 1
  · rw [φ₁_eq_φ_core ⟨hr, h1⟩ t]
    exact φ_core_nonneg ht _
  · rw [φ₁, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    dsimp [φ_right]
    have ha : 0 < 1 - a_val t := one_sub_a_val_pos ht
    have hb : 0 < b_val t := b_val_pos ht
    have hexp_le : Real.exp (-(b_val t / (1 - a_val t)) * (r - 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ b_val t / (1 - a_val t) := div_nonneg hb.le ha.le
      nlinarith
    have hmul : (1 - a_val t) * Real.exp (-(b_val t / (1 - a_val t)) * (r - 1)) ≤ 1 - a_val t :=
      mul_le_of_le_one_right ha.le hexp_le
    linarith [a_val_nonneg ht]

private theorem hasDerivAt_φ_right (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ φ_right s t)
      (b_val t * Real.exp (-(b_val t / (1 - a_val t)) * (r - 1))) r := by
  have hne : 1 - a_val t ≠ 0 := (one_sub_a_val_pos ht).ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ -(b_val t / (1 - a_val t)) * (s - 1))
      (-(b_val t / (1 - a_val t))) r := by
    simpa using ((hasDerivAt_id r).sub_const (1 : ℝ)).const_mul (-(b_val t / (1 - a_val t)))
  have hexp := hlin.exp
  have hmul := (hasDerivAt_const r (1 : ℝ)).sub (hexp.const_mul (1 - a_val t))
  refine hmul.congr_deriv ?_
  field_simp
  ring

private theorem hasDerivAt_φ₁ (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ φ₁ s t) (φ₁_deriv r t) r := by
  rcases lt_trichotomy r 1 with hr | rfl | hr
  · have hderiv : HasDerivAt (fun s ↦ φ_ext s t) (φ_ext_deriv r t) r := hasDerivAt_φ_ext r ht
    have hmem : Iio (1 : ℝ) ∈ 𝓝 r := Iio_mem_nhds hr
    have heq : ∀ s ∈ Iio (1 : ℝ), φ₁ s t = φ_ext s t := fun s hs ↦ by
      rw [φ₁, ite_eq_left_iff.mpr fun hnot ↦ (hnot hs.le).elim]
    have hval : φ₁_deriv r t = φ_ext_deriv r t := by
      rw [φ₁_deriv, ite_eq_left_iff.mpr fun hnot ↦ (hnot hr.le).elim]
    rw [hval]
    exact hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem hmem heq)
  · have hleft : HasDerivWithinAt (fun s ↦ φ₁ s t) (b_val t) (Iic 1) 1 := by
      refine (hasDerivAt_φ_ext 1 ht).hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rw [φ₁, ite_eq_left_iff.mpr fun hnot ↦ (hnot (show s ≤ 1 from hs)).elim]
      · rw [φ₁, ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim]
    have hright : HasDerivWithinAt (fun s ↦ φ₁ s t) (b_val t) (Ici 1) 1 := by
      have hbase := hasDerivAt_φ_right 1 ht
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hbase
      refine hbase.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
      · rcases eq_or_lt_of_le hs with rfl | hgt
        · rw [φ₁, ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim, φ_ext_one, φ_right_one]
        · rw [φ₁, ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hgt hle).elim]
      · rw [φ₁, ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim, φ_ext_one, φ_right_one]
    have hunion := hright.union hleft
    rw [Ici_union_Iic] at hunion
    have hval : φ₁_deriv 1 t = b_val t := by
      rw [φ₁_deriv, ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim]
      rfl
    rw [hval]
    exact hasDerivWithinAt_univ.mp hunion
  · have hderiv := hasDerivAt_φ_right r ht
    have hmem : Ioi (1 : ℝ) ∈ 𝓝 r := Ioi_mem_nhds hr
    have heq : ∀ s ∈ Ioi (1 : ℝ), φ₁ s t = φ_right s t := fun s hs ↦ by
      rw [φ₁, ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hs hle).elim]
    have hval : φ₁_deriv r t = b_val t * Real.exp (-(b_val t / (1 - a_val t)) * (r - 1)) := by
      rw [φ₁_deriv, ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hr hle).elim]
    rw [hval]
    exact hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem hmem heq)

private theorem φ₁_deriv_pos {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 < φ₁_deriv r t := by
  by_cases h1 : r ≤ 1
  · rw [φ₁_deriv, ite_eq_left_iff.mpr fun hnot ↦ (hnot h1).elim]
    exact φ_ext_deriv_pos ⟨hr, h1⟩ ht
  · rw [φ₁_deriv, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    exact mul_pos (b_val_pos ht) (Real.exp_pos _)

private theorem continuousOn_φ₁ :
    ContinuousOn (Function.uncurry φ₁) (Ici 0 ×ˢ Ici 0) := by
  have hcov : Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) = (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∪ (Ici (1 : ℝ) ×ˢ Ici 0) := by
    ext ⟨r, t⟩
    simp only [mem_prod, mem_Ici, mem_Icc, mem_union]
    constructor
    · rintro ⟨hr, ht⟩
      rcases le_total r 1 with h1 | h1
      · exact Or.inl ⟨⟨hr, h1⟩, ht⟩
      · exact Or.inr ⟨h1, ht⟩
    · rintro (⟨⟨hr, _⟩, ht⟩ | ⟨h1, ht⟩)
      · exact ⟨hr, ht⟩
      · exact ⟨by linarith, ht⟩
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.prod isClosed_Ici) (isClosed_Ici.prod isClosed_Ici)
  · have hpair : Continuous (fun p : ℝ × ℝ ↦
        (φ_core p.2, Set.projIcc (0 : ℝ) 1 zero_le_one p.1)) :=
      (continuous_φ_core.comp continuous_snd).prodMk
        ((continuous_projIcc (a := (0 : ℝ)) (b := 1)).comp continuous_fst)
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        φ_core p.2 (Set.projIcc (0 : ℝ) 1 zero_le_one p.1)) :=
      continuous_eval.comp hpair
    refine hcont.continuousOn.congr fun p hp ↦ ?_
    dsimp only
    rw [Function.uncurry_apply_pair, φ₁_eq_φ_core (mem_prod.mp hp).1 p.2,
      Set.projIcc_of_mem zero_le_one (mem_prod.mp hp).1]
  · have hright : ContinuousOn (fun p : ℝ × ℝ ↦ φ_right p.1 p.2) (Ici 1 ×ˢ Ici 0) := by
      refine continuousOn_const.sub ?_
      refine (continuous_const.sub (continuous_a_val.comp continuous_snd)).continuousOn.mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      refine (ContinuousOn.neg ?_).mul (continuous_fst.sub continuous_const).continuousOn
      refine ContinuousOn.div (continuous_b_val.comp continuous_snd).continuousOn
        (continuous_const.sub (continuous_a_val.comp continuous_snd)).continuousOn ?_
      intro p hp
      exact (one_sub_a_val_pos hp.2).ne'
    refine hright.congr fun p hp ↦ ?_
    dsimp only
    rw [Function.uncurry_apply_pair]
    rcases eq_or_lt_of_le hp.1 with h1 | h1
    · rw [φ₁, ← h1, ite_eq_left_iff.mpr fun hnot ↦ (hnot le_rfl).elim, φ_ext_one, φ_right_one]
    · rw [φ₁, ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr h1 hle).elim]

private theorem tendsto_φ₁_atTop {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r ↦ φ₁ r t) atTop (𝓝 1) := by
  have hev : ∀ᶠ r in atTop, φ₁ r t = φ_right r t := by
    refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
    rw [φ₁, ite_eq_right_iff.mpr fun hle ↦ by linarith]
  have hlim : Tendsto (fun r ↦ φ_right r t) atTop (𝓝 1) := by
    let α : ℝ := b_val t / (1 - a_val t)
    have hα : 0 < α := div_pos (b_val_pos ht) (one_sub_a_val_pos ht)
    have hlin : Tendsto (fun r : ℝ ↦ -α * (r - 1)) atTop atBot := by
      refine Filter.tendsto_atBot.mpr fun B ↦
        Filter.eventually_atTop.mpr ⟨1 - B / α, fun r hr ↦ ?_⟩
      have hdiv : -B / α ≤ r - 1 := by
        rw [neg_div]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hα.le
      rw [mul_div_cancel₀ _ hα.ne'] at hmul
      linarith
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-α * (r - 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hfull : Tendsto (fun r : ℝ ↦ 1 - (1 - a_val t) * Real.exp (-α * (r - 1))) atTop
        (𝓝 (1 - (1 - a_val t) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp)
    simpa [φ_right, α] using hfull
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private def u₁ (x t : ℝ) : ℝ :=
  oddExtension (fun r ↦ φ₁ r t) x

private theorem u₁_eq_oddExtension (x t : ℝ) :
    u₁ x t = oddExtension (fun r ↦ φ₁ r t) x := rfl

private theorem u₁_of_mem_I01 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    u₁ x t = φ_core t ⟨x, hx⟩ := by
  rw [u₁_eq_oddExtension, oddExtension_of_nonneg _ hx.1, φ₁_eq_φ_core hx t]

private theorem u₁_neg (x t : ℝ) : u₁ (-x) t = -u₁ x t :=
  oddExtension_neg (φ₁_zero t) x

private theorem abs_u₁_le_half {x : ℝ} (hx : x ∈ I₁) {t : ℝ} (ht : 0 ≤ t) :
    |u₁ x t| ≤ 1 / 2 := by
  rcases le_total 0 x with hx0 | hx0
  · rw [u₁_of_mem_I01 ⟨hx0, hx.2⟩ t, abs_of_nonneg (φ_core_nonneg ht _)]
    exact φ_core_le_half ht _
  · have hneg : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    rw [← neg_neg x, u₁_neg, abs_neg, u₁_of_mem_I01 hneg t, abs_of_nonneg (φ_core_nonneg ht _)]
    exact φ_core_le_half ht _

private theorem continuousOn_u₁ :
    ContinuousOn (Function.uncurry u₁) (I₁ ×ˢ Ici 0) := by
  have hcov : I₁ ×ˢ Ici (0 : ℝ) = (Icc (0 : ℝ) 1 ×ˢ Ici 0) ∪ (Icc (-1 : ℝ) 0 ×ˢ Ici 0) := by
    ext ⟨x, t⟩
    simp only [I₁, mem_prod, mem_Icc, mem_Ici, mem_union]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ht⟩
      rcases le_total 0 x with h0 | h0
      · exact Or.inl ⟨⟨h0, hx2⟩, ht⟩
      · exact Or.inr ⟨⟨hx1, h0⟩, ht⟩
    · rintro (⟨⟨h0, hx2⟩, ht⟩ | ⟨⟨hx1, h0⟩, ht⟩)
      · exact ⟨⟨by linarith, hx2⟩, ht⟩
      · exact ⟨⟨hx1, by linarith⟩, ht⟩
  rw [hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_Icc.prod isClosed_Ici) (isClosed_Icc.prod isClosed_Ici)
  · have hsub : Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
      prod_mono Icc_subset_Ici_self Subset.rfl
    refine (continuousOn_φ₁.mono hsub).congr fun p hp ↦ ?_
    rw [Function.uncurry_apply_pair, u₁_eq_oddExtension, oddExtension_of_nonneg _ hp.1.1]
    rfl
  · have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (-p.1, p.2)) (Icc (-1 : ℝ) 0 ×ˢ Ici 0)
        (Ici (0 : ℝ) ×ˢ Ici 0) := fun p hp ↦ ⟨neg_nonneg.mpr hp.1.2, hp.2⟩
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ -Function.uncurry φ₁ (-p.1, p.2))
        (Icc (-1 : ℝ) 0 ×ˢ Ici 0) :=
      (continuousOn_φ₁.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn hmaps).neg
    refine hcont.congr fun p hp ↦ ?_
    dsimp only
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, u₁_eq_oddExtension]
    rcases eq_or_lt_of_le hp.1.2 with hp0 | hlt
    · rw [hp0, neg_zero, oddExtension_zero, φ₁_zero, neg_zero]
    · rw [oddExtension_of_neg _ hlt]

private theorem nonlocalOp_I₁_neg {g : ℝ → ℝ} (hg_odd : ∀ z, g (-z) = -g z) (x : ℝ) :
    nonlocalOp I₁ ρ₁ g (-x) = -nonlocalOp I₁ ρ₁ g x := by
  rw [nonlocalOp_def, nonlocalOp_def, I₁,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_neg]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun z ↦ ρ₁ (z - (-x)) * (g z - g (-x))) (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  have hρ : ρ₁ (-z - -x) = ρ₁ (z - x) := by
    have hsub : -z - -x = -(z - x) := by ring
    rw [hsub]
    exact ρ₁_radial.neg (z - x)
  rw [hρ, hg_odd z, hg_odd x]
  ring

private theorem nonlocalOp_I₁_of_nonneg {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_odd : ∀ z, g (-z) = -g z) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    nonlocalOp I₁ ρ₁ g x =
      (1 / 2 : ℝ) * (∫ z in (1 - x)..1, g z) - (1 - x / 2) * g x := by
  rw [nonlocalOp_def, I₁]
  have hind : ∀ z : ℝ, ρ₁ (z - x) * (g z - g x) =
      (Icc (x - 1) (x + 1)).indicator (fun w ↦ (1 / 2 : ℝ) * (g w - g x)) z := fun z ↦ by
    simp only [ρ₁, indicator, mem_Icc]
    have habs : |z - x| ≤ 1 ↔ x - 1 ≤ z ∧ z ≤ x + 1 := by
      rw [abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (habs.mp h1)).elim
    · exact (h1 (habs.mpr h2)).elim
    · ring
  simp_rw [hind]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have hinter : Icc (-1 : ℝ) 1 ∩ Icc (x - 1) (x + 1) = Icc (x - 1) 1 := by
    ext z
    simp only [mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨⟨_, hz1⟩, ⟨hzx, _⟩⟩
      exact ⟨hzx, hz1⟩
    · rintro ⟨hzx, hz1⟩
      exact ⟨⟨by linarith [hx.1], hz1⟩, ⟨hzx, by linarith [hx.1]⟩⟩
  rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hx.1, hx.2] : x - 1 ≤ 1)]
  have hint_g : IntervalIntegrable g volume (x - 1) 1 := hg_cont.intervalIntegrable _ _
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ g x) volume (x - 1) 1 :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_g hint_c,
    intervalIntegral.integral_const, smul_eq_mul]
  have hodd_sym : (∫ z in (x - 1)..(1 - x), g z) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg g (a := x - 1) (b := 1 - x)
    have h1 : -(1 - x) = x - 1 := by ring
    have h2 : -(x - 1) = 1 - x := by ring
    rw [h1, h2] at hcomp
    have hcongr : (∫ z in (x - 1)..(1 - x), g (-z)) = -∫ z in (x - 1)..(1 - x), g z := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun z _ ↦ hg_odd z
    linarith
  have hsplit : (∫ z in (x - 1)..1, g z) =
      (∫ z in (x - 1)..(1 - x), g z) + ∫ z in (1 - x)..1, g z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  rw [hsplit, hodd_sym, zero_add]
  ring

private theorem continuous_u₁_slice_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun z ↦ u₁ z t) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hcont : ContinuousAt (fun w ↦ -φ₁ (-w) t) z :=
      ((hasDerivAt_φ₁ (-z) ht).continuousAt.comp (continuous_neg.continuousAt)).neg
    refine hcont.congr ?_
    filter_upwards [Iio_mem_nhds hz] with w hw
    rw [u₁_eq_oddExtension, oddExtension_of_neg _ hw]
  · exact continuousAt_oddExtension
      (hasDerivAt_φ₁ 0 ht).continuousAt.continuousWithinAt (φ₁_zero t)
  · have hcont : ContinuousAt (fun w ↦ φ₁ w t) z := (hasDerivAt_φ₁ z ht).continuousAt
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hz] with w hw
    rw [u₁_eq_oddExtension, oddExtension_of_nonneg _ hw.le]

private theorem nonlocalOp_I₁_u₁_of_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z t) x = L_odd_op (φ_core t) ⟨x, hx⟩ := by
  rw [nonlocalOp_I₁_of_nonneg (continuous_u₁_slice_nonneg ht) (fun z ↦ u₁_neg z t) hx,
    L_odd_op_apply, u₁_of_mem_I01 hx t]
  congr 2
  rw [revInt01]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  have hz_mem : z ∈ Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by linarith [hx.1] : 1 - x ≤ 1)] at hz
    exact ⟨by linarith [hz.1, hx.2], hz.2⟩
  rw [u₁_of_mem_I01 hz_mem t, ext01_of_mem _ hz_mem]

private theorem u₁_hasDerivAt {x : ℝ} (hx : x ∈ I₁) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (u₁ x) (nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z t) x) t := by
  rcases le_total 0 x with hx0 | hx0
  · have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    let evx : C01 →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f ⟨x, hx01⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun f ↦ by
          simpa [one_mul, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx01⟩
    have h1 := evx.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_φ_core t)
    have hfun : (⇑evx ∘ φ_core) = u₁ x := by
      ext s
      exact (u₁_of_mem_I01 hx01 s).symm
    rw [hfun] at h1
    rw [nonlocalOp_I₁_u₁_of_nonneg hx01 ht]
    exact h1
  · have hnx01 : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    let evnx : C01 →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f ↦ f ⟨-x, hnx01⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun f ↦ by
          simpa [one_mul, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨-x, hnx01⟩
    have h1 := (evnx.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_φ_core t)).neg
    have hfun : (fun s ↦ -(evnx (φ_core s))) = u₁ x := by
      ext s
      have hneg := u₁_neg x s
      rw [u₁_of_mem_I01 hnx01 s] at hneg
      dsimp [evnx]
      linarith
    have hval : -evnx (L_odd_op (φ_core t)) = nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z t) x := by
      have hneg := nonlocalOp_I₁_neg (g := fun z ↦ u₁ z t) (fun z ↦ u₁_neg z t) x
      rw [nonlocalOp_I₁_u₁_of_nonneg hnx01 ht] at hneg
      dsimp [evnx]
      linarith
    rw [← hval]
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ congrFun hfun s |>.symm)

private theorem φ₁_zero_isModulus :
    IsModulusOfContinuity (fun r ↦ φ₁ r 0) I₁ (fun x ↦ u₁ x 0) := by
  rw [isModulusOfContinuity_iff]
  refine ⟨(hasDerivAt_φ₁ 0 le_rfl).continuousAt.continuousWithinAt, φ₁_zero 0,
    fun r hr ↦ φ₁_nonneg hr le_rfl, fun x hx y hy ↦ ?_⟩
  have hx' : x ∈ Icc (-1 : ℝ) 1 := hx
  have hy' : y ∈ Icc (-1 : ℝ) 1 := hy
  have hdist : |y - x| / 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have habs : |y - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx'.2, hy'.1], by linarith [hx'.1, hy'.2]⟩
    linarith
  rw [Real.norm_eq_abs, φ₁_eq_φ_core hdist 0, φ_core_zero, f₀_apply]
  have hu : ∀ z ∈ I₁, u₁ z 0 = z / 2 := fun z hz ↦ by
    rcases le_total 0 z with hz0 | hz0
    · rw [u₁_of_mem_I01 ⟨hz0, hz.2⟩ 0, φ_core_zero, f₀_apply]
    · have hnz : -z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hz.1]⟩
      rw [← neg_neg z, u₁_neg, u₁_of_mem_I01 hnz 0, φ_core_zero, f₀_apply]
      ring
  rw [hu y hy, hu x hx]
  have heq : |y / 2 - x / 2| = 2 * (|y - x| / 2 / 2) := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  exact heq.le

private theorem witness_hyp : Regional1DModulusHyp 2 ρ₁ u₁ φ₁ := by
  rw [regional1DModulusHyp_iff]
  have hI : Icc (-(2 : ℝ) / 2) (2 / 2) = I₁ := by
    rw [I₁]
    norm_num
  dsimp only
  rw [hI]
  refine ⟨by norm_num, ρ₁_radial, ρ₁_integrable, ρ₁_compactSupport, continuousOn_u₁,
    ⟨1 / 2, by norm_num, fun x hx t ht ↦ abs_u₁_le_half hx ht⟩,
    fun x hx t ht ↦ u₁_hasDerivAt hx ht.le,
    continuousOn_φ₁,
    fun t ht ↦ ⟨φ₁_zero t, ?_⟩,
    fun r hr t ht ↦ φ₁_nonneg hr ht,
    fun t ht ↦ ⟨fun r ↦ φ₁_deriv r t, fun r hr ↦
      ⟨(hasDerivAt_φ₁ r ht).hasDerivWithinAt, φ₁_deriv_pos hr ht⟩⟩,
    φ₁_zero_isModulus,
    fun t ht ↦ ⟨?_, ?_⟩,
    fun r hr t ht ↦ u₁_hasDerivAt hr ht.le⟩
  · have htend : Tendsto (fun r ↦ φ₁ r t) (𝓝 0) (𝓝 (φ₁ 0 t)) :=
      (hasDerivAt_φ₁ 0 ht).continuousAt.tendsto
    rw [φ₁_zero t] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  · refine (tendsto_φ₁_atTop ht).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
    exact (oddExtension_of_nonneg (fun s ↦ φ₁ s t) hr).symm
  · have hneg : Tendsto (fun r : ℝ ↦ -φ₁ (-r) t) atBot (𝓝 (-1)) :=
      ((tendsto_φ₁_atTop ht).comp tendsto_neg_atBot_atTop).neg
    refine hneg.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with r hr
    exact (oddExtension_of_neg (fun s ↦ φ₁ s t) hr).symm

/-- Non-vacuity witness showing that all standing and local hypotheses of `Regional1DModulusHyp`
are jointly satisfiable on a genuine non-constant 1D regional solution. -/
theorem regional_1d_hypotheses_nonempty :
    ∃ (D : ℝ) (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ), Regional1DModulusHyp D ρ u φ :=
  ⟨2, ρ₁, u₁, φ₁, witness_hyp⟩

private theorem integral_id_eq (a b : ℝ) :
    ∫ z in a..b, z = (b ^ 2 - a ^ 2) / 2 := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x ↦ by
    have hmul := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
    exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [Pi.mul_apply]
      ring)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (continuous_id.intervalIntegrable a b)
  linarith

private theorem L_odd_f₀_zero :
    L_odd_op f₀ ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  rw [L_odd_op_apply, f₀_apply, revInt01]
  simp

private theorem L_odd_f₀_one :
    L_odd_op f₀ ⟨1, zero_le_one, le_rfl⟩ = -1 / 8 := by
  rw [L_odd_op_apply, f₀_apply, revInt01]
  have hint : (∫ z in (1 - (1 : ℝ))..1, ext01 f₀ z) = ∫ z in (0 : ℝ)..1, z / 2 := by
    rw [sub_self]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hz
    rw [ext01_of_mem _ hz, f₀_apply]
  rw [hint, intervalIntegral.integral_div, integral_id_eq]
  norm_num

private theorem L_odd_f₀_half :
    L_odd_op f₀ ⟨1 / 2, by norm_num, by norm_num⟩ = -3 / 32 := by
  rw [L_odd_op_apply, f₀_apply, revInt01]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hint : (∫ z in (1 - (1 / 2 : ℝ))..1, ext01 f₀ z) = ∫ z in (1 / 2 : ℝ)..1, z / 2 := by
    rw [hsub]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hz
    have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    rw [ext01_of_mem _ hz01, f₀_apply]
  rw [hint, intervalIntegral.integral_div, integral_id_eq]
  norm_num

/-- Explicit refutation of the 1D regional modulus-of-continuity comparison statement: there
exist `D > 0`, radial non-negative non-increasing compactly supported integrable kernel `ρ`,
solution `u`, and modulus candidate `φ` satisfying every hypothesis of `Regional1DModulusHyp`,
yet failing `IsModulusOfContinuity` at some positive time `t > 0`. -/
theorem thm_1d_mod_cont_reg_disproof :
    ∃ (D : ℝ) (ρ : ℝ → ℝ) (u φ : ℝ → ℝ → ℝ),
      Regional1DModulusHyp D ρ u φ ∧
        ∃ t ≥ 0, ¬ IsModulusOfContinuity (fun r ↦ φ r t) (Icc (-D / 2) (D / 2))
          (fun x ↦ u x t) := by
  refine ⟨2, ρ₁, u₁, φ₁, witness_hyp, ?_⟩
  let g : ℝ → ℝ := fun t ↦ u₁ 0 t - u₁ (-1) t - 2 * φ₁ (1 / 2) t
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [u₁_of_mem_I01 ⟨le_rfl, zero_le_one⟩ 0,
      show (-1 : ℝ) = -1 from rfl, u₁_neg 1 0,
      u₁_of_mem_I01 ⟨zero_le_one, le_rfl⟩ 0,
      φ₁_eq_φ_core ⟨by norm_num, by norm_num⟩ 0, φ_core_zero, f₀_apply, f₀_apply, f₀_apply]
    norm_num
  have hderiv : HasDerivAt g (1 / 16 : ℝ) 0 := by
    have h0 : HasDerivAt (u₁ 0) (nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) 0) 0 :=
      u₁_hasDerivAt ⟨by norm_num, by norm_num⟩ le_rfl
    have hm1 : HasDerivAt (u₁ (-1)) (nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) (-1)) 0 :=
      u₁_hasDerivAt ⟨le_rfl, by norm_num⟩ le_rfl
    have hh :
        HasDerivAt (fun t ↦ φ₁ (1 / 2) t) (nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) (1 / 2)) 0 := by
      have hsub := u₁_hasDerivAt (x := 1 / 2) ⟨by norm_num, by norm_num⟩ le_rfl
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [u₁_eq_oddExtension, oddExtension_of_nonneg _ (by norm_num)]
    have hv0 : nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) 0 = 0 := by
      rw [nonlocalOp_I₁_u₁_of_nonneg ⟨le_rfl, zero_le_one⟩ le_rfl, φ_core_zero, L_odd_f₀_zero]
    have hvm1 : nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) (-1) = 1 / 8 := by
      rw [show (-1 : ℝ) = -(1 : ℝ) from rfl,
        nonlocalOp_I₁_neg (g := fun z ↦ u₁ z 0) (fun z ↦ u₁_neg z 0) 1,
        nonlocalOp_I₁_u₁_of_nonneg ⟨zero_le_one, le_rfl⟩ le_rfl, φ_core_zero, L_odd_f₀_one]
      norm_num
    have hvh : nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) (1 / 2) = -3 / 32 := by
      rw [nonlocalOp_I₁_u₁_of_nonneg ⟨by norm_num, by norm_num⟩ le_rfl,
        φ_core_zero, L_odd_f₀_half]
    rw [hv0] at h0
    rw [hvm1] at hm1
    rw [hvh] at hh
    exact ((h0.sub hm1).sub (hh.const_mul 2)).congr_deriv (by norm_num)
  have htend : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (1 / 16 : ℝ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope g 0 t :=
    htend.eventually (Ioi_mem_nhds (by norm_num))
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < slope g 0 t :=
    eventually_mem_nhdsWithin.and hev
  obtain ⟨t, ht_pos, hslope⟩ := hmem.exists
  have hgt : 0 < g t := by
    rw [slope_def_field, sub_zero] at hslope
    have hmul := mul_pos hslope ht_pos
    rw [div_mul_cancel₀ _ ht_pos.ne', hg0, sub_zero] at hmul
    exact hmul
  refine ⟨t, ht_pos.le, fun hmod ↦ ?_⟩
  have hsub := hmod.sub_le (x := (-1 : ℝ)) (y := (0 : ℝ)) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hnorm : ‖(0 : ℝ) - (-1)‖ / 2 = 1 / 2 := by
    rw [Real.norm_eq_abs]
    norm_num
  rw [hnorm] at hsub
  dsimp [g] at hgt
  linarith

/-- Direct negation of the universal 1D regional modulus-of-continuity comparison statement. -/
theorem thm_1d_mod_cont_reg_neg :
    ¬ (∀ D ρ u φ, Regional1DModulusHyp D ρ u φ →
      ∀ t ≥ 0, IsModulusOfContinuity (fun r ↦ φ r t) (Icc (-D / 2) (D / 2)) (fun x ↦ u x t)) := by
  intro hall
  obtain ⟨D, ρ, u, φ, hhyp, t, ht, hnot⟩ := thm_1d_mod_cont_reg_disproof
  exact hnot (hall D ρ u φ hhyp t ht)

/-- Exact boundary-truncation discrepancy (`I` vs `I - m`): for `u₀(z) = z / 2`, `x = -1`,
`y = 0`, midpoint `m = -1 / 2`, and half-separation `s = 1 / 2`, the difference
`(L_I u₀)(0) - (L_I u₀)(-1) = -1 / 8` strictly exceeds `2 (L_I u₀)(1 / 2) = -3 / 16`, while
integrating over the shifted interval `I - m = [-1/2, 3/2]` gives `0 ≠ -3 / 32`. -/
theorem regional_1d_translation_gap :
    let I : Set ℝ := Icc (-1 : ℝ) 1
    let ρ : ℝ → ℝ := fun z ↦ if |z| ≤ 1 then (1 / 2 : ℝ) else 0
    let u₀ : ℝ → ℝ := fun z ↦ z / 2
    nonlocalOp I ρ u₀ 0 - nonlocalOp I ρ u₀ (-1) = -1 / 8 ∧
    2 * nonlocalOp I ρ u₀ (1 / 2) = -3 / 16 ∧
    2 * nonlocalOp I ρ u₀ (1 / 2) < nonlocalOp I ρ u₀ 0 - nonlocalOp I ρ u₀ (-1) ∧
    nonlocalOp (Icc (-1 / 2 : ℝ) (3 / 2)) ρ u₀ (1 / 2) = 0 ∧
    nonlocalOp (Icc (-1 / 2 : ℝ) (3 / 2)) ρ u₀ (1 / 2) ≠ nonlocalOp I ρ u₀ (1 / 2) := by
  intro I ρ u₀
  have hI : I = I₁ := rfl
  have hρ : ρ = ρ₁ := rfl
  rw [hI, hρ]
  have hu₀_eq : ∀ z ∈ I₁, u₁ z 0 = u₀ z := fun z hz ↦ by
    rcases le_total 0 z with hz0 | hz0
    · rw [u₁_of_mem_I01 ⟨hz0, hz.2⟩ 0, φ_core_zero, f₀_apply]
    · have hnz : -z ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hz.1]⟩
      rw [← neg_neg z, u₁_neg, u₁_of_mem_I01 hnz 0, φ_core_zero, f₀_apply]
      dsimp [u₀]
      ring
  have hcongr : ∀ {w : ℝ}, w ∈ I₁ →
      nonlocalOp I₁ ρ₁ u₀ w = nonlocalOp I₁ ρ₁ (fun z ↦ u₁ z 0) w := fun {w} hw ↦ by
    rw [nonlocalOp_def, nonlocalOp_def]
    refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
    rw [hu₀_eq z hz, hu₀_eq w hw]
  have hv0 : nonlocalOp I₁ ρ₁ u₀ 0 = 0 := by
    rw [hcongr ⟨by norm_num, by norm_num⟩,
      nonlocalOp_I₁_u₁_of_nonneg ⟨le_rfl, zero_le_one⟩ le_rfl, φ_core_zero, L_odd_f₀_zero]
  have hvm1 : nonlocalOp I₁ ρ₁ u₀ (-1) = 1 / 8 := by
    rw [hcongr ⟨le_rfl, by norm_num⟩, show (-1 : ℝ) = -(1 : ℝ) from rfl,
      nonlocalOp_I₁_neg (g := fun z ↦ u₁ z 0) (fun z ↦ u₁_neg z 0) 1,
      nonlocalOp_I₁_u₁_of_nonneg ⟨zero_le_one, le_rfl⟩ le_rfl, φ_core_zero, L_odd_f₀_one]
    norm_num
  have hvh : nonlocalOp I₁ ρ₁ u₀ (1 / 2) = -3 / 32 := by
    rw [hcongr ⟨by norm_num, by norm_num⟩,
      nonlocalOp_I₁_u₁_of_nonneg ⟨by norm_num, by norm_num⟩ le_rfl, φ_core_zero, L_odd_f₀_half]
  have hshift : nonlocalOp (Icc (-1 / 2 : ℝ) (3 / 2)) ρ₁ u₀ (1 / 2) = 0 := by
    rw [nonlocalOp_def]
    have hcon : EqOn (fun z ↦ ρ₁ (z - 1 / 2) * (u₀ z - u₀ (1 / 2)))
        (fun z ↦ (1 / 2 : ℝ) * (z / 2 - 1 / 4)) (Icc (-1 / 2 : ℝ) (3 / 2)) := by
      intro z hz
      have habs : |z - 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      simp only [ρ₁, ite_eq_left_iff.mpr fun h ↦ (h habs).elim]
      dsimp [u₀]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcon,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 3 / 2),
      intervalIntegral.integral_const_mul]
    have hsub : (∫ z in (-1 / 2 : ℝ)..(3 / 2), (z / 2 - 1 / 4)) =
        (∫ z in (-1 / 2 : ℝ)..(3 / 2), z / 2) - ∫ z in (-1 / 2 : ℝ)..(3 / 2), (1 / 4 : ℝ) :=
      intervalIntegral.integral_sub ((continuous_id.div_const 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_div, integral_id_eq, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  refine ⟨?_, ?_, ?_, hshift, ?_⟩ <;> linarith

end KernelAndOperator

end Papers.arxiv_2507_19023
