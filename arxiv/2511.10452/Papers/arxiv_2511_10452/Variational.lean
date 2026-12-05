module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Learning parameter-dependent shear viscosity from data, with application to sea and land
   ice", arXiv:2511.10452, https://arxiv.org/abs/2511.10452. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_10452.Isotropy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Formulation and Potentials of Dissipation

Formalization of Subsection 2.1 (lines 253–288 and 307–314) of Gonzalo G. de Diego and Georg
Stadler, *"Learning parameter-dependent shear viscosity from data, with application to sea and land
ice"*, `arXiv:2511.10452`, under standard Lean axioms. Non-vacuity benchmark witnesses and
counterexamples are in `Papers/arxiv_2511_10452/VariationalWitnesses.lean`, and simplified
flow configurations are in `Papers/arxiv_2511_10452/SimplifiedFlows.lean`.

## Main declarations

- **First variation & dissipation potentials**: `hasDerivAt_trace_add_smul`,
  `hasDerivAt_tensorHalfNorm2_deviatoric2_sq`, `hasDerivAt_tensorHalfNorm2_deviatoric2`,
  `hasFDerivAt_of_partialDeriv`, `hasDerivAt_comp_principalInvariants2`,
  `hasDerivAt_comp_principalInvariants2_of_differentiableAt`,
  `hasDerivAt_comp_principalInvariants2_two`,
  `hasDerivAt_comp_principalInvariants2_cauchyStress2`, `hasDerivAt_comp_principalInvariants2_one`,
  `dissipation_potential_nonneg_iff`, `dissipation_potential_hasDerivAt_nonneg_iff`.
- **Convexity transfer & Tonelli's direct method**: `min_zero_of_convexOn_hasDerivWithinAt`,
  `strictMonoOn_of_strictConvexOn_min_zero`, `strictConvexOn_comp_principalInvariants2`,
  `strictConvexOn_comp_principalInvariants2_of_hasDerivWithinAt`, `stokesEnergy`,
  `strainRate2_add_smul`, `divergence2_add_smul`, `hasDerivAt_stokesEnergy`,
  `hasDerivAt_stokesEnergy_two`, `stokesFieldEnergy`, `strictConvexOn_stokesFieldEnergy`,
  `existsUnique_isMinOn_stokesFieldEnergy`, `isMinOn_univ_iff_forall_hasDerivAt_zero`,
  `isMinOn_stokesFieldEnergy_iff_weakStokes`.
-/

@[expose] public section

namespace Papers.arxiv_2511_10452

open MeasureTheory Set Topology Filter
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. First Variation of Tensor Invariants and Potential of Dissipation -/

section FirstVariation2D

/-- Directional derivative of `ε ↦ tr(A + ε • B)` at any `ε₀ : ℝ` equals `tr B`. -/
theorem hasDerivAt_trace_add_smul (A B : Matrix (Fin 2) (Fin 2) ℝ) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (A + ε • B).trace) B.trace ε₀ := by
  have hlin : (fun ε : ℝ ↦ (A + ε • B).trace) = fun ε ↦ A.trace + ε * B.trace := by
    ext ε; simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [hlin]
  convert ((hasDerivAt_id' ε₀).mul_const B.trace).const_add A.trace using 1
  ring

/-- Directional derivative of `ε ↦ |dev(A + ε • B)|²` at `ε₀ : ℝ` on symmetric `2 × 2` matrices
equals `dev(A + ε₀ • B) : dev(B)`. -/
theorem hasDerivAt_tensorHalfNorm2_deviatoric2_sq_at {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (ε₀ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ tensorHalfNorm2 (deviatoric2 (A + ε • B)) ^ 2)
      (doubleContract2 (deviatoric2 (A + ε₀ • B)) (deviatoric2 B)) ε₀ := by
  have hfn : (fun ε : ℝ ↦ tensorHalfNorm2 (deviatoric2 (A + ε • B)) ^ 2) =
      fun ε ↦ tensorHalfNorm2 (deviatoric2 A) ^ 2 +
        ε * doubleContract2 (deviatoric2 A) (deviatoric2 B) +
        (1 / 2 : ℝ) * ε ^ 2 * doubleContract2 (deviatoric2 B) (deviatoric2 B) := by
    ext ε
    have hsym := isSymm_deviatoric2 (hA.add (hB.smul ε))
    have hdc := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq hsym
    have hSA := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq (isSymm_deviatoric2 hA)
    have hexp : doubleContract2 (deviatoric2 (A + ε • B)) (deviatoric2 (A + ε • B)) =
        doubleContract2 (deviatoric2 A) (deviatoric2 A) +
          2 * ε * doubleContract2 (deviatoric2 A) (deviatoric2 B) +
          ε ^ 2 * doubleContract2 (deviatoric2 B) (deviatoric2 B) := by
      rw [deviatoric2_add, deviatoric2_smul, doubleContract2_add_left, doubleContract2_add_right,
        doubleContract2_add_right, doubleContract2_smul_left, doubleContract2_smul_right,
        doubleContract2_smul_left, doubleContract2_smul_right,
        doubleContract2_comm (deviatoric2 B) (deviatoric2 A)]
      ring
    rw [hdc, hSA] at hexp; linarith
  rw [hfn]
  have hd1 := ((hasDerivAt_id' ε₀).mul_const
    (doubleContract2 (deviatoric2 A) (deviatoric2 B))).const_add
    (tensorHalfNorm2 (deviatoric2 A) ^ 2)
  have hd2 : HasDerivAt
      (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 2 * doubleContract2 (deviatoric2 B) (deviatoric2 B))
      (ε₀ * doubleContract2 (deviatoric2 B) (deviatoric2 B)) ε₀ := by
    convert ((hasDerivAt_pow 2 ε₀).const_mul (1 / 2 : ℝ)).mul_const
      (doubleContract2 (deviatoric2 B) (deviatoric2 B)) using 1
    ring
  convert hd1.add hd2 using 1
  rw [deviatoric2_add, deviatoric2_smul, doubleContract2_add_left, doubleContract2_smul_left]
  ring

/-- Directional derivative of `ε ↦ |dev(A + ε • B)|²` at `ε = 0` on symmetric `2 × 2` matrices
equals `dev(A) : dev(B)`. -/
theorem hasDerivAt_tensorHalfNorm2_deviatoric2_sq {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    HasDerivAt (fun ε : ℝ ↦ tensorHalfNorm2 (deviatoric2 (A + ε • B)) ^ 2)
      (doubleContract2 (deviatoric2 A) (deviatoric2 B)) 0 := by
  simpa only [zero_smul, add_zero] using hasDerivAt_tensorHalfNorm2_deviatoric2_sq_at hA hB 0

/-- At any symmetric `A` with `dev(A) ≠ 0`, the directional derivative of `ε ↦ |dev(A + ε • B)|`
at `ε = 0` equals `(dev(A) : dev(B)) / (2 |dev(A)|)`. -/
theorem hasDerivAt_tensorHalfNorm2_deviatoric2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hdev : deviatoric2 A ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ tensorHalfNorm2 (deviatoric2 (A + ε • B)))
      (doubleContract2 (deviatoric2 A) (deviatoric2 B) /
        (2 * tensorHalfNorm2 (deviatoric2 A))) 0 := by
  have hpos : 0 < tensorHalfNorm2 (deviatoric2 A) := lt_of_le_of_ne (tensorHalfNorm2_nonneg _)
    (fun hzero ↦ hdev ((tensorHalfNorm2_deviatoric2_eq_zero_iff hA).mp hzero.symm))
  have hsq_ne : tensorHalfNorm2 (deviatoric2 (A + (0 : ℝ) • B)) ^ 2 ≠ 0 := by
    simpa only [zero_smul, add_zero] using pow_ne_zero 2 hpos.ne'
  rw [show (fun ε : ℝ ↦ tensorHalfNorm2 (deviatoric2 (A + ε • B))) =
      fun ε ↦ Real.sqrt (tensorHalfNorm2 (deviatoric2 (A + ε • B)) ^ 2) by
    ext ε; exact (Real.sqrt_sq (tensorHalfNorm2_nonneg _)).symm]
  convert (hasDerivAt_tensorHalfNorm2_deviatoric2_sq hA hB).sqrt hsq_ne using 1
  simp only [zero_smul, add_zero, Real.sqrt_sq hpos.le, div_eq_mul_inv]

/-- Auxiliary lemma: if `j : ℝ × ℝ → ℝ` is differentiable at `p` with partial derivatives `d₁`
and `d₂`, then its Fréchet derivative at `p` is `d₁ • fst + d₂ • snd`. -/
theorem hasFDerivAt_of_partialDeriv {j : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d₁ d₂ : ℝ}
    (hj : DifferentiableAt ℝ j p)
    (h₁ : HasDerivAt (fun t : ℝ ↦ j (t, p.2)) d₁ p.1)
    (h₂ : HasDerivAt (fun s : ℝ ↦ j (p.1, s)) d₂ p.2) :
    HasFDerivAt j
      (d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hL : HasFDerivAt j (fderiv ℝ j p) p := hj.hasFDerivAt
  have hL1 : HasDerivAt (fun t : ℝ ↦ j (t, p.2)) (fderiv ℝ j p (1, 0)) p.1 := by
    refine ((hL.comp p.1 ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
      (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt).congr_deriv ?_
    simp
  have hL2 : HasDerivAt (fun s : ℝ ↦ j (p.1, s)) (fderiv ℝ j p (0, 1)) p.2 := by
    refine ((hL.comp p.2 ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
      (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt).congr_deriv ?_
    simp
  have heq : fderiv ℝ j p =
      d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext
    · simp [hL1.unique h₁]
    · simp [hL2.unique h₂]
  rwa [← heq]

/-- **Chain rule for `ε ↦ j (principalInvariants2 (A + ε • B))` on all symmetric `2 × 2` matrices
(including `dev A = 0`).** -/
theorem hasDerivAt_comp_principalInvariants2 {j : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {c : ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hj : HasFDerivWithinAt j
      (ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (c * ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 A)) :
    HasDerivAt (fun ε : ℝ ↦ j (principalInvariants2 (A + ε • B)))
      (ψ₁ (principalInvariants2 A) * B.trace +
        (c / 2) * ψ₂ (principalInvariants2 A) *
          doubleContract2 (deviatoric2 A) (deviatoric2 B)) 0 := by
  by_cases hdev : deviatoric2 A = 0
  · have hsA : tensorHalfNorm2 (deviatoric2 A) = 0 := by rw [hdev, tensorHalfNorm2_zero]
    have hinvA : principalInvariants2 A = (A.trace, 0) := by rw [principalInvariants2_def, hsA]
    have hdc0 : doubleContract2 (deviatoric2 A) (deviatoric2 B) = 0 := by
      rw [hdev, doubleContract2_zero_left]
    rw [hdc0, mul_zero, add_zero]
    let sB : ℝ := tensorHalfNorm2 (deviatoric2 B)
    let g : ℝ → ℝ × ℝ := fun ε ↦ (A.trace + ε * B.trace, |ε| * sB)
    have hg_eq : (fun ε : ℝ ↦ principalInvariants2 (A + ε • B)) = g := by
      ext ε <;> simp [g, principalInvariants2_def, Matrix.trace_add, Matrix.trace_smul,
        deviatoric2_add, deviatoric2_smul, hdev, tensorHalfNorm2_smul, sB]
    have hL_eq : ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (c * ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ =
        ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      rw [principalInvariants2_snd, hsA, mul_zero, zero_smul, add_zero]
    rw [hL_eq] at hj
    have hg0 : g 0 = principalInvariants2 A := by rw [hinvA]; simp [g]
    have htend :
        Tendsto g (𝓝 (0 : ℝ)) (𝓝[Set.univ ×ˢ Set.Ici (0 : ℝ)] (principalInvariants2 A)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hg0 ▸ ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).prodMk
          ((continuousAt_id.abs).mul continuousAt_const)))
        (Eventually.of_forall fun ε ↦
          Set.mk_mem_prod (mem_univ _) (mem_Ici.mpr (mul_nonneg (abs_nonneg ε)
            (tensorHalfNorm2_nonneg _))))
    have hbigO : (fun ε : ℝ ↦ g ε - principalInvariants2 A) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε - 0) := by
      refine Asymptotics.IsBigO.of_bound (max |B.trace| sB) (Eventually.of_forall fun ε ↦ ?_)
      rw [sub_zero, ← hg0]
      have h1 : ‖(g ε - g 0).1‖ ≤ max |B.trace| sB * ‖ε‖ := by
        simp only [g, Prod.fst_sub, zero_mul, add_zero, add_sub_cancel_left, Real.norm_eq_abs,
          abs_mul]
        rw [mul_comm |ε| _]
        exact mul_le_mul_of_nonneg_right (le_max_left |B.trace| sB) (abs_nonneg ε)
      have h2 : ‖(g ε - g 0).2‖ ≤ max |B.trace| sB * ‖ε‖ := by
        simp only [g, Prod.snd_sub, abs_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_mul,
          abs_abs, abs_of_nonneg (tensorHalfNorm2_nonneg (deviatoric2 B)), sB]
        rw [mul_comm |ε| _]
        exact mul_le_mul_of_nonneg_right (le_max_right |B.trace| sB) (abs_nonneg ε)
      exact (Prod.norm_def _).le.trans (max_le h1 h2)
    rw [hasDerivAt_iff_isLittleO]
    refine ((hj.isLittleO.comp_tendsto htend).trans_isBigO hbigO).congr_left fun ε ↦ ?_
    have hj0 : principalInvariants2 (A + (0 : ℝ) • B) = principalInvariants2 A := by simp
    dsimp only [Function.comp_apply]
    rw [hj0, ← hg_eq]
    simp only [principalInvariants2_def, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      smul_apply, ContinuousLinearMap.coe_fst', Prod.fst_sub, sub_zero, add_sub_cancel_left]
    ring
  · have hpos : 0 < (principalInvariants2 A).2 := by
      rw [principalInvariants2_snd]
      exact lt_of_le_of_ne (tensorHalfNorm2_nonneg _)
        (fun hzero ↦ hdev ((tensorHalfNorm2_deviatoric2_eq_zero_iff hA).mp hzero.symm))
    have hinv_deriv : HasDerivAt (fun ε : ℝ ↦ principalInvariants2 (A + ε • B))
        (B.trace, doubleContract2 (deviatoric2 A) (deviatoric2 B) /
          (2 * tensorHalfNorm2 (deviatoric2 A))) 0 :=
      (hasDerivAt_trace_add_smul A B 0).prodMk (hasDerivAt_tensorHalfNorm2_deviatoric2 hA hB hdev)
    have hj' : HasFDerivWithinAt j
        (ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (c * ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 (A + (0 : ℝ) • B)) := by
      simpa only [zero_smul, add_zero] using hj
    have hcomp := hj'.comp_hasDerivWithinAt (0 : ℝ) (hinv_deriv.hasDerivWithinAt (s := Set.univ))
      (fun ε _ ↦ Set.mk_mem_prod (mem_univ _) (mem_Ici.mpr (principalInvariants2_snd_nonneg _)))
    rw [hasDerivWithinAt_univ] at hcomp
    change HasDerivAt (fun ε ↦ j (principalInvariants2 (A + ε • B))) _ 0 at hcomp
    have hne : tensorHalfNorm2 (deviatoric2 A) ≠ 0 := by
      simpa [principalInvariants2_snd] using hpos.ne'
    exact hcomp.congr_deriv (by
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, principalInvariants2_snd]
      field_simp [hne])

/-- Differentiability-plus-partials form of `hasDerivAt_comp_principalInvariants2`. -/
theorem hasDerivAt_comp_principalInvariants2_of_differentiableAt {j : ℝ × ℝ → ℝ}
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {c : ℝ} {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) (hj : DifferentiableAt ℝ j (principalInvariants2 A))
    (hj₁ : HasDerivAt (fun t : ℝ ↦ j (t, (principalInvariants2 A).2))
      (ψ₁ (principalInvariants2 A)) (principalInvariants2 A).1)
    (hj₂ : HasDerivAt (fun s : ℝ ↦ j ((principalInvariants2 A).1, s))
      (c * ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) (principalInvariants2 A).2) :
    HasDerivAt (fun ε : ℝ ↦ j (principalInvariants2 (A + ε • B)))
      (ψ₁ (principalInvariants2 A) * B.trace +
        (c / 2) * ψ₂ (principalInvariants2 A) *
          doubleContract2 (deviatoric2 A) (deviatoric2 B)) 0 :=
  hasDerivAt_comp_principalInvariants2 hA hB
    (hasFDerivAt_of_partialDeriv hj hj₁ hj₂).hasFDerivWithinAt

/-- Exact Stokes-consistent specialization (`c = 2`, i.e. `∂_2 j = 2 ψ₂ |dev A|`), matching the
isotropic weak stress pairing `ψ₁(ι_A) tr B + ψ₂(ι_A) (dev A : dev B)`. -/
theorem hasDerivAt_comp_principalInvariants2_two {j : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hj : HasFDerivWithinAt j
      (ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 A)) :
    HasDerivAt (fun ε : ℝ ↦ j (principalInvariants2 (A + ε • B)))
      (ψ₁ (principalInvariants2 A) * B.trace +
        ψ₂ (principalInvariants2 A) * doubleContract2 (deviatoric2 A) (deviatoric2 B)) 0 := by
  simpa using hasDerivAt_comp_principalInvariants2 (c := 2) hA hB hj

/-- Under `∂_2 j = 2 ψ₂ |dev A|`, the first variation of `j(ι_A) - p tr A` equals `σ(p, A) : B`. -/
theorem hasDerivAt_comp_principalInvariants2_cauchyStress2 {j : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    {p : ℝ} {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hj : HasFDerivWithinAt j
      (ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 A)) :
    HasDerivAt (fun ε : ℝ ↦ j (principalInvariants2 (A + ε • B)) - p * (A + ε • B).trace)
      (doubleContract2 (cauchyStress2 p (isotropicModel2 ψ₁ ψ₂) A) B) 0 := by
  convert (hasDerivAt_comp_principalInvariants2_two hA hB hj).sub
    ((hasDerivAt_trace_add_smul A B 0).const_mul p) using 1
  rw [cauchyStress2_def, isotropicModel2_def, doubleContract2_add_left, doubleContract2_add_left,
    doubleContract2_smul_left, doubleContract2_smul_left, doubleContract2_smul_left,
    doubleContract2_one_left, ← doubleContract2_deviatoric2_right]
  ring

/-- Literal source convention (`c = 1`, i.e. `∂_2 j = ψ₂ |dev A|`), yielding a `1 / 2` factor on
the deviatoric shear pairing `ψ₁(ι_A) tr B + (1 / 2) ψ₂(ι_A) (dev A : dev B)`. -/
theorem hasDerivAt_comp_principalInvariants2_one {j : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ}
    {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hj : HasFDerivWithinAt j
      (ψ₁ (principalInvariants2 A) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ψ₂ (principalInvariants2 A) * (principalInvariants2 A).2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 A)) :
    HasDerivAt (fun ε : ℝ ↦ j (principalInvariants2 (A + ε • B)))
      (ψ₁ (principalInvariants2 A) * B.trace +
        (1 / 2 : ℝ) * ψ₂ (principalInvariants2 A) *
          doubleContract2 (deviatoric2 A) (deviatoric2 B)) 0 :=
  hasDerivAt_comp_principalInvariants2 (c := 1) hA hB (by simpa only [one_mul] using hj)

/-- Equivalence between decoupled thermodynamic dissipativity and partial-derivative signs. -/
theorem dissipation_potential_nonneg_iff {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {c t s : ℝ} (hc : 0 < c)
    (hs : 0 < s) (dj₁ dj₂ : ℝ) (h1 : dj₁ = ψ₁ (t, s)) (h2 : dj₂ = c * ψ₂ (t, s) * s) :
    (0 ≤ dj₁ * t ∧ 0 ≤ dj₂) ↔ (0 ≤ ψ₁ (t, s) * t ∧ 0 ≤ ψ₂ (t, s)) := by
  subst h1 h2
  refine ⟨fun ⟨ht, hs2⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hψ₂⟩ ↦ ⟨ht, by positivity⟩⟩
  have hcs : 0 < c * s := mul_pos hc hs
  nlinarith

/-- Derivative-based form of `dissipation_potential_nonneg_iff`. -/
theorem dissipation_potential_hasDerivAt_nonneg_iff {j ψ₁ ψ₂ : ℝ × ℝ → ℝ} {c t s : ℝ}
    (hc : 0 < c) (hs : 0 < s)
    (hj₁ : HasDerivAt (fun r : ℝ ↦ j (r, s)) (ψ₁ (t, s)) t)
    (hj₂ : HasDerivAt (fun r : ℝ ↦ j (t, r)) (c * ψ₂ (t, s) * s) s) :
    (0 ≤ deriv (fun r : ℝ ↦ j (r, s)) t * t ∧ 0 ≤ deriv (fun r : ℝ ↦ j (t, r)) s) ↔
      (0 ≤ ψ₁ (t, s) * t ∧ 0 ≤ ψ₂ (t, s)) := by
  rw [hj₁.deriv, hj₂.deriv]
  exact dissipation_potential_nonneg_iff hc hs _ _ rfl rfl

end FirstVariation2D

/-! ### 2. Strict Convexity Transfer, Stokes Energy Functional, and Direct Method -/

section StrictConvexityAndDirectMethod

/-- If `g : ℝ → ℝ` is convex on `[0, ∞)` and `HasDerivWithinAt g 0 (Ici 0) 0`, then `g 0 ≤ g s`
for all `s ≥ 0`. -/
theorem min_zero_of_convexOn_hasDerivWithinAt {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ici 0) g)
    (h0 : HasDerivWithinAt g 0 (Set.Ici 0) 0) {s : ℝ} (hs : 0 ≤ s) : g 0 ≤ g s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact le_rfl
  · have hslope : ∀ {t : ℝ}, 0 < t → t ≤ 1 → (g (t * s) - g 0) / (t * s) ≤ (g s - g 0) / s :=
      fun {t} ht ht1 ↦ by
        have hconv := hg.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) (sub_nonneg.mpr ht1) ht.le
          (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add] at hconv
        rw [div_le_div_iff₀ (mul_pos ht hpos) hpos]
        nlinarith
    have hlim : Tendsto (fun t : ℝ ↦ (g (t * s) - g 0) / (t * s)) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have hmap : Tendsto (fun t : ℝ ↦ t * s) (𝓝[Set.Ioi 0] 0) (𝓝[Set.Ici 0 \ {0}] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa only [zero_mul] using
            (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ ↦ t * s) (0 : ℝ)).mono_left
              nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := ht
          exact ⟨mem_Ici.mpr (mul_nonneg ht0.le hpos.le), mul_ne_zero ht0.ne' hpos.ne'⟩
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp h0).comp hmap).congr'
        (Eventually.of_forall fun t ↦ ?_)
      simp [slope, vsub_eq_sub, sub_zero, div_eq_inv_mul]
    have hle : (0 : ℝ) ≤ (g s - g 0) / s := le_of_tendsto hlim <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        t ht0 ht1
      exact hslope (mem_Ioi.mp ht0) (le_of_lt ht1)
    rw [le_div_iff₀ hpos] at hle
    linarith

/-- A strictly convex function on `[0, ∞)` attaining its minimum at `0` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_of_strictConvexOn_min_zero {g : ℝ → ℝ} (hg : StrictConvexOn ℝ (Set.Ici 0) g)
    (hmin0 : ∀ s : ℝ, 0 ≤ s → g 0 ≤ g s) : StrictMonoOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · have hmid := hg.2 (mem_Ici.mpr le_rfl) hy hxy.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, zero_add, show (1 / 2 : ℝ) * y = y / 2 by ring] at hmid
    linarith [hmin0 (y / 2) (by linarith)]
  · have h0y : (0 : ℝ) < y := hx_pos.trans hxy
    have hθ1 : 0 < 1 - x / y := sub_pos.mpr ((div_lt_one h0y).mpr hxy)
    have hθ2 : 0 < x / y := div_pos hx_pos h0y
    have hsc := hg.2 (mem_Ici.mpr le_rfl) hy h0y.ne hθ1 hθ2 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add,
      show x / y * y = x by field_simp [h0y.ne']] at hsc
    have h1 : (1 - x / y) * g 0 + (x / y) * g y ≤ (1 - x / y) * g x + (x / y) * g y := by
      gcongr; exact hmin0 x hx_pos.le
    exact lt_of_mul_lt_mul_left (by linarith [hsc.trans_le h1] : (x / y) * g x < (x / y) * g y)
      hθ2.le

private lemma tensorHalfNorm2_eq_sqrt_half_mul_norm {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) : tensorHalfNorm2 M = Real.sqrt (1 / 2) * ‖M‖ := by
  have hsq : tensorHalfNorm2 M ^ 2 = (Real.sqrt (1 / 2) * ‖M‖) ^ 2 := by
    rw [tensorHalfNorm2_sq_eq_half_frobenius hM, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← Real.sqrt_sq (tensorHalfNorm2_nonneg M), ← Real.sqrt_sq (by positivity :
    0 ≤ Real.sqrt (1 / 2) * ‖M‖), hsq]

/-- **Strict convexity transfer to symmetric strain-rate matrices.** If `j` is strictly convex on
`ℝ × [0, ∞)` and `∀ t s ≥ 0, j (t, 0) ≤ j (t, s)`, then `A ↦ j (principalInvariants2 A)` is
strictly convex on `Elasticity.SymmMatrix2`. -/
theorem strictConvexOn_comp_principalInvariants2 {j : ℝ × ℝ → ℝ}
    (hj_strict : StrictConvexOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ)) j)
    (hj_min0 : ∀ t s : ℝ, 0 ≤ s → j (t, 0) ≤ j (t, s)) :
    StrictConvexOn ℝ Elasticity.SymmMatrix2 (fun A ↦ j (principalInvariants2 A)) := by
  refine ⟨Elasticity.SymmMatrix2.convex, fun A₁ hA₁ A₂ hA₂ hne a b ha hb hab ↦ ?_⟩
  have hA₁_symm := Elasticity.mem_symmMatrix2_iff.mp hA₁
  have hA₂_symm := Elasticity.mem_symmMatrix2_iff.mp hA₂
  have hA_symm : (a • A₁ + b • A₂).IsSymm := (hA₁_symm.smul a).add (hA₂_symm.smul b)
  let t₁ := A₁.trace; let t₂ := A₂.trace
  let s₁ := tensorHalfNorm2 (deviatoric2 A₁); let s₂ := tensorHalfNorm2 (deviatoric2 A₂)
  let t := (a • A₁ + b • A₂).trace; let s := tensorHalfNorm2 (deviatoric2 (a • A₁ + b • A₂))
  have ht_eq : t = a * t₁ + b * t₂ := by
    simp only [t, t₁, t₂, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hs_le : s ≤ a * s₁ + b * s₂ := by
    have hdev : deviatoric2 (a • A₁ + b • A₂) = a • deviatoric2 A₁ + b • deviatoric2 A₂ := by
      rw [deviatoric2_add, deviatoric2_smul, deviatoric2_smul]
    rw [show s = Real.sqrt (1 / 2) * ‖deviatoric2 (a • A₁ + b • A₂)‖ from
        tensorHalfNorm2_eq_sqrt_half_mul_norm (isSymm_deviatoric2 hA_symm),
      show s₁ = Real.sqrt (1 / 2) * ‖deviatoric2 A₁‖ from
        tensorHalfNorm2_eq_sqrt_half_mul_norm (isSymm_deviatoric2 hA₁_symm),
      show s₂ = Real.sqrt (1 / 2) * ‖deviatoric2 A₂‖ from
        tensorHalfNorm2_eq_sqrt_half_mul_norm (isSymm_deviatoric2 hA₂_symm), hdev]
    have htri : ‖a • deviatoric2 A₁ + b • deviatoric2 A₂‖ ≤
        a * ‖deviatoric2 A₁‖ + b * ‖deviatoric2 A₂‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb])
    have hsq2 : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
    nlinarith
  have hj_mono : ∀ r : ℝ, StrictMonoOn (fun s' ↦ j (r, s')) (Set.Ici 0) := fun r ↦ by
    refine strictMonoOn_of_strictConvexOn_min_zero ?_ (hj_min0 r)
    refine ⟨convex_Ici 0, fun x hx y hy hxy c d hc hd hcd ↦ ?_⟩
    have hpt : c • (r, x) + d • (r, y) = (r, c * x + d * y) := by
      ext <;> simp [smul_eq_mul]; linear_combination r * hcd
    have hsc := hj_strict.2 (Set.mk_mem_prod (mem_univ r) hx) (Set.mk_mem_prod (mem_univ r) hy)
      (fun h ↦ hxy (congrArg Prod.snd h)) hc hd hcd
    rw [hpt] at hsc
    simpa only [smul_eq_mul] using hsc
  change j (t, s) < a * j (t₁, s₁) + b * j (t₂, s₂)
  by_cases hinv_ne : (t₁, s₁) ≠ (t₂, s₂)
  · have hle1 : j (t, s) ≤ j (t, a * s₁ + b * s₂) :=
      (hj_mono t).monotoneOn (tensorHalfNorm2_nonneg _)
        (add_nonneg (mul_nonneg ha.le (tensorHalfNorm2_nonneg _))
          (mul_nonneg hb.le (tensorHalfNorm2_nonneg _))) hs_le
    have hcomb_pt : a • (t₁, s₁) + b • (t₂, s₂) = (t, a * s₁ + b * s₂) := by
      ext <;> simp [ht_eq, smul_eq_mul]
    have hlt2 := hj_strict.2 (Set.mk_mem_prod (mem_univ t₁)
        (mem_Ici.mpr (tensorHalfNorm2_nonneg _)))
      (Set.mk_mem_prod (mem_univ t₂) (mem_Ici.mpr (tensorHalfNorm2_nonneg _))) hinv_ne ha hb hab
    rw [hcomb_pt] at hlt2
    exact hle1.trans_lt (by simpa only [smul_eq_mul] using hlt2)
  · push Not at hinv_ne
    obtain ⟨ht12, hs12⟩ := Prod.mk.inj hinv_ne
    have hdev_ne : deviatoric2 A₁ ≠ deviatoric2 A₂ := fun hdev_eq ↦ hne <| by
      calc A₁ = ((1 / 2 : ℝ) * t₁) • 1 + deviatoric2 A₁ := eq_half_trace_add_deviatoric2 A₁
        _ = ((1 / 2 : ℝ) * t₂) • 1 + deviatoric2 A₂ := by rw [ht12, hdev_eq]
        _ = A₂ := (eq_half_trace_add_deviatoric2 A₂).symm
    have hdev_diff_ne : deviatoric2 A₁ - deviatoric2 A₂ ≠ 0 := sub_ne_zero.mpr hdev_ne
    have hdiff_symm : (deviatoric2 A₁ - deviatoric2 A₂).IsSymm :=
      (isSymm_deviatoric2 hA₁_symm).sub (isSymm_deviatoric2 hA₂_symm)
    have hdiff_dev : deviatoric2 (deviatoric2 A₁ - deviatoric2 A₂) =
        deviatoric2 A₁ - deviatoric2 A₂ := by
      rw [deviatoric2_eq_self_iff, Matrix.trace_sub, trace_deviatoric2, trace_deviatoric2, sub_zero]
    have hdiff_s_pos : 0 < tensorHalfNorm2 (deviatoric2 A₁ - deviatoric2 A₂) :=
      lt_of_le_of_ne (tensorHalfNorm2_nonneg _) fun hz ↦ hdev_diff_ne <| by
        rw [← hdiff_dev] at hz
        have hzero := (tensorHalfNorm2_deviatoric2_eq_zero_iff hdiff_symm).mp hz.symm
        rwa [hdiff_dev] at hzero
    have hdc_diff : 0 < doubleContract2 (deviatoric2 A₁ - deviatoric2 A₂)
        (deviatoric2 A₁ - deviatoric2 A₂) := by
      rw [doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq hdiff_symm]
      exact mul_pos zero_lt_two (sq_pos_of_pos hdiff_s_pos)
    have hdc1 := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq (isSymm_deviatoric2 hA₁_symm)
    have hdc2 := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq (isSymm_deviatoric2 hA₂_symm)
    have hcross_lt : doubleContract2 (deviatoric2 A₁) (deviatoric2 A₂) < 2 * s₁ ^ 2 := by
      have hsub_eq : deviatoric2 A₁ - deviatoric2 A₂ =
          deviatoric2 A₁ + (-1 : ℝ) • deviatoric2 A₂ := by
        rw [neg_one_smul, sub_eq_add_neg]
      have hexp : doubleContract2 (deviatoric2 A₁ - deviatoric2 A₂)
            (deviatoric2 A₁ - deviatoric2 A₂) =
          2 * tensorHalfNorm2 (deviatoric2 A₁) ^ 2 -
            2 * doubleContract2 (deviatoric2 A₁) (deviatoric2 A₂) +
            2 * tensorHalfNorm2 (deviatoric2 A₂) ^ 2 := by
        rw [hsub_eq, doubleContract2_add_left, doubleContract2_add_right, doubleContract2_add_right,
          doubleContract2_smul_left, doubleContract2_smul_right, doubleContract2_smul_left,
          doubleContract2_smul_right, doubleContract2_comm (deviatoric2 A₂) (deviatoric2 A₁),
          hdc1, hdc2]
        ring
      change _ < 2 * tensorHalfNorm2 (deviatoric2 A₁) ^ 2
      have hs_eq : tensorHalfNorm2 (deviatoric2 A₂) = tensorHalfNorm2 (deviatoric2 A₁) := hs12.symm
      rw [hs_eq] at hexp
      linarith
    have hs_lt : s < s₁ := by
      have hdev : deviatoric2 (a • A₁ + b • A₂) = a • deviatoric2 A₁ + b • deviatoric2 A₂ := by
        rw [deviatoric2_add, deviatoric2_smul, deviatoric2_smul]
      have hdc := doubleContract2_self_eq_two_mul_tensorHalfNorm2_sq (isSymm_deviatoric2 hA_symm)
      simp only [hdev, doubleContract2_add_left, doubleContract2_add_right,
        doubleContract2_smul_left, doubleContract2_smul_right] at hdc
      rw [doubleContract2_comm (deviatoric2 A₂) (deviatoric2 A₁), hdc1, hdc2] at hdc
      have hsq_lt : s ^ 2 < s₁ ^ 2 := by
        have hpos_ab : 0 < 2 * a * b := by positivity
        have hmul := mul_lt_mul_of_pos_left hcross_lt hpos_ab
        have hs_eq : tensorHalfNorm2 (deviatoric2 A₂) =
            tensorHalfNorm2 (deviatoric2 A₁) := hs12.symm
        rw [hs_eq] at hdc
        have hsum2 : a ^ 2 * s₁ ^ 2 + 2 * a * b * s₁ ^ 2 + b ^ 2 * s₁ ^ 2 = s₁ ^ 2 := by
          linear_combination (a + b + 1) * s₁ ^ 2 * hab
        dsimp only [s₁, s] at *
        have hdc' : 2 * tensorHalfNorm2 (deviatoric2 (a • A₁ + b • A₂)) ^ 2 =
            (a ^ 2 + b ^ 2) * (2 * tensorHalfNorm2 (deviatoric2 A₁) ^ 2) +
              2 * a * b * doubleContract2 (deviatoric2 A₁) (deviatoric2 A₂) := by
          rw [hdev, ← hdc]; ring
        linarith [hmul, hsum2, hdc']
      nlinarith [tensorHalfNorm2_nonneg (deviatoric2 (a • A₁ + b • A₂)),
        tensorHalfNorm2_nonneg (deviatoric2 A₁)]
    have hj_lt := hj_mono t₁ (tensorHalfNorm2_nonneg _) (tensorHalfNorm2_nonneg _) hs_lt
    rw [show t = t₁ by rw [ht_eq, ← ht12]; linear_combination t₁ * hab, ← ht12, ← hs12]
    linarith [show a * j (t₁, s₁) + b * j (t₁, s₁) = j (t₁, s₁) by
      linear_combination j (t₁, s₁) * hab]

/-- Derivative-at-zero specialization of `strictConvexOn_comp_principalInvariants2`. -/
theorem strictConvexOn_comp_principalInvariants2_of_hasDerivWithinAt {j : ℝ × ℝ → ℝ}
    (hj_strict : StrictConvexOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ)) j)
    (hj_zero : ∀ t : ℝ, HasDerivWithinAt (fun s : ℝ ↦ j (t, s)) 0 (Set.Ici 0) 0) :
    StrictConvexOn ℝ Elasticity.SymmMatrix2 (fun A ↦ j (principalInvariants2 A)) := by
  refine strictConvexOn_comp_principalInvariants2 hj_strict fun t s hs ↦ ?_
  refine min_zero_of_convexOn_hasDerivWithinAt ?_ (hj_zero t) hs
  refine ⟨convex_Ici 0, fun x hx y hy c d hc hd hcd ↦ ?_⟩
  have hpt : c • (t, x) + d • (t, y) = (t, c * x + d * y) := by
    ext <;> simp [smul_eq_mul]; linear_combination t * hcd
  simpa only [hpt, smul_eq_mul] using hj_strict.convexOn.2 (Set.mk_mem_prod (mem_univ t) hx)
    (Set.mk_mem_prod (mem_univ t) hy) hc hd hcd

/-- Stokesian energy functional `J(u) = ∫_Ω (j(ι_{Du}) - p (∇ · u)) dx - Φ(u)` on `Ω ⊆ ℝ²`. -/
noncomputable def stokesEnergy (Ω : Set (EuclideanSpace ℝ (Fin 2))) (j : ℝ × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : VelocityField2 → ℝ) (u : VelocityField2) : ℝ :=
  (∫ x in Ω, (j (principalInvariants2 (strainRate2 u x)) - p x * divergence2 u x)) - Φ u

theorem stokesEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (j : ℝ × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : VelocityField2 → ℝ) (u : VelocityField2) :
    stokesEnergy Ω j p Φ u =
      (∫ x in Ω, (j (principalInvariants2 (strainRate2 u x)) - p x * divergence2 u x)) - Φ u :=
  rfl

/-- Linearity of `strainRate2` along affine velocity perturbations `u + ε • v`. -/
theorem strainRate2_add_smul {u v : VelocityField2} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (ε : ℝ) :
    strainRate2 (u + ε • v) x = strainRate2 u x + ε • strainRate2 v x := by
  have hf : fderiv ℝ (u + ε • v) x = fderiv ℝ u x + ε • fderiv ℝ v x :=
    (hu.hasFDerivAt.add (hv.hasFDerivAt.const_smul ε)).fderiv
  ext i j
  simp only [strainRate2_apply, velocityGrad2_apply, hf, add_apply,
    smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  ring

/-- Linearity of `divergence2` along affine velocity perturbations `u + ε • v`. -/
theorem divergence2_add_smul {u v : VelocityField2} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (ε : ℝ) :
    divergence2 (u + ε • v) x = divergence2 u x + ε * divergence2 v x := by
  rw [← trace_strainRate2_eq_divergence2, ← trace_strainRate2_eq_divergence2,
    ← trace_strainRate2_eq_divergence2, strainRate2_add_smul hu hv ε, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]

/-- **First variation of `stokesEnergy` under dominated differentiation** for general factor
`c : ℝ` in `∂_2 j = c ψ₂ |dev|`. -/
theorem hasDerivAt_stokesEnergy {Ω : Set (EuclideanSpace ℝ (Fin 2))} {j : ℝ × ℝ → ℝ}
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {c : ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : VelocityField2 → ℝ}
    {u v : VelocityField2} {Φ' : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) (hv : ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    (hj : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ Ω,
      let Aε := strainRate2 u x + ε • strainRate2 v x
      HasFDerivWithinAt j
        (ψ₁ (principalInvariants2 Aε) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (c * ψ₂ (principalInvariants2 Aε) * (principalInvariants2 Aε).2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 Aε))
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ j (principalInvariants2 (strainRate2 (u + ε • v) x)) -
        p x * divergence2 (u + ε • v) x) (volume.restrict Ω))
    (hF_int : IntegrableOn
      (fun x ↦ j (principalInvariants2 (strainRate2 u x)) - p x * divergence2 u x) Ω)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 v x +
        (c / 2) * ψ₂ (principalInvariants2 (strainRate2 u x)) *
          doubleContract2 (devStrainRate2 u x) (devStrainRate2 v x) - p x * divergence2 v x)
      (volume.restrict Ω))
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h_bound : ∀ᵐ x ∂volume.restrict Ω, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖ψ₁ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) * divergence2 v x +
        (c / 2) * ψ₂ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) *
          doubleContract2 (deviatoric2 (strainRate2 u x + ε • strainRate2 v x))
            (deviatoric2 (strainRate2 v x)) -
        p x * divergence2 v x‖ ≤ bound x)
    (hbound_int : IntegrableOn bound Ω)
    (hΩ_ae : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω)
    (hΦ : HasDerivAt (fun ε : ℝ ↦ Φ (u + ε • v)) Φ' 0) :
    HasDerivAt (fun ε : ℝ ↦ stokesEnergy Ω j p Φ (u + ε • v))
      ((∫ x in Ω, (ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 v x +
        (c / 2) * ψ₂ (principalInvariants2 (strainRate2 u x)) *
          doubleContract2 (devStrainRate2 u x) (devStrainRate2 v x) - p x * divergence2 v x)) -
        Φ') 0 := by
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ε x ↦
    j (principalInvariants2 (strainRate2 (u + ε • v) x)) - p x * divergence2 (u + ε • v) x
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ε x ↦
    ψ₁ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) * divergence2 v x +
      (c / 2) * ψ₂ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) *
        doubleContract2 (deviatoric2 (strainRate2 u x + ε • strainRate2 v x))
          (deviatoric2 (strainRate2 v x)) -
      p x * divergence2 v x
  have hF0_int : Integrable (F 0) (volume.restrict Ω) := by
    simpa only [F, zero_smul, add_zero] using hF_int.integrable
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
    simpa only [F', zero_smul, add_zero, devStrainRate2_def] using hF'_meas
  have hdiff : ∀ᵐ x ∂volume.restrict Ω, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun r ↦ F r x) (F' ε x) ε := by
    filter_upwards [hΩ_ae] with x hx ε hε
    have h1 : HasDerivAt (fun r : ℝ ↦
        j (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x + r • strainRate2 v x)))
        (ψ₁ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) * divergence2 v x +
          (c / 2) * ψ₂ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) *
            doubleContract2 (deviatoric2 (strainRate2 u x + ε • strainRate2 v x))
              (deviatoric2 (strainRate2 v x))) 0 := by
      simpa only [trace_strainRate2_eq_divergence2] using hasDerivAt_comp_principalInvariants2
        ((isSymm_strainRate2 u x).add ((isSymm_strainRate2 v x).smul ε))
        (isSymm_strainRate2 v x) (hj ε hε x hx)
    have h2 : HasDerivAt (fun r : ℝ ↦ p x * (divergence2 u x + (ε + r) * divergence2 v x))
        (p x * divergence2 v x) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).const_add ε).mul_const (divergence2 v x)).const_add
        (divergence2 u x) |>.const_mul (p x) using 1
      ring
    have hsub12 : HasDerivAt (fun r : ℝ ↦
        j (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x + r • strainRate2 v x)) -
          p x * (divergence2 u x + (ε + r) * divergence2 v x)) (F' ε x) 0 := h1.sub h2
    let shift : ℝ → ℝ := fun r ↦ r - ε
    have hsub12' : HasDerivAt (fun r : ℝ ↦
        j (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x + r • strainRate2 v x)) -
          p x * (divergence2 u x + (ε + r) * divergence2 v x)) (F' ε x) (shift ε) := by
      dsimp only [shift]; rwa [sub_self]
    have hshift : HasDerivAt shift 1 ε := (hasDerivAt_id' ε).sub_const ε
    have hfn : (fun r : ℝ ↦ F r x) =
        (fun r : ℝ ↦
          j (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x + r • strainRate2 v x)) -
            p x * (divergence2 u x + (ε + r) * divergence2 v x)) ∘ shift := by
      ext r; dsimp only [F, Function.comp_apply, shift]
      rw [strainRate2_add_smul (hu x hx) (hv x hx) r, divergence2_add_smul (hu x hx) (hv x hx) r,
        add_assoc (strainRate2 u x), ← add_smul, add_sub_cancel]
    rw [hfn]
    exact (hsub12'.comp ε hshift).congr_deriv (by ring)
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    hF_meas hF0_int hF'0_meas h_bound hbound_int hdiff
  have hF'0_eq : F' 0 = fun x ↦ ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 v x +
      (c / 2) * ψ₂ (principalInvariants2 (strainRate2 u x)) *
        doubleContract2 (devStrainRate2 u x) (devStrainRate2 v x) - p x * divergence2 v x := by
    ext x; simp [F', devStrainRate2_def]
  rw [hF'0_eq] at hint
  exact hint.2.sub hΦ

/-- Exact Stokes-consistent (`c = 2`, `∂_2 j = 2 ψ₂ |dev|`) specialization of
`hasDerivAt_stokesEnergy`. -/
theorem hasDerivAt_stokesEnergy_two {Ω : Set (EuclideanSpace ℝ (Fin 2))} {j : ℝ × ℝ → ℝ}
    {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : VelocityField2 → ℝ}
    {u v : VelocityField2} {Φ' : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, DifferentiableAt ℝ u x) (hv : ∀ x ∈ Ω, DifferentiableAt ℝ v x)
    (hj : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ Ω,
      let Aε := strainRate2 u x + ε • strainRate2 v x
      HasFDerivWithinAt j
        (ψ₁ (principalInvariants2 Aε) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * ψ₂ (principalInvariants2 Aε) * (principalInvariants2 Aε).2) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) (principalInvariants2 Aε))
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ j (principalInvariants2 (strainRate2 (u + ε • v) x)) -
        p x * divergence2 (u + ε • v) x) (volume.restrict Ω))
    (hF_int : IntegrableOn
      (fun x ↦ j (principalInvariants2 (strainRate2 u x)) - p x * divergence2 u x) Ω)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ doubleContract2 (cauchyStress2 (p x) (isotropicModel2 ψ₁ ψ₂) (strainRate2 u x))
        (strainRate2 v x)) (volume.restrict Ω))
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h_bound : ∀ᵐ x ∂volume.restrict Ω, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖ψ₁ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) * divergence2 v x +
        ψ₂ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) *
          doubleContract2 (deviatoric2 (strainRate2 u x + ε • strainRate2 v x))
            (deviatoric2 (strainRate2 v x)) -
        p x * divergence2 v x‖ ≤ bound x)
    (hbound_int : IntegrableOn bound Ω)
    (hΩ_ae : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω)
    (hΦ : HasDerivAt (fun ε : ℝ ↦ Φ (u + ε • v)) Φ' 0) :
    HasDerivAt (fun ε : ℝ ↦ stokesEnergy Ω j p Φ (u + ε • v))
      ((∫ x in Ω, doubleContract2 (cauchyStress2 (p x) (isotropicModel2 ψ₁ ψ₂) (strainRate2 u x))
        (strainRate2 v x)) - Φ') 0 := by
  have heq : (fun x ↦ doubleContract2
      (cauchyStress2 (p x) (isotropicModel2 ψ₁ ψ₂) (strainRate2 u x)) (strainRate2 v x)) =
      fun x ↦ ψ₁ (principalInvariants2 (strainRate2 u x)) * divergence2 v x +
        ((2 : ℝ) / 2) * ψ₂ (principalInvariants2 (strainRate2 u x)) *
          doubleContract2 (devStrainRate2 u x) (devStrainRate2 v x) - p x * divergence2 v x := by
    ext x
    rw [cauchyStress2_def, isotropicModel2_def, doubleContract2_add_left, doubleContract2_add_left,
      doubleContract2_smul_left, doubleContract2_smul_left, doubleContract2_smul_left,
      doubleContract2_one_left, trace_strainRate2_eq_divergence2, devStrainRate2_def,
      devStrainRate2_def, ← doubleContract2_deviatoric2_right]
    ring
  rw [heq]
  have hbound' : ∀ᵐ x ∂volume.restrict Ω, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖ψ₁ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) * divergence2 v x +
        ((2 : ℝ) / 2) * ψ₂ (principalInvariants2 (strainRate2 u x + ε • strainRate2 v x)) *
          doubleContract2 (deviatoric2 (strainRate2 u x + ε • strainRate2 v x))
            (deviatoric2 (strainRate2 v x)) -
        p x * divergence2 v x‖ ≤ bound x := by
    filter_upwards [h_bound] with x hx ε hε
    simpa only [div_self (two_ne_zero (α := ℝ)), one_mul] using hx ε hε
  exact hasDerivAt_stokesEnergy (c := 2) hδ hu hv hj hF_meas hF_int (heq ▸ hF'_meas) hbound'
    hbound_int hΩ_ae hΦ

/-- Energy functional `J(u) = ∫_Ω (j(ι_{Du}) - p tr(Du)) dx - Φ(u)` over any vector space `V`
equipped with a linear symmetric strain-rate field `D : V →ₗ[ℝ] (ℝ² → ℝ^{2×2})`. -/
noncomputable def stokesFieldEnergy {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (D : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ))
    (j : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : V → ℝ) (u : V) : ℝ :=
  (∫ x in Ω, (j (principalInvariants2 (D u x)) - p x * (D u x).trace)) - Φ u

theorem stokesFieldEnergy_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (D : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ))
    (j : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : V → ℝ) (u : V) :
    stokesFieldEnergy Ω D j p Φ u =
      (∫ x in Ω, (j (principalInvariants2 (D u x)) - p x * (D u x).trace)) - Φ u := rfl

/-- When `V` maps into `VelocityField2` via `toVel` with `D u = strainRate2 (toVel u)`,
`stokesFieldEnergy` coincides with `stokesEnergy`. -/
theorem stokesFieldEnergy_eq_stokesEnergy {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (toVel : V → VelocityField2)
    (D : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ))
    (hD : ∀ u x, D u x = strainRate2 (toVel u) x)
    (j : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : V → ℝ) (Φ_vel : VelocityField2 → ℝ)
    (hΦ : ∀ u, Φ u = Φ_vel (toVel u)) (u : V) :
    stokesFieldEnergy Ω D j p Φ u = stokesEnergy Ω j p Φ_vel (toVel u) := by
  rw [stokesFieldEnergy_def, stokesEnergy_def, hΦ]
  congr 1; congr 1; ext x; rw [hD u x, trace_strainRate2_eq_divergence2]

/-- **Strict convexity of `stokesFieldEnergy`** under strict convexity of `j`, `j(t, 0) ≤ j(t, s)`,
**concavity** of `Φ`, and a.e.-injectivity of `D` on `Ω`. -/
theorem strictConvexOn_stokesFieldEnergy {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {D : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)}
    {j : ℝ × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : V → ℝ}
    (hD_symm : ∀ v x, (D v x).IsSymm)
    (hD_inj : ∀ v : V, (∀ᵐ x ∂volume.restrict Ω, D v x = 0) → v = 0)
    (hj_strict : StrictConvexOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ)) j)
    (hj_min0 : ∀ t s : ℝ, 0 ≤ s → j (t, 0) ≤ j (t, s))
    (hΦ_concave : ConcaveOn ℝ Set.univ Φ)
    (hint_j : ∀ v : V, IntegrableOn (fun x ↦ j (principalInvariants2 (D v x))) Ω)
    (hint_p : ∀ v : V, IntegrableOn (fun x ↦ p x * (D v x).trace) Ω) :
    StrictConvexOn ℝ Set.univ (stokesFieldEnergy Ω D j p Φ) := by
  have hj_mat := strictConvexOn_comp_principalInvariants2 hj_strict hj_min0
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω
  have hnot_ae : ¬ ∀ᵐ x ∂μ, D u x = D v x := fun hae ↦ sub_ne_zero.mpr huv <| hD_inj (u - v) <| by
    filter_upwards [hae] with x hx; rw [map_sub, Pi.sub_apply, hx, sub_self]
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ j (principalInvariants2 (D (a • u + b • v) x))
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ a * j (principalInvariants2 (D u x)) + b * j (principalInvariants2 (D v x))
  have hf_le : ∀ x, f1 x ≤ f2 x := fun x ↦ by
    dsimp only [f1, f2]
    rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    by_cases hDuDv : D u x = D v x
    · rw [hDuDv, ← add_smul, hab, one_smul]
      linear_combination -j (principalInvariants2 (D v x)) * hab
    · exact (hj_mat.2 (Elasticity.mem_symmMatrix2_iff.mpr (hD_symm u x))
        (Elasticity.mem_symmMatrix2_iff.mpr (hD_symm v x)) hDuDv ha hb hab).le
  have hf_lt : ∀ x, D u x ≠ D v x → f1 x < f2 x := fun x hx ↦ by
    dsimp only [f1, f2]
    rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
    exact hj_mat.2 (Elasticity.mem_symmMatrix2_iff.mpr (hD_symm u x))
      (Elasticity.mem_symmMatrix2_iff.mpr (hD_symm v x)) hx ha hb hab
  have hpos_meas : 0 < μ {x | f1 x < f2 x} := by
    by_contra hle; apply hnot_ae; rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ hf_lt x hx) (nonpos_iff_eq_zero.mp (not_lt.mp hle))
  have hf1_int : Integrable f1 μ := hint_j (a • u + b • v)
  have hf2_int : Integrable f2 μ := ((hint_j u).const_mul a).add ((hint_j v).const_mul b)
  have hj_int_lt : (∫ x, f1 x ∂μ) < ∫ x, f2 x ∂μ := by
    have hdiff_pos : 0 < ∫ x, (f2 x - f1 x) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ sub_nonneg.mpr (hf_le x))
        (hf2_int.sub hf1_int)).mpr
        (hpos_meas.trans_le (measure_mono fun _ hx ↦ sub_ne_zero.mpr hx.ne'))
    rw [integral_sub hf2_int hf1_int] at hdiff_pos; linarith
  have hf2_eq : ∫ x, f2 x ∂μ =
      a * (∫ x, j (principalInvariants2 (D u x)) ∂μ) +
        b * (∫ x, j (principalInvariants2 (D v x)) ∂μ) := by
    rw [integral_add ((hint_j u).const_mul a) ((hint_j v).const_mul b),
      integral_const_mul, integral_const_mul]
  have hp_eq : ∫ x, p x * (D (a • u + b • v) x).trace ∂μ =
      a * (∫ x, p x * (D u x).trace ∂μ) + b * (∫ x, p x * (D v x).trace ∂μ) := by
    have hfn : (fun x ↦ p x * (D (a • u + b • v) x).trace) =
        fun x ↦ a * (p x * (D u x).trace) + b * (p x * (D v x).trace) := by
      ext x; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]; ring
    rw [hfn, integral_add ((hint_p u).const_mul a) ((hint_p v).const_mul b),
      integral_const_mul, integral_const_mul]
  have hΦ_le := hΦ_concave.2 (mem_univ u) (mem_univ v) ha.le hb.le hab
  rw [stokesFieldEnergy_def, stokesFieldEnergy_def, stokesFieldEnergy_def,
    integral_sub (hint_j (a • u + b • v)) (hint_p (a • u + b • v)),
    integral_sub (hint_j u) (hint_p u), integral_sub (hint_j v) (hint_p v)]
  change (∫ x, f1 x ∂μ) - (∫ x, p x * (D (a • u + b • v) x).trace ∂μ) - Φ (a • u + b • v) <
    a • ((∫ x, j (principalInvariants2 (D u x)) ∂μ) - (∫ x, p x * (D u x).trace ∂μ) - Φ u) +
      b • ((∫ x, j (principalInvariants2 (D v x)) ∂μ) - (∫ x, p x * (D v x).trace ∂μ) - Φ v)
  rw [hp_eq]; simp only [smul_eq_mul] at hΦ_le ⊢; linarith [hf2_eq]

/-- **Existence and uniqueness of minimizers of the Stokesian energy via Tonelli's direct method**
on any reflexive normed space `V`. -/
theorem existsUnique_isMinOn_stokesFieldEnergy {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {D : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)}
    {j : ℝ × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : V → ℝ}
    (hD_symm : ∀ v x, (D v x).IsSymm)
    (hD_inj : ∀ v : V, (∀ᵐ x ∂volume.restrict Ω, D v x = 0) → v = 0)
    (hj_strict : StrictConvexOn ℝ (Set.univ ×ˢ Set.Ici (0 : ℝ)) j)
    (hj_min0 : ∀ t s : ℝ, 0 ≤ s → j (t, 0) ≤ j (t, s))
    (hΦ_concave : ConcaveOn ℝ Set.univ Φ)
    (hint_j : ∀ v : V, IntegrableOn (fun x ↦ j (principalInvariants2 (D v x))) Ω)
    (hint_p : ∀ v : V, IntegrableOn (fun x ↦ p x * (D v x).trace) Ω)
    (hlsc : LowerSemicontinuous (stokesFieldEnergy Ω D j p Φ))
    (hcoerc : TauCeti.IsNormCoercive (fun v ↦ (stokesFieldEnergy Ω D j p Φ v : EReal))) :
    ∃! u₀ : V, u₀ ∈ (Set.univ : Set V) ∧ IsMinOn (stokesFieldEnergy Ω D j p Φ) Set.univ u₀ :=
  TauCeti.existsUnique_isMinOn_of_strictConvexOn hV Set.univ_nonempty isClosed_univ
    (strictConvexOn_stokesFieldEnergy hD_symm hD_inj hj_strict hj_min0 hΦ_concave hint_j hint_p)
    (hlsc.lowerSemicontinuousOn Set.univ)
    (Or.inr (TauCeti.isNormCoerciveOn_univ.mpr hcoerc))

/-- For any convex function `F : V → ℝ` with directional derivatives `d u v` at `ε = 0`, `u` is a
global minimizer iff `d u v = 0` for all `v : V`. -/
theorem isMinOn_univ_iff_forall_hasDerivAt_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F : V → ℝ} (hF : ConvexOn ℝ Set.univ F) {d : V → V → ℝ}
    (hd : ∀ u v : V, HasDerivAt (fun ε : ℝ ↦ F (u + ε • v)) (d u v) 0) (u : V) :
    IsMinOn F Set.univ u ↔ ∀ v : V, d u v = 0 := by
  constructor
  · intro hmin v
    have hloc : IsLocalMin (fun ε : ℝ ↦ F (u + ε • v)) 0 := Filter.Eventually.of_forall fun ε ↦ by
      change F (u + (0 : ℝ) • v) ≤ F (u + ε • v)
      simpa only [zero_smul, add_zero] using isMinOn_iff.mp hmin (u + ε • v) (mem_univ _)
    exact hloc.hasDerivAt_eq_zero (hd u v)
  · intro hcrit
    refine isMinOn_iff.mpr fun w _ ↦ ?_
    let v : V := w - u
    let g : ℝ → ℝ := fun ε ↦ F (u + ε • v)
    have hslope : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (g ε - g 0) / ε ≤ g 1 - g 0 := fun ε hε hε1 ↦ by
      have hcomb : u + ε • v = (1 - ε) • u + ε • w := by
        dsimp only [v]; rw [sub_smul, smul_sub, one_smul]; abel
      have hc := hF.2 (mem_univ u) (mem_univ w) (sub_nonneg.mpr hε1) hε.le (by ring)
      rw [← hcomb] at hc
      have hle : g ε ≤ (1 - ε) * g 0 + ε * g 1 := by
        change F (u + ε • v) ≤ (1 - ε) * F (u + (0 : ℝ) • v) + ε * F (u + (1 : ℝ) • v)
        simpa only [zero_smul, add_zero, one_smul, v, add_sub_cancel, smul_eq_mul] using hc
      exact (div_le_iff₀ hε).mpr (by linarith)
    have hlim : Tendsto (fun ε : ℝ ↦ (g ε - g 0) / ε) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        (((hcrit v) ▸ hd u v).hasDerivWithinAt (s := Set.univ))
      have hmap : Tendsto (fun x : ℝ ↦ x) (𝓝[Set.Ioi 0] 0) (𝓝[Set.univ \ {0}] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ⟨mem_univ x, ne_of_gt hx⟩)
      refine (h1.comp hmap).congr' (Eventually.of_forall fun ε ↦ ?_)
      simp [slope, vsub_eq_sub, sub_zero, div_eq_inv_mul, g]
    have hle : (0 : ℝ) ≤ g 1 - g 0 := le_of_tendsto hlim <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
        ε hε0 hε1
      exact hslope ε hε0 (le_of_lt hε1)
    have hg1 : g 1 = F w := by simp [g, v]
    have hg0' : g 0 = F u := by simp [g]
    linarith

/-- **Variational equivalence between minimizing `stokesFieldEnergy` and solving the weak Stokes
equation** (`c = 2`, `∂_2 j = 2 ψ₂ |dev|`). -/
theorem isMinOn_stokesFieldEnergy_iff_weakStokes {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {D : V →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)}
    {j : ℝ × ℝ → ℝ} {ψ₁ ψ₂ : ℝ × ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : V → ℝ}
    {Φ' : V → V → ℝ}
    (hconv : ConvexOn ℝ Set.univ (stokesFieldEnergy Ω D j p Φ))
    (hderiv : ∀ u v : V, HasDerivAt (fun ε : ℝ ↦ stokesFieldEnergy Ω D j p Φ (u + ε • v))
      ((∫ x in Ω, doubleContract2 (cauchyStress2 (p x) (isotropicModel2 ψ₁ ψ₂) (D u x)) (D v x)) -
        Φ' u v) 0) (u : V) :
    IsMinOn (stokesFieldEnergy Ω D j p Φ) Set.univ u ↔
      ∀ v : V, (∫ x in Ω, doubleContract2 (cauchyStress2 (p x) (isotropicModel2 ψ₁ ψ₂) (D u x))
        (D v x)) = Φ' u v := by
  rw [isMinOn_univ_iff_forall_hasDerivAt_zero hconv hderiv u]
  exact forall_congr' fun _ ↦ sub_eq_zero

end StrictConvexityAndDirectMethod

end Papers.arxiv_2511_10452
