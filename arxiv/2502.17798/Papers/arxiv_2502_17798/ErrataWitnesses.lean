/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17798.CoupledSigmoid

import Papers.arxiv_2502_17798.CoupledLinear
import Papers.arxiv_2502_17798.SingleCellBenchmarks
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Source-Discrepancy Witnesses for `arXiv:2502.17798`

Constructive Lean 4 counterexamples and boundary witnesses on genuine biophysical carriers
(`DMLParams.Positive`, `IsEq2D`, `IsSymmEq4DLinear`, `IsSymmEq4DSigmoid`,
`Matrix.IsMatignonStable`, `ODE.IsLocallyAsymptoticallyStable`, `ODE.IsLyapunovStable`)
documenting every mathematical discrepancy recorded in `## Formalization Notes` of
`Papers/arxiv_2502_17798/README.md`:

1. **`thm:EqStab2D` (`main.tex:312-320`)**:
   - `thmEqStab2D_printed_radicand_neg`: for any `p : DMLParams` with `0 < p.γ` and any `x`, the
     printed condition `(i)` (`x*(2 - 3 x) - γ > 0`) forces the printed radicand `-γ - x*(2 - 3 x)`
     in `(ii)` to satisfy `-γ - x*(2 - 3 x) < -2 γ < 0`.
   - `thmEqStab2D_printed_not_sufficient`: with `p = ⟨1 / 1000, 1, 3 / 10⟩` (`p.Positive`),
     `x* = 1 / 3`, `I = IInf p (1 / 3)`, and `β = 1`, `IsEq2D p I ![x*, yInf p x*]` and both
     printed conditions hold (under real square-root totalization), yet `delta2D p x* < 0`, so
     `dml2DJacobian p x*` is a `MatignonSaddle 1` and `¬ ODE.IsLyapunovStable (dml2DField p I)`.
   - `thmEqStab2D_printed_not_necessary`: with `p = DMLParams.paperDefault`, `x* = 0`, and
     `I = IInf p 0`, `IsEq2D p I ![0, yInf p 0]` is `IsMatignonStable β` for all `β ∈ [0, 1]` and
     `ODE.IsLocallyAsymptoticallyStable (dml2DField p I)`, yet printed `(i)` fails (`-0.3 > 0`).
2. **`thm:EqUnstab2D` (`main.tex:326-337`)**:
   - `thmEqUnstab2D_branch_counterexample`: at `p = DMLParams.paperDefault` and `I = 0.011`,
     `0.011 ∈ Ioo I_min I_max` (`exists_twoExtremaData_paperDefault`), yet there exists an outer
     equilibrium `u₀` with `u₀ 0 ∈ (-0.03, -0.025)` satisfying `tau2D < 0` and `delta2D > 0`, which
     is `IsMatignonStable β` for all `β ∈ [0, 1]` and `ODE.IsLocallyAsymptoticallyStable` at
     `β = 1`; also `IInfDeriv2 DMLParams.paperDefault (1 / 4) > 0` contradicts the proof claim
     `d²I_∞/dx² < 0` on the middle branch (`main.tex:334`).
3. **Section 5, first unnumbered theorem (`main.tex:490-506`)**:
   - `symmEq4DLinear_printed_not_sufficient`: with `p = DMLParams.paperDefault`, `θ = 0.001 > 0`,
     `x* = 1 / 3`, `I = IInf p (1 / 3)`, and `β = 0.99` (also `β = 1`), `IsSymmEq4DLinear` and
     printed `(i)–(iii)` hold strictly, yet `τ⁺ = 1 / 30 > 2 √(δ⁺) cos (0.99 π / 2)` so
     `¬ IsMatignonStable 0.99` (and `¬ IsMatignonStable 1`).
4. **Section 5, sigmoidal stability characterization (`main.tex:678-682`)**:
   - `symmEq4DSigmoid_printed_not_necessary`: with `p = ⟨1 / 100, 5, 3 / 10⟩` (`p.Positive`),
     `σ = 0.001 > 0`, `λ = 10 > 0`, `q = -0.25`, `v_s = 2 > 0.1 = x*`, `I = IInfSigmoid ... 0.1`,
     and `β = 1`, `IsSymmEq4DSigmoid` holds and `dml4DSigmoidJacobian` is `IsMatignonStable β`
     for all `β ∈ [0, 1]`, yet printed `(ii)` (`S⁺(x*) < 2 √(α A exp (α x*) - γ S⁺) cos (π / 2)`)
     fails (`S⁺(0.1) > 0.16 > 0`).
5. **Section 5, sigmoidal `β*` reduction remark (`main.tex:692`)**:
   - `betaStar4DSigmoid_eq_betaStar2D_at_positive_coupling`: at `p = DMLParams.paperDefault`,
     `x* = 0.4`, `q = 0.4`, `λ = 1 > 0`, `v_s = 2.4 > x*`, `σ = 0.001 > 0`, and
     `I = IInfSigmoid ... 0.4`, `IsSymmEq4DSigmoid` holds and
     `betaStar4DSigmoid = betaStar2D` even though `σ > 0`.

## Source correspondence

* `Papers/arxiv_2502_17798/README.md` (`## Formalization Notes`) and
  `main.tex`
  (`thm:EqStab2D`, `thm:EqUnstab2D`, `main.tex:490-506`, `main.tex:678-682`, `main.tex:692`).
-/

public section

namespace Papers.arxiv_2502_17798

open Matrix Set

/-! ### 1. Note 1: `thm:EqStab2D` (`main.tex:312-320`) -/

section Note1EqStab2D

/-- For any positive decay rate `γ > 0`, printed condition `(i)` (`x*(2 - 3 x*) - γ > 0`) forces
the printed radicand `-γ - x*(2 - 3 x*)` in `(ii)` (`main.tex:317`) to be strictly negative
(`< -2 γ < 0`). -/
theorem thmEqStab2D_printed_radicand_neg {p : DMLParams} (hγ : 0 < p.γ) {x : ℝ}
    (h1 : 0 < x * (2 - 3 * x) - p.γ) :
    -p.γ - x * (2 - 3 * x) < -2 * p.γ ∧ -p.γ - x * (2 - 3 * x) < 0 := by
  exact ⟨by linarith, by linarith⟩

/-- **Non-sufficiency of printed `thm:EqStab2D` (`main.tex:312-320`)**: for
`p = ⟨1 / 1000, 1, 3 / 10⟩` (`p.Positive`), `x* = 1 / 3`, `I = IInf p (1 / 3)`, and `β = 1`,
`![x*, yInf p x*]` is an equilibrium satisfying printed `(i)` and `(ii)` (even under totalized
real square root), yet `delta2D p x* < 0`, so the Jacobian is a Matignon saddle and the equilibrium
is not Lyapunov-stable for `dml2DField p I`. -/
theorem thmEqStab2D_printed_not_sufficient :
    let p : DMLParams := ⟨1 / 1000, 1, 3 / 10⟩
    let x : ℝ := 1 / 3
    let I : ℝ := IInf p x
    let β : ℝ := 1
    p.Positive ∧
      IsEq2D p I ![x, yInf p x] ∧
      x * (2 - 3 * x) - p.γ > 0 ∧
      -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) <
        2 * Real.sqrt (-p.γ - x * (2 - 3 * x)) * Real.cos (β * Real.pi / 2) ∧
      delta2D p x < 0 ∧
      (dml2DJacobian p x).IsMatignonSaddle β ∧
      ¬ (dml2DJacobian p x).IsMatignonStable β ∧
      ¬ ODE.IsLyapunovStable (dml2DField p I) ![x, yInf p x] := by
  intro p x I β
  have hp : p.Positive := by
    simp only [DMLParams.positive_def, p]
    norm_num
  have heq : IsEq2D p I ![x, yInf p x] :=
    (isEq2D_iff_IInf hp.2.2.ne' I _).mpr ⟨rfl, rfl⟩
  have h1 : x * (2 - 3 * x) - p.γ > 0 := by
    simp only [p, x]
    norm_num
  have hexp : Real.exp (1 / 3 : ℝ) < 2 := by
    have h4 := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  have hδ : delta2D p x < 0 := by
    simp only [delta2D_def, p, x]
    norm_num at hexp ⊢
    linarith
  have hcos_zero : Real.cos (β * Real.pi / 2) = 0 := by
    simp [β, Real.cos_pi_div_two]
  have h2 :
      -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) <
        2 * Real.sqrt (-p.γ - x * (2 - 3 * x)) * Real.cos (β * Real.pi / 2) := by
    rw [hcos_zero, mul_zero]
    simpa [delta2D_def] using hδ
  have hdet_neg : (dml2DJacobian p x).det < 0 := by rwa [det_dml2DJacobian]
  have hsad : (dml2DJacobian p x).IsMatignonSaddle β :=
    Matrix.isMatignonSaddle_fin_two_of_det_neg hdet_neg (by norm_num [β])
  have hc1 : ContDiffAt ℝ 1 (dml2DField p I) ![x, yInf p x] := by
    have hpi : ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ dml2DField p I v i) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · change ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ dml2DField p I v 0)
        simp only [dml2DField_zero]; fun_prop
      · change ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ dml2DField p I v 1)
        simp only [dml2DField_one]; fun_prop
    exact hpi.contDiffAt
  have hnot_lya : ¬ ODE.IsLyapunovStable (dml2DField p I) ![x, yInf p x] :=
    ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg heq hc1
      (hasFDerivAt_dml2DField p I ![x, yInf p x]) hdet_neg
  exact ⟨hp, heq, h1, h2, hδ, hsad, hsad.not_isMatignonStable, hnot_lya⟩

/-- **Non-necessity of printed `thm:EqStab2D` (`main.tex:312-320`)**: for
`p = DMLParams.paperDefault`, `x* = 0`, and `I = IInf p 0 = 0.0041 / 0.3`, `![0, yInf p 0]` is an
equilibrium that is Matignon-stable for every `β ∈ [0, 1]` and locally asymptotically stable at
`β = 1`, yet fails printed condition `(i)` (`-0.3 > 0`). -/
theorem thmEqStab2D_printed_not_necessary :
    let p := DMLParams.paperDefault
    let x : ℝ := 0
    let I : ℝ := IInf p x
    IsEq2D p I ![x, yInf p x] ∧
      tau2D p x < 0 ∧
      0 < delta2D p x ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1, (dml2DJacobian p x).IsMatignonStable β) ∧
      ODE.IsLocallyAsymptoticallyStable (dml2DField p I) ![x, yInf p x] ∧
      ¬ (x * (2 - 3 * x) - p.γ > 0) := by
  intro p x I
  have hp := DMLParams.paperDefault_positive
  have heq : IsEq2D p I ![x, yInf p x] :=
    (isEq2D_iff_IInf hp.2.2.ne' I _).mpr ⟨rfl, rfl⟩
  have hτ : tau2D p x < 0 := by
    simp only [tau2D_def, p, DMLParams.paperDefault_def, x]
    norm_num
  have hδ : 0 < delta2D p x := by
    simp only [delta2D_def, p, DMLParams.paperDefault_def, x]
    norm_num
  have hstab : ∀ β ∈ Set.Icc (0 : ℝ) 1, (dml2DJacobian p x).IsMatignonStable β := fun β hβ ↦
    Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
      (by simpa [det_dml2DJacobian] using hδ)
      (by simpa [trace_dml2DJacobian] using hτ) hβ
  have hlas : ODE.IsLocallyAsymptoticallyStable (dml2DField p I) ![x, yInf p x] :=
    isLocallyAsymptoticallyStable_dml2DField heq hτ hδ
  have hfail : ¬ (x * (2 - 3 * x) - p.γ > 0) := by
    simp only [p, DMLParams.paperDefault_def, x]
    norm_num
  exact ⟨heq, hτ, hδ, hstab, hlas, hfail⟩

end Note1EqStab2D

/-! ### 2. Note 2: `thm:EqUnstab2D` (`main.tex:326-337`) -/

section Note2EqUnstab2D

private lemma exp_bounds_erratum2_005 :
    (1.26 : ℝ) < Real.exp (5.276 * 0.05) := by
  have h1 := Real.add_one_le_exp (5.276 * (0.05 : ℝ))
  linarith

private lemma exp_bounds_erratum2_0286 :
    Real.exp (5.276 * 0.286) < (4.53 : ℝ) := by
  have h1 : 5.276 * (0.286 : ℝ) ≤ 1.51 := by norm_num
  have h4 := Real.exp_bound (x := (1.51 / 2 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  have hpow : Real.exp (1.51 : ℝ) = (Real.exp (1.51 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [abs_le] at h4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h4
  have hp2 : (Real.exp (1.51 / 2 : ℝ)) ^ 2 ≤ (2.128 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
  rw [← hpow] at hp2
  exact (Real.exp_le_exp.mpr h1).trans_lt (by linarith)

private lemma exp_bounds_erratum2_neg003 :
    Real.exp (5.276 * (-0.03)) < (0.87 : ℝ) := by
  have hpos : (1.158 : ℝ) < Real.exp (5.276 * (0.03 : ℝ)) := by
    have h1 := Real.add_one_le_exp (5.276 * (0.03 : ℝ))
    linarith
  have hneg : Real.exp (5.276 * (-0.03 : ℝ)) = (Real.exp (5.276 * (0.03 : ℝ)))⁻¹ := by
    rw [mul_neg, Real.exp_neg]
  rw [hneg]
  have hinv : (Real.exp (5.276 * (0.03 : ℝ)))⁻¹ < 1 / 1.158 := by
    rw [one_div]
    exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hpos
  linarith

private lemma exp_bounds_erratum2_neg0025 :
    (0.868 : ℝ) < Real.exp (5.276 * (-0.025)) := by
  have h1 := Real.add_one_le_exp (5.276 * (-0.025 : ℝ))
  norm_num at h1
  linarith

/-- **Counterexample to `thm:EqUnstab2D` (`main.tex:326-337`)**: for `p = DMLParams.paperDefault`
and `I = 0.011`, `0.011 ∈ Ioo (IInf p e.xMin) (IInf p e.xMax)`, so the system is in the
three-equilibrium regime `I ∈ (I_min, I_max)` (Figure 2(e)), yet the left outer equilibrium
`u₀ = ![x₀, yInf p x₀]` (`x₀ ∈ (-0.03, -0.025)`) has `tau2D < 0` and `delta2D > 0`, making it
Matignon-stable for every `β ∈ [0, 1]` and locally asymptotically stable at `β = 1`. Moreover,
`IInfDeriv2 p (1 / 4) > 0` refutes the proof claim `d²I_∞/dx² < 0` (`main.tex:334`). -/
theorem thmEqUnstab2D_branch_counterexample :
    ∃ e : TwoExtremaData DMLParams.paperDefault,
      (0.011 : ℝ) ∈ Ioo (IInf DMLParams.paperDefault e.xMin)
          (IInf DMLParams.paperDefault e.xMax) ∧
      (∃ u₀ : Fin 2 → ℝ, u₀ 0 ∈ Ioo (-0.03) (-0.025) ∧
        IsEq2D DMLParams.paperDefault 0.011 u₀ ∧
        tau2D DMLParams.paperDefault (u₀ 0) < 0 ∧
        0 < delta2D DMLParams.paperDefault (u₀ 0) ∧
        (∀ β ∈ Set.Icc (0 : ℝ) 1,
          (dml2DJacobian DMLParams.paperDefault (u₀ 0)).IsMatignonStable β) ∧
        ODE.IsLocallyAsymptoticallyStable (dml2DField DMLParams.paperDefault 0.011) u₀) ∧
      (IInf DMLParams.paperDefault (1 / 4) ∈
          Ioo (IInf DMLParams.paperDefault e.xMin) (IInf DMLParams.paperDefault e.xMax) ∧
        IInfDeriv DMLParams.paperDefault (1 / 4) < 0 ∧
        0 < IInfDeriv2 DMLParams.paperDefault (1 / 4)) := by
  have hp := DMLParams.paperDefault_positive
  obtain ⟨e, he_max, he_min⟩ := exists_twoExtremaData_paperDefault
  have hI_005 : (0.011 : ℝ) < IInf DMLParams.paperDefault 0.05 := by
    have hexp := exp_bounds_erratum2_005
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num at hexp ⊢
    linarith
  have hI_0286 : IInf DMLParams.paperDefault 0.286 < (0.011 : ℝ) := by
    have hexp := exp_bounds_erratum2_0286
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num at hexp ⊢
    linarith
  have h005_le : IInf DMLParams.paperDefault 0.05 ≤ IInf DMLParams.paperDefault e.xMax := by
    rcases le_or_gt (0.05 : ℝ) e.xMax with h | h
    · exact (e.strictMonoOn_IInf_left hp).monotoneOn (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
    · exact (e.strictAntiOn_IInf_middle hp).antitoneOn ⟨le_rfl, e.xMax_lt_xMin.le⟩
        ⟨h.le, (show (0.05 : ℝ) ≤ e.xMin by linarith [he_min.1])⟩ h.le
  have heMin_le_0286 : IInf DMLParams.paperDefault e.xMin ≤ IInf DMLParams.paperDefault 0.286 := by
    rcases le_or_gt e.xMin (0.286 : ℝ) with h | h
    · exact (e.strictMonoOn_IInf_right hp).monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    · exact (e.strictAntiOn_IInf_middle hp).antitoneOn
        ⟨(show e.xMax ≤ (0.286 : ℝ) by linarith [he_max.2]), h.le⟩
        ⟨e.xMax_lt_xMin.le, le_rfl⟩ h.le
  have h011_mem :
      (0.011 : ℝ) ∈ Ioo (IInf DMLParams.paperDefault e.xMin)
        (IInf DMLParams.paperDefault e.xMax) :=
    ⟨lt_of_le_of_lt heMin_le_0286 hI_0286, lt_of_lt_of_le hI_005 h005_le⟩
  have hI_neg003 : IInf DMLParams.paperDefault (-0.03) < (0.011 : ℝ) := by
    have hexp := exp_bounds_erratum2_neg003
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num at hexp ⊢
    linarith
  have hI_neg0025 : (0.011 : ℝ) < IInf DMLParams.paperDefault (-0.025) := by
    have hexp := exp_bounds_erratum2_neg0025
    simp only [IInf_def, DMLParams.paperDefault_def]
    norm_num at hexp ⊢
    linarith
  obtain ⟨x₀, hx₀Icc, hx₀eq⟩ := intermediate_value_Icc (by norm_num : (-0.03 : ℝ) ≤ -0.025)
    ((continuous_IInf DMLParams.paperDefault).continuousOn.mono (subset_univ _))
    ⟨hI_neg003.le, hI_neg0025.le⟩
  have hx₀_Ioo : x₀ ∈ Ioo (-0.03 : ℝ) (-0.025) :=
    ⟨lt_of_le_of_ne hx₀Icc.1 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith,
     lt_of_le_of_ne hx₀Icc.2 fun h ↦ by
        have hx := congrArg (IInf DMLParams.paperDefault) h
        linarith⟩
  let u₀ : Fin 2 → ℝ := ![x₀, yInf DMLParams.paperDefault x₀]
  have hu0_eq : u₀ 0 = x₀ := rfl
  have heq_u0 : IsEq2D DMLParams.paperDefault 0.011 u₀ :=
    (isEq2D_iff_IInf hp.2.2.ne' 0.011 u₀).mpr ⟨rfl, hx₀eq⟩
  have hxquad_neg : x₀ * (2 - 3 * x₀) < 0 := by
    have h1 : x₀ < 0 := by linarith [hx₀_Ioo.2]
    have h2 : 0 < 2 - 3 * x₀ := by linarith [hx₀_Ioo.2]
    exact mul_neg_of_neg_of_pos h1 h2
  have hτ_u0 : tau2D DMLParams.paperDefault (u₀ 0) < 0 := by
    rw [tau2D_def, hu0_eq]
    linarith [hp.2.2]
  have hδ_u0 : 0 < delta2D DMLParams.paperDefault (u₀ 0) := by
    rw [delta2D_def, hu0_eq]
    have hexp_pos : 0 < DMLParams.paperDefault.α * DMLParams.paperDefault.A *
        Real.exp (DMLParams.paperDefault.α * x₀) := by
      have := hp.1
      have := hp.2.1
      positivity
    nlinarith [hp.2.2]
  have hstab_u0 : ∀ β ∈ Set.Icc (0 : ℝ) 1,
      (dml2DJacobian DMLParams.paperDefault (u₀ 0)).IsMatignonStable β := fun β hβ ↦
    Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
      (by simpa [det_dml2DJacobian] using hδ_u0)
      (by simpa [trace_dml2DJacobian] using hτ_u0) hβ
  have hlas_u0 : ODE.IsLocallyAsymptoticallyStable (dml2DField DMLParams.paperDefault 0.011) u₀ :=
    isLocallyAsymptoticallyStable_dml2DField heq_u0 hτ_u0 hδ_u0
  have hq_mem_x : (1 / 4 : ℝ) ∈ Ioo e.xMax e.xMin := ⟨he_max.2, he_min.1⟩
  have hq_mem_I :
      IInf DMLParams.paperDefault (1 / 4) ∈
        Ioo (IInf DMLParams.paperDefault e.xMin) (IInf DMLParams.paperDefault e.xMax) :=
    ⟨(e.strictAntiOn_IInf_middle hp) ⟨hq_mem_x.1.le, hq_mem_x.2.le⟩
        ⟨e.xMax_lt_xMin.le, le_rfl⟩ hq_mem_x.2,
     (e.strictAntiOn_IInf_middle hp) ⟨le_rfl, e.xMax_lt_xMin.le⟩
        ⟨hq_mem_x.1.le, hq_mem_x.2.le⟩ hq_mem_x.1⟩
  have hq_d1 : IInfDeriv DMLParams.paperDefault (1 / 4) < 0 :=
    e.IInfDeriv_neg_between hp hq_mem_x
  have hq_d2 : 0 < IInfDeriv2 DMLParams.paperDefault (1 / 4) := by
    have hexp_gt : (2.31 : ℝ) < Real.exp (5.276 * (1 / 4 : ℝ)) := by
      have h1 := Real.add_one_le_exp (5.276 * (1 / 4 : ℝ))
      linarith
    simp only [IInfDeriv2_def, DMLParams.paperDefault_def]
    norm_num at hexp_gt ⊢
    linarith
  exact ⟨e, h011_mem, ⟨u₀, hx₀_Ioo, heq_u0, hτ_u0, hδ_u0, hstab_u0, hlas_u0⟩,
    ⟨hq_mem_I, hq_d1, hq_d2⟩⟩

end Note2EqUnstab2D

/-! ### 3. Note 3: Section 5 First Unnumbered Theorem (`main.tex:490-506`) -/

section Note3Linear4D

private lemma exp_bounds_erratum3_third :
    (5.7 : ℝ) < Real.exp (5.276 * (1 / 3 : ℝ)) ∧ Real.exp (5.276 * (1 / 3 : ℝ)) < (5.9 : ℝ) := by
  have h1 : (1.758 : ℝ) ≤ 5.276 * (1 / 3 : ℝ) := by norm_num
  have h2 : 5.276 * (1 / 3 : ℝ) ≤ (1.759 : ℝ) := by norm_num
  have hlo : (5.7 : ℝ) < Real.exp (1.758 : ℝ) := by
    have hpow : Real.exp (1.758 : ℝ) = (Real.exp (1.758 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hterm := Real.sum_le_exp_of_nonneg (x := (1.758 / 2 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
    have hp2 : (2.39 : ℝ) ^ 2 ≤ (Real.exp (1.758 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [← hpow] at hp2
    nlinarith
  have hhi : Real.exp (1.759 : ℝ) < (5.9 : ℝ) := by
    have h4 := Real.exp_bound (x := (1.759 / 2 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    have hpow : Real.exp (1.759 : ℝ) = (Real.exp (1.759 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [abs_le] at h4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h4
    have hp2 : (Real.exp (1.759 / 2 : ℝ)) ^ 2 ≤ (2.415 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 2
    rw [← hpow] at hp2
    nlinarith
  exact ⟨hlo.trans_le (Real.exp_le_exp.mpr h1), (Real.exp_le_exp.mpr h2).trans_lt hhi⟩

/-- **Non-sufficiency of printed Theorem 1 of Section 5 (`main.tex:490-506`)**: for
`p = DMLParams.paperDefault`, `θ = 0.001 > 0`, `x* = 1 / 3`, `I = IInf p (1 / 3)`, and `β = 0.99`
(the same failure holds at `β = 1`), `(x*, y*, x*, y*)` is a symmetric equilibrium satisfying
all three printed conditions `(i)–(iii)` with `-γ x*(2 - 3 x*)` on the left-hand sides, yet
`tau4DLinearPlus p x* = 1 / 30 > 2 √(delta4DLinearPlus p x*) cos (0.99 π / 2)` so
`dml4DLinearJacobian p θ x*` is not Matignon-stable at `β = 0.99` (or `β = 1`). -/
theorem symmEq4DLinear_printed_not_sufficient :
    let p := DMLParams.paperDefault
    let θ : ℝ := 0.001
    let x : ℝ := 1 / 3
    let I : ℝ := IInf p x
    let β : ℝ := 0.99
    0 < θ ∧
      IsSymmEq4DLinear p I θ x (yInf p x) ∧
      -p.γ * (x * (2 - 3 * x)) > -(p.α * p.A * Real.exp (p.α * x)) ∧
      -p.γ * (x * (2 - 3 * x)) <
        2 * Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x)) *
          Real.cos (β * Real.pi / 2) ∧
      -p.γ * (x * (2 - 3 * x)) <
        2 * (θ + Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) +
          2 * θ * p.γ) * Real.cos (β * Real.pi / 2)) ∧
      ¬ (dml4DLinearJacobian p θ x).IsMatignonStable β ∧
      ¬ (dml4DLinearJacobian p θ x).IsMatignonStable 1 := by
  intro p θ x I β
  have hp := DMLParams.paperDefault_positive
  have hexp := exp_bounds_erratum3_third
  have h1 : -p.γ * (x * (2 - 3 * x)) > -(p.α * p.A * Real.exp (p.α * x)) := by
    simp only [p, DMLParams.paperDefault_def, x]
    norm_num at hexp ⊢
    linarith
  have hδp_lo : (0.023 : ℝ) < delta4DLinearPlus p x := by
    simp only [delta4DLinearPlus_def, delta2D_def, p, DMLParams.paperDefault_def, x]
    norm_num at hexp ⊢
    linarith
  have hδp_hi : delta4DLinearPlus p x < (0.03 : ℝ) := by
    simp only [delta4DLinearPlus_def, delta2D_def, p, DMLParams.paperDefault_def, x]
    norm_num at hexp ⊢
    linarith
  have hδm_pos : 0 < delta4DLinearMinus p θ x := by
    rw [delta4DLinearMinus_eq]
    have : 0 ≤ 2 * θ * p.γ := by
      have := hp.2.2
      positivity
    linarith
  have hcos_pos : 0 < Real.cos (β * Real.pi / 2) := by
    have hpi := Real.pi_pos
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
  have hcos_lt : Real.cos (β * Real.pi / 2) < (0.016 : ℝ) := by
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    rw [show β * Real.pi / 2 = Real.pi / 2 - 0.005 * Real.pi by dsimp [β]; ring,
      Real.cos_pi_div_two_sub]
    have hle := Real.sin_le (by positivity : 0 ≤ (0.005 : ℝ) * Real.pi)
    linarith
  have hlhs_neg : -p.γ * (x * (2 - 3 * x)) < 0 := by
    simp only [p, DMLParams.paperDefault_def, x]
    norm_num
  have h2 :
      -p.γ * (x * (2 - 3 * x)) <
        2 * Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x)) *
          Real.cos (β * Real.pi / 2) := by
    have hrhs : 0 ≤
        2 * Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x)) *
          Real.cos (β * Real.pi / 2) :=
      mul_nonneg (by positivity) hcos_pos.le
    exact hlhs_neg.trans_le hrhs
  have h3 :
      -p.γ * (x * (2 - 3 * x)) <
        2 * (θ + Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) +
          2 * θ * p.γ) * Real.cos (β * Real.pi / 2)) := by
    have hrhs : 0 ≤
        2 * (θ + Real.sqrt (-p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) +
          2 * θ * p.γ) * Real.cos (β * Real.pi / 2)) := by
      have : 0 ≤ θ := by norm_num [θ]
      exact mul_nonneg (by norm_num) (add_nonneg this (mul_nonneg (Real.sqrt_nonneg _) hcos_pos.le))
    exact hlhs_neg.trans_le hrhs
  have hτ_val : tau4DLinearPlus p x = 1 / 30 := by
    simp only [tau4DLinearPlus_def, tau2D_def, p, DMLParams.paperDefault_def, x]
    norm_num
  have hsqrt_hi : Real.sqrt (delta4DLinearPlus p x) < 0.2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hnot_99 : ¬ (dml4DLinearJacobian p θ x).IsMatignonStable β := by
    rw [isMatignonStable_dml4DLinearJacobian_iff_kaslik p θ x ⟨by norm_num [β], by norm_num [β]⟩]
    rintro ⟨⟨_, hlt⟩, _⟩
    have h1 : 2 * Real.sqrt (delta4DLinearPlus p x) * Real.cos (β * Real.pi / 2) <
        2 * 0.2 * 0.016 := by
      gcongr
    linarith
  have hnot_1 : ¬ (dml4DLinearJacobian p θ x).IsMatignonStable 1 := by
    rw [isMatignonStable_dml4DLinearJacobian_iff_kaslik p θ x ⟨by norm_num, by norm_num⟩]
    rintro ⟨⟨_, hlt⟩, _⟩
    have hpi2 : Real.cos (1 * Real.pi / 2) = 0 := by simp [Real.cos_pi_div_two]
    rw [hpi2, mul_zero] at hlt
    linarith
  exact ⟨by norm_num [θ], (isSymmEq4DLinear_iff_IInf hp.2.2.ne' I θ x _).mpr ⟨rfl, rfl⟩,
    h1, h2, h3, hnot_99, hnot_1⟩

end Note3Linear4D

/-! ### 4. Note 4 & Section 5 Sigmoidal Remarks (`main.tex:678-692`) -/

section Note4Sigmoid4D

/-- **Non-necessity of printed sigmoidal stability conditions (`main.tex:678-682`)**: for
`p = ⟨1 / 100, 5, 3 / 10⟩` (`p.Positive`), `σ = 0.001 > 0`, `λ = 10 > 0`, `q = -0.25`, `v_s = 2`,
`x* = 0.1`, `I = IInfSigmoid ... x*`, and `β = 1`, `(x*, y*, x*, y*)` is a symmetric equilibrium
that is Matignon-stable for every `β ∈ [0, 1]`, yet fails the printed inequality `(ii)`
(`S⁺(x*) < 2 √(...) cos (π / 2) = 0`) because `-γ` was omitted on the left-hand side. -/
theorem symmEq4DSigmoid_printed_not_necessary :
    let p : DMLParams := ⟨1 / 100, 5, 3 / 10⟩
    let σ : ℝ := 0.001
    let lam : ℝ := 10
    let q : ℝ := -0.25
    let vs : ℝ := 2
    let x : ℝ := 0.1
    let I : ℝ := IInfSigmoid p σ lam q vs x
    p.Positive ∧
      0 < σ ∧ 0 < lam ∧ x < vs ∧
      IsSymmEq4DSigmoid p I σ lam q vs x (yInf p x) ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1, (dml4DSigmoidJacobian p σ lam q vs x).IsMatignonStable β) ∧
      ¬ (sigmoidS σ lam q vs x 1 <
          2 * Real.sqrt (p.α * p.A * Real.exp (p.α * x) - p.γ * sigmoidS σ lam q vs x 1) *
            Real.cos (1 * Real.pi / 2)) := by
  intro p σ lam q vs x I
  have hp : p.Positive := by
    simp only [DMLParams.positive_def, p]
    norm_num
  have hsig_pos : 0 < sigmoidCoupling lam q x := by
    rw [sigmoidCoupling_eq]
    positivity
  have hsig_lt : sigmoidCoupling lam q x < 1 := by
    rw [sigmoidCoupling_eq]
    have : 0 < Real.exp (-lam * (x - q)) := Real.exp_pos _
    rw [div_lt_one (by linarith)]
    linarith
  have hder_nn : 0 ≤ sigmoidDerivR lam q x := sigmoidDerivR_nonneg (by norm_num [lam]) q x
  have hder_ub : sigmoidDerivR lam q x ≤ 2.5 := by
    rw [sigmoidDerivR_eq_sigmoid]
    have h1 : Real.sigmoid (lam * (x - q)) * (1 - Real.sigmoid (lam * (x - q))) ≤ 1 / 4 := by
      have : 0 ≤ (Real.sigmoid (lam * (x - q)) - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have hlam : lam = 10 := rfl
    rw [hlam]
    linarith
  have hxquad : x * (2 - 3 * x) = 0.17 := by norm_num [x]
  have hσs_lt : σ * sigmoidCoupling lam q x < 0.001 := by
    have h1 : σ * sigmoidCoupling lam q x < σ * 1 :=
      mul_lt_mul_of_pos_left hsig_lt (by norm_num [σ])
    simpa [σ] using h1
  have hσs_pos : 0 < σ * sigmoidCoupling lam q x := by
    have : (0 : ℝ) < σ := by norm_num [σ]
    positivity
  have hdiff_nn : 0 ≤ σ * (vs - x) * sigmoidDerivR lam q x := by
    have : 0 ≤ σ := by norm_num [σ]
    have : 0 ≤ vs - x := by norm_num [vs, x]
    positivity
  have hdiff_ub : σ * (vs - x) * sigmoidDerivR lam q x ≤ 0.00475 := by
    have hv : σ * (vs - x) = 0.0019 := by norm_num [σ, vs, x]
    rw [hv]
    linarith
  have hSp_lo : (0.16 : ℝ) < sigmoidS σ lam q vs x 1 := by
    rw [sigmoidS_def, one_mul, hxquad]
    have h1 : (0.16 : ℝ) < 0.17 - 0.001 := by norm_num
    have h2 : 0.17 - 0.001 < 0.17 - σ * sigmoidCoupling lam q x := sub_lt_sub_left hσs_lt 0.17
    exact (h1.trans h2).trans_le (le_add_of_nonneg_right hdiff_nn)
  have hSp_hi : sigmoidS σ lam q vs x 1 < (0.18 : ℝ) := by
    rw [sigmoidS_def, one_mul, hxquad]
    have h1 : 0.17 - σ * sigmoidCoupling lam q x < 0.17 := sub_lt_self 0.17 hσs_pos
    have h2 : 0.17 - σ * sigmoidCoupling lam q x + σ * (vs - x) * sigmoidDerivR lam q x <
        0.17 + 0.00475 := add_lt_add_of_lt_of_le h1 hdiff_ub
    exact h2.trans (by norm_num)
  have hSm_lo : (0.16 : ℝ) < sigmoidS σ lam q vs x (-1) := by
    rw [sigmoidS_def, hxquad, neg_one_mul]
    have h1 : (0.16 : ℝ) < (0.17 - 0.001) + (-0.00475) := by norm_num
    have h2 : (0.17 - 0.001) + (-0.00475) <
        (0.17 - σ * sigmoidCoupling lam q x) + -(σ * (vs - x) * sigmoidDerivR lam q x) :=
      add_lt_add_of_lt_of_le (sub_lt_sub_left hσs_lt 0.17) (neg_le_neg hdiff_ub)
    exact h1.trans h2
  have hSm_hi : sigmoidS σ lam q vs x (-1) < (0.18 : ℝ) := by
    rw [sigmoidS_def, hxquad, neg_one_mul]
    have h1 : 0.17 - σ * sigmoidCoupling lam q x < 0.17 := sub_lt_self 0.17 hσs_pos
    have h2 : (0.17 - σ * sigmoidCoupling lam q x) + -(σ * (vs - x) * sigmoidDerivR lam q x) <
        0.17 + 0 := add_lt_add_of_lt_of_le h1 (neg_nonpos.mpr hdiff_nn)
    exact h2.trans (by norm_num)
  have hexp_lo : (1.5 : ℝ) ≤ Real.exp (p.α * x) := by
    have ha : p.α * x = 0.5 := by norm_num [p, x]
    rw [ha]
    linarith [Real.add_one_le_exp (0.5 : ℝ)]
  have hbnd : (0.25 : ℝ) ≤ p.α * p.A * Real.exp (p.α * x) / p.γ := by
    have hcoeff : p.α * p.A * Real.exp (p.α * x) / p.γ = (1 / 6 : ℝ) * Real.exp (p.α * x) := by
      simp only [p]; ring
    rw [hcoeff]
    linarith
  have h1p : sigmoidS σ lam q vs x 1 < p.α * p.A * Real.exp (p.α * x) / p.γ :=
    lt_of_lt_of_le hSp_hi (by linarith only [hbnd])
  have h1m : sigmoidS σ lam q vs x (-1) < p.α * p.A * Real.exp (p.α * x) / p.γ :=
    lt_of_lt_of_le hSm_hi (by linarith only [hbnd])
  have hγval : p.γ = 0.3 := by simp only [p]; norm_num
  have h2p : sigmoidS σ lam q vs x 1 < p.γ := by
    rw [hγval]
    linarith only [hSp_hi]
  have h2m : sigmoidS σ lam q vs x (-1) < p.γ := by
    rw [hγval]
    linarith only [hSm_hi]
  have hstab := symmEq4DSigmoid_stable_all_orders hp.2.2 σ lam q vs x h1p h1m h2p h2m
  have hfail : ¬ (sigmoidS σ lam q vs x 1 <
      2 * Real.sqrt (p.α * p.A * Real.exp (p.α * x) - p.γ * sigmoidS σ lam q vs x 1) *
        Real.cos (1 * Real.pi / 2)) := by
    have hpi2 : Real.cos (1 * Real.pi / 2) = 0 := by simp [Real.cos_pi_div_two]
    rw [hpi2, mul_zero]
    exact not_lt_of_gt (lt_trans (by norm_num : (0 : ℝ) < 0.16) hSp_lo)
  exact ⟨hp, by norm_num [σ], by norm_num [lam], by norm_num [vs, x],
    (isSymmEq4DSigmoid_iff_IInfSigmoid hp.2.2.ne' I σ lam q vs x _).mpr ⟨rfl, rfl⟩,
    hstab, hfail⟩

/-- **Exact counterexample to the "`σ = 0` iff" claim for `\eqref{eq:betaStar4DChem}`
(`main.tex:692`)**: at `p = DMLParams.paperDefault`, `x* = 0.4`, `q = 0.4`, `λ = 1 > 0`,
`v_s = 2.4 > x*`, `σ = 0.001 > 0`, and `I = IInfSigmoid p σ λ q v_s x*`, `(x*, yInf p x*)` gives
a symmetric equilibrium with `σ > 0` where `S⁺(x*) = x*(2 - 3 x*)` identically (`ζ(x*) = 1/2 =
(v_s - x*) R(x*)`), and `betaStar4DSigmoid p σ lam q vs x* = betaStar2D p x*`. -/
theorem betaStar4DSigmoid_eq_betaStar2D_at_positive_coupling :
    let p := DMLParams.paperDefault
    let σ : ℝ := 0.001
    let lam : ℝ := 1
    let q : ℝ := 0.4
    let vs : ℝ := 2.4
    let x : ℝ := 0.4
    let I : ℝ := IInfSigmoid p σ lam q vs x
    0 < σ ∧ 0 < lam ∧ x < vs ∧
      IsSymmEq4DSigmoid p I σ lam q vs x (yInf p x) ∧
      sigmoidS σ lam q vs x 1 = x * (2 - 3 * x) ∧
      betaStar4DSigmoid p σ lam q vs x = betaStar2D p x := by
  intro p σ lam q vs x I
  have hp := DMLParams.paperDefault_positive
  have hsig_val : sigmoidCoupling lam q x = 1 / 2 := by
    rw [sigmoidCoupling_def, show lam * (x - q) = 0 by norm_num [lam, x, q], Real.sigmoid_zero,
      one_div]
  have hder_val : sigmoidDerivR lam q x = 1 / 4 := by
    rw [sigmoidDerivR_eq_sigmoid, show lam * (x - q) = 0 by norm_num [lam, x, q],
      Real.sigmoid_zero]
    norm_num [lam]
  have hSp : sigmoidS σ lam q vs x 1 = x * (2 - 3 * x) := by
    rw [sigmoidS_def, hsig_val, hder_val]
    norm_num [σ, vs, x]
  have hSm : sigmoidS σ lam q vs x (-1) = x * (2 - 3 * x) - σ := by
    rw [sigmoidS_def, hsig_val, hder_val]
    norm_num [σ, vs, x]
  have hδp : 0 < delta2D p x := by
    have hexp_gt : (5 : ℝ) < Real.exp (5.276 * 0.4) := by
      have hterm := Real.sum_le_exp_of_nonneg (x := (5.276 * 0.4 : ℝ)) (by norm_num) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hterm
      linarith
    have hprod : 5.276 * 0.0041 * 5 < 5.276 * 0.0041 * Real.exp (5.276 * 0.4) :=
      mul_lt_mul_of_pos_left hexp_gt (by norm_num)
    simp only [delta2D_def, p, DMLParams.paperDefault_def, x]
    have hγx : (-0.3 : ℝ) * (0.4 * (2 - 3 * 0.4)) + 5.276 * 0.0041 * 5 > 0 := by norm_num
    linarith only [hprod, hγx]
  have hτp : 0 < tau2D p x := by
    simp only [tau2D_def, p, DMLParams.paperDefault_def, x]
    norm_num
  have hδm : 0 < delta4DSigmoid p σ lam q vs x (-1) := by
    rw [delta4DSigmoid_def, hSm]
    have hδp' : -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) = delta2D p x := rfl
    have hσγ : 0 ≤ p.γ * σ := by
      have := hp.2.2
      positivity
    linarith
  have hτ_le : tau4DSigmoid p σ lam q vs x (-1) ≤ tau2D p x := by
    rw [tau4DSigmoid_def, hSm, tau2D_def]
    have hσnn : 0 ≤ σ := by norm_num [σ]
    linarith
  have hδ_le : delta2D p x ≤ delta4DSigmoid p σ lam q vs x (-1) := by
    rw [delta4DSigmoid_def, hSm, delta2D_def]
    have hσγ : 0 ≤ p.γ * σ := by
      have := hp.2.2
      positivity
    linarith
  have hsqrt_le : Real.sqrt (delta2D p x) ≤ Real.sqrt (delta4DSigmoid p σ lam q vs x (-1)) :=
    Real.sqrt_le_sqrt hδ_le
  have hratio_le :
      tau4DSigmoid p σ lam q vs x (-1) /
          (2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1))) ≤
        tau2D p x / (2 * Real.sqrt (delta2D p x)) := by
    have hsqrt_pos_2 : 0 < Real.sqrt (delta2D p x) := Real.sqrt_pos.mpr hδp
    have hsqrt_pos_m : 0 < Real.sqrt (delta4DSigmoid p σ lam q vs x (-1)) :=
      Real.sqrt_pos.mpr hδm
    have hs1 :
        tau4DSigmoid p σ lam q vs x (-1) /
            (2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1))) ≤
          tau2D p x / (2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1))) := by
      gcongr
    have hs2 :
        tau2D p x / (2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1))) ≤
          tau2D p x / (2 * Real.sqrt (delta2D p x)) :=
      div_le_div_of_nonneg_left hτp.le (by positivity) (by gcongr)
    exact hs1.trans hs2
  have hmin_le :
      min 1 (tau4DSigmoid p σ lam q vs x (-1) /
          (2 * Real.sqrt (delta4DSigmoid p σ lam q vs x (-1)))) ≤
        min 1 (tau2D p x / (2 * Real.sqrt (delta2D p x))) :=
    min_le_min le_rfl hratio_le
  have harc_ge :
      betaStar2D p x ≤
        matignonCriticalOrder (tau4DSigmoid p σ lam q vs x (-1))
          (delta4DSigmoid p σ lam q vs x (-1)) := by
    rw [betaStar2D_def, matignonCriticalOrder_def, matignonCriticalOrder_def]
    exact mul_le_mul_of_nonneg_left (Real.arccos_le_arccos hmin_le) (by positivity)
  have hp_eq :
      matignonCriticalOrder (tau4DSigmoid p σ lam q vs x 1) (delta4DSigmoid p σ lam q vs x 1) =
        betaStar2D p x := by
    rw [betaStar2D_def, tau4DSigmoid_def, hSp, tau2D_def, delta4DSigmoid_def, hSp, delta2D_def]
  have hβeq : betaStar4DSigmoid p σ lam q vs x = betaStar2D p x := by
    rw [betaStar4DSigmoid_def, hp_eq, min_eq_right harc_ge]
  exact ⟨by norm_num [σ], by norm_num [lam], by norm_num [vs, x],
    (isSymmEq4DSigmoid_iff_IInfSigmoid hp.2.2.ne' I σ lam q vs x _).mpr ⟨rfl, rfl⟩,
    hSp, hβeq⟩

end Note4Sigmoid4D

end Papers.arxiv_2502_17798
