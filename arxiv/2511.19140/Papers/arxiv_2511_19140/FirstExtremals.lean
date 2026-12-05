module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Families of Lorentzian
   problems on the Heisenberg group", arXiv:2511.19140, https://arxiv.org/abs/2511.19140.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_19140.Heisenberg

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Normal Extremal Trajectories and Conjugate Point Analysis for the First Lorentzian Family

Formalization of Sections 2.3–2.4 of `lor_heis2.tex`
(`arXiv:2511.19140`):

1. **Normal extremal trajectories (Section 2.3)**:
   - Flat extremals (`h₃ = 0`, eq. `xyz0`): `firstFlatExtremal`, admissible in `firstControlSet`
     with Lorentzian length `firstLength T u = T`.
   - Curved extremals (`h₃ ≠ 0`, eqs. `x`, `y`, `zt`): `firstCurvedExtremal`, admissible in
     `firstControlSet` with Lorentzian length `firstLength T u = T`.
   - Exponential mappings `firstExp ε θ φ t` and `firstExpTau ε θ φ τ`.
2. **Nonexistence of conjugate points (Proposition 3 & Corollary 1, Section 2.4)**:
   - Exact Jacobian determinant `firstExpJacobian` of `(t, θ, φ) ↦ firstExp ε θ φ t` on
     `{h₃ ≠ 0}`, positivity `0 < 2 - 2 * cosh τ + τ * sinh τ` for `τ ≠ 0`, nonvanishing of the
     Jacobian for `0 < ε`, `sinh θ * sin φ ≠ 0`, `0 < t`, and local real-analytic diffeomorphism
     property `firstExp_localDiffeo_of_h3_ne_zero`.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Sections 2.3–2.4,
  Proposition 3, Corollary 1).

## Formalization Notes

- In `lor_heis2.tex` (Section 2.4, display equation on lines 337–338), the Jacobian determinant
  `∂(x, y, z)/∂(t, θ, φ)` is printed with minor typographical slips as
  `ε⁴ / (sin³ φ sinh² θ) * (τ sin τ + (2 - cosh τ + τ sinh τ) / (sin² φ sinh² θ))`; the exact
  Jacobian determinant is
  `ε³ / (sin² φ sinh θ) * (τ sinh τ + (2 - 2 cosh τ + τ sinh τ) / (sin² φ sinh² θ))`
  (recorded in `firstExpJacobian`), which remains strictly nonzero for `0 < ε`,
  `sinh θ * sin φ ≠ 0`, and `t ≠ 0` since `2 - 2 cosh τ + τ sinh τ > 0` for `τ ≠ 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Normal Extremal Trajectories of the First Family (Section 2.3) -/

/-- Normal extremal trajectory of the first family in the flat case `h₃ = 0` (`lor_heis2.tex`,
eq. `xyz0`): `q(t) = (-h₁₀ t, h₂₀ t, 0)`. -/
def firstFlatExtremal (h₁₀ h₂₀ t : ℝ) : HeisVec :=
  (-h₁₀ * t, h₂₀ * t, 0)

/-- Definitional unfolding of `firstFlatExtremal`. -/
lemma firstFlatExtremal_def (h₁₀ h₂₀ t : ℝ) :
    firstFlatExtremal h₁₀ h₂₀ t = (-h₁₀ * t, h₂₀ * t, 0) := by
  unfold firstFlatExtremal; rfl

@[simp] lemma firstFlatExtremal_fst (h₁₀ h₂₀ t : ℝ) :
    (firstFlatExtremal h₁₀ h₂₀ t).1 = -h₁₀ * t := by
  unfold firstFlatExtremal; rfl

@[simp] lemma firstFlatExtremal_snd_fst (h₁₀ h₂₀ t : ℝ) :
    (firstFlatExtremal h₁₀ h₂₀ t).2.1 = h₂₀ * t := by
  unfold firstFlatExtremal; rfl

@[simp] lemma firstFlatExtremal_snd_snd (h₁₀ h₂₀ t : ℝ) :
    (firstFlatExtremal h₁₀ h₂₀ t).2.2 = 0 := by
  unfold firstFlatExtremal; rfl

@[simp] lemma firstFlatExtremal_zero (h₁₀ h₂₀ : ℝ) :
    firstFlatExtremal h₁₀ h₂₀ 0 = heisOne := by
  ext <;> simp [firstFlatExtremal_def, heisOne_def]

/-- For `(h₁₀, h₂₀) = (-cosh θ, s * sinh θ)` with `s ^ 2 = 1` (`s = ±1`) and `0 ≤ T`, the flat
extremal `t ↦ firstFlatExtremal (-cosh θ) (s * sinh θ) t` with constant control
`(cosh θ, s * sinh θ, 0)` is an admissible trajectory of `firstControlSet` starting at `heisOne`
with Lorentzian length `firstLength T u = T`. -/
theorem isAdmissibleTrajectory_firstFlatExtremal (ε θ s T : ℝ) (hs : s ^ 2 = 1) (hT : 0 ≤ T) :
    let q := fun t ↦ firstFlatExtremal (-Real.cosh θ) (s * Real.sinh θ) t
    let u : ℝ → HeisVec := fun _ ↦ (Real.cosh θ, s * Real.sinh θ, 0)
    IsAdmissibleTrajectory ε firstControlSet T q u ∧ q 0 = heisOne ∧ firstLength T u = T := by
  intro q u
  have hunit : Real.cosh θ ^ 2 - (s * Real.sinh θ) ^ 2 - 0 ^ 2 = 1 := by
    calc Real.cosh θ ^ 2 - (s * Real.sinh θ) ^ 2 - 0 ^ 2
        = Real.cosh θ ^ 2 - s ^ 2 * Real.sinh θ ^ 2 := by ring
      _ = Real.cosh θ ^ 2 - Real.sinh θ ^ 2 := by rw [hs, one_mul]
      _ = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hu_mem : ∀ t : ℝ, u t ∈ firstControlSet := by
    intro t
    rw [mem_firstControlSet_iff]
    have hsq : (s * Real.sinh θ) ^ 2 + 0 ^ 2 = Real.sinh θ ^ 2 := by
      calc (s * Real.sinh θ) ^ 2 + 0 ^ 2 = s ^ 2 * Real.sinh θ ^ 2 := by ring
        _ = Real.sinh θ ^ 2 := by rw [hs, one_mul]
    rw [hsq, Real.sqrt_sq_eq_abs, abs_le]
    dsimp only [u]
    have := Real.exp_pos θ; have := Real.exp_pos (-θ)
    rw [Real.sinh_eq, Real.cosh_eq]; constructor <;> linarith
  have hz_zero : (fun r ↦ -((q r).2.1 / 2) * (u r).1 + ((q r).1 / 2) * (u r).2.1 +
      ε * (u r).2.2) = fun _ ↦ (0 : ℝ) := by
    funext r; simp only [q, u, firstFlatExtremal_fst, firstFlatExtremal_snd_fst]; ring
  refine ⟨?_, firstFlatExtremal_zero _ _, ?_⟩
  · exact
      { nonneg_time := hT
        continuousOn_q :=
          (by simp only [q, firstFlatExtremal_def]; fun_prop : Continuous q).continuousOn
        bounded_u := ⟨‖(Real.cosh θ, s * Real.sinh θ, (0 : ℝ))‖, fun _ _ ↦ le_rfl⟩
        integrable_u1 := intervalIntegrable_const
        integrable_u2 := intervalIntegrable_const
        integrable_u3 := intervalIntegrable_const
        integrable_z_vel := by rw [hz_zero]; exact intervalIntegrable_const
        integral_x := fun t _ ↦ by
          simp only [q, u, firstFlatExtremal_fst, firstFlatExtremal_zero, heisOne_fst,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        integral_y := fun t _ ↦ by
          simp only [q, u, firstFlatExtremal_snd_fst, firstFlatExtremal_zero, heisOne_snd_fst,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        integral_z := fun t _ ↦ by
          rw [hz_zero]
          simp only [q, firstFlatExtremal_snd_snd, intervalIntegral.integral_zero, add_zero]
        ae_mem_U := Eventually.of_forall hu_mem }
  · simp only [firstLength_def, u, hunit, Real.sqrt_one, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_one]

/-- Specialization of `isAdmissibleTrajectory_firstFlatExtremal` to `h₂₀ = +sinh θ`. -/
theorem isAdmissibleTrajectory_firstFlatExtremal_pos (ε θ T : ℝ) (hT : 0 ≤ T) :
    let q := fun t ↦ firstFlatExtremal (-Real.cosh θ) (Real.sinh θ) t
    let u : ℝ → HeisVec := fun _ ↦ (Real.cosh θ, Real.sinh θ, 0)
    IsAdmissibleTrajectory ε firstControlSet T q u ∧ q 0 = heisOne ∧ firstLength T u = T := by
  simpa using isAdmissibleTrajectory_firstFlatExtremal ε θ 1 T (by norm_num) hT

/-- Specialization of `isAdmissibleTrajectory_firstFlatExtremal` to `h₂₀ = -sinh θ`. -/
theorem isAdmissibleTrajectory_firstFlatExtremal_neg (ε θ T : ℝ) (hT : 0 ≤ T) :
    let q := fun t ↦ firstFlatExtremal (-Real.cosh θ) (-Real.sinh θ) t
    let u : ℝ → HeisVec := fun _ ↦ (Real.cosh θ, -Real.sinh θ, 0)
    IsAdmissibleTrajectory ε firstControlSet T q u ∧ q 0 = heisOne ∧ firstLength T u = T := by
  simpa using isAdmissibleTrajectory_firstFlatExtremal ε θ (-1) T (by norm_num) hT

/-- Normal extremal trajectory of the first family in the curved case `h₃ ≠ 0` (`lor_heis2.tex`,
eqs. `x`, `y`, `zt`), parametrized by initial covector components `(h₁₀, h₂₀, h₃)` and time `t`
with `τ = h₃ * t`. -/
def firstCurvedExtremal (ε h₁₀ h₂₀ h₃ t : ℝ) : HeisVec :=
  let τ := h₃ * t
  ((-h₁₀ * Real.sinh τ + h₂₀ * (Real.cosh τ - 1)) / h₃,
   (h₂₀ * Real.sinh τ - h₁₀ * (Real.cosh τ - 1)) / h₃,
   (Real.sinh τ - τ) / (2 * h₃ ^ 2) + (ε ^ 2 / 2) * (Real.sinh τ + τ))

/-- Definitional unfolding of `firstCurvedExtremal`. -/
lemma firstCurvedExtremal_def (ε h₁₀ h₂₀ h₃ t : ℝ) :
    firstCurvedExtremal ε h₁₀ h₂₀ h₃ t =
      ((-h₁₀ * Real.sinh (h₃ * t) + h₂₀ * (Real.cosh (h₃ * t) - 1)) / h₃,
       (h₂₀ * Real.sinh (h₃ * t) - h₁₀ * (Real.cosh (h₃ * t) - 1)) / h₃,
       (Real.sinh (h₃ * t) - h₃ * t) / (2 * h₃ ^ 2) +
         (ε ^ 2 / 2) * (Real.sinh (h₃ * t) + h₃ * t)) := by
  unfold firstCurvedExtremal; rfl

@[simp] lemma firstCurvedExtremal_fst (ε h₁₀ h₂₀ h₃ t : ℝ) :
    (firstCurvedExtremal ε h₁₀ h₂₀ h₃ t).1 =
      (-h₁₀ * Real.sinh (h₃ * t) + h₂₀ * (Real.cosh (h₃ * t) - 1)) / h₃ := by
  unfold firstCurvedExtremal; rfl

@[simp] lemma firstCurvedExtremal_snd_fst (ε h₁₀ h₂₀ h₃ t : ℝ) :
    (firstCurvedExtremal ε h₁₀ h₂₀ h₃ t).2.1 =
      (h₂₀ * Real.sinh (h₃ * t) - h₁₀ * (Real.cosh (h₃ * t) - 1)) / h₃ := by
  unfold firstCurvedExtremal; rfl

@[simp] lemma firstCurvedExtremal_snd_snd (ε h₁₀ h₂₀ h₃ t : ℝ) :
    (firstCurvedExtremal ε h₁₀ h₂₀ h₃ t).2.2 =
      (Real.sinh (h₃ * t) - h₃ * t) / (2 * h₃ ^ 2) +
        (ε ^ 2 / 2) * (Real.sinh (h₃ * t) + h₃ * t) := by
  unfold firstCurvedExtremal; rfl

@[simp] lemma firstCurvedExtremal_zero (ε h₁₀ h₂₀ h₃ : ℝ) :
    firstCurvedExtremal ε h₁₀ h₂₀ h₃ 0 = heisOne := by
  ext <;> simp [firstCurvedExtremal_def, heisOne_def]

/-- For `h₁₀ = -cosh θ`, `h₂₀ = sinh θ * cos φ`, `h₃ = sinh θ * sin φ / ε ≠ 0`, and `0 ≤ T`, the
curved extremal `s ↦ firstCurvedExtremal ε h₁₀ h₂₀ h₃ s` with Hamiltonian control
`s ↦ (-h₁(s), h₂(s), ε * h₃)` (`h₁(s) = h₁₀ cosh(h₃ s) - h₂₀ sinh(h₃ s)`,
`h₂(s) = h₂₀ cosh(h₃ s) - h₁₀ sinh(h₃ s)`) is an admissible trajectory of `firstControlSet`
starting at `heisOne` with Lorentzian length `firstLength T u = T`. -/
theorem isAdmissibleTrajectory_firstCurvedExtremal (ε θ φ T : ℝ)
    (hh₃ : Real.sinh θ * Real.sin φ / ε ≠ 0) (hT : 0 ≤ T) :
    let h₁₀ := -Real.cosh θ
    let h₂₀ := Real.sinh θ * Real.cos φ
    let h₃ := Real.sinh θ * Real.sin φ / ε
    let h₁ := fun s ↦ h₁₀ * Real.cosh (h₃ * s) - h₂₀ * Real.sinh (h₃ * s)
    let h₂ := fun s ↦ h₂₀ * Real.cosh (h₃ * s) - h₁₀ * Real.sinh (h₃ * s)
    let q := fun s ↦ firstCurvedExtremal ε h₁₀ h₂₀ h₃ s
    let u : ℝ → HeisVec := fun s ↦ (-h₁ s, h₂ s, ε * h₃)
    IsAdmissibleTrajectory ε firstControlSet T q u ∧ q 0 = heisOne ∧ firstLength T u = T := by
  intro h₁₀ h₂₀ h₃ h₁ h₂ q u
  have hε : ε ≠ 0 := fun h0 ↦ hh₃ (by simp [h0])
  have hnorm_h : h₁₀ ^ 2 - h₂₀ ^ 2 = 1 + ε ^ 2 * h₃ ^ 2 := by
    have hcos_sq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    have hcosh_sq : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq θ]
    dsimp only [h₁₀, h₂₀, h₃]
    calc (-Real.cosh θ) ^ 2 - (Real.sinh θ * Real.cos φ) ^ 2
        = (1 + Real.sinh θ ^ 2) - Real.sinh θ ^ 2 * (1 - Real.sin φ ^ 2) := by
          rw [← hcosh_sq, ← hcos_sq]; ring
      _ = 1 + ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2 := by field_simp [hε]; ring
  have hu_unit : ∀ s : ℝ, (u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2 = 1 := by
    intro s
    have hch := Real.cosh_sq_sub_sinh_sq (h₃ * s)
    calc (u s).1 ^ 2 - (u s).2.1 ^ 2 - (u s).2.2 ^ 2
        = (h₁₀ ^ 2 - h₂₀ ^ 2) * (Real.cosh (h₃ * s) ^ 2 - Real.sinh (h₃ * s) ^ 2) -
            ε ^ 2 * h₃ ^ 2 := by dsimp only [u, h₁, h₂]; ring
      _ = 1 := by rw [hnorm_h, hch]; ring
  have hu_mem : ∀ s : ℝ, u s ∈ firstControlSet := by
    intro s
    rw [mem_firstControlSet_iff]
    have h1_nonneg : 0 ≤ (u s).1 := by
      have habs_sh : ∀ x : ℝ, |Real.sinh x| ≤ Real.cosh x := fun x ↦ by
        rw [abs_le]; have := Real.exp_pos x; have := Real.exp_pos (-x)
        rw [Real.sinh_eq, Real.cosh_eq]; constructor <;> linarith
      have hprod : |Real.sinh θ * Real.cos φ * Real.sinh (h₃ * s)| ≤
          Real.cosh θ * Real.cosh (h₃ * s) := by
        rw [abs_mul, abs_mul]
        calc |Real.sinh θ| * |Real.cos φ| * |Real.sinh (h₃ * s)|
            ≤ Real.cosh θ * 1 * Real.cosh (h₃ * s) := by
              gcongr
              · exact habs_sh θ
              · exact Real.abs_cos_le_one φ
              · exact habs_sh (h₃ * s)
          _ = Real.cosh θ * Real.cosh (h₃ * s) := by ring
      have hge := (abs_le.mp hprod).1
      dsimp only [u, h₁, h₁₀, h₂₀]; linarith
    have hsq_le : (u s).2.1 ^ 2 + (u s).2.2 ^ 2 ≤ (u s).1 ^ 2 := by linarith [hu_unit s]
    calc √((u s).2.1 ^ 2 + (u s).2.2 ^ 2) ≤ √((u s).1 ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = |(u s).1| := Real.sqrt_sq_eq_abs _
      _ = (u s).1 := abs_of_nonneg h1_nonneg
  have hsh_ch : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.sinh (h₃ * r)) (Real.cosh (h₃ * s) * h₃) s ∧
      HasDerivAt (fun r ↦ Real.cosh (h₃ * r) - 1) (Real.sinh (h₃ * s) * h₃) s := fun s ↦ by
    have hτ : HasDerivAt (fun r ↦ h₃ * r) h₃ s := by simpa using (hasDerivAt_id s).const_mul h₃
    exact ⟨(Real.hasDerivAt_sinh (h₃ * s)).comp s hτ,
      ((Real.hasDerivAt_cosh (h₃ * s)).comp s hτ).sub_const 1⟩
  have hh₃' : h₃ ≠ 0 := hh₃
  have hderiv_x : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).1) ((u s).1) s := fun s ↦ by
    obtain ⟨hsh, hch⟩ := hsh_ch s
    simp only [q, firstCurvedExtremal_fst]
    refine (((hsh.const_mul (-h₁₀)).add (hch.const_mul h₂₀)).div_const h₃).congr_deriv ?_
    dsimp only [u, h₁]; field_simp [hh₃']; ring
  have hderiv_y : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).2.1) ((u s).2.1) s := fun s ↦ by
    obtain ⟨hsh, hch⟩ := hsh_ch s
    simp only [q, firstCurvedExtremal_snd_fst]
    refine (((hsh.const_mul h₂₀).sub (hch.const_mul h₁₀)).div_const h₃).congr_deriv ?_
    dsimp only [u, h₂]; field_simp [hh₃']
  have hz_vel_eq : ∀ s : ℝ,
      -((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2 =
        (Real.cosh (h₃ * s) - 1) / (2 * h₃) + (ε ^ 2 * h₃ / 2) * (Real.cosh (h₃ * s) + 1) := by
    intro s
    have hch : Real.sinh (h₃ * s) ^ 2 - Real.cosh (h₃ * s) ^ 2 = -1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (h₃ * s)]
    have halg : -((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 =
        ((h₁₀ ^ 2 - h₂₀ ^ 2) * (Real.cosh (h₃ * s) - 1)) / (2 * h₃) := by
      simp only [q, u, h₁, h₂, firstCurvedExtremal_fst, firstCurvedExtremal_snd_fst]
      calc -((h₂₀ * Real.sinh (h₃ * s) - h₁₀ * (Real.cosh (h₃ * s) - 1)) / h₃ / 2) *
              -(h₁₀ * Real.cosh (h₃ * s) - h₂₀ * Real.sinh (h₃ * s)) +
            ((-h₁₀ * Real.sinh (h₃ * s) + h₂₀ * (Real.cosh (h₃ * s) - 1)) / h₃ / 2) *
              (h₂₀ * Real.cosh (h₃ * s) - h₁₀ * Real.sinh (h₃ * s))
          = ((h₁₀ ^ 2 - h₂₀ ^ 2) *
              ((Real.sinh (h₃ * s) ^ 2 - Real.cosh (h₃ * s) ^ 2) + Real.cosh (h₃ * s))) /
              (2 * h₃) := by field_simp [hh₃]; ring
        _ = ((h₁₀ ^ 2 - h₂₀ ^ 2) * (Real.cosh (h₃ * s) - 1)) / (2 * h₃) := by rw [hch]; ring
    rw [halg, hnorm_h]; dsimp only [u]; field_simp [hh₃]; ring
  have hderiv_z : ∀ s : ℝ, HasDerivAt (fun r ↦ (q r).2.2)
      (-((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2) s := fun s ↦ by
    have hτ : HasDerivAt (fun r ↦ h₃ * r) h₃ s := by simpa using (hasDerivAt_id s).const_mul h₃
    have hsh := (hsh_ch s).1
    rw [hz_vel_eq s]; simp only [q, firstCurvedExtremal_snd_snd]
    convert ((hsh.sub hτ).div_const (2 * h₃ ^ 2)).add ((hsh.add hτ).const_mul (ε ^ 2 / 2)) using 1
    field_simp [hh₃]
  have hcont_u : Continuous u := by dsimp only [u, h₁, h₂]; fun_prop
  have hcont_zvel : Continuous (fun s ↦
      -((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2) := by
    simp_rw [hz_vel_eq]; fun_prop
  refine ⟨?_, firstCurvedExtremal_zero _ _ _ _, ?_⟩
  · exact
      { nonneg_time := hT
        continuousOn_q :=
          (by simp only [q, firstCurvedExtremal_def]; fun_prop : Continuous q).continuousOn
        bounded_u := isCompact_Icc.exists_bound_of_continuousOn hcont_u.continuousOn
        integrable_u1 := (continuous_fst.comp hcont_u).intervalIntegrable 0 T
        integrable_u2 := (continuous_fst.comp (continuous_snd.comp hcont_u)).intervalIntegrable 0 T
        integrable_u3 := (continuous_snd.comp (continuous_snd.comp hcont_u)).intervalIntegrable 0 T
        integrable_z_vel := hcont_zvel.intervalIntegrable 0 T
        integral_x := fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_x s)
            ((continuous_fst.comp hcont_u).intervalIntegrable 0 t)]; simp [q]
        integral_y := fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_y s)
            ((continuous_fst.comp (continuous_snd.comp hcont_u)).intervalIntegrable 0 t)]; simp [q]
        integral_z := fun t _ ↦ by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_z s)
            (hcont_zvel.intervalIntegrable 0 t)]; simp [q]
        ae_mem_U := Eventually.of_forall hu_mem }
  · simp [firstLength_def, hu_unit]

/-- Exponential mapping `Exp(θ, φ, t)` of the first Lorentzian family (`lor_heis2.tex`,
Section 2.3), uniting the curved extremals (`sinh θ * sin φ ≠ 0`) and flat extremals
(`sinh θ * sin φ = 0`). -/
def firstExp (ε θ φ t : ℝ) : HeisVec :=
  if Real.sinh θ * Real.sin φ ≠ 0 then
    firstCurvedExtremal ε (-Real.cosh θ) (Real.sinh θ * Real.cos φ)
      (Real.sinh θ * Real.sin φ / ε) t
  else
    firstFlatExtremal (-Real.cosh θ) (Real.sinh θ * Real.cos φ) t

/-- Definitional unfolding of `firstExp`. -/
lemma firstExp_def (ε θ φ t : ℝ) :
    firstExp ε θ φ t =
      if Real.sinh θ * Real.sin φ ≠ 0 then
        firstCurvedExtremal ε (-Real.cosh θ) (Real.sinh θ * Real.cos φ)
          (Real.sinh θ * Real.sin φ / ε) t
      else
        firstFlatExtremal (-Real.cosh θ) (Real.sinh θ * Real.cos φ) t := by
  unfold firstExp; rfl

/-- Evaluation of `firstExp` in the curved regime `sinh θ * sin φ ≠ 0`. -/
lemma firstExp_of_mul_ne_zero {ε θ φ t : ℝ} (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    firstExp ε θ φ t =
      firstCurvedExtremal ε (-Real.cosh θ) (Real.sinh θ * Real.cos φ)
        (Real.sinh θ * Real.sin φ / ε) t := by
  rw [firstExp_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hb).elim

/-- Evaluation of `firstExp` in the flat regime `sinh θ * sin φ = 0`. -/
lemma firstExp_of_mul_eq_zero {ε θ φ t : ℝ} (hb : Real.sinh θ * Real.sin φ = 0) :
    firstExp ε θ φ t = firstFlatExtremal (-Real.cosh θ) (Real.sinh θ * Real.cos φ) t := by
  rw [firstExp_def]; exact ite_eq_right_iff.mpr fun h ↦ (h hb).elim

@[simp] lemma firstExp_zero (ε θ φ : ℝ) : firstExp ε θ φ 0 = heisOne := by
  by_cases hb : Real.sinh θ * Real.sin φ ≠ 0
  · simp [firstExp_of_mul_ne_zero hb]
  · simp [firstExp_of_mul_eq_zero (not_ne_iff.mp hb)]

/-- Every ray `t ↦ firstExp ε θ φ t` (`0 < ε`, `0 ≤ T`) is realized by an admissible trajectory in
`firstControlSet` starting at `heisOne` with Lorentzian length `T`, so `firstExp ε θ φ T ∈
firstAttainableSetAt ε T`. -/
theorem exists_admissible_firstExp {ε : ℝ} (hε : 0 < ε) (θ φ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, IsAdmissibleTrajectory ε firstControlSet T (fun t ↦ firstExp ε θ φ t) u ∧
      firstExp ε θ φ 0 = heisOne ∧ firstLength T u = T := by
  by_cases hb : Real.sinh θ * Real.sin φ ≠ 0
  · obtain ⟨hadm, _, hlen⟩ :=
      isAdmissibleTrajectory_firstCurvedExtremal ε θ φ T (div_ne_zero hb hε.ne') hT
    have hq : (fun t ↦ firstExp ε θ φ t) = fun t ↦ firstCurvedExtremal ε (-Real.cosh θ)
        (Real.sinh θ * Real.cos φ) (Real.sinh θ * Real.sin φ / ε) t :=
      funext fun _ ↦ firstExp_of_mul_ne_zero hb
    refine ⟨_, ?_, firstExp_zero ε θ φ, hlen⟩; simpa only [hq] using hadm
  · have hb0 : Real.sinh θ * Real.sin φ = 0 := not_ne_iff.mp hb
    have hq : (fun t ↦ firstExp ε θ φ t) =
        fun t ↦ firstFlatExtremal (-Real.cosh θ) (Real.sinh θ * Real.cos φ) t :=
      funext fun _ ↦ firstExp_of_mul_eq_zero hb0
    rcases mul_eq_zero.mp hb0 with hsh | hsin
    · have hθ : θ = 0 := Real.sinh_eq_zero.mp hsh
      obtain ⟨hadm, _, hlen⟩ := isAdmissibleTrajectory_firstFlatExtremal_pos ε 0 T hT
      refine ⟨_, ?_, firstExp_zero ε θ φ, hlen⟩
      have hq0 : (fun t ↦ firstExp ε θ φ t) =
          fun t ↦ firstFlatExtremal (-Real.cosh 0) (Real.sinh 0) t := by
        rw [hq]; funext t; simp [hθ]
      simpa only [hq0] using hadm
    · have hcos_sq : Real.cos φ ^ 2 = 1 := by
        linarith [Real.sin_sq_add_cos_sq φ, (pow_eq_zero_iff two_ne_zero).mpr hsin]
      obtain ⟨hadm, _, hlen⟩ :=
        isAdmissibleTrajectory_firstFlatExtremal ε θ (Real.cos φ) T hcos_sq hT
      refine ⟨_, ?_, firstExp_zero ε θ φ, hlen⟩
      have hq0 : (fun t ↦ firstExp ε θ φ t) =
          fun t ↦ firstFlatExtremal (-Real.cosh θ) (Real.cos φ * Real.sinh θ) t := by
        rw [hq]; funext t; ring_nf
      simpa only [hq0] using hadm

/-- Exponential mapping of the first family reparametrized by `(θ, φ, τ)` via
`t = ε * τ / (sinh θ * sin φ)` (`lor_heis2.tex`, Section 2.5). -/
def firstExpTau (ε θ φ τ : ℝ) : HeisVec :=
  firstExp ε θ φ (ε * τ / (Real.sinh θ * Real.sin φ))

/-- Definitional unfolding of `firstExpTau`. -/
lemma firstExpTau_def (ε θ φ τ : ℝ) :
    firstExpTau ε θ φ τ = firstExp ε θ φ (ε * τ / (Real.sinh θ * Real.sin φ)) := by
  unfold firstExpTau; rfl

/-- Explicit coordinate formula for `firstExpTau ε θ φ τ` when `ε ≠ 0` and
`sinh θ * sin φ ≠ 0`. -/
theorem firstExpTau_eq {ε θ φ τ : ℝ} (hε : ε ≠ 0) (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    firstExpTau ε θ φ τ =
      ((ε / (Real.sinh θ * Real.sin φ)) *
          (Real.cosh θ * Real.sinh τ + Real.sinh θ * Real.cos φ * (Real.cosh τ - 1)),
       (ε / (Real.sinh θ * Real.sin φ)) *
          (Real.sinh θ * Real.cos φ * Real.sinh τ + Real.cosh θ * (Real.cosh τ - 1)),
       (ε ^ 2 / (2 * (Real.sinh θ * Real.sin φ) ^ 2)) * (Real.sinh τ - τ) +
         (ε ^ 2 / 2) * (Real.sinh τ + τ)) := by
  have hτ : (Real.sinh θ * Real.sin φ / ε) * (ε * τ / (Real.sinh θ * Real.sin φ)) = τ := by
    calc (Real.sinh θ * Real.sin φ / ε) * (ε * τ / (Real.sinh θ * Real.sin φ))
        = ((Real.sinh θ * Real.sin φ) * τ) / (Real.sinh θ * Real.sin φ) := by field_simp [hε]
      _ = τ := mul_div_cancel_left₀ τ hb
  rw [firstExpTau_def, firstExp_of_mul_ne_zero hb, firstCurvedExtremal_def, hτ]
  ext
  · dsimp only; field_simp [hε, hb]
  · dsimp only; field_simp [hε, hb]; ring
  · dsimp only; field_simp [hε, hb]

/-! ### 2. Nonexistence of Conjugate Points for `h₃ ≠ 0` (Proposition 3 & Corollary 1) -/

/-- Exact Jacobian determinant `∂(x, y, z)/∂(t, θ, φ)` of `(t, θ, φ) ↦ firstExp ε θ φ t` in
`{h₃ ≠ 0}` (`lor_heis2.tex`, Proposition 3):
`J = (ε³ / (sin² φ sinh θ)) * (τ sinh τ + (2 - 2 cosh τ + τ sinh τ) / (sin² φ sinh² θ))`
with `τ = (sinh θ * sin φ / ε) * t`.

Note: `lor_heis2.tex` (lines 337–338) prints minor typographical slips `ε⁴ / (sin³ φ sinh² θ)` and
`τ sin τ + (2 - cosh τ + τ sinh τ)`; the exact formula has prefactor `ε³ / (sin² φ sinh θ)` and
numerator `2 - 2 cosh τ + τ sinh τ`. -/
def firstExpJacobian (ε θ φ t : ℝ) : ℝ :=
  let τ := (Real.sinh θ * Real.sin φ / ε) * t
  (ε ^ 3 / (Real.sin φ ^ 2 * Real.sinh θ)) *
    (τ * Real.sinh τ +
      (2 - 2 * Real.cosh τ + τ * Real.sinh τ) / (Real.sin φ ^ 2 * Real.sinh θ ^ 2))

/-- Definitional unfolding of `firstExpJacobian`. -/
lemma firstExpJacobian_def (ε θ φ t : ℝ) :
    firstExpJacobian ε θ φ t =
      (ε ^ 3 / (Real.sin φ ^ 2 * Real.sinh θ)) *
        (((Real.sinh θ * Real.sin φ / ε) * t) *
            Real.sinh ((Real.sinh θ * Real.sin φ / ε) * t) +
          (2 - 2 * Real.cosh ((Real.sinh θ * Real.sin φ / ε) * t) +
            ((Real.sinh θ * Real.sin φ / ε) * t) *
              Real.sinh ((Real.sinh θ * Real.sin φ / ε) * t)) /
            (Real.sin φ ^ 2 * Real.sinh θ ^ 2)) := by
  unfold firstExpJacobian; rfl

/-- Jacobian determinant `∂(x, y, z)/∂(θ, φ, τ)` of `(θ, φ, τ) ↦ firstExpTau ε θ φ τ` in
`{sinh θ * sin φ ≠ 0}`. -/
def firstExpTauJacobian (ε θ φ τ : ℝ) : ℝ :=
  (ε ^ 4 / (Real.sin φ ^ 3 * Real.sinh θ ^ 2)) *
    (τ * Real.sinh τ +
      (2 - 2 * Real.cosh τ + τ * Real.sinh τ) / (Real.sin φ ^ 2 * Real.sinh θ ^ 2))

/-- Definitional unfolding of `firstExpTauJacobian`. -/
lemma firstExpTauJacobian_def (ε θ φ τ : ℝ) :
    firstExpTauJacobian ε θ φ τ =
      (ε ^ 4 / (Real.sin φ ^ 3 * Real.sinh θ ^ 2)) *
        (τ * Real.sinh τ +
          (2 - 2 * Real.cosh τ + τ * Real.sinh τ) / (Real.sin φ ^ 2 * Real.sinh θ ^ 2)) := by
  unfold firstExpTauJacobian; rfl

/-- For every nonzero `τ : ℝ`, `0 < 2 - 2 * Real.cosh τ + τ * Real.sinh τ`. -/
theorem two_sub_two_cosh_add_mul_sinh_pos {τ : ℝ} (hτ : τ ≠ 0) :
    0 < 2 - 2 * Real.cosh τ + τ * Real.sinh τ := by
  let f : ℝ → ℝ := fun x ↦ 2 - 2 * Real.cosh x + x * Real.sinh x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (x * Real.cosh x - Real.sinh x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ 2 - 2 * Real.cosh y) (-(2 * Real.sinh x)) x := by
      simpa using ((Real.hasDerivAt_cosh x).const_mul 2).const_sub 2
    have h2 : HasDerivAt (fun y ↦ y * Real.sinh y) (1 * Real.sinh x + x * Real.cosh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_sinh x)
    exact (h1.add h2).congr_deriv (by ring)
  have hf0 : f 0 = 0 := by simp [f]
  have haux_pos : ∀ {x : ℝ}, 0 < x → 0 < x * Real.cosh x - Real.sinh x := fun {x} hx ↦ by
    let g : ℝ → ℝ := fun y ↦ y * Real.cosh y - Real.sinh y
    have hg_deriv : ∀ y : ℝ, HasDerivAt g (y * Real.sinh y) y := fun y ↦
      (((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
        (Real.hasDerivAt_sinh y)).congr_deriv (by simp)
    have hg_mono : StrictMonoOn g (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [g]; fun_prop) fun y hy ↦ by
        rw [interior_Ici] at hy; rw [(hg_deriv y).deriv]
        exact mul_pos hy (Real.sinh_pos_iff.mpr hy)
    have hg0 : g 0 = 0 := by simp [g]
    simpa [g, hg0] using hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  have hf_mono : StrictMonoOn f (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [f]; fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hf_deriv x).deriv]; exact haux_pos hx
  change 0 < f τ
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -τ := neg_pos.mpr hneg
    have h_even : f τ = f (-τ) := by dsimp [f]; rw [Real.cosh_neg, Real.sinh_neg]; ring
    rw [h_even]; simpa [hf0] using hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hpos'.le hpos'
  · exact (hτ rfl).elim
  · simpa [hf0] using hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hpos.le hpos

private lemma firstExpJacobianBracket_pos {θ φ τ : ℝ}
    (hb : Real.sinh θ * Real.sin φ ≠ 0) (hτ : τ ≠ 0) :
    0 < τ * Real.sinh τ +
      (2 - 2 * Real.cosh τ + τ * Real.sinh τ) / (Real.sin φ ^ 2 * Real.sinh θ ^ 2) := by
  have hτ_sinh : 0 < τ * Real.sinh τ := by
    rcases lt_trichotomy τ 0 with hneg | hzero | hpos
    · exact mul_pos_of_neg_of_neg hneg (Real.sinh_neg_iff.mpr hneg)
    · exact (hτ hzero).elim
    · exact mul_pos hpos (Real.sinh_pos_iff.mpr hpos)
  exact add_pos hτ_sinh (div_pos (two_sub_two_cosh_add_mul_sinh_pos hτ)
    (mul_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul hb))
      (sq_pos_of_ne_zero (left_ne_zero_of_mul hb))))

/-- **Proposition 3 (`prop:conj`, nonvanishing Jacobian)**: for `0 < ε`, `sinh θ * sin φ ≠ 0`, and
`0 < t`, the Jacobian determinant `firstExpJacobian ε θ φ t` is nonzero (so there are no conjugate
points in `{h₃ ≠ 0}`). -/
theorem firstExpJacobian_ne_zero {ε θ φ t : ℝ} (hε : 0 < ε)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) (ht : 0 < t) :
    firstExpJacobian ε θ φ t ≠ 0 := by
  have hτ : (Real.sinh θ * Real.sin φ / ε) * t ≠ 0 :=
    mul_ne_zero (div_ne_zero hb hε.ne') ht.ne'
  rw [firstExpJacobian_def]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hε.ne')
    (mul_ne_zero (pow_ne_zero 2 (right_ne_zero_of_mul hb)) (left_ne_zero_of_mul hb)))
    (firstExpJacobianBracket_pos hb hτ).ne'

/-- Nonvanishing of `firstExpTauJacobian ε θ φ τ` when `0 < ε`, `sinh θ * sin φ ≠ 0`,
and `τ ≠ 0`. -/
theorem firstExpTauJacobian_ne_zero {ε θ φ τ : ℝ} (hε : 0 < ε)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) (hτ : τ ≠ 0) :
    firstExpTauJacobian ε θ φ τ ≠ 0 := by
  rw [firstExpTauJacobian_def]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 4 hε.ne')
    (mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul hb))
      (pow_ne_zero 2 (left_ne_zero_of_mul hb))))
    (firstExpJacobianBracket_pos hb hτ).ne'

/-- `3 × 3` Jacobian matrix of a continuous linear endomorphism `L : HeisVec →L[ℝ] HeisVec` in the
standard coordinates `(x₁, x₂, x₃)` of `HeisVec = ℝ × ℝ × ℝ`. -/
def jacMatrix3 (L : HeisVec →L[ℝ] HeisVec) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(L (1, 0, 0)).1,   (L (0, 1, 0)).1,   (L (0, 0, 1)).1],
    ![(L (1, 0, 0)).2.1, (L (0, 1, 0)).2.1, (L (0, 0, 1)).2.1],
    ![(L (1, 0, 0)).2.2, (L (0, 1, 0)).2.2, (L (0, 0, 1)).2.2]]

/-- Definitional unfolding of `jacMatrix3`. -/
lemma jacMatrix3_eq (L : HeisVec →L[ℝ] HeisVec) :
    jacMatrix3 L =
      ![![(L (1, 0, 0)).1,   (L (0, 1, 0)).1,   (L (0, 0, 1)).1],
        ![(L (1, 0, 0)).2.1, (L (0, 1, 0)).2.1, (L (0, 0, 1)).2.1],
        ![(L (1, 0, 0)).2.2, (L (0, 1, 0)).2.2, (L (0, 0, 1)).2.2]] := by
  unfold jacMatrix3; rfl

lemma jacMatrix3_det_eq (L : HeisVec →L[ℝ] HeisVec) :
    (jacMatrix3 L).det =
      (L (1, 0, 0)).1 * (L (0, 1, 0)).2.1 * (L (0, 0, 1)).2.2 -
      (L (1, 0, 0)).1 * (L (0, 0, 1)).2.1 * (L (0, 1, 0)).2.2 -
      (L (0, 1, 0)).1 * (L (1, 0, 0)).2.1 * (L (0, 0, 1)).2.2 +
      (L (0, 1, 0)).1 * (L (0, 0, 1)).2.1 * (L (1, 0, 0)).2.2 +
      (L (0, 0, 1)).1 * (L (1, 0, 0)).2.1 * (L (0, 1, 0)).2.2 -
      (L (0, 0, 1)).1 * (L (0, 1, 0)).2.1 * (L (1, 0, 0)).2.2 := by
  rw [Matrix.det_fin_three]; rfl

private lemma jacMatrix3_apply_vec (L : HeisVec →L[ℝ] HeisVec) (v : HeisVec) :
    L v =
      (Matrix.mulVec (jacMatrix3 L) ![v.1, v.2.1, v.2.2] 0,
       Matrix.mulVec (jacMatrix3 L) ![v.1, v.2.1, v.2.2] 1,
       Matrix.mulVec (jacMatrix3 L) ![v.1, v.2.1, v.2.2] 2) := by
  have hv : v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + v.2.2 • (0, 0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_smul]
  ext <;> simp [jacMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Continuous linear equivalence on `HeisVec` induced by an endomorphism `L` on `HeisVec` whose
`3 × 3` coordinate matrix has nonzero determinant. -/
def continuousLinearEquivOfJacMatrix3DetNeZero (L : HeisVec →L[ℝ] HeisVec)
    (hdet : (jacMatrix3 L).det ≠ 0) : HeisVec ≃L[ℝ] HeisVec := by
  let M := jacMatrix3 L
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let N := M⁻¹
  let invLin : HeisVec →ₗ[ℝ] HeisVec :=
    { toFun := fun w ↦
        (Matrix.mulVec N ![w.1, w.2.1, w.2.2] 0,
         Matrix.mulVec N ![w.1, w.2.1, w.2.2] 1,
         Matrix.mulVec N ![w.1, w.2.1, w.2.2] 2)
      map_add' := fun w₁ w₂ ↦ by
        ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
      map_smul' := fun c w ↦ by
        ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring }
  exact
    { toLinearEquiv :=
        { toFun := L
          invFun := invLin
          map_add' := L.map_add
          map_smul' := L.map_smul
          left_inv := fun v ↦ by
            rw [jacMatrix3_apply_vec L v]; dsimp only [invLin, LinearMap.coe_mk, AddHom.coe_mk]
            have hvec : ![Matrix.mulVec M ![v.1, v.2.1, v.2.2] 0,
                Matrix.mulVec M ![v.1, v.2.1, v.2.2] 1,
                Matrix.mulVec M ![v.1, v.2.1, v.2.2] 2] =
                Matrix.mulVec M ![v.1, v.2.1, v.2.2] := by ext i; fin_cases i <;> rfl
            rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
            ext <;> rfl
          right_inv := fun w ↦ by
            rw [jacMatrix3_apply_vec L (invLin w)]
            dsimp only [invLin, LinearMap.coe_mk, AddHom.coe_mk]
            have hvec : ![Matrix.mulVec N ![w.1, w.2.1, w.2.2] 0,
                Matrix.mulVec N ![w.1, w.2.1, w.2.2] 1,
                Matrix.mulVec N ![w.1, w.2.1, w.2.2] 2] =
                Matrix.mulVec N ![w.1, w.2.1, w.2.2] := by ext i; fin_cases i <;> rfl
            rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
            ext <;> rfl }
      continuous_toFun := L.continuous
      continuous_invFun := invLin.continuous_of_finiteDimensional }

/-- The underlying continuous linear map of `continuousLinearEquivOfJacMatrix3DetNeZero L hdet`
is `L`. -/
@[simp] lemma continuousLinearEquivOfJacMatrix3DetNeZero_coe (L : HeisVec →L[ℝ] HeisVec)
    (hdet : (jacMatrix3 L).det ≠ 0) :
    (continuousLinearEquivOfJacMatrix3DetNeZero L hdet : HeisVec →L[ℝ] HeisVec) = L := by
  ext <;> rfl

private def proj1CLM : HeisVec →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def proj2CLM : HeisVec →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def proj3CLM : HeisVec →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma proj1CLM_apply (v : HeisVec) : proj1CLM v = v.1 := rfl
private lemma proj2CLM_apply (v : HeisVec) : proj2CLM v = v.2.1 := rfl
private lemma proj3CLM_apply (v : HeisVec) : proj3CLM v = v.2.2 := rfl

/-- Explicit Fréchet derivative of `(θ, φ, τ) ↦ firstExpTau ε θ φ τ` at `(θ, φ, τ)`. -/
def firstExpTauFDeriv (ε θ φ τ : ℝ) : HeisVec →L[ℝ] HeisVec :=
  let s := Real.sinh θ; let c := Real.cosh θ
  let u := Real.sin φ; let v := Real.cos φ
  let sh := Real.sinh τ; let ch := Real.cosh τ
  let xθ := -(ε / (s ^ 2 * u)) * sh
  let xφ := -(ε / u ^ 2) * ((c * v / s) * sh + (ch - 1))
  let xτ := (ε / (s * u)) * (c * ch + s * v * sh)
  let yθ := -(ε / (s ^ 2 * u)) * (ch - 1)
  let yφ := -(ε / u ^ 2) * (sh + (c * v / s) * (ch - 1))
  let yτ := (ε / (s * u)) * (s * v * ch + c * sh)
  let zθ := -(ε ^ 2 * c / (s ^ 3 * u ^ 2)) * (sh - τ)
  let zφ := -(ε ^ 2 * v / (s ^ 2 * u ^ 3)) * (sh - τ)
  let zτ := (ε ^ 2 / (2 * s ^ 2 * u ^ 2)) * (ch - 1) + (ε ^ 2 / 2) * (ch + 1)
  ((xθ • proj1CLM + xφ • proj2CLM + xτ • proj3CLM).prod
    ((yθ • proj1CLM + yφ • proj2CLM + yτ • proj3CLM).prod
      (zθ • proj1CLM + zφ • proj2CLM + zτ • proj3CLM)))

/-- Determinant of `jacMatrix3 (firstExpTauFDeriv ε θ φ τ)` when `sinh θ * sin φ ≠ 0`. -/
lemma jacMatrix3_firstExpTauFDeriv_det (ε θ φ τ : ℝ)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    (jacMatrix3 (firstExpTauFDeriv ε θ φ τ)).det = firstExpTauJacobian ε θ φ τ := by
  have hsh : Real.sinh θ ≠ 0 := left_ne_zero_of_mul hb
  have hsin : Real.sin φ ≠ 0 := right_ne_zero_of_mul hb
  have h1 : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 - 1 = 0 := by linarith [Real.cosh_sq_sub_sinh_sq θ]
  have h2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq φ]
  have h3 : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 - 1 = 0 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
  rw [jacMatrix3_det_eq, firstExpTauJacobian_def]
  simp only [firstExpTauFDeriv, proj1CLM_apply, proj2CLM_apply, proj3CLM_apply,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  field_simp [hsh, hsin]
  let s := Real.sinh θ; let c := Real.cosh θ
  let u := Real.sin φ; let v := Real.cos φ
  let sh := Real.sinh τ; let ch := Real.cosh τ
  linear_combination
    (c * (-2 * ch ^ 2 * ε ^ 4 * sh * v + 2 * ch ^ 2 * ε ^ 4 * τ * v +
      2 * ch * ε ^ 4 * sh * v - 2 * ch * ε ^ 4 * τ * v + 2 * ε ^ 4 * sh ^ 3 * v -
      2 * ε ^ 4 * sh ^ 2 * τ * v) + 2 * ε ^ 4 * s * sh ^ 2 * v ^ 2 - 2 * ε ^ 4 * s * sh ^ 2 -
      2 * ε ^ 4 * s * sh * τ * v ^ 2 + 2 * ε ^ 4 * s * sh * τ) * h1 +
    (2 * ε ^ 4 * s ^ 3 * sh ^ 2 - 2 * ε ^ 4 * s ^ 3 * sh * τ) * h2 +
    (ch * (-ε ^ 4 * s ^ 3 * u ^ 2 - ε ^ 4 * s) + ε ^ 4 * s ^ 3 * u ^ 2 + 3 * ε ^ 4 * s) * h3

/-- Real-analyticity (`ContDiffAt ℝ ω`) and strict Fréchet differentiability of
`p ↦ firstExpTau ε p.1 p.2.1 p.2.2` whenever `ε ≠ 0` and `sinh θ * sin φ ≠ 0`. -/
lemma contDiffAt_and_hasStrictFDerivAt_firstExpTau {ε θ φ τ : ℝ} (hε : ε ≠ 0)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    ContDiffAt ℝ ω (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2) (θ, φ, τ) ∧
      HasStrictFDerivAt (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2)
        (firstExpTauFDeriv ε θ φ τ) (θ, φ, τ) := by
  have hsh : Real.sinh θ ≠ 0 := left_ne_zero_of_mul hb
  have hsin : Real.sin φ ≠ 0 := right_ne_zero_of_mul hb
  let g : HeisVec → HeisVec := fun p ↦
    ((ε / (Real.sinh p.1 * Real.sin p.2.1)) *
        (Real.cosh p.1 * Real.sinh p.2.2 + Real.sinh p.1 * Real.cos p.2.1 * (Real.cosh p.2.2 - 1)),
     (ε / (Real.sinh p.1 * Real.sin p.2.1)) *
        (Real.sinh p.1 * Real.cos p.2.1 * Real.sinh p.2.2 + Real.cosh p.1 * (Real.cosh p.2.2 - 1)),
     (ε ^ 2 / (2 * (Real.sinh p.1 * Real.sin p.2.1) ^ 2)) * (Real.sinh p.2.2 - p.2.2) +
       (ε ^ 2 / 2) * (Real.sinh p.2.2 + p.2.2))
  have hev_eq : (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2) =ᶠ[𝓝 (θ, φ, τ)] g := by
    filter_upwards [(isOpen_ne.preimage (by fun_prop : Continuous fun p : HeisVec ↦
      Real.sinh p.1 * Real.sin p.2.1)).mem_nhds hb] with p hp
    exact firstExpTau_eq hε hp
  have hg_cd : ContDiffAt ℝ ω g (θ, φ, τ) := by
    dsimp only [g]
    have hp1 : ContDiffAt ℝ ω (fun p : HeisVec ↦ p.1) (θ, φ, τ) := contDiffAt_fst
    have hp2 : ContDiffAt ℝ ω (fun p : HeisVec ↦ p.2.1) (θ, φ, τ) :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have hp3 : ContDiffAt ℝ ω (fun p : HeisVec ↦ p.2.2) (θ, φ, τ) :=
      contDiffAt_snd.comp _ contDiffAt_snd
    have hs1 := Real.contDiff_sinh.contDiffAt.comp _ hp1
    have hc1 := Real.contDiff_cosh.contDiffAt.comp _ hp1
    have hs2 := Real.contDiff_sin.contDiffAt.comp _ hp2
    have hc2 := Real.contDiff_cos.contDiffAt.comp _ hp2
    have hs3 := Real.contDiff_sinh.contDiffAt.comp _ hp3
    have hc3 := (Real.contDiff_cosh.contDiffAt.comp _ hp3).sub
      (contDiffAt_const : ContDiffAt ℝ ω (fun _ : HeisVec ↦ (1 : ℝ)) (θ, φ, τ))
    have hden2_ne : 2 * (Real.sinh θ * Real.sin φ) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 hb)
    exact ((contDiffAt_const.div (hs1.mul hs2) hb).mul
        ((hc1.mul hs3).add ((hs1.mul hc2).mul hc3))).prodMk
      (((contDiffAt_const.div (hs1.mul hs2) hb).mul
          (((hs1.mul hc2).mul hs3).add (hc1.mul hc3))).prodMk
        (((contDiffAt_const.div (contDiffAt_const.mul ((hs1.mul hs2).pow 2)) hden2_ne).mul
          (hs3.sub hp3)).add (contDiffAt_const.mul (hs3.add hp3))))
  have hf_strict : HasStrictFDerivAt (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2)
      (firstExpTauFDeriv ε θ φ τ) (θ, φ, τ) := by
    have hfd_omega : HasFDerivAt g (firstExpTauFDeriv ε θ φ τ) (θ, φ, τ) := by
      have hp1 : HasFDerivAt (fun p : HeisVec ↦ p.1) proj1CLM (θ, φ, τ) := hasFDerivAt_fst
      have hp2 : HasFDerivAt (fun p : HeisVec ↦ p.2.1) proj2CLM (θ, φ, τ) :=
        hasFDerivAt_fst.comp (θ, φ, τ) hasFDerivAt_snd
      have hp3 : HasFDerivAt (fun p : HeisVec ↦ p.2.2) proj3CLM (θ, φ, τ) :=
        hasFDerivAt_snd.comp (θ, φ, τ) hasFDerivAt_snd
      have hsh1 := (Real.hasDerivAt_sinh θ).comp_hasFDerivAt (θ, φ, τ) hp1
      have hch1 := (Real.hasDerivAt_cosh θ).comp_hasFDerivAt (θ, φ, τ) hp1
      have hsin2 := (Real.hasDerivAt_sin φ).comp_hasFDerivAt (θ, φ, τ) hp2
      have hcos2 := (Real.hasDerivAt_cos φ).comp_hasFDerivAt (θ, φ, τ) hp2
      have hsh3 := (Real.hasDerivAt_sinh τ).comp_hasFDerivAt (θ, φ, τ) hp3
      have hch3 := ((Real.hasDerivAt_cosh τ).comp_hasFDerivAt (θ, φ, τ) hp3).sub_const 1
      have hden := hsh1.mul hsin2
      have hinv := ((hasDerivAt_inv hb).comp_hasFDerivAt (θ, φ, τ) hden).const_mul ε
      have hinv2 := ((hasDerivAt_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hb))).comp_hasFDerivAt
        (θ, φ, τ) ((hden.pow 2).const_mul (2 : ℝ))).const_mul (ε ^ 2)
      have h1 := hinv.mul ((hch1.mul hsh3).add ((hsh1.mul hcos2).mul hch3))
      have h2 := hinv.mul (((hsh1.mul hcos2).mul hsh3).add (hch1.mul hch3))
      have h3 := (hinv2.mul (hsh3.sub hp3)).add ((hsh3.add hp3).const_mul (ε ^ 2 / 2))
      refine ((h1.prodMk (h2.prodMk h3)).congr_fderiv ?_).congr_of_eventuallyEq ?_
      · have hch_sh : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
        have hcs_sn : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
        refine ContinuousLinearMap.ext fun v ↦ ?_
        ext <;> simp [firstExpTauFDeriv, proj1CLM_apply, proj2CLM_apply, proj3CLM_apply] <;>
          field_simp [hsh, hsin]
        · linear_combination -(v.1 * Real.sin φ * Real.sinh τ) * hch_sh -
            (v.2.1 * Real.sinh θ ^ 2 * (Real.cosh τ - 1)) * hcs_sn
        · linear_combination -(v.1 * Real.sin φ * (Real.cosh τ - 1)) * hch_sh -
            (v.2.1 * Real.sinh θ ^ 2 * Real.sinh τ) * hcs_sn
        · ring
      · refine Eventually.of_forall fun p ↦ ?_
        ext <;> dsimp only [g, Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply] <;>
          ring
    exact (hg_cd.hasStrictFDerivAt hfd_omega (by decide)).congr_of_eventuallyEq hev_eq.symm
  exact ⟨hg_cd.congr_of_eventuallyEq hev_eq, hf_strict⟩

/-- **Proposition 3 (`prop:conj`, differential and Jacobian determinant)**: when `0 < ε` and
`sinh θ * sin φ ≠ 0`, the map `(t, θ, φ) ↦ firstExp ε θ φ t` is real-analytic (`ContDiffAt ℝ ω`),
has strict Fréchet derivative `L` at `(t, θ, φ)` whose `3 × 3` Jacobian matrix determinant equals
`firstExpJacobian ε θ φ t`. -/
theorem hasStrictFDerivAt_firstExp_and_det {ε θ φ t : ℝ} (hε : 0 < ε)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    ContDiffAt ℝ ω (fun p : HeisVec ↦ firstExp ε p.2.1 p.2.2 p.1) (t, θ, φ) ∧
      ∃ L : HeisVec →L[ℝ] HeisVec,
        HasStrictFDerivAt (fun p : HeisVec ↦ firstExp ε p.2.1 p.2.2 p.1) L (t, θ, φ) ∧
          (jacMatrix3 L).det = firstExpJacobian ε θ φ t := by
  let ψ : HeisVec → HeisVec := fun p ↦ (p.2.1, p.2.2, (Real.sinh p.2.1 * Real.sin p.2.2 / ε) * p.1)
  have hcomp : (fun p : HeisVec ↦ firstExp ε p.2.1 p.2.2 p.1) =ᶠ[𝓝 (t, θ, φ)]
      ((fun q : HeisVec ↦ firstExpTau ε q.1 q.2.1 q.2.2) ∘ ψ) := by
    filter_upwards [(isOpen_ne.preimage (by fun_prop : Continuous fun p : HeisVec ↦
      Real.sinh p.2.1 * Real.sin p.2.2)).mem_nhds hb] with p hbp
    have hbp' : Real.sinh p.2.1 * Real.sin p.2.2 ≠ 0 := hbp
    have hsh_p : Real.sinh p.2.1 ≠ 0 := left_ne_zero_of_mul hbp'
    have hsin_p : Real.sin p.2.2 ≠ 0 := right_ne_zero_of_mul hbp'
    dsimp only [Function.comp_apply, ψ, firstExpTau_def]
    congr 1; field_simp [hε.ne', hsh_p, hsin_p]
  set τ := (Real.sinh θ * Real.sin φ / ε) * t
  obtain ⟨hf_cd, hf_strict⟩ := contDiffAt_and_hasStrictFDerivAt_firstExpTau hε.ne' hb
  have hp1 : HasFDerivAt (fun p : HeisVec ↦ p.1) proj1CLM (t, θ, φ) := hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun p : HeisVec ↦ p.2.1) proj2CLM (t, θ, φ) :=
    hasFDerivAt_fst.comp (t, θ, φ) hasFDerivAt_snd
  have hp3 : HasFDerivAt (fun p : HeisVec ↦ p.2.2) proj3CLM (t, θ, φ) :=
    hasFDerivAt_snd.comp (t, θ, φ) hasFDerivAt_snd
  have hb_div : HasFDerivAt (fun p : HeisVec ↦ Real.sinh p.2.1 * Real.sin p.2.2 / ε)
      ((1 / ε) • (Real.sinh θ • Real.cos φ • proj3CLM + Real.sin φ • Real.cosh θ • proj2CLM))
      (t, θ, φ) := by
    have h0 := (((Real.hasDerivAt_sinh θ).comp_hasFDerivAt (t, θ, φ) hp2).mul
      ((Real.hasDerivAt_sin φ).comp_hasFDerivAt (t, θ, φ) hp3)).const_mul (1 / ε)
    refine (h0.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [Function.comp_apply, proj2CLM_apply, proj3CLM_apply]
    · dsimp only [Function.comp_apply, Pi.mul_apply]; ring
  let Lψ : HeisVec →L[ℝ] HeisVec := proj2CLM.prod (proj3CLM.prod
    ((Real.sinh θ * Real.sin φ / ε) • proj1CLM +
      t • ((1 / ε) • (Real.sinh θ • Real.cos φ • proj3CLM +
        Real.sin φ • Real.cosh θ • proj2CLM))))
  have hψ_cd : ContDiffAt ℝ ω ψ (t, θ, φ) := by
    dsimp only [ψ]
    have h1 : ContDiffAt ℝ ω (fun p : HeisVec ↦ p.1) (t, θ, φ) := contDiffAt_fst
    have h2 : ContDiffAt ℝ ω (fun p : HeisVec ↦ p.2.1) (t, θ, φ) :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have h3 : ContDiffAt ℝ ω (fun p : HeisVec ↦ p.2.2) (t, θ, φ) :=
      contDiffAt_snd.comp _ contDiffAt_snd
    exact h2.prodMk (h3.prodMk ((((Real.contDiff_sinh.contDiffAt.comp _ h2).mul
      (Real.contDiff_sin.contDiffAt.comp _ h3)).div_const ε).mul h1))
  have hψ_strict : HasStrictFDerivAt ψ Lψ (t, θ, φ) :=
    hψ_cd.hasStrictFDerivAt (hp2.prodMk (hp3.prodMk (hb_div.mul hp1))) (by decide)
  refine ⟨(hf_cd.comp (t, θ, φ) hψ_cd).congr_of_eventuallyEq hcomp, _,
    (hf_strict.comp (t, θ, φ) hψ_strict).congr_of_eventuallyEq hcomp.symm, ?_⟩
  have hdet_τ := jacMatrix3_firstExpTauFDeriv_det ε θ φ τ hb
  dsimp only [τ] at hdet_τ
  rw [jacMatrix3_det_eq] at hdet_τ ⊢
  rw [firstExpTauJacobian_def] at hdet_τ
  rw [firstExpJacobian_def]
  have hsh : Real.sinh θ ≠ 0 := left_ne_zero_of_mul hb
  have hsin : Real.sin φ ≠ 0 := right_ne_zero_of_mul hb
  simp only [Lψ, proj1CLM_apply, proj2CLM_apply, proj3CLM_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hdet_τ ⊢
  set M := firstExpTauFDeriv ε θ φ ((Real.sinh θ * Real.sin φ / ε) * t)
  set c₀ := Real.sinh θ * Real.sin φ / ε
  set c₁ := t * (1 / ε * (Real.sin φ * Real.cosh θ))
  set c₂ := t * (1 / ε * (Real.sinh θ * Real.cos φ))
  have hlin1 : M (0, 0, c₀) = c₀ • M (0, 0, 1) := by
    rw [← M.map_smul]; congr 1; ext <;> simp
  have hlin2 : M (1, 0, c₁) = M (1, 0, 0) + c₁ • M (0, 0, 1) := by
    rw [← M.map_smul, ← M.map_add]; congr 1; ext <;> simp
  have hlin3 : M (0, 1, c₂) = M (0, 1, 0) + c₂ • M (0, 0, 1) := by
    rw [← M.map_smul, ← M.map_add]; congr 1; ext <;> simp
  change (M (0, 0, c₀)).1 * (M (1, 0, c₁)).2.1 * (M (0, 1, c₂)).2.2 -
    (M (0, 0, c₀)).1 * (M (0, 1, c₂)).2.1 * (M (1, 0, c₁)).2.2 -
    (M (1, 0, c₁)).1 * (M (0, 0, c₀)).2.1 * (M (0, 1, c₂)).2.2 +
    (M (1, 0, c₁)).1 * (M (0, 1, c₂)).2.1 * (M (0, 0, c₀)).2.2 +
    (M (0, 1, c₂)).1 * (M (0, 0, c₀)).2.1 * (M (1, 0, c₁)).2.2 -
    (M (0, 1, c₂)).1 * (M (1, 0, c₁)).2.1 * (M (0, 0, c₀)).2.2 = _
  rw [hlin1, hlin2, hlin3]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hmul_det : c₀ * firstExpTauJacobian ε θ φ (c₀ * t) =
      ε ^ 3 / (Real.sin φ ^ 2 * Real.sinh θ) *
        (c₀ * t * Real.sinh (c₀ * t) +
          (2 - 2 * Real.cosh (c₀ * t) + c₀ * t * Real.sinh (c₀ * t)) /
            (Real.sin φ ^ 2 * Real.sinh θ ^ 2)) := by
    rw [firstExpTauJacobian_def]
    dsimp only [c₀]; field_simp [hε.ne', hsh, hsin]
  rw [← firstExpTauJacobian_def] at hdet_τ
  rw [← hmul_det, ← hdet_τ]
  ring

/-- **Corollary 1**: for `0 < ε`, `sinh θ * sin φ ≠ 0`, and `0 < t`, the exponential map
`(t, θ, φ) ↦ firstExp ε θ φ t` is a local real-analytic diffeomorphism at `(t, θ, φ)`. -/
theorem firstExp_localDiffeo_of_h3_ne_zero {ε θ φ t : ℝ} (hε : 0 < ε)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) (ht : 0 < t) :
    ∃ e : OpenPartialHomeomorph HeisVec HeisVec,
      (t, θ, φ) ∈ e.source ∧
      (∀ p ∈ e.source, e p = firstExp ε p.2.1 p.2.2 p.1) ∧
      ContDiffOn ℝ ω e e.source ∧
      ContDiffOn ℝ ω e.symm e.target := by
  obtain ⟨hcd, L, hstrict, hdet⟩ := hasStrictFDerivAt_firstExp_and_det hε hb
  have hdet_ne : (jacMatrix3 L).det ≠ 0 := hdet ▸ firstExpJacobian_ne_zero hε hb ht
  have hstrict' : HasStrictFDerivAt (fun p : HeisVec ↦ firstExp ε p.2.1 p.2.2 p.1)
      (continuousLinearEquivOfJacMatrix3DetNeZero L hdet_ne : HeisVec →L[ℝ] HeisVec) (t, θ, φ) := by
    convert hstrict; exact continuousLinearEquivOfJacMatrix3DetNeZero_coe L hdet_ne
  let e₀ := hstrict'.toOpenPartialHomeomorph (fun p : HeisVec ↦ firstExp ε p.2.1 p.2.2 p.1)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hcd.contDiffOn le_rfl (fun _ ↦ rfl)
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp hU_nhds
  let e := e₀.restr (W ∩ e₀.source)
  have he_src : e.source = W ∩ e₀.source := by
    rw [OpenPartialHomeomorph.restr_source, (hW_open.inter e₀.open_source).interior_eq]; ext; simp
  have he₀_cd_src : ContDiffOn ℝ ω (fun p : HeisVec ↦ firstExp ε p.2.1 p.2.2 p.1) e.source := by
    intro p hp; rw [he_src] at hp
    exact (hU_cd p (hW_sub hp.1)).mono (fun q hq ↦ hW_sub (he_src ▸ hq).1)
  refine ⟨e, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [he_src]; exact ⟨hW_mem, hstrict'.mem_toOpenPartialHomeomorph_source⟩
  · exact he₀_cd_src
  · intro y hy
    have hy' : y ∈ e₀.target ∧ e₀.symm y ∈ W ∩ e₀.source := by
      rwa [OpenPartialHomeomorph.restr_target, (hW_open.inter e₀.open_source).interior_eq] at hy
    exact (hstrict'.contDiffAt_toOpenPartialHomeomorph_symm hy'.1
      (he₀_cd_src.contDiffAt (e.open_source.mem_nhds (he_src ▸ hy'.2)))).contDiffWithinAt

end Papers.arxiv_2511_19140
