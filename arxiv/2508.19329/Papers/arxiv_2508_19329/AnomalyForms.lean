module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import Mathlib.Tactic.FinCases

/-!
# 4+1d Chern–Simons Anomaly Differential Forms and Pullback Identities

Formalization of the differential-form anomaly calculations in Section 2 (`sec:NNthm`),
Sections 3.4.2–3.4.4 (`sec:IRanomalies`, `sec:gaugefieldmatch`, `sec:nogo`), and Section 3.5.1
(`sec:case2`) of `arXiv:2508.19329v1` on canonical `TauCeti.SmoothForm` carriers under standard
Lean axioms:

1. **Single Weyl 4+1d Chern–Simons 5-form** (`eq:weylIRanomaly`): gauge variation under
   `A ↦ A + dθ` equals an exact 5-form (integrating to `0` on closed oriented 5-manifolds by
   Stokes' theorem, with boundary 4-form `arxiv.tex:269`), pullback `A_IR = q A_UV`
   (`arxiv.tex:299`), and multi-Weyl anomaly cancellation `{1, 5, -7, -8, 9}` (`arxiv.tex:324`).
2. **Single Dirac 4+1d `U(1)_R × U(1)_L` anomaly 5-form** (`eq:Omega`): exact decomposition as
   `weylCSForm A_R - weylCSForm A_L`, internal matching pullback `A_R = A + q z̃, A_L = A - q z̃`
   to `eq:OmegaUVinternal` up to an exact 5-form, and crystalline matching pullback
   `A_R = A + q_c π z̃, A_L = A` to `eq:OmegaUVsimp` (for `q_c ∈ {0, 1}`) plus the `2πℤ`
   triviality of the mixed axial-gravitational term on closed spin 4-manifolds.
3. **Time-reversal on gauge fields** (`eq:TRtransformation`, `arxiv.tex:721–739`): pullback action
   `Θ(A_f) = -τ* A_f` and `Θ(z̃) = τ* z̃` for an orientation-reversing diffeomorphism `τ`,
   invariance of the closed-manifold Dirac CS action, and TR-compatibility `c ∈ πℤ` for
   `A_R = A + c z̃`.
4. **Disclination IQH reduction & Chern insulator pump** (`eq:disclinationterm`, `eq:layeranomaly`,
   `eq:diracpumpanomaly`, `eq:Ahiggs`, `eq:phiIR`, `eq:vortexgaugenoninv`): exact integration by
   parts to the 2+1d CS term, exact Higgs reduction `2 A_A = dβ` to the boundary 4-form
   `(1/2) (dβ/2π) ∧ A_V ∧ (dA_V/2π)`, and exact gauge variation under `A_V ↦ A_V + dφ` (together
   with a concrete counterexample on `ℝ⁴` documenting the missing factor `1/2` in
   `eq:vortexgaugenoninv`, `arxiv.tex:856`).
-/

public section

namespace Papers.arxiv_2508_19329

open TauCeti
open scoped Manifold ContDiff

section SmoothFormCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem smoothForm_ext {k : ℕ} {φ ψ : SmoothForm I M ℝ k}
    (h : ∀ x v, φ.1 x v = ψ.1 x v) : φ = ψ :=
  Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => h x v)

private theorem roughForm_wedge_zero_right {k l : ℕ} (φ : SmoothForm I M ℝ k) :
    RoughForm.wedge φ.1 (0 : RoughForm I M ℝ l) = 0 := by
  change RoughForm.wedge φ.1 (0 : SmoothForm I M ℝ l).1 = (0 : SmoothForm I M ℝ (k + l)).1
  rw [← SmoothForm.coe_wedge, map_zero]

private theorem roughForm_wedge_zero_left {k l : ℕ} (ψ : SmoothForm I M ℝ l) :
    RoughForm.wedge (0 : RoughForm I M ℝ k) ψ.1 = 0 := by
  change RoughForm.wedge (0 : SmoothForm I M ℝ k).1 ψ.1 = (0 : SmoothForm I M ℝ (k + l)).1
  rw [← SmoothForm.coe_wedge, map_zero, LinearMap.zero_apply]

private theorem wedge_comm_two_two (om η : SmoothForm I M ℝ 2) :
    SmoothForm.wedge om η = SmoothForm.wedge η om := by
  refine smoothForm_ext I fun x v => ?_
  have h := SmoothForm.wedge_comm om η x v
  simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using h

private theorem wedge_comm_one_two (α : SmoothForm I M ℝ 1) (om : SmoothForm I M ℝ 2) :
    SmoothForm.wedge α om = SmoothForm.wedge om α := by
  refine smoothForm_ext I fun x v => ?_
  have h := SmoothForm.wedge_comm α om x v
  simpa using h

private theorem wedge_assoc_122 (α : SmoothForm I M ℝ 1) (om η : SmoothForm I M ℝ 2) :
    SmoothForm.wedge (SmoothForm.wedge α om) η = SmoothForm.wedge α (SmoothForm.wedge om η) := by
  refine smoothForm_ext I fun x v => ?_
  simpa using SmoothForm.wedge_assoc_apply α om η x v

private theorem wedge_assoc_212 (om : SmoothForm I M ℝ 2) (α : SmoothForm I M ℝ 1)
    (η : SmoothForm I M ℝ 2) :
    SmoothForm.wedge (SmoothForm.wedge om α) η = SmoothForm.wedge om (SmoothForm.wedge α η) := by
  refine smoothForm_ext I fun x v => ?_
  simpa using SmoothForm.wedge_assoc_apply om α η x v

private theorem wedge_two_one_two (om : SmoothForm I M ℝ 2) (α : SmoothForm I M ℝ 1)
    (η : SmoothForm I M ℝ 2) :
    SmoothForm.wedge om (SmoothForm.wedge α η) = SmoothForm.wedge α (SmoothForm.wedge om η) := by
  rw [← wedge_assoc_212, ← wedge_comm_one_two I α om, wedge_assoc_122]

private theorem mextDeriv_one_zero (θ : SmoothForm I M ℝ 0) :
    mextDerivₗ I 1 (mextDerivₗ I 0 θ) = 0 := by
  refine smoothForm_ext I fun x v => ?_
  rw [mextDerivₗ_apply, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  rfl

private theorem mextDeriv_one_wedge_one_two (α β γ : SmoothForm I M ℝ 1) :
    mextDerivₗ I 4 (SmoothForm.wedge α (SmoothForm.wedge β (mextDerivₗ I 1 γ))) =
      SmoothForm.wedge (mextDerivₗ I 1 α) (SmoothForm.wedge β (mextDerivₗ I 1 γ)) -
      SmoothForm.wedge α (SmoothForm.wedge (mextDerivₗ I 1 β) (mextDerivₗ I 1 γ)) := by
  have hd2 : mextDeriv (mextDeriv γ.1) = 0 := SmoothForm.mextDeriv_mextDeriv γ
  refine smoothForm_ext I fun x v => ?_
  rw [mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  have hinner : mextDeriv (SmoothForm.wedge β (mextDerivₗ I 1 γ)).1 =
      (SmoothForm.wedge (mextDerivₗ I 1 β) (mextDerivₗ I 1 γ)).1 := by
    funext y; ext w
    rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, SmoothForm.coe_wedge,
      mextDerivₗ_apply, mextDerivₗ_apply, hd2, roughForm_wedge_zero_right I β]
    simp
  rw [hinner, ← mextDerivₗ_apply I 1 α, ← SmoothForm.coe_wedge, ← SmoothForm.coe_wedge]
  simp [sub_eq_add_neg]

private theorem mextDeriv_zero_wedge_four (f : SmoothForm I M ℝ 0) (om : SmoothForm I M ℝ 4)
    (hom : mextDerivₗ I 4 om = 0) :
    mextDerivₗ I 4 (SmoothForm.wedge f om) = SmoothForm.wedge (mextDerivₗ I 0 f) om := by
  refine smoothForm_ext I fun x v => ?_
  rw [mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  have hom0 : mextDeriv om.1 = 0 := by
    have h := congrArg Subtype.val hom; simpa [mextDerivₗ_apply] using h
  rw [hom0, roughForm_wedge_zero_right I f, ← mextDerivₗ_apply I 0 f, ← SmoothForm.coe_wedge]
  simp

private theorem mextDeriv_wedge_d_d (α β : SmoothForm I M ℝ 1) :
    mextDerivₗ I 4 (SmoothForm.wedge (mextDerivₗ I 1 α) (mextDerivₗ I 1 β)) = 0 := by
  have hdα : mextDeriv (mextDerivₗ I 1 α).1 = 0 := by
    rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  have hdβ : mextDeriv (mextDerivₗ I 1 β).1 = 0 := by
    rw [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  refine smoothForm_ext I fun x v => ?_
  rw [mextDerivₗ_apply, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply, hdα, hdβ,
    roughForm_wedge_zero_left I (mextDerivₗ I 1 β),
    roughForm_wedge_zero_right I (mextDerivₗ I 1 α)]
  simp

/-- Elementary Chern–Simons 5-form monomial `A ∧ dB ∧ dC` on a smooth manifold `M`. -/
noncomputable def csTriple (A B C : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 5 :=
  SmoothForm.wedge A (SmoothForm.wedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 C))

theorem csTriple_def (A B C : SmoothForm I M ℝ 1) :
    csTriple I A B C =
      SmoothForm.wedge A (SmoothForm.wedge (mextDerivₗ I 1 B) (mextDerivₗ I 1 C)) := (rfl)

theorem csTriple_swap (A B C : SmoothForm I M ℝ 1) : csTriple I A B C = csTriple I A C B := by
  rw [csTriple, csTriple, wedge_comm_two_two]

/-- Integration-by-parts identity `A ∧ dB ∧ dC - B ∧ dA ∧ dC = d(B ∧ A ∧ dC)`. -/
theorem csTriple_sub_swap_exact (A B C : SmoothForm I M ℝ 1) :
    csTriple I A B C - csTriple I B A C =
      mextDerivₗ I 4 (SmoothForm.wedge B (SmoothForm.wedge A (mextDerivₗ I 1 C))) := by
  rw [mextDeriv_one_wedge_one_two, wedge_two_one_two]
  rfl

private theorem csTriple_add_left (A₁ A₂ B C : SmoothForm I M ℝ 1) :
    csTriple I (A₁ + A₂) B C = csTriple I A₁ B C + csTriple I A₂ B C := by
  simp only [csTriple, map_add, LinearMap.add_apply]

private theorem csTriple_add_mid (A B₁ B₂ C : SmoothForm I M ℝ 1) :
    csTriple I A (B₁ + B₂) C = csTriple I A B₁ C + csTriple I A B₂ C := by
  simp only [csTriple, map_add, LinearMap.add_apply]

private theorem csTriple_add_right (A B C₁ C₂ : SmoothForm I M ℝ 1) :
    csTriple I A B (C₁ + C₂) = csTriple I A B C₁ + csTriple I A B C₂ := by
  simp only [csTriple, map_add]

private theorem csTriple_smul_left (r : ℝ) (A B C : SmoothForm I M ℝ 1) :
    csTriple I (r • A) B C = r • csTriple I A B C := by
  simp only [csTriple, map_smul, LinearMap.smul_apply]

private theorem csTriple_smul_mid (r : ℝ) (A B C : SmoothForm I M ℝ 1) :
    csTriple I A (r • B) C = r • csTriple I A B C := by
  simp only [csTriple, map_smul, LinearMap.smul_apply]

private theorem csTriple_smul_right (r : ℝ) (A B C : SmoothForm I M ℝ 1) :
    csTriple I A B (r • C) = r • csTriple I A B C := by
  simp only [csTriple, map_smul]

private theorem csTriple_sub_left (A₁ A₂ B C : SmoothForm I M ℝ 1) :
    csTriple I (A₁ - A₂) B C = csTriple I A₁ B C - csTriple I A₂ B C := by
  simp only [csTriple, map_sub, LinearMap.sub_apply]

private theorem csTriple_sub_mid (A B₁ B₂ C : SmoothForm I M ℝ 1) :
    csTriple I A (B₁ - B₂) C = csTriple I A B₁ C - csTriple I A B₂ C := by
  simp only [csTriple, map_sub, LinearMap.sub_apply]

private theorem csTriple_sub_right (A B C₁ C₂ : SmoothForm I M ℝ 1) :
    csTriple I A B (C₁ - C₂) = csTriple I A B C₁ - csTriple I A B C₂ := by
  simp only [csTriple, map_sub]

private theorem csTriple_expand_add (A B : SmoothForm I M ℝ 1) :
    csTriple I (A + B) (A + B) (A + B) =
      csTriple I A A A + (2 : ℝ) • csTriple I A A B + csTriple I A B B +
      csTriple I B A A + (2 : ℝ) • csTriple I B A B + csTriple I B B B := by
  simp only [csTriple_add_left, csTriple_add_mid, csTriple_add_right]
  rw [csTriple_swap I A B A, csTriple_swap I B B A]
  module

private theorem csTriple_expand_sub (A B : SmoothForm I M ℝ 1) :
    csTriple I (A - B) (A - B) (A - B) =
      csTriple I A A A - (2 : ℝ) • csTriple I A A B + csTriple I A B B -
      csTriple I B A A + (2 : ℝ) • csTriple I B A B - csTriple I B B B := by
  simp only [csTriple_sub_left, csTriple_sub_mid, csTriple_sub_right]
  rw [csTriple_swap I A B A, csTriple_swap I B B A]
  module

/-! ## 1. Single Weyl 4+1d Chern–Simons 5-Form (`eq:weylIRanomaly`, `sec:NNthm`) -/

/-- Bulk 4+1d SPT Chern–Simons 5-form integrand for a single 3+1d Weyl fermion
(`eq:weylIRanomaly`, `arxiv.tex:262–264`). -/
noncomputable def weylCSForm (A : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    SmoothForm I M ℝ 5 :=
  ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) • csTriple I A A A +
    ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge A trRR

theorem weylCSForm_def (A : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    weylCSForm I A trRR =
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) • csTriple I A A A +
        ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge A trRR := (rfl)

/-- Boundary 4-form `∂Ω_IR` induced by a gauge shift `A ↦ A + dθ` (`arxiv.tex:269`). -/
noncomputable def weylBoundaryForm (θ : SmoothForm I M ℝ 0) (A : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) : SmoothForm I M ℝ 4 :=
  ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) •
      SmoothForm.wedge θ (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A)) +
    ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge θ trRR

theorem weylBoundaryForm_def (θ : SmoothForm I M ℝ 0) (A : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    weylBoundaryForm I θ A trRR =
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) •
          SmoothForm.wedge θ (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A)) +
        ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge θ trRR := (rfl)

/-- Under `A ↦ A + dθ` (with closed curvature 4-form `trRR`), the Weyl Chern–Simons 5-form
shifts by the exact 5-form `d(weylBoundaryForm θ A trRR)` (`arxiv.tex:267–273`). -/
theorem weylCSForm_gauge_variation (θ : SmoothForm I M ℝ 0) (A : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) (hclosed : mextDerivₗ I 4 trRR = 0) :
    weylCSForm I (A + mextDerivₗ I 0 θ) trRR - weylCSForm I A trRR =
      mextDerivₗ I 4 (weylBoundaryForm I θ A trRR) := by
  have hd : mextDerivₗ I 1 (A + mextDerivₗ I 0 θ) = mextDerivₗ I 1 A := by
    rw [map_add, mextDeriv_one_zero, add_zero]
  have hcs : csTriple I (A + mextDerivₗ I 0 θ) (A + mextDerivₗ I 0 θ) (A + mextDerivₗ I 0 θ) -
      csTriple I A A A =
      SmoothForm.wedge (mextDerivₗ I 0 θ)
        (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A)) := by
    simp only [csTriple, hd, map_add, LinearMap.add_apply, add_sub_cancel_left]
  have hrhs : mextDerivₗ I 4 (weylBoundaryForm I θ A trRR) =
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) •
          SmoothForm.wedge (mextDerivₗ I 0 θ)
            (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A)) +
        ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge (mextDerivₗ I 0 θ) trRR := by
    rw [weylBoundaryForm, map_add, map_smul, map_smul,
      mextDeriv_zero_wedge_four I θ _ (mextDeriv_wedge_d_d I A A),
      mextDeriv_zero_wedge_four I θ trRR hclosed]
  rw [weylCSForm, weylCSForm, hrhs]
  have h1 : ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) •
      csTriple I (A + mextDerivₗ I 0 θ) (A + mextDerivₗ I 0 θ) (A + mextDerivₗ I 0 θ) -
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) • csTriple I A A A =
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) •
        SmoothForm.wedge (mextDerivₗ I 0 θ)
          (SmoothForm.wedge (mextDerivₗ I 1 A) (mextDerivₗ I 1 A)) := by
    rw [← smul_sub, hcs]
  have h2 : ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) •
      SmoothForm.wedge (A + mextDerivₗ I 0 θ) trRR -
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge A trRR =
      ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge (mextDerivₗ I 0 θ) trRR := by
    simp only [map_add, LinearMap.add_apply, smul_add, add_sub_cancel_left]
  calc
    _ = (((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) •
          csTriple I (A + mextDerivₗ I 0 θ) (A + mextDerivₗ I 0 θ) (A + mextDerivₗ I 0 θ) -
        ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3)) • csTriple I A A A) +
        (((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) •
          SmoothForm.wedge (A + mextDerivₗ I 0 θ) trRR -
        ((1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24)) • SmoothForm.wedge A trRR) := by abel
    _ = _ := by rw [h1, h2]

/-- UV pullback of the single-Weyl anomaly under `A_IR = q A_UV` (`arxiv.tex:293–301`). -/
theorem weylCSForm_pullback_charge (q : ℤ) (A : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    weylCSForm I ((q : ℝ) • A) trRR =
      ((1 / (2 * (4 * Real.pi ^ 2))) * ((q : ℝ) ^ 3 / 3)) • csTriple I A A A +
        ((1 / (2 * (4 * Real.pi ^ 2))) * ((q : ℝ) / 24)) • SmoothForm.wedge A trRR := by
  simp only [weylCSForm, csTriple_smul_left, csTriple_smul_mid, csTriple_smul_right, map_smul,
    LinearMap.smul_apply, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Multi-Weyl anomaly cancellation: a collection of Weyl fermions with `U(1)_UV` charges `q_j`
satisfying `∑ q_j = 0` and `∑ q_j^3 = 0` has vanishing total 4+1d UV anomaly (`arxiv.tex:324`). -/
theorem multiWeylCSForm_cancel {ι : Type*} (s : Finset ι) (q : ι → ℤ)
    (h1 : ∑ j ∈ s, q j = 0) (h3 : ∑ j ∈ s, (q j) ^ 3 = 0)
    (A : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    ∑ j ∈ s, weylCSForm I ((q j : ℝ) • A) trRR = 0 := by
  have h1R : ∑ j ∈ s, (q j : ℝ) = 0 := by exact_mod_cast h1
  have h3R : ∑ j ∈ s, (q j : ℝ) ^ 3 = 0 := by exact_mod_cast h3
  simp only [weylCSForm_pullback_charge, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hc3 : ∑ j ∈ s, 1 / (2 * (4 * Real.pi ^ 2)) * ((q j : ℝ) ^ 3 / 3) = 0 := by
    calc
      _ = (1 / (2 * (4 * Real.pi ^ 2)) / 3) * ∑ j ∈ s, (q j : ℝ) ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h3R, mul_zero]
  have hc1 : ∑ j ∈ s, 1 / (2 * (4 * Real.pi ^ 2)) * ((q j : ℝ) / 24) = 0 := by
    calc
      _ = (1 / (2 * (4 * Real.pi ^ 2)) / 24) * ∑ j ∈ s, (q j : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h1R, mul_zero]
  rw [hc3, hc1, zero_smul, zero_smul, add_zero]

/-- Explicit 5-Weyl anomaly-free charge assignment `{1, 5, -7, -8, 9}` (`arxiv.tex:324` fn.). -/
theorem fiveWeyl_charges_cancel (A : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    let q : Fin 5 → ℤ := ![1, 5, -7, -8, 9]
    (∑ j : Fin 5, q j = 0) ∧ (∑ j : Fin 5, (q j) ^ 3 = 0) ∧
      ∑ j : Fin 5, weylCSForm I ((q j : ℝ) • A) trRR = 0 := by
  dsimp only
  have h1 : ∑ j : Fin 5, (![1, 5, -7, -8, 9] : Fin 5 → ℤ) j = 0 := by decide
  have h3 : ∑ j : Fin 5, ((![1, 5, -7, -8, 9] : Fin 5 → ℤ) j) ^ 3 = 0 := by decide
  exact ⟨h1, h3, multiWeylCSForm_cancel I Finset.univ ![1, 5, -7, -8, 9] h1 h3 A trRR⟩

/-! ## 2. Single Dirac 4+1d Anomaly and UV–IR Pullbacks (`eq:Omega`, `eq:OmegaUVinternal`,
`eq:OmegaUVsimp`) -/

/-- Bulk 4+1d SPT topological response 5-form for a single 3+1d Dirac fermion (`eq:Omega`,
`arxiv.tex:638–640`): difference of right- and left-handed Weyl Chern–Simons 5-forms. -/
noncomputable def diracCSForm (A_R A_L : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    SmoothForm I M ℝ 5 :=
  weylCSForm I A_R trRR - weylCSForm I A_L trRR

theorem diracCSForm_def (A_R A_L : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    diracCSForm I A_R A_L trRR = weylCSForm I A_R trRR - weylCSForm I A_L trRR := (rfl)

/-- Explicit formula matching `eq:Omega` (`arxiv.tex:638–640`). -/
theorem diracCSForm_eq (A_R A_L : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    diracCSForm I A_R A_L trRR =
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2)) •
          (csTriple I A_R A_R A_R - csTriple I A_L A_L A_L) +
        ((1 / 2) * (1 / (96 * Real.pi ^ 2))) • SmoothForm.wedge (A_R - A_L) trRR := by
  rw [diracCSForm, weylCSForm, weylCSForm, map_sub, LinearMap.sub_apply]
  have hc1 : (1 / (2 * (4 * Real.pi ^ 2))) * (1 / 3) =
      (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) := by ring
  have hc2 : (1 / (2 * (4 * Real.pi ^ 2))) * (1 / 24) =
      (1 / 2) * (1 / (96 * Real.pi ^ 2)) := by ring
  rw [hc1, hc2]; module

/-- Internal-symmetry UV anomaly 5-form `Ω_UV^int` (`eq:OmegaUVinternal`, `arxiv.tex:677–679`). -/
noncomputable def internalUVAnomalyForm (q : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) : SmoothForm I M ℝ 5 :=
  (q / (2 * Real.pi) ^ 2) • csTriple I zT A A +
    (q ^ 3 / (3 * (2 * Real.pi) ^ 2)) • csTriple I zT zT zT +
    (q / (96 * Real.pi ^ 2)) • SmoothForm.wedge zT trRR

theorem internalUVAnomalyForm_def (q : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    internalUVAnomalyForm I q A zT trRR =
      (q / (2 * Real.pi) ^ 2) • csTriple I zT A A +
        (q ^ 3 / (3 * (2 * Real.pi) ^ 2)) • csTriple I zT zT zT +
        (q / (96 * Real.pi ^ 2)) • SmoothForm.wedge zT trRR := (rfl)

/-- Exact pullback identity `A_R = A + q z̃`, `A_L = A - q z̃` (`eq:matchinginternalA` →
`eq:OmegaUVinternal`, `arxiv.tex:671–680`) up to an exact 5-form. -/
theorem diracCSForm_internal_pullback (q : ℝ) (A zT : SmoothForm I M ℝ 1)
    (trRR : SmoothForm I M ℝ 4) :
    diracCSForm I (A + q • zT) (A - q • zT) trRR =
      internalUVAnomalyForm I q A zT trRR +
        ((2 * q) / (3 * (2 * Real.pi) ^ 2)) •
          mextDerivₗ I 4 (SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 A))) := by
  rw [diracCSForm_eq, internalUVAnomalyForm, ← csTriple_sub_swap_exact I A zT A,
    csTriple_expand_add, csTriple_expand_sub]
  simp only [csTriple_smul_left, csTriple_smul_mid, csTriple_smul_right,
    show A + q • zT - (A - q • zT) = (2 * q) • zT by module, map_smul, LinearMap.smul_apply,
    smul_smul]
  have hc1 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (4 * q) =
      (2 * q) / (3 * (2 * Real.pi) ^ 2) := by ring
  have hc2 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * q) +
      (2 * q) / (3 * (2 * Real.pi) ^ 2) = q / (2 * Real.pi) ^ 2 := by ring
  have hc3 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (q * (q * q))) =
      q ^ 3 / (3 * (2 * Real.pi) ^ 2) := by ring
  have hc4 : (1 / 2) * (1 / (96 * Real.pi ^ 2)) * (2 * q) = q / (96 * Real.pi ^ 2) := by ring
  have hcomb :
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2)) •
        (csTriple I A A A + (2 * q) • csTriple I A A zT + (q * q) • csTriple I A zT zT +
          q • csTriple I zT A A + (2 * (q * q)) • csTriple I zT A zT +
          (q * (q * q)) • csTriple I zT zT zT -
        (csTriple I A A A - (2 * q) • csTriple I A A zT + (q * q) • csTriple I A zT zT -
          q • csTriple I zT A A + (2 * (q * q)) • csTriple I zT A zT -
          (q * (q * q)) • csTriple I zT zT zT)) =
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (4 * q)) • csTriple I A A zT +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * q)) • csTriple I zT A A +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (q * (q * q)))) •
        csTriple I zT zT zT := by module
  rw [hcomb, hc1, hc3, hc4, ← hc2, csTriple_swap I A zT A]
  module

/-- Crystalline UV anomaly 5-form `Ω_UV^crys` (`eq:OmegaUVsimp`, `arxiv.tex:714–716`). -/
noncomputable def crystalUVAnomalyForm (qc : ℝ) (A zT : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ 5 :=
  ((qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2)) • csTriple I zT A A +
    ((qc * Real.pi / 2) * (1 / 12)) • csTriple I zT zT zT +
    ((qc * Real.pi / 2) * (1 / (4 * Real.pi))) • csTriple I zT zT A

theorem crystalUVAnomalyForm_def (qc : ℝ) (A zT : SmoothForm I M ℝ 1) :
    crystalUVAnomalyForm I qc A zT =
      ((qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2)) • csTriple I zT A A +
        ((qc * Real.pi / 2) * (1 / 12)) • csTriple I zT zT zT +
        ((qc * Real.pi / 2) * (1 / (4 * Real.pi))) • csTriple I zT zT A := (rfl)

/-- Exact 4-form primitive discarded by Stokes' theorem in deriving `eq:OmegaUVsimp`. -/
noncomputable def crystalExactBoundaryForm (qc : ℝ) (A zT : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ 4 :=
  ((qc * Real.pi) / (3 * (2 * Real.pi) ^ 2)) •
      SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 A)) +
    ((qc * Real.pi) ^ 2 / (6 * (2 * Real.pi) ^ 2)) •
      SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 zT))

theorem crystalExactBoundaryForm_def (qc : ℝ) (A zT : SmoothForm I M ℝ 1) :
    crystalExactBoundaryForm I qc A zT =
      ((qc * Real.pi) / (3 * (2 * Real.pi) ^ 2)) •
          SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 A)) +
        ((qc * Real.pi) ^ 2 / (6 * (2 * Real.pi) ^ 2)) •
          SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 zT)) := (rfl)

/-- Exact pullback identity `A_R = A + q_c π z̃`, `A_L = A` (`eq:matchingcrystalA` →
`eq:OmegaUVsimp`, `arxiv.tex:707–718`) for `q_c ∈ {0, 1}`, up to the mixed gravitational term and
an exact 5-form. -/
theorem diracCSForm_crystal_pullback {qc : ℝ} (hqc : qc = 0 ∨ qc = 1)
    (A zT : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    diracCSForm I (A + (qc * Real.pi) • zT) A trRR =
      crystalUVAnomalyForm I qc A zT +
        ((qc * Real.pi / 2) * (1 / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR +
        mextDerivₗ I 4 (crystalExactBoundaryForm I qc A zT) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hqc2 : qc ^ 2 = qc := by rcases hqc with rfl | rfl <;> norm_num
  have hqc3 : qc ^ 3 = qc := by rcases hqc with rfl | rfl <;> norm_num
  rw [diracCSForm_eq, crystalUVAnomalyForm, crystalExactBoundaryForm, map_add, map_smul, map_smul,
    ← csTriple_sub_swap_exact I A zT A, ← csTriple_sub_swap_exact I A zT zT,
    csTriple_expand_add]
  simp only [csTriple_smul_left, csTriple_smul_mid, csTriple_smul_right,
    add_sub_cancel_left, map_smul, LinearMap.smul_apply, smul_smul]
  set c := qc * Real.pi
  have hc1 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * c) =
      c / (3 * (2 * Real.pi) ^ 2) := by ring
  have hc2 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (c * c) =
      c ^ 2 / (6 * (2 * Real.pi) ^ 2) := by ring
  have hc3 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * c +
      c / (3 * (2 * Real.pi) ^ 2) = (qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2) := by
    dsimp only [c]; ring
  have hc4 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (c * c)) +
      c ^ 2 / (6 * (2 * Real.pi) ^ 2) = (qc * Real.pi / 2) * (1 / (4 * Real.pi)) := by
    dsimp only [c]
    field_simp [hpi]; nlinarith [hqc2]
  have hc5 : (1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (c * (c * c)) =
      (qc * Real.pi / 2) * (1 / 12) := by
    dsimp only [c]
    field_simp [hpi]; nlinarith [hqc3]
  have hc6 : (1 / 2) * (1 / (96 * Real.pi ^ 2)) * c =
      (qc * Real.pi / 2) * (1 / (96 * Real.pi ^ 2)) := by dsimp only [c]; ring
  have hcomb :
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2)) •
        (csTriple I A A A + (2 * c) • csTriple I A A zT + (c * c) • csTriple I A zT zT +
          c • csTriple I zT A A + (2 * (c * c)) • csTriple I zT A zT +
          (c * (c * c)) • csTriple I zT zT zT - csTriple I A A A) =
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * c)) • csTriple I A A zT +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (c * c)) • csTriple I A zT zT +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * c) • csTriple I zT A A +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (2 * (c * c))) • csTriple I zT A zT +
      ((1 / 2) * (1 / 3) * (1 / (2 * Real.pi) ^ 2) * (c * (c * c))) • csTriple I zT zT zT := by
    module
  rw [hcomb, hc1, hc2, hc5, hc6, ← hc3, ← hc4, csTriple_swap I A zT A, csTriple_swap I zT A zT]
  module

/-- On a closed 4-dimensional spin manifold where `(1/2) ∫ (1/(96π²)) Tr[R ∧ R] ∈ 2ℤ`
(`arxiv.tex:642`), the crystalline mixed axial-gravitational contribution `q_c π · (2m)` is an
integer multiple of `2π` and therefore trivial (`arxiv.tex:718`). -/
theorem crystal_gravitational_term_trivial_mod_two_pi (qc m : ℤ) :
    (qc : ℝ) * Real.pi * (2 * (m : ℝ)) = ((qc * m : ℤ) : ℝ) * (2 * Real.pi) := by
  push_cast; ring

/-! ## 3. Time-Reversal Action on Gauge Fields (`eq:TRtransformation`, `arxiv.tex:721–739`) -/

/-- Time-reversal action on a `U(1)` gauge 1-form along a smooth time-reversal diffeomorphism `τ`:
`Θ(A) = -τ* A` (`eq:TRtransformation`, `arxiv.tex:723–730`). -/
noncomputable def trGaugeAct (τ : M ≃ₘ⟮I, I⟯ M) (A : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 1 :=
  -SmoothForm.mpullback τ τ.contMDiff A

/-- Time-reversal action on a crystalline gauge 1-form along `τ`: `Θ(z̃) = +τ* z̃`
(`arxiv.tex:732–738`). -/
noncomputable def trCrystalAct (τ : M ≃ₘ⟮I, I⟯ M) (zT : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ 1 :=
  SmoothForm.mpullback τ τ.contMDiff zT

theorem trGaugeAct_def (τ : M ≃ₘ⟮I, I⟯ M) (A : SmoothForm I M ℝ 1) :
    trGaugeAct I τ A = -SmoothForm.mpullback τ τ.contMDiff A := (rfl)

theorem trCrystalAct_def (τ : M ≃ₘ⟮I, I⟯ M) (zT : SmoothForm I M ℝ 1) :
    trCrystalAct I τ zT = SmoothForm.mpullback τ τ.contMDiff zT := (rfl)

/-- Under time-reversal `A_f ↦ -τ* A_f` and `trRR ↦ τ* trRR`, the 4+1d Dirac Chern–Simons 5-form
transforms as `diracCSForm (-τ* A_R) (-τ* A_L) (τ* trRR) = -τ* (diracCSForm A_R A_L trRR)`. -/
theorem diracCSForm_tr_pullback (τ : M ≃ₘ⟮I, I⟯ M)
    (A_R A_L : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    diracCSForm I (trGaugeAct I τ A_R) (trGaugeAct I τ A_L)
        (SmoothForm.mpullback τ τ.contMDiff trRR) =
      -SmoothForm.mpullback τ τ.contMDiff (diracCSForm I A_R A_L trRR) := by
  have hcs (A : SmoothForm I M ℝ 1) :
      csTriple I (-SmoothForm.mpullback τ τ.contMDiff A)
          (-SmoothForm.mpullback τ τ.contMDiff A)
          (-SmoothForm.mpullback τ τ.contMDiff A) =
        -SmoothForm.mpullback τ τ.contMDiff (csTriple I A A A) := by
    simp only [csTriple, map_neg, LinearMap.neg_apply, SmoothForm.mextDerivₗ_mpullback, neg_neg]
    rw [← SmoothForm.mpullback_wedge, ← SmoothForm.mpullback_wedge]
  have hw (A : SmoothForm I M ℝ 1) :
      SmoothForm.wedge (-SmoothForm.mpullback τ τ.contMDiff A)
          (SmoothForm.mpullback τ τ.contMDiff trRR) =
        -SmoothForm.mpullback τ τ.contMDiff (SmoothForm.wedge A trRR) := by
    simp only [map_neg, LinearMap.neg_apply]
    rw [← SmoothForm.mpullback_wedge]
  rw [diracCSForm, diracCSForm, weylCSForm, weylCSForm, weylCSForm, weylCSForm,
    trGaugeAct, trGaugeAct, hcs, hcs, hw, hw]
  simp only [map_sub, map_add, map_smul]
  module

/-- Time-reversal compatibility of the gauge-field matching `A_R = A + c z̃` (`arxiv.tex:739`):
equality of Wilson loops `e^{i ∮ (-τ* A - c τ* z̃)} = e^{i ∮ (-τ* A + c τ* z̃)}` for all integer
crystalline fluxes `α ∈ ℤ` holds iff `c ∈ πℤ` (i.e., `c ≡ 0` or `π mod 2π`). -/
theorem tr_matching_coeff_quantized (c : ℝ) :
    (∀ α : ℤ, Circle.exp (-(c * (α : ℝ))) = Circle.exp (c * (α : ℝ))) ↔
      ∃ n : ℤ, c = n * Real.pi := by
  constructor
  · intro h
    have h1 := h 1
    simp only [Int.cast_one, mul_one] at h1
    have h2 : Circle.exp (2 * c) = 1 := by
      have hmul := congrArg (Circle.exp c * ·) h1
      rw [← Circle.exp_add, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero] at hmul
      simpa [two_mul] using hmul.symm
    have hC : Complex.exp ((2 * c : ℝ) * Complex.I) = 1 := by
      simpa [Circle.coe_exp] using congrArg (fun z : Circle => (z : ℂ)) h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hC
    have hreal : (2 * c : ℝ) = n * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero, add_zero, zero_mul] at him
      simpa [mul_assoc, mul_left_comm, mul_comm] using him
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩ α
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-(n * α), ?_⟩
    push_cast; ring

/-! ## 4. Disclination IQH Reduction, Layer `θ`-Term, and Chern Insulator Pump (`sec:nogo`,
`sec:case2`) -/

/-- Exact integration-by-parts identity rewriting the leading crystalline anomaly term into the
`d z̃ ∧ A ∧ dA` disclination form (`eq:disclinationterm`, `arxiv.tex:749–753`). -/
theorem disclination_ibp_identity (qc : ℝ) (A zT : SmoothForm I M ℝ 1) :
    ((qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2)) • csTriple I zT A A =
      ((qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2)) • csTriple I A zT A -
        ((qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2)) •
          mextDerivₗ I 4 (SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 A))) := by
  rw [← csTriple_sub_swap_exact I A zT A]; module

/-- Numerical reduction of the disclination 2+1d integer quantum Hall CS prefactor
(`eq:disclinationterm`, `arxiv.tex:751`) and the 3+1d layer `θ`-term prefactor
(`eq:layeranomaly`, `arxiv.tex:759`). -/
theorem disclination_and_layer_coeffs (qc N : ℝ) :
    (qc * Real.pi / 2) * ((2 * N) / (2 * Real.pi)) * (1 / (2 * Real.pi)) =
        (qc * N / 2) * (1 / (2 * Real.pi)) ∧
      (qc * N / 2) * (1 / (2 * Real.pi)) = qc * N / (4 * Real.pi) ∧
      (qc * Real.pi / 2) * (1 / (2 * Real.pi) ^ 2) = qc * Real.pi / (8 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hpi] <;> ring

/-- Vector-axial rewriting of the 4+1d Dirac chiral anomaly under `A_R = A_V + A_A`,
`A_L = A_V - A_A` (`eq:diracpumpanomaly`, `arxiv.tex:836–839`). -/
theorem diracCSForm_vector_axial (A_V A_A : SmoothForm I M ℝ 1) :
    diracCSForm I (A_V + A_A) (A_V - A_A) 0 =
      (1 / (2 * Real.pi) ^ 2) • csTriple I A_A A_V A_V +
        (1 / (3 * (2 * Real.pi) ^ 2)) • csTriple I A_A A_A A_A +
        (2 / (3 * (2 * Real.pi) ^ 2)) •
          mextDerivₗ I 4 (SmoothForm.wedge A_A (SmoothForm.wedge A_V (mextDerivₗ I 1 A_V))) := by
  have h := diracCSForm_internal_pullback I 1 A_V A_A 0
  simpa [internalUVAnomalyForm] using h

/-- Boundary 4-form `(1/2) (dβ / 2π) ∧ A_V ∧ (dA_V / 2π)` of the Higgsed Chern insulator pump
(`eq:phiIR`, `arxiv.tex:849–850`). -/
noncomputable def vortexPumpBoundaryForm (dβ A_V : SmoothForm I M ℝ 1) : SmoothForm I M ℝ 4 :=
  (1 / (2 * (2 * Real.pi) ^ 2)) • SmoothForm.wedge dβ (SmoothForm.wedge A_V (mextDerivₗ I 1 A_V))

theorem vortexPumpBoundaryForm_def (dβ A_V : SmoothForm I M ℝ 1) :
    vortexPumpBoundaryForm I dβ A_V =
      (1 / (2 * (2 * Real.pi) ^ 2)) •
        SmoothForm.wedge dβ (SmoothForm.wedge A_V (mextDerivₗ I 1 A_V)) := (rfl)

/-- Under the Higgs condition `2 A_A = dβ` (`eq:Ahiggs`, `arxiv.tex:845`), `dA_A = 0`, the cubic
`A_A ∧ (dA_A)²` term vanishes identically, and the bulk Chern-insulator-pump 5-form is exact with
primitive `-vortexPumpBoundaryForm (dβ) A_V` (`eq:phiIR`, `arxiv.tex:849`). -/
theorem higgs_pump_stokes_identity (β : SmoothForm I M ℝ 0) (A_V : SmoothForm I M ℝ 1) :
    let A_A := (1 / 2 : ℝ) • mextDerivₗ I 0 β
    mextDerivₗ I 1 A_A = 0 ∧
      csTriple I A_A A_A A_A = 0 ∧
      (1 / (2 * Real.pi) ^ 2) • csTriple I A_A A_V A_V =
        -mextDerivₗ I 4 (vortexPumpBoundaryForm I (mextDerivₗ I 0 β) A_V) := by
  dsimp only
  have hdA : mextDerivₗ I 1 ((1 / 2 : ℝ) • mextDerivₗ I 0 β) = 0 := by
    rw [map_smul, mextDeriv_one_zero, smul_zero]
  refine ⟨hdA, ?_, ?_⟩
  · rw [csTriple, hdA, map_zero, map_zero]
  · rw [vortexPumpBoundaryForm, map_smul, mextDeriv_one_wedge_one_two, mextDeriv_one_zero,
      csTriple_smul_left, smul_smul, csTriple]
    simp only [map_zero, LinearMap.zero_apply, zero_sub, smul_neg, neg_neg]
    congr 1; ring

/-- Exact gauge variation of `vortexPumpBoundaryForm dθ A_V` (`eq:phiIR`) under
`A_V ↦ A_V + dφ`: the variation carries the factor `1/2` (rather than `1` as printed in
`eq:vortexgaugenoninv`, `arxiv.tex:856`). -/
theorem vortexPumpBoundaryForm_gauge_variation (dθ A_V : SmoothForm I M ℝ 1)
    (φ : SmoothForm I M ℝ 0) :
    vortexPumpBoundaryForm I dθ (A_V + mextDerivₗ I 0 φ) -
        vortexPumpBoundaryForm I dθ A_V =
      (1 / (2 * (2 * Real.pi) ^ 2)) •
        SmoothForm.wedge dθ (SmoothForm.wedge (mextDerivₗ I 0 φ) (mextDerivₗ I 1 A_V)) := by
  have hd : mextDerivₗ I 1 (A_V + mextDerivₗ I 0 φ) = mextDerivₗ I 1 A_V := by
    rw [map_add, mextDeriv_one_zero, add_zero]
  simp only [vortexPumpBoundaryForm, hd, map_add, LinearMap.add_apply, smul_add,
    add_sub_cancel_left]

end SmoothFormCore

section ClosedManifoldIntegrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

private theorem integral_exact_five_eq_zero (o : Manifold.Orientation I M (Fin 5))
    (η : SmoothForm I M ℝ 4) :
    integralTopForm o (mextDerivₗ I 4 η).1 = 0 := by
  rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (η.isSmoothForm.of_le (by simp))
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (Set.subset_univ _))

/-- On a closed oriented 5-manifold, the single-Weyl Chern–Simons integral is invariant under
`A ↦ A + dθ` (`arxiv.tex:267–273`). -/
theorem integral_weylCSForm_gauge_invariant (o : Manifold.Orientation I M (Fin 5))
    (θ : SmoothForm I M ℝ 0) (A : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4)
    (hclosed : mextDerivₗ I 4 trRR = 0) :
    integralTopForm o (weylCSForm I (A + mextDerivₗ I 0 θ) trRR).1 =
      integralTopForm o (weylCSForm I A trRR).1 := by
  have heq : weylCSForm I (A + mextDerivₗ I 0 θ) trRR =
      weylCSForm I A trRR + mextDerivₗ I 4 (weylBoundaryForm I θ A trRR) :=
    eq_add_of_sub_eq' (weylCSForm_gauge_variation I θ A trRR hclosed)
  rw [heq]
  have hadd := integralTopForm_add_of_compactSpace o
    ((weylCSForm I A trRR).isSmoothForm.of_le (by simp))
    ((mextDerivₗ I 4 (weylBoundaryForm I θ A trRR)).isSmoothForm.of_le (by simp))
  change integralTopForm o ((weylCSForm I A trRR).1 +
      (mextDerivₗ I 4 (weylBoundaryForm I θ A trRR)).1) = _
  rw [hadd, integral_exact_five_eq_zero, add_zero]

/-- On a closed oriented 5-manifold, internal gauge-field pullback gives exact integral equality
with `Ω_UV^int` (`eq:OmegaUVinternal`, `arxiv.tex:678`). -/
theorem integral_diracCSForm_internal_pullback (o : Manifold.Orientation I M (Fin 5))
    (q : ℝ) (A zT : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    integralTopForm o (diracCSForm I (A + q • zT) (A - q • zT) trRR).1 =
      integralTopForm o (internalUVAnomalyForm I q A zT trRR).1 := by
  rw [diracCSForm_internal_pullback]
  set ex := mextDerivₗ I 4 (SmoothForm.wedge zT (SmoothForm.wedge A (mextDerivₗ I 1 A)))
  have hadd := integralTopForm_add_of_compactSpace o
    ((internalUVAnomalyForm I q A zT trRR).isSmoothForm.of_le (by simp))
    ((((2 * q) / (3 * (2 * Real.pi) ^ 2)) • ex).isSmoothForm.of_le (by simp))
  change integralTopForm o ((internalUVAnomalyForm I q A zT trRR).1 +
      (((2 * q) / (3 * (2 * Real.pi) ^ 2)) • ex).1) = _
  rw [hadd]
  change integralTopForm o (internalUVAnomalyForm I q A zT trRR).1 +
      integralTopForm o (((2 * q) / (3 * (2 * Real.pi) ^ 2)) • ex.1) = _
  rw [integralTopForm_smul, integral_exact_five_eq_zero, mul_zero, add_zero]

/-- On a closed oriented 5-manifold, crystalline gauge-field pullback (`q_c ∈ {0, 1}`) gives exact
integral equality with `Ω_UV^crys` plus the mixed gravitational term (`eq:OmegaUVsimp`,
`arxiv.tex:715`). -/
theorem integral_diracCSForm_crystal_pullback (o : Manifold.Orientation I M (Fin 5))
    {qc : ℝ} (hqc : qc = 0 ∨ qc = 1) (A zT : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    integralTopForm o (diracCSForm I (A + (qc * Real.pi) • zT) A trRR).1 =
      integralTopForm o (crystalUVAnomalyForm I qc A zT +
        ((qc * Real.pi / 2) * (1 / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR).1 := by
  rw [diracCSForm_crystal_pullback I hqc]
  set base := crystalUVAnomalyForm I qc A zT +
    ((qc * Real.pi / 2) * (1 / (96 * Real.pi ^ 2))) • SmoothForm.wedge zT trRR
  set ex := mextDerivₗ I 4 (crystalExactBoundaryForm I qc A zT)
  have hadd := integralTopForm_add_of_compactSpace o
    (base.isSmoothForm.of_le (by simp)) (ex.isSmoothForm.of_le (by simp))
  change integralTopForm o (base.1 + ex.1) = _
  rw [hadd, integral_exact_five_eq_zero, add_zero]

omit [BoundarylessManifold I M] [CompactSpace M] [T2Space M] in
/-- On a closed oriented 5-manifold equipped with an orientation-reversing diffeomorphism `τ`,
the 4+1d Dirac Chern–Simons action is invariant under time-reversal (`arxiv.tex:730`). -/
theorem integral_diracCSForm_tr_invariant (o : Manifold.Orientation I M (Fin 5))
    (τ : M ≃ₘ⟮I, I⟯ M) (hrev : ∀ x, Manifold.Orientation.IsOrientationReversingAt o o τ x)
    (A_R A_L : SmoothForm I M ℝ 1) (trRR : SmoothForm I M ℝ 4) :
    integralTopForm o (diracCSForm I (trGaugeAct I τ A_R) (trGaugeAct I τ A_L)
        (SmoothForm.mpullback τ τ.contMDiff trRR)).1 =
      integralTopForm o (diracCSForm I A_R A_L trRR).1 := by
  rw [diracCSForm_tr_pullback]
  set om := diracCSForm I A_R A_L trRR
  have hneg : (-SmoothForm.mpullback τ τ.contMDiff om).1 =
      (-1 : ℝ) • (SmoothForm.mpullback τ τ.contMDiff om).1 := by
    funext x; ext v; simp
  rw [hneg, integralTopForm_smul, SmoothForm.coe_mpullback]
  have hcv := Topology.IsOpenEmbedding.integralTopForm_mpullback_of_isOrientationReversingAt
    (I := I) (J := I) (f := τ) τ.toHomeomorph.isOpenEmbedding
    (o := o) (o' := o) hrev (φ := om.1)
    (fun x _ => τ.surjective x)
  rw [hcv]; ring

end ClosedManifoldIntegrals

/-! ## 5. Concrete Non-Vacuity Witness and Eq. (856) Factor-`1/2` Discrepancy on `ℝ⁴` -/

section ConcreteR4Witness

private abbrev R4 := Fin 4 → ℝ
private noncomputable abbrev I4 : ModelWithCorners ℝ R4 R4 := 𝓘(ℝ, R4)

private noncomputable def r4Coord (i : Fin 4) : SmoothForm I4 R4 ℝ 0 :=
  SmoothForm.ofFunction ⟨fun x => x i,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contMDiff⟩

private noncomputable def r4d (i : Fin 4) : SmoothForm I4 R4 ℝ 1 :=
  mextDerivₗ I4 0 (r4Coord i)

private noncomputable def r4Quad03 : SmoothForm I4 R4 ℝ 1 :=
  SmoothForm.wedge (r4Coord 0) (r4d 3)

private theorem r4d_apply (i : Fin 4) (x : R4) (v : TangentSpace I4 x) :
    (r4d i).1 x ![v] = (NormedSpace.fromTangentSpace x v) i := by
  rw [r4d, mextDerivₗ_zero_apply]
  have hfun : (fun y : R4 => (r4Coord i).1 y 0) = fun y => y i := by
    funext y; exact congrFun (SmoothForm.ofFunction_apply_zero (I := I4)
      ⟨fun z : R4 => z i,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contMDiff⟩) y
  rw [hfun]
  have hf : fderiv ℝ (fun y : R4 => y i) x =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.fderiv
  simp [mvfderiv, mfderiv_eq_fderiv, hf]

private theorem mextDeriv_r4Quad03 :
    mextDerivₗ I4 1 r4Quad03 = SmoothForm.wedge (r4d 0) (r4d 3) := by
  refine smoothForm_ext I4 fun x v => ?_
  rw [mextDerivₗ_apply, r4Quad03, SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  have hd : mextDeriv (r4d 3).1 = 0 := by
    rw [r4d, mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]
  rw [hd, roughForm_wedge_zero_right I4 (r4Coord 0), ← mextDerivₗ_apply I4 0 (r4Coord 0),
    ← SmoothForm.coe_wedge]
  simp [r4d]

private noncomputable def r4Basis (i : Fin 4) : TangentSpace I4 (0 : R4) :=
  (NormedSpace.fromTangentSpace (0 : R4)).symm (Pi.single i 1)

private theorem fromTangentSpace_r4Basis (i : Fin 4) :
    NormedSpace.fromTangentSpace (0 : R4) (r4Basis i) = Pi.single i 1 :=
  (NormedSpace.fromTangentSpace (0 : R4)).apply_symm_apply _

private theorem wedge_r4_basis_eval :
    (SmoothForm.wedge (r4d 1)
        (SmoothForm.wedge (r4d 2) (SmoothForm.wedge (r4d 0) (r4d 3)))).1 0
        ![r4Basis 1, r4Basis 2, r4Basis 0, r4Basis 3] = 1 := by
  let vec : Fin 4 → TangentSpace I4 (0 : R4) := ![r4Basis 1, r4Basis 2, r4Basis 0, r4Basis 3]
  let idx : Fin 4 → Fin 4 := ![1, 2, 0, 3]
  let kr (i j : Fin 4) : ℤ := if i = j then 1 else 0
  have hcoord : ∀ (k j : Fin 4),
      (NormedSpace.fromTangentSpace (0 : R4) (vec k)) j = (kr (idx k) j : ℝ) := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      simp [vec, idx, kr, fromTangentSpace_r4Basis]
  have h03 : ∀ k l : Fin 4,
      (SmoothForm.wedge (r4d 0) (r4d 3)).1 0 ![vec k, vec l] =
        ((kr (idx k) 0 * kr (idx l) 3 - kr (idx l) 0 * kr (idx k) 3 : ℤ) : ℝ) := by
    intro k l
    rw [SmoothForm.wedge_apply_one_one, r4d_apply, r4d_apply, r4d_apply, r4d_apply,
      hcoord, hcoord, hcoord, hcoord]
    push_cast; ring
  have h203 : ∀ k l m : Fin 4,
      (SmoothForm.wedge (r4d 2) (SmoothForm.wedge (r4d 0) (r4d 3))).1 0 ![vec k, vec l, vec m] =
        ((kr (idx k) 2 * (kr (idx l) 0 * kr (idx m) 3 - kr (idx m) 0 * kr (idx l) 3) -
          kr (idx l) 2 * (kr (idx k) 0 * kr (idx m) 3 - kr (idx m) 0 * kr (idx k) 3) +
          kr (idx m) 2 * (kr (idx k) 0 * kr (idx l) 3 - kr (idx l) 0 * kr (idx k) 3) : ℤ) : ℝ) := by
    intro k l m
    have hcomp : ∀ t : Fin 3, (![vec k, vec l, vec m] : Fin 3 → _) t = vec (![k, l, m] t) := by
      intro t; fin_cases t <;> rfl
    rw [SmoothForm.wedge_apply]
    simp only [Nat.factorial, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign σ : ℝ) *
        ((r4d 2).1 0 (fun j : Fin 1 =>
            (![vec k, vec l, vec m] : Fin 3 → _) (σ (Fin.castAdd 2 j))) *
          (SmoothForm.wedge (r4d 0) (r4d 3)).1 0
            (fun j : Fin 2 => (![vec k, vec l, vec m] : Fin 3 → _) (σ (Fin.natAdd 1 j)))) =
        (((Equiv.Perm.sign σ : ℤ) *
          (kr (idx (![k, l, m] (σ 0))) 2 *
            (kr (idx (![k, l, m] (σ 1))) 0 * kr (idx (![k, l, m] (σ 2))) 3 -
              kr (idx (![k, l, m] (σ 2))) 0 * kr (idx (![k, l, m] (σ 1))) 3)) : ℤ) : ℝ) := by
      intro σ
      have h1 : (fun j : Fin 1 => (![vec k, vec l, vec m] : Fin 3 → _) (σ (Fin.castAdd 2 j))) =
          ![vec (![k, l, m] (σ 0))] := by
        ext j; fin_cases j; exact hcomp (σ 0)
      have h2 : (fun j : Fin 2 => (![vec k, vec l, vec m] : Fin 3 → _) (σ (Fin.natAdd 1 j))) =
          ![vec (![k, l, m] (σ 1)), vec (![k, l, m] (σ 2))] := by
        ext j; fin_cases j
        · exact hcomp (σ 1)
        · exact hcomp (σ 2)
      rw [h1, h2, r4d_apply, hcoord, h03]
      push_cast; ring
    rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Int.cast_sum]
    have hZ3 : ∀ a b c : Fin 4,
        (∑ σ : Equiv.Perm (Fin 3),
          (Equiv.Perm.sign σ : ℤ) *
            (kr (idx (![a, b, c] (σ 0))) 2 *
              (kr (idx (![a, b, c] (σ 1))) 0 * kr (idx (![a, b, c] (σ 2))) 3 -
                kr (idx (![a, b, c] (σ 2))) 0 * kr (idx (![a, b, c] (σ 1))) 3))) =
        2 * (kr (idx a) 2 * (kr (idx b) 0 * kr (idx c) 3 - kr (idx c) 0 * kr (idx b) 3) -
          kr (idx b) 2 * (kr (idx a) 0 * kr (idx c) 3 - kr (idx c) 0 * kr (idx a) 3) +
          kr (idx c) 2 * (kr (idx a) 0 * kr (idx b) 3 - kr (idx b) 0 * kr (idx a) 3)) := by
      decide
    rw [hZ3 k l m]
    push_cast; norm_num; ring
  change (SmoothForm.wedge (r4d 1)
      (SmoothForm.wedge (r4d 2) (SmoothForm.wedge (r4d 0) (r4d 3)))).1 0 vec = 1
  rw [SmoothForm.wedge_apply]
  simp only [Nat.factorial, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
  have hterm4 : ∀ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℝ) *
        ((r4d 1).1 0 (fun j : Fin 1 => vec (σ (Fin.castAdd 3 j))) *
          (SmoothForm.wedge (r4d 2) (SmoothForm.wedge (r4d 0) (r4d 3))).1 0
            (fun j : Fin 3 => vec (σ (Fin.natAdd 1 j)))) =
      (((Equiv.Perm.sign σ : ℤ) *
        (kr (idx (σ 0)) 1 *
          (kr (idx (σ 1)) 2 * (kr (idx (σ 2)) 0 * kr (idx (σ 3)) 3 -
              kr (idx (σ 3)) 0 * kr (idx (σ 2)) 3) -
            kr (idx (σ 2)) 2 * (kr (idx (σ 1)) 0 * kr (idx (σ 3)) 3 -
              kr (idx (σ 3)) 0 * kr (idx (σ 1)) 3) +
            kr (idx (σ 3)) 2 * (kr (idx (σ 1)) 0 * kr (idx (σ 2)) 3 -
              kr (idx (σ 2)) 0 * kr (idx (σ 1)) 3))) : ℤ) : ℝ) := by
    intro σ
    have h1 : (fun j : Fin 1 => vec (σ (Fin.castAdd 3 j))) = ![vec (σ 0)] := by
      ext j; fin_cases j; rfl
    have h2 : (fun j : Fin 3 => vec (σ (Fin.natAdd 1 j))) =
        ![vec (σ 1), vec (σ 2), vec (σ 3)] := by
      ext j; fin_cases j <;> rfl
    rw [h1, h2, r4d_apply, hcoord, h203]
    push_cast; ring
  rw [Finset.sum_congr rfl fun σ _ => hterm4 σ, ← Int.cast_sum]
  have hZ4 : (∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℤ) *
        (kr (idx (σ 0)) 1 *
          (kr (idx (σ 1)) 2 * (kr (idx (σ 2)) 0 * kr (idx (σ 3)) 3 -
              kr (idx (σ 3)) 0 * kr (idx (σ 2)) 3) -
            kr (idx (σ 2)) 2 * (kr (idx (σ 1)) 0 * kr (idx (σ 3)) 3 -
              kr (idx (σ 3)) 0 * kr (idx (σ 1)) 3) +
            kr (idx (σ 3)) 2 * (kr (idx (σ 1)) 0 * kr (idx (σ 2)) 3 -
              kr (idx (σ 2)) 0 * kr (idx (σ 1)) 3)))) = 6 := by decide
  rw [hZ4]; norm_num

/-- **Erratum Counterexample (`eq:vortexgaugenoninv`, `arxiv.tex:856`)**: On `ℝ⁴`, there exist
smooth forms `dθ, A_V, φ` for which the exact gauge variation of `eq:phiIR`
(`vortexPumpBoundaryForm`) is strictly half of the expression printed in `eq:vortexgaugenoninv`
(which omitted the factor `1/2`). -/
theorem vortexPump_eq856_factor_half_discrepancy :
    ∃ (dθ A_V : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1)
      (φ : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 0),
      let δTrue := vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dθ
          (A_V + mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 0 φ) -
        vortexPumpBoundaryForm 𝓘(ℝ, Fin 4 → ℝ) dθ A_V
      let δPaper := (1 / (2 * Real.pi) ^ 2) •
        SmoothForm.wedge dθ
          (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 0 φ)
            (mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 A_V))
      (2 : ℝ) • δTrue = δPaper ∧ δTrue ≠ δPaper := by
  refine ⟨r4d 1, r4Quad03, r4Coord 2, ?_, ?_⟩
  · rw [vortexPumpBoundaryForm_gauge_variation, smul_smul]
    congr 1; ring
  · rw [vortexPumpBoundaryForm_gauge_variation, mextDeriv_r4Quad03]
    intro heq
    have hv := congrArg (fun om : SmoothForm I4 R4 ℝ 4 =>
      om.1 0 ![r4Basis 1, r4Basis 2, r4Basis 0, r4Basis 3]) heq
    change (1 / (2 * (2 * Real.pi) ^ 2)) *
        (SmoothForm.wedge (r4d 1)
          (SmoothForm.wedge (r4d 2) (SmoothForm.wedge (r4d 0) (r4d 3)))).1 0
          ![r4Basis 1, r4Basis 2, r4Basis 0, r4Basis 3] =
      (1 / (2 * Real.pi) ^ 2) *
        (SmoothForm.wedge (r4d 1)
          (SmoothForm.wedge (r4d 2) (SmoothForm.wedge (r4d 0) (r4d 3)))).1 0
          ![r4Basis 1, r4Basis 2, r4Basis 0, r4Basis 3] at hv
    rw [wedge_r4_basis_eval, mul_one, mul_one] at hv
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have h12 : (1 : ℝ) / 2 = 1 := by
      have := congrArg (· * (2 * Real.pi) ^ 2) hv
      field_simp [hpi] at this
      linarith
    norm_num at h12

end ConcreteR4Witness

end Papers.arxiv_2508_19329
