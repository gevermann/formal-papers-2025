module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Antoine Tonnoir,
   Pierre-Henri Tournier, "Modal analysis of a domain decomposition method for Maxwell's
   equations in a waveguide", arXiv:2502.15548 (v3), https://arxiv.org/abs/2502.15548v3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import TauCeti.Analysis.Green.FiniteSum
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2502_15548.WaveguideCalculus

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Ring

/-!
# TE, TM, and TEM Waveguide Modes, Superposition, and Interface Diagonalization

Verification that TE, TM, and TEM modes satisfy Maxwell's equations, divergence-free condition,
and PEC boundary conditions, finite modal superposition, invariance of transverse profile traces
under propagation direction (`\ref{prop:non-depend-pm}`), and diagonalization of the normal
curl-trace operator (`\ref{prop:BC-TE-TM}`, `arXiv:2502.15548v3`, Sections 2–3).

## Main declarations

- **TE modes and constant-mode vanishing**: `teMode_satisfiesMaxwell`,
  `teMode_secondOrderMaxwell`, `teMode_div3DC_eq_zero`, `teMode_pec_boundary`,
  `te_constant_mode_amplitude_eq_zero`, `curl_integral_eq_zero_rect`,
  `te_constant_mode_amplitude_eq_zero_rect`.
- **TM and TEM modes**: `tmMode_satisfiesMaxwell`, `tmMode_secondOrderMaxwell`,
  `tmMode_div3DC_eq_zero`, `tmMode_pec_axial_eq_zero`, `tmMode_pec_boundary`,
  `temMode_satisfiesMaxwell`, `temMode_secondOrderMaxwell`, `temMode_div3DC_eq_zero`,
  `temMode_propagative`, `temMode_transverse_eq_zero_of_ne`.
- **Modal superposition and interface operators**: `satisfiesComplexMaxwellEquations_sum`,
  `maxwellSecondOrderOp_sum`, `pec_boundary_sum`, `teModeProfileE_cross_eXNormal_pm_indep`,
  `temModeProfileE_cross_eXNormal_pm_indep`, `tmModeProfileE_cross_eXNormal_pm_indep`,
  `prop_BC_TE_TM_te`, `prop_BC_TE_TM_tem`, `prop_BC_TE_TM_tm`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 2 (`\eqref{eq:ev}`, `\eqref{modal-dec}`, `\ref{prop:non-depend-pm}`, and remarks) and
Section 3 (`\ref{prop:BC-TE-TM}`).

## Statement notes

See `Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2502_15548/WaveguideWitness.lean` (`erratum_eigenvalue_sq_disproof`) for the
$\beta^2 = k^2 - \lambda$ vs. $\lambda^2$ note.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

/-! ### 1. TE, TM, TEM Mode Regularity and Maxwell Verification -/

section ModeVerification

private lemma differentiableAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 : E → ℂ} {x : E} (h0 : DifferentiableAt ℝ f0 x)
    (h1 : DifferentiableAt ℝ f1 x) (h2 : DifferentiableAt ℝ f2 x) :
    DifferentiableAt ℝ (fun y ↦ ![f0 y, f1 y, f2 y]) x :=
  differentiableAt_pi.mpr fun j ↦ match j with
    | 0 => by simpa using h0 | 1 => by simpa using h1 | 2 => by simpa using h2

private lemma diffAt_modeProfileTrans {φ : (ℝ × ℝ) → ℂ} {p : ℝ × ℝ}
    (hp : ContDiffAt ℝ 2 φ p) (a b : ℂ) :
    DifferentiableAt ℝ (fun q ↦ ![0, a * partialZ φ q, b * partialY φ q]) p :=
  differentiableAt_fin3 (differentiableAt_const 0)
    ((differentiableAt_partialZ hp).const_mul a) ((differentiableAt_partialY hp).const_mul b)

private lemma diffAt_modeProfileFull {φ : (ℝ × ℝ) → ℂ} {p : ℝ × ℝ}
    (hp : ContDiffAt ℝ 2 φ p) (a b c : ℂ) :
    DifferentiableAt ℝ (fun q ↦ ![a * φ q, b * partialY φ q, c * partialZ φ q]) p :=
  differentiableAt_fin3 ((hp.differentiableAt (by norm_num)).const_mul a)
    ((differentiableAt_partialY hp).const_mul b) ((differentiableAt_partialZ hp).const_mul c)

private lemma contDiffAt_teModeProfileE {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam : ℂ} (hφ : IsNeumannEigenpair S ν φ lam)
    (ω μ₀ : ℂ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (teModeProfileE ω μ₀ lam φ) p := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, hC2, _⟩
  rw [funext (teModeProfileE_def ω μ₀ lam φ)]
  exact diffAt_modeProfileTrans (hC2.contDiffAt (hS.mem_nhds hp)) _ _

private lemma contDiffAt_teModeProfileH {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam : ℂ} (hφ : IsNeumannEigenpair S ν φ lam)
    (β : ℂ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (teModeProfileH β lam φ) p := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, hC2, _⟩
  have hp2 := hC2.contDiffAt (hS.mem_nhds hp); rw [funext (teModeProfileH_def β lam φ)]
  exact differentiableAt_fin3 (hp2.differentiableAt (by norm_num))
    ((differentiableAt_partialY hp2).const_mul _) ((differentiableAt_partialZ hp2).const_mul _)

private lemma contDiffAt_tmModeProfileE {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) (s β : ℂ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (tmModeProfileE s β lam φ) p := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _⟩
  rw [funext (tmModeProfileE_def s β lam φ)]
  exact diffAt_modeProfileFull (hC2.contDiffAt (hS.mem_nhds hp)) s _ _

private lemma contDiffAt_tmModeProfileH {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) (s ω ε₀ : ℂ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (tmModeProfileH s ω ε₀ lam φ) p := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _⟩
  rw [funext (tmModeProfileH_def s ω ε₀ lam φ)]
  exact diffAt_modeProfileTrans (hC2.contDiffAt (hS.mem_nhds hp)) _ _

private lemma contDiffAt_temModeProfileE {S : Set (ℝ × ℝ)} {ψ : (ℝ × ℝ) → ℂ}
    (hS : IsOpen S) (hψ : ContDiffOn ℝ 2 ψ S) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (temModeProfileE ψ) p := by
  have hp2 := hψ.contDiffAt (hS.mem_nhds hp); rw [funext (temModeProfileE_def ψ)]
  exact differentiableAt_fin3 (differentiableAt_const 0)
    (differentiableAt_partialY hp2) (differentiableAt_partialZ hp2)

private lemma contDiffAt_temModeProfileH {S : Set (ℝ × ℝ)} {ψ : (ℝ × ℝ) → ℂ}
    (hS : IsOpen S) (hψ : ContDiffOn ℝ 2 ψ S) (β ω μ₀ : ℂ) {p : ℝ × ℝ} (hp : p ∈ S) :
    DifferentiableAt ℝ (temModeProfileH β ω μ₀ ψ) p := by
  rw [funext (temModeProfileH_def β ω μ₀ ψ)]
  exact diffAt_modeProfileTrans (hψ.contDiffAt (hS.mem_nhds hp)) _ _

/-- Differentiability of a TE electric waveguide mode field on $\mathbb{R} \times S$. -/
theorem differentiableOn_teModeE {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam β ω μ₀ : ℂ} (hφ : IsNeumannEigenpair S ν φ lam) :
    DifferentiableOn ℝ (waveguideModeField β (teModeProfileE ω μ₀ lam φ)) (waveguideDomain S) :=
  fun _ hx ↦ (differentiableAt_waveguideModeField β
    (contDiffAt_teModeProfileE hφ ω μ₀ (mem_waveguideDomain_iff.mp hx))).differentiableWithinAt

/-- Differentiability of a TE magnetic waveguide mode field on $\mathbb{R} \times S$. -/
theorem differentiableOn_teModeH {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam β β' : ℂ} (hφ : IsNeumannEigenpair S ν φ lam) :
    DifferentiableOn ℝ (waveguideModeField β (teModeProfileH β' lam φ)) (waveguideDomain S) :=
  fun _ hx ↦ (differentiableAt_waveguideModeField β
    (contDiffAt_teModeProfileH hφ β' (mem_waveguideDomain_iff.mp hx))).differentiableWithinAt

/-- Differentiability of a TM electric waveguide mode field on $\mathbb{R} \times S$. -/
theorem differentiableOn_tmModeE {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam s β β' : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) :
    DifferentiableOn ℝ (waveguideModeField β' (tmModeProfileE s β lam φ)) (waveguideDomain S) :=
  fun _ hx ↦ (differentiableAt_waveguideModeField β'
    (contDiffAt_tmModeProfileE hφ s β (mem_waveguideDomain_iff.mp hx))).differentiableWithinAt

/-- Differentiability of a TM magnetic waveguide mode field on $\mathbb{R} \times S$. -/
theorem differentiableOn_tmModeH {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam s β' ω ε₀ : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) :
    DifferentiableOn ℝ (waveguideModeField β' (tmModeProfileH s ω ε₀ lam φ))
      (waveguideDomain S) :=
  fun _ hx ↦ (differentiableAt_waveguideModeField β'
    (contDiffAt_tmModeProfileH hφ s ω ε₀ (mem_waveguideDomain_iff.mp hx))).differentiableWithinAt

/-- Differentiability of a TEM electric waveguide mode field on $\mathbb{R} \times S$. -/
theorem differentiableOn_temModeE {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (β : ℂ) :
    DifferentiableOn ℝ (waveguideModeField β (temModeProfileE ψ)) (waveguideDomain S) :=
  fun _ hx ↦ (differentiableAt_waveguideModeField β
    (contDiffAt_temModeProfileE hS hψ (mem_waveguideDomain_iff.mp hx))).differentiableWithinAt

/-- Differentiability of a TEM magnetic waveguide mode field on $\mathbb{R} \times S$. -/
theorem differentiableOn_temModeH {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (β β' ω μ₀ : ℂ) :
    DifferentiableOn ℝ (waveguideModeField β' (temModeProfileH β ω μ₀ ψ))
      (waveguideDomain S) :=
  fun _ hx ↦ (differentiableAt_waveguideModeField β'
    (contDiffAt_temModeProfileH hS hψ β ω μ₀
      (mem_waveguideDomain_iff.mp hx))).differentiableWithinAt

private lemma waveguideModeField_pec_helper {β : ℂ} {Uhat : (ℝ × ℝ) → Vec3C}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {x : Vec3R} (h0 : Uhat (x 1, x 2) 0 = 0)
    (h12 : Uhat (x 1, x 2) 1 * ((ν (x 1, x 2)).2 : ℂ) -
      Uhat (x 1, x 2) 2 * ((ν (x 1, x 2)).1 : ℂ) = 0) :
    waveguideModeField β Uhat x ⨯₃
      realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0 := by
  ext i; match i with
  | 0 => simp only [cross_apply, Matrix.cons_val_zero, waveguideModeField_apply,
      Pi.smul_apply, smul_eq_mul, realToComplexVec_apply, mkVec3R_one, mkVec3R_two,
      Pi.zero_apply]; linear_combination Complex.exp (Complex.I * β * ↑(x 0)) * h12
  | 1 => simp [cross_apply, waveguideModeField_apply, h0]
  | 2 => simp [cross_apply, waveguideModeField_apply, h0]

private lemma zero_eq_zero_smul_mode (β : ℂ) (U : (ℝ × ℝ) → Vec3C) :
    (0 : Vec3R → Vec3C) = fun y ↦ (0 : ℂ) • waveguideModeField β U y := by ext; simp

/-- A TE waveguide mode constructed from a Neumann eigenpair $(\varphi, \lambda)$ with
$\lambda \ne 0$, $m^2 = 1$, and $\beta^2 = k^2 - \lambda$ solves the first-order Maxwell
system on $\mathbb{R} \times S$. -/
theorem teMode_satisfiesMaxwell {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam m β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0) (hm : m ^ 2 = 1)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1)
      0 ω (waveguideModeField (m * β) (teModeProfileE (ω : ℂ) μ₀ lam φ))
      (waveguideModeField (m * β) (teModeProfileH (m * β) lam φ)) := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, hC2, _, _, _, _, hLap, _⟩
  rw [zero_eq_zero_smul_mode, firstOrderMaxwell_waveguideMode_iff_systRecov hS
    (fun _ hp ↦ (contDiffAt_teModeProfileE hφ (ω : ℂ) μ₀ hp).differentiableWithinAt)
    (fun _ hp ↦ (contDiffAt_teModeProfileH hφ (m * β) hp).differentiableWithinAt)]
  intro p hp; have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
  have hL := hLap p hp; rw [laplacian2D_apply] at hL
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [funext (teModeProfileE_two (ω : ℂ) μ₀ lam φ),
      funext (teModeProfileE_one (ω : ℂ) μ₀ lam φ),
      partialY_const_mul _ (differentiableAt_partialY hp2),
      partialZ_const_mul _ (differentiableAt_partialZ hp2), teModeProfileH_zero]
    field_simp [hlam]; linear_combination (↑ω * μ₀) * hL
  · simp [teModeProfileE_zero, teModeProfileE_two, teModeProfileH_one]; ring
  · simp [teModeProfileE_zero, teModeProfileE_one, teModeProfileH_two]; ring
  · rw [funext (teModeProfileH_two (m * β) lam φ), funext (teModeProfileH_one (m * β) lam φ),
      partialY_const_mul _ (differentiableAt_partialZ hp2),
      partialZ_const_mul _ (differentiableAt_partialY hp2), partialY_partialZ_comm hp2,
      teModeProfileE_zero]; ring
  · rw [funext (teModeProfileH_zero (m * β) lam φ), teModeProfileH_two, teModeProfileE_one,
      sub_zero]; field_simp [hlam]; ring_nf; rw [Complex.I_sq, hm, hβ, hk]; ring
  · rw [funext (teModeProfileH_zero (m * β) lam φ), teModeProfileH_one, teModeProfileE_two,
      sub_zero]; field_simp [hlam]; ring_nf; rw [Complex.I_sq, hm, hβ, hk]; ring

/-- Every TE waveguide mode solves $\nabla \times (\nabla \times E) - k^2 E = 0$ on
$\mathbb{R} \times S$. -/
theorem teMode_secondOrderMaxwell {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam m β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0) (hm : m ^ 2 = 1)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k
        (waveguideModeField (m * β) (teModeProfileE (ω : ℂ) μ₀ lam φ)) x = 0 := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, _⟩
  exact secondOrderMaxwell_of_firstOrderMaxwell (isOpen_waveguideDomain hS)
    (teMode_satisfiesMaxwell hφ hlam hm hβ hk) (differentiableOn_teModeH hφ) hk

/-- Every TE waveguide mode is divergence-free ($\nabla \cdot E = 0$) on $\mathbb{R} \times S$. -/
theorem teMode_div3DC_eq_zero {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam m β ω μ₀ : ℂ} (hφ : IsNeumannEigenpair S ν φ lam) :
    ∀ x ∈ waveguideDomain S,
      div3DC (waveguideModeField (m * β) (teModeProfileE ω μ₀ lam φ)) x = 0 := by
  intro x hx; rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, hC2, _⟩
  have hp := mem_waveguideDomain_iff.mp hx; have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
  rw [div3DC_waveguideModeField (m * β) (contDiffAt_teModeProfileE hφ ω μ₀ hp),
    teModeProfileE_zero, mul_zero, zero_add,
    funext (teModeProfileE_one ω μ₀ lam φ), funext (teModeProfileE_two ω μ₀ lam φ),
    partialY_const_mul _ (differentiableAt_partialZ hp2),
    partialZ_const_mul _ (differentiableAt_partialY hp2), partialY_partialZ_comm hp2]; ring

/-- Every TE waveguide mode satisfies the PEC boundary condition $E \times n = 0$ on
$\mathbb{R} \times \partial S$. -/
theorem teMode_pec_boundary {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam β ω μ₀ : ℂ} (hφ : IsNeumannEigenpair S ν φ lam) :
    ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField β (teModeProfileE ω μ₀ lam φ) x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0 := by
  intro x hx; rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨_, _, _, _, _, _, _, hNeu⟩
  have hbc := hNeu (x 1, x 2) hx; simp only [Complex.real_smul] at hbc
  refine waveguideModeField_pec_helper (teModeProfileE_zero _ _ _ _ _) ?_
  rw [teModeProfileE_one, teModeProfileE_two]; linear_combination (Complex.I * ω * μ₀ / lam) * hbc

/-- Vanishing of the constant Neumann mode amplitude $A_0^{\rm TE} = \int_S \widehat{H}_x \, dS
= 0$ for a cross section $S$ bounded by finitely many closed absolutely continuous boundary
contours $\gamma_i$ inside an open $C^1$ domain $U$ with normal $\nu \perp \gamma_i'$, derived
via Green's theorem (`TauCeti.Green.green_ac_winding_sum`) and the PEC boundary condition
$\widehat{E}_y n_z - \widehat{E}_z n_y = 0$ on $\partial S$. -/
theorem te_constant_mode_amplitude_eq_zero {ι : Type*} {s : Finset ι}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {γ : ι → ℝ → ℂ} {a b : ι → ℝ} {w : ι → ℤ} {U : Set ℂ}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {ω μ₀ : ℂ} (hωμ : ω * μ₀ ≠ 0)
    {Hx : (ℝ × ℝ) → ℂ} {Ehat : (ℝ × ℝ) → Vec3C}
    (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i))
    (hU : IsOpen U) (htrace : ∀ i ∈ s, γ i '' Set.uIcc (a i) (b i) ⊆ U)
    (hindex : ∀ z ∉ U, ∑ i ∈ s, (w i : ℂ) * TauCeti.Contour.windingNumber (γ i) (a i) (b i) z = 0)
    (hSU : Complex.equivRealProdCLM ⁻¹' S ⊆ U)
    (hwind : ∀ᵐ z ∂(MeasureTheory.volume.restrict U),
      (∑ i ∈ s, (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) =
        (Complex.equivRealProdCLM ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) z)
    (hE : ContDiffOn ℝ 1 Ehat (Complex.equivRealProdCLM '' U))
    (heq : ∀ p ∈ S,
      Complex.I * ω * μ₀ * Hx p =
        partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p)
    (hbnd_pt : ∀ i ∈ s, ∀ t ∈ Set.uIcc (a i) (b i),
      Complex.equivRealProdCLM (γ i t) ∈ frontier S)
    (hν_nz : ∀ p ∈ frontier S, (ν p).1 ≠ 0 ∨ (ν p).2 ≠ 0)
    (hν_perp : ∀ i ∈ s, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc (a i) (b i))),
      (ν (Complex.equivRealProdCLM (γ i t))).1 * (deriv (γ i) t).re +
        (ν (Complex.equivRealProdCLM (γ i t))).2 * (deriv (γ i) t).im = 0)
    (hpec : ∀ p ∈ frontier S,
      Ehat p 1 * ((ν p).2 : ℂ) - Ehat p 2 * ((ν p).1 : ℂ) = 0) :
    ∫ p in S, Hx p * 1 = 0 := by
  let eCLM := Complex.equivRealProdCLM
  let P : ℂ → ℂ := fun z ↦ Ehat (eCLM z) 1
  let Q : ℂ → ℂ := fun z ↦ Ehat (eCLM z) 2
  let Pre : ℂ → ℝ := fun z ↦ (P z).re
  let Qre : ℂ → ℝ := fun z ↦ (Q z).re
  let Pim : ℂ → ℝ := fun z ↦ (P z).im
  let Qim : ℂ → ℝ := fun z ↦ (Q z).im
  have hEU : ContDiffOn ℝ 1 (fun z ↦ Ehat (eCLM z)) U :=
    hE.comp eCLM.contDiff.contDiffOn (Set.mapsTo_image eCLM U)
  have hP : ContDiffOn ℝ 1 P U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).contDiff.comp_contDiffOn hEU
  have hQ : ContDiffOn ℝ 1 Q U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).contDiff.comp_contDiffOn hEU
  have hPre : ContDiffOn ℝ 1 Pre U := Complex.reCLM.contDiff.comp_contDiffOn hP
  have hQre : ContDiffOn ℝ 1 Qre U := Complex.reCLM.contDiff.comp_contDiffOn hQ
  have hPim : ContDiffOn ℝ 1 Pim U := Complex.imCLM.contDiff.comp_contDiffOn hP
  have hQim : ContDiffOn ℝ 1 Qim U := Complex.imCLM.contDiff.comp_contDiffOn hQ
  obtain ⟨_, hi_re, hGreen_re⟩ :=
    TauCeti.Green.green_ac_winding_sum hab hγ hclosed hU htrace hPre hQre hindex
  obtain ⟨_, hi_im, hGreen_im⟩ :=
    TauCeti.Green.green_ac_winding_sum hab hγ hclosed hU htrace hPim hQim hindex
  have hbnd_part : ∀ (f₁ f₂ : (ℝ × ℝ) → ℝ),
      (∀ p ∈ frontier S, f₁ p * (ν p).2 - f₂ p * (ν p).1 = 0) →
      ∀ i ∈ s, ∫ t in a i..b i,
        TauCeti.Green.circulationFun (fun z ↦ f₁ (eCLM z)) (fun z ↦ f₂ (eCLM z)) (γ i) t = 0 := by
    intro f₁ f₂ hpec_f i hi
    rw [intervalIntegral.integral_of_le (hab i hi).le]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    have hae := hν_perp i hi
    rw [Set.uIoc_of_le (hab i hi).le] at hae
    filter_upwards [hae, MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht_perp ht_mem
    have ht_uicc : t ∈ Set.uIcc (a i) (b i) := by
      rw [Set.uIcc_of_le (hab i hi).le]
      exact Set.Ioc_subset_Icc_self ht_mem
    have hpt : eCLM (γ i t) ∈ frontier S := hbnd_pt i hi t ht_uicc
    have hnz := hν_nz _ hpt
    have hpec_t := hpec_f _ hpt
    rw [TauCeti.Green.circulationFun_eq_oneForm, TauCeti.Green.oneForm_apply]
    set n₁ : ℝ := (ν (eCLM (γ i t))).1
    set n₂ : ℝ := (ν (eCLM (γ i t))).2
    set x' : ℝ := (deriv (γ i) t).re
    set y' : ℝ := (deriv (γ i) t).im
    have hmul1 : n₁ * (f₁ (eCLM (γ i t)) * x' + f₂ (eCLM (γ i t)) * y') = 0 := by
      linear_combination f₁ (eCLM (γ i t)) * ht_perp - y' * hpec_t
    have hmul2 : n₂ * (f₁ (eCLM (γ i t)) * x' + f₂ (eCLM (γ i t)) * y') = 0 := by
      linear_combination f₂ (eCLM (γ i t)) * ht_perp + x' * hpec_t
    rcases hnz with h1 | h2
    · exact (mul_eq_zero.mp hmul1).resolve_left h1
    · exact (mul_eq_zero.mp hmul2).resolve_left h2
  have hpec_re : ∀ p ∈ frontier S, (Ehat p 1).re * (ν p).2 - (Ehat p 2).re * (ν p).1 = 0 := by
    intro p hp
    have h0 := congr_arg Complex.re (hpec p hp)
    simpa [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h0
  have hpec_im : ∀ p ∈ frontier S, (Ehat p 1).im * (ν p).2 - (Ehat p 2).im * (ν p).1 = 0 := by
    intro p hp
    have h0 := congr_arg Complex.im (hpec p hp)
    simpa [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using h0
  have hLHS_re : (∑ i ∈ s, (w i : ℝ) *
      ∫ t in a i..b i, TauCeti.Green.circulationFun Pre Qre (γ i) t) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hbnd_part _ _ hpec_re i hi, mul_zero]
  have hLHS_im : (∑ i ∈ s, (w i : ℝ) *
      ∫ t in a i..b i, TauCeti.Green.circulationFun Pim Qim (γ i) t) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hbnd_part _ _ hpec_im i hi, mul_zero]
  have hint_re : ∫ z in U,
      (∑ i ∈ s, (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) *
        TauCeti.Green.curl Pre Qre z = 0 := by
    rw [← hGreen_re, hLHS_re]
  have hint_im : ∫ z in U,
      (∑ i ∈ s, (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) *
        TauCeti.Green.curl Pim Qim z = 0 := by
    rw [← hGreen_im, hLHS_im]
  have hcurl : ∀ z ∈ U,
      ((TauCeti.Green.curl Pre Qre z : ℝ) : ℂ) +
          Complex.I * ((TauCeti.Green.curl Pim Qim z : ℝ) : ℂ) =
        partialY (fun q ↦ Ehat q 2) (eCLM z) - partialZ (fun q ↦ Ehat q 1) (eCLM z) := by
    intro z hz
    have hImU : IsOpen (eCLM '' U) := eCLM.toHomeomorph.isOpenMap U hU
    have hz_im : eCLM z ∈ eCLM '' U := Set.mem_image_of_mem eCLM hz
    have hE_diff : DifferentiableAt ℝ Ehat (eCLM z) :=
      (hE.contDiffAt (hImU.mem_nhds hz_im)).differentiableAt one_ne_zero
    have hP_diff : DifferentiableAt ℝ P z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt.comp
        (eCLM z) hE_diff.hasFDerivAt).comp z eCLM.hasFDerivAt |>.differentiableAt
    have hQ_diff : DifferentiableAt ℝ Q z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).hasFDerivAt.comp
        (eCLM z) hE_diff.hasFDerivAt).comp z eCLM.hasFDerivAt |>.differentiableAt
    have hPre_fd : fderiv ℝ Pre z = Complex.reCLM.comp (fderiv ℝ P z) :=
      (Complex.reCLM.hasFDerivAt.comp z hP_diff.hasFDerivAt).fderiv
    have hQre_fd : fderiv ℝ Qre z = Complex.reCLM.comp (fderiv ℝ Q z) :=
      (Complex.reCLM.hasFDerivAt.comp z hQ_diff.hasFDerivAt).fderiv
    have hPim_fd : fderiv ℝ Pim z = Complex.imCLM.comp (fderiv ℝ P z) :=
      (Complex.imCLM.hasFDerivAt.comp z hP_diff.hasFDerivAt).fderiv
    have hQim_fd : fderiv ℝ Qim z = Complex.imCLM.comp (fderiv ℝ Q z) :=
      (Complex.imCLM.hasFDerivAt.comp z hQ_diff.hasFDerivAt).fderiv
    have hQ_fd : HasFDerivAt Q
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).comp
          (fderiv ℝ Ehat (eCLM z))).comp eCLM.toContinuousLinearMap) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).hasFDerivAt.comp
        (eCLM z) hE_diff.hasFDerivAt).comp z eCLM.hasFDerivAt
    have hP_fd : HasFDerivAt P
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).comp
          (fderiv ℝ Ehat (eCLM z))).comp eCLM.toContinuousLinearMap) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt.comp
        (eCLM z) hE_diff.hasFDerivAt).comp z eCLM.hasFDerivAt
    have he1 : eCLM 1 = (1, 0) := by ext <;> simp [eCLM]
    have heI : eCLM Complex.I = (0, 1) := by ext <;> simp [eCLM]
    have hE2_fd : fderiv ℝ (fun q ↦ Ehat q 2) (eCLM z) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).comp
          (fderiv ℝ Ehat (eCLM z)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2).hasFDerivAt.comp
        (eCLM z) hE_diff.hasFDerivAt).fderiv
    have hE1_fd : fderiv ℝ (fun q ↦ Ehat q 1) (eCLM z) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).comp
          (fderiv ℝ Ehat (eCLM z)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1).hasFDerivAt.comp
        (eCLM z) hE_diff.hasFDerivAt).fderiv
    have hcurl_re : TauCeti.Green.curl Pre Qre z =
        (fderiv ℝ Q z 1).re - (fderiv ℝ P z Complex.I).re := by
      rw [TauCeti.Green.curl, hQre_fd, hPre_fd]; rfl
    have hcurl_im : TauCeti.Green.curl Pim Qim z =
        (fderiv ℝ Q z 1).im - (fderiv ℝ P z Complex.I).im := by
      rw [TauCeti.Green.curl, hQim_fd, hPim_fd]; rfl
    rw [hcurl_re, hcurl_im, partialY_def, partialZ_def, hQ_fd.fderiv, hP_fd.fderiv,
      hE2_fd, hE1_fd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, he1, heI]
    rw [Complex.ext_iff]; simp
  have hU_zero : ∫ z in U,
      ((∑ i ∈ s, (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) : ℝ) •
        (partialY (fun q ↦ Ehat q 2) (eCLM z) - partialZ (fun q ↦ Ehat q 1) (eCLM z)) = 0 := by
    let W : ℂ → ℝ := fun z ↦
      ∑ i ∈ s, (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z
    have hrew : ∫ z in U, (W z) •
          (partialY (fun q ↦ Ehat q 2) (eCLM z) - partialZ (fun q ↦ Ehat q 1) (eCLM z)) =
        ∫ z in U, (((W z * TauCeti.Green.curl Pre Qre z : ℝ) : ℂ) +
          Complex.I * ((W z * TauCeti.Green.curl Pim Qim z : ℝ) : ℂ)) := by
      refine MeasureTheory.setIntegral_congr_fun hU.measurableSet fun z hz ↦ ?_
      rw [← hcurl z hz, Complex.real_smul]
      push_cast; ring
    have hi_reC : MeasureTheory.IntegrableOn
        (fun z ↦ ((W z * TauCeti.Green.curl Pre Qre z : ℝ) : ℂ)) U :=
      hi_re.ofReal
    have hi_imC : MeasureTheory.IntegrableOn
        (fun z ↦ Complex.I * ((W z * TauCeti.Green.curl Pim Qim z : ℝ) : ℂ)) U :=
      (hi_im.ofReal).const_mul Complex.I
    rw [hrew, MeasureTheory.integral_add hi_reC hi_imC, MeasureTheory.integral_const_mul,
      show (∫ z in U, ((W z * TauCeti.Green.curl Pre Qre z : ℝ) : ℂ)) =
        ((∫ z in U, W z * TauCeti.Green.curl Pre Qre z : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hi_re,
      show (∫ z in U, ((W z * TauCeti.Green.curl Pim Qim z : ℝ) : ℂ)) =
        ((∫ z in U, W z * TauCeti.Green.curl Pim Qim z : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm hi_im,
      hint_re, hint_im]
    simp
  have hRHS_eq : (∫ z in U, (∑ i ∈ s, (w i : ℝ) *
      TauCeti.Green.windingWeight (γ i) (a i) (b i) z) •
        (partialY (fun q ↦ Ehat q 2) (eCLM z) - partialZ (fun q ↦ Ehat q 1) (eCLM z))) =
      ∫ p in S, (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) := by
    have hae_ind : ∀ᵐ z ∂(MeasureTheory.volume.restrict U),
        (∑ i ∈ s, (w i : ℝ) * TauCeti.Green.windingWeight (γ i) (a i) (b i) z) •
            (partialY (fun q ↦ Ehat q 2) (eCLM z) - partialZ (fun q ↦ Ehat q 1) (eCLM z)) =
          (eCLM ⁻¹' S).indicator
            (fun w ↦ partialY (fun q ↦ Ehat q 2) (eCLM w) -
              partialZ (fun q ↦ Ehat q 1) (eCLM w)) z := by
      filter_upwards [hwind] with z hz
      rw [hz]
      by_cases hzS : z ∈ eCLM ⁻¹' S
      · have hzS' : z ∈ Complex.equivRealProdCLM ⁻¹' S := hzS
        rw [Set.indicator_of_mem hzS', Set.indicator_of_mem hzS, one_smul]
      · have hzS' : z ∉ Complex.equivRealProdCLM ⁻¹' S := hzS
        rw [Set.indicator_of_notMem hzS', Set.indicator_of_notMem hzS, zero_smul]
    have hpre_eq : eCLM ⁻¹' S = ⇑Complex.measurableEquivRealProd ⁻¹' S := by
      ext z; simp [eCLM]
    rw [MeasureTheory.integral_congr_ae hae_ind, hpre_eq,
      MeasureTheory.setIntegral_indicator (Complex.measurableEquivRealProd.measurable hS),
      ← hpre_eq, Set.inter_eq_right.mpr hSU, hpre_eq]
    exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p ↦ partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) S
  have hint : ∫ p in S, (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) = 0 := by
    rw [← hRHS_eq, hU_zero]
  have hc : Complex.I * ω * μ₀ ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero Complex.I_ne_zero hωμ
  calc ∫ p in S, Hx p * 1
      = ∫ p in S, (Complex.I * ω * μ₀)⁻¹ * (Complex.I * ω * μ₀ * Hx p) :=
          MeasureTheory.setIntegral_congr_fun hS fun p _ ↦ by
            rw [mul_one, inv_mul_cancel_left₀ hc]
    _ = (Complex.I * ω * μ₀)⁻¹ *
          ∫ p in S, (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) := by
          rw [MeasureTheory.integral_const_mul]; congr 1
          exact MeasureTheory.setIntegral_congr_fun hS fun p hp ↦ heq p hp
    _ = 0 := by rw [hint, mul_zero]

/-- Curl-flux vanishing on any open rectangle $S = (a_1, b_1) \times (a_2, b_2)$ for any $C^1$
field $\widehat{E}$ on $[a_1, b_1] \times [a_2, b_2]$ satisfying PEC on $\partial S$, proved via
`MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le`. -/
theorem curl_integral_eq_zero_rect {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {ν : (ℝ × ℝ) → ℝ × ℝ} {Ehat : (ℝ × ℝ) → Vec3C}
    (hdiff : ∀ p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, DifferentiableAt ℝ Ehat p)
    (hcont : ContinuousOn (fderiv ℝ Ehat) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
    (hν_h : ∀ y ∈ Set.Ioo a₁ b₁,
      (ν (y, a₂)).1 = 0 ∧ (ν (y, a₂)).2 ≠ 0 ∧ (ν (y, b₂)).1 = 0 ∧ (ν (y, b₂)).2 ≠ 0)
    (hν_v : ∀ z ∈ Set.Ioo a₂ b₂,
      (ν (a₁, z)).2 = 0 ∧ (ν (a₁, z)).1 ≠ 0 ∧ (ν (b₁, z)).2 = 0 ∧ (ν (b₁, z)).1 ≠ 0)
    (hpec : ∀ p ∈ frontier (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂),
      Ehat p 1 * ((ν p).2 : ℂ) - Ehat p 2 * ((ν p).1 : ℂ) = 0) :
    ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
      (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) = 0 := by
  let R : Set (ℝ × ℝ) := Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂
  let Rc : Set (ℝ × ℝ) := Set.Icc (a₁, a₂) (b₁, b₂)
  have hRc_eq : Rc = Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ := Set.Icc_prod_eq (a₁, a₂) (b₁, b₂)
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hR_cl : closure R = Rc := by
    rw [hRc_eq]; simp [R, closure_prod_eq, closure_Ioo ha₁.ne, closure_Ioo ha₂.ne]
  have hfr : ∀ {y z : ℝ}, (y, z) ∈ Rc → (y = a₁ ∨ y = b₁ ∨ z = a₂ ∨ z = b₂) →
      (y, z) ∈ frontier R := by
    intro y z hyz hbd
    rw [frontier, hR_open.interior_eq, hR_cl]
    refine ⟨hyz, fun h ↦ ?_⟩
    rcases hbd with rfl | rfl | rfl | rfl <;> simp [R] at h
  let proj1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1
  let proj2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 2
  let f : ℝ × ℝ → ℂ := fun q ↦ Ehat q 2
  let g : ℝ × ℝ → ℂ := fun q ↦ -Ehat q 1
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun q ↦ proj2.comp (fderiv ℝ Ehat q)
  let g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun q ↦ -(proj1.comp (fderiv ℝ Ehat q))
  have hCf : ContinuousOn f Rc :=
    (continuous_apply 2).comp_continuousOn fun q hq ↦
      (hdiff q (hRc_eq ▸ hq)).continuousAt.continuousWithinAt
  have hCg : ContinuousOn g Rc :=
    ((continuous_apply 1).comp_continuousOn fun q hq ↦
      (hdiff q (hRc_eq ▸ hq)).continuousAt.continuousWithinAt).neg
  have hdiv_eq : ∀ q ∈ Rc, f' q (1, 0) + g' q (0, 1) =
      partialY (fun r ↦ Ehat r 2) q - partialZ (fun r ↦ Ehat r 1) q := by
    intro q hq
    have hd := hdiff q (hRc_eq ▸ hq)
    have h2 : fderiv ℝ (fun r ↦ Ehat r 2) q = proj2.comp (fderiv ℝ Ehat q) :=
      (proj2.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    have h1 : fderiv ℝ (fun r ↦ Ehat r 1) q = proj1.comp (fderiv ℝ Ehat q) :=
      (proj1.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    rw [partialY_def, partialZ_def, h2, h1]
    simp [f', g', sub_eq_add_neg]
  have hCdiv : ContinuousOn (fun q ↦ f' q (1, 0) + g' q (0, 1)) Rc := by
    have h1 : ContinuousOn (fun q ↦ (fderiv ℝ Ehat q (1, 0)) 2) Rc :=
      ((continuous_apply 2).comp
        (ContinuousLinearMap.apply ℝ Vec3C (1, 0)).continuous).comp_continuousOn (hRc_eq ▸ hcont)
    have h2 : ContinuousOn (fun q ↦ -(fderiv ℝ Ehat q (0, 1)) 1) Rc :=
      (((continuous_apply 1).comp
        (ContinuousLinearMap.apply ℝ Vec3C (0, 1)).continuous).comp_continuousOn
          (hRc_eq ▸ hcont)).neg
    exact (h1.add h2).congr fun q hq ↦ by simp [f', g', proj1, proj2]
  have hi : MeasureTheory.IntegrableOn (fun q ↦ f' q (1, 0) + g' q (0, 1)) Rc :=
    hCdiv.integrableOn_compact (hRc_eq ▸ isCompact_Icc.prod isCompact_Icc)
  have hDiv := MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    f g f' g' (a₁, a₂) (b₁, b₂) ⟨ha₁.le, ha₂.le⟩ hCf hCg
    (fun q hq ↦ proj2.hasFDerivAt.comp q
      (hdiff q (hRc_eq ▸ ⟨⟨hq.1.1.le, hq.2.1.le⟩, ⟨hq.1.2.le, hq.2.2.le⟩⟩)).hasFDerivAt)
    (fun q hq ↦ (proj1.hasFDerivAt.comp q
      (hdiff q (hRc_eq ▸ ⟨⟨hq.1.1.le, hq.2.1.le⟩, ⟨hq.1.2.le, hq.2.2.le⟩⟩)).hasFDerivAt).neg)
    hi
  have hb1 : ∫ x in a₁..b₁, g (x, b₂) = 0 := by
    rw [intervalIntegral.integral_of_le ha₁.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hpt : (y, b₂) ∈ frontier R :=
      hfr (hRc_eq ▸ ⟨Set.Ioo_subset_Icc_self hy, ⟨ha₂.le, le_rfl⟩⟩) (Or.inr (Or.inr (Or.inr rfl)))
    have hp_eq := hpec (y, b₂) hpt
    rcases hν_h y hy with ⟨_, _, h1, h2⟩
    rw [h1, Complex.ofReal_zero, mul_zero, sub_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hp_eq
    simp [g, hp_eq.resolve_right h2]
  have hb2 : ∫ x in a₁..b₁, g (x, a₂) = 0 := by
    rw [intervalIntegral.integral_of_le ha₁.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hpt : (y, a₂) ∈ frontier R :=
      hfr (hRc_eq ▸ ⟨Set.Ioo_subset_Icc_self hy, ⟨le_rfl, ha₂.le⟩⟩) (Or.inr (Or.inr (Or.inl rfl)))
    have hp_eq := hpec (y, a₂) hpt
    rcases hν_h y hy with ⟨h1, h2, _, _⟩
    rw [h1, Complex.ofReal_zero, mul_zero, sub_zero, mul_eq_zero, Complex.ofReal_eq_zero] at hp_eq
    simp [g, hp_eq.resolve_right h2]
  have hb3 : ∫ y in a₂..b₂, f (b₁, y) = 0 := by
    rw [intervalIntegral.integral_of_le ha₂.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hpt : (b₁, z) ∈ frontier R :=
      hfr (hRc_eq ▸ ⟨⟨ha₁.le, le_rfl⟩, Set.Ioo_subset_Icc_self hz⟩) (Or.inr (Or.inl rfl))
    have hp_eq := hpec (b₁, z) hpt
    rcases hν_v z hz with ⟨_, _, h2, h1⟩
    rw [h2, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      Complex.ofReal_eq_zero] at hp_eq
    simp [f, hp_eq.resolve_right h1]
  have hb4 : ∫ y in a₂..b₂, f (a₁, y) = 0 := by
    rw [intervalIntegral.integral_of_le ha₂.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    have hpt : (a₁, z) ∈ frontier R :=
      hfr (hRc_eq ▸ ⟨⟨le_rfl, ha₁.le⟩, Set.Ioo_subset_Icc_self hz⟩) (Or.inl rfl)
    have hp_eq := hpec (a₁, z) hpt
    rcases hν_v z hz with ⟨h2, h1, _, _⟩
    rw [h2, Complex.ofReal_zero, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      Complex.ofReal_eq_zero] at hp_eq
    simp [f, hp_eq.resolve_right h1]
  rw [hb1, hb2, hb3, hb4] at hDiv
  simp only [sub_zero, zero_add] at hDiv
  have hRc_int : ∫ p in Rc, (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) =
      0 := by
    rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun q hq ↦ hdiv_eq q hq)]
    exact hDiv
  have hmeas_eq : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict R =
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict Rc := by
    rw [hRc_eq]
    change (MeasureTheory.volume.prod MeasureTheory.volume).restrict R =
      (MeasureTheory.volume.prod MeasureTheory.volume).restrict (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)
    rw [← MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc,
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
  change ∫ p, (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p)
    ∂((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict R) = 0
  rw [hmeas_eq]
  exact hRc_int

/-- Vanishing of the constant Neumann mode amplitude $A_0^{\rm TE} = \int_S \widehat{H}_x \, dS
= 0$ on any rectangular cross section $S = (a_1, b_1) \times (a_2, b_2)$ with $C^1$ fields on
$\overline{S}$ and PEC on $\partial S$, derived directly from `curl_integral_eq_zero_rect`. -/
theorem te_constant_mode_amplitude_eq_zero_rect {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {ν : (ℝ × ℝ) → ℝ × ℝ} {ω μ₀ : ℂ} (hωμ : ω * μ₀ ≠ 0)
    {Hx : (ℝ × ℝ) → ℂ} {Ehat : (ℝ × ℝ) → Vec3C}
    (hdiff : ∀ p ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, DifferentiableAt ℝ Ehat p)
    (hcont : ContinuousOn (fderiv ℝ Ehat) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
    (heq : ∀ p ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
      Complex.I * ω * μ₀ * Hx p =
        partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p)
    (hν_h : ∀ y ∈ Set.Ioo a₁ b₁,
      (ν (y, a₂)).1 = 0 ∧ (ν (y, a₂)).2 ≠ 0 ∧ (ν (y, b₂)).1 = 0 ∧ (ν (y, b₂)).2 ≠ 0)
    (hν_v : ∀ z ∈ Set.Ioo a₂ b₂,
      (ν (a₁, z)).2 = 0 ∧ (ν (a₁, z)).1 ≠ 0 ∧ (ν (b₁, z)).2 = 0 ∧ (ν (b₁, z)).1 ≠ 0)
    (hpec : ∀ p ∈ frontier (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂),
      Ehat p 1 * ((ν p).2 : ℂ) - Ehat p 2 * ((ν p).1 : ℂ) = 0) :
    ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, Hx p * 1 = 0 := by
  have hint := curl_integral_eq_zero_rect ha₁ ha₂ hdiff hcont hν_h hν_v hpec
  have hS : MeasurableSet (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hc : Complex.I * ω * μ₀ ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero Complex.I_ne_zero hωμ
  calc ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, Hx p * 1
      = ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
          (Complex.I * ω * μ₀)⁻¹ * (Complex.I * ω * μ₀ * Hx p) :=
          MeasureTheory.setIntegral_congr_fun hS fun p _ ↦ by
            rw [mul_one, inv_mul_cancel_left₀ hc]
    _ = (Complex.I * ω * μ₀)⁻¹ *
          ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
            (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p) := by
          rw [MeasureTheory.integral_const_mul]; congr 1
          exact MeasureTheory.setIntegral_congr_fun hS fun p hp ↦ heq p hp
    _ = 0 := by rw [hint, mul_zero]

/-- A TM waveguide mode constructed from a Dirichlet eigenpair $(\varphi, \lambda)$ with
$\lambda \ne 0$, $s^2 = 1$, and $\beta^2 = k^2 - \lambda$ solves the first-order Maxwell
system on $\mathbb{R} \times S$. -/
theorem tmMode_satisfiesMaxwell {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ}
    {lam s β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hs : s ^ 2 = 1)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1)
      0 ω (waveguideModeField (s * β) (tmModeProfileE s β lam φ))
      (waveguideModeField (s * β) (tmModeProfileH s (ω : ℂ) ε₀ lam φ)) := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _, _, hLap, _⟩
  rw [zero_eq_zero_smul_mode, firstOrderMaxwell_waveguideMode_iff_systRecov hS
    (fun _ hp ↦ (contDiffAt_tmModeProfileE hφ s β hp).differentiableWithinAt)
    (fun _ hp ↦ (contDiffAt_tmModeProfileH hφ s (ω : ℂ) ε₀ hp).differentiableWithinAt)]
  intro p hp; have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
  have hL := hLap p hp; rw [laplacian2D_apply] at hL
  have hh0 := funext (tmModeProfileH_zero s (ω : ℂ) ε₀ lam φ)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [funext (tmModeProfileE_two s β lam φ), funext (tmModeProfileE_one s β lam φ),
      partialY_const_mul _ (differentiableAt_partialZ hp2),
      partialZ_const_mul _ (differentiableAt_partialY hp2), partialY_partialZ_comm hp2,
      tmModeProfileH_zero]; ring
  · rw [funext (tmModeProfileE_zero s β lam φ),
      partialZ_const_mul s (hp2.differentiableAt (by norm_num)), tmModeProfileE_two,
      tmModeProfileH_one]; field_simp [hlam]; ring_nf; rw [Complex.I_sq, hβ, hk]; ring
  · rw [funext (tmModeProfileE_zero s β lam φ),
      partialY_const_mul s (hp2.differentiableAt (by norm_num)), tmModeProfileE_one,
      tmModeProfileH_two]; field_simp [hlam]; ring_nf; rw [Complex.I_sq, hβ, hk]; ring
  · rw [funext (tmModeProfileH_two s (ω : ℂ) ε₀ lam φ),
      funext (tmModeProfileH_one s (ω : ℂ) ε₀ lam φ),
      partialY_const_mul _ (differentiableAt_partialY hp2),
      partialZ_const_mul _ (differentiableAt_partialZ hp2), tmModeProfileE_zero]
    field_simp [hlam]; linear_combination -(s * Complex.I * ↑ω * ε₀) * hL
  · rw [hh0, partialZ_const, add_zero, tmModeProfileH_two, tmModeProfileE_one]
    field_simp [hlam]; ring_nf; rw [hs]; ring
  · rw [hh0, partialY_const, sub_zero, tmModeProfileH_one, tmModeProfileE_two]
    field_simp [hlam]; ring_nf; rw [hs]; ring

/-- Every TM waveguide mode solves $\nabla \times (\nabla \times E) - k^2 E = 0$ on
$\mathbb{R} \times S$. -/
theorem tmMode_secondOrderMaxwell {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ}
    {lam s β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hs : s ^ 2 = 1)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k
        (waveguideModeField (s * β) (tmModeProfileE s β lam φ)) x = 0 := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, _⟩
  exact secondOrderMaxwell_of_firstOrderMaxwell (isOpen_waveguideDomain hS)
    (tmMode_satisfiesMaxwell hφ hlam hs hβ hk) (differentiableOn_tmModeH hφ) hk

/-- Every TM waveguide mode with $s^2 = 1$ is divergence-free ($\nabla \cdot E = 0$) on
$\mathbb{R} \times S$. -/
theorem tmMode_div3DC_eq_zero {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam s β : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hs : s ^ 2 = 1) :
    ∀ x ∈ waveguideDomain S,
      div3DC (waveguideModeField (s * β) (tmModeProfileE s β lam φ)) x = 0 := by
  intro x hx; rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _, _, hLap, _⟩
  have hp := mem_waveguideDomain_iff.mp hx; have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
  have hL := hLap (x 1, x 2) hp; rw [laplacian2D_apply] at hL
  rw [div3DC_waveguideModeField (s * β) (contDiffAt_tmModeProfileE hφ s β hp),
    tmModeProfileE_zero, funext (tmModeProfileE_one s β lam φ),
    funext (tmModeProfileE_two s β lam φ), partialY_const_mul _ (differentiableAt_partialY hp2),
    partialZ_const_mul _ (differentiableAt_partialZ hp2)]
  refine mul_eq_zero.mpr (Or.inr ?_)
  field_simp [hlam]
  linear_combination -(Complex.I * β) * hL + (Complex.I * β * lam * φ (x 1, x 2)) * hs

/-- Axial PEC condition $E_x = 0$ on $\mathbb{R} \times \partial S$ for every TM mode. -/
theorem tmMode_pec_axial_eq_zero {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam s β : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) :
    ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (s * β) (tmModeProfileE s β lam φ) x 0 = 0 := by
  intro x hx; rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨_, _, _, _, _, hDir⟩
  simp [waveguideModeField_apply, tmModeProfileE_zero, hDir (x 1, x 2) hx]

/-- Full PEC boundary condition $E \times n = 0$ on $\mathbb{R} \times \partial S$ for a TM mode
when $n_z \partial_y \varphi - n_y \partial_z \varphi = 0$ on $\partial S$. -/
theorem tmMode_pec_boundary {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ}
    {lam s β : ℂ} (hφ : IsDirichletEigenpair S φ lam)
    (htan : ∀ p ∈ frontier S, (ν p).2 • partialY φ p - (ν p).1 • partialZ φ p = 0) :
    ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (s * β) (tmModeProfileE s β lam φ) x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0 := by
  intro x hx; rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨_, _, _, _, _, hDir⟩
  have ht := htan (x 1, x 2) hx; simp only [Complex.real_smul] at ht
  refine waveguideModeField_pec_helper (by simp [tmModeProfileE_zero, hDir _ hx]) ?_
  rw [tmModeProfileE_one, tmModeProfileE_two]; linear_combination (Complex.I * β / lam) * ht

/-- A TEM waveguide mode generated by a 2D harmonic potential $\psi$ ($\Delta_{(y,z)} \psi = 0$)
with $\beta^2 = k^2$ and $\omega \mu_0 \ne 0$ solves the first-order Maxwell system. -/
theorem temMode_satisfiesMaxwell {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    {β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hβ : β ^ 2 = k ^ 2) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0) :
    SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1)
      0 ω (waveguideModeField β (temModeProfileE ψ))
      (waveguideModeField β (temModeProfileH β (ω : ℂ) μ₀ ψ)) := by
  rw [zero_eq_zero_smul_mode, firstOrderMaxwell_waveguideMode_iff_systRecov hS
    (fun _ hp ↦ (contDiffAt_temModeProfileE hS hψ hp).differentiableWithinAt)
    (fun _ hp ↦ (contDiffAt_temModeProfileH hS hψ β (ω : ℂ) μ₀ hp).differentiableWithinAt)]
  intro p hp; have hp2 := hψ.contDiffAt (hS.mem_nhds hp)
  have hL := hlap p hp; rw [laplacian2D_apply] at hL
  have hω_nz : (ω : ℂ) ≠ 0 := (mul_ne_zero_iff.mp hωμ).1
  have hμ_nz : μ₀ ≠ 0 := (mul_ne_zero_iff.mp hωμ).2
  have he0 := funext (temModeProfileE_zero ψ)
  have hh0 := funext (temModeProfileH_zero β (ω : ℂ) μ₀ ψ)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [funext (temModeProfileE_two ψ), funext (temModeProfileE_one ψ),
      partialY_partialZ_comm hp2, temModeProfileH_zero]; ring
  · rw [he0, partialZ_const, add_zero, temModeProfileE_two, temModeProfileH_one]
    field_simp [hω_nz, hμ_nz]
  · rw [he0, partialY_const, sub_zero, temModeProfileE_one, temModeProfileH_two]
    field_simp [hω_nz, hμ_nz]
  · rw [funext (temModeProfileH_two β (ω : ℂ) μ₀ ψ),
      funext (temModeProfileH_one β (ω : ℂ) μ₀ ψ),
      partialY_const_mul _ (differentiableAt_partialY hp2),
      partialZ_const_mul _ (differentiableAt_partialZ hp2), temModeProfileE_zero]
    linear_combination (β / ((ω : ℂ) * μ₀)) * hL
  · rw [hh0, partialZ_const, add_zero, temModeProfileH_two, temModeProfileE_one]
    field_simp [hω_nz, hμ_nz]; rw [hβ, hk]; ring
  · rw [hh0, partialY_const, sub_zero, temModeProfileH_one, temModeProfileE_two]
    field_simp [hω_nz, hμ_nz]; rw [hβ, hk]; ring

/-- Every TEM waveguide mode solves $\nabla \times (\nabla \times E) - k^2 E = 0$ on
$\mathbb{R} \times S$. -/
theorem temMode_secondOrderMaxwell {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    {β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hβ : β ^ 2 = k ^ 2) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0) :
    ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField β (temModeProfileE ψ)) x = 0 :=
  secondOrderMaxwell_of_firstOrderMaxwell (isOpen_waveguideDomain hS)
    (temMode_satisfiesMaxwell hS hψ hlap hβ hk hωμ) (differentiableOn_temModeH hS hψ β β _ μ₀) hk

/-- Every TEM waveguide mode generated by a harmonic potential $\psi$ is divergence-free
($\nabla \cdot E = 0$) on $\mathbb{R} \times S$. -/
theorem temMode_div3DC_eq_zero {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (hlap : ∀ p ∈ S, laplacian2D ψ p = 0) (β : ℂ) :
    ∀ x ∈ waveguideDomain S, div3DC (waveguideModeField β (temModeProfileE ψ)) x = 0 := by
  intro x hx; have hp := mem_waveguideDomain_iff.mp hx
  have hL := hlap (x 1, x 2) hp; rw [laplacian2D_apply] at hL
  rw [div3DC_waveguideModeField β (contDiffAt_temModeProfileE hS hψ hp),
    temModeProfileE_zero, mul_zero, zero_add,
    funext (temModeProfileE_one ψ), funext (temModeProfileE_two ψ), hL, mul_zero]

/-- When $k$ is real ($\mathrm{Im}\,k = 0$), every TEM propagation constant satisfying
$\beta^2 = k^2$ is real ($\mathrm{Im}\,\beta = 0$, i.e. propagative). -/
theorem temMode_propagative {β k : ℂ} (hβ : β ^ 2 = k ^ 2) (hk : k.im = 0) : β.im = 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ with rfl | rfl <;> simp [hk]

/-- Necessity of $\beta^2 = k^2$ for a nonzero TEM mode: if $\widehat{E}_x = \widehat{H}_x = 0$
and $k^2 - \beta^2 \ne 0$, any solution of the transverse recovery system vanishes identically. -/
theorem temMode_transverse_eq_zero_of_ne {c d β k : ℂ} (hcd : c * d = k ^ 2)
    (hkβ : k ^ 2 - β ^ 2 ≠ 0) {Ehat Hhat : (ℝ × ℝ) → Vec3C} {p : ℝ × ℝ}
    (hEx : Ehat p 0 = 0) (hHx : Hhat p 0 = 0)
    (hsys : recoveryMatrix4 c d β *ᵥ ![Ehat p 1, Ehat p 2, Hhat p 1, Hhat p 2] = 0) :
    Ehat p = 0 ∧ Hhat p = 0 := by
  have hv := recoveryMatrix4_mulVec_unique (by rwa [hcd]) hsys (Matrix.mulVec_zero _)
  have hv0 := congr_fun hv 0; have hv1 := congr_fun hv 1
  have hv2 := congr_fun hv 2; have hv3 := congr_fun hv 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at hv0 hv1 hv2 hv3
  constructor <;> · ext i; fin_cases i <;> assumption

end ModeVerification

/-! ### 2. Modal Superposition, Tangential Traces, and Diagonalization -/

section SuperpositionAndDiagonalization

private lemma curl3DC_finset_sum {ι : Type*} (I : Finset ι) (A : ι → ℂ)
    (F : ι → Vec3R → Vec3C) {x : Vec3R} (hF : ∀ i ∈ I, DifferentiableAt ℝ (F i) x) :
    curl3DC (fun y ↦ ∑ i ∈ I, A i • F i y) x = ∑ i ∈ I, A i • curl3DC (F i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hFa := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, DifferentiableAt ℝ (F i) x :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, A i • F i y) x := by
      rw [show (fun y ↦ ∑ i ∈ s, A i • F i y) = ∑ i ∈ s, fun y ↦ A i • F i y by ext; simp]
      exact DifferentiableAt.sum fun i hi ↦ (hFs i hi).const_smul (A i)
    rw [show (fun y ↦ ∑ i ∈ insert a s, A i • F i y) =
      fun y ↦ A a • F a y + ∑ i ∈ s, A i • F i y by ext; simp [Finset.sum_insert ha],
      curl3DC_add (u := fun y ↦ A a • F a y) (hFa.const_smul (A a)) hs,
      curl3DC_smul (A a) hFa, ih hFs, Finset.sum_insert ha]

/-- Modal superposition for the first-order Maxwell system. -/
theorem satisfiesComplexMaxwellEquations_sum {ι : Type*} (I : Finset ι)
    {Ω : Set Vec3R} {ε μ : Vec3R → Mat3C} {ω : ℝ} (A : ι → ℂ) (E H : ι → Vec3R → Vec3C)
    (hE : ∀ i ∈ I, DifferentiableOn ℝ (E i) Ω) (hH : ∀ i ∈ I, DifferentiableOn ℝ (H i) Ω)
    (hMax : ∀ i ∈ I, SatisfiesComplexMaxwellEquations Ω ε μ 0 ω (E i) (H i)) (hΩ : IsOpen Ω) :
    SatisfiesComplexMaxwellEquations Ω ε μ 0 ω
      (fun x ↦ ∑ i ∈ I, A i • E i x) (fun x ↦ ∑ i ∈ I, A i • H i x) := by
  rw [satisfiesComplexMaxwellEquations_iff]; intro x hx; constructor
  · rw [curl3DC_finset_sum I A E fun i hi ↦ (hE i hi).differentiableAt (hΩ.mem_nhds hx)]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_comm (Complex.I * ↑ω)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(satisfiesComplexMaxwellEquations_iff.mp (hMax i hi) x hx).1]
  · rw [curl3DC_finset_sum I A H fun i hi ↦ (hH i hi).differentiableAt (hΩ.mem_nhds hx),
      Pi.zero_apply, add_zero]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum,
      smul_comm (-Complex.I * ↑ω)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have h2 := (satisfiesComplexMaxwellEquations_iff.mp (hMax i hi) x hx).2
      rw [Pi.zero_apply, add_zero] at h2; rw [h2]

/-- Modal superposition for the second-order Maxwell operator $\mathcal{L}(E) = 0$. -/
theorem maxwellSecondOrderOp_sum {ι : Type*} (I : Finset ι) {Ω : Set Vec3R} (hΩ : IsOpen Ω)
    {k : ℂ} (A : ι → ℂ) (E : ι → Vec3R → Vec3C)
    (hE : ∀ i ∈ I, DifferentiableOn ℝ (E i) Ω)
    (hcE : ∀ i ∈ I, DifferentiableOn ℝ (curl3DC (E i)) Ω)
    (h2nd : ∀ i ∈ I, ∀ x ∈ Ω, maxwellSecondOrderOp k (E i) x = 0) :
    ∀ x ∈ Ω, maxwellSecondOrderOp k (fun y ↦ ∑ i ∈ I, A i • E i y) x = 0 := by
  intro x hx
  have hcurl : curl3DC (fun y ↦ ∑ i ∈ I, A i • E i y) =ᶠ[nhds x]
      fun y ↦ ∑ i ∈ I, A i • curl3DC (E i) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact curl3DC_finset_sum I A E fun i hi ↦ (hE i hi).differentiableAt (hΩ.mem_nhds hy)
  have hcc : curlCurl3DC (fun y ↦ ∑ i ∈ I, A i • E i y) x =
      ∑ i ∈ I, A i • curlCurl3DC (E i) x := by
    rw [curlCurl3DC_apply, curl3DC_congr_nhds hcurl]
    exact curl3DC_finset_sum I A (fun i ↦ curl3DC (E i))
      fun i hi ↦ (hcE i hi).differentiableAt (hΩ.mem_nhds hx)
  rw [maxwellSecondOrderOp_apply, hcc, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [smul_comm, ← smul_sub, ← maxwellSecondOrderOp_apply, h2nd i hi x hx, smul_zero]

/-- Superposition of PEC boundary conditions. -/
theorem pec_boundary_sum {ι : Type*} (I : Finset ι) (A : ι → ℂ) (E : ι → Vec3R → Vec3C)
    {x n : Vec3R} (hpec : ∀ i ∈ I, E i x ⨯₃ realToComplexVec n = 0) :
    (∑ i ∈ I, A i • E i x) ⨯₃ realToComplexVec n = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      hpec a (Finset.mem_insert_self a s), smul_zero, zero_add]
    exact ih fun i hi ↦ hpec i (Finset.mem_insert_of_mem hi)

/-- Axial cross product trace $\widehat{E}^{\rm TE} \times \mathbf{e}_x$ is independent of
$\pm\beta$. -/
theorem teModeProfileE_cross_eXNormal_pm_indep (β ω μ₀ lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    waveguideModeField β (teModeProfileE ω μ₀ lam φ) (mkVec3R 0 p.1 p.2) ⨯₃
        realToComplexVec eXNormal =
      waveguideModeField (-β) (teModeProfileE ω μ₀ lam φ) (mkVec3R 0 p.1 p.2) ⨯₃
        realToComplexVec eXNormal := by
  simp [waveguideModeField_apply]

/-- Axial cross product trace $\widehat{E}^{\rm TEM} \times \mathbf{e}_x$ is independent of
$\pm\beta$. -/
theorem temModeProfileE_cross_eXNormal_pm_indep (β : ℂ) (ψ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    waveguideModeField β (temModeProfileE ψ) (mkVec3R 0 p.1 p.2) ⨯₃
        realToComplexVec eXNormal =
      waveguideModeField (-β) (temModeProfileE ψ) (mkVec3R 0 p.1 p.2) ⨯₃
        realToComplexVec eXNormal := by
  simp [waveguideModeField_apply]

/-- Axial cross product trace $\widehat{E}^{\rm TM,\pm} \times \mathbf{e}_x$ is independent of
$s \in \{+1, -1\}$. -/
theorem tmModeProfileE_cross_eXNormal_pm_indep (β lam : ℂ) (φ : (ℝ × ℝ) → ℂ) (p : ℝ × ℝ) :
    tmModeProfileE 1 β lam φ p ⨯₃ realToComplexVec eXNormal =
      tmModeProfileE (-1) β lam φ p ⨯₃ realToComplexVec eXNormal := by
  rw [crossProduct_eXNormal, crossProduct_eXNormal, tmModeProfileE_one, tmModeProfileE_one,
    tmModeProfileE_two, tmModeProfileE_two]

private lemma prop_BC_zero_axial {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {Uhat : (ℝ × ℝ) → Vec3C} (hU : DifferentiableOn ℝ Uhat S) (hU0 : ∀ p, Uhat p 0 = 0)
    (β' : ℂ) {x : Vec3R} (hx : x ∈ waveguideDomain S) :
    (curl3DC (waveguideModeField β' Uhat) x ⨯₃ realToComplexVec eXNormal) ⨯₃
        realToComplexVec eXNormal =
      (Complex.I * β') • (waveguideModeField β' Uhat x ⨯₃ realToComplexVec eXNormal) := by
  have hUx := hU.differentiableAt (hS.mem_nhds (mem_waveguideDomain_iff.mp hx))
  have hE0 : (fun y ↦ waveguideModeField β' Uhat y 0) = 0 := by
    ext y; rw [waveguideModeField_apply, Pi.smul_apply, smul_eq_mul, hU0, mul_zero]; rfl
  have hcurl : curl3DC (waveguideModeField β' Uhat) x ⨯₃ realToComplexVec eXNormal =
      (Complex.I * β') • waveguideModeField β' Uhat x := by
    rw [curl3DC_cross_eXNormal_eq, hE0, partialDerivC_zero, partialDerivC_zero,
      partialDerivC_waveguideModeField_zero β' hUx 1,
      partialDerivC_waveguideModeField_zero β' hUx 2]
    ext i; fin_cases i <;> simp [waveguideModeField_apply, hU0]
  rw [hcurl, map_smul, LinearMap.smul_apply]

/-- Diagonalization of $E \mapsto ((\nabla \times E) \times \mathbf{e}_x) \times \mathbf{e}_x$
on TE modes with eigenvalue $i s \beta$. -/
theorem prop_BC_TE_TM_te {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ}
    {lam s β ω μ₀ : ℂ} (hφ : IsNeumannEigenpair S ν φ lam)
    {x : Vec3R} (hx : x ∈ waveguideDomain S) :
    (curl3DC (waveguideModeField (s * β) (teModeProfileE ω μ₀ lam φ)) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * (s * β)) •
        (waveguideModeField (s * β) (teModeProfileE ω μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal) := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, _⟩
  exact prop_BC_zero_axial hS
    (fun _ hp ↦ (contDiffAt_teModeProfileE hφ ω μ₀ hp).differentiableWithinAt)
    (fun p ↦ teModeProfileE_zero ω μ₀ lam φ p) (s * β) hx

/-- Diagonalization of $E \mapsto ((\nabla \times E) \times \mathbf{e}_x) \times \mathbf{e}_x$
on TEM modes with eigenvalue $i s k$. -/
theorem prop_BC_TE_TM_tem {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (s k : ℂ) {x : Vec3R} (hx : x ∈ waveguideDomain S) :
    (curl3DC (waveguideModeField (s * k) (temModeProfileE ψ)) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * (s * k)) •
        (waveguideModeField (s * k) (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal) :=
  prop_BC_zero_axial hS (fun _ hp ↦ (contDiffAt_temModeProfileE hS hψ hp).differentiableWithinAt)
    (fun p ↦ temModeProfileE_zero ψ p) (s * k) hx

/-- Diagonalization of $E \mapsto ((\nabla \times E) \times \mathbf{e}_x) \times \mathbf{e}_x$
on TM modes with eigenvalue $i s k^2 / \beta$. -/
theorem prop_BC_TE_TM_tm {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam s β k : ℂ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ_nz : β ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) {x : Vec3R} (hx : x ∈ waveguideDomain S) :
    (curl3DC (waveguideModeField (s * β) (tmModeProfileE s β lam φ)) x ⨯₃
        realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
      (Complex.I * (s * (k ^ 2 / β))) •
        (waveguideModeField (s * β) (tmModeProfileE s β lam φ) x ⨯₃
          realToComplexVec eXNormal) := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _⟩
  have hp := mem_waveguideDomain_iff.mp hx; have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
  have hk2 : k ^ 2 = β ^ 2 + lam := by linear_combination -hβ
  have hcurl : curl3DC (waveguideModeField (s * β) (tmModeProfileE s β lam φ)) x =
      (-Complex.I * (s * (k ^ 2 / β))) •
        (waveguideModeField (s * β) (tmModeProfileE s β lam φ) x ⨯₃
          realToComplexVec eXNormal) := by
    rw [curl3DC_waveguideModeField (s * β) (contDiffAt_tmModeProfileE hφ s β hp),
      crossProduct_eXNormal, waveguideModeField_apply,
      funext (tmModeProfileE_zero s β lam φ), funext (tmModeProfileE_one s β lam φ),
      funext (tmModeProfileE_two s β lam φ),
      partialY_const_mul _ (differentiableAt_partialZ hp2),
      partialZ_const_mul _ (differentiableAt_partialY hp2),
      partialY_const_mul _ (hp2.differentiableAt (by norm_num)),
      partialZ_const_mul _ (hp2.differentiableAt (by norm_num)),
      partialY_partialZ_comm hp2]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, tmModeProfileE_two]
      rw [hk2]; field_simp [hlam, hβ_nz]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, tmModeProfileE_one]
      rw [hk2]; field_simp [hlam, hβ_nz]; ring_nf; rw [Complex.I_sq]; ring
  rw [hcurl, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    triple_cross_eXNormal_eq, smul_neg, ← neg_smul]; congr 1; ring

end SuperpositionAndDiagonalization

end Papers.arxiv_2502_15548
