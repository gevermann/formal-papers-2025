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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2502_15548.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Waveguide Vector Calculus, Maxwell Equivalence, and Recovery System

Vector calculus identities, equivalence between first-order and second-order time-harmonic
Maxwell's equations, PEC boundary decomposition, and separable mode ansatz calculus yielding
`\eqref{pb:ex-modes}`, `\eqref{pb:hx-modes}`, `\eqref{eq:syst-recov}`, and `\eqref{eq:syst-recov-2}`
(`arXiv:2502.15548v3`, Section 2).

## Main declarations

- **Maxwell equivalence and PEC algebra**: `curlCurl3DC_eq_grad_div_sub_vecLaplacian`,
  `secondOrderMaxwell_of_firstOrderMaxwell`, `firstOrderMaxwell_of_secondOrderMaxwell`,
  `maxwellSecondOrder_iff_exists_firstOrderMaxwell`, `div3DC_eq_zero_of_firstOrderMaxwell`,
  `vecLaplacian3DC_add_sq_mul_eq_zero`, `pec_boundary_iff`, `crossProduct_eXNormal`,
  `curl3DC_cross_eXNormal_eq`, `triple_cross_eXNormal_eq`.
- **Transverse derivative and mode ansatz calculus**: `partialY_const`, `partialZ_const`,
  `partialY_const_mul`, `partialZ_const_mul`, `differentiableAt_partialY`,
  `differentiableAt_partialZ`, `partialY_partialZ_comm`, `isOpen_waveguideDomain`,
  `differentiableAt_waveguideModeField`, `partialDerivC_waveguideModeField_zero`,
  `partialDerivC_waveguideModeField_one`, `partialDerivC_waveguideModeField_two`,
  `curl3DC_waveguideModeField`, `div3DC_waveguideModeField`, `vecLaplacian3DC_waveguideModeField`,
  `mode_helmholtz_coord_iff`, `mode_helmholtz_x_iff`.
- **Axial problems and transverse recovery**: `pb_ex_modes_of_maxwell`, `pb_hx_modes_of_maxwell`,
  `firstOrderMaxwell_waveguideMode_iff_systRecov`, `systRecov_iff_recoveryMatrix4`,
  `det_recoveryMatrix4`, `det_recoveryMatrix4_ne_zero_iff`, `recoveryMatrix4_mulVec_unique`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 2, equations `\eqref{Maxwell-eq}` through `\eqref{eq:syst-recov-2}`.

## Statement notes

None for the equivalence, differential calculus, and $4 \times 4$ recovery identities here;
see `Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`) for downstream spectral
parameter notes.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

/-! ### 1. Vector Calculus Identities and Maxwell Equivalence -/

section MaxwellEquivalence

private lemma differentiableAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f0 f1 f2 : E → ℂ} {x : E} (h0 : DifferentiableAt ℝ f0 x)
    (h1 : DifferentiableAt ℝ f1 x) (h2 : DifferentiableAt ℝ f2 x) :
    DifferentiableAt ℝ (fun y ↦ ![f0 y, f1 y, f2 y]) x :=
  differentiableAt_pi.mpr fun j ↦ match j with
    | 0 => by simpa using h0 | 1 => by simpa using h1 | 2 => by simpa using h2

private lemma contDiffAt_vec3C_comp {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {u : D → Vec3C} {x : D} (hu : ContDiffAt ℝ 2 u x) (j : Fin 3) :
    ContDiffAt ℝ 2 (fun y ↦ u y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.contDiffAt.comp x hu

private lemma differentiableAt_partialDerivC_comp {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 3) :
    DifferentiableAt ℝ (partialDerivC i (fun y ↦ u y j)) x :=
  (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).differentiableAt.comp x
    (((contDiffAt_vec3C_comp hu j).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

private lemma differentiableAt_curl3DC {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (curl3DC u) x := by
  have hd := differentiableAt_partialDerivC_comp hu
  rw [show curl3DC u = fun y ↦
      ![partialDerivC 1 (fun z ↦ u z 2) y - partialDerivC 2 (fun z ↦ u z 1) y,
        partialDerivC 2 (fun z ↦ u z 0) y - partialDerivC 0 (fun z ↦ u z 2) y,
        partialDerivC 0 (fun z ↦ u z 1) y - partialDerivC 1 (fun z ↦ u z 0) y] by
    ext y i; fin_cases i <;> rfl]
  exact differentiableAt_fin3 ((hd 1 2).fun_sub (hd 2 1)) ((hd 2 0).fun_sub (hd 0 2))
    ((hd 0 1).fun_sub (hd 1 0))

private lemma div3DC_congr_nhds {u v : Vec3R → Vec3C} {x : Vec3R} (huv : u =ᶠ[nhds x] v) :
    div3DC u x = div3DC v x := by
  rw [div3DC_def, div3DC_def]
  exact Finset.sum_congr rfl fun i _ ↦
    partialDerivC_congr_nhds (huv.mono fun y hy ↦ congr_fun hy i) i

private lemma partialDerivC_div3DC {u : Vec3R → Vec3C} {x : Vec3R}
    (hu : ContDiffAt ℝ 2 u x) (j : Fin 3) :
    partialDerivC j (div3DC u) x =
      ∑ i : Fin 3, partialDerivC j (partialDerivC i (fun y ↦ u y i)) x := by
  have hd := differentiableAt_partialDerivC_comp hu
  rw [show div3DC u = fun y ↦ partialDerivC 0 (fun z ↦ u z 0) y +
      (partialDerivC 1 (fun z ↦ u z 1) y + partialDerivC 2 (fun z ↦ u z 2) y) by
      ext y; rw [div3DC_apply, Fin.sum_univ_three]; ring,
    partialDerivC_add (hd 0 0) ((hd 1 1).fun_add (hd 2 2)),
    partialDerivC_add (hd 1 1) (hd 2 2), Fin.sum_univ_three]; ring

/-- Vector calculus identity $(\nabla \times (\nabla \times E))_j =
\partial_j (\nabla \cdot E) - \Delta E_j$ for any $C^2$ vector field $E$ at $x$. -/
theorem curlCurl3DC_eq_grad_div_sub_vecLaplacian {E : Vec3R → Vec3C} {x : Vec3R}
    (hE : ContDiffAt ℝ 2 E x) (j : Fin 3) :
    curlCurl3DC E x j = partialDerivC j (div3DC E) x - vecLaplacian3DC E x j := by
  have hc := contDiffAt_vec3C_comp hE; have hd := differentiableAt_partialDerivC_comp hE
  rw [curlCurl3DC_apply, partialDerivC_div3DC hE j, vecLaplacian3DC_apply, Fin.sum_univ_three,
    Fin.sum_univ_three]
  match j with
  | 0 => simp only [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two]
         rw [partialDerivC_sub (hd 0 1) (hd 1 0), partialDerivC_sub (hd 2 0) (hd 0 2),
           partialDerivC_comm (hc 1) 1 0, partialDerivC_comm (hc 2) 2 0]; ring
  | 1 => simp only [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two]
         rw [partialDerivC_sub (hd 1 2) (hd 2 1), partialDerivC_sub (hd 0 1) (hd 1 0),
           partialDerivC_comm (hc 2) 2 1, partialDerivC_comm (hc 0) 0 1]; ring
  | 2 => simp only [curl3DC_apply_zero, curl3DC_apply_one, curl3DC_apply_two]
         rw [partialDerivC_sub (hd 2 0) (hd 0 2), partialDerivC_sub (hd 1 2) (hd 2 1),
           partialDerivC_comm (hc 0) 0 2, partialDerivC_comm (hc 1) 1 2]; ring

/-- Forward Maxwell equivalence: every first-order solution $(E, H)$ with $H$ differentiable on
open $\Omega$ satisfies $\nabla \times (\nabla \times E) - k^2 E = 0$. -/
theorem secondOrderMaxwell_of_firstOrderMaxwell {Ω : Set Vec3R} (hΩ : IsOpen Ω)
    {ε₀ μ₀ k : ℂ} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hMax : SatisfiesComplexMaxwellEquations Ω (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1) 0 ω E H)
    (hH : DifferentiableOn ℝ H Ω) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    ∀ x ∈ Ω, maxwellSecondOrderOp k E x = 0 := by
  intro x hx
  have hnhds : curl3DC E =ᶠ[nhds x] fun y ↦ (Complex.I * (ω : ℂ) * μ₀) • H y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [(satisfiesComplexMaxwellEquations_iff.mp hMax y hy).1,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_assoc]
  have h2 := (satisfiesComplexMaxwellEquations_iff.mp hMax x hx).2
  rw [Pi.zero_apply, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h2
  rw [maxwellSecondOrderOp_apply, curlCurl3DC_apply, curl3DC_congr_nhds hnhds,
    curl3DC_smul _ (hH.differentiableAt (hΩ.mem_nhds hx)), h2, smul_smul,
    show Complex.I * (ω : ℂ) * μ₀ * (-Complex.I * (ω : ℂ) * ε₀) = k ^ 2 by
      rw [hk]; ring_nf; rw [Complex.I_sq]; ring, sub_self]

/-- Converse Maxwell equivalence: a second-order solution $E$ with $\nabla \times E$
differentiable and $\omega, \mu_0 \ne 0$ gives $H = (i\omega\mu_0)^{-1} \nabla \times E$
solving the first-order Maxwell system. -/
theorem firstOrderMaxwell_of_secondOrderMaxwell {Ω : Set Vec3R} (hΩ : IsOpen Ω)
    {ε₀ μ₀ k : ℂ} {ω : ℝ} {E : Vec3R → Vec3C}
    (hE : DifferentiableOn ℝ (curl3DC E) Ω)
    (h2nd : ∀ x ∈ Ω, maxwellSecondOrderOp k E x = 0)
    (hω : (ω : ℂ) ≠ 0) (hμ : μ₀ ≠ 0) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    SatisfiesComplexMaxwellEquations Ω (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1) 0 ω E
      (fun x ↦ (Complex.I * (ω : ℂ) * μ₀)⁻¹ • curl3DC E x) := by
  rw [satisfiesComplexMaxwellEquations_iff]; intro x hx
  have hden : Complex.I * (ω : ℂ) * μ₀ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hω) hμ
  refine ⟨by rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, smul_smul,
      mul_inv_cancel₀ hden, one_smul], ?_⟩
  have hceq : curlCurl3DC E x = (k ^ 2) • E x :=
    sub_eq_zero.mp (by simpa [maxwellSecondOrderOp_apply] using h2nd x hx)
  rw [curl3DC_smul _ (hE.differentiableAt (hΩ.mem_nhds hx)), ← curlCurl3DC_apply,
    hceq, smul_smul, Pi.zero_apply, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    show (Complex.I * (ω : ℂ) * μ₀)⁻¹ * k ^ 2 = -Complex.I * (ω : ℂ) * ε₀ by
      rw [hk, inv_mul_eq_iff_eq_mul₀ hden]; ring_nf; rw [Complex.I_sq]; ring]

/-- Equivalence between the second-order Maxwell system with PEC boundary conditions and the
existence of a differentiable magnetic field $H$ solving first-order Maxwell with PEC BC. -/
theorem maxwellSecondOrder_iff_exists_firstOrderMaxwell {Ω Γ : Set Vec3R} (hΩ : IsOpen Ω)
    {ε₀ μ₀ k : ℂ} {ω : ℝ} {E : Vec3R → Vec3C} {ν : Vec3R → Vec3R}
    (hE : DifferentiableOn ℝ (curl3DC E) Ω)
    (hω : (ω : ℂ) ≠ 0) (hμ : μ₀ ≠ 0) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    ((∀ x ∈ Ω, maxwellSecondOrderOp k E x = 0) ∧
        (∀ x ∈ Γ, E x ⨯₃ realToComplexVec (ν x) = 0)) ↔
      ∃ H : Vec3R → Vec3C, DifferentiableOn ℝ H Ω ∧
        SatisfiesComplexMaxwellEquations Ω (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1) 0 ω E H ∧
        (∀ x ∈ Γ, E x ⨯₃ realToComplexVec (ν x) = 0) := by
  constructor
  · rintro ⟨h2nd, hpec⟩
    let L : Vec3C →L[ℝ] Vec3C :=
      ((Complex.I * (ω : ℂ) * μ₀)⁻¹ • ContinuousLinearMap.id ℂ Vec3C).restrictScalars ℝ
    exact ⟨fun x ↦ L (curl3DC E x), fun x hx ↦
      (L.hasFDerivAt.comp_hasFDerivWithinAt x (hE x hx).hasFDerivWithinAt).differentiableWithinAt,
      firstOrderMaxwell_of_secondOrderMaxwell hΩ hE h2nd hω hμ hk, hpec⟩
  · rintro ⟨H, hH, hMax, hpec⟩
    exact ⟨secondOrderMaxwell_of_firstOrderMaxwell hΩ hMax hH hk, hpec⟩

/-- Divergence-free property $\nabla \cdot E = 0$ on open $\Omega$ for any first-order Maxwell
solution $(E, H)$ with $H \in C^2(\Omega)$ and $\omega \varepsilon_0 \ne 0$. -/
theorem div3DC_eq_zero_of_firstOrderMaxwell {Ω : Set Vec3R} (hΩ : IsOpen Ω)
    {ε₀ μ₀ : ℂ} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hH : ContDiffOn ℝ 2 H Ω) (hωε : (ω : ℂ) * ε₀ ≠ 0)
    (hMax : SatisfiesComplexMaxwellEquations Ω (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1) 0 ω E H) :
    ∀ x ∈ Ω, div3DC E x = 0 := by
  intro x hx; let c : ℂ := -Complex.I * (ω : ℂ) * ε₀
  have hc : c ≠ 0 := by
    dsimp only [c]; rw [mul_assoc]; exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hωε
  have hnhds : E =ᶠ[nhds x] fun y ↦ c⁻¹ • curl3DC H y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have h2 := (satisfiesComplexMaxwellEquations_iff.mp hMax y hy).2
    rw [Pi.zero_apply, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h2
    rw [show curl3DC H y = c • E y by simpa [c, mul_assoc] using h2, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hHx := hH.contDiffAt (hΩ.mem_nhds hx)
  rw [div3DC_congr_nhds hnhds, div3DC_smul c⁻¹ (differentiableAt_curl3DC hHx),
    div3DC_curl3DC hHx, mul_zero]

/-- Componentwise scalar Helmholtz equation $-\Delta E - k^2 E = 0$ on open $\Omega$ for $C^2$
solutions of the first-order Maxwell system with $\omega \varepsilon_0 \ne 0$. -/
theorem vecLaplacian3DC_add_sq_mul_eq_zero {Ω : Set Vec3R} (hΩ : IsOpen Ω)
    {ε₀ μ₀ k : ℂ} {ω : ℝ} {E H : Vec3R → Vec3C}
    (hE : ContDiffOn ℝ 2 E Ω) (hH : ContDiffOn ℝ 2 H Ω)
    (hωε : (ω : ℂ) * ε₀ ≠ 0) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hMax : SatisfiesComplexMaxwellEquations Ω (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1) 0 ω E H) :
    ∀ x ∈ Ω, -vecLaplacian3DC E x - (k ^ 2) • E x = 0 := by
  intro x hx; have hdiv := div3DC_eq_zero_of_firstOrderMaxwell hΩ hH hωε hMax
  have h2nd := secondOrderMaxwell_of_firstOrderMaxwell hΩ hMax
    (hH.differentiableOn (by norm_num)) hk x hx
  ext j
  have hgrad : partialDerivC j (div3DC E) x = 0 := by
    rw [partialDerivC_congr_nhds (by filter_upwards [hΩ.mem_nhds hx] with y hy; exact hdiv y hy),
      partialDerivC_const j 0 x]
  have hcc := curlCurl3DC_eq_grad_div_sub_vecLaplacian (hE.contDiffAt (hΩ.mem_nhds hx)) j
  rw [hgrad, zero_sub] at hcc
  have h2j := congr_fun h2nd j
  simp only [maxwellSecondOrderOp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h2j
  rw [hcc] at h2j; simpa [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h2j

end MaxwellEquivalence

/-! ### 2. PEC Boundary Decomposition and Axial Cross-Product Algebra -/

section PECAndCrossProduct

/-- Perfect Electric Conductor boundary decomposition for lateral normals $n = (0, n_y, n_z)$:
$E \times n = 0 \iff E_y n_z - E_z n_y = 0 \land E_x = 0$. -/
theorem pec_boundary_iff {E : Vec3C} {n : Vec3R} (hn0 : n 0 = 0)
    (hn_nz : n 1 ≠ 0 ∨ n 2 ≠ 0) :
    E ⨯₃ realToComplexVec n = 0 ↔ E 1 * (n 2 : ℂ) - E 2 * (n 1 : ℂ) = 0 ∧ E 0 = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, realToComplexVec_apply, hn0, Complex.ofReal_zero,
      mul_zero, sub_zero, zero_sub, Pi.zero_apply] at h0 h1 h2
    refine ⟨h0, ?_⟩
    rcases hn_nz with hn1 | hn2
    · exact (mul_eq_zero.mp h2).resolve_right (Complex.ofReal_ne_zero.mpr hn1)
    · exact (mul_eq_zero.mp (by simpa using neg_eq_zero.mp h1)).resolve_right
        (Complex.ofReal_ne_zero.mpr hn2)
  · rintro ⟨hcross, hE0⟩; ext i
    fin_cases i <;> simp [cross_apply, realToComplexVec_apply, hn0, hcross, hE0]

/-- Cross product with the axial unit vector $\mathbf{e}_x = (1, 0, 0)^t$:
$U \times \mathbf{e}_x = (0, U_z, -U_y)^t$. -/
theorem crossProduct_eXNormal (U : Vec3C) :
    U ⨯₃ realToComplexVec eXNormal = ![0, U 2, -U 1] := by
  ext i; fin_cases i <;> simp [cross_apply, realToComplexVec_apply, eXNormal_apply]

/-- Axial tangential trace of the curl:
$(\nabla \times E) \times \mathbf{e}_x = (0, \partial_x E_y - \partial_y E_x,
\partial_x E_z - \partial_z E_x)^t$. -/
theorem curl3DC_cross_eXNormal_eq (E : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC E x ⨯₃ realToComplexVec eXNormal =
      ![0, partialDerivC 0 (fun y ↦ E y 1) x - partialDerivC 1 (fun y ↦ E y 0) x,
        partialDerivC 0 (fun y ↦ E y 2) x - partialDerivC 2 (fun y ↦ E y 0) x] := by
  rw [crossProduct_eXNormal, curl3DC_apply_two, curl3DC_apply_one]
  ext i; fin_cases i <;> simp

/-- Triple cross product identity $((U \times \mathbf{e}_x) \times \mathbf{e}_x) \times
\mathbf{e}_x = -(U \times \mathbf{e}_x)$. -/
theorem triple_cross_eXNormal_eq (U : Vec3C) :
    ((U ⨯₃ realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal) ⨯₃
        realToComplexVec eXNormal = -(U ⨯₃ realToComplexVec eXNormal) := by
  rw [crossProduct_eXNormal, crossProduct_eXNormal, crossProduct_eXNormal]
  ext i; fin_cases i <;> simp

end PECAndCrossProduct

/-! ### 3. Mode Ansatz Calculus and Transverse Recovery -/

section ModeAnsatzCalculus

private noncomputable def transProj : Vec3R →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2)

/-- Vanishing of `partialY` on constant functions. -/
theorem partialY_const (c : ℂ) (p : ℝ × ℝ) : partialY (fun _ ↦ c) p = 0 := by
  rw [partialY_def, (hasFDerivAt_const c p).fderiv]; simp

/-- Vanishing of `partialZ` on constant functions. -/
theorem partialZ_const (c : ℂ) (p : ℝ × ℝ) : partialZ (fun _ ↦ c) p = 0 := by
  rw [partialZ_def, (hasFDerivAt_const c p).fderiv]; simp

/-- Scalar linearity of `partialY`. -/
theorem partialY_const_mul (c : ℂ) {f : (ℝ × ℝ) → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : partialY (fun q ↦ c * f q) p = c * partialY f p := by
  rw [partialY_def, (hf.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul, partialY_def]

/-- Scalar linearity of `partialZ`. -/
theorem partialZ_const_mul (c : ℂ) {f : (ℝ × ℝ) → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : partialZ (fun q ↦ c * f q) p = c * partialZ f p := by
  rw [partialZ_def, (hf.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul, partialZ_def]

private lemma differentiableAt_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q v) p :=
  ((ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp p
    (hf.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero

/-- Differentiability of `partialY f` at `p` when `f` is $C^2$ at `p`. -/
theorem differentiableAt_partialY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (partialY f) p := by
  rw [funext (partialY_def f)]; exact differentiableAt_dir hf (1, 0)

/-- Differentiability of `partialZ f` at `p` when `f` is $C^2$ at `p`. -/
theorem differentiableAt_partialZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (partialZ f) p := by
  rw [funext (partialZ_def f)]; exact differentiableAt_dir hf (0, 1)

/-- Symmetry of mixed partial derivatives $\partial_y \partial_z f = \partial_z \partial_y f$
for $C^2$ functions on $\mathbb{R}^2$. -/
theorem partialY_partialZ_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialY (partialZ f) p = partialZ (partialY f) p := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun q ↦ fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := fun v w ↦
    DFunLike.congr_fun
      ((ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p hdf.hasFDerivAt).fderiv w
  rw [partialY_def, funext (partialZ_def f), partialZ_def, funext (partialY_def f),
    hev (0, 1) (1, 0), hev (1, 0) (0, 1)]
  exact hf.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)

private noncomputable def modePhase (β : ℂ) (x : Vec3R) : ℂ :=
  Complex.exp (Complex.I * β * (x 0 : ℂ))

private lemma hasFDerivAt_modePhase (β : ℂ) (x : Vec3R) :
    HasFDerivAt (modePhase β)
      (Complex.exp (Complex.I * β * (x 0 : ℂ)) • ((Complex.I * β) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0))))
      x :=
  (Complex.hasDerivAt_exp _).comp_hasFDerivAt x ((Complex.ofRealCLM.hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt).const_mul
    (Complex.I * β))

private lemma diffAt_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} {x : Vec3R} (hf : DifferentiableAt ℝ f (x 1, x 2)) :
    DifferentiableAt ℝ (fun y : Vec3R ↦ f (y 1, y 2)) x :=
  hf.comp x transProj.differentiableAt

private lemma fderiv_trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} {x : Vec3R} (hf : DifferentiableAt ℝ f (x 1, x 2)) :
    fderiv ℝ (fun y : Vec3R ↦ f (y 1, y 2)) x = (fderiv ℝ f (x 1, x 2)).comp transProj :=
  (hf.hasFDerivAt.comp x transProj.hasFDerivAt).fderiv

private lemma diffAt_comp {Uhat : (ℝ × ℝ) → Vec3C} {p : ℝ × ℝ}
    (hU : DifferentiableAt ℝ Uhat p) (j : Fin 3) : DifferentiableAt ℝ (fun q ↦ Uhat q j) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).differentiableAt.comp p hU

private lemma waveguideModeField_comp_eq (β : ℂ) (Uhat : (ℝ × ℝ) → Vec3C) (j : Fin 3) :
    (fun y ↦ waveguideModeField β Uhat y j) =
      fun y ↦ Complex.exp (Complex.I * β * (y 0 : ℂ)) * Uhat (y 1, y 2) j := by
  ext y; rw [waveguideModeField_apply, Pi.smul_apply, smul_eq_mul]

private lemma partialDerivC_modeScalar (β : ℂ) {f : (ℝ × ℝ) → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f (x 1, x 2)) (i : Fin 3) :
    partialDerivC i (fun y ↦ Complex.exp (Complex.I * β * (y 0 : ℂ)) * f (y 1, y 2)) x =
      match i with
      | 0 => Complex.I * β * (Complex.exp (Complex.I * β * (x 0 : ℂ)) * f (x 1, x 2))
      | 1 => Complex.exp (Complex.I * β * (x 0 : ℂ)) * partialY f (x 1, x 2)
      | 2 => Complex.exp (Complex.I * β * (x 0 : ℂ)) * partialZ f (x 1, x 2) := by
  have h0 : transProj (stdBasisR 0) = 0 := by ext <;> simp [transProj, stdBasisR_apply]
  rw [show (fun y ↦ Complex.exp (Complex.I * β * (y 0 : ℂ)) * f (y 1, y 2)) =
      fun y ↦ modePhase β y * f (y 1, y 2) from rfl,
    partialDerivC_smul_field (hasFDerivAt_modePhase β x).differentiableAt (diffAt_trans hf),
    partialDerivC_apply, (hasFDerivAt_modePhase β x).fderiv,
    partialDerivC_apply, fderiv_trans hf, ContinuousLinearMap.comp_apply]
  match i with
  | 0 => simp [stdBasisR_apply, h0, modePhase]; ring
  | 1 => simp [stdBasisR_apply, transProj, modePhase]
  | 2 => simp [stdBasisR_apply, transProj, modePhase]

/-- Differentiability of $x \mapsto e^{i\beta x_0} \widehat{U}(x_1, x_2)$ from
differentiability of $\widehat{U}$ at $(x_1, x_2)$. -/
theorem differentiableAt_waveguideModeField (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ Uhat (x 1, x 2)) :
    DifferentiableAt ℝ (waveguideModeField β Uhat) x := by
  rw [show waveguideModeField β Uhat = fun y ↦ modePhase β y • Uhat (y 1, y 2)
    from funext fun y ↦ waveguideModeField_apply β Uhat y]
  exact (hasFDerivAt_modePhase β x).differentiableAt.smul (diffAt_trans hU)

/-- Axial partial derivative $\partial_0 (e^{i\beta x_0} \widehat{U}_j) =
i\beta e^{i\beta x_0} \widehat{U}_j$. -/
theorem partialDerivC_waveguideModeField_zero (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ Uhat (x 1, x 2)) (j : Fin 3) :
    partialDerivC 0 (fun y ↦ waveguideModeField β Uhat y j) x =
      Complex.I * β * waveguideModeField β Uhat x j := by
  rw [waveguideModeField_comp_eq, partialDerivC_modeScalar β (diffAt_comp hU j) 0,
    waveguideModeField_apply, Pi.smul_apply, smul_eq_mul]

/-- First transverse partial derivative $\partial_1 (e^{i\beta x_0} \widehat{U}_j) =
e^{i\beta x_0} \partial_y \widehat{U}_j$. -/
theorem partialDerivC_waveguideModeField_one (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ Uhat (x 1, x 2)) (j : Fin 3) :
    partialDerivC 1 (fun y ↦ waveguideModeField β Uhat y j) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) * partialY (fun p ↦ Uhat p j) (x 1, x 2) := by
  rw [waveguideModeField_comp_eq, partialDerivC_modeScalar β (diffAt_comp hU j) 1]

/-- Second transverse partial derivative $\partial_2 (e^{i\beta x_0} \widehat{U}_j) =
e^{i\beta x_0} \partial_z \widehat{U}_j$. -/
theorem partialDerivC_waveguideModeField_two (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ Uhat (x 1, x 2)) (j : Fin 3) :
    partialDerivC 2 (fun y ↦ waveguideModeField β Uhat y j) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) * partialZ (fun p ↦ Uhat p j) (x 1, x 2) := by
  rw [waveguideModeField_comp_eq, partialDerivC_modeScalar β (diffAt_comp hU j) 2]

/-- Curl of a separable waveguide mode field:
$\nabla \times (e^{i\beta x_0} \widehat{U}) = e^{i\beta x_0}
(\partial_y \widehat{U}_z - \partial_z \widehat{U}_y,
\partial_z \widehat{U}_x - i\beta \widehat{U}_z,
i\beta \widehat{U}_y - \partial_y \widehat{U}_x)^t$. -/
theorem curl3DC_waveguideModeField (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ Uhat (x 1, x 2)) :
    curl3DC (waveguideModeField β Uhat) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) •
        ![partialY (fun p ↦ Uhat p 2) (x 1, x 2) - partialZ (fun p ↦ Uhat p 1) (x 1, x 2),
          partialZ (fun p ↦ Uhat p 0) (x 1, x 2) - Complex.I * β * Uhat (x 1, x 2) 2,
          Complex.I * β * Uhat (x 1, x 2) 1 - partialY (fun p ↦ Uhat p 0) (x 1, x 2)] := by
  ext i; match i with
  | 0 => rw [curl3DC_apply_zero, partialDerivC_waveguideModeField_one β hU 2,
      partialDerivC_waveguideModeField_two β hU 1]; simp; ring
  | 1 => rw [curl3DC_apply_one, partialDerivC_waveguideModeField_two β hU 0,
      partialDerivC_waveguideModeField_zero β hU 2, waveguideModeField_apply,
      Pi.smul_apply, smul_eq_mul]; simp; ring
  | 2 => rw [curl3DC_apply_two, partialDerivC_waveguideModeField_zero β hU 1,
      partialDerivC_waveguideModeField_one β hU 0, waveguideModeField_apply,
      Pi.smul_apply, smul_eq_mul]; simp; ring

/-- Divergence of a separable waveguide mode field:
$\nabla \cdot (e^{i\beta x_0} \widehat{U}) =
e^{i\beta x_0}(i\beta \widehat{U}_x + \partial_y \widehat{U}_y + \partial_z \widehat{U}_z)$. -/
theorem div3DC_waveguideModeField (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : DifferentiableAt ℝ Uhat (x 1, x 2)) :
    div3DC (waveguideModeField β Uhat) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) *
        (Complex.I * β * Uhat (x 1, x 2) 0 +
          partialY (fun p ↦ Uhat p 1) (x 1, x 2) +
          partialZ (fun p ↦ Uhat p 2) (x 1, x 2)) := by
  rw [div3DC_apply, Fin.sum_univ_three, partialDerivC_waveguideModeField_zero β hU 0,
    partialDerivC_waveguideModeField_one β hU 1, partialDerivC_waveguideModeField_two β hU 2,
    waveguideModeField_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma contDiffAt_vecLaplacian_trans {Uhat : (ℝ × ℝ) → Vec3C} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 Uhat p) : ∀ᶠ q in nhds p, DifferentiableAt ℝ Uhat q := by
  rcases hU.contDiffOn' (m := 2) le_rfl (by simp) with ⟨u, hu_open, hpu, hfu⟩
  rw [Set.insert_eq_of_mem (Set.mem_univ p), Set.univ_inter] at hfu
  filter_upwards [hu_open.mem_nhds hpu] with q hq
  exact (hfu.differentiableOn (by norm_num)).differentiableAt (hu_open.mem_nhds hq)

/-- Componentwise vector Laplacian of a $C^2$ waveguide mode field:
$\Delta (e^{i\beta x_0} \widehat{U})_j =
e^{i\beta x_0} (\Delta_{(y,z)} \widehat{U}_j - \beta^2 \widehat{U}_j)$. -/
theorem vecLaplacian3DC_waveguideModeField (β : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : ContDiffAt ℝ 2 Uhat (x 1, x 2)) (j : Fin 3) :
    vecLaplacian3DC (waveguideModeField β Uhat) x j =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) *
        (laplacian2D (fun p ↦ Uhat p j) (x 1, x 2) - β ^ 2 * Uhat (x 1, x 2) j) := by
  have hnx : ∀ᶠ y in nhds x, DifferentiableAt ℝ Uhat (y 1, y 2) :=
    transProj.continuous.continuousAt.eventually (contDiffAt_vecLaplacian_trans hU)
  have hUj := contDiffAt_vec3C_comp hU j
  have h0 : partialDerivC 0 (partialDerivC 0 (fun y ↦ waveguideModeField β Uhat y j)) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) * (-(β ^ 2 * Uhat (x 1, x 2) j)) := by
    have heq : partialDerivC 0 (fun y ↦ waveguideModeField β Uhat y j) =ᶠ[nhds x]
        fun y ↦ Complex.exp (Complex.I * β * (y 0 : ℂ)) *
          (Complex.I * β * Uhat (y 1, y 2) j) := by
      filter_upwards [hnx] with y hy
      rw [partialDerivC_waveguideModeField_zero β hy j, waveguideModeField_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [partialDerivC_congr_nhds heq, partialDerivC_modeScalar β
      ((diffAt_comp (hU.differentiableAt (by norm_num)) j).const_mul _) 0]
    dsimp; ring_nf; rw [Complex.I_sq]; ring
  have h1 : partialDerivC 1 (partialDerivC 1 (fun y ↦ waveguideModeField β Uhat y j)) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) *
        partialY (partialY (fun p ↦ Uhat p j)) (x 1, x 2) := by
    rw [partialDerivC_congr_nhds (hnx.mono fun y hy ↦ partialDerivC_waveguideModeField_one β hy j),
      partialDerivC_modeScalar β (differentiableAt_partialY hUj) 1]
  have h2 : partialDerivC 2 (partialDerivC 2 (fun y ↦ waveguideModeField β Uhat y j)) x =
      Complex.exp (Complex.I * β * (x 0 : ℂ)) *
        partialZ (partialZ (fun p ↦ Uhat p j)) (x 1, x 2) := by
    rw [partialDerivC_congr_nhds (hnx.mono fun y hy ↦ partialDerivC_waveguideModeField_two β hy j),
      partialDerivC_modeScalar β (differentiableAt_partialZ hUj) 2]
  rw [vecLaplacian3DC_apply, Fin.sum_univ_three, h0, h1, h2, laplacian2D_apply]; ring

/-- Reduction of the 3D Helmholtz equation for a mode field component to the 2D cross-sectional
Helmholtz equation with effective eigenvalue $k^2 - \beta^2$. -/
theorem mode_helmholtz_coord_iff (β k : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : ContDiffAt ℝ 2 Uhat (x 1, x 2)) (j : Fin 3) :
    -vecLaplacian3DC (waveguideModeField β Uhat) x j -
        k ^ 2 * waveguideModeField β Uhat x j = 0 ↔
      -laplacian2D (fun p ↦ Uhat p j) (x 1, x 2) - (k ^ 2 - β ^ 2) * Uhat (x 1, x 2) j = 0 := by
  have hfac :
      -vecLaplacian3DC (waveguideModeField β Uhat) x j - k ^ 2 * waveguideModeField β Uhat x j =
        Complex.exp (Complex.I * β * (x 0 : ℂ)) *
          (-laplacian2D (fun p ↦ Uhat p j) (x 1, x 2) - (k ^ 2 - β ^ 2) * Uhat (x 1, x 2) j) := by
    rw [vecLaplacian3DC_waveguideModeField β hU j, waveguideModeField_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [hfac, mul_eq_zero]; exact ⟨fun h ↦ h.resolve_left (Complex.exp_ne_zero _), Or.inr⟩

/-- Reduction of the axial Helmholtz equation $-\Delta E_x - k^2 E_x = 0$ for a mode field to
$-\Delta_{(y,z)} \widehat{E}_x - (k^2 - \beta^2)\widehat{E}_x = 0$. -/
theorem mode_helmholtz_x_iff (β k : ℂ) {Uhat : (ℝ × ℝ) → Vec3C} {x : Vec3R}
    (hU : ContDiffAt ℝ 2 Uhat (x 1, x 2)) :
    -vecLaplacian3DC (waveguideModeField β Uhat) x 0 -
        k ^ 2 * waveguideModeField β Uhat x 0 = 0 ↔
      -laplacian2D (fun p ↦ Uhat p 0) (x 1, x 2) - (k ^ 2 - β ^ 2) * Uhat (x 1, x 2) 0 = 0 :=
  mode_helmholtz_coord_iff β k hU 0

private lemma contDiffOn_waveguideModeField {S : Set (ℝ × ℝ)} (β : ℂ)
    {Uhat : (ℝ × ℝ) → Vec3C} (hU : ContDiffOn ℝ 2 Uhat S) :
    ContDiffOn ℝ 2 (waveguideModeField β Uhat) (waveguideDomain S) := by
  let L : Vec3R →L[ℝ] ℂ :=
    (((Complex.I * β) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0))
  have hph : ContDiff ℝ 2 (modePhase β) := by
    rw [show modePhase β = fun y ↦ Complex.exp (L y) by ext y; simp [modePhase, L, mul_assoc]]
    exact Complex.contDiff_exp.comp L.contDiff
  rw [show waveguideModeField β Uhat = fun y ↦ modePhase β y • Uhat (transProj y)
    from funext fun y ↦ waveguideModeField_apply β Uhat y]
  exact hph.contDiffOn.smul
    (hU.comp transProj.contDiff.contDiffOn fun y hy ↦ (mem_waveguideDomain_iff).mp hy)

/-- Openness of the infinite waveguide domain $\mathbb{R} \times S$ whenever $S \subseteq
\mathbb{R}^2$ is open. -/
theorem isOpen_waveguideDomain {S : Set (ℝ × ℝ)} (hS : IsOpen S) :
    IsOpen (waveguideDomain S) := by
  rw [waveguideDomain_def]; exact hS.preimage ((continuous_apply 1).prodMk (continuous_apply 2))

/-- Derivation of the axial Dirichlet problem for $\widehat{E}_x$ from the first-order Maxwell
system and PEC boundary conditions on the waveguide. -/
theorem pb_ex_modes_of_maxwell {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ε₀ μ₀ k β : ℂ} {ω : ℝ} {Ehat Hhat : (ℝ × ℝ) → Vec3C} {ν : (ℝ × ℝ) → ℝ × ℝ}
    (hE : ContDiffOn ℝ 2 Ehat S) (hH : ContDiffOn ℝ 2 Hhat S)
    (hωε : (ω : ℂ) * ε₀ ≠ 0) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hMax : SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1)
      (fun _ ↦ μ₀ • 1) 0 ω (waveguideModeField β Ehat) (waveguideModeField β Hhat))
    (hν : ∀ p ∈ frontier S, (ν p).1 ≠ 0 ∨ (ν p).2 ≠ 0)
    (hpec : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField β Ehat x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1
        (ν (x 1, x 2)).2) = 0) :
    (∀ p ∈ S,
        -laplacian2D (fun q ↦ Ehat q 0) p - (k ^ 2 - β ^ 2) * Ehat p 0 = 0) ∧
      (∀ p ∈ frontier S, Ehat p 0 = 0) := by
  have hHelm := vecLaplacian3DC_add_sq_mul_eq_zero (isOpen_waveguideDomain hS)
    (contDiffOn_waveguideModeField β hE) (contDiffOn_waveguideModeField β hH) hωε hk hMax
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · let x := mkVec3R 0 p.1 p.2
    have hEq := congr_fun (hHelm x (by simpa [x, mem_waveguideDomain_iff] using hp)) 0
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEq
    simpa [x] using
      (mode_helmholtz_x_iff β k (by simpa [x] using hE.contDiffAt (hS.mem_nhds hp))).mp hEq
  · let x := mkVec3R 0 p.1 p.2
    have hnz : (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) 1 ≠ 0 ∨
        (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) 2 ≠ 0 := by simpa [x] using hν p hp
    simpa [x, waveguideModeField_apply] using
      ((pec_boundary_iff (by simp) hnz).mp (hpec x (by simpa [x] using hp))).2

/-- Full equivalence between first-order Maxwell equations for separable waveguide modes and the
6-equation transverse recovery system with admittance $c = -(i\omega\varepsilon_0 - \sigma_0)$
and impedance $d = i\omega\mu_0$. -/
theorem firstOrderMaxwell_waveguideMode_iff_systRecov {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ε₀ μ₀ σ₀ β : ℂ} {ω : ℝ} {Ehat Hhat : (ℝ × ℝ) → Vec3C}
    (hE : DifferentiableOn ℝ Ehat S) (hH : DifferentiableOn ℝ Hhat S) :
    SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1) (fun _ ↦ μ₀ • 1)
        (fun y ↦ σ₀ • waveguideModeField β Ehat y) ω
        (waveguideModeField β Ehat) (waveguideModeField β Hhat) ↔
      ∀ p ∈ S,
        (partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p =
            (Complex.I * (ω : ℂ) * μ₀) * Hhat p 0 ∧
          -Complex.I * β * Ehat p 2 + partialZ (fun q ↦ Ehat q 0) p =
            (Complex.I * (ω : ℂ) * μ₀) * Hhat p 1 ∧
          Complex.I * β * Ehat p 1 - partialY (fun q ↦ Ehat q 0) p =
            (Complex.I * (ω : ℂ) * μ₀) * Hhat p 2) ∧
        (partialY (fun q ↦ Hhat q 2) p - partialZ (fun q ↦ Hhat q 1) p =
            -(Complex.I * (ω : ℂ) * ε₀ - σ₀) * Ehat p 0 ∧
          -Complex.I * β * Hhat p 2 + partialZ (fun q ↦ Hhat q 0) p =
            -(Complex.I * (ω : ℂ) * ε₀ - σ₀) * Ehat p 1 ∧
          Complex.I * β * Hhat p 1 - partialY (fun q ↦ Hhat q 0) p =
            -(Complex.I * (ω : ℂ) * ε₀ - σ₀) * Ehat p 2) := by
  rw [satisfiesComplexMaxwellEquations_iff]; constructor
  · intro hMax p hp; let x := mkVec3R 0 p.1 p.2
    rcases hMax x (by simpa [x, mem_waveguideDomain_iff] using hp) with ⟨h1, h2⟩
    rw [curl3DC_waveguideModeField β (by simpa [x] using hE.differentiableAt (hS.mem_nhds hp)),
      Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    rw [curl3DC_waveguideModeField β (by simpa [x] using hH.differentiableAt (hS.mem_nhds hp)),
      Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    simp_rw [waveguideModeField_apply, smul_smul] at h1 h2; rw [← add_smul] at h2
    have h1' : ![partialY (fun q ↦ Ehat q 2) p - partialZ (fun q ↦ Ehat q 1) p,
        partialZ (fun q ↦ Ehat q 0) p - Complex.I * β * Ehat p 2,
        Complex.I * β * Ehat p 1 - partialY (fun q ↦ Ehat q 0) p] =
        (Complex.I * (ω : ℂ) * μ₀) • Hhat p := by simpa [x, mul_assoc] using h1
    have h2' : ![partialY (fun q ↦ Hhat q 2) p - partialZ (fun q ↦ Hhat q 1) p,
        partialZ (fun q ↦ Hhat q 0) p - Complex.I * β * Hhat p 2,
        Complex.I * β * Hhat p 1 - partialY (fun q ↦ Hhat q 0) p] =
        (-Complex.I * (ω : ℂ) * ε₀ + σ₀) • Ehat p := by
      rw [← mul_assoc] at h2; simpa [x, mul_assoc] using h2
    have e0 := congr_fun h1' 0; have e1 := congr_fun h1' 1; have e2 := congr_fun h1' 2
    have m0 := congr_fun h2' 0; have m1 := congr_fun h2' 1; have m2 := congr_fun h2' 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] at e0 e1 e2 m0 m1 m2
    exact ⟨⟨e0, by linear_combination e1, e2⟩,
      ⟨by linear_combination m0, by linear_combination m1, by linear_combination m2⟩⟩
  · intro hSys x hx; have hp : (x 1, x 2) ∈ S := mem_waveguideDomain_iff.mp hx
    rcases hSys (x 1, x 2) hp with ⟨⟨e0, e1, e2⟩, ⟨m0, m1, m2⟩⟩
    rw [curl3DC_waveguideModeField β (hE.differentiableAt (hS.mem_nhds hp)),
      curl3DC_waveguideModeField β (hH.differentiableAt (hS.mem_nhds hp)),
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp_rw [waveguideModeField_apply, smul_smul]; rw [← add_smul]
    let e := Complex.exp (Complex.I * β * (x 0 : ℂ)); constructor <;>
      · ext i; simp only [Pi.smul_apply, smul_eq_mul]; match i with
        | 0 => dsimp; first | linear_combination e * e0 | linear_combination e * m0
        | 1 => dsimp; first | linear_combination e * e1 | linear_combination e * m1
        | 2 => dsimp; first | linear_combination e * e2 | linear_combination e * m2

/-- Derivation of the axial Neumann problem for $\widehat{H}_x$ from first-order Maxwell
equations on $S$, $C^1$ regularity up to $\overline{S}$, PEC boundary condition on $\partial S$,
and vanishing tangential derivative of $\widehat{E}_x$ along $\partial S$ (automatically satisfied
when $\widehat{E}_x = 0$ on $\partial S$). Normal magnetic vanishing $\mathbf{n} \cdot
\widehat{\mathbf{H}} = 0$ and $\partial_{\mathbf{n}} \widehat{H}_x = 0$ on $\partial S$ are
derived from Faraday's and Ampère's laws by boundary continuity. -/
theorem pb_hx_modes_of_maxwell {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ε₀ μ₀ k β : ℂ} {ω : ℝ} {Ehat Hhat : (ℝ × ℝ) → Vec3C} {ν : (ℝ × ℝ) → ℝ × ℝ}
    (hE : ContDiffOn ℝ 2 Ehat S) (hH : ContDiffOn ℝ 2 Hhat S)
    (hEdiff : ∀ p ∈ closure S, DifferentiableAt ℝ Ehat p)
    (hEcont : ContinuousOn (fderiv ℝ Ehat) (closure S))
    (hHdiff : ∀ p ∈ closure S, DifferentiableAt ℝ Hhat p)
    (hHcont : ContinuousOn (fderiv ℝ Hhat) (closure S))
    (hωμ : (ω : ℂ) * μ₀ ≠ 0) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hMax : SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ ε₀ • 1)
      (fun _ ↦ μ₀ • 1) 0 ω (waveguideModeField β Ehat) (waveguideModeField β Hhat))
    (hν : ∀ p ∈ frontier S, (ν p).1 ≠ 0 ∨ (ν p).2 ≠ 0)
    (hpec : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField β Ehat x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1
        (ν (x 1, x 2)).2) = 0)
    (htan_Ex : ∀ p ∈ frontier S,
      (ν p).2 • partialY (fun q ↦ Ehat q 0) p -
        (ν p).1 • partialZ (fun q ↦ Ehat q 0) p = 0) :
    (∀ p ∈ S,
        -laplacian2D (fun q ↦ Hhat q 0) p - (k ^ 2 - β ^ 2) * Hhat p 0 = 0) ∧
      (∀ p ∈ frontier S,
        (ν p).1 • partialY (fun q ↦ Hhat q 0) p +
          (ν p).2 • partialZ (fun q ↦ Hhat q 0) p = 0) := by
  have hDual : SatisfiesComplexMaxwellEquations (waveguideDomain S) (fun _ ↦ (-μ₀) • 1)
      (fun _ ↦ (-ε₀) • 1) 0 ω (waveguideModeField β Hhat) (waveguideModeField β Ehat) := by
    rw [satisfiesComplexMaxwellEquations_iff]; intro x hx
    rcases satisfiesComplexMaxwellEquations_iff.mp hMax x hx with ⟨h1, h2⟩
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, Pi.zero_apply,
      add_zero] at h1 h2 ⊢
    exact ⟨by rw [h2]; ring_nf, by rw [h1]; ring_nf⟩
  have hHelm := vecLaplacian3DC_add_sq_mul_eq_zero (isOpen_waveguideDomain hS)
    (contDiffOn_waveguideModeField β hH) (contDiffOn_waveguideModeField β hE)
    (by rw [mul_neg, neg_ne_zero]; exact hωμ) (by rw [hk]; ring) hDual
  have hSys := (firstOrderMaxwell_waveguideMode_iff_systRecov hS (σ₀ := 0)
    (fun q hq ↦ (hEdiff q (subset_closure hq)).differentiableWithinAt)
    (fun q hq ↦ (hHdiff q (subset_closure hq)).differentiableWithinAt)).mp
    (by convert hMax using 1; ext y; simp)
  have hContVec : ∀ (u : (ℝ × ℝ) → Vec3C),
      (∀ q ∈ closure S, DifferentiableAt ℝ u q) →
      ∀ j : Fin 3, ContinuousOn (fun q ↦ u q j) (closure S) :=
    fun u hu j ↦ (continuous_apply j).comp_continuousOn fun q hq ↦
      (hu q hq).continuousAt.continuousWithinAt
  have hContDir : ∀ (u : (ℝ × ℝ) → Vec3C),
      (∀ q ∈ closure S, DifferentiableAt ℝ u q) →
      ContinuousOn (fderiv ℝ u) (closure S) →
      ∀ (v : ℝ × ℝ) (j : Fin 3),
        ContinuousOn (fun q ↦ fderiv ℝ (fun r ↦ u r j) q v) (closure S) := by
    intro u hu huc v j
    have hbase : ContinuousOn (fun q ↦ (fderiv ℝ u q v) j) (closure S) :=
      ((continuous_apply j).comp
        (ContinuousLinearMap.apply ℝ Vec3C v).continuous).comp_continuousOn huc
    refine hbase.congr fun q hq ↦ ?_
    have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp
      q (hu q hq).hasFDerivAt).fderiv
    exact congr_arg (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L v) hfd
  have hContY : ∀ (u : (ℝ × ℝ) → Vec3C),
      (∀ q ∈ closure S, DifferentiableAt ℝ u q) →
      ContinuousOn (fderiv ℝ u) (closure S) →
      ∀ j : Fin 3, ContinuousOn (fun q ↦ partialY (fun r ↦ u r j) q) (closure S) :=
    fun u hu huc j ↦ by simpa only [partialY_def] using hContDir u hu huc (1, 0) j
  have hContZ : ∀ (u : (ℝ × ℝ) → Vec3C),
      (∀ q ∈ closure S, DifferentiableAt ℝ u q) →
      ContinuousOn (fderiv ℝ u) (closure S) →
      ∀ j : Fin 3, ContinuousOn (fun q ↦ partialZ (fun r ↦ u r j) q) (closure S) :=
    fun u hu huc j ↦ by simpa only [partialZ_def] using hContDir u hu huc (0, 1) j
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · let x := mkVec3R 0 p.1 p.2
    have hEq := congr_fun (hHelm x (by simpa [x, mem_waveguideDomain_iff] using hp)) 0
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEq
    simpa [x] using
      (mode_helmholtz_x_iff β k (by simpa [x] using hH.contDiffAt (hS.mem_nhds hp))).mp hEq
  · have hp_cl : p ∈ closure S := frontier_subset_closure hp
    have hne : (nhdsWithin p S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp_cl
    have ext_eq : ∀ {f g : (ℝ × ℝ) → ℂ},
        ContinuousOn f (closure S) → ContinuousOn g (closure S) →
        (∀ q ∈ S, f q = g q) → f p = g p := by
      intro f g hf hg hfg
      have hf' : Filter.Tendsto f (nhdsWithin p S) (nhds (f p)) :=
        (hf p hp_cl).mono_left (nhdsWithin_mono p subset_closure)
      have hg' : Filter.Tendsto g (nhdsWithin p S) (nhds (g p)) :=
        (hg p hp_cl).mono_left (nhdsWithin_mono p subset_closure)
      exact tendsto_nhds_unique
        (hf'.congr' (Filter.Eventually.mono eventually_mem_nhdsWithin hfg)) hg'
    have he2 : -Complex.I * β * Ehat p 2 + partialZ (fun q ↦ Ehat q 0) p =
        (Complex.I * (ω : ℂ) * μ₀) * Hhat p 1 :=
      ext_eq
        ((continuousOn_const.mul (hContVec Ehat hEdiff 2)).add (hContZ Ehat hEdiff hEcont 0))
        (continuousOn_const.mul (hContVec Hhat hHdiff 1))
        fun q hq ↦ (hSys q hq).1.2.1
    have he3 : Complex.I * β * Ehat p 1 - partialY (fun q ↦ Ehat q 0) p =
        (Complex.I * (ω : ℂ) * μ₀) * Hhat p 2 :=
      ext_eq
        ((continuousOn_const.mul (hContVec Ehat hEdiff 1)).sub (hContY Ehat hEdiff hEcont 0))
        (continuousOn_const.mul (hContVec Hhat hHdiff 2))
        fun q hq ↦ (hSys q hq).1.2.2
    have he5 : -Complex.I * β * Hhat p 2 + partialZ (fun q ↦ Hhat q 0) p =
        -(Complex.I * (ω : ℂ) * ε₀) * Ehat p 1 :=
      ext_eq
        ((continuousOn_const.mul (hContVec Hhat hHdiff 2)).add (hContZ Hhat hHdiff hHcont 0))
        (continuousOn_const.mul (hContVec Ehat hEdiff 1))
        fun q hq ↦ by simpa using (hSys q hq).2.2.1
    have he6 : Complex.I * β * Hhat p 1 - partialY (fun q ↦ Hhat q 0) p =
        -(Complex.I * (ω : ℂ) * ε₀) * Ehat p 2 :=
      ext_eq
        ((continuousOn_const.mul (hContVec Hhat hHdiff 1)).sub (hContY Hhat hHdiff hHcont 0))
        (continuousOn_const.mul (hContVec Ehat hEdiff 2))
        fun q hq ↦ by simpa using (hSys q hq).2.2.2
    let x := mkVec3R 0 p.1 p.2
    have hnz : (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) 1 ≠ 0 ∨
        (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) 2 ≠ 0 := by simpa [x] using hν p hp
    have hEc : Ehat p 1 * ((ν p).2 : ℂ) - Ehat p 2 * ((ν p).1 : ℂ) = 0 := by
      simpa [x, waveguideModeField_apply] using
        ((pec_boundary_iff (by simp) hnz).mp (hpec x (by simpa [x] using hp))).1
    have htan := htan_Ex p hp
    simp only [Complex.real_smul] at htan
    have hHn_mul : (Complex.I * (ω : ℂ) * μ₀) *
        (((ν p).1 : ℂ) * Hhat p 1 + ((ν p).2 : ℂ) * Hhat p 2) = 0 := by
      linear_combination -((ν p).1 : ℂ) * he2 - ((ν p).2 : ℂ) * he3 +
        (Complex.I * β) * hEc - htan
    have hωμ_c : Complex.I * (ω : ℂ) * μ₀ ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero Complex.I_ne_zero hωμ
    have hHn : ((ν p).1 : ℂ) * Hhat p 1 + ((ν p).2 : ℂ) * Hhat p 2 = 0 :=
      (mul_eq_zero.mp hHn_mul).resolve_left hωμ_c
    simp only [Complex.real_smul]
    linear_combination -((ν p).1 : ℂ) * he6 + ((ν p).2 : ℂ) * he5 -
      (Complex.I * (ω : ℂ) * ε₀) * hEc + (Complex.I * β) * hHn

/-- Equivalence of the last four equations of the transverse recovery system with the
$4 \times 4$ matrix system `recoveryMatrix4 c d β`. -/
theorem systRecov_iff_recoveryMatrix4 (c d β : ℂ) (Ehat Hhat : (ℝ × ℝ) → Vec3C) (p : ℝ × ℝ) :
    ((-Complex.I * β * Ehat p 2 + partialZ (fun q ↦ Ehat q 0) p = d * Hhat p 1 ∧
        Complex.I * β * Ehat p 1 - partialY (fun q ↦ Ehat q 0) p = d * Hhat p 2) ∧
      (-Complex.I * β * Hhat p 2 + partialZ (fun q ↦ Hhat q 0) p = c * Ehat p 1 ∧
        Complex.I * β * Hhat p 1 - partialY (fun q ↦ Hhat q 0) p = c * Ehat p 2)) ↔
      recoveryMatrix4 c d β *ᵥ ![Ehat p 1, Ehat p 2, Hhat p 1, Hhat p 2] =
        ![partialZ (fun q ↦ Hhat q 0) p, -partialY (fun q ↦ Hhat q 0) p,
          partialZ (fun q ↦ Ehat q 0) p, -partialY (fun q ↦ Ehat q 0) p] := by
  constructor
  · rintro ⟨⟨e1, e2⟩, ⟨m1, m2⟩⟩; ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, recoveryMatrix4_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, zero_mul, add_zero, zero_add] <;>
      first | linear_combination -m1 | linear_combination -m2 |
        linear_combination -e1 | linear_combination -e2
  · intro hM; have h0 := congr_fun hM 0; have h1 := congr_fun hM 1
    have h2 := congr_fun hM 2; have h3 := congr_fun hM 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, recoveryMatrix4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, zero_mul, add_zero, zero_add]
      at h0 h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      first | linear_combination -h0 | linear_combination -h1 |
        linear_combination -h2 | linear_combination -h3

/-- Determinant of the $4 \times 4$ transverse recovery matrix:
$\det(\mathrm{recoveryMatrix4}(c, d, \beta)) = (c d - \beta^2)^2$. -/
theorem det_recoveryMatrix4 (c d β : ℂ) :
    (recoveryMatrix4 c d β).det = (c * d - β ^ 2) ^ 2 := by
  have hs : ∀ i : Fin 4, ∀ j : Fin 3,
      i.succAbove j = ![ ![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2] ] i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, hs, recoveryMatrix4_apply]
  ring_nf; rw [Complex.I_sq, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; ring

/-- Non-singularity criterion for the transverse recovery matrix when $c d = k^2$:
$\det(\mathrm{recoveryMatrix4}(c, d, \beta)) \ne 0 \iff k^2 - \beta^2 \ne 0$. -/
theorem det_recoveryMatrix4_ne_zero_iff {c d β k : ℂ} (hcd : c * d = k ^ 2) :
    (recoveryMatrix4 c d β).det ≠ 0 ↔ k ^ 2 - β ^ 2 ≠ 0 := by
  rw [det_recoveryMatrix4, hcd, ne_eq, sq_eq_zero_iff]

/-- Unique recovery of the transverse field components $(\widehat{E}_y, \widehat{E}_z,
\widehat{H}_y, \widehat{H}_z)$ when $c d - \beta^2 \ne 0$. -/
theorem recoveryMatrix4_mulVec_unique {c d β : ℂ} (h : c * d - β ^ 2 ≠ 0)
    {v₁ v₂ rhs : Fin 4 → ℂ}
    (h₁ : recoveryMatrix4 c d β *ᵥ v₁ = rhs) (h₂ : recoveryMatrix4 c d β *ᵥ v₂ = rhs) :
    v₁ = v₂ := by
  have hd : recoveryMatrix4 c d β *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, h₁, h₂, sub_self]
  have r0 := congr_fun hd 0; have r1 := congr_fun hd 1
  have r2 := congr_fun hd 2; have r3 := congr_fun hd 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, recoveryMatrix4_apply, Fin.isValue,
    Pi.sub_apply, zero_mul, add_zero, zero_add, Pi.zero_apply] at r0 r1 r2 r3
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hv0 : (c * d - β ^ 2) * (v₁ 0 - v₂ 0) = 0 := by
    linear_combination d * r0 - Complex.I * β * r3 - (β ^ 2 * (v₁ 0 - v₂ 0)) * hI
  have hv1 : (c * d - β ^ 2) * (v₁ 1 - v₂ 1) = 0 := by
    linear_combination d * r1 + Complex.I * β * r2 - (β ^ 2 * (v₁ 1 - v₂ 1)) * hI
  have hv2 : (c * d - β ^ 2) * (v₁ 2 - v₂ 2) = 0 := by
    linear_combination c * r2 - Complex.I * β * r1 - (β ^ 2 * (v₁ 2 - v₂ 2)) * hI
  have hv3 : (c * d - β ^ 2) * (v₁ 3 - v₂ 3) = 0 := by
    linear_combination c * r3 + Complex.I * β * r0 - (β ^ 2 * (v₁ 3 - v₂ 3)) * hI
  ext i; fin_cases i <;> exact sub_eq_zero.mp ((mul_eq_zero.mp (by assumption)).resolve_left h)

end ModeAnsatzCalculus

end Papers.arxiv_2502_15548
