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

public import Papers.arxiv_2502_15548.TransmissionConditions

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Per-Mode Schwarz Evolution for TE, TEM, and TM Waveguide Modes

Left-normal diagonalization (`n = (-1, 0, 0)^t`), non-vanishing cross-section traces for nonzero
Neumann and Dirichlet eigenfunctions, and reduction of the subdomain Schwarz PDE and interface
conditions (`IsSchwarzIterate`) to the unified $2 \times 2$ amplitude systems
(`\ref{prop:mode-ite}`, `\eqref{eq:iterT-generic}`, and exterior boundary convention
$M^{0,-1} = M^{N-1,N} = 0$) (`arXiv:2502.15548v3`, Section 3.2, `paper_SciComp.tex:753-873`).

## Main declarations

- **Left-normal algebra and non-vanishing traces**: `crossProduct_negEXNormal`,
  `triple_cross_negEXNormal_eq`, `nonvanishing_grad_of_laplacian_nz`,
  `teModeProfileE_trace_nonvanishing`, `tmModeProfileE_trace_nonvanishing`.
- **Modal pair fields, local problem, and determinant**: `modalPairField`,
  `differentiableOn_modalPairField`, `det_schwarzLocalMat`, `schwarzSubdomainCond`.
- **Per-mode Schwarz evolution**: `prop_TE_ite`, `prop_TE_ite_next_exists`,
  `isSchwarzIterate_te_of_recursion`, `prop_TEM_ite`, `prop_TEM_ite_next_exists`,
  `isSchwarzIterate_tem_of_recursion`, `prop_TM_ite`, `prop_TM_ite_next_exists`,
  `isSchwarzIterate_tm_of_recursion`, `prop_mode_ite`, `prop_mode_ite_next_exists`,
  `isSchwarzIterate_mode_of_recursion`.

## Source correspondence

Corresponds to `paper_SciComp.tex` (`arXiv:2502.15548v3`),
Section 3.2 (`paper_SciComp.tex:753-873`):
- `\ref{prop:mode-ite}` (`\eqref{eq:iterT-generic}`): unified modal statements `prop_mode_ite`,
  `prop_mode_ite_next_exists`, and `isSchwarzIterate_mode_of_recursion` for `T : ModalFamily`.
- Specialization to `TE`, `TEM`, and `TM` modes and the exterior boundary convention remark
  ($M^{1,0} = M^{N,N+1} = 0$, zero-indexed $M^{0,-1} = M^{N-1,N} = 0$): `prop_TE_ite`,
  `prop_TE_ite_next_exists`, `isSchwarzIterate_te_of_recursion`, `prop_TEM_ite`,
  `prop_TEM_ite_next_exists`, `isSchwarzIterate_tem_of_recursion`, `prop_TM_ite`,
  `prop_TM_ite_next_exists`, and `isSchwarzIterate_tm_of_recursion`.

## Statement notes

None for the per-mode $2 \times 2$ Schwarz amplitude systems formalized here; see
`Papers/arxiv_2502_15548/README.md` (`## Formalization Notes`) for downstream
parameter-dictionary and infinite-PML limit notes.
-/

public section

namespace Papers.arxiv_2502_15548

open Electromagnetism
open scoped Matrix

/-! ### 1. Left-Normal Cross-Product Identities and Non-Vanishing Mode Traces -/

section LeftNormalAndTraces

/-- Cross product with the left outward axial normal $-\mathbf{e}_x = (-1, 0, 0)^t$ reverses sign:
$U \times (-\mathbf{e}_x) = -(U \times \mathbf{e}_x)$. -/
theorem crossProduct_negEXNormal (U : Vec3C) :
    U ⨯₃ realToComplexVec negEXNormal = -(U ⨯₃ realToComplexVec eXNormal) := by
  ext i
  fin_cases i <;> simp [cross_apply, realToComplexVec_apply, negEXNormal_apply, eXNormal_apply]

/-- Double cross product invariance under sign flip of the axial normal:
$(U \times (-\mathbf{e}_x)) \times (-\mathbf{e}_x) =
(U \times \mathbf{e}_x) \times \mathbf{e}_x$. -/
theorem triple_cross_negEXNormal_eq (U : Vec3C) :
    (U ⨯₃ realToComplexVec negEXNormal) ⨯₃ realToComplexVec negEXNormal =
      (U ⨯₃ realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal := by
  ext i
  fin_cases i <;> simp [cross_apply, realToComplexVec_apply, negEXNormal_apply, eXNormal_apply]

/-- Any nontrivial $C^2$ eigenfunction satisfying $-\Delta_{(y,z)} \varphi = \lambda \varphi$ on
open $S$ with $\lambda \ne 0$ has a non-vanishing transverse gradient at some $p \in S$. -/
theorem nonvanishing_grad_of_laplacian_nz {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {φ : (ℝ × ℝ) → ℂ} {lam : ℂ} (hlam : lam ≠ 0) (hne : ∃ p ∈ S, φ p ≠ 0)
    (hlap : ∀ p ∈ S, -laplacian2D φ p = lam * φ p) :
    ∃ p ∈ S, partialY φ p ≠ 0 ∨ partialZ φ p ≠ 0 := by
  by_contra hall
  push Not at hall
  rcases hne with ⟨p₀, hp₀S, hp₀⟩
  have hy_nhds : partialY φ =ᶠ[nhds p₀] fun _ ↦ 0 := by
    filter_upwards [hS.mem_nhds hp₀S] with q hq
    exact (hall q hq).1
  have hz_nhds : partialZ φ =ᶠ[nhds p₀] fun _ ↦ 0 := by
    filter_upwards [hS.mem_nhds hp₀S] with q hq
    exact (hall q hq).2
  have hyy : partialY (partialY φ) p₀ = 0 := by
    have hfd : fderiv ℝ (partialY φ) p₀ = 0 :=
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) p₀).congr_of_eventuallyEq hy_nhds).fderiv
    rw [partialY_def, hfd, zero_apply]
  have hzz : partialZ (partialZ φ) p₀ = 0 := by
    have hfd : fderiv ℝ (partialZ φ) p₀ = 0 :=
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) p₀).congr_of_eventuallyEq hz_nhds).fderiv
    rw [partialZ_def, hfd, zero_apply]
  have hL := hlap p₀ hp₀S
  rw [laplacian2D_apply, hyy, hzz, add_zero, neg_zero] at hL
  exact hp₀ ((mul_eq_zero.mp hL.symm).resolve_left hlam)

/-- Non-vanishing of the axial tangential trace $\widehat{\mathbf{E}}^{\rm TE} \times
\mathbf{e}_x$ at some cross-section point $p \in S$ when $\lambda \ne 0$ and
$\omega \mu_0 \ne 0$. -/
theorem teModeProfileE_trace_nonvanishing {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ}
    {φ : (ℝ × ℝ) → ℂ} {lam ω μ₀ : ℂ} (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0)
    (hωμ : ω * μ₀ ≠ 0) :
    ∃ p ∈ S, teModeProfileE ω μ₀ lam φ p ⨯₃ realToComplexVec eXNormal ≠ 0 := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, _, _, _, _, hne, hlap, _⟩
  obtain ⟨p, hpS, hp⟩ := nonvanishing_grad_of_laplacian_nz hS hlam hne hlap
  have hfac : -(Complex.I * ω * μ₀ / lam) ≠ 0 := by
    intro h
    rw [neg_eq_zero, div_eq_zero_iff, mul_assoc] at h
    rcases h with h1 | hlam'
    · rcases mul_eq_zero.mp h1 with hI | hωμ'
      · exact Complex.I_ne_zero hI
      · exact hωμ hωμ'
    · exact hlam hlam'
  refine ⟨p, hpS, fun h0 ↦ ?_⟩
  rw [crossProduct_eXNormal, teModeProfileE_two, teModeProfileE_one] at h0
  rcases hp with hy | hz
  · have h1 := congr_fun h0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    exact hy ((mul_eq_zero.mp h1).resolve_left hfac)
  · have h2 := congr_fun h0 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
      neg_eq_zero] at h2
    exact hz ((mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mp hfac))

/-- Non-vanishing of the axial tangential trace $\widehat{\mathbf{E}}^{\rm TM,+} \times
\mathbf{e}_x$ at some cross-section point $p \in S$ when $\lambda \ne 0$ and $\beta \ne 0$. -/
theorem tmModeProfileE_trace_nonvanishing {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ}
    {lam β : ℂ} (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ : β ≠ 0) :
    ∃ p ∈ S, tmModeProfileE 1 β lam φ p ⨯₃ realToComplexVec eXNormal ≠ 0 := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, _, _, hne, hlap, _⟩
  obtain ⟨p, hpS, hp⟩ := nonvanishing_grad_of_laplacian_nz hS hlam hne hlap
  have hfac : Complex.I * β / lam ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hβ) hlam
  refine ⟨p, hpS, fun h0 ↦ ?_⟩
  rw [crossProduct_eXNormal, tmModeProfileE_two, tmModeProfileE_one] at h0
  rcases hp with hy | hz
  · have h2 := congr_fun h0 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h2
    have h2' : -(Complex.I * β / lam) * partialY φ p = 0 := by simpa [neg_mul] using h2
    exact hy ((mul_eq_zero.mp h2').resolve_left (neg_ne_zero.mpr hfac))
  · have h1 := congr_fun h0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    exact hz ((mul_eq_zero.mp h1).resolve_left hfac)

end LeftNormalAndTraces

/-! ### 2. Modal Pair Fields and Local Interface Matrix Identities -/

section ModalPairAndBoundary

/-- Superposition of left- and right-going waveguide modes with amplitude vector
`A = [A⁻, A⁺]`: `A 0 • waveguideModeField (-β) Uminus + A 1 • waveguideModeField β Uplus`. -/
noncomputable def modalPairField (β : ℂ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    (A : Fin 2 → ℂ) (x : Vec3R) : Vec3C :=
  A 0 • waveguideModeField (-β) Uminus x + A 1 • waveguideModeField β Uplus x

/-- Definitional unfolding of `modalPairField`. -/
theorem modalPairField_def (β : ℂ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    (A : Fin 2 → ℂ) (x : Vec3R) :
    modalPairField β Uplus Uminus A x =
      A 0 • waveguideModeField (-β) Uminus x + A 1 • waveguideModeField β Uplus x := by rfl

/-- Evaluation of `modalPairField`. -/
@[simp, grind =]
theorem modalPairField_apply (β : ℂ) (Uplus Uminus : (ℝ × ℝ) → Vec3C)
    (A : Fin 2 → ℂ) (x : Vec3R) :
    modalPairField β Uplus Uminus A x =
      A 0 • waveguideModeField (-β) Uminus x + A 1 • waveguideModeField β Uplus x := by rfl

/-- Differentiability of `modalPairField β Uplus Uminus A` on `waveguideDomain S`. -/
theorem differentiableOn_modalPairField {S : Set (ℝ × ℝ)} (hS : IsOpen S) (β : ℂ)
    {Uplus Uminus : (ℝ × ℝ) → Vec3C} (hUp : DifferentiableOn ℝ Uplus S)
    (hUm : DifferentiableOn ℝ Uminus S) (A : Fin 2 → ℂ) :
    DifferentiableOn ℝ (modalPairField β Uplus Uminus A) (waveguideDomain S) := by
  intro x hx
  have hp : (x 1, x 2) ∈ S := mem_waveguideDomain_iff.mp hx
  have hdM := (differentiableAt_waveguideModeField (-β)
    (hUm.differentiableAt (hS.mem_nhds hp))).const_smul (A 0)
  have hdP := (differentiableAt_waveguideModeField β
    (hUp.differentiableAt (hS.mem_nhds hp))).const_smul (A 1)
  exact (hdM.fun_add hdP).differentiableWithinAt

/-- Determinant of the subdomain local interface matrix `schwarzLocalMat` equals `schwarzDet`. -/
theorem det_schwarzLocalMat (D : SubdomainDecomp) (l : ℕ) (κ lam β : ℂ) :
    (schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l)).det =
      schwarzDet κ lam β D.L D.δ := by
  rw [Matrix.det_fin_two, schwarzLocalMat_apply, schwarzLocalMat_apply,
    schwarzLocalMat_apply, schwarzLocalMat_apply, schwarzDet_def]
  have e1 : -Complex.I * β * (D.leftEnd l : ℂ) + Complex.I * β * (D.rightEnd l : ℂ) =
      Complex.I * β * ((D.L + 2 * D.δ : ℝ) : ℂ) := by
    rw [← D.rightEnd_sub_leftEnd l]; push_cast; ring
  have e2 : Complex.I * β * (D.leftEnd l : ℂ) + -Complex.I * β * (D.rightEnd l : ℂ) =
      -Complex.I * β * ((D.L + 2 * D.δ : ℝ) : ℂ) := by
    rw [← D.rightEnd_sub_leftEnd l]; push_cast; ring
  calc
    (κ + lam) * Complex.exp (-Complex.I * β * ↑(D.leftEnd l)) *
        ((κ + lam) * Complex.exp (Complex.I * β * ↑(D.rightEnd l))) -
        (-κ + lam) * Complex.exp (Complex.I * β * ↑(D.leftEnd l)) *
          ((-κ + lam) * Complex.exp (-Complex.I * β * ↑(D.rightEnd l)))
        = (κ + lam) ^ 2 *
            (Complex.exp (-Complex.I * β * ↑(D.leftEnd l)) *
              Complex.exp (Complex.I * β * ↑(D.rightEnd l))) -
          (-κ + lam) ^ 2 *
            (Complex.exp (Complex.I * β * ↑(D.leftEnd l)) *
              Complex.exp (-Complex.I * β * ↑(D.rightEnd l))) := by ring
    _ = (κ + lam) ^ 2 *
          Complex.exp (-Complex.I * β * ↑(D.leftEnd l) + Complex.I * β * ↑(D.rightEnd l)) -
        (-κ + lam) ^ 2 *
          Complex.exp (Complex.I * β * ↑(D.leftEnd l) + -Complex.I * β * ↑(D.rightEnd l)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
    _ = _ := by rw [e1, e2]; push_cast; ring

private lemma schwarzLocalMat_mulVec_zero (κ lam β a b : ℂ) (A : Fin 2 → ℂ) :
    (schwarzLocalMat κ lam β a b *ᵥ A) 0 =
      (κ + lam) * Complex.exp (-Complex.I * β * a) * A 0 +
        (-κ + lam) * Complex.exp (Complex.I * β * a) * A 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, schwarzLocalMat_apply]

private lemma schwarzLocalMat_mulVec_one (κ lam β a b : ℂ) (A : Fin 2 → ℂ) :
    (schwarzLocalMat κ lam β a b *ᵥ A) 1 =
      (-κ + lam) * Complex.exp (-Complex.I * β * b) * A 0 +
        (κ + lam) * Complex.exp (Complex.I * β * b) * A 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, schwarzLocalMat_apply]

private lemma schwarzLeftMat_mulVec_zero (κ lam β a : ℂ) (A : Fin 2 → ℂ) :
    (schwarzLeftMat κ lam β a *ᵥ A) 0 =
      (κ + lam) * Complex.exp (-Complex.I * β * a) * A 0 +
        (-κ + lam) * Complex.exp (Complex.I * β * a) * A 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, schwarzLeftMat_apply]

private lemma schwarzLeftMat_mulVec_one (κ lam β a : ℂ) (A : Fin 2 → ℂ) :
    (schwarzLeftMat κ lam β a *ᵥ A) 1 = 0 := by
  simp [Matrix.mulVec, dotProduct, schwarzLeftMat_apply]

private lemma schwarzRightMat_mulVec_zero (κ lam β b : ℂ) (A : Fin 2 → ℂ) :
    (schwarzRightMat κ lam β b *ᵥ A) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct, schwarzRightMat_apply]

private lemma schwarzRightMat_mulVec_one (κ lam β b : ℂ) (A : Fin 2 → ℂ) :
    (schwarzRightMat κ lam β b *ᵥ A) 1 =
      (-κ + lam) * Complex.exp (-Complex.I * β * b) * A 0 +
        (κ + lam) * Complex.exp (Complex.I * β * b) * A 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, schwarzRightMat_apply]

private lemma maxwellSecondOrderOp_pair_zero {Ω : Set Vec3R} (hΩ : IsOpen Ω) (k c₀ c₁ : ℂ)
    {u₀ u₁ : Vec3R → Vec3C} (hu₀ : DifferentiableOn ℝ u₀ Ω) (hu₁ : DifferentiableOn ℝ u₁ Ω)
    (hcu₀ : DifferentiableOn ℝ (curl3DC u₀) Ω) (hcu₁ : DifferentiableOn ℝ (curl3DC u₁) Ω)
    (h2₀ : ∀ x ∈ Ω, maxwellSecondOrderOp k u₀ x = 0)
    (h2₁ : ∀ x ∈ Ω, maxwellSecondOrderOp k u₁ x = 0) :
    ∀ x ∈ Ω, maxwellSecondOrderOp k (fun y ↦ c₀ • u₀ y + c₁ • u₁ y) x = 0 := by
  intro x hx
  have hcurl : curl3DC (fun y ↦ c₀ • u₀ y + c₁ • u₁ y) =ᶠ[nhds x]
      fun y ↦ c₀ • curl3DC u₀ y + c₁ • curl3DC u₁ y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have hd0 := hu₀.differentiableAt (hΩ.mem_nhds hy)
    have hd1 := hu₁.differentiableAt (hΩ.mem_nhds hy)
    rw [curl3DC_add (u := fun z ↦ c₀ • u₀ z) (v := fun z ↦ c₁ • u₁ z)
        (hd0.const_smul c₀) (hd1.const_smul c₁),
      curl3DC_smul c₀ hd0, curl3DC_smul c₁ hd1]
  have hcc : curlCurl3DC (fun y ↦ c₀ • u₀ y + c₁ • u₁ y) x =
      c₀ • curlCurl3DC u₀ x + c₁ • curlCurl3DC u₁ x := by
    have hc0 := hcu₀.differentiableAt (hΩ.mem_nhds hx)
    have hc1 := hcu₁.differentiableAt (hΩ.mem_nhds hx)
    rw [curlCurl3DC_apply, curl3DC_congr_nhds hcurl,
      curl3DC_add (u := fun z ↦ c₀ • curl3DC u₀ z) (v := fun z ↦ c₁ • curl3DC u₁ z)
        (hc0.const_smul c₀) (hc1.const_smul c₁),
      curl3DC_smul c₀ hc0, curl3DC_smul c₁ hc1, ← curlCurl3DC_apply, ← curlCurl3DC_apply]
  have h0x := h2₀ x hx
  have h1x := h2₁ x hx
  rw [maxwellSecondOrderOp_apply] at h0x h1x ⊢
  rw [hcc]
  have hzero : c₀ • (curlCurl3DC u₀ x - (k ^ 2) • u₀ x) +
      c₁ • (curlCurl3DC u₁ x - (k ^ 2) • u₁ x) = 0 := by
    rw [h0x, h1x, smul_zero, smul_zero, add_zero]
  rw [← hzero]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma modalPair_pec {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ} (β : ℂ)
    {Uplus Uminus : (ℝ × ℝ) → Vec3C} (A : Fin 2 → ℂ)
    (hpP : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField β Uplus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hpM : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (-β) Uminus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) :
    ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      modalPairField β Uplus Uminus A x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0 := by
  intro x hx
  rw [modalPairField_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, hpM x hx, hpP x hx, smul_zero, smul_zero, add_zero]

private lemma modalPair_schwarzBoundaryOp_left {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {β κ lam : ℂ} {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    (hUp : DifferentiableOn ℝ Uplus S) (hUm : DifferentiableOn ℝ Uminus S)
    (htr : ∀ p, Uplus p ⨯₃ realToComplexVec eXNormal = Uminus p ⨯₃ realToComplexVec eXNormal)
    (hcurP : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField β Uplus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        κ • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hcurM : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-β) Uminus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-κ) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal))
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β Uplus y ⨯₃ realToComplexVec eXNormal) x =
        lam • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) Uminus y ⨯₃ realToComplexVec eXNormal) x =
        lam • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal))
    (A : Fin 2 → ℂ) (a b : ℝ) {x : Vec3R} (hx0 : x 0 = a) (hxS : (x 1, x 2) ∈ S) :
    schwarzBoundaryOp negEXNormal T (modalPairField β Uplus Uminus A) x =
      ((schwarzLocalMat κ lam β (a : ℂ) (b : ℂ) *ᵥ A) 0) •
        (Uplus (x 1, x 2) ⨯₃ realToComplexVec negEXNormal) := by
  have hxW : x ∈ waveguideDomain S := mem_waveguideDomain_iff.mpr hxS
  have hdM := differentiableAt_waveguideModeField (-β) (hUm.differentiableAt (hS.mem_nhds hxS))
  have hdP := differentiableAt_waveguideModeField β (hUp.differentiableAt (hS.mem_nhds hxS))
  have hcurl : curl3DC (modalPairField β Uplus Uminus A) x =
      A 0 • curl3DC (waveguideModeField (-β) Uminus) x +
        A 1 • curl3DC (waveguideModeField β Uplus) x := by
    rw [show modalPairField β Uplus Uminus A =
      fun y ↦ A 0 • waveguideModeField (-β) Uminus y + A 1 • waveguideModeField β Uplus y
      from funext (modalPairField_apply β Uplus Uminus A)]
    rw [curl3DC_add (u := fun y ↦ A 0 • waveguideModeField (-β) Uminus y)
        (v := fun y ↦ A 1 • waveguideModeField β Uplus y) (hdM.const_smul (A 0))
        (hdP.const_smul (A 1)),
      curl3DC_smul (A 0) hdM, curl3DC_smul (A 1) hdP]
  have hneg : ∀ v : Vec3C,
      v ⨯₃ realToComplexVec eXNormal = -(v ⨯₃ realToComplexVec negEXNormal) := fun v ↦ by
    rw [crossProduct_negEXNormal, neg_neg]
  have hdouble :
      (curl3DC (modalPairField β Uplus Uminus A) x ⨯₃ realToComplexVec negEXNormal) ⨯₃
          realToComplexVec negEXNormal =
        (A 0 * κ) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec negEXNormal) +
          (A 1 * (-κ)) • (waveguideModeField β Uplus x ⨯₃ realToComplexVec negEXNormal) := by
    rw [hcurl, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, triple_cross_negEXNormal_eq, triple_cross_negEXNormal_eq,
      hcurM x hxW, hcurP x hxW, hneg, hneg]
    simp only [smul_neg, neg_smul, neg_neg, smul_smul]
    rw [← neg_smul, ← mul_neg]
  have hT_eq : T (fun y ↦ modalPairField β Uplus Uminus A y ⨯₃ realToComplexVec negEXNormal) x =
      (A 0 * lam) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec negEXNormal) +
        (A 1 * lam) • (waveguideModeField β Uplus x ⨯₃ realToComplexVec negEXNormal) := by
    have hsplit : (fun y ↦ modalPairField β Uplus Uminus A y ⨯₃ realToComplexVec negEXNormal) =
        fun y ↦ A 0 • (waveguideModeField (-β) Uminus y ⨯₃ realToComplexVec negEXNormal) +
          A 1 • (waveguideModeField β Uplus y ⨯₃ realToComplexVec negEXNormal) := by
      ext y; rw [modalPairField_apply, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    have hT_neg : ∀ u : Vec3R → Vec3C, T (fun y ↦ -(u y)) x = -(T u x) := fun u ↦ by
      rw [show (fun y ↦ -(u y)) = fun y ↦ (-1 : ℂ) • u y from funext fun y ↦
        (neg_one_smul ℂ _).symm, hT_smul, neg_one_smul]
    have hm1 : ∀ u : Vec3R → Vec3C, (fun y ↦ u y ⨯₃ realToComplexVec negEXNormal) =
        fun y ↦ -(u y ⨯₃ realToComplexVec eXNormal) := fun u ↦ by
      ext y; rw [crossProduct_negEXNormal]
    rw [hsplit, hT_add, hT_smul, hT_smul, hm1, hm1, hT_neg, hT_neg, hTM x hxW, hTP x hxW,
      hneg, hneg]
    simp only [smul_neg, neg_neg, smul_smul]
  have htr_neg : Uminus (x 1, x 2) ⨯₃ realToComplexVec negEXNormal =
      Uplus (x 1, x 2) ⨯₃ realToComplexVec negEXNormal := by
    rw [crossProduct_negEXNormal, crossProduct_negEXNormal, htr (x 1, x 2)]
  have hexp_neg : Complex.I * (-β) * (a : ℂ) = -Complex.I * β * (a : ℂ) := by ring
  rw [schwarzBoundaryOp_apply, hdouble, hT_eq, waveguideModeField_apply, waveguideModeField_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, htr_neg, hx0, hexp_neg,
    smul_smul, smul_smul, smul_smul, smul_smul, schwarzLocalMat_mulVec_zero]
  have hvec : ∀ c₁ c₂ c₃ c₄ : ℂ, ∀ v : Vec3C,
      c₁ • v + c₂ • v + (c₃ • v + c₄ • v) = (c₁ + c₃ + (c₂ + c₄)) • v := fun c₁ c₂ c₃ c₄ v ↦ by
    rw [← add_smul, ← add_smul, ← add_smul]; congr 1; ring
  rw [hvec]; congr 1; ring

private lemma modalPair_schwarzBoundaryOp_right {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {β κ lam : ℂ} {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    (hUp : DifferentiableOn ℝ Uplus S) (hUm : DifferentiableOn ℝ Uminus S)
    (htr : ∀ p, Uplus p ⨯₃ realToComplexVec eXNormal = Uminus p ⨯₃ realToComplexVec eXNormal)
    (hcurP : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField β Uplus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        κ • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hcurM : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-β) Uminus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-κ) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal))
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β Uplus y ⨯₃ realToComplexVec eXNormal) x =
        lam • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) Uminus y ⨯₃ realToComplexVec eXNormal) x =
        lam • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal))
    (A : Fin 2 → ℂ) (a b : ℝ) {x : Vec3R} (hx0 : x 0 = b) (hxS : (x 1, x 2) ∈ S) :
    schwarzBoundaryOp eXNormal T (modalPairField β Uplus Uminus A) x =
      ((schwarzLocalMat κ lam β (a : ℂ) (b : ℂ) *ᵥ A) 1) •
        (Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal) := by
  have hxW : x ∈ waveguideDomain S := mem_waveguideDomain_iff.mpr hxS
  have hdM := differentiableAt_waveguideModeField (-β) (hUm.differentiableAt (hS.mem_nhds hxS))
  have hdP := differentiableAt_waveguideModeField β (hUp.differentiableAt (hS.mem_nhds hxS))
  have hcurl : curl3DC (modalPairField β Uplus Uminus A) x =
      A 0 • curl3DC (waveguideModeField (-β) Uminus) x +
        A 1 • curl3DC (waveguideModeField β Uplus) x := by
    rw [show modalPairField β Uplus Uminus A =
      fun y ↦ A 0 • waveguideModeField (-β) Uminus y + A 1 • waveguideModeField β Uplus y
      from funext (modalPairField_apply β Uplus Uminus A)]
    rw [curl3DC_add (u := fun y ↦ A 0 • waveguideModeField (-β) Uminus y)
        (v := fun y ↦ A 1 • waveguideModeField β Uplus y) (hdM.const_smul (A 0))
        (hdP.const_smul (A 1)),
      curl3DC_smul (A 0) hdM, curl3DC_smul (A 1) hdP]
  have hdouble :
      (curl3DC (modalPairField β Uplus Uminus A) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (A 0 * (-κ)) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal) +
          (A 1 * κ) • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal) := by
    rw [hcurl, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, hcurM x hxW, hcurP x hxW, smul_smul, smul_smul]
  have hT_eq : T (fun y ↦ modalPairField β Uplus Uminus A y ⨯₃ realToComplexVec eXNormal) x =
      (A 0 * lam) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal) +
        (A 1 * lam) • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal) := by
    have hsplit : (fun y ↦ modalPairField β Uplus Uminus A y ⨯₃ realToComplexVec eXNormal) =
        fun y ↦ A 0 • (waveguideModeField (-β) Uminus y ⨯₃ realToComplexVec eXNormal) +
          A 1 • (waveguideModeField β Uplus y ⨯₃ realToComplexVec eXNormal) := by
      ext y; rw [modalPairField_apply, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, map_smul, LinearMap.smul_apply]
    rw [hsplit, hT_add, hT_smul, hT_smul, hTM x hxW, hTP x hxW, smul_smul, smul_smul]
  have hexp_neg : Complex.I * (-β) * (b : ℂ) = -Complex.I * β * (b : ℂ) := by ring
  rw [schwarzBoundaryOp_apply, hdouble, hT_eq, waveguideModeField_apply, waveguideModeField_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, ← htr (x 1, x 2), hx0,
    hexp_neg, smul_smul, smul_smul, smul_smul, smul_smul, schwarzLocalMat_mulVec_one]
  have hvec : ∀ c₁ c₂ c₃ c₄ : ℂ, ∀ v : Vec3C,
      c₁ • v + c₂ • v + (c₃ • v + c₄ • v) = (c₁ + c₃ + (c₂ + c₄)) • v := fun c₁ c₂ c₃ c₄ v ↦ by
    rw [← add_smul, ← add_smul, ← add_smul]; congr 1; ring
  rw [hvec]; congr 1; ring

private lemma smul_eq_smul_of_ne_zero {c₁ c₂ : ℂ} {v : Vec3C} (hv : v ≠ 0)
    (h : c₁ • v = c₂ • v) : c₁ = c₂ := by
  have hsub : (c₁ - c₂) • v = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

/-- Schwarz interface and exterior boundary matching conditions on subdomain `l`: matches
neighboring boundary operators `schwarzBoundaryOp` on interior interfaces $\Gamma_{l, l\pm 1}$
and homogeneous zero data on exterior ends $\Gamma_{0,-1}$ and $\Gamma_{N-1,N}$. -/
def schwarzInterfaceCond (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : Fin D.N)
    (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (E_next E_left E_right : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ D.leftInterface S l,
    if 0 < (l : ℕ) then
      schwarzBoundaryOp negEXNormal T E_next x = schwarzBoundaryOp negEXNormal T E_left x
    else schwarzBoundaryOp negEXNormal T E_next x = 0) ∧
  (∀ x ∈ D.rightInterface S l,
    if (l : ℕ) + 1 < D.N then
      schwarzBoundaryOp eXNormal T E_next x = schwarzBoundaryOp eXNormal T E_right x
    else schwarzBoundaryOp eXNormal T E_next x = 0)

/-- Definitional unfolding of `schwarzInterfaceCond`. -/
theorem schwarzInterfaceCond_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : Fin D.N)
    (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (E_next E_left E_right : Vec3R → Vec3C) :
    schwarzInterfaceCond D S l T E_next E_left E_right ↔
      (∀ x ∈ D.leftInterface S l,
        if 0 < (l : ℕ) then
          schwarzBoundaryOp negEXNormal T E_next x = schwarzBoundaryOp negEXNormal T E_left x
        else schwarzBoundaryOp negEXNormal T E_next x = 0) ∧
      (∀ x ∈ D.rightInterface S l,
        if (l : ℕ) + 1 < D.N then
          schwarzBoundaryOp eXNormal T E_next x = schwarzBoundaryOp eXNormal T E_right x
        else schwarzBoundaryOp eXNormal T E_next x = 0) := by
  exact Iff.rfl

/-- Characterization of `schwarzInterfaceCond`. -/
@[simp, grind =]
theorem schwarzInterfaceCond_iff (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (l : Fin D.N)
    (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (E_next E_left E_right : Vec3R → Vec3C) :
    schwarzInterfaceCond D S l T E_next E_left E_right ↔
      (∀ x ∈ D.leftInterface S l,
        if 0 < (l : ℕ) then
          schwarzBoundaryOp negEXNormal T E_next x = schwarzBoundaryOp negEXNormal T E_left x
        else schwarzBoundaryOp negEXNormal T E_next x = 0) ∧
      (∀ x ∈ D.rightInterface S l,
        if (l : ℕ) + 1 < D.N then
          schwarzBoundaryOp eXNormal T E_next x = schwarzBoundaryOp eXNormal T E_right x
        else schwarzBoundaryOp eXNormal T (E_next) x = 0) := by
  exact Iff.rfl

/-- Local subdomain Schwarz problem `\eqref{pb:Schwarz-ite}` on $\Omega_l$: homogeneous
second-order Maxwell equation $\mathcal{L}(\mathbf{E}_{\rm next}) = 0$ on $\Omega_l$, axial
interface transmission condition `schwarzInterfaceCond`, and lateral PEC on
$[a_l, b_l] \times \partial S$. -/
def schwarzSubdomainCond (D : SubdomainDecomp) (S : Set (ℝ × ℝ)) (ν : (ℝ × ℝ) → ℝ × ℝ)
    (k : ℂ) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (l : Fin D.N)
    (E_next E_left E_right : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
    schwarzInterfaceCond D S l T E_next E_left E_right ∧
    (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
      E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)

/-- Definitional unfolding of `schwarzSubdomainCond`. -/
theorem schwarzSubdomainCond_def (D : SubdomainDecomp) (S : Set (ℝ × ℝ))
    (ν : (ℝ × ℝ) → ℝ × ℝ) (k : ℂ) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (l : Fin D.N)
    (E_next E_left E_right : Vec3R → Vec3C) :
    schwarzSubdomainCond D S ν k T l E_next E_left E_right ↔
      (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
        schwarzInterfaceCond D S l T E_next E_left E_right ∧
        (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
          E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) :=
  Iff.rfl

/-- Simplification characterization of `schwarzSubdomainCond`. -/
@[simp, grind =]
theorem schwarzSubdomainCond_iff (D : SubdomainDecomp) (S : Set (ℝ × ℝ))
    (ν : (ℝ × ℝ) → ℝ × ℝ) (k : ℂ) (T : (Vec3R → Vec3C) → (Vec3R → Vec3C)) (l : Fin D.N)
    (E_next E_left E_right : Vec3R → Vec3C) :
    schwarzSubdomainCond D S ν k T l E_next E_left E_right ↔
      (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
        schwarzInterfaceCond D S l T E_next E_left E_right ∧
        (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
          E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) :=
  Iff.rfl

/-- Coupled neighbor right-hand side
`M^{l,l-1} A_left + M^{l,l+1} A_right` with exterior zeroing convention
`M^{0,-1} = M^{N-1,N} = 0`. -/
noncomputable def schwarzStepRHS (D : SubdomainDecomp) (l : Fin D.N) (κ lam β : ℂ)
    (A_left A_right : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (if 0 < (l : ℕ) then schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_left else 0) +
    (if (l : ℕ) + 1 < D.N then schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_right else 0)

/-- Definitional unfolding of `schwarzStepRHS`. -/
theorem schwarzStepRHS_def (D : SubdomainDecomp) (l : Fin D.N) (κ lam β : ℂ)
    (A_left A_right : Fin 2 → ℂ) :
    schwarzStepRHS D l κ lam β A_left A_right =
      (if 0 < (l : ℕ) then schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_left else 0) +
        (if (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_right else 0) := by rfl

/-- Evaluation of `schwarzStepRHS`. -/
@[simp, grind =]
theorem schwarzStepRHS_apply (D : SubdomainDecomp) (l : Fin D.N) (κ lam β : ℂ)
    (A_left A_right : Fin 2 → ℂ) :
    schwarzStepRHS D l κ lam β A_left A_right =
      (if 0 < (l : ℕ) then schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_left else 0) +
        (if (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_right else 0) := by rfl

private lemma modalPair_bc_iff_matrix (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {β κ lam : ℂ} {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    (hUp : DifferentiableOn ℝ Uplus S) (hUm : DifferentiableOn ℝ Uminus S)
    (htr : ∀ p, Uplus p ⨯₃ realToComplexVec eXNormal = Uminus p ⨯₃ realToComplexVec eXNormal)
    (hnz : ∃ p ∈ S, Uplus p ⨯₃ realToComplexVec eXNormal ≠ 0)
    (hcurP : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField β Uplus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        κ • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hcurM : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-β) Uminus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-κ) • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal))
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β Uplus y ⨯₃ realToComplexVec eXNormal) x =
        lam • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) Uminus y ⨯₃ realToComplexVec eXNormal) x =
        lam • (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal))
    (A_next A_left A_right : Fin 2 → ℂ) :
    schwarzInterfaceCond D S l T (modalPairField β Uplus Uminus A_next)
        (modalPairField β Uplus Uminus A_left) (modalPairField β Uplus Uminus A_right) ↔
      schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
        schwarzStepRHS D l κ lam β A_left A_right := by
  have hevalL : ∀ (A : Fin 2 → ℂ) (x : Vec3R),
      x 0 = D.leftEnd l → (x 1, x 2) ∈ S →
      schwarzBoundaryOp negEXNormal T (modalPairField β Uplus Uminus A) x =
        ((schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A) 0) •
          (Uplus (x 1, x 2) ⨯₃ realToComplexVec negEXNormal) :=
    fun A x hx0 hxS ↦
      modalPair_schwarzBoundaryOp_left hS hUp hUm htr hcurP hcurM hT_add hT_smul hTP hTM A
        (D.leftEnd l) (D.rightEnd l) hx0 hxS
  have hevalR : ∀ (A : Fin 2 → ℂ) (x : Vec3R),
      x 0 = D.rightEnd l → (x 1, x 2) ∈ S →
      schwarzBoundaryOp eXNormal T (modalPairField β Uplus Uminus A) x =
        ((schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A) 1) •
          (Uplus (x 1, x 2) ⨯₃ realToComplexVec eXNormal) :=
    fun A x hx0 hxS ↦
      modalPair_schwarzBoundaryOp_right hS hUp hUm htr hcurP hcurM hT_add hT_smul hTP hTM A
        (D.leftEnd l) (D.rightEnd l) hx0 hxS
  have hrow0 : ∀ A : Fin 2 → ℂ,
      (schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A) 0 =
        (schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A) 0 := fun A ↦ by
    rw [schwarzLocalMat_mulVec_zero, schwarzLeftMat_mulVec_zero]
  have hrow1 : ∀ A : Fin 2 → ℂ,
      (schwarzLocalMat κ lam β (D.leftEnd l) (D.rightEnd l) *ᵥ A) 1 =
        (schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A) 1 := fun A ↦ by
    rw [schwarzLocalMat_mulVec_one, schwarzRightMat_mulVec_one]
  rw [schwarzInterfaceCond_iff, schwarzStepRHS_apply]
  constructor
  · rintro ⟨hL, hR⟩
    obtain ⟨p₀, hp₀S, hp₀⟩ := hnz
    have hp₀_neg : Uplus p₀ ⨯₃ realToComplexVec negEXNormal ≠ 0 := fun h0 ↦ by
      rw [crossProduct_negEXNormal, neg_eq_zero] at h0; exact hp₀ h0
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply]
      let x₀ := mkVec3R (D.leftEnd l) p₀.1 p₀.2
      have hx₀0 : x₀ 0 = D.leftEnd l := mkVec3R_zero _ _ _
      have hx₀p : (x₀ 1, x₀ 2) = p₀ := by ext <;> simp [x₀]
      have hx₀S : (x₀ 1, x₀ 2) ∈ S := by rwa [hx₀p]
      have hx₀ : x₀ ∈ D.leftInterface S l := by
        rw [SubdomainDecomp.mem_leftInterface_iff]; exact ⟨hx₀0, hx₀S⟩
      have hLx := hL x₀ hx₀
      rw [hevalL A_next x₀ hx₀0 hx₀S, hx₀p] at hLx
      have hrr : (if (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_right else 0) 0 = 0 := by
        split_ifs <;> simp [schwarzRightMat_mulVec_zero]
      rw [hrr, add_zero (M := ℂ)]
      split_ifs at hLx ⊢ with hl
      · rw [hevalL A_left x₀ hx₀0 hx₀S, hx₀p, hrow0 A_left] at hLx
        exact smul_eq_smul_of_ne_zero hp₀_neg hLx
      · rw [← zero_smul ℂ (Uplus p₀ ⨯₃ realToComplexVec negEXNormal)] at hLx
        exact smul_eq_smul_of_ne_zero hp₀_neg hLx
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply]
      let x₁ := mkVec3R (D.rightEnd l) p₀.1 p₀.2
      have hx₁0 : x₁ 0 = D.rightEnd l := mkVec3R_zero _ _ _
      have hx₁p : (x₁ 1, x₁ 2) = p₀ := by ext <;> simp [x₁]
      have hx₁S : (x₁ 1, x₁ 2) ∈ S := by rwa [hx₁p]
      have hx₁ : x₁ ∈ D.rightInterface S l := by
        rw [SubdomainDecomp.mem_rightInterface_iff]; exact ⟨hx₁0, hx₁S⟩
      have hRx := hR x₁ hx₁
      rw [hevalR A_next x₁ hx₁0 hx₁S, hx₁p] at hRx
      have hll : (if 0 < (l : ℕ) then
          schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_left else 0) 1 = 0 := by
        split_ifs <;> simp [schwarzLeftMat_mulVec_one]
      rw [hll, zero_add (M := ℂ)]
      split_ifs at hRx ⊢ with hr
      · rw [hevalR A_right x₁ hx₁0 hx₁S, hx₁p, hrow1 A_right] at hRx
        exact smul_eq_smul_of_ne_zero hp₀ hRx
      · rw [← zero_smul ℂ (Uplus p₀ ⨯₃ realToComplexVec eXNormal)] at hRx
        exact smul_eq_smul_of_ne_zero hp₀ hRx
  · intro hmat
    have hmat0 := congr_fun hmat 0
    have hmat1 := congr_fun hmat 1
    simp only [Pi.add_apply] at hmat0 hmat1
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [SubdomainDecomp.mem_leftInterface_iff] at hx
      rw [hevalL A_next x hx.1 hx.2]
      have hrr : (if (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lam β (D.rightEnd l) *ᵥ A_right else 0) 0 = 0 := by
        split_ifs <;> simp [schwarzRightMat_mulVec_zero]
      split_ifs with hl
      · rw [hevalL A_left x hx.1 hx.2, hrow0 A_left]
        simp only [hl, ↓reduceIte, hrr, add_zero] at hmat0
        rw [hmat0]
      · simp only [hl, ↓reduceIte, Pi.zero_apply, hrr, add_zero] at hmat0
        rw [hmat0, zero_smul]
    · rw [SubdomainDecomp.mem_rightInterface_iff] at hx
      rw [hevalR A_next x hx.1 hx.2]
      have hll : (if 0 < (l : ℕ) then
          schwarzLeftMat κ lam β (D.leftEnd l) *ᵥ A_left else 0) 1 = 0 := by
        split_ifs <;> simp [schwarzLeftMat_mulVec_one]
      split_ifs with hr
      · rw [hevalR A_right x hx.1 hx.2, hrow1 A_right]
        simp only [hr, ↓reduceIte, hll, zero_add] at hmat1
        rw [hmat1]
      · simp only [hr, ↓reduceIte, Pi.zero_apply, hll, zero_add] at hmat1
        rw [hmat1, zero_smul]

private lemma modalPair_next_solve (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {k β κ lamT : ℂ} {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)} (hdet : schwarzDet κ lamT β D.L D.δ ≠ 0)
    (A_left A_right : Fin 2 → ℂ)
    (hstep : ∀ A_next : Fin 2 → ℂ,
      (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k (modalPairField β Uplus Uminus A_next) x = 0) ∧
      (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
        modalPairField β Uplus Uminus A_next x ⨯₃
          realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
      (schwarzInterfaceCond D S l T (modalPairField β Uplus Uminus A_next)
          (modalPairField β Uplus Uminus A_left) (modalPairField β Uplus Uminus A_right) ↔
        schwarzLocalMat κ lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
          schwarzStepRHS D l κ lamT β A_left A_right)) :
    let rhs := schwarzStepRHS D l κ lamT β A_left A_right
    let A_next := (schwarzLocalMat κ lamT β (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ rhs
    let E_next := modalPairField β Uplus Uminus A_next
    let E_left := modalPairField β Uplus Uminus A_left
    let E_right := modalPairField β Uplus Uminus A_right
    schwarzSubdomainCond D S ν k T l E_next E_left E_right := by
  intro rhs A_next E_next E_left E_right
  have hprop := hstep A_next
  have hdetM : IsUnit (schwarzLocalMat κ lamT β (D.leftEnd l) (D.rightEnd l)).det :=
    isUnit_iff_ne_zero.mpr (by rw [det_schwarzLocalMat]; exact hdet)
  have hsol : schwarzLocalMat κ lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next = rhs := by
    dsimp [A_next]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mulVec]
  exact ⟨hprop.1, hprop.2.2.mpr hsol, hprop.2.1⟩

private lemma isSchwarzIterate_of_modal_step (D : SubdomainDecomp) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {k β κ lamT : ℂ} {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)} (A : ℕ → Fin D.N → Fin 2 → ℂ)
    (hstep : ∀ (l : Fin D.N) (A_next A_left A_right : Fin 2 → ℂ),
      (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k (modalPairField β Uplus Uminus A_next) x = 0) ∧
      (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
        modalPairField β Uplus Uminus A_next x ⨯₃
          realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
      (schwarzInterfaceCond D S l T (modalPairField β Uplus Uminus A_next)
          (modalPairField β Uplus Uminus A_left) (modalPairField β Uplus Uminus A_right) ↔
        schwarzLocalMat κ lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
          schwarzStepRHS D l κ lamT β A_left A_right))
    (hrec : ∀ (n : ℕ) (l : Fin D.N),
      schwarzLocalMat κ lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A (n + 1) l =
        (if hl : 0 < (l : ℕ) then
          schwarzLeftMat κ lamT β (D.leftEnd l) *ᵥ A n ⟨(l : ℕ) - 1, by omega⟩
        else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat κ lamT β (D.rightEnd l) *ᵥ A n ⟨(l : ℕ) + 1, hr⟩
        else 0)) :
    IsSchwarzIterate D S ν k T 0 0 0 (fun n l ↦ modalPairField β Uplus Uminus (A n l)) := by
  rw [isSchwarzIterate_def]
  intro n l
  by_cases hl : 0 < (l : ℕ) <;> by_cases hr : (l : ℕ) + 1 < D.N
  · have hprop := hstep l (A (n + 1) l) (A n ⟨(l : ℕ) - 1, by omega⟩) (A n ⟨(l : ℕ) + 1, hr⟩)
    have hrec' := hrec n l
    simp only [hl, hr, ↓reduceDIte] at hrec'
    obtain ⟨hbcL, hbcR⟩ := (schwarzInterfaceCond_iff _ _ _ _ _ _ _).mp
      (hprop.2.2.mpr (by simpa [schwarzStepRHS_apply, hl, hr] using hrec'))
    refine ⟨hprop.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hprop.2.1⟩
    · simpa [hl] using hbcL x hx
    · simpa [hr] using hbcR x hx
  · have hprop := hstep l (A (n + 1) l) (A n ⟨(l : ℕ) - 1, by omega⟩) 0
    have hrec' := hrec n l
    simp only [hl, hr, ↓reduceDIte] at hrec'
    obtain ⟨hbcL, hbcR⟩ := (schwarzInterfaceCond_iff _ _ _ _ _ _ _).mp
      (hprop.2.2.mpr (by simpa [schwarzStepRHS_apply, hl, hr] using hrec'))
    refine ⟨hprop.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hprop.2.1⟩
    · simpa [hl] using hbcL x hx
    · simpa [hr] using hbcR x hx
  · have hprop := hstep l (A (n + 1) l) 0 (A n ⟨(l : ℕ) + 1, hr⟩)
    have hrec' := hrec n l
    simp only [hl, hr, ↓reduceDIte] at hrec'
    obtain ⟨hbcL, hbcR⟩ := (schwarzInterfaceCond_iff _ _ _ _ _ _ _).mp
      (hprop.2.2.mpr (by simpa [schwarzStepRHS_apply, hl, hr] using hrec'))
    refine ⟨hprop.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hprop.2.1⟩
    · simpa [hl] using hbcL x hx
    · simpa [hr] using hbcR x hx
  · have hprop := hstep l (A (n + 1) l) 0 0
    have hrec' := hrec n l
    simp only [hl, hr, ↓reduceDIte] at hrec'
    obtain ⟨hbcL, hbcR⟩ := (schwarzInterfaceCond_iff _ _ _ _ _ _ _).mp
      (hprop.2.2.mpr (by simpa [schwarzStepRHS_apply, hl, hr] using hrec'))
    refine ⟨hprop.1, fun x hx ↦ ?_, fun x hx ↦ ?_, hprop.2.1⟩
    · simpa [hl] using hbcL x hx
    · simpa [hr] using hbcR x hx

private lemma te_mode_ops {S : Set (ℝ × ℝ)} {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ}
    {lam β k ε₀ μ₀ : ℂ} {ω : ℝ} (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    let U := teModeProfileE (ω : ℂ) μ₀ lam φ
    (DifferentiableOn ℝ U S) ∧
    (∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField β U) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (Complex.I * β) • (waveguideModeField β U x ⨯₃ realToComplexVec eXNormal)) ∧
    (∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-β) U) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-(Complex.I * β)) • (waveguideModeField (-β) U x ⨯₃ realToComplexVec eXNormal)) ∧
    DifferentiableOn ℝ (curl3DC (waveguideModeField β U)) (waveguideDomain S) ∧
    DifferentiableOn ℝ (curl3DC (waveguideModeField (-β) U)) (waveguideDomain S) := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, hC2, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
    rw [funext (teModeProfileE_def (ω : ℂ) μ₀ lam φ)]
    exact (differentiableAt_pi.mpr fun j ↦ match j with
      | 0 => differentiableAt_const 0
      | 1 => (differentiableAt_partialZ hp2).const_mul _
      | 2 => (differentiableAt_partialY hp2).const_mul _).differentiableWithinAt
  · intro x hx
    simpa using prop_BC_TE_TM_te (s := 1) hφ hx
  · intro x hx
    simpa [neg_mul] using prop_BC_TE_TM_te (s := -1) hφ hx
  · have hM := teMode_satisfiesMaxwell hφ hlam (m := 1) (by norm_num) hβ hk
    refine (differentiableOn_teModeH hφ (β := β) (β' := β)).const_smul
      (Complex.I * (ω : ℂ) * μ₀) |>.congr fun x hx ↦ ?_
    have h1 := (satisfiesComplexMaxwellEquations_iff.mp hM x hx).1
    simp only [one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    simpa [mul_assoc] using h1
  · have hM := teMode_satisfiesMaxwell hφ hlam (m := -1) (by norm_num) hβ hk
    refine (differentiableOn_teModeH hφ (β := -β) (β' := -β)).const_smul
      (Complex.I * (ω : ℂ) * μ₀) |>.congr fun x hx ↦ ?_
    have h1 := (satisfiesComplexMaxwellEquations_iff.mp hM x hx).1
    simp only [neg_one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    simpa [mul_assoc] using h1

private lemma tem_mode_ops {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ψ : (ℝ × ℝ) → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ S) (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    {k ε₀ μ₀ : ℂ} {ω : ℝ} (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0) :
    let U := temModeProfileE ψ
    (DifferentiableOn ℝ U S) ∧
    (∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField k U) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (Complex.I * k) • (waveguideModeField k U x ⨯₃ realToComplexVec eXNormal)) ∧
    (∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-k) U) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-(Complex.I * k)) • (waveguideModeField (-k) U x ⨯₃ realToComplexVec eXNormal)) ∧
    DifferentiableOn ℝ (curl3DC (waveguideModeField k U)) (waveguideDomain S) ∧
    DifferentiableOn ℝ (curl3DC (waveguideModeField (-k) U)) (waveguideDomain S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp2 := hψ.contDiffAt (hS.mem_nhds hp)
    rw [funext (temModeProfileE_def ψ)]
    exact (differentiableAt_pi.mpr fun j ↦ match j with
      | 0 => differentiableAt_const 0
      | 1 => differentiableAt_partialY hp2
      | 2 => differentiableAt_partialZ hp2).differentiableWithinAt
  · intro x hx
    simpa using prop_BC_TE_TM_tem hS hψ 1 k hx
  · intro x hx
    simpa [neg_mul] using prop_BC_TE_TM_tem hS hψ (-1) k hx
  · have hM := temMode_satisfiesMaxwell hS hψ hlap (β := k) rfl hk hωμ
    refine (differentiableOn_temModeH hS hψ k k (ω : ℂ) μ₀).const_smul
      (Complex.I * (ω : ℂ) * μ₀) |>.congr fun x hx ↦ ?_
    have h1 := (satisfiesComplexMaxwellEquations_iff.mp hM x hx).1
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    simpa [mul_assoc] using h1
  · have hM := temMode_satisfiesMaxwell hS hψ hlap (β := -k) (by ring) hk hωμ
    refine (differentiableOn_temModeH hS hψ (-k) (-k) (ω : ℂ) μ₀).const_smul
      (Complex.I * (ω : ℂ) * μ₀) |>.congr fun x hx ↦ ?_
    have h1 := (satisfiesComplexMaxwellEquations_iff.mp hM x hx).1
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    simpa [mul_assoc] using h1

private lemma tm_mode_ops {S : Set (ℝ × ℝ)} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ_nz : β ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) :
    let Uplus := tmModeProfileE 1 β lam φ
    let Uminus := tmModeProfileE (-1) β lam φ
    (DifferentiableOn ℝ Uplus S) ∧ (DifferentiableOn ℝ Uminus S) ∧
    (∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField β Uplus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (Complex.I * (k ^ 2 / β)) • (waveguideModeField β Uplus x ⨯₃ realToComplexVec eXNormal)) ∧
    (∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-β) Uminus) x ⨯₃ realToComplexVec eXNormal) ⨯₃
          realToComplexVec eXNormal =
        (-(Complex.I * (k ^ 2 / β))) •
          (waveguideModeField (-β) Uminus x ⨯₃ realToComplexVec eXNormal)) ∧
    DifferentiableOn ℝ (curl3DC (waveguideModeField β Uplus)) (waveguideDomain S) ∧
    DifferentiableOn ℝ (curl3DC (waveguideModeField (-β) Uminus)) (waveguideDomain S) := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, hC2, _⟩
  have hU : ∀ s : ℂ, DifferentiableOn ℝ (tmModeProfileE s β lam φ) S := fun s p hp ↦ by
    have hp2 := hC2.contDiffAt (hS.mem_nhds hp)
    rw [funext (tmModeProfileE_def s β lam φ)]
    exact (differentiableAt_pi.mpr fun j ↦ match j with
      | 0 => (hp2.differentiableAt (by norm_num)).const_mul s
      | 1 => (differentiableAt_partialY hp2).const_mul _
      | 2 => (differentiableAt_partialZ hp2).const_mul _).differentiableWithinAt
  refine ⟨hU 1, hU (-1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa using prop_BC_TE_TM_tm (s := 1) hφ hlam hβ_nz hβ hx
  · intro x hx
    simpa [neg_mul] using prop_BC_TE_TM_tm (s := -1) hφ hlam hβ_nz hβ hx
  · have hM := tmMode_satisfiesMaxwell hφ hlam (s := 1) (by norm_num) hβ hk
    refine (differentiableOn_tmModeH hφ (s := 1) (β' := β) (ω := (ω : ℂ)) (ε₀ := ε₀)).const_smul
      (Complex.I * (ω : ℂ) * μ₀) |>.congr fun x hx ↦ ?_
    have h1 := (satisfiesComplexMaxwellEquations_iff.mp hM x hx).1
    simp only [one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    simpa [mul_assoc] using h1
  · have hM := tmMode_satisfiesMaxwell hφ hlam (s := -1) (by norm_num) hβ hk
    refine (differentiableOn_tmModeH hφ (s := -1) (β' := -β)
      (ω := (ω : ℂ)) (ε₀ := ε₀)).const_smul (Complex.I * (ω : ℂ) * μ₀) |>.congr fun x hx ↦ ?_
    have h1 := (satisfiesComplexMaxwellEquations_iff.mp hM x hx).1
    simp only [neg_one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul] at h1
    simpa [mul_assoc] using h1

end ModalPairAndBoundary

/-! ### 3. Per-Mode Evolution Propositions and Schwarz Iteration Reduction -/

section PerModeEvolution

/-- Evolution of TE modes (`\ref{prop:mode-ite}`, `T = ModalFamily.TE`, `\eqref{eq:iterT-generic}`,
`paper_SciComp.tex:753-873`, and exterior remark $M^{0,-1} = M^{N-1,N} = 0$): for any amplitude
vectors `A_next, A_left, A_right`, the modal superposition `modalPairField β U U A_next` solves
the homogeneous second-order Maxwell equation on $\Omega_l$ and lateral PEC on $\partial S$, and
satisfies the interface transmission conditions
$\mathcal{B}(\mathbf{E}^{n,l}) = \mathcal{B}(\mathbf{E}^{n-1,l\pm 1})$ (with zero data on the
exterior ends) if and only if
$M^{l,l}_{\rm TE} \mathbf{A}_{\rm next} = M^{l,l-1}_{\rm TE} \mathbf{A}_{\rm left} +
M^{l,l+1}_{\rm TE} \mathbf{A}_{\rm right}$. -/
theorem prop_TE_ite (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0) (hβ : β ^ 2 = k ^ 2 - lam)
    (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A_next A_left A_right : Fin 2 → ℂ) :
    let U := teModeProfileE (ω : ℂ) μ₀ lam φ
    let E_next := modalPairField β U U A_next
    let E_left := modalPairField β U U A_left
    let E_right := modalPairField β U U A_right
    (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
    (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
      E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
    (schwarzInterfaceCond D S l T E_next E_left E_right ↔
      schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
        schwarzStepRHS D l (Complex.I * β) lamT β A_left A_right) := by
  rcases (isNeumannEigenpair_def S ν φ lam).mp hφ with ⟨hS, _⟩
  obtain ⟨hU, hcurP, hcurM, hcuP, hcuM⟩ := te_mode_ops hφ hlam hβ hk
  have hnz := teModeProfileE_trace_nonvanishing hφ hlam hωμ
  refine ⟨fun x hx ↦ ?_, fun x _ _ hxF ↦ ?_, ?_⟩
  · rw [SubdomainDecomp.mem_subdomain_iff] at hx
    have hxW : x ∈ waveguideDomain S := mem_waveguideDomain_iff.mpr hx.2.2
    refine maxwellSecondOrderOp_pair_zero (isOpen_waveguideDomain hS) k (A_next 0) (A_next 1)
      (differentiableOn_teModeE hφ) (differentiableOn_teModeE hφ) hcuM hcuP (fun y hy ↦ ?_)
      (fun y hy ↦ ?_) x hxW
    · simpa using teMode_secondOrderMaxwell hφ hlam (m := -1) (by norm_num) hβ hk y hy
    · simpa using teMode_secondOrderMaxwell hφ hlam (m := 1) (by norm_num) hβ hk y hy
  · exact modalPair_pec β A_next (teMode_pec_boundary hφ) (teMode_pec_boundary hφ) x hxF
  · exact modalPair_bc_iff_matrix D l hS hU hU (fun _ ↦ rfl) hnz hcurP hcurM hT_add hT_smul
      hTP hTM A_next A_left A_right

/-- Well-posedness / next-iterate construction for TE modes (`\ref{prop:mode-ite}`,
`T = ModalFamily.TE`, `\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`): when
`schwarzDet (i β) lamT β L δ ≠ 0`, `A_next := (M^{l,l})^{-1} (M^{l,l-1} A_left + M^{l,l+1} A_right)`
produces a TE modal field solving all local Schwarz subproblem equations on $\Omega_l$. -/
theorem prop_TE_ite_next_exists (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0) (hβ : β ^ 2 = k ^ 2 - lam)
    (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0)
    (hdet : schwarzDet (Complex.I * β) lamT β D.L D.δ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A_left A_right : Fin 2 → ℂ) :
    let U := teModeProfileE (ω : ℂ) μ₀ lam φ
    let rhs := schwarzStepRHS D l (Complex.I * β) lamT β A_left A_right
    let A_next := (schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ rhs
    let E_next := modalPairField β U U A_next
    let E_left := modalPairField β U U A_left
    let E_right := modalPairField β U U A_right
    schwarzSubdomainCond D S ν k T l E_next E_left E_right :=
  modalPair_next_solve D l hdet A_left A_right fun A_next ↦
    prop_TE_ite D l hφ hlam hβ hk hωμ hT_add hT_smul hTP hTM A_next A_left A_right

/-- Full Schwarz iteration reduction for TE modes (`\ref{prop:mode-ite}`, `T = ModalFamily.TE`,
`paper_SciComp.tex:753-873`): if the sequence of amplitude vectors `A : ℕ → Fin D.N → Fin 2 → ℂ`
satisfies `\eqref{eq:iterT-generic}` at every step, then `E n l = modalPairField β U U (A n l)`
satisfies `IsSchwarzIterate D S ν k T 0 0 0 E`. -/
theorem isSchwarzIterate_te_of_recursion (D : SubdomainDecomp) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsNeumannEigenpair S ν φ lam) (hlam : lam ≠ 0) (hβ : β ^ 2 = k ^ 2 - lam)
    (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2) (hωμ : (ω : ℂ) * μ₀ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (teModeProfileE (ω : ℂ) μ₀ lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A : ℕ → Fin D.N → Fin 2 → ℂ)
    (hrec : ∀ (n : ℕ) (l : Fin D.N),
      schwarzLocalMat (Complex.I * β) lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A (n + 1) l =
        (if hl : 0 < (l : ℕ) then
          schwarzLeftMat (Complex.I * β) lamT β (D.leftEnd l) *ᵥ A n ⟨(l : ℕ) - 1, by omega⟩
        else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat (Complex.I * β) lamT β (D.rightEnd l) *ᵥ A n ⟨(l : ℕ) + 1, hr⟩
        else 0)) :
    IsSchwarzIterate D S ν k T 0 0 0
      (fun n l ↦ modalPairField β (teModeProfileE (ω : ℂ) μ₀ lam φ)
        (teModeProfileE (ω : ℂ) μ₀ lam φ) (A n l)) :=
  isSchwarzIterate_of_modal_step D A (fun l A_next A_left A_right ↦
    prop_TE_ite D l hφ hlam hβ hk hωμ hT_add hT_smul hTP hTM A_next A_left A_right) hrec

/-- Evolution of TEM modes (`\ref{prop:mode-ite}`, `T = ModalFamily.TEM`,
`\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`, with $\beta_i^{\rm TEM} = k$ and
$\eta_i^{\rm TEM} = i k$): modal superposition solves $\mathcal{L}(E) = 0$ and lateral PEC on
$\Omega_l$, and satisfies the interface transmission conditions iff the $2 \times 2$ amplitude
equation holds with $\kappa = i k$ and $\beta = k$. -/
theorem prop_TEM_ite (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ν : (ℝ × ℝ) → ℝ × ℝ} {ψ : (ℝ × ℝ) → ℂ} (hψ : ContDiffOn ℝ 2 ψ S)
    (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    (hpec_tem : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      temModeProfileE ψ (x 1, x 2) ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hnz : ∃ p ∈ S, temModeProfileE ψ p ⨯₃ realToComplexVec eXNormal ≠ 0)
    {k ε₀ μ₀ lamT : ℂ} {ω : ℝ} (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hωμ : (ω : ℂ) * μ₀ ≠ 0) {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField k (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField k (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-k) (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-k) (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (A_next A_left A_right : Fin 2 → ℂ) :
    let U := temModeProfileE ψ
    let E_next := modalPairField k U U A_next
    let E_left := modalPairField k U U A_left
    let E_right := modalPairField k U U A_right
    (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
    (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
      E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
    (schwarzInterfaceCond D S l T E_next E_left E_right ↔
      schwarzLocalMat (Complex.I * k) lamT k (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
        schwarzStepRHS D l (Complex.I * k) lamT k A_left A_right) := by
  obtain ⟨hU, hcurP, hcurM, hcuP, hcuM⟩ := tem_mode_ops hS hψ hlap hk hωμ
  have hpec_mode : ∀ (β' : ℂ) (x : Vec3R), (x 1, x 2) ∈ frontier S →
      waveguideModeField β' (temModeProfileE ψ) x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0 := fun β' x hx ↦ by
    rw [waveguideModeField_apply, map_smul, LinearMap.smul_apply, hpec_tem x hx, smul_zero]
  refine ⟨fun x hx ↦ ?_, fun x _ _ hxF ↦ ?_, ?_⟩
  · rw [SubdomainDecomp.mem_subdomain_iff] at hx
    have hxW : x ∈ waveguideDomain S := mem_waveguideDomain_iff.mpr hx.2.2
    refine maxwellSecondOrderOp_pair_zero (isOpen_waveguideDomain hS) k (A_next 0) (A_next 1)
      (differentiableOn_temModeE hS hψ (-k)) (differentiableOn_temModeE hS hψ k) hcuM hcuP
      (fun y hy ↦ temMode_secondOrderMaxwell hS hψ hlap (β := -k) (by ring) hk hωμ y hy)
      (fun y hy ↦ temMode_secondOrderMaxwell hS hψ hlap (β := k) rfl hk hωμ y hy) x hxW
  · exact modalPair_pec k A_next (hpec_mode k) (hpec_mode (-k)) x hxF
  · exact modalPair_bc_iff_matrix D l hS hU hU (fun _ ↦ rfl) hnz hcurP hcurM hT_add hT_smul
      hTP hTM A_next A_left A_right

/-- Well-posedness / next-iterate construction for TEM modes (`\ref{prop:mode-ite}`,
`T = ModalFamily.TEM`, `\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`): when
`schwarzDet (i k) lamT k L δ ≠ 0`, `A_next := (M^{l,l})^{-1} (M^{l,l-1} A_left +
M^{l,l+1} A_right)` produces a TEM modal field solving all local Schwarz subproblem equations on
$\Omega_l$. -/
theorem prop_TEM_ite_next_exists (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {ν : (ℝ × ℝ) → ℝ × ℝ} {ψ : (ℝ × ℝ) → ℂ} (hψ : ContDiffOn ℝ 2 ψ S)
    (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    (hpec_tem : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      temModeProfileE ψ (x 1, x 2) ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hnz : ∃ p ∈ S, temModeProfileE ψ p ⨯₃ realToComplexVec eXNormal ≠ 0)
    {k ε₀ μ₀ lamT : ℂ} {ω : ℝ} (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hωμ : (ω : ℂ) * μ₀ ≠ 0) (hdet : schwarzDet (Complex.I * k) lamT k D.L D.δ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField k (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField k (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-k) (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-k) (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (A_left A_right : Fin 2 → ℂ) :
    let U := temModeProfileE ψ
    let rhs := schwarzStepRHS D l (Complex.I * k) lamT k A_left A_right
    let A_next := (schwarzLocalMat (Complex.I * k) lamT k (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ rhs
    let E_next := modalPairField k U U A_next
    let E_left := modalPairField k U U A_left
    let E_right := modalPairField k U U A_right
    schwarzSubdomainCond D S ν k T l E_next E_left E_right :=
  modalPair_next_solve D l hdet A_left A_right fun A_next ↦
    prop_TEM_ite D l hS hψ hlap hpec_tem hnz hk hωμ hT_add hT_smul hTP hTM
      A_next A_left A_right

/-- Full Schwarz iteration reduction for TEM modes (`\ref{prop:mode-ite}`, `T = ModalFamily.TEM`,
`\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`): if `A` satisfies the TEM amplitude
recursion, then `E n l = modalPairField k (temModeProfileE ψ) (temModeProfileE ψ) (A n l)`
satisfies `IsSchwarzIterate D S ν k T 0 0 0 E`. -/
theorem isSchwarzIterate_tem_of_recursion (D : SubdomainDecomp) {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {ν : (ℝ × ℝ) → ℝ × ℝ} {ψ : (ℝ × ℝ) → ℂ} (hψ : ContDiffOn ℝ 2 ψ S)
    (hlap : ∀ p ∈ S, laplacian2D ψ p = 0)
    (hpec_tem : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      temModeProfileE ψ (x 1, x 2) ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hnz : ∃ p ∈ S, temModeProfileE ψ p ⨯₃ realToComplexVec eXNormal ≠ 0)
    {k ε₀ μ₀ lamT : ℂ} {ω : ℝ} (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (hωμ : (ω : ℂ) * μ₀ ≠ 0) {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField k (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField k (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-k) (temModeProfileE ψ) y ⨯₃ realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-k) (temModeProfileE ψ) x ⨯₃ realToComplexVec eXNormal))
    (A : ℕ → Fin D.N → Fin 2 → ℂ)
    (hrec : ∀ (n : ℕ) (l : Fin D.N),
      schwarzLocalMat (Complex.I * k) lamT k (D.leftEnd l) (D.rightEnd l) *ᵥ A (n + 1) l =
        (if hl : 0 < (l : ℕ) then
          schwarzLeftMat (Complex.I * k) lamT k (D.leftEnd l) *ᵥ A n ⟨(l : ℕ) - 1, by omega⟩
        else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat (Complex.I * k) lamT k (D.rightEnd l) *ᵥ A n ⟨(l : ℕ) + 1, hr⟩
        else 0)) :
    IsSchwarzIterate D S ν k T 0 0 0
      (fun n l ↦ modalPairField k (temModeProfileE ψ) (temModeProfileE ψ) (A n l)) :=
  isSchwarzIterate_of_modal_step D A (fun l A_next A_left A_right ↦
    prop_TEM_ite D l hS hψ hlap hpec_tem hnz hk hωμ hT_add hT_smul hTP hTM
      A_next A_left A_right) hrec

/-- Evolution of TM modes (`\ref{prop:mode-ite}`, `T = ModalFamily.TM`, `\eqref{eq:iterT-generic}`,
`paper_SciComp.tex:753-873`): for any amplitude vectors `A_next, A_left, A_right`, the TM modal
superposition `modalPairField β Uplus Uminus A_next` solves the homogeneous second-order Maxwell
equation on $\Omega_l$ and lateral PEC on $\partial S$, and satisfies the interface transmission
conditions iff
$M^{l,l}_{\rm TM} \mathbf{A}_{\rm next} = M^{l,l-1}_{\rm TM} \mathbf{A}_{\rm left} +
M^{l,l+1}_{\rm TM} \mathbf{A}_{\rm right}$ with $\kappa = i k^2 / \beta$. -/
theorem prop_TM_ite (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ_nz : β ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (htan : ∀ p ∈ frontier S, (ν p).2 • partialY φ p - (ν p).1 • partialZ φ p = 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (tmModeProfileE 1 β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (tmModeProfileE 1 β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A_next A_left A_right : Fin 2 → ℂ) :
    let Uplus := tmModeProfileE 1 β lam φ
    let Uminus := tmModeProfileE (-1) β lam φ
    let E_next := modalPairField β Uplus Uminus A_next
    let E_left := modalPairField β Uplus Uminus A_left
    let E_right := modalPairField β Uplus Uminus A_right
    (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
    (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
      E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
    (schwarzInterfaceCond D S l T E_next E_left E_right ↔
      schwarzLocalMat (Complex.I * (k ^ 2 / β)) lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
        schwarzStepRHS D l (Complex.I * (k ^ 2 / β)) lamT β A_left A_right) := by
  rcases (isDirichletEigenpair_def S φ lam).mp hφ with ⟨hS, _⟩
  obtain ⟨hUp, hUm, hcurP, hcurM, hcuP, hcuM⟩ := tm_mode_ops hφ hlam hβ_nz hβ hk
  have htr := tmModeProfileE_cross_eXNormal_pm_indep β lam φ
  have hnz := tmModeProfileE_trace_nonvanishing hφ hlam hβ_nz
  refine ⟨fun x hx ↦ ?_, fun x _ _ hxF ↦ ?_, ?_⟩
  · rw [SubdomainDecomp.mem_subdomain_iff] at hx
    have hxW : x ∈ waveguideDomain S := mem_waveguideDomain_iff.mpr hx.2.2
    refine maxwellSecondOrderOp_pair_zero (isOpen_waveguideDomain hS) k (A_next 0) (A_next 1)
      (differentiableOn_tmModeE hφ) (differentiableOn_tmModeE hφ) hcuM hcuP (fun y hy ↦ ?_)
      (fun y hy ↦ ?_) x hxW
    · simpa using tmMode_secondOrderMaxwell hφ hlam (s := -1) (by norm_num) hβ hk y hy
    · simpa using tmMode_secondOrderMaxwell hφ hlam (s := 1) (by norm_num) hβ hk y hy
  · refine modalPair_pec β A_next ?_ ?_ x hxF
    · simpa using tmMode_pec_boundary (s := 1) hφ htan
    · simpa using tmMode_pec_boundary (s := -1) hφ htan
  · exact modalPair_bc_iff_matrix D l hS hUp hUm htr hnz hcurP hcurM hT_add hT_smul
      hTP hTM A_next A_left A_right

/-- Well-posedness / next-iterate construction for TM modes (`\ref{prop:mode-ite}`,
`T = ModalFamily.TM`, `\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`): when
`schwarzDet (i k^2 / β) lamT β L δ ≠ 0`, `A_next := (M^{l,l})^{-1} (M^{l,l-1} A_left +
M^{l,l+1} A_right)` produces a TM modal field solving all local Schwarz subproblem equations on
$\Omega_l$. -/
theorem prop_TM_ite_next_exists (D : SubdomainDecomp) (l : Fin D.N) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ_nz : β ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (htan : ∀ p ∈ frontier S, (ν p).2 • partialY φ p - (ν p).1 • partialZ φ p = 0)
    (hdet : schwarzDet (Complex.I * (k ^ 2 / β)) lamT β D.L D.δ ≠ 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (tmModeProfileE 1 β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (tmModeProfileE 1 β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A_left A_right : Fin 2 → ℂ) :
    let Uplus := tmModeProfileE 1 β lam φ
    let Uminus := tmModeProfileE (-1) β lam φ
    let rhs := schwarzStepRHS D l (Complex.I * (k ^ 2 / β)) lamT β A_left A_right
    let A_next :=
      (schwarzLocalMat (Complex.I * (k ^ 2 / β)) lamT β (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ rhs
    let E_next := modalPairField β Uplus Uminus A_next
    let E_left := modalPairField β Uplus Uminus A_left
    let E_right := modalPairField β Uplus Uminus A_right
    schwarzSubdomainCond D S ν k T l E_next E_left E_right :=
  modalPair_next_solve D l hdet A_left A_right fun A_next ↦
    prop_TM_ite D l hφ hlam hβ_nz hβ hk htan hT_add hT_smul hTP hTM A_next A_left A_right

/-- Full Schwarz iteration reduction for TM modes (`\ref{prop:mode-ite}`, `T = ModalFamily.TM`,
`paper_SciComp.tex:753-873`): if the sequence of amplitude vectors `A : ℕ → Fin D.N → Fin 2 → ℂ`
satisfies `\eqref{eq:iterT-generic}` at every step, then
`E n l = modalPairField β Uplus Uminus (A n l)` satisfies `IsSchwarzIterate D S ν k T 0 0 0 E`. -/
theorem isSchwarzIterate_tm_of_recursion (D : SubdomainDecomp) {S : Set (ℝ × ℝ)}
    {ν : (ℝ × ℝ) → ℝ × ℝ} {φ : (ℝ × ℝ) → ℂ} {lam β k ε₀ μ₀ lamT : ℂ} {ω : ℝ}
    (hφ : IsDirichletEigenpair S φ lam) (hlam : lam ≠ 0) (hβ_nz : β ≠ 0)
    (hβ : β ^ 2 = k ^ 2 - lam) (hk : k ^ 2 = ε₀ * μ₀ * (ω : ℂ) ^ 2)
    (htan : ∀ p ∈ frontier S, (ν p).2 • partialY φ p - (ν p).1 • partialZ φ p = 0)
    {T : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T (fun z ↦ u z + v z) y = T u y + T v y)
    (hT_smul : ∀ (c : ℂ) u y, T (fun z ↦ c • u z) y = c • T u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField β (tmModeProfileE 1 β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField β (tmModeProfileE 1 β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T (fun y ↦ waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) y ⨯₃
        realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-β) (tmModeProfileE (-1) β lam φ) x ⨯₃
          realToComplexVec eXNormal))
    (A : ℕ → Fin D.N → Fin 2 → ℂ)
    (hrec : ∀ (n : ℕ) (l : Fin D.N),
      schwarzLocalMat (Complex.I * (k ^ 2 / β)) lamT β (D.leftEnd l) (D.rightEnd l) *ᵥ
          A (n + 1) l =
        (if hl : 0 < (l : ℕ) then
          schwarzLeftMat (Complex.I * (k ^ 2 / β)) lamT β (D.leftEnd l) *ᵥ
            A n ⟨(l : ℕ) - 1, by omega⟩
        else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat (Complex.I * (k ^ 2 / β)) lamT β (D.rightEnd l) *ᵥ
            A n ⟨(l : ℕ) + 1, hr⟩
        else 0)) :
    IsSchwarzIterate D S ν k T 0 0 0
      (fun n l ↦ modalPairField β (tmModeProfileE 1 β lam φ)
        (tmModeProfileE (-1) β lam φ) (A n l)) :=
  isSchwarzIterate_of_modal_step D A (fun l A_next A_left A_right ↦
    prop_TM_ite D l hφ hlam hβ_nz hβ hk htan hT_add hT_smul hTP hTM
      A_next A_left A_right) hrec

/-- Unified per-mode Schwarz evolution (`\ref{prop:mode-ite}`, `\eqref{eq:iterT-generic}`,
`paper_SciComp.tex:753-873`, `arXiv:2502.15548v3`): for any modal family `T : ModalFamily` with
effective axial wavenumber `β' = T.axialWavenumber k β` and curl-diagonalization symbol
`η = T.eta k β`, modal superposition `modalPairField β' Uplus Uminus A_next` solves
$\mathcal{L}(\mathbf{E}^{n,l}) = 0$ on $\Omega_l$ and lateral PEC on $\partial S$, and satisfies
the interface transmission conditions iff the unified $2 \times 2$ block system
$M_{\rm T}^{l,l} \mathbf{A}_{\rm next} = M_{\rm T}^{l,l-1} \mathbf{A}_{\rm left} +
M_{\rm T}^{l,l+1} \mathbf{A}_{\rm right}$ holds (with $M_{\rm T}^{0,-1} = M_{\rm T}^{N-1,N} =
0$). -/
theorem prop_mode_ite (T : ModalFamily) (D : SubdomainDecomp) (l : Fin D.N)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ν : (ℝ × ℝ) → ℝ × ℝ} {k β lamT : ℂ}
    {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    (hUp : DifferentiableOn ℝ Uplus S) (hUm : DifferentiableOn ℝ Uminus S)
    (hcuP : DifferentiableOn ℝ (curl3DC (waveguideModeField (T.axialWavenumber k β) Uplus))
      (waveguideDomain S))
    (hcuM : DifferentiableOn ℝ (curl3DC (waveguideModeField (-(T.axialWavenumber k β)) Uminus))
      (waveguideDomain S))
    (h2P : ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField (T.axialWavenumber k β) Uplus) x = 0)
    (h2M : ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField (-(T.axialWavenumber k β)) Uminus) x = 0)
    (hpP : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hpM : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (htr : ∀ p, Uplus p ⨯₃ realToComplexVec eXNormal = Uminus p ⨯₃ realToComplexVec eXNormal)
    (hnz : ∃ p ∈ S, Uplus p ⨯₃ realToComplexVec eXNormal ≠ 0)
    (hcurP : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (T.axialWavenumber k β) Uplus) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        T.eta k β • (waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
          realToComplexVec eXNormal))
    (hcurM : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-(T.axialWavenumber k β)) Uminus) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (-T.eta k β) • (waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
          realToComplexVec eXNormal))
    {T_op : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T_op (fun z ↦ u z + v z) y = T_op u y + T_op v y)
    (hT_smul : ∀ (c : ℂ) u y, T_op (fun z ↦ c • u z) y = c • T_op u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T_op (fun y ↦ waveguideModeField (T.axialWavenumber k β) Uplus y ⨯₃
          realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T_op (fun y ↦ waveguideModeField (-(T.axialWavenumber k β)) Uminus y ⨯₃
          realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
          realToComplexVec eXNormal))
    (A_next A_left A_right : Fin 2 → ℂ) :
    let β' := T.axialWavenumber k β
    let η := T.eta k β
    let E_next := modalPairField β' Uplus Uminus A_next
    let E_left := modalPairField β' Uplus Uminus A_left
    let E_right := modalPairField β' Uplus Uminus A_right
    (∀ x ∈ D.subdomain S l, maxwellSecondOrderOp k E_next x = 0) ∧
    (∀ x : Vec3R, D.leftEnd l ≤ x 0 → x 0 ≤ D.rightEnd l → (x 1, x 2) ∈ frontier S →
      E_next x ⨯₃ realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0) ∧
    (schwarzInterfaceCond D S l T_op E_next E_left E_right ↔
      schwarzLocalMat η lamT β' (D.leftEnd l) (D.rightEnd l) *ᵥ A_next =
        schwarzStepRHS D l η lamT β' A_left A_right) := by
  let β' := T.axialWavenumber k β
  have hdP : DifferentiableOn ℝ (waveguideModeField β' Uplus) (waveguideDomain S) :=
    fun x hx ↦ (differentiableAt_waveguideModeField β'
      (hUp.differentiableAt (hS.mem_nhds (mem_waveguideDomain_iff.mp hx)))).differentiableWithinAt
  have hdM : DifferentiableOn ℝ (waveguideModeField (-β') Uminus) (waveguideDomain S) :=
    fun x hx ↦ (differentiableAt_waveguideModeField (-β')
      (hUm.differentiableAt (hS.mem_nhds (mem_waveguideDomain_iff.mp hx)))).differentiableWithinAt
  refine ⟨fun x hx ↦ ?_, fun x _ _ hxF ↦ ?_, ?_⟩
  · rw [SubdomainDecomp.mem_subdomain_iff] at hx
    exact maxwellSecondOrderOp_pair_zero (isOpen_waveguideDomain hS) k (A_next 0) (A_next 1)
      hdM hdP hcuM hcuP h2M h2P x (mem_waveguideDomain_iff.mpr hx.2.2)
  · exact modalPair_pec β' A_next hpP hpM x hxF
  · exact modalPair_bc_iff_matrix D l hS hUp hUm htr hnz hcurP hcurM hT_add hT_smul hTP hTM
      A_next A_left A_right

/-- Well-posedness / next-iterate construction for any modal family (`\ref{prop:mode-ite}`,
`\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`): when
`schwarzDet (T.eta k β) lamT (T.axialWavenumber k β) L δ ≠ 0`, `A_next := (M_{\rm T}^{l,l})^{-1}
(M_{\rm T}^{l,l-1} A_left + M_{\rm T}^{l,l+1} A_right)` produces a modal field solving
`schwarzSubdomainCond` on $\Omega_l$. -/
theorem prop_mode_ite_next_exists (T : ModalFamily) (D : SubdomainDecomp) (l : Fin D.N)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ν : (ℝ × ℝ) → ℝ × ℝ} {k β lamT : ℂ}
    {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    (hUp : DifferentiableOn ℝ Uplus S) (hUm : DifferentiableOn ℝ Uminus S)
    (hcuP : DifferentiableOn ℝ (curl3DC (waveguideModeField (T.axialWavenumber k β) Uplus))
      (waveguideDomain S))
    (hcuM : DifferentiableOn ℝ (curl3DC (waveguideModeField (-(T.axialWavenumber k β)) Uminus))
      (waveguideDomain S))
    (h2P : ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField (T.axialWavenumber k β) Uplus) x = 0)
    (h2M : ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField (-(T.axialWavenumber k β)) Uminus) x = 0)
    (hpP : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hpM : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (htr : ∀ p, Uplus p ⨯₃ realToComplexVec eXNormal = Uminus p ⨯₃ realToComplexVec eXNormal)
    (hnz : ∃ p ∈ S, Uplus p ⨯₃ realToComplexVec eXNormal ≠ 0)
    (hcurP : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (T.axialWavenumber k β) Uplus) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        T.eta k β • (waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
          realToComplexVec eXNormal))
    (hcurM : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-(T.axialWavenumber k β)) Uminus) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (-T.eta k β) • (waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
          realToComplexVec eXNormal))
    (hdet : schwarzDet (T.eta k β) lamT (T.axialWavenumber k β) D.L D.δ ≠ 0)
    {T_op : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T_op (fun z ↦ u z + v z) y = T_op u y + T_op v y)
    (hT_smul : ∀ (c : ℂ) u y, T_op (fun z ↦ c • u z) y = c • T_op u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T_op (fun y ↦ waveguideModeField (T.axialWavenumber k β) Uplus y ⨯₃
          realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T_op (fun y ↦ waveguideModeField (-(T.axialWavenumber k β)) Uminus y ⨯₃
          realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
          realToComplexVec eXNormal))
    (A_left A_right : Fin 2 → ℂ) :
    let β' := T.axialWavenumber k β
    let η := T.eta k β
    let rhs := schwarzStepRHS D l η lamT β' A_left A_right
    let A_next := (schwarzLocalMat η lamT β' (D.leftEnd l) (D.rightEnd l))⁻¹ *ᵥ rhs
    let E_next := modalPairField β' Uplus Uminus A_next
    let E_left := modalPairField β' Uplus Uminus A_left
    let E_right := modalPairField β' Uplus Uminus A_right
    schwarzSubdomainCond D S ν k T_op l E_next E_left E_right :=
  modalPair_next_solve D l hdet A_left A_right fun A_next ↦
    prop_mode_ite T D l hS hUp hUm hcuP hcuM h2P h2M hpP hpM htr hnz hcurP hcurM hT_add hT_smul
      hTP hTM A_next A_left A_right

/-- Full Schwarz iteration reduction for any modal family (`\ref{prop:mode-ite}`,
`\eqref{eq:iterT-generic}`, `paper_SciComp.tex:753-873`): if `A : ℕ → Fin D.N → Fin 2 → ℂ`
satisfies `\eqref{eq:iterT-generic}` at every step, then
`E n l = modalPairField (T.axialWavenumber k β) Uplus Uminus (A n l)` satisfies
`IsSchwarzIterate D S ν k T_op 0 0 0 E`. -/
theorem isSchwarzIterate_mode_of_recursion (T : ModalFamily) (D : SubdomainDecomp)
    {S : Set (ℝ × ℝ)} (hS : IsOpen S) {ν : (ℝ × ℝ) → ℝ × ℝ} {k β lamT : ℂ}
    {Uplus Uminus : (ℝ × ℝ) → Vec3C}
    (hUp : DifferentiableOn ℝ Uplus S) (hUm : DifferentiableOn ℝ Uminus S)
    (hcuP : DifferentiableOn ℝ (curl3DC (waveguideModeField (T.axialWavenumber k β) Uplus))
      (waveguideDomain S))
    (hcuM : DifferentiableOn ℝ (curl3DC (waveguideModeField (-(T.axialWavenumber k β)) Uminus))
      (waveguideDomain S))
    (h2P : ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField (T.axialWavenumber k β) Uplus) x = 0)
    (h2M : ∀ x ∈ waveguideDomain S,
      maxwellSecondOrderOp k (waveguideModeField (-(T.axialWavenumber k β)) Uminus) x = 0)
    (hpP : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (hpM : ∀ x : Vec3R, (x 1, x 2) ∈ frontier S →
      waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
        realToComplexVec (mkVec3R 0 (ν (x 1, x 2)).1 (ν (x 1, x 2)).2) = 0)
    (htr : ∀ p, Uplus p ⨯₃ realToComplexVec eXNormal = Uminus p ⨯₃ realToComplexVec eXNormal)
    (hnz : ∃ p ∈ S, Uplus p ⨯₃ realToComplexVec eXNormal ≠ 0)
    (hcurP : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (T.axialWavenumber k β) Uplus) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        T.eta k β • (waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
          realToComplexVec eXNormal))
    (hcurM : ∀ x ∈ waveguideDomain S,
      (curl3DC (waveguideModeField (-(T.axialWavenumber k β)) Uminus) x ⨯₃
          realToComplexVec eXNormal) ⨯₃ realToComplexVec eXNormal =
        (-T.eta k β) • (waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
          realToComplexVec eXNormal))
    {T_op : (Vec3R → Vec3C) → (Vec3R → Vec3C)}
    (hT_add : ∀ u v y, T_op (fun z ↦ u z + v z) y = T_op u y + T_op v y)
    (hT_smul : ∀ (c : ℂ) u y, T_op (fun z ↦ c • u z) y = c • T_op u y)
    (hTP : ∀ x ∈ waveguideDomain S,
      T_op (fun y ↦ waveguideModeField (T.axialWavenumber k β) Uplus y ⨯₃
          realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (T.axialWavenumber k β) Uplus x ⨯₃
          realToComplexVec eXNormal))
    (hTM : ∀ x ∈ waveguideDomain S,
      T_op (fun y ↦ waveguideModeField (-(T.axialWavenumber k β)) Uminus y ⨯₃
          realToComplexVec eXNormal) x =
        lamT • (waveguideModeField (-(T.axialWavenumber k β)) Uminus x ⨯₃
          realToComplexVec eXNormal))
    (A : ℕ → Fin D.N → Fin 2 → ℂ)
    (hrec : ∀ (n : ℕ) (l : Fin D.N),
      schwarzLocalMat (T.eta k β) lamT (T.axialWavenumber k β) (D.leftEnd l) (D.rightEnd l) *ᵥ
          A (n + 1) l =
        (if hl : 0 < (l : ℕ) then
          schwarzLeftMat (T.eta k β) lamT (T.axialWavenumber k β) (D.leftEnd l) *ᵥ
            A n ⟨(l : ℕ) - 1, by omega⟩
        else 0) +
        (if hr : (l : ℕ) + 1 < D.N then
          schwarzRightMat (T.eta k β) lamT (T.axialWavenumber k β) (D.rightEnd l) *ᵥ
            A n ⟨(l : ℕ) + 1, hr⟩
        else 0)) :
    IsSchwarzIterate D S ν k T_op 0 0 0
      (fun n l ↦ modalPairField (T.axialWavenumber k β) Uplus Uminus (A n l)) :=
  isSchwarzIterate_of_modal_step D A (fun l A_next A_left A_right ↦
    prop_mode_ite T D l hS hUp hUm hcuP hcuM h2P h2M hpP hpM htr hnz hcurP hcurM hT_add hT_smul
      hTP hTM A_next A_left A_right) hrec

end PerModeEvolution

end Papers.arxiv_2502_15548
