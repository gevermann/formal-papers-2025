module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Martinez-del-Rio, Robert S. MacKay,
   "Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic
   fields", arXiv:2510.01957 (v1), https://arxiv.org/abs/2510.01957, DOI:
   https://doi.org/10.3390/math13233772. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2510_01957.Defs

import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.LinearAlgebra.Alternating.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# Cartan Calculus for Integrable Magnetic Fields and Density-Preserving Symmetries

Exterior-calculus framework (Section 2), Riemannian symmetry hierarchy (Sections 2.1–2.3),
Lemma 1 commutator equivalences and gauge freedom (Sections 2.3–2.4), Appendix exterior identity
`β = λ ∧ dΨ`, and Euclidean non-vacuity witnesses for David Martinez-del-Rio and Robert S. MacKay,
*Numerical tests of formulae for volume enclosed by flux surfaces of integrable magnetic fields*
(`arXiv:2510.01957v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_01957

open Bundle Filter Manifold Module TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Flux 2-Form and Symmetry Hierarchy -/

section FluxForm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a 3-dimensional manifold, any smooth 4-form vanishes identically. -/
theorem smoothForm_four_eq_zero [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (η : SmoothForm I M ℝ 4) : η = 0 := by
  ext x v
  refine (η.1 x).toAlternatingMap.map_linearDependent v fun hli ↦ ?_
  have hcard : Fintype.card (Fin 4) ≤ Module.finrank ℝ (TangentSpace I x) :=
    hli.fintype_card_le_finrank
  change 4 ≤ Module.finrank ℝ E at hcard; omega

/-- On a 3-manifold, `B` preserves `Ω` (`L_B Ω = 0`) iff `β = ι_B Ω` is closed (`dβ = 0`). -/
theorem isClosed_fluxForm_iff_lieDeriv_eq_zero [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (Ω : SmoothForm I M ℝ 3)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (fluxForm Ω B).IsClosed ↔ SmoothForm.lieDeriv B Ω = 0 := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, fluxForm_def,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add B Ω,
    smoothForm_four_eq_zero hdim (mextDerivₗ I 3 Ω), SmoothForm.interior_zero, zero_add]

/-- An exact flux 2-form `β = dα` is automatically closed. -/
theorem isClosed_fluxForm_of_exact (Ω : SmoothForm I M ℝ 3)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : SmoothForm I M ℝ 1)
    (hα : fluxForm Ω B = mextDerivₗ I 1 α) : (fluxForm Ω B).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, hα]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) α

/-- Contracting `ι_u` with `β = ι_B Ω` agrees with `ι_u ι_B Ω`. -/
theorem interior_fluxForm_eq (Ω : SmoothForm I M ℝ 3)
    (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (fluxForm Ω B).interior u = (Ω.interior B).interior u := by rw [fluxForm_def]

/-- If `β = ι_B Ω` is closed and `L_u β = 0`, then `ι_u β` is closed (`d(ι_u β) = 0`). -/
theorem isClosed_interior_fluxForm_of_lieDeriv_eq_zero (Ω : SmoothForm I M ℝ 3)
    (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hβ : (fluxForm Ω B).IsClosed) (hu : SmoothForm.lieDeriv u (fluxForm Ω B) = 0) :
    ((fluxForm Ω B).interior u).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero,
    ← SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed u hβ]; exact hu

/-- If `ι_u β = dΨ`, then `L_u Ψ = 0` (`u` is tangent to the level sets of `Ψ`). -/
theorem lieDeriv_ofFunction_eq_zero_of_interior_fluxForm_eq_mextDeriv
    (Ω : SmoothForm I M ℝ 3) (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ψ : C^∞⟮I, M; ℝ⟯)
    (hΨ : (fluxForm Ω B).interior u = mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)) :
    SmoothForm.lieDeriv u (SmoothForm.ofFunction Ψ) = 0 := by
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, ← hΨ, fluxForm_def, SmoothForm.interior_self]

/-- If `ι_u β = dΨ`, then `L_B Ψ = 0` (`B` is tangent to the level sets of `Ψ`). -/
theorem lieDeriv_field_ofFunction_eq_zero_of_interior_fluxForm_eq_mextDeriv
    (Ω : SmoothForm I M ℝ 3) (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ψ : C^∞⟮I, M; ℝ⟯)
    (hΨ : (fluxForm Ω B).interior u = mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)) :
    SmoothForm.lieDeriv B (SmoothForm.ofFunction Ψ) = 0 := by
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, ← hΨ, fluxForm_def,
    SmoothForm.interior_swap, SmoothForm.interior_self, SmoothForm.interior_zero, neg_zero]

/-- If `β` is closed and `ι_u β = dΨ`, then `u` preserves `β` (`L_u β = 0`). -/
theorem lieDeriv_fluxForm_eq_zero_of_interior_eq_mextDeriv
    (Ω : SmoothForm I M ℝ 3) (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ψ : C^∞⟮I, M; ℝ⟯) (hβ : (fluxForm Ω B).IsClosed)
    (hΨ : (fluxForm Ω B).interior u = mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)) :
    SmoothForm.lieDeriv u (fluxForm Ω B) = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed u hβ, hΨ]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction Ψ)

/-- Every quasisymmetric field has flux-form symmetry. -/
theorem IsQuasisymmetric.isFluxFormSymmetric
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Ω : SmoothForm I M ℝ 3} {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (h : IsQuasisymmetric g Ω B u) : IsFluxFormSymmetric Ω B u :=
  ⟨h.lieDeriv_fluxForm, h.lieDeriv_volumeForm⟩

/-- Every weakly quasisymmetric field has flux-form symmetry. -/
theorem IsWeaklyQuasisymmetric.isFluxFormSymmetric
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Ω : SmoothForm I M ℝ 3} {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (h : IsWeaklyQuasisymmetric g Ω B u) : IsFluxFormSymmetric Ω B u :=
  ⟨h.lieDeriv_fluxForm, h.lieDeriv_volumeForm⟩

/-- Flux-form symmetry is the constant-density (`ρ = 1`) case of density-preserving symmetry. -/
theorem IsFluxFormSymmetric.isDensityPreservingSymmetry_one {Ω : SmoothForm I M ℝ 3}
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (h : IsFluxFormSymmetric Ω B u) :
    IsDensityPreservingSymmetry Ω B u 1 :=
  ⟨h.lieDeriv_fluxForm, by rw [one_smul]; exact h.lieDeriv_volumeForm⟩

private theorem lieDeriv_ofFunction_apply (u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (SmoothForm.lieDeriv u (SmoothForm.ofFunction f)).1 x 0 = vectorFieldDerivation u f x := by
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, SmoothForm.interior_apply,
    mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  have hvec : Matrix.vecCons (u x) (0 : Fin 0 → TangentSpace I x) = ![u x] := by
    ext i; fin_cases i; rfl
  rw [hvec, mextDeriv_ofFunction_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    mvfderiv_apply_eq_mfderiv_apply]

private theorem lieDeriv_ofFunction_eq_zero_iff (u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv u (SmoothForm.ofFunction f) = 0 ↔ vectorFieldDerivation u f = 0 := by
  refine ⟨fun h ↦ ContMDiffMap.ext fun x ↦ by rw [← lieDeriv_ofFunction_apply, h]; rfl,
    fun h ↦ ?_⟩
  ext x v; rw [Subsingleton.elim v 0, lieDeriv_ofFunction_apply, h]; rfl

/-- For a nowhere-zero magnetic field `B`, `L_u (|B|²) = 0` is equivalent to `L_u |B| = 0`. -/
theorem lieDeriv_fieldNormSq_eq_zero_iff_fieldNorm
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (hB : ∀ x : M, B x ≠ 0) :
    SmoothForm.lieDeriv u (SmoothForm.ofFunction (fieldNormSq g B)) = 0 ↔
      SmoothForm.lieDeriv u (SmoothForm.ofFunction (fieldNorm g B hB)) = 0 := by
  rw [lieDeriv_ofFunction_eq_zero_iff, lieDeriv_ofFunction_eq_zero_iff, ← fieldNorm_sq g B hB,
    Derivation.leibniz]
  refine ⟨fun h ↦ ContMDiffMap.ext fun x ↦ ?_, fun h ↦ by rw [h, smul_zero, add_zero]⟩
  have hx := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) h
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_zero, Pi.add_apply,
    Pi.mul_apply, Pi.zero_apply, smul_eq_mul] at hx ⊢
  have h2 : 2 * fieldNorm g B hB x * vectorFieldDerivation u (fieldNorm g B hB) x = 0 := by
    linarith
  exact (mul_eq_zero.mp h2).resolve_left (by linarith [fieldNorm_pos g B hB x])

/-- For a nowhere-zero weakly quasisymmetric field `B`, the symmetry `u` preserves `|B|`:
`L_u |B| = 0`. -/
theorem IsWeaklyQuasisymmetric.lieDeriv_fieldNorm_eq_zero
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Ω : SmoothForm I M ℝ 3} {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (h : IsWeaklyQuasisymmetric g Ω B u) (hB : ∀ x : M, B x ≠ 0) :
    SmoothForm.lieDeriv u (SmoothForm.ofFunction (fieldNorm g B hB)) = 0 :=
  (lieDeriv_fieldNormSq_eq_zero_iff_fieldNorm g B u hB).mp h.lieDeriv_bNormSq

/-- For an integrable magnetic field `B` (`ι_B dΨ = 0`), the flux function `Ψ` is invariant along
every flow trajectory `Φ_t(x)` of `B`: `Ψ(Φ_t(x)) = Ψ(x)`. -/
theorem flow_preserves_flux_of_interior_eq_zero
    {B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {Ψ : C^∞⟮I, M; ℝ⟯}
    (hBΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).interior B = 0)
    {Φ : ℝ → M → M}
    (hΦ_cont : ∀ x : M, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s ↦ Φ s x))
    (hΦ_zero : ∀ x : M, Φ 0 x = x)
    (hΦ_deriv : ∀ (t : ℝ) (x : M), mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ Φ s x) t 1 = B (Φ t x))
    (t : ℝ) (x : M) : Ψ (Φ t x) = Ψ x := by
  let f : ℝ → ℝ := fun s ↦ Ψ (Φ s x)
  have hf_diff (s : ℝ) : DifferentiableAt ℝ f s :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((Ψ.contMDiff.contMDiffAt.comp s ((hΦ_cont x).contMDiffAt)).mdifferentiableAt (by simp))
  have hderiv_zero (s : ℝ) : deriv f s = 0 := by
    have hcomp := mfderiv_comp s (Ψ.contMDiff.mdifferentiable (by simp) (Φ s x))
      ((hΦ_cont x).mdifferentiable (by simp) s)
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f s 1 =
        mfderiv I 𝓘(ℝ, ℝ) Ψ (Φ s x) (B (Φ s x)) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (⇑Ψ ∘ fun s' ↦ Φ s' x) s 1 = _
      rw [hcomp, ContinuousLinearMap.comp_apply, hΦ_deriv s x]
    have h0 := congrArg (fun η : SmoothForm I M ℝ 0 ↦ η.1 (Φ s x) 0) hBΨ
    rw [SmoothForm.interior_apply, mextDerivₗ_apply, SmoothForm.coe_ofFunction] at h0
    have hvec : Matrix.vecCons (B (Φ s x)) (0 : Fin 0 → TangentSpace I (Φ s x)) =
        ![B (Φ s x)] := by ext i; fin_cases i; rfl
    rw [hvec, mextDeriv_ofFunction_apply] at h0
    exact (DFunLike.congr_fun ((hf_diff s).hasFDerivAt.hasMFDerivAt).mfderiv 1).symm.trans
      (hmf.trans h0)
  simpa [f, hΦ_zero x] using is_const_of_deriv_eq_zero hf_diff hderiv_zero t 0

end FluxForm

/-- In Euclidean `ℝ³`, if `B · ∇Ψ = 0` and `B ≠ 0`, then `u = (B × ∇Ψ) / |B|² + f B` satisfies
`ι_u (ι_B Ω) = -dΨ`, i.e., `det(B, u, w) = -(∇Ψ · w)` for all `w : ℝ³`. -/
theorem euclid_integrability_symmetry_interior_fluxForm
    (b gradΨ w : Fin 3 → ℝ) (f : ℝ)
    (hb : ∑ i : Fin 3, b i ^ 2 ≠ 0)
    (horth : ∑ i : Fin 3, b i * gradΨ i = 0) :
    let u : Fin 3 → ℝ :=
      (1 / ∑ i : Fin 3, b i ^ 2) •
        ![b 1 * gradΨ 2 - b 2 * gradΨ 1,
          b 2 * gradΨ 0 - b 0 * gradΨ 2,
          b 0 * gradΨ 1 - b 1 * gradΨ 0] + f • b
    Matrix.det (Matrix.of ![b, u, w]) = -(∑ i : Fin 3, gradΨ i * w i) := by
  intro u
  simp only [u, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Fin.succ_zero_eq_one] at hb horth ⊢
  field_simp [hb]
  linear_combination (b 0 * w 0 + b 1 * w 1 + b 2 * w 2) * horth

/-! ### Lemma 1: Commutator `[u, B / ρ] = 0`, Equivalences, and Gauge Freedom -/

section LemmaOne
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Quotient rule for `vectorFieldDerivation u (smoothInv ρ hρ)`:
`u(ρ⁻¹) = -(ρ⁻¹ * ρ⁻¹ * u(ρ))`. -/
theorem vectorFieldDerivation_smoothInv (u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (ρ : C^∞⟮I, M; ℝ⟯) (hρ : ∀ x : M, ρ x ≠ 0) :
    vectorFieldDerivation u (smoothInv ρ hρ) =
      -(smoothInv ρ hρ * smoothInv ρ hρ * vectorFieldDerivation u ρ) := by
  have hprod : vectorFieldDerivation u (smoothInv ρ hρ * ρ) = 0 := by
    rw [smoothInv_mul_self, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz] at hprod
  ext x
  have hx := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x) hprod
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
    ContMDiffMap.coe_zero, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply,
    smoothInv_apply, smul_eq_mul] at hx ⊢
  have hstep : ρ x * (vectorFieldDerivation u (smoothInv ρ hρ)) x =
      -((ρ x)⁻¹ * (vectorFieldDerivation u ρ) x) := eq_neg_of_add_eq_zero_right hx
  calc
    (vectorFieldDerivation u (smoothInv ρ hρ)) x
      = (ρ x)⁻¹ * (ρ x * (vectorFieldDerivation u (smoothInv ρ hρ)) x) :=
          (inv_mul_cancel_left₀ (hρ x) _).symm
    _ = (ρ x)⁻¹ * -((ρ x)⁻¹ * (vectorFieldDerivation u ρ) x) := by rw [hstep]
    _ = -((ρ x)⁻¹ * (ρ x)⁻¹ * (vectorFieldDerivation u ρ) x) := by ring

omit [FiniteDimensional ℝ E] in
private theorem interior_lieDeriv_volume_of_density {Ω : SmoothForm I M ℝ 3}
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {ρ : C^∞⟮I, M; ℝ⟯}
    (hρ : ∀ x : M, ρ x ≠ 0) (hρΩ : SmoothForm.lieDeriv u (ρ • Ω) = 0) :
    (SmoothForm.lieDeriv u Ω).interior (smoothInv ρ hρ • B) =
      (vectorFieldDerivation u (smoothInv ρ hρ)) • fluxForm Ω B := by
  set ρInv : C^∞⟮I, M; ℝ⟯ := smoothInv ρ hρ
  have hLΩ : SmoothForm.lieDeriv u Ω = -(ρInv * vectorFieldDerivation u ρ) • Ω := by
    rw [SmoothForm.lieDeriv_smul_contMDiffMap] at hρΩ
    have hρL := eq_neg_of_add_eq_zero_left hρΩ
    ext x v
    have hx := congrArg (fun η : SmoothForm I M ℝ 3 ↦ η.1 x v) hρL
    simp only [SmoothForm.smul_contMDiffMap_apply, Submodule.coe_neg, Pi.neg_apply,
      ContinuousAlternatingMap.neg_apply, smul_eq_mul] at hx ⊢
    simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply,
      smoothInv_apply, ρInv]
    calc
      (SmoothForm.lieDeriv u Ω).1 x v
        = (ρ x)⁻¹ * (ρ x * (SmoothForm.lieDeriv u Ω).1 x v) :=
            (inv_mul_cancel_left₀ (hρ x) _).symm
      _ = (ρ x)⁻¹ * -((vectorFieldDerivation u ρ) x * Ω.1 x v) := by rw [hx]
      _ = -((ρ x)⁻¹ * (vectorFieldDerivation u ρ) x) * Ω.1 x v := by ring
  rw [hLΩ, SmoothForm.interior_smul_contMDiffMap, SmoothForm.interior_smul_contMDiffMap_field,
    ← mul_smul]
  have hcoeff : -(ρInv * vectorFieldDerivation u ρ) * ρInv = vectorFieldDerivation u ρInv := by
    rw [vectorFieldDerivation_smoothInv u ρ hρ]; ring
  rw [hcoeff, fluxForm_def]

/-- **Lemma 1**: if `L_u β = 0` and `L_u (ρ Ω) = 0` for a nowhere-zero smooth density `ρ` and
non-degenerate volume form `Ω`, then `[u, B / ρ] = 0`. -/
theorem lemma1_bracket_div_density_eq_zero
    {Ω : SmoothForm I M ℝ 3} (hΩ : IsTopFormNondegenerate Ω)
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {ρ : C^∞⟮I, M; ℝ⟯} (hρ : ∀ x : M, ρ x ≠ 0)
    (hsym : IsDensityPreservingSymmetry Ω B u ρ) :
    (LieAlgebroid.tangent I M).bracket u (smoothInv ρ hρ • B) = 0 := by
  set ρInv : C^∞⟮I, M; ℝ⟯ := smoothInv ρ hρ
  set v : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ρInv • B
  have hcartan := SmoothForm.lieDeriv_interior u v Ω
  rw [SmoothForm.interior_smul_contMDiffMap_field, ← fluxForm_def,
    SmoothForm.lieDeriv_smul_contMDiffMap, hsym.lieDeriv_fluxForm, smul_zero, zero_add,
    interior_lieDeriv_volume_of_density (B := B) hρ hsym.lieDeriv_densityVolume] at hcartan
  have hzero : Ω.interior ((LieAlgebroid.tangent I M).bracket u v) = 0 :=
    add_right_cancel (by rw [zero_add]; exact hcartan.symm)
  ext x
  refine hΩ x ((LieAlgebroid.tangent I M).bracket u v x) fun w ↦ ?_
  have hx := congrArg (fun η : SmoothForm I M ℝ 2 ↦ η.1 x w) hzero
  rwa [SmoothForm.interior_apply, Submodule.coe_zero, Pi.zero_apply] at hx

/-- Full equivalence for density-preserving symmetries: for non-degenerate `Ω` and nowhere-zero
`ρ`, `(u, ρ)` is a density-preserving symmetry of `B` iff `L_u (ρ Ω) = 0` and `[u, B / ρ] = 0`. -/
theorem isDensityPreservingSymmetry_iff_bracket_div_density_eq_zero
    {Ω : SmoothForm I M ℝ 3} (hΩ : IsTopFormNondegenerate Ω)
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {ρ : C^∞⟮I, M; ℝ⟯} (hρ : ∀ x : M, ρ x ≠ 0) :
    IsDensityPreservingSymmetry Ω B u ρ ↔
      SmoothForm.lieDeriv u (ρ • Ω) = 0 ∧
        (LieAlgebroid.tangent I M).bracket u (smoothInv ρ hρ • B) = 0 := by
  refine ⟨fun h ↦ ⟨h.lieDeriv_densityVolume, lemma1_bracket_div_density_eq_zero hΩ hρ h⟩,
    fun ⟨hρΩ, hbr⟩ ↦ ⟨?_, hρΩ⟩⟩
  set ρInv : C^∞⟮I, M; ℝ⟯ := smoothInv ρ hρ
  have hcartan := SmoothForm.lieDeriv_interior u (ρInv • B) Ω
  rw [SmoothForm.interior_smul_contMDiffMap_field, ← fluxForm_def,
    SmoothForm.lieDeriv_smul_contMDiffMap, hbr, SmoothForm.interior_zero_field, zero_add,
    interior_lieDeriv_volume_of_density (B := B) hρ hρΩ] at hcartan
  have hsmul : ρInv • SmoothForm.lieDeriv u (fluxForm Ω B) = 0 :=
    add_right_cancel (by rw [zero_add]; exact hcartan)
  calc
    SmoothForm.lieDeriv u (fluxForm Ω B)
      = (1 : C^∞⟮I, M; ℝ⟯) • SmoothForm.lieDeriv u (fluxForm Ω B) := (one_smul _ _).symm
    _ = (ρ * ρInv) • SmoothForm.lieDeriv u (fluxForm Ω B) := by rw [mul_smoothInv_self]
    _ = ρ • (ρInv • SmoothForm.lieDeriv u (fluxForm Ω B)) := mul_smul _ _ _
    _ = 0 := by rw [hsmul, smul_zero]

/-- Specialization of Lemma 1 to `ρ = 1`: a flux-form symmetry `u` commutes with `B`. -/
theorem bracket_eq_zero_of_isFluxFormSymmetric
    {Ω : SmoothForm I M ℝ 3} (hΩ : IsTopFormNondegenerate Ω)
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hsym : IsFluxFormSymmetric Ω B u) :
    (LieAlgebroid.tangent I M).bracket u B = 0 := by
  have h1 := lemma1_bracket_div_density_eq_zero hΩ (fun _ ↦ one_ne_zero)
    hsym.isDensityPreservingSymmetry_one
  have hinv1 : smoothInv (1 : C^∞⟮I, M; ℝ⟯) (fun _ ↦ one_ne_zero) = 1 :=
    ContMDiffMap.ext fun x ↦
      (smoothInv_apply (1 : C^∞⟮I, M; ℝ⟯) (fun _ ↦ one_ne_zero) x).trans inv_one
  rwa [hinv1, one_smul] at h1

/-- Equivalence for flux-form symmetry: for non-degenerate `Ω`, `u` is a flux-form symmetry of `B`
iff `L_u Ω = 0` and `[u, B] = 0`. -/
theorem isFluxFormSymmetric_iff_lieDeriv_volume_and_bracket_eq_zero
    {Ω : SmoothForm I M ℝ 3} (hΩ : IsTopFormNondegenerate Ω)
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    IsFluxFormSymmetric Ω B u ↔
      SmoothForm.lieDeriv u Ω = 0 ∧ (LieAlgebroid.tangent I M).bracket u B = 0 := by
  refine ⟨fun h ↦ ⟨h.lieDeriv_volumeForm, bracket_eq_zero_of_isFluxFormSymmetric hΩ h⟩,
    fun ⟨hLΩ, hbr⟩ ↦ ⟨?_, hLΩ⟩⟩
  rw [fluxForm_def, SmoothForm.lieDeriv_interior, hbr, SmoothForm.interior_zero_field,
    hLΩ, SmoothForm.interior_zero, add_zero]

/-- Every quasisymmetric field is weakly quasisymmetric: `L_u B^♭ = 0` and `[u, B] = 0` imply
`L_u |B|² = L_u (ι_B B^♭) = ι_{[u, B]} B^♭ + ι_B (L_u B^♭) = 0`. -/
theorem IsQuasisymmetric.isWeaklyQuasisymmetric
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {Ω : SmoothForm I M ℝ 3} (hΩ : IsTopFormNondegenerate Ω)
    {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (h : IsQuasisymmetric g Ω B u) :
    IsWeaklyQuasisymmetric g Ω B u where
  lieDeriv_fluxForm := h.lieDeriv_fluxForm
  lieDeriv_volumeForm := h.lieDeriv_volumeForm
  lieDeriv_bNormSq := by
    have hbr := bracket_eq_zero_of_isFluxFormSymmetric hΩ h.isFluxFormSymmetric
    have hint : (smoothMusicalFlat g B).interior B = SmoothForm.ofFunction (fieldNormSq g B) := by
      ext x v; rw [SmoothForm.interior_apply, smoothMusicalFlat_apply, SmoothForm.coe_ofFunction,
        RoughForm.ofFunction_apply, fieldNormSq_apply]; rfl
    rw [← hint, SmoothForm.lieDeriv_interior, hbr, SmoothForm.interior_zero_field,
      h.lieDeriv_bFlat, SmoothForm.interior_zero, add_zero]

/-- Gauge freedom of density-preserving symmetries: if `(u, ρ)` satisfies `L_u β = 0` and
`L_u (ρ Ω) = 0`, and `L_B g = 0`, then `ũ = u + (g / ρ) • B` also preserves `β` and `ρ Ω`. -/
theorem isDensityPreservingSymmetry_add_smul_field (hdim : Module.finrank ℝ E = 3)
    {Ω : SmoothForm I M ℝ 3} {B u : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {ρ g : C^∞⟮I, M; ℝ⟯} (hρ : ∀ x : M, ρ x ≠ 0) (hB : (fluxForm Ω B).IsClosed)
    (hg : SmoothForm.lieDeriv B (SmoothForm.ofFunction g) = 0)
    (hsym : IsDensityPreservingSymmetry Ω B u ρ) :
    IsDensityPreservingSymmetry Ω B (u + (g * smoothInv ρ hρ) • B) ρ := by
  set f : C^∞⟮I, M; ℝ⟯ := g * smoothInv ρ hρ
  have hL_beta : SmoothForm.lieDeriv (f • B) (fluxForm Ω B) = 0 := by
    rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed (f • B) hB,
      SmoothForm.interior_smul_contMDiffMap_field, fluxForm_def, SmoothForm.interior_self,
      smul_zero, map_zero]
  have hint_rhoΩ : (ρ • Ω).interior (f • B) = g • fluxForm Ω B := by
    rw [SmoothForm.interior_smul_contMDiffMap_field, SmoothForm.interior_smul_contMDiffMap,
      ← mul_smul]
    have hfr : f * ρ = g := by dsimp [f]; rw [mul_assoc, smoothInv_mul_self, mul_one]
    rw [hfr, fluxForm_def]
  have hd_gbeta : mextDerivₗ I 2 (g • fluxForm Ω B) = 0 := by
    have hLB_gΩ : SmoothForm.lieDeriv B (g • Ω) = 0 := by
      rw [SmoothForm.lieDeriv_smul_contMDiffMap,
        (isClosed_fluxForm_iff_lieDeriv_eq_zero hdim Ω B).mp hB,
        (lieDeriv_ofFunction_eq_zero_iff B g).mp hg, smul_zero, zero_smul, add_zero]
    rwa [SmoothForm.lieDeriv_eq_interior_mextDeriv_add B (g • Ω),
      smoothForm_four_eq_zero hdim (mextDerivₗ I 3 (g • Ω)), SmoothForm.interior_zero, zero_add,
      SmoothForm.interior_smul_contMDiffMap, ← fluxForm_def] at hLB_gΩ
  have hL_rhoΩ : SmoothForm.lieDeriv (f • B) (ρ • Ω) = 0 := by
    rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add (f • B) (ρ • Ω),
      smoothForm_four_eq_zero hdim (mextDerivₗ I 3 (ρ • Ω)), SmoothForm.interior_zero, zero_add,
      hint_rhoΩ, hd_gbeta]
  exact ⟨by rw [SmoothForm.lieDeriv_add_field, hsym.lieDeriv_fluxForm, hL_beta, add_zero],
    by rw [SmoothForm.lieDeriv_add_field, hsym.lieDeriv_densityVolume, hL_rhoΩ, add_zero]⟩

end LemmaOne

/-! ### Appendix Exterior-Algebra Identity `β = (ι_B ι_n Ω) ∧ dΨ` -/

section AppendixForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise evaluation of `λ = ι_B ι_n Ω` on a tangent vector `ε`: `ι_ε λ = Ω(n, B, ε)`. -/
theorem interior_lambda_eq_volume (Ω : SmoothForm I M ℝ 3)
    (B n : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ε : TangentSpace I x) :
    (transverseFluxOneForm Ω B n).1 x ![ε] = Ω.1 x ![n x, B x, ε] := by
  rw [transverseFluxOneForm_def, SmoothForm.interior_apply, SmoothForm.interior_apply]

/-- **Appendix exterior identity**: on a 3-manifold, if `ι_B dΨ = 0` and `ι_n dΨ = 1`, then
`β = λ ∧ dΨ` where `β = ι_B Ω` and `λ = ι_B ι_n Ω`. -/
theorem fluxForm_eq_wedge_mextDeriv [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (Ω : SmoothForm I M ℝ 3) (B n : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ψ : C^∞⟮I, M; ℝ⟯)
    (hBΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).interior B = 0)
    (hnΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).interior n = SmoothForm.ofFunction 1) :
    fluxForm Ω B = SmoothForm.wedge (transverseFluxOneForm Ω B n)
      (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)) := by
  set dΨ : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)
  have h4 : SmoothForm.wedge dΨ Ω = 0 := smoothForm_four_eq_zero hdim (SmoothForm.wedge dΨ Ω)
  have hΩ_decomp (x : M) (w : Fin 3 → TangentSpace I x) :
      Ω.1 x w = (SmoothForm.wedge dΨ (Ω.interior n)).1 x w := by
    have h0 : RoughForm.interior (F := ℝ) (k := 3) n (SmoothForm.wedge dΨ Ω).1 x w = 0 := by
      rw [h4, Submodule.coe_zero, RoughForm.interior_zero]; rfl
    rw [SmoothForm.coe_wedge, RoughForm.interior_wedge_apply] at h0
    have hn1 : RoughForm.interior (F := ℝ) (k := 0) n dΨ.1 x 0 = 1 := by
      have hx := congrArg (fun η : SmoothForm I M ℝ 0 ↦ η.1 x 0) hnΨ
      rwa [SmoothForm.coe_interior, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at hx
    have hterm1 : ((RoughForm.interior (F := ℝ) (k := 0) n dΨ.1).wedge Ω.1) x
        (w ∘ Fin.cast (by omega)) = Ω.1 x w := by
      rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply]
      have h0_arg (σ : Equiv.Perm (Fin 3)) :
          (fun i : Fin 0 ↦ (w ∘ Fin.cast (by omega)) (σ (Fin.castAdd 3 i))) = 0 :=
        Subsingleton.elim _ _
      simp_rw [h0_arg, hn1, ContinuousLinearMap.mul_apply', one_mul]
      have hperm (σ : Equiv.Perm (Fin 3)) :
          Equiv.Perm.sign σ • Ω.1 x (fun j ↦ (w ∘ Fin.cast (by omega)) (σ (Fin.natAdd 0 j))) =
            Ω.1 x w := by
        have hvec : (fun j ↦ (w ∘ Fin.cast (by omega)) (σ (Fin.natAdd 0 j))) = w ∘ σ := by
          ext j; simp
        rw [hvec]
        change Equiv.Perm.sign σ • (Ω.1 x).toAlternatingMap (w ∘ σ) = (Ω.1 x).toAlternatingMap w
        rw [(Ω.1 x).toAlternatingMap.map_perm, ← mul_smul, Int.units_mul_self, one_smul]
      rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_zero, Nat.cast_one,
        one_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 3)), one_mul]
    rw [hterm1, pow_one, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
    simpa only [SmoothForm.coe_wedge, SmoothForm.coe_interior] using h0
  ext x v
  rw [fluxForm_apply, hΩ_decomp x (Matrix.vecCons (B x) v),
    ← RoughForm.interior_apply (F := ℝ) (k := 2) B (SmoothForm.wedge dΨ (Ω.interior n)).1 x v,
    SmoothForm.coe_wedge, RoughForm.interior_wedge_apply]
  have hB0 : RoughForm.interior (F := ℝ) (k := 0) B dΨ.1 x = 0 := by
    have hx := congrArg (fun η : SmoothForm I M ℝ 0 ↦ η.1 x) hBΨ
    rwa [SmoothForm.coe_interior, Submodule.coe_zero, Pi.zero_apply] at hx
  have hterm1 : ((RoughForm.interior (F := ℝ) (k := 0) B dΨ.1).wedge (Ω.interior n).1) x
      (v ∘ Fin.cast (by omega)) = 0 := by
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply]; simp [hB0]
  rw [hterm1, zero_add, pow_one, neg_one_smul, ← SmoothForm.coe_interior, ← SmoothForm.coe_wedge,
    SmoothForm.wedge_comm]
  have hcast : (v ∘ Fin.cast (Nat.add_comm 1 1)) = v := by ext j; rfl
  rw [hcast, pow_one, neg_one_smul, neg_neg, transverseFluxOneForm_def]

/-- Pointwise evaluation of the wedge product `α ∧ η` of two 1-forms on `(v₀, v₁)`. -/
theorem wedge_one_one_apply (α η : SmoothForm I M ℝ 1) (x : M) (v : Fin 2 → TangentSpace I x) :
    (SmoothForm.wedge α η).1 x v =
      α.1 x ![v 0] * η.1 x ![v 1] - α.1 x ![v 1] * η.1 x ![v 0] := by
  rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_one]
  have h1 (f : Fin 1 → TangentSpace I x) : f = ![f 0] := by ext i; fin_cases i; rfl
  have ha0 (a : Fin 2) (σ : Equiv.Perm (Fin 1)) : Equiv.Perm.decomposeFin.symm (a, σ) 0 = a :=
    Equiv.Perm.decomposeFin_symm_apply_zero a σ
  simp [h1, ha0, smul_eq_mul]; ring

/-- Evaluating `β = ι_B Ω` on `(v₀, v₁)` with `dΨ(v₀) = 0` and `dΨ(v₁) = 1` equals `λ(v₀)`. -/
theorem fluxForm_apply_transverse_frame [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (Ω : SmoothForm I M ℝ 3) (B n : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Ψ : C^∞⟮I, M; ℝ⟯)
    (hBΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).interior B = 0)
    (hnΨ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).interior n = SmoothForm.ofFunction 1)
    (x : M) (v₀ v₁ : TangentSpace I x)
    (hv₀ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).1 x ![v₀] = 0)
    (hv₁ : (mextDerivₗ I 0 (SmoothForm.ofFunction Ψ)).1 x ![v₁] = 1) :
    (fluxForm Ω B).1 x ![v₀, v₁] = (transverseFluxOneForm Ω B n).1 x ![v₀] := by
  rw [fluxForm_eq_wedge_mextDeriv hdim Ω B n Ψ hBΨ hnΨ, wedge_one_one_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv₀, hv₁]; ring

end AppendixForms

/-! ### Intended-Domain Non-Vacuity Witnesses on `ℝ³` -/

section NonVacuity

/-- `i`-th coordinate projection on `Fin 3 → ℝ` as a smooth function. -/
noncomputable def stdCoordProj (i : Fin 3) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), (Fin 3 → ℝ); ℝ⟯ :=
  ⟨ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contMDiff⟩

/-- Pointwise evaluation of `stdCoordProj i`. -/
@[simp] theorem stdCoordProj_apply (i : Fin 3) (x : Fin 3 → ℝ) : stdCoordProj i x = x i := by rfl

private theorem mfderiv_stdCoordProj (i : Fin 3) (x : Fin 3 → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ⇑(stdCoordProj i) x v = (v : Fin 3 → ℝ) i := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hL : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) L x = L := (L.hasMFDerivAt (x := x)).mfderiv
  change mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) L x v = (v : Fin 3 → ℝ) i; rw [hL]; rfl

/-- Standard Euclidean volume 3-form `dx ∧ dy ∧ dz` on `Fin 3 → ℝ`. -/
noncomputable def stdEuclideanVolumeForm : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ 3 :=
  SmoothForm.wedge
    (SmoothForm.wedge
      (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (stdCoordProj 0)))
      (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (stdCoordProj 1))))
    (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (stdCoordProj 2)))

private theorem wedge_one_one_one_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (θ₀ θ₁ θ₂ : SmoothForm I M ℝ 1) (x : M) (v : Fin 3 → TangentSpace I x) :
    (SmoothForm.wedge (SmoothForm.wedge θ₀ θ₁) θ₂).1 x v =
      θ₀.1 x ![v 0] * θ₁.1 x ![v 1] * θ₂.1 x ![v 2] -
      θ₀.1 x ![v 0] * θ₁.1 x ![v 2] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 1] * θ₁.1 x ![v 0] * θ₂.1 x ![v 2] +
      θ₀.1 x ![v 1] * θ₁.1 x ![v 2] * θ₂.1 x ![v 0] +
      θ₀.1 x ![v 2] * θ₁.1 x ![v 0] * θ₂.1 x ![v 1] -
      θ₀.1 x ![v 2] * θ₁.1 x ![v 1] * θ₂.1 x ![v 0] := by
  have hw11 := wedge_one_one_apply θ₀ θ₁ x
  rw [SmoothForm.wedge_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_one]
  have h2 (f : Fin 2 → TangentSpace I x) : f = ![f 0, f 1] := by ext i; fin_cases i <;> rfl
  have h1 (f : Fin 1 → TangentSpace I x) : f = ![f 0] := by ext i; fin_cases i; rfl
  have hb1 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) : Equiv.Perm.decomposeFin.symm (a, σ) 1 =
      (Equiv.swap 0 a) (σ 0).succ := Equiv.Perm.decomposeFin_symm_apply_succ σ a 0
  have hb2 (a : Fin 3) (σ : Equiv.Perm (Fin 2)) : Equiv.Perm.decomposeFin.symm (a, σ) 2 =
      (Equiv.swap 0 a) (σ 1).succ := Equiv.Perm.decomposeFin_symm_apply_succ σ a 1
  simp [h2, h1, hw11, Equiv.Perm.decomposeFin_symm_apply_zero, hb1, hb2,
    show (Equiv.swap (0 : Fin 3) 1) 2 = 2 from rfl,
    show (Equiv.swap (0 : Fin 3) 2) 1 = 1 from rfl, smul_eq_mul]; ring

/-- `stdEuclideanVolumeForm` evaluates on three tangent vectors to their `3 × 3` determinant. -/
theorem stdEuclideanVolumeForm_apply (x : Fin 3 → ℝ)
    (v : Fin 3 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    stdEuclideanVolumeForm.1 x v =
      Matrix.det (Matrix.of fun i j : Fin 3 ↦ (v j : Fin 3 → ℝ) i) := by
  unfold stdEuclideanVolumeForm; rw [wedge_one_one_one_apply]
  simp only [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
    mfderiv_stdCoordProj, Matrix.det_fin_three, Matrix.of_apply]

/-- `stdEuclideanVolumeForm` is non-degenerate everywhere on `Fin 3 → ℝ`. -/
theorem isTopFormNondegenerate_stdEuclideanVolumeForm :
    IsTopFormNondegenerate stdEuclideanVolumeForm := by
  intro x w hw
  have h0 : stdEuclideanVolumeForm.1 x ![w, Pi.single 1 1, Pi.single 2 1] = 0 := hw _
  have h1 : stdEuclideanVolumeForm.1 x ![w, Pi.single 2 1, Pi.single 0 1] = 0 := hw _
  have h2 : stdEuclideanVolumeForm.1 x ![w, Pi.single 0 1, Pi.single 1 1] = 0 := hw _
  rw [stdEuclideanVolumeForm_apply, Matrix.det_fin_three] at h0 h1 h2
  have hw0 : (w : Fin 3 → ℝ) 0 = 0 := by simpa using h0
  have hw1 : (w : Fin 3 → ℝ) 1 = 0 := by simpa using h1
  have hw2 : (w : Fin 3 → ℝ) 2 = 0 := by simpa using h2
  funext i; fin_cases i <;> [exact hw0; exact hw1; exact hw2]

/-- Smoothness of a Euclidean vector field on `Fin 3 → ℝ` viewed as a tangent-bundle section. -/
theorem contMDiff_euclid_vectorField
    (s : ∀ x : Fin 3 → ℝ, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x)
    (hs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x ↦ (s x : Fin 3 → ℝ))) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk (F := Fin 3 → ℝ) x (s x)) := by
  intro x₀; rw [Bundle.contMDiffAt_section_iff]
  simpa [TangentBundle.trivializationAt_apply, chartAt_self_eq,
    fderivWithin_univ, fderiv_fun_id] using hs x₀

private noncomputable def stdDotCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ ∑ i : Fin 3, v i * w i
          map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext w; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }

private noncomputable def stdDotAt (b : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) b →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℝ) b →L[ℝ] ℝ := stdDotCLM

/-- Standard Euclidean Riemannian metric on `Fin 3 → ℝ`. -/
noncomputable def stdEuclideanMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
      (fun x : Fin 3 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) where
  inner := stdDotAt
  symm _ v w := show ∑ i : Fin 3, (v : Fin 3 → ℝ) i * (w : Fin 3 → ℝ) i =
      ∑ i : Fin 3, (w : Fin 3 → ℝ) i * (v : Fin 3 → ℝ) i from
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  pos _ v hv := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i,
      mul_self_pos.mpr hi⟩
  isVonNBounded _ := by
    refine (NormedSpace.isVonNBounded_ball (𝕜 := ℝ) (E := Fin 3 → ℝ) (1 : ℝ)).subset ?_
    intro v hv; change v ∈ Metric.ball (0 : Fin 3 → ℝ) (1 : ℝ)
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]; intro i
    have hlt : v i * v i < 1 := lt_of_le_of_lt
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)) hv
    rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one, sq]; exact hlt
  contMDiff x₀ := by
    rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
    have hin : (fun x : Fin 3 → ℝ ↦ ContinuousLinearMap.inCoordinates
        (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ))
        ((Fin 3 → ℝ) →L[ℝ] ℝ) (fun y : Fin 3 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y →L[ℝ] ℝ)
        x₀ x x₀ x (stdDotAt x)) = fun _ ↦ stdDotCLM := by
      funext x
      have hx : x ∈ (trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; trivial
      have htriv : trivializationAt ℝ (fun _ : Fin 3 → ℝ ↦ ℝ) x₀ =
          Bundle.Trivial.trivialization (Fin 3 → ℝ) ℝ := Bundle.Trivial.eq_trivialization _ ℝ _
      have hxr : x ∈ (trivializationAt ℝ (fun _ : Fin 3 → ℝ ↦ ℝ) x₀).baseSet := by
        rw [htriv]; trivial
      have hsymm (u : Fin 3 → ℝ) :
          (trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).symm x u =
            (u : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) := by
        have h1 : @Eq (Fin 3 → ℝ) ((trivializationAt (Fin 3 → ℝ)
            (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).toOpenPartialHomeomorph.symm (x, u)).2 u := by
          simpa [-Trivialization.apply_symm_apply] using congrArg Prod.snd
            ((trivializationAt (Fin 3 → ℝ) (TangentSpace 𝓘(ℝ, Fin 3 → ℝ)) x₀).apply_symm_apply
              (x := (x, u)) ⟨hx, Set.mem_univ u⟩)
        rw [Trivialization.symm_apply _ hx]; exact h1
      ext v w
      rw [inCoordinates_apply_eq₂ hx hx hxr, Trivialization.coe_linearMapAt_of_mem _ hxr,
        hsymm v, hsymm w]
      simp only [htriv, Bundle.Trivial.trivialization_apply, stdDotAt]; rfl
    rw [hin]; exact contMDiffAt_const

/-- Pointwise inner product formula for `stdEuclideanMetric`. -/
@[simp] theorem stdEuclideanMetric_inner (x : Fin 3 → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x) :
    stdEuclideanMetric.inner x v w = ∑ i : Fin 3, (v : Fin 3 → ℝ) i * (w : Fin 3 → ℝ) i := by rfl

private theorem mextDeriv_eq_zero_of_const_euclid {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ k)
    (hconst : ∀ y : Fin 3 → ℝ, φ.1 y = φ.1 (0 : Fin 3 → ℝ)) :
    mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) k φ = 0 := by
  ext x v; rw [mextDerivₗ_apply, funext hconst]
  exact DFunLike.congr_fun (congrFun (mextDeriv_const (φ.1 (0 : Fin 3 → ℝ))) x) v

private theorem lieDeriv_eq_zero_of_const_euclid {k : ℕ}
    (φ : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ℝ (k + 1))
    (X : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
      (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯)
    (hφ : ∀ y : Fin 3 → ℝ, φ.1 y = φ.1 (0 : Fin 3 → ℝ))
    (hX : ∀ y : Fin 3 → ℝ, (X y : Fin 3 → ℝ) = (X (0 : Fin 3 → ℝ) : Fin 3 → ℝ)) :
    SmoothForm.lieDeriv X φ = 0 := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    mextDeriv_eq_zero_of_const_euclid φ hφ, SmoothForm.interior_zero, zero_add]
  refine mextDeriv_eq_zero_of_const_euclid (φ.interior X) fun y ↦ ?_; ext v
  change (φ.interior X).1 y v =
    (φ.interior X).1 (0 : Fin 3 → ℝ) (v : Fin k → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))
  rw [SmoothForm.interior_apply φ X y v,
    SmoothForm.interior_apply φ X (0 : Fin 3 → ℝ)
      (v : Fin k → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))]
  have hvec : (Matrix.vecCons (X y) v : Fin (k + 1) → Fin 3 → ℝ) =
      Matrix.vecCons (X (0 : Fin 3 → ℝ))
        (v : Fin k → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ)) := by
    ext i j; exact Fin.cases (congrFun (hX y) j) (fun _ ↦ rfl) i
  rw [hφ y]; exact congrArg (fun u ↦ φ.1 (0 : Fin 3 → ℝ) u) hvec

/-- Intended-domain inhabitation check: on `Fin 3 → ℝ` with `stdEuclideanVolumeForm`, `B = (0,1,0)`,
`u = (0, 0, exp x)`, and `ρ = exp (-x)` jointly satisfy `IsDensityPreservingSymmetry`, so Lemma 1
yields `[u, ρ⁻¹ • B] = 0`. -/
theorem nonvacuity_densityPreservingSymmetry_example :
    let B : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![0, 1, 0], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![0, 1, 0] : Fin 3 → ℝ)))⟩
    let uVec : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun x ↦ ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2 (Real.exp (stdCoordProj 0 x))
    let u : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨uVec, contMDiff_euclid_vectorField uVec
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2).contMDiff.comp
          ((Real.contDiff_exp (n := ∞)).contMDiff.comp (stdCoordProj 0).contMDiff))⟩
    let ρ : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), (Fin 3 → ℝ); ℝ⟯ :=
      ⟨fun x ↦ Real.exp (-stdCoordProj 0 x),
        (Real.contDiff_exp (n := ∞)).contMDiff.comp (stdCoordProj 0).contMDiff.neg⟩
    IsDensityPreservingSymmetry stdEuclideanVolumeForm B u ρ ∧
      (LieAlgebroid.tangent 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).bracket u
        (smoothInv ρ (fun x ↦ Real.exp_ne_zero (-stdCoordProj 0 x)) • B) = 0 := by
  intro B uVec u ρ
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  have hρ : ∀ x : Fin 3 → ℝ, ρ x ≠ 0 := fun x ↦ Real.exp_ne_zero (-stdCoordProj 0 x)
  have hsym : IsDensityPreservingSymmetry stdEuclideanVolumeForm B u ρ := by
    refine ⟨?_, ?_⟩
    · have hβ_closed : (fluxForm stdEuclideanVolumeForm B).IsClosed := by
        rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
        refine mextDeriv_eq_zero_of_const_euclid _ fun y ↦ ContinuousAlternatingMap.ext fun w ↦
          ((fluxForm_apply stdEuclideanVolumeForm B y w).trans
            (stdEuclideanVolumeForm_apply y _)).trans
            ((fluxForm_apply stdEuclideanVolumeForm B 0 w).trans
              (stdEuclideanVolumeForm_apply 0 _)).symm
      rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed u hβ_closed]
      let fExp : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), (Fin 3 → ℝ); ℝ⟯ :=
        ⟨fun x ↦ Real.exp (stdCoordProj 0 x),
          (Real.contDiff_exp (n := ∞)).contMDiff.comp (stdCoordProj 0).contMDiff⟩
      have hiβ : (fluxForm stdEuclideanVolumeForm B).interior u =
          mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction fExp) := by
        ext y w; have hw : w = ![w 0] := by ext i; fin_cases i; rfl
        rw [SmoothForm.interior_apply, fluxForm_apply, stdEuclideanVolumeForm_apply,
          mextDerivₗ_apply, SmoothForm.coe_ofFunction, hw, mextDeriv_ofFunction_apply,
          show mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) (fExp : (Fin 3 → ℝ) → ℝ) y =
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp (stdCoordProj 0 y)).comp
              (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ⇑(stdCoordProj 0) y) from
            mfderiv_comp y ((Real.contDiff_exp (n := ∞)).contMDiff.mdifferentiable (by simp) _)
              ((stdCoordProj 0).contMDiff.mdifferentiable (by simp) y)]
        change (Matrix.of fun i j ↦ ![![0, 1, 0], uVec y, w 0] j i).det =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp (stdCoordProj 0 y)
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ⇑(stdCoordProj 0) y (w 0))
        rw [mfderiv_stdCoordProj,
          ((Real.hasDerivAt_exp (stdCoordProj 0 y)).hasFDerivAt.hasMFDerivAt).mfderiv]
        change (Matrix.of fun i j ↦ ![![0, 1, 0], uVec y, w 0] j i).det =
          (w 0 : Fin 3 → ℝ) 0 * Real.exp (stdCoordProj 0 y)
        simp [uVec, Matrix.det_fin_three]
      rw [hiβ]; exact LinearMap.congr_fun
        (mextDerivₗ_comp_mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0) (SmoothForm.ofFunction fExp)
    · rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add u (ρ • stdEuclideanVolumeForm),
        smoothForm_four_eq_zero hdim (mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 3 (ρ • stdEuclideanVolumeForm)),
        SmoothForm.interior_zero, zero_add]
      refine mextDeriv_eq_zero_of_const_euclid _ fun y ↦ ?_; ext w
      have hpt (z : Fin 3 → ℝ) (w' : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) z) :
          ((ρ • stdEuclideanVolumeForm).interior u).1 z w' =
            Real.exp (-z 0) * Matrix.det (Matrix.of fun i j : Fin 3 ↦
              (Matrix.vecCons (uVec z) w' j : Fin 3 → ℝ) i) := by
        rw [SmoothForm.interior_apply, SmoothForm.smul_contMDiffMap_apply,
          stdEuclideanVolumeForm_apply]; simp [ρ, stdCoordProj_apply]; rfl
      change ((ρ • stdEuclideanVolumeForm).interior u).1 y w =
        ((ρ • stdEuclideanVolumeForm).interior u).1 (0 : Fin 3 → ℝ) _
      rw [hpt y w, hpt 0 (w : Fin 2 → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) (0 : Fin 3 → ℝ))]
      suffices Real.exp (-y 0) * (w 0 0 * w 1 1 * Real.exp (y 0) -
          w 1 0 * w 0 1 * Real.exp (y 0)) = w 0 0 * w 1 1 - w 1 0 * w 0 1 by
        simpa [uVec, stdCoordProj_apply, Matrix.det_fin_three] using this
      linear_combination (w 0 0 * w 1 1 - w 1 0 * w 0 1) *
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] :
          Real.exp (-y 0) * Real.exp (y 0) = 1)
  exact ⟨hsym,
    lemma1_bracket_div_density_eq_zero isTopFormNondegenerate_stdEuclideanVolumeForm hρ hsym⟩

/-- Intended-domain inhabitation check: on `Fin 3 → ℝ` with `stdEuclideanMetric` and
`stdEuclideanVolumeForm`, the constant linearly independent vector fields `B = (0, 1, 0)` and
`u = (0, 0, 1)` jointly satisfy `IsQuasisymmetric` and `IsWeaklyQuasisymmetric`. -/
theorem nonvacuity_quasisymmetric_example :
    let B : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![0, 1, 0], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![0, 1, 0] : Fin 3 → ℝ)))⟩
    let u : Cₛ^∞⟮𝓘(ℝ, Fin 3 → ℝ); Fin 3 → ℝ,
        (TangentSpace 𝓘(ℝ, Fin 3 → ℝ) : (Fin 3 → ℝ) → Type _)⟯ :=
      ⟨fun _ ↦ ![0, 0, 1], contMDiff_euclid_vectorField _
        (contMDiff_const (c := (![0, 0, 1] : Fin 3 → ℝ)))⟩
    (∀ x : Fin 3 → ℝ, LinearIndependent ℝ ![B x, u x]) ∧
      IsQuasisymmetric stdEuclideanMetric stdEuclideanVolumeForm B u ∧
      IsWeaklyQuasisymmetric stdEuclideanMetric stdEuclideanVolumeForm B u := by
  intro B u
  have hli : ∀ x : Fin 3 → ℝ, LinearIndependent ℝ ![B x, u x] := by
    intro x; rw [Fintype.linearIndependent_iff]; intro c hc i
    have h1 := congrFun hc 1; have h2 := congrFun hc 2; rw [Fin.sum_univ_two] at h1 h2
    change c 0 * (1 : ℝ) + c 1 * (0 : ℝ) = 0 at h1
    change c 0 * (0 : ℝ) + c 1 * (1 : ℝ) = 0 at h2; fin_cases i <;> dsimp <;> linarith
  have hqs : IsQuasisymmetric stdEuclideanMetric stdEuclideanVolumeForm B u := ⟨
    lieDeriv_eq_zero_of_const_euclid _ u (fun y ↦ ContinuousAlternatingMap.ext fun w ↦
      ((fluxForm_apply stdEuclideanVolumeForm B y w).trans
        (stdEuclideanVolumeForm_apply y _)).trans
        ((fluxForm_apply stdEuclideanVolumeForm B 0 w).trans
          (stdEuclideanVolumeForm_apply 0 _)).symm) fun _ ↦ rfl,
    lieDeriv_eq_zero_of_const_euclid _ u (fun y ↦ ContinuousAlternatingMap.ext fun w ↦
      (stdEuclideanVolumeForm_apply y w).trans (stdEuclideanVolumeForm_apply 0 w).symm)
      fun _ ↦ rfl,
    lieDeriv_eq_zero_of_const_euclid _ u (fun y ↦ ContinuousAlternatingMap.ext fun w ↦
      ((smoothMusicalFlat_apply stdEuclideanMetric B y w).trans
        (stdEuclideanMetric_inner y (B y) (w 0))).trans
        ((smoothMusicalFlat_apply stdEuclideanMetric B 0 w).trans
          (stdEuclideanMetric_inner 0 (B 0) (w 0))).symm) fun _ ↦ rfl⟩
  exact ⟨hli, hqs, hqs.isWeaklyQuasisymmetric isTopFormNondegenerate_stdEuclideanVolumeForm⟩

end NonVacuity

end Papers.arxiv_2510_01957
