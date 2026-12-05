module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Papers.arxiv_2503_22457.JointSpectrum
public import Papers.arxiv_2503_22457.ScalarAlmostPeriodic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Gain Frameworks, Orbit Matrices, RUM Spectrum, and $\chi$-Symmetric Vectors

For a discrete additive abelian symmetry group $\Gamma$, a $\Gamma$-gain framework
$\mathcal{G}_0 = (G_0, m, \varphi, \tau)$ consists of a directed multigraph $G_0 = (V_0, E_0)$,
edge gains $m : E_0 \to \Gamma$, edge operators $\varphi_e \in B(X, Y)$, and an affine isometric
action $\tau : \Gamma \to \mathrm{Isom}(X)$. To each character $\chi \in \widehat{\Gamma}$
corresponds an orbit matrix $O_{\mathcal{G}_0}(\chi) : X^{V_0} \to Y^{E_0}$ whose nontrivial
kernels define the Rigid Unit Mode (RUM) spectrum $\Omega(\mathcal{G}_0)$.

This module formalizes under standard Lean axioms the orbit matrix entries and two
$\mathbb{Z}_n$-gain examples (loops and parallel edges), the inclusion of joint spectral points in
the RUM spectrum and the resulting spectral cardinality bounds, the bounded gain framework
operator $\tilde{C}(\mathcal{G}_0)$ together with its intertwining and orbit-matrix identities,
the linear independence of $\chi$-symmetric vectors with distinct characters, and the
characterization of the translation space $Z_{\mathcal{G}_0}$ as the linear span of joint spectral
$\chi$-symmetric vectors.

## Main declarations

- `dτTuple`, `GainFramework`, `GainFramework.orbitMatrixEntry`, `GainFramework.orbitMatrix`,
  `GainFramework.orbitMatrix_apply_eq_sum_orbitMatrixEntry`
- `zmodChar`, `zmodLoopsGraph`, `zmodLoopsGainFramework`, `zmodParallelGraph`,
  `zmodParallelGainFramework`
- `GainFramework.rumSpectrum`, `constVec`,
  `GainFramework.constVec_mem_ker_orbitMatrix_jointSpectralChar`,
  `GainFramework.jointSpectralPoints_subset_rumSpectrum`, `GainFramework.rumSpectrum_nonempty`,
  `GainFramework.encard_spectrum_dτCLM_le_encard_jointSpectrum`,
  `GainFramework.encard_jointSpectrum_le_encard_rumSpectrum`
- `GainFramework.gainFrameworkOp`, `GainFramework.IsBoundedInfinitesimalFlex`,
  `GainFramework.boundedInfinitesimalFlexSubmodule`,
  `GainFramework.isIntertwiner_gainFrameworkOp`,
  `GainFramework.gainFrameworkOp_twistIso_charTensor`
- `GainFramework.chiSymVec`, `GainFramework.IsChiSymFlex`,
  `GainFramework.isChiSymFlex_iff_mem_rumSpectrum_and_ker`, `linearIndependent_characters`,
  `linearIndependent_charTensor`, `GainFramework.linearIndependent_chiSymVec`,
  `GainFramework.not_finite_boundedInfinitesimalFlexSubmodule_of_infinite_rumSpectrum`
- `GainFramework.IsJointSpectralChiSymVec`,
  `GainFramework.isChiSymFlex_jointSpectralChar_constVec`,
  `GainFramework.chiSymVec_jointSpectralChar_constVec_apply`, `translationVec`,
  `GainFramework.IsTranslation`, `GainFramework.translationSubmodule`,
  `GainFramework.span_isJointSpectralChiSymVec_eq_translationSubmodule`,
  `GainFramework.isJointSpectralChiSymVec_of_isTranslation_chiSymVec`

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Section 2.3, Figure 1, Example 2.6, Example 2.7, lines 355–453: `GainFramework`,
  `GainFramework.orbitMatrixEntry`,
  `GainFramework.orbitMatrix`, `GainFramework.orbitMatrix_apply_eq_sum_orbitMatrixEntry`,
  `zmodChar`, `zmodLoopsGraph`, `zmodLoopsGainFramework`, `zmodParallelGraph`,
  `zmodParallelGainFramework`, and their orbit-matrix formulas.
- Section 2.4, Theorem 2.8, Corollary 2.9, lines 455–496:
  `GainFramework.rumSpectrum`, `constVec`,
  `GainFramework.constVec_mem_ker_orbitMatrix_jointSpectralChar`,
  `GainFramework.jointSpectralPoints_subset_rumSpectrum`, `GainFramework.rumSpectrum_nonempty`,
  `GainFramework.encard_spectrum_dτCLM_le_encard_jointSpectrum`,
  `GainFramework.encard_jointSpectrum_le_encard_rumSpectrum`.
- Section 2.5, Proposition 2.10, Proposition 2.11, lines 501–557: `GainFramework.gainFrameworkOp`,
  `GainFramework.IsBoundedInfinitesimalFlex`, `GainFramework.boundedInfinitesimalFlexSubmodule`,
  `GainFramework.gainFrameworkOp_comp_twistIso_apply`,
  `GainFramework.isIntertwiner_gainFrameworkOp`,
  `GainFramework.gainFrameworkOp_twistIso_charTensor`.
- Section 2.6, Lemma 2.12, Proposition 2.13, Corollary 2.14, lines 566–617:
  `GainFramework.chiSymVec`, `GainFramework.IsChiSymFlex`,
  `GainFramework.isChiSymFlex_iff_mem_rumSpectrum_and_ker`, `linearIndependent_characters`,
  `linearIndependent_charTensor`, `GainFramework.linearIndependent_chiSymVec`,
  `GainFramework.not_finite_boundedInfinitesimalFlexSubmodule_of_infinite_rumSpectrum`.
- Section 2.7, Lemma 2.16, Theorem 2.17,
  lines 623–658: `GainFramework.IsJointSpectralChiSymVec`,
  `GainFramework.isChiSymFlex_jointSpectralChar_constVec`,
  `GainFramework.chiSymVec_jointSpectralChar_constVec_apply`, `translationVec`,
  `GainFramework.IsTranslation`, `GainFramework.translationSubmodule`,
  `GainFramework.finrank_translationSubmodule`,
  `GainFramework.span_isJointSpectralChiSymVec_eq_translationSubmodule`,
  `GainFramework.mem_jointSpectralPoints_of_isTranslation_chiSymVec`,
  `GainFramework.isJointSpectralChiSymVec_of_isTranslation_chiSymVec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction ComplexConjugate Function Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2503_22457

/-- The $n$-tuple of commuting unitary operators $(d\tau(\gamma_1), \dots, d\tau(\gamma_n))$. -/
abbrev dτTuple {Γ X : Type*} [AddCommGroup Γ] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)) {n : ℕ} (γs : Fin n → Γ) :
    Fin n → (X →L[ℂ] X) :=
  fun j ↦ dτCLM τ (γs j)

/-! ### Section 2.3: Gain frameworks and orbit matrices -/

/-- A $\Gamma$-gain framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$ over a directed multigraph
$G_0 = (V_0, E_0)$ with gains $m : E_0 \to \Gamma$, edge operators $\varphi_e \in B(X, Y)$, and
affine isometric action $\tau : \Gamma \to \mathrm{Isom}(X)$. -/
structure GainFramework (Γ V₀ E₀ X Y : Type*) [AddCommGroup Γ]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] where
  /-- The underlying directed multigraph $G_0 = (V_0, E_0)$. -/
  G₀ : DirectedMultigraph V₀ E₀
  /-- The gain assignment $m : E_0 \to \Gamma$ on directed edges. -/
  m : E₀ → Γ
  /-- The family of bounded linear edge operators $\varphi_e : X \to Y$. -/
  φ : E₀ → (X →L[ℂ] Y)
  /-- The affine isometric symmetry representation $\tau : \Gamma \to \mathrm{Isom}(X)$. -/
  τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℂ] X)

private lemma norm_piLp2_le_sqrt_sum_mul {E₀ Y : Type*} [NormedAddCommGroup Y] [Fintype E₀]
    (y : PiLp 2 (fun _ : E₀ ↦ Y)) (c : E₀ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hy : ∀ e : E₀, ‖y e‖ ≤ c e * M) :
    ‖y‖ ≤ Real.sqrt (∑ e : E₀, (c e) ^ 2) * M := by
  have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (∑ e : E₀, (c e) ^ 2) * M) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun e _ ↦ sq_nonneg (c e)), Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy e) 2
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM)

section OrbitMatrix

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The $(e, w)$-entry $o_{e, w} \in B(X, Y)$ of the orbit matrix $O_{\mathcal{G}_0}(\chi)$,
treating loop edges ($s(e) = r(e)$) and non-loop edges ($s(e) \neq r(e)$) according to Section 2.3.
-/
def GainFramework.orbitMatrixEntry [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    (e : E₀) (w : V₀) : X →L[ℂ] Y :=
  if 𝒢₀.G₀.src e = 𝒢₀.G₀.tgt e then
    if w = 𝒢₀.G₀.src e then
      (𝒢₀.φ e).comp (ContinuousLinearMap.id ℂ X -
        (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) • dτCLM 𝒢₀.τ (𝒢₀.m e))
    else 0
  else
    if w = 𝒢₀.G₀.src e then
      𝒢₀.φ e
    else if w = 𝒢₀.G₀.tgt e then
      -((χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) • ((𝒢₀.φ e).comp (dτCLM 𝒢₀.τ (𝒢₀.m e))))
    else 0

theorem GainFramework.orbitMatrixEntry_def [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    (e : E₀) (w : V₀) :
    𝒢₀.orbitMatrixEntry χ e w =
      if 𝒢₀.G₀.src e = 𝒢₀.G₀.tgt e then
        if w = 𝒢₀.G₀.src e then
          (𝒢₀.φ e).comp (ContinuousLinearMap.id ℂ X -
            (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) • dτCLM 𝒢₀.τ (𝒢₀.m e))
        else 0
      else
        if w = 𝒢₀.G₀.src e then
          𝒢₀.φ e
        else if w = 𝒢₀.G₀.tgt e then
          -((χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) • ((𝒢₀.φ e).comp (dτCLM 𝒢₀.τ (𝒢₀.m e))))
        else 0 := by rfl

theorem GainFramework.orbitMatrixEntry_loop_eq [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    {e : E₀} {w : V₀} (hloop : 𝒢₀.G₀.src e = 𝒢₀.G₀.tgt e) (hw : w = 𝒢₀.G₀.src e) :
    𝒢₀.orbitMatrixEntry χ e w =
      (𝒢₀.φ e).comp (ContinuousLinearMap.id ℂ X -
        (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) • dτCLM 𝒢₀.τ (𝒢₀.m e)) := by
  simp [orbitMatrixEntry_def, hloop, hw]

theorem GainFramework.orbitMatrixEntry_loop_ne [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    {e : E₀} {w : V₀} (hloop : 𝒢₀.G₀.src e = 𝒢₀.G₀.tgt e) (hw : w ≠ 𝒢₀.G₀.src e) :
    𝒢₀.orbitMatrixEntry χ e w = 0 := by
  have hw' : w ≠ 𝒢₀.G₀.tgt e := hloop ▸ hw
  simp [orbitMatrixEntry_def, hloop, hw']

theorem GainFramework.orbitMatrixEntry_nonloop_src [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    {e : E₀} (hnl : 𝒢₀.G₀.src e ≠ 𝒢₀.G₀.tgt e) :
    𝒢₀.orbitMatrixEntry χ e (𝒢₀.G₀.src e) = 𝒢₀.φ e := by
  simp [orbitMatrixEntry_def, hnl]

theorem GainFramework.orbitMatrixEntry_nonloop_tgt [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    {e : E₀} (hnl : 𝒢₀.G₀.src e ≠ 𝒢₀.G₀.tgt e) :
    𝒢₀.orbitMatrixEntry χ e (𝒢₀.G₀.tgt e) =
      -((χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) • ((𝒢₀.φ e).comp (dτCLM 𝒢₀.τ (𝒢₀.m e)))) := by
  simp [orbitMatrixEntry_def, hnl, Ne.symm hnl]

theorem GainFramework.orbitMatrixEntry_nonloop_ne [TopologicalSpace Γ] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    {e : E₀} {w : V₀} (hnl : 𝒢₀.G₀.src e ≠ 𝒢₀.G₀.tgt e)
    (hs : w ≠ 𝒢₀.G₀.src e) (ht : w ≠ 𝒢₀.G₀.tgt e) :
    𝒢₀.orbitMatrixEntry χ e w = 0 := by
  simp [orbitMatrixEntry_def, hnl, hs, ht]

/-- The orbit matrix $O_{\mathcal{G}_0}(\chi) : X^{V_0} \to Y^{E_0}$ viewed as a bounded linear
operator on $\ell^2$ direct sums. -/
def GainFramework.orbitMatrix [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ)) :
    PiLp 2 (fun _ : V₀ ↦ X) →L[ℂ] PiLp 2 (fun _ : E₀ ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ WithLp.toLp 2 fun e ↦
        𝒢₀.φ e (a (𝒢₀.G₀.src e) -
          (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
            dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e)))
      map_add' := fun a b ↦ by
        ext e
        simp only [PiLp.add_apply, map_add, smul_add, add_sub_add_comm]
      map_smul' := fun c a ↦ by
        ext e
        simp only [PiLp.smul_apply, RingHom.id_apply, map_smul]
        rw [smul_comm (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) c, ← smul_sub, map_smul] }
    (Real.sqrt (∑ e : E₀, (2 * ‖𝒢₀.φ e‖) ^ 2))
    (fun a ↦ by
      refine norm_piLp2_le_sqrt_sum_mul _ (fun e ↦ 2 * ‖𝒢₀.φ e‖) ‖a‖ (norm_nonneg a) fun e ↦ ?_
      change ‖𝒢₀.φ e (a (𝒢₀.G₀.src e) -
        (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
          dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e)))‖ ≤ 2 * ‖𝒢₀.φ e‖ * ‖a‖
      calc
        ‖𝒢₀.φ e (a (𝒢₀.G₀.src e) -
            (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
              dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e)))‖
          ≤ ‖𝒢₀.φ e‖ * ‖a (𝒢₀.G₀.src e) -
              (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
                dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e))‖ :=
            (𝒢₀.φ e).le_opNorm _
        _ ≤ ‖𝒢₀.φ e‖ * (‖a (𝒢₀.G₀.src e)‖ +
              ‖(χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
                dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e))‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ = ‖𝒢₀.φ e‖ * (‖a (𝒢₀.G₀.src e)‖ + ‖a (𝒢₀.G₀.tgt e)‖) := by
            rw [norm_smul, Circle.norm_coe, one_mul, LinearIsometryEquiv.norm_map]
        _ ≤ ‖𝒢₀.φ e‖ * (‖a‖ + ‖a‖) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (PiLp.norm_apply_le a _) (PiLp.norm_apply_le a _)) (norm_nonneg _)
        _ = 2 * ‖𝒢₀.φ e‖ * ‖a‖ := by ring)

theorem GainFramework.orbitMatrix_def [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.orbitMatrix χ a = WithLp.toLp 2 fun e ↦
      𝒢₀.φ e (a (𝒢₀.G₀.src e) -
        (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
          dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e))) := by rfl

@[simp, grind =]
theorem GainFramework.orbitMatrix_apply [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    (a : PiLp 2 (fun _ : V₀ ↦ X)) (e : E₀) :
    𝒢₀.orbitMatrix χ a e =
      𝒢₀.φ e (a (𝒢₀.G₀.src e) -
        (χ (Multiplicative.ofAdd (𝒢₀.m e)) : ℂ) •
          dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (a (𝒢₀.G₀.tgt e))) := by rfl

theorem GainFramework.orbitMatrix_apply_eq_sum_orbitMatrixEntry
    [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀] [DecidableEq V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) (χ : PontryaginDual (Multiplicative Γ))
    (a : PiLp 2 (fun _ : V₀ ↦ X)) (e : E₀) :
    𝒢₀.orbitMatrix χ a e = ∑ w : V₀, 𝒢₀.orbitMatrixEntry χ e w (a w) := by
  by_cases hloop : 𝒢₀.G₀.src e = 𝒢₀.G₀.tgt e
  · rw [Finset.sum_eq_single (𝒢₀.G₀.src e)]
    · rw [𝒢₀.orbitMatrixEntry_loop_eq χ hloop rfl, 𝒢₀.orbitMatrix_apply]
      simp [hloop, dτCLM_apply]
    · intro w _ hw
      rw [𝒢₀.orbitMatrixEntry_loop_ne χ hloop hw, zero_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_add (𝒢₀.G₀.src e) (𝒢₀.G₀.tgt e) hloop]
    · rw [𝒢₀.orbitMatrixEntry_nonloop_src χ hloop, 𝒢₀.orbitMatrixEntry_nonloop_tgt χ hloop,
        𝒢₀.orbitMatrix_apply]
      simp [dτCLM_apply, sub_eq_add_neg]
    · intro w _ hws
      rw [𝒢₀.orbitMatrixEntry_nonloop_ne χ hloop hws.1 hws.2, zero_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

end OrbitMatrix

section ZModExamples

/-- Character $\chi_j \in \widehat{\mathbb{Z}_n}$ given by $\chi_j(k) = e^{2\pi i j k / n}$. -/
def zmodChar (n : ℕ) [NeZero n] [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (j : ZMod n) : PontryaginDual (Multiplicative (ZMod n)) where
  toFun g := ZMod.toCircle (j * Multiplicative.toAdd g)
  map_one' := by simp
  map_mul' g₁ g₂ := by simp [mul_add, AddChar.map_add_eq_mul]
  continuous_toFun := continuous_of_discreteTopology

theorem zmodChar_def (n : ℕ) [NeZero n] [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (j : ZMod n) (g : Multiplicative (ZMod n)) :
    zmodChar n j g = ZMod.toCircle (j * Multiplicative.toAdd g) := by rfl

@[simp, grind =]
theorem zmodChar_apply (n : ℕ) [NeZero n] [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (j k : ZMod n) :
    zmodChar n j (Multiplicative.ofAdd k) = ZMod.toCircle (j * k) := by rfl

theorem zmodChar_coe_ofAdd_eq_exp (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)] (j k : ZMod n) :
    (zmodChar n j (Multiplicative.ofAdd k) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((j.val * k.val : ℕ) : ℂ) / n) := by
  have hjk : j * k = ((j.val * k.val : ℕ) : ZMod n) := by
    simp [Nat.cast_mul]
  rw [zmodChar_apply, hjk, ZMod.toCircle_natCast]

theorem zmodChar_coe_ofAdd_eq_pow (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)] (j k : ZMod n) :
    (zmodChar n j (Multiplicative.ofAdd k) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * k.val) := by
  rw [zmodChar_coe_ofAdd_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The directed multigraph of Figure 1 (left) and Example 2.6: a single vertex and $n - 1$ loops.
-/
def zmodLoopsGraph (n : ℕ) : DirectedMultigraph Unit (Fin (n - 1)) where
  src _ := ()
  tgt _ := ()

theorem zmodLoopsGraph_def (n : ℕ) :
    zmodLoopsGraph n = ⟨fun _ ↦ (), fun _ ↦ ()⟩ := by rfl

@[simp, grind =]
theorem zmodLoopsGraph_src (n : ℕ) (i : Fin (n - 1)) : (zmodLoopsGraph n).src i = () := by rfl

@[simp, grind =]
theorem zmodLoopsGraph_tgt (n : ℕ) (i : Fin (n - 1)) : (zmodLoopsGraph n).tgt i = () := by rfl

/-- The directed multigraph of Figure 1 (right) and Example 2.7: two vertices ($0$ for $v$, $1$
for $w$) and $n - 1$ parallel directed edges from $v$ to $w$. -/
def zmodParallelGraph (n : ℕ) : DirectedMultigraph (Fin 2) (Fin (n - 1)) where
  src _ := 0
  tgt _ := 1

theorem zmodParallelGraph_def (n : ℕ) :
    zmodParallelGraph n = ⟨fun _ ↦ 0, fun _ ↦ 1⟩ := by rfl

@[simp, grind =]
theorem zmodParallelGraph_src (n : ℕ) (i : Fin (n - 1)) : (zmodParallelGraph n).src i = 0 := by rfl

@[simp, grind =]
theorem zmodParallelGraph_tgt (n : ℕ) (i : Fin (n - 1)) : (zmodParallelGraph n).tgt i = 1 := by rfl

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The $\mathbb{Z}_n$-gain framework of Example 2.6 with a single vertex, $n - 1$ loops
$e_1, \dots, e_{n-1}$, and gains $m(e_k) = k \in \mathbb{Z}_n$. -/
def zmodLoopsGainFramework (n : ℕ) (φ : Fin (n - 1) → (X →L[ℂ] Y))
    (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X)) :
    GainFramework (ZMod n) Unit (Fin (n - 1)) X Y where
  G₀ := zmodLoopsGraph n
  m i := ((i.val + 1 : ℕ) : ZMod n)
  φ := φ
  τ := τ

theorem zmodLoopsGainFramework_orbitMatrixEntry (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (φ : Fin (n - 1) → (X →L[ℂ] Y)) (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X))
    (j : ZMod n) (i : Fin (n - 1)) :
    (zmodLoopsGainFramework n φ τ).orbitMatrixEntry (zmodChar n j) i () =
      (φ i).comp (ContinuousLinearMap.id ℂ X -
        ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((i.val + 1) * j.val)) •
          dτCLM τ ((i.val + 1 : ℕ) : ZMod n)) := by
  have hloop : (zmodLoopsGainFramework n φ τ).G₀.src i =
      (zmodLoopsGainFramework n φ τ).G₀.tgt i := rfl
  have hw : () = (zmodLoopsGainFramework n φ τ).G₀.src i := rfl
  rw [GainFramework.orbitMatrixEntry_loop_eq _ _ hloop hw]
  have hval : (((i.val + 1 : ℕ) : ZMod n)).val = i.val + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hi : i.val < n - 1 := i.isLt
    have hn : 0 < n := NeZero.pos n
    omega
  change (φ i).comp (ContinuousLinearMap.id ℂ X -
      (zmodChar n j (Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod n)) : ℂ) •
        dτCLM τ ((i.val + 1 : ℕ) : ZMod n)) = _
  rw [zmodChar_coe_ofAdd_eq_pow, hval, mul_comm j.val (i.val + 1)]

theorem zmodLoopsGainFramework_orbitMatrix_apply (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (φ : Fin (n - 1) → (X →L[ℂ] Y)) (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X))
    (j : ZMod n) (a : PiLp 2 (fun _ : Unit ↦ X)) (i : Fin (n - 1)) :
    (zmodLoopsGainFramework n φ τ).orbitMatrix (zmodChar n j) a i =
      φ i (a () -
        ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((i.val + 1) * j.val)) •
          dτCLM τ ((i.val + 1 : ℕ) : ZMod n) (a ())) := by
  rw [GainFramework.orbitMatrix_apply_eq_sum_orbitMatrixEntry]
  simp [zmodLoopsGainFramework_orbitMatrixEntry]

/-- The $\mathbb{Z}_n$-gain framework of Example 2.7 with two vertices, $n - 1$ parallel edges
$e_1, \dots, e_{n-1}$, and gains $m(e_k) = k \in \mathbb{Z}_n$. -/
def zmodParallelGainFramework (n : ℕ) (φ : Fin (n - 1) → (X →L[ℂ] Y))
    (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X)) :
    GainFramework (ZMod n) (Fin 2) (Fin (n - 1)) X Y where
  G₀ := zmodParallelGraph n
  m i := ((i.val + 1 : ℕ) : ZMod n)
  φ := φ
  τ := τ

theorem zmodParallelGainFramework_orbitMatrixEntry_zero (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (φ : Fin (n - 1) → (X →L[ℂ] Y)) (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X))
    (j : ZMod n) (i : Fin (n - 1)) :
    (zmodParallelGainFramework n φ τ).orbitMatrixEntry (zmodChar n j) i 0 = φ i := by
  have hnl : (zmodParallelGainFramework n φ τ).G₀.src i ≠
      (zmodParallelGainFramework n φ τ).G₀.tgt i := by
    change (0 : Fin 2) ≠ 1
    decide
  exact GainFramework.orbitMatrixEntry_nonloop_src _ _ hnl

theorem zmodParallelGainFramework_orbitMatrixEntry_one (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (φ : Fin (n - 1) → (X →L[ℂ] Y)) (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X))
    (j : ZMod n) (i : Fin (n - 1)) :
    (zmodParallelGainFramework n φ τ).orbitMatrixEntry (zmodChar n j) i 1 =
      -(((Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((i.val + 1) * j.val)) •
        ((φ i).comp (dτCLM τ ((i.val + 1 : ℕ) : ZMod n)))) := by
  have hnl : (zmodParallelGainFramework n φ τ).G₀.src i ≠
      (zmodParallelGainFramework n φ τ).G₀.tgt i := by
    change (0 : Fin 2) ≠ 1
    decide
  have h1 : (1 : Fin 2) = (zmodParallelGainFramework n φ τ).G₀.tgt i := rfl
  rw [h1, GainFramework.orbitMatrixEntry_nonloop_tgt _ _ hnl]
  have hval : (((i.val + 1 : ℕ) : ZMod n)).val = i.val + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    have hi : i.val < n - 1 := i.isLt
    have hn : 0 < n := NeZero.pos n
    omega
  change -((zmodChar n j (Multiplicative.ofAdd ((i.val + 1 : ℕ) : ZMod n)) : ℂ) •
      ((φ i).comp (dτCLM τ ((i.val + 1 : ℕ) : ZMod n)))) = _
  rw [zmodChar_coe_ofAdd_eq_pow, hval, mul_comm j.val (i.val + 1)]

theorem zmodParallelGainFramework_orbitMatrix_apply (n : ℕ) [NeZero n]
    [TopologicalSpace (ZMod n)] [DiscreteTopology (ZMod n)]
    (φ : Fin (n - 1) → (X →L[ℂ] Y)) (τ : Multiplicative (ZMod n) →* (X ≃ᵃⁱ[ℂ] X))
    (j : ZMod n) (a : PiLp 2 (fun _ : Fin 2 ↦ X)) (i : Fin (n - 1)) :
    (zmodParallelGainFramework n φ τ).orbitMatrix (zmodChar n j) a i =
      φ i (a 0) -
        ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((i.val + 1) * j.val)) •
          φ i (dτCLM τ ((i.val + 1 : ℕ) : ZMod n) (a 1)) := by
  rw [GainFramework.orbitMatrix_apply_eq_sum_orbitMatrixEntry, Fin.sum_univ_two,
    zmodParallelGainFramework_orbitMatrixEntry_zero,
    zmodParallelGainFramework_orbitMatrixEntry_one]
  simp [sub_eq_add_neg]

end ZModExamples

/-! ### Section 2.4: The RUM spectrum -/

section ConstVec

/-- The constant vertex vector $[a \cdots a]^\intercal \in X^{V_0}$. -/
def constVec (V₀ : Type*) {X : Type*} (a : X) : PiLp 2 (fun _ : V₀ ↦ X) :=
  WithLp.toLp 2 (fun _ : V₀ ↦ a)

theorem constVec_def (V₀ : Type*) {X : Type*} (a : X) :
    constVec V₀ a = WithLp.toLp 2 (fun _ : V₀ ↦ a) := by rfl

@[simp, grind =]
theorem constVec_apply (V₀ : Type*) {X : Type*} (a : X) (v : V₀) :
    constVec V₀ a v = a := by rfl

@[simp]
theorem constVec_zero (V₀ : Type*) {X : Type*} [NormedAddCommGroup X] :
    constVec V₀ (0 : X) = 0 := by
  ext v; rfl

theorem constVec_add (V₀ : Type*) {X : Type*} [NormedAddCommGroup X] (a b : X) :
    constVec V₀ (a + b) = constVec V₀ a + constVec V₀ b := by
  ext v; rfl

theorem constVec_smul (V₀ : Type*) {X : Type*} [SMul ℂ X] (c : ℂ) (a : X) :
    constVec V₀ (c • a) = c • constVec V₀ a := by
  ext v; rfl

theorem constVec_injective (V₀ : Type*) {X : Type*} [Nonempty V₀] :
    Function.Injective (constVec V₀ (X := X)) := by
  intro a b h
  obtain ⟨v₀⟩ := ‹Nonempty V₀›
  exact congrArg (fun x : PiLp 2 (fun _ : V₀ ↦ X) ↦ x v₀) h

@[simp]
theorem constVec_eq_zero_iff (V₀ : Type*) {X : Type*} [Nonempty V₀]
    [NormedAddCommGroup X] {a : X} :
    constVec V₀ a = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact constVec_injective V₀ (h.trans (constVec_zero V₀).symm)
  · rintro rfl; exact constVec_zero V₀

theorem constVec_ne_zero_iff (V₀ : Type*) {X : Type*} [Nonempty V₀]
    [NormedAddCommGroup X] {a : X} :
    constVec V₀ a ≠ 0 ↔ a ≠ 0 :=
  not_congr (constVec_eq_zero_iff V₀)

end ConstVec

section RUMSpectrum

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The Rigid Unit Mode (RUM) spectrum $\Omega(\mathcal{G}_0) = \{\chi \in \widehat{\Gamma} :
\ker O_{\mathcal{G}_0}(\chi) \neq \{0\}\}$. -/
def GainFramework.rumSpectrum [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) : Set (PontryaginDual (Multiplicative Γ)) :=
  {χ | LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap ≠ ⊥}

theorem GainFramework.rumSpectrum_def [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.rumSpectrum = {χ | LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap ≠ ⊥} := by rfl

@[simp, grind =]
theorem GainFramework.mem_rumSpectrum_iff [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {χ : PontryaginDual (Multiplicative Γ)} :
    χ ∈ 𝒢₀.rumSpectrum ↔ ∃ a : PiLp 2 (fun _ : V₀ ↦ X), a ≠ 0 ∧ 𝒢₀.orbitMatrix χ a = 0 := by
  simp only [rumSpectrum_def, Set.mem_ofPred_eq, Submodule.ne_bot_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, and_comm]

/-- **Theorem 2.8 (first part)**: If $\mu \in \sigma(T)$ is a joint eigenvalue of a generating
$n$-tuple $T = (d\tau(\gamma_1), \dots, d\tau(\gamma_n))$ with joint eigenvector $a \in X$, then
$[a \cdots a]^\intercal \in \ker O_{\mathcal{G}_0}(\bar{\chi}_\mu)$. -/
theorem GainFramework.constVec_mem_ker_orbitMatrix_jointSpectralChar
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Fintype V₀] [Fintype E₀] [FiniteDimensional ℂ X]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (dτTuple 𝒢₀.τ γs))
    {a : X} (ha : IsJointEigenvector (dτTuple 𝒢₀.τ γs) μ a) :
    constVec V₀ a ∈ LinearMap.ker (𝒢₀.orbitMatrix (jointSpectralChar hgen hμ)).toLinearMap := by
  rw [LinearMap.mem_ker]
  ext e
  simp only [ContinuousLinearMap.coe_coe, GainFramework.orbitMatrix_apply, constVec_apply,
    PiLp.zero_apply]
  rw [jointSpectralChar_smul_dτ_of_isJointEigenvector hgen hμ ha (𝒢₀.m e), sub_self, map_zero]

/-- **Theorem 2.8 (inclusion)**: The joint spectral points $\Omega_{js}(\tau)$ form a subset of
the RUM spectrum $\Omega(\mathcal{G}_0)$. -/
theorem GainFramework.jointSpectralPoints_subset_rumSpectrum
    [TopologicalSpace Γ] [Fintype V₀] [Fintype E₀] [Nonempty V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    jointSpectralPoints 𝒢₀.τ ⊆ 𝒢₀.rumSpectrum := by
  intro χ hχ
  rw [mem_jointSpectralPoints_iff_smul_eq] at hχ
  obtain ⟨a, ha_ne, ha_eig⟩ := hχ
  rw [𝒢₀.mem_rumSpectrum_iff]
  refine ⟨constVec V₀ a, (constVec_ne_zero_iff V₀).mpr ha_ne, ?_⟩
  ext e
  simp only [GainFramework.orbitMatrix_apply, constVec_apply, PiLp.zero_apply]
  rw [ha_eig (𝒢₀.m e), sub_self, map_zero]

/-- **Theorem 2.8 (nonemptiness)**: When $\Gamma$ is finitely generated, $V_0$ is nonempty, and
$X$ is finite-dimensional and nontrivial, the RUM spectrum $\Omega(\mathcal{G}_0)$ is nonempty. -/
theorem GainFramework.rumSpectrum_nonempty
    [TopologicalSpace Γ] [DiscreteTopology Γ] [AddGroup.FG Γ]
    [Fintype V₀] [Fintype E₀] [Nonempty V₀] [FiniteDimensional ℂ X] [Nontrivial X]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.rumSpectrum.Nonempty :=
  (jointSpectralPoints_nonempty 𝒢₀.τ).mono 𝒢₀.jointSpectralPoints_subset_rumSpectrum

private lemma exists_polyEvalAlgHom_eq_of_mem_operatorSubalgebra
    {n : ℕ} {T : Fin n → (X →L[ℂ] X)}
    (hcomm : ∀ i j, Commute (T i) (T j)) {S : X →L[ℂ] X} (hS : S ∈ operatorSubalgebra T) :
    ∃ q : MvPolynomial (Fin n) ℂ, polyEvalAlgHom hcomm q = S := by
  have hmem : S ∈ (polyEvalAlgHom hcomm).range := by
    have hle : operatorSubalgebra T ≤ (polyEvalAlgHom hcomm).range := by
      rw [operatorSubalgebra_def, Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨MvPolynomial.X j, polyEvalAlgHom_X hcomm j⟩
    exact hle hS
  exact hmem

/-- **Corollary 2.9 (first inequality)**: For any generating $n$-tuple
$T = (d\tau(\gamma_1), \dots, d\tau(\gamma_n))$ of $d\tau(\Gamma)$ and every $\gamma \in \Gamma$,
$|\sigma(d\tau(\gamma))| \le |\sigma(T)|$. -/
theorem GainFramework.encard_spectrum_dτCLM_le_encard_jointSpectrum
    [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {n : ℕ} {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs) (γ : Γ) :
    (spectrum ℂ (dτCLM 𝒢₀.τ γ)).encard ≤ (jointSpectrum (dτTuple 𝒢₀.τ γs)).encard := by
  have hcomm : ∀ i j : Fin n, Commute (dτTuple 𝒢₀.τ γs i) (dτTuple 𝒢₀.τ γs j) :=
    fun i j ↦ commute_dτCLM 𝒢₀.τ (γs i) (γs j)
  obtain ⟨q, hq⟩ := exists_polyEvalAlgHom_eq_of_mem_operatorSubalgebra hcomm
    (dτCLM_mem_operatorSubalgebra hgen γ)
  let p : Fin 1 → MvPolynomial (Fin n) ℂ := fun _ ↦ q
  have hp0 : polyEvalTuple hcomm p 0 = dτCLM 𝒢₀.τ γ := by
    simp [polyEvalTuple_apply, p, hq]
  have hspec : spectrum ℂ (dτCLM 𝒢₀.τ γ) =
      (fun μ : Fin n → ℂ ↦ MvPolynomial.eval μ q) '' jointSpectrum (dτTuple 𝒢₀.τ γs) := by
    rw [← hp0, ← jointSpectrum_single (polyEvalTuple hcomm p),
      jointSpectrum_polyEvalTuple hcomm p, ← Set.image_comp]
    congr 1
    ext μ
    simp [polyMap_apply, p]
  rw [hspec]
  exact Set.encard_image_le _ _

/-- **Corollary 2.9 (supremum form)**: $\sup_{\gamma \in \Gamma} |\sigma(d\tau(\gamma))| \le
|\sigma(T)|$ for any generating $n$-tuple $T = (d\tau(\gamma_1), \dots, d\tau(\gamma_n))$. -/
theorem GainFramework.iSup_encard_spectrum_dτCLM_le_encard_jointSpectrum
    [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {n : ℕ} {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs) :
    ⨆ γ : Γ, (spectrum ℂ (dτCLM 𝒢₀.τ γ)).encard ≤ (jointSpectrum (dτTuple 𝒢₀.τ γs)).encard :=
  iSup_le fun γ ↦ 𝒢₀.encard_spectrum_dτCLM_le_encard_jointSpectrum hgen γ

/-- **Corollary 2.9 (second inequality)**: $|\sigma(T)| \le |\Omega(\mathcal{G}_0)|$ for any
generating $n$-tuple $T = (d\tau(\gamma_1), \dots, d\tau(\gamma_n))$ when $V_0$ is nonempty. -/
theorem GainFramework.encard_jointSpectrum_le_encard_rumSpectrum
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Fintype V₀] [Fintype E₀] [Nonempty V₀]
    [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {n : ℕ} {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs) :
    (jointSpectrum (dτTuple 𝒢₀.τ γs)).encard ≤ 𝒢₀.rumSpectrum.encard := by
  rw [← encard_jointSpectralPointsTuple_eq 𝒢₀.τ γs hgen, ← jointSpectralPoints_eq_tuple hgen]
  exact Set.encard_le_encard 𝒢₀.jointSpectralPoints_subset_rumSpectrum

/-- **Corollary 2.9 (combined)**: $\sup_{\gamma \in \Gamma} |\sigma(d\tau(\gamma))| \le
|\Omega(\mathcal{G}_0)|$. -/
theorem GainFramework.iSup_encard_spectrum_dτCLM_le_encard_rumSpectrum
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Fintype V₀] [Fintype E₀] [Nonempty V₀]
    [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {n : ℕ} {γs : Fin n → Γ} (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs) :
    ⨆ γ : Γ, (spectrum ℂ (dτCLM 𝒢₀.τ γ)).encard ≤ 𝒢₀.rumSpectrum.encard :=
  (𝒢₀.iSup_encard_spectrum_dτCLM_le_encard_jointSpectrum hgen).trans
    (𝒢₀.encard_jointSpectrum_le_encard_rumSpectrum hgen)

end RUMSpectrum

/-! ### Section 2.5: Gain framework operators -/

section GainFrameworkOp

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable [Fintype V₀] [Fintype E₀]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

omit [DiscreteTopology Γ] [Fintype E₀] in
private lemma norm_gainFrameworkOp_coord_le (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) (γ : Γ) (e : E₀) :
    ‖𝒢₀.φ e (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
        (f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e)))‖ ≤
      2 * ‖𝒢₀.φ e‖ * ‖f‖ := by
  calc
    ‖𝒢₀.φ e (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
        (f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e)))‖
      ≤ ‖𝒢₀.φ e‖ * ‖dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
          (f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e))‖ := (𝒢₀.φ e).le_opNorm _
    _ = ‖𝒢₀.φ e‖ * ‖f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e)‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖𝒢₀.φ e‖ * (‖f γ (𝒢₀.G₀.src e)‖ + ‖f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖𝒢₀.φ e‖ * (‖f γ‖ + ‖f (γ + 𝒢₀.m e)‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)) (norm_nonneg _)
    _ ≤ ‖𝒢₀.φ e‖ * (‖f‖ + ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)) (norm_nonneg _)
    _ = 2 * ‖𝒢₀.φ e‖ * ‖f‖ := by ring

private def gainFrameworkOpFun (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) : Γ →ᵇ PiLp 2 (fun _ : E₀ ↦ Y) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun γ ↦ WithLp.toLp 2 fun e ↦
      𝒢₀.φ e (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
        (f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e))))
    (Real.sqrt (∑ e : E₀, (2 * ‖𝒢₀.φ e‖) ^ 2) * ‖f‖)
    (fun γ ↦ norm_piLp2_le_sqrt_sum_mul _ (fun e ↦ 2 * ‖𝒢₀.φ e‖) ‖f‖ (norm_nonneg f)
      (norm_gainFrameworkOp_coord_le 𝒢₀ f γ))

/-- The bounded gain framework operator $\tilde{C}(\mathcal{G}_0) :
\ell^\infty(\Gamma, X^{V_0}) \to \ell^\infty(\Gamma, Y^{E_0})$. -/
def GainFramework.gainFrameworkOp (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) →L[ℂ] (Γ →ᵇ PiLp 2 (fun _ : E₀ ↦ Y)) :=
  LinearMap.mkContinuous
    { toFun := gainFrameworkOpFun 𝒢₀
      map_add' := fun f₁ f₂ ↦ by
        ext γ e
        simp only [gainFrameworkOpFun, coe_ofNormedAddCommGroupDiscrete, PiLp.toLp_apply,
          add_apply, PiLp.add_apply, add_sub_add_comm, map_add]
      map_smul' := fun c f ↦ by
        ext γ e
        simp only [gainFrameworkOpFun, coe_ofNormedAddCommGroupDiscrete, PiLp.toLp_apply,
          smul_apply, PiLp.smul_apply, RingHom.id_apply, ← smul_sub, map_smul] }
    (Real.sqrt (∑ e : E₀, (2 * ‖𝒢₀.φ e‖) ^ 2))
    (fun f ↦ by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))]
      intro γ
      exact norm_piLp2_le_sqrt_sum_mul _ (fun e ↦ 2 * ‖𝒢₀.φ e‖) ‖f‖ (norm_nonneg f)
        (norm_gainFrameworkOp_coord_le 𝒢₀ f γ))

theorem GainFramework.gainFrameworkOp_def (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) (γ : Γ) :
    𝒢₀.gainFrameworkOp f γ = WithLp.toLp 2 fun e ↦
      𝒢₀.φ e (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
        (f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e))) := by rfl

@[simp, grind =]
theorem GainFramework.gainFrameworkOp_apply (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) (γ : Γ) (e : E₀) :
    𝒢₀.gainFrameworkOp f γ e =
      𝒢₀.φ e (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
        (f γ (𝒢₀.G₀.src e) - f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e))) := by rfl

/-- A bounded infinitesimal flex of $\mathcal{G}_0$ is a vector $u \in \ell^\infty(\Gamma, X^{V_0})$
satisfying $\tilde{C}(\mathcal{G}_0) u = 0$. -/
def GainFramework.IsBoundedInfinitesimalFlex (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) : Prop :=
  𝒢₀.gainFrameworkOp u = 0

theorem GainFramework.isBoundedInfinitesimalFlex_def (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.IsBoundedInfinitesimalFlex u = (𝒢₀.gainFrameworkOp u = 0) := by rfl

@[simp, grind =]
theorem GainFramework.isBoundedInfinitesimalFlex_iff (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} :
    𝒢₀.IsBoundedInfinitesimalFlex u ↔ 𝒢₀.gainFrameworkOp u = 0 := by rfl

/-- The complex subspace $\ker \tilde{C}(\mathcal{G}_0)$ of bounded infinitesimal flexes of
$\mathcal{G}_0$. -/
def GainFramework.boundedInfinitesimalFlexSubmodule (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    Submodule ℂ (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) :=
  LinearMap.ker 𝒢₀.gainFrameworkOp.toLinearMap

theorem GainFramework.boundedInfinitesimalFlexSubmodule_def (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.boundedInfinitesimalFlexSubmodule = LinearMap.ker 𝒢₀.gainFrameworkOp.toLinearMap := by rfl

@[simp, grind =]
theorem GainFramework.mem_boundedInfinitesimalFlexSubmodule_iff (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {u : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} :
    u ∈ 𝒢₀.boundedInfinitesimalFlexSubmodule ↔ 𝒢₀.IsBoundedInfinitesimalFlex u := by
  rw [boundedInfinitesimalFlexSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    isBoundedInfinitesimalFlex_iff]

/-- Explicit action of the twisted gain framework operator
$\tilde{C}(\mathcal{G}_0) T_{\tilde{\tau}}$. -/
theorem GainFramework.gainFrameworkOp_comp_twistIso_apply (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) (γ : Γ) (e : E₀) :
    𝒢₀.gainFrameworkOp (twistIso (tildeTau V₀ 𝒢₀.τ) f) γ e =
      𝒢₀.φ e (f γ (𝒢₀.G₀.src e) -
        dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e))) := by
  rw [𝒢₀.gainFrameworkOp_apply, twistIso_apply, twistIso_apply, tildeTau_apply, tildeTau_apply,
    map_sub]
  have h1 : dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
      (dτ 𝒢₀.τ (Multiplicative.ofAdd γ) (f γ (𝒢₀.G₀.src e))) = f γ (𝒢₀.G₀.src e) := by
    change (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ)) * dτ 𝒢₀.τ (Multiplicative.ofAdd γ))
      (f γ (𝒢₀.G₀.src e)) = _
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rfl
  have h2 : dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ))
      (dτ 𝒢₀.τ (Multiplicative.ofAdd (γ + 𝒢₀.m e)) (f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e))) =
      dτ 𝒢₀.τ (Multiplicative.ofAdd (𝒢₀.m e)) (f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e)) := by
    change (dτ 𝒢₀.τ (Multiplicative.ofAdd (-γ)) *
      dτ 𝒢₀.τ (Multiplicative.ofAdd (γ + 𝒢₀.m e))) (f (γ + 𝒢₀.m e) (𝒢₀.G₀.tgt e)) = _
    rw [← map_mul, ← ofAdd_add, neg_add_cancel_left]
  rw [h1, h2]

/-- **Proposition 2.10**: The gain framework operator $\tilde{C}(\mathcal{G}_0)$ intertwines the
twisted shift representation $\pi_{X^{V_0}, \tilde{\tau}}$ and the shift representation
$\pi_{Y^{E_0}}$. -/
theorem GainFramework.isIntertwiner_gainFrameworkOp (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    IsIntertwiner (twistedShiftRep (tildeTau V₀ 𝒢₀.τ))
      (shiftRep Γ (PiLp 2 (fun _ : E₀ ↦ Y))) 𝒢₀.gainFrameworkOp := by
  rw [isIntertwiner_twistedShiftRep_shiftRep_iff, isIntertwiner_iff]
  intro g
  ext f γ e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, shiftRep_apply,
    𝒢₀.gainFrameworkOp_comp_twistIso_apply, sub_add_eq_add_sub]

/-- **Proposition 2.11**: For $\chi \in \widehat{\Gamma}$ and $a \in X^{V_0}$,
$\tilde{C}(\mathcal{G}_0) T_{\tilde{\tau}}(\chi \otimes a)(\gamma) =
\chi(\gamma) O_{\mathcal{G}_0}(\chi) a$. -/
theorem GainFramework.gainFrameworkOp_twistIso_charTensor (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) (γ : Γ) :
    𝒢₀.gainFrameworkOp (twistIso (tildeTau V₀ 𝒢₀.τ) (charTensor χ a)) γ =
      (χ (Multiplicative.ofAdd γ) : ℂ) • 𝒢₀.orbitMatrix χ a := by
  ext e
  rw [𝒢₀.gainFrameworkOp_comp_twistIso_apply, PiLp.smul_apply, 𝒢₀.orbitMatrix_apply]
  simp only [charTensor_apply, PiLp.smul_apply, ofAdd_add, map_mul, Circle.coe_mul, map_smul,
    ← smul_smul, ← smul_sub]

/-- Operator-level form of Proposition 2.11:
$\tilde{C}(\mathcal{G}_0) T_{\tilde{\tau}}(\chi \otimes a) =
\chi \otimes O_{\mathcal{G}_0}(\chi) a$. -/
theorem GainFramework.gainFrameworkOp_twistIso_charTensor_eq (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.gainFrameworkOp (twistIso (tildeTau V₀ 𝒢₀.τ) (charTensor χ a)) =
      charTensor χ (𝒢₀.orbitMatrix χ a) := by
  ext γ e
  rw [𝒢₀.gainFrameworkOp_twistIso_charTensor, charTensor_apply]

end GainFrameworkOp

/-! ### Section 2.6: $\chi$-symmetric vectors -/

section ChiSymmetricVectors

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- A $\chi$-symmetric vector $z(\chi, a) = T_{\tilde{\tau}}(\chi \otimes a) \in
\ell^\infty(\Gamma, X^{V_0})$. -/
def GainFramework.chiSymVec [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X) :=
  twistIso (tildeTau V₀ 𝒢₀.τ) (charTensor χ a)

theorem GainFramework.chiSymVec_def [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.chiSymVec χ a = twistIso (tildeTau V₀ 𝒢₀.τ) (charTensor χ a) := by rfl

@[simp, grind =]
theorem GainFramework.chiSymVec_apply [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) (γ : Γ) (v : V₀) :
    𝒢₀.chiSymVec χ a γ v =
      (χ (Multiplicative.ofAdd γ) : ℂ) • dτ 𝒢₀.τ (Multiplicative.ofAdd γ) (a v) := by
  simp [chiSymVec_def, twistIso_apply, tildeTau_apply, charTensor_apply]

@[simp, grind =]
theorem GainFramework.norm_chiSymVec [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    ‖𝒢₀.chiSymVec χ a‖ = ‖a‖ := by
  rw [chiSymVec_def, LinearIsometryEquiv.norm_map, norm_charTensor]

@[simp]
theorem GainFramework.chiSymVec_eq_zero_iff [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.chiSymVec χ a = 0 ↔ a = 0 := by
  rw [← norm_eq_zero, GainFramework.norm_chiSymVec, norm_eq_zero]

theorem GainFramework.gainFrameworkOp_chiSymVec [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.gainFrameworkOp (𝒢₀.chiSymVec χ a) = charTensor χ (𝒢₀.orbitMatrix χ a) :=
  𝒢₀.gainFrameworkOp_twistIso_charTensor_eq χ a

/-- A $\chi$-symmetric flex of $\mathcal{G}_0$ is a $\chi$-symmetric vector $z(\chi, a)$ that is
a bounded infinitesimal flex of $\mathcal{G}_0$. -/
def GainFramework.IsChiSymFlex [Fintype V₀] [Fintype E₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) : Prop :=
  𝒢₀.IsBoundedInfinitesimalFlex (𝒢₀.chiSymVec χ a)

theorem GainFramework.isChiSymFlex_def [Fintype V₀] [Fintype E₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (χ : PontryaginDual (Multiplicative Γ)) (a : PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.IsChiSymFlex χ a = 𝒢₀.IsBoundedInfinitesimalFlex (𝒢₀.chiSymVec χ a) := by rfl

@[simp, grind =]
theorem GainFramework.isChiSymFlex_iff [Fintype V₀] [Fintype E₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {χ : PontryaginDual (Multiplicative Γ)} {a : PiLp 2 (fun _ : V₀ ↦ X)} :
    𝒢₀.IsChiSymFlex χ a ↔ 𝒢₀.orbitMatrix χ a = 0 := by
  rw [isChiSymFlex_def, isBoundedInfinitesimalFlex_iff, 𝒢₀.gainFrameworkOp_chiSymVec,
    ← norm_eq_zero, norm_charTensor, norm_eq_zero]

/-- **Lemma 2.12**: For $a \neq 0$, $z(\chi, a)$ is a $\chi$-symmetric flex of $\mathcal{G}_0$ if
and only if $\chi \in \Omega(\mathcal{G}_0)$ and $a \in \ker O_{\mathcal{G}_0}(\chi)$. -/
theorem GainFramework.isChiSymFlex_iff_mem_rumSpectrum_and_ker [Fintype V₀] [Fintype E₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {χ : PontryaginDual (Multiplicative Γ)}
    {a : PiLp 2 (fun _ : V₀ ↦ X)} (ha : a ≠ 0) :
    𝒢₀.IsChiSymFlex χ a ↔
      χ ∈ 𝒢₀.rumSpectrum ∧ a ∈ LinearMap.ker (𝒢₀.orbitMatrix χ).toLinearMap := by
  rw [𝒢₀.isChiSymFlex_iff, 𝒢₀.mem_rumSpectrum_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun h ↦ ⟨⟨a, ha, h⟩, h⟩, fun h ↦ h.2⟩

/-- Elementary tensors $\chi_k \otimes a_k \in \ell^\infty(\Gamma, Z)$ with distinct characters
$\chi_k$ and nonzero vectors $a_k$ are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_charTensor {ι Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {χ : ι → PontryaginDual (Multiplicative Γ)} (hχ : Function.Injective χ)
    {a : ι → Z} (ha : ∀ k, a k ≠ 0) :
    LinearIndependent ℂ (fun k ↦ charTensor (χ k) (a k)) := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _ _ hk; exact absurd hk (Finset.notMem_empty _)
  | @insert i s hi ih =>
    intro c hc k hk
    have hshift : ∀ γ₀ : Γ,
        ∑ j ∈ s, (c j * ((χ j (Multiplicative.ofAdd γ₀) : ℂ) -
            (χ i (Multiplicative.ofAdd γ₀) : ℂ))) • charTensor (χ j) (a j) = 0 := by
      intro γ₀
      ext γ
      rw [bcf_sum_apply, FunLike.coe_zero, Pi.zero_apply]
      have h1 := congrArg (fun f : Γ →ᵇ Z ↦ f (γ + γ₀)) hc
      have h2 := congrArg (fun f : Γ →ᵇ Z ↦ (χ i (Multiplicative.ofAdd γ₀) : ℂ) • f γ) hc
      simp only [bcf_sum_apply, FunLike.coe_zero, Pi.zero_apply, smul_zero, smul_apply,
        charTensor_apply, ofAdd_add, map_mul, Circle.coe_mul, Finset.smul_sum] at h1 h2
      have hsub := congrArg₂ (· - ·) h1 h2
      rw [sub_self, ← Finset.sum_sub_distrib, Finset.sum_insert hi] at hsub
      have hi_term :
          c i • (((χ i (Multiplicative.ofAdd γ) : ℂ) *
              (χ i (Multiplicative.ofAdd γ₀) : ℂ)) • a i) -
            (χ i (Multiplicative.ofAdd γ₀) : ℂ) •
              (c i • ((χ i (Multiplicative.ofAdd γ) : ℂ) • a i)) = 0 := by
        simp only [smul_smul]
        rw [show c i * ((χ i (Multiplicative.ofAdd γ) : ℂ) *
            (χ i (Multiplicative.ofAdd γ₀) : ℂ)) =
            (χ i (Multiplicative.ofAdd γ₀) : ℂ) *
              (c i * (χ i (Multiplicative.ofAdd γ) : ℂ)) by ring, sub_self]
      rw [hi_term, zero_add] at hsub
      convert hsub using 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_apply, charTensor_apply, smul_smul, ← sub_smul]
      congr 1
      ring
    have hcs : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      have hne : χ j ≠ χ i := fun h ↦ hji (hχ h)
      have hex : ∃ γ₀ : Γ, (χ j (Multiplicative.ofAdd γ₀) : ℂ) ≠
          (χ i (Multiplicative.ofAdd γ₀) : ℂ) := by
        by_contra hall
        push Not at hall
        apply hne
        ext g
        simpa using hall (Multiplicative.toAdd g)
      obtain ⟨γ₀, hγ₀⟩ := hex
      have hzero := ih (fun j ↦ c j * ((χ j (Multiplicative.ofAdd γ₀) : ℂ) -
        (χ i (Multiplicative.ofAdd γ₀) : ℂ))) (hshift γ₀) j hj
      exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hγ₀)
    rcases Finset.mem_insert.mp hk with rfl | hks
    · have h0 := congrArg (fun f : Γ →ᵇ Z ↦ f 0) hc
      rw [bcf_sum_apply, Finset.sum_insert hi,
        Finset.sum_eq_zero (fun j hj ↦ by simp [hcs j hj]), add_zero] at h0
      simp only [smul_apply, FunLike.coe_zero, Pi.zero_apply, charTensor_apply, ofAdd_zero,
        map_one, Circle.coe_one, one_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_right (ha k)
    · exact hcs k hks

/-- Characters $\chi \in \widehat{\Gamma}$, viewed as complex-valued functions on $\Gamma$, are
linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_characters :
    LinearIndependent ℂ (fun χ : PontryaginDual (Multiplicative Γ) ↦
      fun γ : Γ ↦ (χ (Multiplicative.ofAdd γ) : ℂ)) := by
  have hct : LinearIndependent ℂ
      (fun χ : PontryaginDual (Multiplicative Γ) ↦ charTensor χ (1 : ℂ)) :=
    linearIndependent_charTensor Function.injective_id (fun _ ↦ one_ne_zero)
  let ev : (Γ →ᵇ ℂ) →ₗ[ℂ] (Γ → ℂ) :=
    { toFun := fun f γ ↦ f γ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := fun f g h ↦ by ext γ; exact congrFun h γ
  have hcomp : (fun χ : PontryaginDual (Multiplicative Γ) ↦
      fun γ : Γ ↦ (χ (Multiplicative.ofAdd γ) : ℂ)) =
      ev ∘ (fun χ : PontryaginDual (Multiplicative Γ) ↦ charTensor χ (1 : ℂ)) := by
    ext χ γ; simp [ev, charTensor_apply]
  rw [hcomp]
  exact hct.map' ev (LinearMap.ker_eq_bot.mpr hev)

/-- **Proposition 2.13**: Nonzero $\chi$-symmetric vectors $z(\chi_k, a_k)$ with pairwise distinct
characters $\chi_k$ are linearly independent over $\mathbb{C}$. -/
theorem GainFramework.linearIndependent_chiSymVec [Fintype V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {ι : Type*}
    {χ : ι → PontryaginDual (Multiplicative Γ)} (hχ : Function.Injective χ)
    {a : ι → PiLp 2 (fun _ : V₀ ↦ X)} (ha : ∀ k, a k ≠ 0) :
    LinearIndependent ℂ (fun k ↦ 𝒢₀.chiSymVec (χ k) (a k)) := by
  have hct := linearIndependent_charTensor hχ ha
  have hker : LinearMap.ker (twistIso (tildeTau V₀ 𝒢₀.τ)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (twistIso (tildeTau V₀ 𝒢₀.τ)).injective
  exact hct.map' (twistIso (tildeTau V₀ 𝒢₀.τ)).toLinearMap hker

/-- **Corollary 2.14**: If the RUM spectrum $\Omega(\mathcal{G}_0)$ is infinite, then the space of
bounded infinitesimal flexes $\ker \tilde{C}(\mathcal{G}_0)$ is infinite-dimensional. -/
theorem GainFramework.not_finite_boundedInfinitesimalFlexSubmodule_of_infinite_rumSpectrum
    [Fintype V₀] [Fintype E₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (hinf : 𝒢₀.rumSpectrum.Infinite) :
    ¬ Module.Finite ℂ 𝒢₀.boundedInfinitesimalFlexSubmodule := by
  intro hfin
  have ha_ex : ∀ χ : 𝒢₀.rumSpectrum,
      ∃ a : PiLp 2 (fun _ : V₀ ↦ X), a ≠ 0 ∧ 𝒢₀.orbitMatrix χ.1 a = 0 :=
    fun χ ↦ (𝒢₀.mem_rumSpectrum_iff).mp χ.2
  choose a ha_ne ha_ker using ha_ex
  let v : 𝒢₀.rumSpectrum → 𝒢₀.boundedInfinitesimalFlexSubmodule := fun χ ↦
    ⟨𝒢₀.chiSymVec χ.1 (a χ), by
      rw [𝒢₀.mem_boundedInfinitesimalFlexSubmodule_iff]
      exact (𝒢₀.isChiSymFlex_iff).mpr (ha_ker χ)⟩
  have hli_ambient : LinearIndependent ℂ (𝒢₀.boundedInfinitesimalFlexSubmodule.subtype ∘ v) :=
    𝒢₀.linearIndependent_chiSymVec Subtype.val_injective ha_ne
  have hli : LinearIndependent ℂ v := hli_ambient.of_comp _
  have hfin_idx : Finite 𝒢₀.rumSpectrum := hli.finite
  exact hinf (Set.finite_coe_iff.mp hfin_idx)

end ChiSymmetricVectors

/-! ### Section 2.7: Joint spectral $\chi$-symmetric vectors and the translation space -/

section TranslationVec

/-- The constant translation vector $\gamma \mapsto [a \cdots a]^\intercal$ in
$\ell^\infty(\Gamma, X^{V_0})$. -/
def translationVec (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] (a : X) : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X) :=
  BoundedContinuousFunction.const Γ (constVec V₀ a)

theorem translationVec_def (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] (a : X) :
    translationVec Γ V₀ a = BoundedContinuousFunction.const Γ (constVec V₀ a) := by rfl

@[simp, grind =]
theorem translationVec_apply (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] (a : X) (γ : Γ) :
    translationVec Γ V₀ a γ = constVec V₀ a := by rfl

@[simp]
theorem translationVec_zero (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] :
    translationVec Γ V₀ (0 : X) = 0 := by
  ext γ v; rfl

theorem translationVec_add (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] (a b : X) :
    translationVec Γ V₀ (a + b) = translationVec Γ V₀ a + translationVec Γ V₀ b := by
  ext γ v; rfl

theorem translationVec_smul (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (c : ℂ) (a : X) :
    translationVec Γ V₀ (c • a) = c • translationVec Γ V₀ a := by
  ext γ v; rfl

theorem translationVec_injective (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Nonempty Γ]
    [Fintype V₀] [Nonempty V₀] [NormedAddCommGroup X] :
    Function.Injective (translationVec Γ V₀ (X := X)) := by
  intro a b h
  obtain ⟨γ₀⟩ := ‹Nonempty Γ›
  exact constVec_injective V₀ (congrArg (fun f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X) ↦ f γ₀) h)

/-- The $\mathbb{C}$-linear embedding $a \mapsto (\gamma \mapsto [a \cdots a]^\intercal)$ from
$X$ into $\ell^\infty(\Gamma, X^{V_0})$. -/
def translationLinearMap (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    X →ₗ[ℂ] (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) where
  toFun := translationVec Γ V₀
  map_add' := translationVec_add Γ V₀
  map_smul' := translationVec_smul Γ V₀

@[simp, grind =]
theorem translationLinearMap_apply (Γ V₀ : Type*) {X : Type*} [TopologicalSpace Γ] [Fintype V₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (a : X) :
    translationLinearMap Γ V₀ a = translationVec Γ V₀ a := by rfl

end TranslationVec

section TranslationSpace

variable {Γ V₀ E₀ X Y : Type*} [AddCommGroup Γ] [TopologicalSpace Γ]
variable [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- A vector $f \in \ell^\infty(\Gamma, X^{V_0})$ is a joint spectral $\chi$-symmetric vector for
$\mathcal{G}_0$ if $f = z(\bar{\chi}_\mu, [a \cdots a]^\intercal)$ for some generating $n$-tuple
$T = (d\tau(\gamma_1), \dots, d\tau(\gamma_n))$, joint eigenvalue $\mu \in \sigma(T)$, and joint
eigenvector $a \in X$. -/
def GainFramework.IsJointSpectralChiSymVec [DiscreteTopology Γ] [Fintype V₀]
    [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) : Prop :=
  ∃ (n : ℕ) (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs)
    (μ : Fin n → ℂ) (hμ : μ ∈ jointSpectrum (dτTuple 𝒢₀.τ γs)) (a : X),
    IsJointEigenvector (dτTuple 𝒢₀.τ γs) μ a ∧
      f = 𝒢₀.chiSymVec (jointSpectralChar hgen hμ) (constVec V₀ a)

theorem GainFramework.isJointSpectralChiSymVec_def [DiscreteTopology Γ] [Fintype V₀]
    [FiniteDimensional ℂ X] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.IsJointSpectralChiSymVec f =
      ∃ (n : ℕ) (γs : Fin n → Γ) (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs)
        (μ : Fin n → ℂ) (hμ : μ ∈ jointSpectrum (dτTuple 𝒢₀.τ γs)) (a : X),
        IsJointEigenvector (dτTuple 𝒢₀.τ γs) μ a ∧
          f = 𝒢₀.chiSymVec (jointSpectralChar hgen hμ) (constVec V₀ a) := by rfl

/-- **Lemma 2.16 (part (i))**: Every joint spectral $\chi$-symmetric vector
$z(\bar{\chi}_\mu, [a \cdots a]^\intercal)$ is a $\chi$-symmetric flex of $\mathcal{G}_0$. -/
theorem GainFramework.isChiSymFlex_jointSpectralChar_constVec [DiscreteTopology Γ]
    [Fintype V₀] [Fintype E₀] [FiniteDimensional ℂ X]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (dτTuple 𝒢₀.τ γs))
    {a : X} (ha : IsJointEigenvector (dτTuple 𝒢₀.τ γs) μ a) :
    𝒢₀.IsChiSymFlex (jointSpectralChar hgen hμ) (constVec V₀ a) := by
  rw [𝒢₀.isChiSymFlex_iff]
  exact 𝒢₀.constVec_mem_ker_orbitMatrix_jointSpectralChar hgen hμ ha

/-- **Lemma 2.16 (part (ii))**: For every $\gamma \in \Gamma$,
$z(\bar{\chi}_\mu, [a \cdots a]^\intercal)(\gamma) = [a \cdots a]^\intercal$. -/
theorem GainFramework.chiSymVec_jointSpectralChar_constVec_apply [DiscreteTopology Γ]
    [Fintype V₀] [FiniteDimensional ℂ X]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {n : ℕ} {γs : Fin n → Γ}
    (hgen : IsPointGroupGeneratingTuple 𝒢₀.τ γs)
    {μ : Fin n → ℂ} (hμ : μ ∈ jointSpectrum (dτTuple 𝒢₀.τ γs))
    {a : X} (ha : IsJointEigenvector (dτTuple 𝒢₀.τ γs) μ a) (γ : Γ) :
    𝒢₀.chiSymVec (jointSpectralChar hgen hμ) (constVec V₀ a) γ = constVec V₀ a := by
  ext v
  rw [𝒢₀.chiSymVec_apply, constVec_apply,
    jointSpectralChar_smul_dτ_of_isJointEigenvector hgen hμ ha γ]

/-- A vector $f \in \ell^\infty(\Gamma, X^{V_0})$ is a translation of $\mathcal{G}_0$ if there
exists $a \in X$ such that $f(\gamma) = [a \cdots a]^\intercal$ for all $\gamma \in \Gamma$. -/
def GainFramework.IsTranslation [Fintype V₀] (_𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) : Prop :=
  ∃ a : X, ∀ γ : Γ, f γ = constVec V₀ a

theorem GainFramework.isTranslation_def [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    (f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) :
    𝒢₀.IsTranslation f = ∃ a : X, ∀ γ : Γ, f γ = constVec V₀ a := by rfl

theorem GainFramework.isTranslation_iff_exists_translationVec [Fintype V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} :
    𝒢₀.IsTranslation f ↔ ∃ a : X, f = translationVec Γ V₀ a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by ext γ v; exact congrArg (fun x : PiLp 2 (fun _ : V₀ ↦ X) ↦ x v) (ha γ)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ ↦ rfl⟩

/-- The translation space $Z_{\mathcal{G}_0} \subseteq \ell^\infty(\Gamma, X^{V_0})$. -/
def GainFramework.translationSubmodule [Fintype V₀] (_𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    Submodule ℂ (Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)) :=
  LinearMap.range (translationLinearMap (X := X) Γ V₀)

theorem GainFramework.translationSubmodule_def [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.translationSubmodule = LinearMap.range (translationLinearMap (X := X) Γ V₀) := by rfl

@[simp, grind =]
theorem GainFramework.mem_translationSubmodule_iff [Fintype V₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y)
    {f : Γ →ᵇ PiLp 2 (fun _ : V₀ ↦ X)} :
    f ∈ 𝒢₀.translationSubmodule ↔ 𝒢₀.IsTranslation f := by
  rw [translationSubmodule_def, LinearMap.mem_range, 𝒢₀.isTranslation_iff_exists_translationVec]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

/-- Every translation of $\mathcal{G}_0$ is a bounded infinitesimal flex of $\mathcal{G}_0$. -/
theorem GainFramework.translationSubmodule_le_boundedInfinitesimalFlexSubmodule
    [DiscreteTopology Γ] [Fintype V₀] [Fintype E₀] (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    𝒢₀.translationSubmodule ≤ 𝒢₀.boundedInfinitesimalFlexSubmodule := by
  intro f hf
  rw [𝒢₀.mem_translationSubmodule_iff, 𝒢₀.isTranslation_iff_exists_translationVec] at hf
  obtain ⟨a, rfl⟩ := hf
  rw [𝒢₀.mem_boundedInfinitesimalFlexSubmodule_iff, 𝒢₀.isBoundedInfinitesimalFlex_iff]
  ext γ e
  simp [𝒢₀.gainFrameworkOp_apply]

/-- When $V_0$ is nonempty, the translation space $Z_{\mathcal{G}_0}$ is linearly isomorphic to
$X$ and hence has dimension $\dim_{\mathbb{C}} X$. -/
theorem GainFramework.finrank_translationSubmodule [Fintype V₀] [Nonempty V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    Module.finrank ℂ 𝒢₀.translationSubmodule = Module.finrank ℂ X := by
  have hinj : Function.Injective (translationLinearMap (X := X) Γ V₀) :=
    translationVec_injective Γ V₀
  exact (LinearEquiv.ofInjective (translationLinearMap (X := X) Γ V₀) hinj).symm.finrank_eq

/-- **Theorem 2.17**: The linear span of the joint spectral $\chi$-symmetric vectors for
$\mathcal{G}_0$ equals the translation space $Z_{\mathcal{G}_0}$. -/
theorem GainFramework.span_isJointSpectralChiSymVec_eq_translationSubmodule
    [DiscreteTopology Γ] [Fintype V₀] [FiniteDimensional ℂ X] [AddGroup.FG Γ]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) :
    Submodule.span ℂ {f | 𝒢₀.IsJointSpectralChiSymVec f} = 𝒢₀.translationSubmodule := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro f ⟨n, γs, hgen, μ, hμ, a, ha, rfl⟩
    rw [SetLike.mem_coe, 𝒢₀.mem_translationSubmodule_iff]
    exact ⟨a, fun γ ↦ 𝒢₀.chiSymVec_jointSpectralChar_constVec_apply hgen hμ ha γ⟩
  · intro f hf
    rw [𝒢₀.mem_translationSubmodule_iff, 𝒢₀.isTranslation_iff_exists_translationVec] at hf
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨n, γs, hgen⟩ := exists_isPointGroupGeneratingTuple 𝒢₀.τ
    obtain ⟨b, μ, hb⟩ := exists_orthonormalBasis_dτCLM_isJointEigenvector 𝒢₀.τ γs
    have hsum : a = ∑ k, ⟪b k, a⟫_ℂ • b k := (b.sum_repr' a).symm
    have hvec : translationVec Γ V₀ a =
        ∑ k, ⟪b k, a⟫_ℂ • translationVec Γ V₀ (b k) := by
      calc
        translationVec Γ V₀ a
          = translationLinearMap (X := X) Γ V₀ (∑ k, ⟪b k, a⟫_ℂ • b k) :=
            congrArg (translationLinearMap (X := X) Γ V₀) hsum
        _ = ∑ k, ⟪b k, a⟫_ℂ • translationVec Γ V₀ (b k) := by
            simp [map_sum, map_smul]
    rw [hvec]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ?_
    have hμk : μ k ∈ jointSpectrum (dτTuple 𝒢₀.τ γs) :=
      mem_jointSpectrum_iff.mpr ⟨b k, hb k⟩
    refine ⟨n, γs, hgen, μ k, hμk, b k, hb k, ?_⟩
    ext γ v
    rw [translationVec_apply, 𝒢₀.chiSymVec_jointSpectralChar_constVec_apply hgen hμk (hb k) γ]

/-- If a nonzero $\chi$-symmetric vector $z(\chi, a)$ is a translation of $\mathcal{G}_0$, then
$\chi$ belongs to the set $\Omega_{js}(\tau)$ of joint spectral points. -/
theorem GainFramework.mem_jointSpectralPoints_of_isTranslation_chiSymVec
    [DiscreteTopology Γ] [Fintype V₀] [Nonempty V₀]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {χ : PontryaginDual (Multiplicative Γ)}
    {a : PiLp 2 (fun _ : V₀ ↦ X)} (ha : a ≠ 0)
    (ht : 𝒢₀.IsTranslation (𝒢₀.chiSymVec χ a)) :
    χ ∈ jointSpectralPoints 𝒢₀.τ := by
  obtain ⟨b, hb⟩ := ht
  have ha_eq : a = constVec V₀ b := by
    ext v
    have h0 := congrArg (fun x : PiLp 2 (fun _ : V₀ ↦ X) ↦ x v) (hb 0)
    simpa [𝒢₀.chiSymVec_apply] using h0
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply ha
    rw [ha_eq, hb0, constVec_zero]
  obtain ⟨v₀⟩ := ‹Nonempty V₀›
  rw [mem_jointSpectralPoints_iff_smul_eq]
  refine ⟨b, hb_ne, fun γ ↦ ?_⟩
  have hγ := congrArg (fun x : PiLp 2 (fun _ : V₀ ↦ X) ↦ x v₀) (hb γ)
  simpa [𝒢₀.chiSymVec_apply, ha_eq] using hγ

/-- If a nonzero $\chi$-symmetric vector $z(\chi, a)$ is a translation of $\mathcal{G}_0$, then it
is a joint spectral $\chi$-symmetric vector for $\mathcal{G}_0$. -/
theorem GainFramework.isJointSpectralChiSymVec_of_isTranslation_chiSymVec
    [DiscreteTopology Γ] [Fintype V₀] [Nonempty V₀] [FiniteDimensional ℂ X] [AddGroup.FG Γ]
    (𝒢₀ : GainFramework Γ V₀ E₀ X Y) {χ : PontryaginDual (Multiplicative Γ)}
    {a : PiLp 2 (fun _ : V₀ ↦ X)} (ha : a ≠ 0)
    (ht : 𝒢₀.IsTranslation (𝒢₀.chiSymVec χ a)) :
    𝒢₀.IsJointSpectralChiSymVec (𝒢₀.chiSymVec χ a) ∧ χ ∈ jointSpectralPoints 𝒢₀.τ := by
  have hχ : χ ∈ jointSpectralPoints 𝒢₀.τ :=
    𝒢₀.mem_jointSpectralPoints_of_isTranslation_chiSymVec ha ht
  refine ⟨?_, hχ⟩
  obtain ⟨b, hb⟩ := ht
  have ha_eq : a = constVec V₀ b := by
    ext v
    have h0 := congrArg (fun x : PiLp 2 (fun _ : V₀ ↦ X) ↦ x v) (hb 0)
    simpa [𝒢₀.chiSymVec_apply] using h0
  have hb_ne : b ≠ 0 := fun hb0 ↦ ha (by rw [ha_eq, hb0, constVec_zero])
  obtain ⟨v₀⟩ := ‹Nonempty V₀›
  have hsmul : ∀ γ : Γ,
      (χ (Multiplicative.ofAdd γ) : ℂ) • dτ 𝒢₀.τ (Multiplicative.ofAdd γ) b = b := by
    intro γ
    have hγ := congrArg (fun x : PiLp 2 (fun _ : V₀ ↦ X) ↦ x v₀) (hb γ)
    simpa [𝒢₀.chiSymVec_apply, ha_eq] using hγ
  obtain ⟨n, γs, hgen⟩ := exists_isPointGroupGeneratingTuple 𝒢₀.τ
  have hχ_tuple : χ ∈ jointSpectralPointsTuple 𝒢₀.τ γs hgen := by
    rwa [← jointSpectralPoints_eq_tuple hgen]
  rw [mem_jointSpectralPointsTuple_iff] at hχ_tuple
  obtain ⟨μ, hμ, rfl⟩ := hχ_tuple
  refine ⟨n, γs, hgen, μ, hμ, b, isJointEigenvector_iff.mpr ⟨hb_ne, fun j ↦ ?_⟩, by rw [ha_eq]⟩
  have hj := congrArg (fun x : X ↦ (jointChar hgen hμ (Multiplicative.ofAdd (γs j)) : ℂ) • x)
    (hsmul (γs j))
  rw [smul_smul, jointSpectralChar_apply, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
    one_smul, jointChar_coe_ofAdd_gen] at hj
  simpa [dτTuple, dτCLM_apply] using hj

end TranslationSpace

end Papers.arxiv_2503_22457
