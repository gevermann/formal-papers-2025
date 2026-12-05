module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Pierre Marchand, Axel
   Modave, Timothée Raynaud, "Preconditioning of GMRES for Helmholtz problems with quasimodes",
   arXiv:2511.04512 (v1), https://arxiv.org/abs/2511.04512v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Quasimodes for Planar Helmholtz Problems

Formalizes Section 1 (`def:quasimodes`) of Dolean–Marchand–Modave–Raynaud (`arXiv:2511.04512v1`)
under standard Lean axioms:

* `BoundaryCondition`: Dirichlet or Neumann boundary condition tag.
* `MemH1Loc`: the local Sobolev space `H¹_loc(Ω; ℂ)` on an open subset `Ω ⊆ ℝ²`, with linear
  algebra, restriction, a.e. congruence, `C¹` inclusion, and full bidirectional bridge to
  `TauCeti.W12Complex volume W` on relatively compact open subdomains `W ⊂⊂ Ω`.
* `HasDistHelmholtzResidual`: distributional Helmholtz residual `-Δ u - k² u = f ∈ L²(Ω)`,
  equivalence with `Elasticity.IsWeakHelmholtzOn (k ^ 2) Ω u` when `f = 0`, `C²` classical
  inclusion, and `Lp`/`eLpNorm` bound equivalence.
* `HasWeakDirichletBC` and `HasWeakNeumannBC`: weak Dirichlet (via `TauCeti.mixedSubmodule`)
  and weak Neumann boundary conditions on `Γ ⊆ ∂Ω`.
* `IsQuasimodeFamily` (literal `def:quasimodes` with uniform compact support `K ⊂ Ω`) and
  `IsClosureSupportedQuasimodeFamily` (intended-domain formulation with `K ⊆ closure Ω`).
* `automatic_bcs_of_tsupport_subset_compact_open`: proof that `tsupport u ⊆ K ⊆ Ω` with compact
  `K` automatically forces both Dirichlet and Neumann boundary conditions on any `Γ ⊆ ∂Ω`.
* Non-vacuity and separating witnesses on unbounded planar domains.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_04512

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

/-! ### Boundary condition tag -/

/-- Boundary condition tag for Helmholtz quasimodes on a boundary portion `Γ ⊆ ∂Ω`. -/
inductive BoundaryCondition : Type
  | dirichlet
  | neumann
  deriving DecidableEq, Repr

/-! ### Local Sobolev space `H¹_loc(Ω; ℂ)` -/

section LocalSobolev

/-- Membership in the local complex Sobolev space `H¹_loc(Ω; ℂ)`: `u` is locally `L²` on `Ω` and
has a weak Fréchet derivative `D` on `Ω` that is also locally `L²` on `Ω`. -/
def MemH1Loc (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  (∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
    MemLp u 2 (volume.restrict K)) ∧
    ∃ D : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
      TauCeti.HasWeakFDerivOn volume Ω u D ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
          MemLp D 2 (volume.restrict K)

theorem memH1Loc_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    MemH1Loc Ω u ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
        MemLp u 2 (volume.restrict K)) ∧
        ∃ D : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
          TauCeti.HasWeakFDerivOn volume Ω u D ∧
            ∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
              MemLp D 2 (volume.restrict K) := Iff.rfl

theorem memH1Loc_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} :
    MemH1Loc Ω u ↔
      (∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
        MemLp u 2 (volume.restrict K)) ∧
        ∃ D : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
          TauCeti.HasWeakFDerivOn volume Ω u D ∧
            ∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
              MemLp D 2 (volume.restrict K) := Iff.rfl

theorem MemH1Loc.memLp_of_isCompact {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (h : MemH1Loc Ω u)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    MemLp u 2 (volume.restrict K) :=
  h.1 K hKΩ hK

theorem MemH1Loc.exists_hasWeakFDerivOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (h : MemH1Loc Ω u) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
      TauCeti.HasWeakFDerivOn volume Ω u D ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ Ω → IsCompact K →
          MemLp D 2 (volume.restrict K) :=
  h.2

theorem MemH1Loc.locallyIntegrableOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (h : MemH1Loc Ω u) :
    LocallyIntegrableOn u Ω volume := by
  obtain ⟨_, hD, _⟩ := h.exists_hasWeakFDerivOn
  exact hD.locallyIntegrableOn

@[simp]
theorem memH1Loc_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    MemH1Loc Ω (0 : EuclideanSpace ℝ (Fin 2) → ℂ) :=
  ⟨fun _ _ _ ↦ MemLp.zero, 0, TauCeti.hasWeakFDerivOn_zero, fun _ _ _ ↦ MemLp.zero⟩

theorem MemH1Loc.add {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u) (hv : MemH1Loc Ω v) :
    MemH1Loc Ω (u + v) := by
  obtain ⟨Du, hDu, hDuK⟩ := hu.exists_hasWeakFDerivOn
  obtain ⟨Dv, hDv, hDvK⟩ := hv.exists_hasWeakFDerivOn
  exact ⟨fun K hKΩ hK ↦ (hu.memLp_of_isCompact hKΩ hK).add (hv.memLp_of_isCompact hKΩ hK),
    Du + Dv, hDu.add hDv, fun K hKΩ hK ↦ (hDuK K hKΩ hK).add (hDvK K hKΩ hK)⟩

theorem MemH1Loc.neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u) :
    MemH1Loc Ω (-u) := by
  obtain ⟨Du, hDu, hDuK⟩ := hu.exists_hasWeakFDerivOn
  exact ⟨fun K hKΩ hK ↦ (hu.memLp_of_isCompact hKΩ hK).neg,
    -Du, hDu.neg, fun K hKΩ hK ↦ (hDuK K hKΩ hK).neg⟩

theorem MemH1Loc.sub {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u) (hv : MemH1Loc Ω v) :
    MemH1Loc Ω (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem MemH1Loc.const_smul {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u) (c : ℂ) :
    MemH1Loc Ω (c • u) := by
  obtain ⟨Du, hDu, hDuK⟩ := hu.exists_hasWeakFDerivOn
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  let CL : (E₂ →L[ℝ] ℂ) →L[ℝ] (E₂ →L[ℝ] ℂ) := ContinuousLinearMap.compL ℝ E₂ ℂ ℂ L
  have hL : (fun x ↦ L (u x)) = c • u := funext fun x ↦ by
    simp [L, ContinuousLinearMap.mul_apply']
  refine ⟨fun K hKΩ hK ↦ (hu.memLp_of_isCompact hKΩ hK).const_smul c,
    fun x ↦ L.comp (Du x), ?_, fun K hKΩ hK ↦ ?_⟩
  · simpa only [hL] using hDu.clm_comp L
  · exact CL.comp_memLp' (hDuK K hKΩ hK)

theorem MemH1Loc.mono {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u) (hΩ : Ω' ≤ Ω) :
    MemH1Loc Ω' u := by
  obtain ⟨Du, hDu, hDuK⟩ := hu.exists_hasWeakFDerivOn
  exact ⟨fun K hKΩ hK ↦ hu.memLp_of_isCompact (hKΩ.trans hΩ) hK,
    Du, hDu.mono hΩ, fun K hKΩ hK ↦ hDuK K (hKΩ.trans hΩ) hK⟩

theorem MemH1Loc.congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u v : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u)
    (huv : u =ᵐ[volume.restrict Ω] v) : MemH1Loc Ω v := by
  obtain ⟨Du, hDu, hDuK⟩ := hu.exists_hasWeakFDerivOn
  refine ⟨fun K hKΩ hK ↦ ?_, Du, hDu.congr_ae huv, hDuK⟩
  have hae : u =ᵐ[volume.restrict K] v := ae_mono (Measure.restrict_mono hKΩ le_rfl) huv
  exact (hu.memLp_of_isCompact hKΩ hK).ae_eq hae

theorem ContDiffOn.memH1Loc {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 1 u Ω) :
    MemH1Loc Ω u := by
  have hDcont : ContinuousOn (fderiv ℝ u) Ω := hu.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  refine ⟨fun K hKΩ hK ↦ (hu.continuousOn.mono hKΩ).memLp_restrict_of_subset_isCompact
    hK hK.isClosed.measurableSet le_rfl 2, fderiv ℝ u, ?_,
    fun K hKΩ hK ↦ (hDcont.mono hKΩ).memLp_restrict_of_subset_isCompact
      hK hK.isClosed.measurableSet le_rfl 2⟩
  exact TauCeti.hasWeakFDerivOn_of_differentiableOn
    (hDcont.locallyIntegrableOn Ω.isOpen.measurableSet)
    fun x hx ↦ (hu.differentiableOn one_ne_zero).differentiableAt (Ω.isOpen.mem_nhds hx)

private def w12WeakDeriv {W : Opens E₂} (v : TauCeti.W12Complex volume W) (x : E₂) :
    E₂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (TauCeti.W12Complex.gradRe v x)) +
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      (Complex.ofRealCLM.comp (innerSL ℝ (TauCeti.W12Complex.gradIm v x)))

private theorem w12WeakDeriv_hasWeakFDerivOn {W : Opens E₂} (v : TauCeti.W12Complex volume W) :
    TauCeti.HasWeakFDerivOn volume W (TauCeti.W12Complex.value v) (w12WeakDeriv v) := by
  let iCLM : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  have hre : TauCeti.HasWeakFDerivOn volume W (fun x ↦ (TauCeti.W1p.value v.re x : ℂ))
      (fun x ↦ Complex.ofRealCLM.comp (innerSL ℝ (TauCeti.W12Complex.gradRe v x))) := by
    simpa only [TauCeti.W12Complex.gradRe_def, Complex.ofRealCLM_apply] using
      (TauCeti.W1p.hasWeakFDerivOn v.re).clm_comp Complex.ofRealCLM
  have him : TauCeti.HasWeakFDerivOn volume W
      (fun x ↦ Complex.I * (TauCeti.W1p.value v.im x : ℂ))
      (fun x ↦ (iCLM.comp Complex.ofRealCLM).comp
        (innerSL ℝ (TauCeti.W12Complex.gradIm v x))) := by
    have hL := (TauCeti.W1p.hasWeakFDerivOn v.im).clm_comp (iCLM.comp Complex.ofRealCLM)
    simpa only [TauCeti.W12Complex.gradIm_def, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, iCLM, ContinuousLinearMap.mul_apply'] using hL
  refine ((hre.add him).congr_ae
    (Filter.EventuallyEq.symm (TauCeti.W12Complex.value_apply_ae v))).congr_ae_deriv ?_
  refine .of_forall fun x ↦ ?_
  ext y
  simp [w12WeakDeriv, iCLM]

private theorem w12WeakDeriv_memLp {W : Opens E₂} (v : TauCeti.W12Complex volume W) :
    MemLp (w12WeakDeriv v) 2 (volume.restrict W) := by
  let L₁ : E₂ →L[ℝ] (E₂ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ E₂ ℝ ℂ Complex.ofRealCLM).comp (innerSL ℝ)
  let L₂ : E₂ →L[ℝ] (E₂ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ E₂ ℝ ℂ
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM)).comp (innerSL ℝ)
  have hre : MemLp (fun x ↦ L₁ (TauCeti.W12Complex.gradRe v x)) 2 (volume.restrict W) :=
    L₁.comp_memLp' (Lp.memLp (TauCeti.W12Complex.gradRe v))
  have him : MemLp (fun x ↦ L₂ (TauCeti.W12Complex.gradIm v x)) 2 (volume.restrict W) :=
    L₂.comp_memLp' (Lp.memLp (TauCeti.W12Complex.gradIm v))
  refine (hre.add him).ae_eq (.of_forall fun x ↦ ?_)
  ext y
  simp [L₁, L₂, w12WeakDeriv]

/-- Every element of `TauCeti.W12Complex volume W` lies in `H¹_loc(W; ℂ)`. -/
theorem w12Complex_memH1Loc {W : Opens (EuclideanSpace ℝ (Fin 2))}
    (v : TauCeti.W12Complex volume W) :
    MemH1Loc W (TauCeti.W12Complex.value v) := by
  refine ⟨fun K hKW _ ↦ (Lp.memLp (TauCeti.W12Complex.value v)).mono_measure
    (Measure.restrict_mono hKW le_rfl),
    w12WeakDeriv v, w12WeakDeriv_hasWeakFDerivOn v, fun K hKW _ ↦
    (w12WeakDeriv_memLp v).mono_measure (Measure.restrict_mono hKW le_rfl)⟩

/-- Forward bridge: any `u ∈ H¹_loc(Ω; ℂ)` restricts to an element of `TauCeti.W12Complex volume W`
on every relatively compact open subdomain `W` with `closure W ⊆ Ω`. -/
theorem MemH1Loc.exists_w12Complex {Ω W : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : MemH1Loc Ω u) (hW : W ≤ Ω)
    (hKc : IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin 2)))))
    (hKΩ : closure (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω) :
    ∃ v : TauCeti.W12Complex volume W,
      TauCeti.W12Complex.value v =ᵐ[volume.restrict W] u := by
  obtain ⟨D, hD, hDK⟩ := hu.exists_hasWeakFDerivOn
  have huW : MemLp u 2 (volume.restrict W) :=
    (hu.memLp_of_isCompact hKΩ hKc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hDW : MemLp D 2 (volume.restrict W) :=
    (hDK _ hKΩ hKc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  let CRe : (E₂ →L[ℝ] ℂ) →L[ℝ] (E₂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E₂ ℂ ℝ Complex.reCLM
  let CIm : (E₂ →L[ℝ] ℂ) →L[ℝ] (E₂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ E₂ ℂ ℝ Complex.imCLM
  obtain ⟨vRe, hvRe, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Complex.reCLM.comp_memLp' huW) (CRe.comp_memLp' hDW) ((hD.mono hW).clm_comp Complex.reCLM)
  obtain ⟨vIm, hvIm, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (Complex.imCLM.comp_memLp' huW) (CIm.comp_memLp' hDW) ((hD.mono hW).clm_comp Complex.imCLM)
  refine ⟨TauCeti.W12Complex.mk vRe vIm, ?_⟩
  filter_upwards [TauCeti.W12Complex.value_apply_ae (TauCeti.W12Complex.mk vRe vIm),
    hvRe, hvIm] with x hx hrx hix
  rw [hx, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, hrx, hix]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (u x)

/-- Characterization of `H¹_loc(Ω; ℂ)`: a function lies in `H¹_loc(Ω; ℂ)` if and only if its
restriction to every relatively compact open subdomain `W` (`closure W ⊆ Ω`) belongs to
`TauCeti.W12Complex volume W`. -/
theorem memH1Loc_iff_forall_w12Complex {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} :
    MemH1Loc Ω u ↔
      ∀ W : Opens (EuclideanSpace ℝ (Fin 2)), W ≤ Ω →
        IsCompact (closure (W : Set (EuclideanSpace ℝ (Fin 2)))) →
        closure (W : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Ω →
        ∃ v : TauCeti.W12Complex volume W,
          TauCeti.W12Complex.value v =ᵐ[volume.restrict W] u := by
  refine ⟨fun hu W hW hKc hKΩ ↦ hu.exists_w12Complex hW hKc hKΩ, fun h ↦ ?_⟩
  classical
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let K : CompactExhaustion Ω := CompactExhaustion.choice Ω
  let W : ℕ → Opens E₂ := fun n ↦
    ⟨(Subtype.val : Ω → E₂) '' interior (K (n + 1)),
      Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior⟩
  have hW_le : ∀ n, W n ≤ Ω := by
    intro n x hx
    rcases hx with ⟨y, -, rfl⟩
    exact y.2
  have hW_cpt : ∀ n, IsCompact (closure (W n : Set E₂)) ∧ closure (W n : Set E₂) ⊆ Ω := by
    intro n
    have hKc : IsCompact ((Subtype.val : Ω → E₂) '' K (n + 1)) :=
      (K.isCompact (n + 1)).image continuous_subtype_val
    have hsub : (W n : Set E₂) ⊆ (Subtype.val : Ω → E₂) '' K (n + 1) :=
      image_mono interior_subset
    have hcl : closure (W n : Set E₂) ⊆ (Subtype.val : Ω → E₂) '' K (n + 1) :=
      closure_minimal hsub hKc.isClosed
    refine ⟨hKc.of_isClosed_subset isClosed_closure hcl, hcl.trans ?_⟩
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hW_mono : Monotone W := fun m n hmn ↦
    image_mono (interior_mono (K.subset (Nat.add_le_add_right hmn 1)))
  have hW_cover : ∀ x ∈ (Ω : Set E₂), ∃ n, x ∈ (W n : Set E₂) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := K.exists_mem (⟨x, hx⟩ : Ω)
    exact ⟨n, ⟨x, hx⟩, K.subset_interior_succ n hn, rfl⟩
  have hcompact_sub : ∀ S : Set E₂, S ⊆ Ω → IsCompact S → ∃ m : ℕ, S ⊆ (W m : Set E₂) := by
    intro S hSΩ hSc
    obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun n ↦ (W n : Set E₂)) (fun n ↦ (W n).isOpen)
      fun x hx ↦ mem_iUnion.2 (hW_cover x (hSΩ hx))
    refine ⟨t.sup id, fun x hx ↦ ?_⟩
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (ht hx)
    exact hW_mono (Finset.le_sup (f := id) hn) hxn
  choose v hv using fun n ↦ h (W n) (hW_le n) (hW_cpt n).1 (hW_cpt n).2
  let idx : E₂ → ℕ := fun x ↦ if hx : x ∈ (Ω : Set E₂) then Nat.find (hW_cover x hx) else 0
  let D : E₂ → (E₂ →L[ℝ] ℂ) := fun x ↦ w12WeakDeriv (v (idx x)) x
  have hD_agree : ∀ m : ℕ, D =ᵐ[volume.restrict (W m)] w12WeakDeriv (v m) := by
    intro m
    have hpair : ∀ n ≤ m,
        w12WeakDeriv (v n) =ᵐ[volume.restrict (W n)] w12WeakDeriv (v m) := fun n hnm ↦ by
      have h1 : TauCeti.HasWeakFDerivOn volume (W n) u (w12WeakDeriv (v n)) :=
        (w12WeakDeriv_hasWeakFDerivOn (v n)).congr_ae (hv n)
      have h2 : TauCeti.HasWeakFDerivOn volume (W n) u (w12WeakDeriv (v m)) :=
        ((w12WeakDeriv_hasWeakFDerivOn (v m)).congr_ae (hv m)).mono (hW_mono hnm)
      exact h1.ae_eq h2
    have hall : ∀ᵐ x ∂volume.restrict (W m),
        ∀ n : Fin (m + 1), x ∈ (W n : Set E₂) →
          w12WeakDeriv (v n) x = w12WeakDeriv (v m) x := by
      rw [Filter.eventually_all]
      intro n
      have hres :=
        (ae_restrict_iff' (W n).isOpen.measurableSet).1 (hpair n.1 (Nat.lt_succ_iff.1 n.2))
      exact hres.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [hall, ae_restrict_mem (W m).isOpen.measurableSet] with x hx hxm
    have hxΩ : x ∈ (Ω : Set E₂) := hW_le m hxm
    have hidx_eq : idx x = Nat.find (hW_cover x hxΩ) := by
      dsimp [idx]; split_ifs; rfl
    have hidx_le : idx x ≤ m := hidx_eq ▸ Nat.find_le hxm
    have hidx_mem : x ∈ (W (idx x) : Set E₂) := hidx_eq ▸ Nat.find_spec (hW_cover x hxΩ)
    exact hx ⟨idx x, Nat.lt_succ_of_le hidx_le⟩ hidx_mem
  have hu_loc : LocallyIntegrableOn u Ω volume := by
    intro x hx
    obtain ⟨m, hxm⟩ := hW_cover x hx
    have hfin : IsFiniteMeasure (volume.restrict (W m : Set E₂)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        (measure_mono subset_closure).trans_lt (hW_cpt m).1.measure_lt_top⟩
    have hint : IntegrableOn u (W m : Set E₂) volume :=
      ((Lp.memLp (TauCeti.W12Complex.value (v m))).ae_eq (hv m)).integrable one_le_two
    exact ⟨W m, nhdsWithin_le_nhds ((W m).isOpen.mem_nhds hxm), hint⟩
  have hD_weak : TauCeti.HasWeakFDerivOn volume Ω u D := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro w
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hu_loc, fun x hx ↦ ?_, fun φ ↦ ?_⟩
    · obtain ⟨m, hxm⟩ := hW_cover x hx
      have hfin : IsFiniteMeasure (volume.restrict (W m : Set E₂)) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using
          (measure_mono subset_closure).trans_lt (hW_cpt m).1.measure_lt_top⟩
      have hDm : MemLp (fun y ↦ w12WeakDeriv (v m) y w) 2 (volume.restrict (W m)) :=
        (ContinuousLinearMap.apply ℝ ℂ w).comp_memLp' (w12WeakDeriv_memLp (v m))
      have hDw : MemLp (fun y ↦ D y w) 2 (volume.restrict (W m)) :=
        hDm.ae_eq ((hD_agree m).mono fun y hy ↦ congrArg (· w) hy.symm)
      exact ⟨W m, nhdsWithin_le_nhds ((W m).isOpen.mem_nhds hxm), hDw.integrable one_le_two⟩
    · obtain ⟨m, hm⟩ := hcompact_sub (tsupport (φ : E₂ → ℝ)) φ.tsupport_subset φ.hasCompactSupport
      let φ' : 𝓓(W m, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hm⟩
      have hwm : TauCeti.HasWeakFDerivOn volume (W m) u D :=
        (((w12WeakDeriv_hasWeakFDerivOn (v m)).congr_ae (hv m)).congr_ae_deriv (hD_agree m).symm)
      exact (hwm.hasWeakLineDerivOn w).integral_lineDeriv_smul_eq_neg_integral_smul φ'
  refine ⟨fun S hSΩ hSc ↦ ?_, D, hD_weak, fun S hSΩ hSc ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hcompact_sub S hSΩ hSc
    exact ((Lp.memLp (TauCeti.W12Complex.value (v m))).ae_eq (hv m)).mono_measure
      (Measure.restrict_mono hm le_rfl)
  · obtain ⟨m, hm⟩ := hcompact_sub S hSΩ hSc
    exact ((w12WeakDeriv_memLp (v m)).ae_eq (hD_agree m).symm).mono_measure
      (Measure.restrict_mono hm le_rfl)

end LocalSobolev

/-! ### Distributional Helmholtz residual -/

section HelmholtzResidual

/-- Distributional Helmholtz residual `-Δ u - k² u = f ∈ L²(Ω)` on an open set `Ω ⊆ ℝ²`.
Includes `LocallyIntegrableOn u Ω volume` so the test-function integrals never degenerate. -/
def HasDistHelmholtzResidual (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, (-(Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) - k ^ 2 * φ x) • u x =
        ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • f x

theorem hasDistHelmholtzResidual_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasDistHelmholtzResidual Ω k u f ↔
      LocallyIntegrableOn u Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, (-(Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) - k ^ 2 * φ x) • u x =
            ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • f x := Iff.rfl

theorem hasDistHelmholtzResidual_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {k : ℝ}
    {u f : EuclideanSpace ℝ (Fin 2) → ℂ} :
    HasDistHelmholtzResidual Ω k u f ↔
      LocallyIntegrableOn u Ω volume ∧ MemLp f 2 (volume.restrict Ω) ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x, (-(Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) - k ^ 2 * φ x) • u x =
            ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • f x := Iff.rfl

theorem HasDistHelmholtzResidual.locallyIntegrableOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {k : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h : HasDistHelmholtzResidual Ω k u f) : LocallyIntegrableOn u Ω volume := h.1

theorem HasDistHelmholtzResidual.memLp
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {k : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h : HasDistHelmholtzResidual Ω k u f) : MemLp f 2 (volume.restrict Ω) := h.2.1

theorem HasDistHelmholtzResidual.integral_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {k : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (h : HasDistHelmholtzResidual Ω k u f) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (-(Δ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) - k ^ 2 * φ x) • u x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • f x := h.2.2 φ

/-- Zero distributional Helmholtz residual is equivalent to `Elasticity.IsWeakHelmholtzOn`. -/
theorem hasDistHelmholtzResidual_zero_iff_isWeakHelmholtzOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {k : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ} :
    HasDistHelmholtzResidual Ω k u 0 ↔ Elasticity.IsWeakHelmholtzOn (k ^ 2) Ω u := by
  rw [hasDistHelmholtzResidual_iff, Elasticity.isWeakHelmholtzOn_iff]
  refine ⟨fun ⟨hloc, _, hint⟩ ↦ ⟨hloc, fun φ ↦ ?_⟩,
    fun ⟨hloc, hint⟩ ↦ ⟨hloc, MemLp.zero, fun φ ↦ ?_⟩⟩
  · have hφ := hint φ
    simp only [Pi.zero_apply, smul_zero, integral_zero] at hφ
    have hneg : (fun x ↦ (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * φ x) • u x) =
        fun x ↦ -((Δ (φ : E₂ → ℝ) x + k ^ 2 * φ x) • u x) := by
      funext x; simp only [Complex.real_smul]; push_cast; ring
    rw [hneg, integral_neg, neg_eq_zero] at hφ
    exact hφ
  · have hneg : (fun x ↦ (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * φ x) • u x) =
        fun x ↦ -((Δ (φ : E₂ → ℝ) x + k ^ 2 * φ x) • u x) := by
      funext x; simp only [Complex.real_smul]; push_cast; ring
    rw [hneg, integral_neg, hint φ, neg_zero]
    simp

/-- A `C²` function on `Ω` whose classical Helmholtz residual `-Δ u - k² u` belongs to `L²(Ω)`
satisfies `HasDistHelmholtzResidual`. -/
theorem ContDiffOn.hasDistHelmholtzResidual_of_memLp
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {k : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hf : MemLp (fun x ↦ -Δ u x - (k ^ 2 : ℂ) * u x) 2 (volume.restrict Ω)) :
    HasDistHelmholtzResidual Ω k u (fun x ↦ -Δ u x - (k ^ 2 : ℂ) * u x) := by
  have hloc : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hloc, hf, fun φ ↦ ?_⟩
  have hΔloc : LocallyIntegrableOn (Δ u) Ω volume :=
    (hu.continuousOn_laplacian Ω.isOpen).locallyIntegrableOn Ω.isOpen.measurableSet
  have h1 : Integrable (fun x ↦ Δ (φ : E₂ → ℝ) x • u x) volume := by
    simpa only [TestFunction.laplacianCLM_apply] using
      TestFunction.integrable_smul (LineDeriv.laplacianCLM ℝ E₂ (𝓓(Ω, ℝ)) φ) hloc
  have h2 : Integrable (fun x ↦ (k ^ 2 * (φ : E₂ → ℝ) x) • u x) volume :=
    ((TestFunction.integrable_smul φ hloc).const_mul (k ^ 2 : ℂ)).congr
      (.of_forall fun x ↦ by simp only [Complex.real_smul]; push_cast; ring)
  have h3 : Integrable (fun x ↦ (φ : E₂ → ℝ) x • (-Δ u x)) volume :=
    (TestFunction.integrable_smul φ hΔloc).neg.congr (.of_forall fun x ↦ by simp)
  have h4 : Integrable (fun x ↦ (φ : E₂ → ℝ) x • ((k ^ 2 : ℂ) * u x)) volume :=
    ((TestFunction.integrable_smul φ hloc).const_mul (k ^ 2 : ℂ)).congr
      (.of_forall fun x ↦ by simp only [Complex.real_smul]; ring)
  have hlhs : ∫ x, (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * (φ : E₂ → ℝ) x) • u x =
      (-∫ x, Δ (φ : E₂ → ℝ) x • u x) - ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x := by
    calc ∫ x, (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * (φ : E₂ → ℝ) x) • u x
        = ∫ x, (-fun y ↦ Δ (φ : E₂ → ℝ) y • u y) x - (k ^ 2 * (φ : E₂ → ℝ) x) • u x :=
          integral_congr_ae (.of_forall fun x ↦ by
            simp only [Pi.neg_apply, Complex.real_smul]; push_cast; ring)
      _ = (∫ x, (-fun y ↦ Δ (φ : E₂ → ℝ) y • u y) x) -
          ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x := integral_sub h1.neg h2
      _ = (-∫ x, Δ (φ : E₂ → ℝ) x • u x) - ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x := by
          congr 1; exact integral_neg _
  rw [hlhs, hu.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ]
  have hmul : ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x =
      ∫ x, (φ : E₂ → ℝ) x • ((k ^ 2 : ℂ) * u x) :=
    integral_congr_ae (.of_forall fun x ↦ by simp only [Complex.real_smul]; push_cast; ring)
  calc (-∫ x, (φ : E₂ → ℝ) x • Δ u x) - ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x
      = (∫ x, (φ : E₂ → ℝ) x • (-Δ u x)) - ∫ x, (φ : E₂ → ℝ) x • ((k ^ 2 : ℂ) * u x) := by
        rw [hmul]
        congr 1
        rw [← integral_neg]
        exact integral_congr_ae (.of_forall fun x ↦ by simp)
    _ = ∫ x, (φ : E₂ → ℝ) x • (-Δ u x) - (φ : E₂ → ℝ) x • ((k ^ 2 : ℂ) * u x) :=
        (integral_sub h3 h4).symm
    _ = ∫ x, (φ : E₂ → ℝ) x • (-Δ u x - (k ^ 2 : ℂ) * u x) :=
        integral_congr_ae (.of_forall fun x ↦ by simp [smul_sub])

/-- Equivalence between `L²(Ω)` norm bound `‖hf.toLp f‖ ≤ ε` and `eLpNorm` bound
`eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal ε` for `0 ≤ ε`. -/
theorem norm_toLp_le_iff_eLpNorm_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : MemLp f 2 (volume.restrict Ω))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖hf.toLp f‖ ≤ ε ↔ eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal ε := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal hε,
    ENNReal.toReal_le_toReal hf.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hε]

end HelmholtzResidual

/-! ### Weak Dirichlet and Neumann boundary conditions -/

section BoundaryConditions

/-- Weak Dirichlet boundary condition `u = 0` on `Γ ⊆ ∂Ω`: for every bounded open `W ≤ Ω`
whose boundary only meets `tsupport u` inside `Γ`, any `H¹(W)` representative of `u` belongs to
the mixed boundary Sobolev space `TauCeti.mixedSubmodule volume W Γ`. -/
def HasWeakDirichletBC (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∀ (W : Opens (EuclideanSpace ℝ (Fin 2))), W ≤ Ω →
    Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin 2))) →
    frontier (W : Set (EuclideanSpace ℝ (Fin 2))) ∩ tsupport u ⊆ Γ →
    ∀ v : TauCeti.W12Complex volume W,
      TauCeti.W12Complex.value v =ᵐ[volume.restrict W] u →
      v ∈ TauCeti.mixedSubmodule volume W Γ

theorem hasWeakDirichletBC_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasWeakDirichletBC Ω Γ u ↔
      ∀ (W : Opens (EuclideanSpace ℝ (Fin 2))), W ≤ Ω →
        Bornology.IsBounded (W : Set (EuclideanSpace ℝ (Fin 2))) →
        frontier (W : Set (EuclideanSpace ℝ (Fin 2))) ∩ tsupport u ⊆ Γ →
        ∀ v : TauCeti.W12Complex volume W,
          TauCeti.W12Complex.value v =ᵐ[volume.restrict W] u →
          v ∈ TauCeti.mixedSubmodule volume W Γ := Iff.rfl

/-- Weak Neumann boundary condition `∂_n u = 0` on `Γ ⊆ ∂Ω` for `-Δ u - k² u = f`: there exists
a weak derivative `D` of `u` on `Ω` satisfying the variational Green identity against every
smooth compactly supported test function `ψ : ℝ² → ℂ` vanishing near `∂Ω \ Γ`, with explicit
`IntegrableOn` guards on `Ω` so the integrals never evaluate junk defaults. -/
def HasWeakNeumannBC (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ∃ D : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
    TauCeti.HasWeakFDerivOn volume Ω u D ∧
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
        Disjoint (tsupport ψ) (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Γ) →
        IntegrableOn (fun x ↦
          (∑ i : Fin 2, D x (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 2) ℝ i)) -
          (k ^ 2 : ℂ) * ψ x * u x) Ω volume ∧
        IntegrableOn (fun x ↦ ψ x * f x) Ω volume ∧
        ∫ x in Ω,
          ((∑ i : Fin 2, D x (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 2) ℝ i)) -
          (k ^ 2 : ℂ) * ψ x * u x) =
          ∫ x in Ω, ψ x * f x

theorem hasWeakNeumannBC_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) (k : ℝ)
    (u f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    HasWeakNeumannBC Ω Γ k u f ↔
      ∃ D : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ),
        TauCeti.HasWeakFDerivOn volume Ω u D ∧
          ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℂ, ContDiff ℝ ⊤ ψ → HasCompactSupport ψ →
            Disjoint (tsupport ψ) (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Γ) →
            IntegrableOn (fun x ↦
              (∑ i : Fin 2, D x (EuclideanSpace.basisFun (Fin 2) ℝ i) *
                fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 2) ℝ i)) -
              (k ^ 2 : ℂ) * ψ x * u x) Ω volume ∧
            IntegrableOn (fun x ↦ ψ x * f x) Ω volume ∧
            ∫ x in Ω,
              ((∑ i : Fin 2, D x (EuclideanSpace.basisFun (Fin 2) ℝ i) *
                fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 2) ℝ i)) -
              (k ^ 2 : ℂ) * ψ x * u x) =
              ∫ x in Ω, ψ x * f x := Iff.rfl

private theorem w12ZeroSubmodule_le_mixedSubmodule_of_disjoint
    {W : Opens E₂} {Γ : Set E₂} (hdisj : Disjoint (W : Set E₂) Γ) :
    TauCeti.w12ZeroSubmodule volume W ≤ TauCeti.mixedSubmodule volume W Γ := by
  intro u hu
  have hreal_test : ∀ φ : 𝓓(W, ℝ),
      TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume W 2 φ) 0 ∈
        TauCeti.mixedSubmodule volume W Γ := by
    intro φ
    let ψ : E₂ → ℂ := fun x ↦ ((φ x : ℝ) : ℂ)
    have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
    have hψcpt : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
    have hψdisj : Disjoint (tsupport ψ) Γ := by
      rw [Set.disjoint_left]
      intro x hx hxΓ
      have hmem : x ∈ (W : Set E₂) :=
        ((tsupport_comp_subset Complex.ofReal_zero (φ : E₂ → ℝ)).trans φ.tsupport_subset) hx
      exact Set.disjoint_left.mp hdisj hmem hxΓ
    have heq : TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume W 2 φ) 0 =
        TauCeti.W12Complex.ofSmoothCompactSupport (mu := volume) (Omega := W) hψ hψcpt := by
      refine TauCeti.W12Complex.ext_value (Lp.ext ?_)
      have hzero_val : TauCeti.W1p.value (0 : TauCeti.W1p volume W 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      filter_upwards [TauCeti.W12Complex.value_apply_ae
          (TauCeti.W12Complex.mk (TauCeti.W1p.ofTestFunctionₗ volume W 2 φ) 0),
        TauCeti.W12Complex.value_ofSmoothCompactSupport_ae (mu := volume) (Omega := W) hψ hψcpt,
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := W) (p := 2) φ,
        Lp.coeFn_zero ℝ 2 (volume.restrict (W : Set E₂))] with x h1 h2 h3 h0
      rw [h1, h2, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h3, hzero_val, h0,
        Pi.zero_apply]
      simp [ψ]
    rw [heq]
    exact TauCeti.ofSmoothCompactSupport_mem_mixedSubmodule hψ hψcpt hψdisj
  have hreal_mem : ∀ w : TauCeti.W1p volume W 2, w ∈ TauCeti.w1p0Submodule volume W 2 →
      TauCeti.W12Complex.mk w 0 ∈ TauCeti.mixedSubmodule volume W Γ := by
    have hcont : Continuous (fun w : TauCeti.W1p volume W 2 ↦ TauCeti.W12Complex.mk w 0) := by
      rw [continuous_iff_continuousAt]
      intro w
      rw [ContinuousAt, TauCeti.W12Complex.tendsto_iff_re_im]
      exact ⟨tendsto_id, tendsto_const_nhds⟩
    exact fun w hw ↦ TauCeti.w1p0Submodule_subset_of_isClosed
      ((TauCeti.mixedSubmodule_isClosed Γ).preimage hcont) hreal_test hw
  have hdecomp : u = TauCeti.W12Complex.mk u.re 0 +
      Complex.I • TauCeti.W12Complex.mk u.im 0 := by
    ext <;> simp
  rw [hdecomp]
  have ⟨hre, him⟩ := (TauCeti.mem_w12ZeroSubmodule_iff u).mp hu
  exact (TauCeti.mixedSubmodule volume W Γ).add_mem (hreal_mem u.re hre)
    ((TauCeti.mixedSubmodule volume W Γ).smul_mem Complex.I (hreal_mem u.im him))

/-- If `tsupport u ⊆ K ⊆ Ω` with `K` compact and `Γ ⊆ frontier Ω`, then `HasWeakDirichletBC`
holds automatically. -/
theorem hasWeakDirichletBC_of_tsupport_subset_compact_open
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {Γ K : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hΓ : Γ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (htsupp : tsupport u ⊆ K) :
    HasWeakDirichletBC Ω Γ u := by
  intro W hW _ hfr v hv
  let K' : Set E₂ := closure (W : Set E₂) ∩ tsupport u
  have hK'c : IsCompact K' := hK.of_isClosed_subset
    (isClosed_closure.inter (isClosed_tsupport u))
    (Set.inter_subset_right.trans htsupp)
  have hK'W : K' ⊆ (W : Set E₂) := by
    intro x ⟨hxcl, hxu⟩
    by_contra hxW
    have hxfr : x ∈ frontier (W : Set E₂) := ⟨hxcl, by rwa [W.isOpen.interior_eq]⟩
    have hxΓ : x ∈ Γ := hfr ⟨hxfr, hxu⟩
    have hxΩ : x ∈ (Ω : Set E₂) := hKΩ (htsupp hxu)
    exact (hΓ hxΓ).2 (Ω.isOpen.interior_eq.symm ▸ hxΩ)
  have hre0 : ∀ᵐ x ∂volume.restrict W, x ∉ K' → TauCeti.W1p.value v.re x = 0 := by
    filter_upwards [TauCeti.W12Complex.re_value_apply_ae v, hv,
      ae_restrict_mem W.isOpen.measurableSet] with x hre hval hxW hxK'
    have hxu : x ∉ tsupport u := fun h ↦ hxK' ⟨subset_closure hxW, h⟩
    rw [← hre, hval, image_eq_zero_of_notMem_tsupport hxu, Complex.zero_re]
  have him0 : ∀ᵐ x ∂volume.restrict W, x ∉ K' → TauCeti.W1p.value v.im x = 0 := by
    filter_upwards [TauCeti.W12Complex.im_value_apply_ae v, hv,
      ae_restrict_mem W.isOpen.measurableSet] with x him hval hxW hxK'
    have hxu : x ∉ tsupport u := fun h ↦ hxK' ⟨subset_closure hxW, h⟩
    rw [← him, hval, image_eq_zero_of_notMem_tsupport hxu, Complex.zero_im]
  have hv0 : v ∈ TauCeti.w12ZeroSubmodule volume W :=
    (TauCeti.mem_w12ZeroSubmodule_iff v).2
      ⟨TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK'c hK'W hre0,
       TauCeti.W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK'c hK'W him0⟩
  have hdisj : Disjoint (W : Set E₂) Γ := by
    rw [Set.disjoint_left]
    intro x hxW hxΓ
    exact (hΓ hxΓ).2 (Ω.isOpen.interior_eq.symm ▸ hW hxW)
  exact w12ZeroSubmodule_le_mixedSubmodule_of_disjoint hdisj hv0

private theorem hasDistHelmholtzResidual_test_identity
    {Ω : Opens E₂} {k : ℝ} {u f : E₂ → ℂ} {D' : E₂ → (E₂ →L[ℝ] ℂ)}
    (hD : TauCeti.HasWeakFDerivOn volume Ω u D')
    (hres : HasDistHelmholtzResidual Ω k u f) (φ : 𝓓(Ω, ℝ)) :
    (∫ x, D' x (EuclideanSpace.basisFun (Fin 2) ℝ 0) *
        (fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.basisFun (Fin 2) ℝ 0) : ℂ) +
      D' x (EuclideanSpace.basisFun (Fin 2) ℝ 1) *
        (fderiv ℝ (φ : E₂ → ℝ) x (EuclideanSpace.basisFun (Fin 2) ℝ 1) : ℂ)) -
      ∫ x, (k ^ 2 : ℂ) * ((φ : E₂ → ℝ) x : ℂ) * u x =
      ∫ x, ((φ : E₂ → ℝ) x : ℂ) * f x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : E₂ → ℝ)) := φ.contDiff.fderiv_right (by simp)
  have hline : ∀ y v, lineDeriv ℝ (φ : E₂ → ℝ) y v = fderiv ℝ (φ : E₂ → ℝ) y v := fun y v ↦
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hΔφ : ∀ x, Δ (φ : E₂ → ℝ) x =
      ∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E₂ → ℝ) y (b i)) x (b i) := fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hφ1.differentiable one_ne_zero x)
  have hdir : ∀ i : Fin 2,
      ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E₂ → ℝ) y (b i)) x (b i) • u x =
        -∫ x, fderiv ℝ (φ : E₂ → ℝ) x (b i) • D' x (b i) := fun i ↦ by
    have e := (hD.hasWeakLineDerivOn (b i)).integral_lineDeriv_smul_eq_neg_integral_smul
      (TestFunction.lineDerivCLM ℝ (b i) φ)
    rw [TestFunction.coe_lineDerivCLM] at e
    simp_rw [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv, hline] at e
    exact e
  have hint₁ : ∀ i : Fin 2,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E₂ → ℝ) y (b i)) x (b i) • u x)
        volume := fun i ↦ by
    have := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hD.locallyIntegrableOn
      (TestFunction.lineDerivCLM ℝ (b i) φ) (b i)
    rw [TestFunction.coe_lineDerivCLM] at this
    simpa only [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv] using this
  have hint₂ : ∀ i : Fin 2,
      Integrable (fun x ↦ fderiv ℝ (φ : E₂ → ℝ) x (b i) • D' x (b i)) volume := fun i ↦ by
    have := TestFunction.integrable_smul (TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓(Ω, ℝ))
      (hD.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
    rw [TestFunction.coe_lineDerivCLM] at this
    simpa only [hline] using this
  have hΔ_int : ∫ x, (-(Δ (φ : E₂ → ℝ) x)) • u x =
      (∫ x, D' x (b 0) * (fderiv ℝ (φ : E₂ → ℝ) x (b 0) : ℂ) +
        D' x (b 1) * (fderiv ℝ (φ : E₂ → ℝ) x (b 1) : ℂ)) := by
    calc ∫ x, (-(Δ (φ : E₂ → ℝ) x)) • u x
        = -∫ x, Δ (φ : E₂ → ℝ) x • u x := by
          simp_rw [neg_smul]; exact integral_neg _
      _ = -∑ i : Fin 2,
          ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : E₂ → ℝ) y (b i)) x (b i) • u x := by
          congr 1
          simp_rw [hΔφ, Finset.sum_smul]
          exact integral_finsetSum _ fun i _ ↦ hint₁ i
      _ = ∑ i : Fin 2, ∫ x, fderiv ℝ (φ : E₂ → ℝ) x (b i) • D' x (b i) := by
          simp_rw [hdir, Finset.sum_neg_distrib, neg_neg]
      _ = (∫ x, fderiv ℝ (φ : E₂ → ℝ) x (b 0) • D' x (b 0)) +
          (∫ x, fderiv ℝ (φ : E₂ → ℝ) x (b 1) • D' x (b 1)) := by
          rw [Fin.sum_univ_two]
      _ = ∫ x, fderiv ℝ (φ : E₂ → ℝ) x (b 0) • D' x (b 0) +
          fderiv ℝ (φ : E₂ → ℝ) x (b 1) • D' x (b 1) :=
          (integral_add (hint₂ 0) (hint₂ 1)).symm
      _ = _ := integral_congr_ae (.of_forall fun x ↦ by
          simp [Complex.real_smul, mul_comm])
  have hiΔ : Integrable (fun x ↦ (-(Δ (φ : E₂ → ℝ) x)) • u x) volume := by
    have := (hint₁ 0).add (hint₁ 1)
    have heq : (fun x ↦ (-(Δ (φ : E₂ → ℝ) x)) • u x) =
        -(fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : E₂ → ℝ) y (b 0)) x (b 0) • u x +
          fderiv ℝ (fun y ↦ fderiv ℝ (φ : E₂ → ℝ) y (b 1)) x (b 1) • u x) := by
      funext x; simp [hΔφ, Fin.sum_univ_two, add_smul]
    rw [heq]
    exact this.neg
  have hik : Integrable (fun x ↦ (k ^ 2 * (φ : E₂ → ℝ) x) • u x) volume :=
    ((TestFunction.integrable_smul φ hD.locallyIntegrableOn).const_mul (k ^ 2 : ℂ)).congr
      (.of_forall fun x ↦ by simp only [Complex.real_smul]; push_cast; ring)
  have hresφ := hres.integral_eq φ
  have hlhs : ∫ x, (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * (φ : E₂ → ℝ) x) • u x =
      (∫ x, (-(Δ (φ : E₂ → ℝ) x)) • u x) - ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x := by
    have hsub : ∫ x, (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * (φ : E₂ → ℝ) x) • u x =
        ∫ x, (-(Δ (φ : E₂ → ℝ) x)) • u x - (k ^ 2 * (φ : E₂ → ℝ) x) • u x :=
      integral_congr_ae (.of_forall fun x ↦ sub_smul _ _ _)
    rw [hsub, integral_sub hiΔ hik]
  rw [hlhs, hΔ_int] at hresφ
  have hmul : ∫ x, (k ^ 2 * (φ : E₂ → ℝ) x) • u x =
      ∫ x, (k ^ 2 : ℂ) * ((φ : E₂ → ℝ) x : ℂ) * u x :=
    integral_congr_ae (.of_forall fun x ↦ by simp only [Complex.real_smul]; push_cast; ring)
  have hrhs : ∫ x, (φ : E₂ → ℝ) x • f x = ∫ x, ((φ : E₂ → ℝ) x : ℂ) * f x :=
    integral_congr_ae (.of_forall fun x ↦ by simp [Complex.real_smul])
  rw [hmul, hrhs] at hresφ
  exact hresφ

/-- If `tsupport u ⊆ K ⊆ Ω` with `K` compact, `MemH1Loc Ω u`, and
`HasDistHelmholtzResidual Ω k u f`, then `HasWeakNeumannBC Ω Γ k u f` holds automatically for any
`Γ`. -/
theorem hasWeakNeumannBC_of_tsupport_subset_compact_open
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {Γ K : Set (EuclideanSpace ℝ (Fin 2))}
    {k : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (htsupp : tsupport u ⊆ K)
    (hH1 : MemH1Loc Ω u) (hres : HasDistHelmholtzResidual Ω k u f) :
    HasWeakNeumannBC Ω Γ k u f := by
  obtain ⟨D, hD, hDK⟩ := hH1.exists_hasWeakFDerivOn
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hu_off : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → u x = 0 :=
    .of_forall fun x hxK ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hxK (htsupp h)
  have hD_off : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict Ω, x ∉ K → D x (b i) = 0 := fun i ↦
    (hD.hasWeakLineDerivOn (b i)).ae_eq_zero_of_isOpen hK.isClosed.isOpen_compl hu_off
  have hf_off : ∀ᵐ x ∂volume.restrict Ω, x ∉ K → f x = 0 := by
    let U : Opens E₂ := ⟨(Ω : Set E₂) \ K, Ω.isOpen.sdiff hK.isClosed⟩
    have hf_loc : LocallyIntegrableOn f U volume :=
      ((Lp.locallyIntegrableOn (hres.memLp.toLp f) (by norm_num)).congr
        hres.memLp.coeFn_toLp).mono_set Set.sdiff_subset
    have hzero := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf_loc
      fun g hg hgc hgs ↦ by
        let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs.trans Set.sdiff_subset⟩
        have h0 := hres.integral_eq φ
        have hu0 : ∫ x, (-(Δ (φ : E₂ → ℝ) x) - k ^ 2 * (φ : E₂ → ℝ) x) • u x = 0 := by
          refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
          dsimp
          by_cases hxg : x ∈ tsupport g
          · have hxK : x ∉ K := (hgs hxg).2
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (htsupp h), mul_zero]
          · have hΔφ : Δ (φ : E₂ → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hxg (TauCeti.tsupport_laplacian_subset g h)
            have hφ0 : (φ : E₂ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxg
            rw [hΔφ, hφ0]
            simp
        have h0' : (0 : ℂ) = ∫ x, g x • f x := by
          change (0 : ℂ) = ∫ x, (φ : E₂ → ℝ) x • f x
          rw [← h0, hu0]
        exact h0'.symm
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hzero] with x hx hxΩ hxK
    exact hx ⟨hxΩ, hxK⟩
  have hu_mem : MemLp u 2 (volume.restrict Ω) := by
    have hKu : MemLp (K.indicator u) 2 (volume.restrict Ω) :=
      ((memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet).2
        (hH1.memLp_of_isCompact hKΩ hK)).restrict Ω
    refine hKu.ae_eq ?_
    filter_upwards [hu_off] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  have hD_mem : ∀ i : Fin 2, MemLp (fun x ↦ D x (b i)) 2 (volume.restrict Ω) := fun i ↦ by
    have hKD : MemLp (K.indicator (fun x ↦ D x (b i))) 2 (volume.restrict Ω) := by
      have hDKi : MemLp (fun x ↦ D x (b i)) 2 (volume.restrict K) :=
        (ContinuousLinearMap.apply ℝ ℂ (b i)).comp_memLp' (hDK K hKΩ hK)
      exact ((memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet).2
        hDKi).restrict Ω
    refine hKD.ae_eq ?_
    filter_upwards [hD_off i] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  obtain ⟨χ, hχ, -, hχ_one, hχ_cpt, hχ_ts⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen hKΩ
  refine ⟨D, hD, fun ψ hψ hψc _ ↦ ?_⟩
  have hψ_mem : MemLp ψ 2 (volume.restrict Ω) :=
    (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict Ω
  have hdψ_mem : ∀ i : Fin 2,
      MemLp (fun x ↦ fderiv ℝ ψ x (b i)) 2 (volume.restrict Ω) := fun i ↦ by
    have hcont : Continuous (fun x ↦ fderiv ℝ ψ x (b i)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (b i)) :=
      (hψc.fderiv ℝ).comp_left (g := fun L : E₂ →L[ℝ] ℂ ↦ L (b i)) rfl
    exact (hcont.memLp_of_hasCompactSupport (p := 2) (μ := volume) hcpt).restrict Ω
  have hint_D : ∀ i : Fin 2,
      IntegrableOn (fun x ↦ D x (b i) * fderiv ℝ ψ x (b i)) Ω volume := fun i ↦
    (hD_mem i).integrable_mul (hdψ_mem i)
  have hint_u : IntegrableOn (fun x ↦ (k ^ 2 : ℂ) * ψ x * u x) Ω volume :=
    (hψ_mem.const_mul (k ^ 2 : ℂ)).integrable_mul hu_mem
  have hint_f : IntegrableOn (fun x ↦ ψ x * f x) Ω volume :=
    hψ_mem.integrable_mul hres.memLp
  have hint_lhs : IntegrableOn (fun x ↦
      (∑ i : Fin 2, D x (b i) * fderiv ℝ ψ x (b i)) - (k ^ 2 : ℂ) * ψ x * u x) Ω volume :=
    ((hint_D 0).add (hint_D 1)).congr_fun
      (fun x _ ↦ by simp [Fin.sum_univ_two]) Ω.isOpen.measurableSet |>.sub hint_u
  refine ⟨hint_lhs, hint_f, ?_⟩
  let φ₁_fn : E₂ → ℝ := fun x ↦ χ x * (ψ x).re
  let φ₂_fn : E₂ → ℝ := fun x ↦ χ x * (ψ x).im
  have hψre_cd : ContDiff ℝ ⊤ (fun x ↦ (ψ x).re) := Complex.reCLM.contDiff.comp hψ
  have hψim_cd : ContDiff ℝ ⊤ (fun x ↦ (ψ x).im) := Complex.imCLM.contDiff.comp hψ
  let φ₁ : 𝓓(Ω, ℝ) := ⟨φ₁_fn, hχ.mul (hψre_cd.of_le le_top), hχ_cpt.mul_right,
    tsupport_mul_subset_left.trans hχ_ts⟩
  let φ₂ : 𝓓(Ω, ℝ) := ⟨φ₂_fn, hχ.mul (hψim_cd.of_le le_top), hχ_cpt.mul_right,
    tsupport_mul_subset_left.trans hχ_ts⟩
  have hid₁ := hasDistHelmholtzResidual_test_identity hD hres φ₁
  have hid₂ := hasDistHelmholtzResidual_test_identity hD hres φ₂
  have hcomb :
      ((∫ x, D x (b 0) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 0) : ℂ) +
        D x (b 1) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 1) : ℂ)) -
        ∫ x, (k ^ 2 : ℂ) * ((φ₁ : E₂ → ℝ) x : ℂ) * u x) +
      Complex.I * ((∫ x, D x (b 0) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 0) : ℂ) +
        D x (b 1) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 1) : ℂ)) -
        ∫ x, (k ^ 2 : ℂ) * ((φ₂ : E₂ → ℝ) x : ℂ) * u x) =
      (∫ x, ((φ₁ : E₂ → ℝ) x : ℂ) * f x) + Complex.I * ∫ x, ((φ₂ : E₂ → ℝ) x : ℂ) * f x := by
    rw [hid₁, hid₂]
  have h_on_K : ∀ x ∈ K,
      ((φ₁ : E₂ → ℝ) x : ℂ) + Complex.I * ((φ₂ : E₂ → ℝ) x : ℂ) = ψ x ∧
      ∀ i : Fin 2, ((fderiv ℝ (φ₁ : E₂ → ℝ) x (b i) : ℂ) +
        Complex.I * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b i) : ℂ)) = fderiv ℝ ψ x (b i) := by
    intro x hx
    have h1 : (φ₁ : E₂ → ℝ) =ᶠ[𝓝 x] fun y ↦ (ψ y).re := by
      filter_upwards [hχ_one x hx] with y hy
      simp [φ₁, φ₁_fn, hy]
    have h2 : (φ₂ : E₂ → ℝ) =ᶠ[𝓝 x] fun y ↦ (ψ y).im := by
      filter_upwards [hχ_one x hx] with y hy
      simp [φ₂, φ₂_fn, hy]
    refine ⟨by rw [h1.eq_of_nhds, h2.eq_of_nhds, mul_comm Complex.I]; exact Complex.re_add_im (ψ x),
      fun i ↦ ?_⟩
    rw [h1.fderiv_eq, h2.fderiv_eq]
    have hre_fd : fderiv ℝ (fun y ↦ (ψ y).re) x = Complex.reCLM.comp (fderiv ℝ ψ x) :=
      (Complex.reCLM.hasFDerivAt.comp x
        ((hψ.differentiable (by simp)) x).hasFDerivAt).fderiv
    have him_fd : fderiv ℝ (fun y ↦ (ψ y).im) x = Complex.imCLM.comp (fderiv ℝ ψ x) :=
      (Complex.imCLM.hasFDerivAt.comp x
        ((hψ.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [hre_fd, him_fd]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (fderiv ℝ ψ x (b i))
  have hint_φ_D : ∀ φ : 𝓓(Ω, ℝ), Integrable (fun x ↦
      D x (b 0) * (fderiv ℝ (φ : E₂ → ℝ) x (b 0) : ℂ) +
      D x (b 1) * (fderiv ℝ (φ : E₂ → ℝ) x (b 1) : ℂ)) volume := fun φ ↦ by
    have hre : ∀ i : Fin 2,
        Integrable (fun x ↦ fderiv ℝ (φ : E₂ → ℝ) x (b i) • D x (b i)) volume := fun i ↦ by
      have := TestFunction.integrable_smul (TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓(Ω, ℝ))
        (hD.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
      rw [TestFunction.coe_lineDerivCLM] at this
      exact this.congr (.of_forall fun x ↦ by
        simp [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv])
    exact ((hre 0).add (hre 1)).congr (.of_forall fun x ↦ by simp [Complex.real_smul, mul_comm])
  have hint_φ_u : ∀ φ : 𝓓(Ω, ℝ),
      Integrable (fun x ↦ (k ^ 2 : ℂ) * ((φ : E₂ → ℝ) x : ℂ) * u x) volume := fun φ ↦
    ((TestFunction.integrable_smul φ hD.locallyIntegrableOn).const_mul (k ^ 2 : ℂ)).congr
      (.of_forall fun x ↦ by simp only [Complex.real_smul]; ring)
  have hint_φ_f : ∀ φ : 𝓓(Ω, ℝ),
      Integrable (fun x ↦ ((φ : E₂ → ℝ) x : ℂ) * f x) volume := fun φ ↦
    (TestFunction.integrable_smul φ
      ((Lp.locallyIntegrableOn (hres.memLp.toLp f) (by norm_num)).congr
        hres.memLp.coeFn_toLp)).congr (.of_forall fun x ↦ by simp [Complex.real_smul])
  have hLHS_eq : ∫ x in Ω, ((∑ i : Fin 2, D x (b i) * fderiv ℝ ψ x (b i)) -
      (k ^ 2 : ℂ) * ψ x * u x) =
      ((∫ x, D x (b 0) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 0) : ℂ) +
        D x (b 1) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 1) : ℂ)) -
        ∫ x, (k ^ 2 : ℂ) * ((φ₁ : E₂ → ℝ) x : ℂ) * u x) +
      Complex.I * ((∫ x, D x (b 0) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 0) : ℂ) +
        D x (b 1) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 1) : ℂ)) -
        ∫ x, (k ^ 2 : ℂ) * ((φ₂ : E₂ → ℝ) x : ℂ) * u x) := by
    have hsplit : ∀ {A B : E₂ → ℂ}, Integrable A volume → Integrable B volume →
        (∀ x ∉ (Ω : Set E₂), A x = 0) → (∀ x ∉ (Ω : Set E₂), B x = 0) →
        (∫ x, A x) + Complex.I * (∫ x, B x) = ∫ x in Ω, (A x + Complex.I * B x) := by
      intro A B hA hB hA0 hB0
      have hsmul : Complex.I * ∫ x, B x = ∫ x, Complex.I * B x :=
        (integral_const_mul Complex.I B).symm
      rw [hsmul, ← integral_add hA (hB.const_mul Complex.I)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      simp [hA0 x hx, hB0 x hx]
    have hcompl_D : ∀ (φ : 𝓓(Ω, ℝ)) (x : E₂), x ∉ (Ω : Set E₂) →
        D x (b 0) * (fderiv ℝ (φ : E₂ → ℝ) x (b 0) : ℂ) +
        D x (b 1) * (fderiv ℝ (φ : E₂ → ℝ) x (b 1) : ℂ) = 0 := fun φ x hx ↦ by
      have h0 : x ∉ tsupport (φ : E₂ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
      simp [fderiv_of_notMem_tsupport ℝ h0]
    have hcompl_u : ∀ (φ : 𝓓(Ω, ℝ)) (x : E₂), x ∉ (Ω : Set E₂) →
        (k ^ 2 : ℂ) * ((φ : E₂ → ℝ) x : ℂ) * u x = 0 := fun φ x hx ↦ by
      simp [φ.zero_on_compl hx]
    have hsub₁ :
        (∫ x, D x (b 0) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 0) : ℂ) +
          D x (b 1) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 1) : ℂ)) -
          ∫ x, (k ^ 2 : ℂ) * ((φ₁ : E₂ → ℝ) x : ℂ) * u x =
        ∫ x, (D x (b 0) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 0) : ℂ) +
          D x (b 1) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 1) : ℂ)) -
          (k ^ 2 : ℂ) * ((φ₁ : E₂ → ℝ) x : ℂ) * u x :=
      (integral_sub (hint_φ_D φ₁) (hint_φ_u φ₁)).symm
    have hsub₂ :
        (∫ x, D x (b 0) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 0) : ℂ) +
          D x (b 1) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 1) : ℂ)) -
          ∫ x, (k ^ 2 : ℂ) * ((φ₂ : E₂ → ℝ) x : ℂ) * u x =
        ∫ x, (D x (b 0) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 0) : ℂ) +
          D x (b 1) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 1) : ℂ)) -
          (k ^ 2 : ℂ) * ((φ₂ : E₂ → ℝ) x : ℂ) * u x :=
      (integral_sub (hint_φ_D φ₂) (hint_φ_u φ₂)).symm
    have hint_sub₁ : Integrable (fun x ↦
        (D x (b 0) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 0) : ℂ) +
          D x (b 1) * (fderiv ℝ (φ₁ : E₂ → ℝ) x (b 1) : ℂ)) -
        (k ^ 2 : ℂ) * ((φ₁ : E₂ → ℝ) x : ℂ) * u x) volume :=
      (hint_φ_D φ₁).sub (hint_φ_u φ₁)
    have hint_sub₂ : Integrable (fun x ↦
        (D x (b 0) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 0) : ℂ) +
          D x (b 1) * (fderiv ℝ (φ₂ : E₂ → ℝ) x (b 1) : ℂ)) -
        (k ^ 2 : ℂ) * ((φ₂ : E₂ → ℝ) x : ℂ) * u x) volume :=
      (hint_φ_D φ₂).sub (hint_φ_u φ₂)
    rw [hsub₁, hsub₂, hsplit hint_sub₁ hint_sub₂
      (fun x hx ↦ by simp [hcompl_D φ₁ x hx, hcompl_u φ₁ x hx])
      (fun x hx ↦ by simp [hcompl_D φ₂ x hx, hcompl_u φ₂ x hx])]
    refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 (hD_off 0),
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hD_off 1),
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hu_off] with x h0 h1 hu0 hxΩ
    by_cases hxK : x ∈ K
    · obtain ⟨hψK, hdψK⟩ := h_on_K x hxK
      rw [Fin.sum_univ_two, ← hdψK 0, ← hdψK 1, ← hψK]
      ring
    · simp [Fin.sum_univ_two, h0 hxΩ hxK, h1 hxΩ hxK, hu0 hxΩ hxK]
  have hRHS_eq : ∫ x in Ω, ψ x * f x =
      (∫ x, ((φ₁ : E₂ → ℝ) x : ℂ) * f x) + Complex.I * ∫ x, ((φ₂ : E₂ → ℝ) x : ℂ) * f x := by
    have hsmul : Complex.I * ∫ x, ((φ₂ : E₂ → ℝ) x : ℂ) * f x =
        ∫ x, Complex.I * (((φ₂ : E₂ → ℝ) x : ℂ) * f x) :=
      (integral_const_mul Complex.I _).symm
    rw [hsmul, ← integral_add (hint_φ_f φ₁) ((hint_φ_f φ₂).const_mul Complex.I)]
    have hcompl_f : ∀ x ∉ (Ω : Set E₂),
        ((φ₁ : E₂ → ℝ) x : ℂ) * f x + Complex.I * (((φ₂ : E₂ → ℝ) x : ℂ) * f x) = 0 :=
      fun x hx ↦ by simp [φ₁.zero_on_compl hx, φ₂.zero_on_compl hx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_f]
    refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hf_off] with x hfx hxΩ
    by_cases hxK : x ∈ K
    · obtain ⟨hψK, _⟩ := h_on_K x hxK
      rw [← hψK]
      ring
    · simp [hfx hxΩ hxK]
  rw [hLHS_eq, hcomb, ← hRHS_eq]

/-- **Automatic boundary conditions under interior compact support**: if `tsupport u ⊆ K ⊆ Ω`
with `K` compact and `Γ ⊆ frontier Ω`, then any `u ∈ H¹_loc(Ω; ℂ)` with Helmholtz residual `f`
automatically satisfies BOTH `HasWeakDirichletBC` and `HasWeakNeumannBC` on `Γ`. -/
theorem automatic_bcs_of_tsupport_subset_compact_open
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {Γ K : Set (EuclideanSpace ℝ (Fin 2))}
    {k : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hΓ : Γ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (htsupp : tsupport u ⊆ K)
    (hH1 : MemH1Loc Ω u) (hres : HasDistHelmholtzResidual Ω k u f) :
    HasWeakDirichletBC Ω Γ u ∧ HasWeakNeumannBC Ω Γ k u f :=
  ⟨hasWeakDirichletBC_of_tsupport_subset_compact_open hΓ hK hKΩ htsupp,
   hasWeakNeumannBC_of_tsupport_subset_compact_open hK hKΩ htsupp hH1 hres⟩

end BoundaryConditions

/-! ### Quasimode family definitions -/

section QuasimodeFamilies

/-- Faithful formalization of `def:quasimodes`: a family `{(u_j, k_j)}` of Dirichlet or Neumann
quasimodes with quality `eps` on an unbounded domain `Ω ⊆ ℝ²` and boundary portion `Γ`, with
uniform compact support `K ⊆ Ω`. -/
def IsQuasimodeFamily (bc : BoundaryCondition)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (eps : ℝ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ → ℝ) : Prop :=
  ¬ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Filter.Tendsto k Filter.atTop Filter.atTop ∧
    (∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ K ⊆ Ω ∧ ∀ j : ℕ, tsupport (u j) ⊆ K) ∧
    (∀ j : ℕ, MemH1Loc Ω (u j) ∧ MemLp (u j) 2 (volume.restrict Ω) ∧
      eLpNorm (u j) 2 (volume.restrict Ω) = 1) ∧
    ∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      HasDistHelmholtzResidual Ω (k j) (u j) f ∧
        eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal (eps (k j)) ∧
        match bc with
        | .dirichlet => HasWeakDirichletBC Ω Γ (u j)
        | .neumann => HasWeakNeumannBC Ω Γ (k j) (u j) f

theorem isQuasimodeFamily_def (bc : BoundaryCondition)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (eps : ℝ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ → ℝ) :
    IsQuasimodeFamily bc Ω Γ eps u k ↔
      ¬ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Filter.Tendsto k Filter.atTop Filter.atTop ∧
        (∃ K : Set (EuclideanSpace ℝ (Fin 2)),
          IsCompact K ∧ K ⊆ Ω ∧ ∀ j : ℕ, tsupport (u j) ⊆ K) ∧
        (∀ j : ℕ, MemH1Loc Ω (u j) ∧ MemLp (u j) 2 (volume.restrict Ω) ∧
          eLpNorm (u j) 2 (volume.restrict Ω) = 1) ∧
        ∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
          HasDistHelmholtzResidual Ω (k j) (u j) f ∧
            eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal (eps (k j)) ∧
            match bc with
            | .dirichlet => HasWeakDirichletBC Ω Γ (u j)
            | .neumann => HasWeakNeumannBC Ω Γ (k j) (u j) f := Iff.rfl

/-- Closure-supported quasimode family (`K ⊆ closure Ω`), allowing `supp(u_j)` to meet `Γ ⊆ ∂Ω`
so the Dirichlet and Neumann conditions on `Γ` genuinely distinguish boundary behavior. -/
def IsClosureSupportedQuasimodeFamily (bc : BoundaryCondition)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (eps : ℝ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ → ℝ) : Prop :=
  ¬ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Filter.Tendsto k Filter.atTop Filter.atTop ∧
    (∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ K ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ j : ℕ, tsupport (u j) ⊆ K) ∧
    (∀ j : ℕ, MemH1Loc Ω (u j) ∧ MemLp (u j) 2 (volume.restrict Ω) ∧
      eLpNorm (u j) 2 (volume.restrict Ω) = 1) ∧
    ∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
      HasDistHelmholtzResidual Ω (k j) (u j) f ∧
        eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal (eps (k j)) ∧
        match bc with
        | .dirichlet => HasWeakDirichletBC Ω Γ (u j)
        | .neumann => HasWeakNeumannBC Ω Γ (k j) (u j) f

theorem isClosureSupportedQuasimodeFamily_def (bc : BoundaryCondition)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (eps : ℝ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ → ℝ) :
    IsClosureSupportedQuasimodeFamily bc Ω Γ eps u k ↔
      ¬ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Filter.Tendsto k Filter.atTop Filter.atTop ∧
        (∃ K : Set (EuclideanSpace ℝ (Fin 2)),
          IsCompact K ∧ K ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ∀ j : ℕ, tsupport (u j) ⊆ K) ∧
        (∀ j : ℕ, MemH1Loc Ω (u j) ∧ MemLp (u j) 2 (volume.restrict Ω) ∧
          eLpNorm (u j) 2 (volume.restrict Ω) = 1) ∧
        ∀ j : ℕ, ∃ f : EuclideanSpace ℝ (Fin 2) → ℂ,
          HasDistHelmholtzResidual Ω (k j) (u j) f ∧
            eLpNorm f 2 (volume.restrict Ω) ≤ ENNReal.ofReal (eps (k j)) ∧
            match bc with
            | .dirichlet => HasWeakDirichletBC Ω Γ (u j)
            | .neumann => HasWeakNeumannBC Ω Γ (k j) (u j) f := Iff.rfl

theorem IsQuasimodeFamily.toClosureSupported {bc : BoundaryCondition}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    {eps : ℝ → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ} {k : ℕ → ℝ}
    (h : IsQuasimodeFamily bc Ω Γ eps u k) :
    IsClosureSupportedQuasimodeFamily bc Ω Γ eps u k := by
  rcases h with ⟨hunb, hlim, ⟨K, hKc, hKΩ, hts⟩, hreg, hres⟩
  exact ⟨hunb, hlim, ⟨K, hKc, hKΩ.trans subset_closure, hts⟩, hreg, hres⟩

/-- Under the literal `K ⊆ Ω` condition of `def:quasimodes`, Dirichlet and Neumann quasimode
families coincide for every `Γ ⊆ frontier Ω`. -/
theorem isQuasimodeFamily_dirichlet_iff_neumann
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {eps : ℝ → ℝ} {u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ} {k : ℕ → ℝ} :
    IsQuasimodeFamily .dirichlet Ω Γ eps u k ↔ IsQuasimodeFamily .neumann Ω Γ eps u k := by
  constructor
  · intro ⟨hunb, hlim, ⟨K, hKc, hKΩ, hts⟩, hreg, hres⟩
    refine ⟨hunb, hlim, ⟨K, hKc, hKΩ, hts⟩, hreg, fun j ↦ ?_⟩
    obtain ⟨f, hf_res, hf_norm, _⟩ := hres j
    exact ⟨f, hf_res, hf_norm,
      hasWeakNeumannBC_of_tsupport_subset_compact_open hKc hKΩ (hts j) (hreg j).1 hf_res⟩
  · intro ⟨hunb, hlim, ⟨K, hKc, hKΩ, hts⟩, hreg, hres⟩
    refine ⟨hunb, hlim, ⟨K, hKc, hKΩ, hts⟩, hreg, fun j ↦ ?_⟩
    obtain ⟨f, hf_res, hf_norm, _⟩ := hres j
    exact ⟨f, hf_res, hf_norm,
      hasWeakDirichletBC_of_tsupport_subset_compact_open hΓ hKc hKΩ (hts j)⟩

end QuasimodeFamilies

end Papers.arxiv_2511_04512

end
