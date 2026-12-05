module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Welters, "Effective Operators in the
   Theory of Composites: Hilbert Space Framework", arXiv:2512.09860 (v1),
   https://arxiv.org/abs/2512.09860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09860.VariationalPrinciples
public import TauCeti.Algebra.Star.Projection.Family

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Multiphase Composites, Bessmertnyi Realizations, and Operator Pencil Characterization

Formalizes Section 2 (`def:SubspCollMultiphasComposite` through `thm:BessNHPSDPCharViaEffOp`) of
Aaron Welters, *Effective Operators in the Theory of Composites: Hilbert Space Framework*
(`arXiv:2512.09860v1`), together with concrete non-vacuity witnesses, using standard Lean axioms.

## Main declarations

* `OrthogonalTriple.upperEquiv`, `OrthogonalTriple.upperSubspaceCompression`,
  `OrthogonalTriple.upperCompression`: compression onto `U ⊕⊥ E` and `2 × 2` block form.
* `ZSubspaceCollection`, `ZSubspaceCollection.phaseProj`, `ZSubspaceCollection.phaseOp`,
  `ZSubspaceCollection.phaseCompression`: orthogonal `Z(n)`-subspace collections, complete
  orthogonal projection families, multiphase operators `L(z)`, and phase compressions to `U`.
* `rotatedPolyplaneDomain`: rotated upper-half polyplane domain `D`.
* `prop_effOpBessRealization`: Bessmertnyi realization of `L_*(z)` on `D`.
* `cor_abstractMultiPhaseKellerDykhneMendelsonDuality`: multiphase KDM duality on `D`.
* `cor_abstWienerBounds`: abstract Wiener bounds and Loewner monotonicity over any `RCLike` field.
* `lem_tUnitaryTransRestrV`: orthogonal projection and unitary range restriction for
  `V† ∘L V = 1`.
* `pencilOp`, `pencilSchur`, `thm_bessNHPSDPCharViaEffOp`: Bessmertnyi characterization of Schur
  complements of normalized PSD operator pencils on `D` via multiphase effective operators.
* `exists_zSubspaceCollection_witness`, `exists_bessmertnyi_pencil_witness`: witnesses.

## Source correspondence

Cites `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex`
(`arXiv:2512.09860v1`):
* `def:SubspCollMultiphasComposite` (`L358–376`): `ZSubspaceCollection`, `phaseProj`, `phaseOp`.
* `defDomainDRotatedPolyplanes` (`L381–386`): `rotatedPolyplaneDomain`.
* `prop:EffOpBessRealization` (`L390–414`): `prop_effOpBessRealization`.
* `cor:AbstractMultiPhaseKellerDykhneMendelsonDuality` (`L417–430`):
  `cor_abstractMultiPhaseKellerDykhneMendelsonDuality`.
* `cor:AbstWienerBounds` (`L433–457`): `cor_abstWienerBounds`.
* `lem:TUnitaryTransRestrV` (`L462–489`): `lem_tUnitaryTransRestrV`.
* `thm:BessNHPSDPCharViaEffOp` (`L491–620`): `thm_bessNHPSDPCharViaEffOp`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_09860

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

/-! ### 1. Upper Compression and Orthogonal Z(n)-Subspace Collections -/

section UpperCompression

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

namespace OrthogonalTriple

/-- Complete space instance on `↥(T.U ⊔ T.E)` inherited from closedness and orthogonality. -/
instance instCompleteSpaceUpper (T : OrthogonalTriple 𝕜 H) : CompleteSpace ↥(T.U ⊔ T.E) :=
  Submodule.completeSpace_sup_of_isOrtho T.orthoUE

private theorem upper_starProjection_eq (T : OrthogonalTriple 𝕜 H) (x : ↥(T.U ⊔ T.E)) :
    (x : H) = T.U.starProjection (x : H) + T.E.starProjection (x : H) := by
  have := Submodule.hasOrthogonalProjection_sup_of_isOrtho T.orthoUE
  conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr x.2,
    Submodule.starProjection_sup_of_isOrtho T.orthoUE, add_apply]

/-- Unitary equivalence `↥(T.U ⊔ T.E) ≃ₗᵢ[𝕜] WithLp 2 (↥T.U × ↥T.E)`. -/
def upperEquiv (T : OrthogonalTriple 𝕜 H) : ↥(T.U ⊔ T.E) ≃ₗᵢ[𝕜] WithLp 2 (↥T.U × ↥T.E) where
  toFun x :=
    WithLp.toLp 2 (T.U.orthogonalProjectionOnto (x : H), T.E.orthogonalProjectionOnto (x : H))
  invFun p := ⟨(p.fst : H) + (p.snd : H), Submodule.add_mem_sup p.fst.2 p.snd.2⟩
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  left_inv x := Subtype.ext <| by
    simpa [Submodule.coe_orthogonalProjectionOnto_apply] using (T.upper_starProjection_eq x).symm
  right_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (T.orthoUE.symm p.snd.2)])
    (by simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (T.orthoUE p.fst.2)])
  norm_map' x := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (T.orthoUE.inner_eq (T.U.starProjection_apply_mem (x : H))
        (T.E.starProjection_apply_mem (x : H)))
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    change ‖T.U.orthogonalProjectionOnto (x : H)‖ ^ 2 +
        ‖T.E.orthogonalProjectionOnto (x : H)‖ ^ 2 = ‖(x : H)‖ ^ 2
    simp only [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply]
    conv_rhs => rw [T.upper_starProjection_eq x]
    simpa only [sq] using hpy.symm

theorem upperEquiv_def (T : OrthogonalTriple 𝕜 H) :
    (T.upperEquiv : ↥(T.U ⊔ T.E) → WithLp 2 (↥T.U × ↥T.E)) = fun x : ↥(T.U ⊔ T.E) ↦
      WithLp.toLp 2 (T.U.orthogonalProjectionOnto (x : H),
        T.E.orthogonalProjectionOnto (x : H)) := by rfl
@[simp, grind =] theorem upperEquiv_apply (T : OrthogonalTriple 𝕜 H) (x : ↥(T.U ⊔ T.E)) :
    T.upperEquiv x = WithLp.toLp 2
      (T.U.orthogonalProjectionOnto (x : H), T.E.orthogonalProjectionOnto (x : H)) := by rfl
@[simp, grind =] theorem upperEquiv_symm_apply (T : OrthogonalTriple 𝕜 H)
    (p : WithLp 2 (↥T.U × ↥T.E)) : T.upperEquiv.symm p =
      ⟨(p.fst : H) + (p.snd : H), Submodule.add_mem_sup p.fst.2 p.snd.2⟩ := by rfl

/-- Compression `(Γ₀ + Γ₁) A (Γ₀ + Γ₁)|_{U ⊕⊥ E}` of `A` to `↥(T.U ⊔ T.E)`. -/
def upperSubspaceCompression (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H) :
    ↥(T.U ⊔ T.E) →L[𝕜] ↥(T.U ⊔ T.E) :=
  (T.U ⊔ T.E).subtypeL.adjoint ∘L A ∘L (T.U ⊔ T.E).subtypeL
theorem upperSubspaceCompression_def (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H) :
    T.upperSubspaceCompression A =
      (T.U ⊔ T.E).subtypeL.adjoint ∘L A ∘L (T.U ⊔ T.E).subtypeL := by rfl
@[simp, grind =] theorem upperSubspaceCompression_apply (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H)
    (x : ↥(T.U ⊔ T.E)) :
    T.upperSubspaceCompression A x = (T.U ⊔ T.E).orthogonalProjectionOnto (A (x : H)) := by
  simp [upperSubspaceCompression_def, Submodule.adjoint_subtypeL]

/-- Coercion to `H` identifies `T.upperSubspaceCompression A` with
`(Γ₀ + Γ₁) A (Γ₀ + Γ₁)|_{U ⊕⊥ E}`. -/
theorem coe_upperSubspaceCompression_apply (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H)
    (x : ↥(T.U ⊔ T.E)) : (T.upperSubspaceCompression A x : H) =
      (T.projU + T.projE) (A ((T.projU + T.projE) (x : H))) := by
  have hsup : (T.U ⊔ T.E).starProjection = T.projU + T.projE := by
    rw [T.projU_def, T.projE_def]; exact Submodule.starProjection_sup_of_isOrtho T.orthoUE
  rw [show (T.projU + T.projE) (x : H) = (x : H) from by
    rw [← hsup]; exact Submodule.starProjection_eq_self_iff.mpr x.2,
    upperSubspaceCompression_apply, Submodule.coe_orthogonalProjectionOnto_apply, hsup]

/-- Upper `2 × 2` block compression `[[A₀₀, A₀₁], [A₁₀, A₁₁]]` on `WithLp 2 (↥T.U × ↥T.E)`. -/
def upperCompression (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H) :
    WithLp 2 (↥T.U × ↥T.E) →L[𝕜] WithLp 2 (↥T.U × ↥T.E) :=
  blockOp (T.block00 A) (T.block01 A) (T.block10 A) (T.block11 A)
theorem upperCompression_def (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H) :
    T.upperCompression A =
      blockOp (T.block00 A) (T.block01 A) (T.block10 A) (T.block11 A) := by rfl
@[simp, grind =] theorem upperCompression_apply (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H)
    (p : WithLp 2 (↥T.U × ↥T.E)) :
    T.upperCompression A p = WithLp.toLp 2
      (T.U.orthogonalProjectionOnto (A (p.fst : H)) +
          T.U.orthogonalProjectionOnto (A (p.snd : H)),
       T.E.orthogonalProjectionOnto (A (p.fst : H)) +
         T.E.orthogonalProjectionOnto (A (p.snd : H))) := by simp [upperCompression_def]
@[simp, grind =] theorem blockEntry11_upperCompression (T : OrthogonalTriple 𝕜 H)
    (A : H →L[𝕜] H) :
    (T.upperCompression A).blockEntry11 = T.block00 A := by simp [upperCompression_def]
@[simp, grind =] theorem blockEntry12_upperCompression (T : OrthogonalTriple 𝕜 H)
    (A : H →L[𝕜] H) :
    (T.upperCompression A).blockEntry12 = T.block01 A := by simp [upperCompression_def]
@[simp, grind =] theorem blockEntry21_upperCompression (T : OrthogonalTriple 𝕜 H)
    (A : H →L[𝕜] H) :
    (T.upperCompression A).blockEntry21 = T.block10 A := by simp [upperCompression_def]
@[simp, grind =] theorem blockEntry22_upperCompression (T : OrthogonalTriple 𝕜 H)
    (A : H →L[𝕜] H) :
    (T.upperCompression A).blockEntry22 = T.block11 A := by simp [upperCompression_def]

/-- Conjugating `T.upperSubspaceCompression A` by `T.upperEquiv` gives `T.upperCompression A`. -/
theorem conj_upperEquiv_upperSubspaceCompression (T : OrthogonalTriple 𝕜 H) (A : H →L[𝕜] H) :
    (T.upperEquiv : ↥(T.U ⊔ T.E) →L[𝕜] WithLp 2 (↥T.U × ↥T.E)) ∘L
        T.upperSubspaceCompression A ∘L
        (T.upperEquiv.symm : WithLp 2 (↥T.U × ↥T.E) →L[𝕜] ↥(T.U ⊔ T.E)) =
      T.upperCompression A := by
  ext p; simp only [comp_apply, upperSubspaceCompression_apply, upperCompression_apply]
  change T.upperEquiv ((T.U ⊔ T.E).orthogonalProjectionOnto (A (T.upperEquiv.symm p : H))) = _
  rw [upperEquiv_apply, upperEquiv_symm_apply, Submodule.coe_orthogonalProjectionOnto_apply]
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [Submodule.orthogonalProjectionOnto_starProjection_of_le (le_sup_left : T.U ≤ _)])
    (by simp [Submodule.orthogonalProjectionOnto_starProjection_of_le (le_sup_right : T.E ≤ _)])

theorem upperSubspaceCompression_one (T : OrthogonalTriple 𝕜 H) :
    T.upperSubspaceCompression 1 = 1 := by ext x; simp

theorem upperCompression_one (T : OrthogonalTriple 𝕜 H) : T.upperCompression 1 = 1 := by
  rw [upperCompression_def, ← blockOp_one, blockOp_eq_iff]
  refine ⟨by ext; simp, ?_, ?_, by ext; simp⟩ <;> ext x
  · simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (T.orthoUE.symm x.2)]
  · simp [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (T.orthoUE x.2)]

theorem upperSubspaceCompression_sum {κ : Type*} (s : Finset κ) (T : OrthogonalTriple 𝕜 H)
    (c : κ → 𝕜) (L : κ → H →L[𝕜] H) : T.upperSubspaceCompression (∑ i ∈ s, c i • L i) =
      ∑ i ∈ s, c i • T.upperSubspaceCompression (L i) := by ext x; simp [map_sum, map_smul]

theorem upperCompression_sum {κ : Type*} (s : Finset κ) (T : OrthogonalTriple 𝕜 H)
    (c : κ → 𝕜) (L : κ → H →L[𝕜] H) :
    T.upperCompression (∑ i ∈ s, c i • L i) = ∑ i ∈ s, c i • T.upperCompression (L i) := by
  ext p; apply WithLp.ofLp_injective 2
  simp only [upperCompression_apply, sum_apply, smul_apply, map_sum, map_smul, WithLp.ofLp_sum,
    WithLp.ofLp_smul, WithLp.ofLp_toLp]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst, smul_add, Finset.sum_add_distrib]
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_add, Finset.sum_add_distrib]

theorem isSelfAdjoint_upperSubspaceCompression (T : OrthogonalTriple 𝕜 H) {A : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (T.upperSubspaceCompression A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', upperSubspaceCompression_def, adjoint_comp,
    adjoint_comp, adjoint_adjoint, hA.adjoint_eq, comp_assoc]

theorem nonneg_upperSubspaceCompression (T : OrthogonalTriple 𝕜 H) {A : H →L[𝕜] H}
    (hA : 0 ≤ A) : 0 ≤ T.upperSubspaceCompression A := by
  rw [upperSubspaceCompression_def]; simpa using conj_le_conj_of_le hA (T.U ⊔ T.E).subtypeL

theorem isSelfAdjoint_upperCompression (T : OrthogonalTriple 𝕜 H) {A : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (T.upperCompression A) := by
  rw [upperCompression_def, isSelfAdjoint_blockOp_iff]
  simp [ContinuousLinearMap.isSelfAdjoint_iff', T.adjoint_block00, T.adjoint_block11,
    T.adjoint_block10, hA.adjoint_eq]

theorem nonneg_upperCompression (T : OrthogonalTriple 𝕜 H) {A : H →L[𝕜] H}
    (hA : 0 ≤ A) : 0 ≤ T.upperCompression A := by
  rw [← conj_upperEquiv_upperSubspaceCompression]
  simpa only [map_zero, comp_zero, zero_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm] using conj_le_conj_of_le (nonneg_upperSubspaceCompression T hA)
      (T.upperEquiv.symm : WithLp 2 (↥T.U × ↥T.E) →L[𝕜] _)

end OrthogonalTriple

end UpperCompression

section SubspaceCollection

/-- An orthogonal `Z(n)`-subspace collection `C = (H, U, E, J, P₁, ..., Pₙ)`
(`def:SubspCollMultiphasComposite`): an orthogonal triple decomposition `H = U ⊕⊥ E ⊕⊥ J`
paired with a finite pairwise orthogonal decomposition `H = ⨁⊥ᵢ Pᵢ` into closed subspaces. -/
@[ext]
structure ZSubspaceCollection (𝕜 ι H : Type*) [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- Orthogonal triple decomposition `H = U ⊕⊥ E ⊕⊥ J`. -/
  triple : OrthogonalTriple 𝕜 H
  /-- Phase subspaces `Pᵢ`. -/
  phase : ι → Submodule 𝕜 H
  /-- Closedness of each `Pᵢ`. -/
  isClosedPhase : ∀ i, IsClosed (phase i : Set H)
  /-- Pairwise orthogonality `Pᵢ ⟂ Pⱼ` for `i ≠ j`. -/
  orthoPhase : Pairwise fun i j ↦ (phase i).IsOrtho (phase j)
  /-- Completeness `⨆ i, Pᵢ = ⊤`. -/
  iSup_eq_top : (⨆ i, phase i) = ⊤

namespace ZSubspaceCollection

variable {𝕜 ι H : Type*} [RCLike 𝕜] [Fintype ι] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Complete space instance on `↥(C.phase i)` inherited from closedness. -/
instance instCompleteSpacePhase (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    CompleteSpace (C.phase i) := (C.isClosedPhase i).completeSpace_coe

/-- Orthogonal projection `Λᵢ : H →L[𝕜] H` onto the phase subspace `C.phase i`. -/
def phaseProj (C : ZSubspaceCollection 𝕜 ι H) (i : ι) : H →L[𝕜] H := (C.phase i).starProjection
theorem phaseProj_def (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    C.phaseProj i = (C.phase i).starProjection := by rfl
@[simp, grind =] theorem phaseProj_apply (C : ZSubspaceCollection 𝕜 ι H) (i : ι) (x : H) :
    C.phaseProj i x = (C.phase i).starProjection x := by rfl

/-- Completeness of phase projections: `∑ i, Λᵢ = 1`. -/
theorem sum_phaseProj_eq_one (C : ZSubspaceCollection 𝕜 ι H) : ∑ i, C.phaseProj i = 1 := by
  have hM := OrthogonalFamily.of_pairwise C.orthoPhase
  have htot : (⨆ i, C.phase i)ᗮ = ⊥ := by rw [C.iSup_eq_top, Submodule.top_orthogonal_eq_bot]
  ext x; have hs := Submodule.hasSum_coe_hilbertSumEquiv C.phase hM htot x
  simp_rw [Submodule.coe_hilbertSumEquiv_apply, ← phaseProj_apply] at hs
  rw [sum_apply, one_apply_eq_self]; exact (hs.unique (hasSum_fintype _)).symm

@[simp] theorem phaseProj_comp_same (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    C.phaseProj i ∘L C.phaseProj i = C.phaseProj i := by
  rw [phaseProj_def, ← ContinuousLinearMap.mul_def]
  exact (C.phase i).isIdempotentElem_starProjection.eq

theorem phaseProj_comp_ne (C : ZSubspaceCollection 𝕜 ι H) {i j : ι} (hij : i ≠ j) :
    C.phaseProj i ∘L C.phaseProj j = 0 := by
  rw [phaseProj_def, phaseProj_def]; exact (C.orthoPhase hij).starProjection_comp_starProjection

theorem isSelfAdjoint_phaseProj (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    IsSelfAdjoint (C.phaseProj i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact ((eq_adjoint_iff _ _).mpr fun x y ↦
    (C.phase i).inner_starProjection_left_eq_right x y).symm

theorem nonneg_phaseProj (C : ZSubspaceCollection 𝕜 ι H) (i : ι) : 0 ≤ C.phaseProj i := by
  rw [nonneg_iff_isPositive, isPositive_def']
  exact ⟨C.isSelfAdjoint_phaseProj i, fun x ↦ (C.phase i).re_inner_starProjection_nonneg x⟩

/-- `C.phaseProj` forms a complete orthogonal projection family in `H →L[𝕜] H`. -/
theorem isCompleteOrthogonalProjectionFamily_phaseProj (C : ZSubspaceCollection 𝕜 ι H) :
    TauCeti.IsCompleteOrthogonalProjectionFamily C.phaseProj :=
  ⟨CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun _ _ h ↦ by
      dsimp only; rw [ContinuousLinearMap.mul_def]; exact C.phaseProj_comp_ne h,
      C.sum_phaseProj_eq_one⟩, C.isSelfAdjoint_phaseProj⟩

/-- Multiphase constitutive operator `L(z) = ∑ i, z i • Λᵢ` (`DefZnProb2`). -/
def phaseOp (C : ZSubspaceCollection 𝕜 ι H) (z : ι → 𝕜) : H →L[𝕜] H := ∑ i, z i • C.phaseProj i
theorem phaseOp_def (C : ZSubspaceCollection 𝕜 ι H) (z : ι → 𝕜) :
    C.phaseOp z = ∑ i, z i • C.phaseProj i := by rfl
@[simp, grind =] theorem phaseOp_apply (C : ZSubspaceCollection 𝕜 ι H) (z : ι → 𝕜) (x : H) :
    C.phaseOp z x = ∑ i, z i • (C.phase i).starProjection x := by
  simp [phaseOp_def, phaseProj_apply]

theorem phaseOp_comp (C : ZSubspaceCollection 𝕜 ι H) (z w : ι → 𝕜) :
    C.phaseOp z ∘L C.phaseOp w = C.phaseOp (fun i ↦ z i * w i) := by
  classical
  ext x; simp only [comp_apply, phaseOp_def, sum_apply, smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [← comp_apply (C.phaseProj j), C.phaseProj_comp_ne hji, zero_apply, smul_zero,
        smul_zero]) (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
    smul_smul, mul_comm (w i) (z i), ← comp_apply (C.phaseProj i), C.phaseProj_comp_same]

theorem phaseOp_one (C : ZSubspaceCollection 𝕜 ι H) :
    C.phaseOp (fun _ ↦ (1 : 𝕜)) = 1 := by simp [phaseOp_def, C.sum_phaseProj_eq_one]

theorem phaseOp_isUnit_of_ne_zero (C : ZSubspaceCollection 𝕜 ι H) {z : ι → 𝕜}
    (hz : ∀ i, z i ≠ 0) : IsUnit (C.phaseOp z) := by
  refine isUnit_iff_exists.mpr ⟨C.phaseOp (fun i ↦ (z i)⁻¹), ?_, ?_⟩ <;>
  · rw [ContinuousLinearMap.mul_def, C.phaseOp_comp]
    simp only [mul_inv_cancel₀ (hz _), inv_mul_cancel₀ (hz _)]; exact C.phaseOp_one

theorem ringInverse_phaseOp (C : ZSubspaceCollection 𝕜 ι H) {z : ι → 𝕜}
    (hz : ∀ i, z i ≠ 0) : Ring.inverse (C.phaseOp z) = C.phaseOp (fun i ↦ (z i)⁻¹) := by
  have hmul : C.phaseOp z * C.phaseOp (fun i ↦ (z i)⁻¹) = 1 := by
    rw [ContinuousLinearMap.mul_def, C.phaseOp_comp]
    simp only [mul_inv_cancel₀ (hz _)]; exact C.phaseOp_one
  rw [← mul_one (Ring.inverse (C.phaseOp z)), ← hmul, ← mul_assoc,
    Ring.inverse_mul_cancel _ (C.phaseOp_isUnit_of_ne_zero hz), one_mul]

theorem adjoint_phaseOp (C : ZSubspaceCollection 𝕜 ι H) (z : ι → 𝕜) :
    (C.phaseOp z).adjoint = C.phaseOp (fun i ↦ star (z i)) := by
  rw [phaseOp_def, phaseOp_def, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, (C.isSelfAdjoint_phaseProj i).adjoint_eq, RCLike.star_def]

theorem isSelfAdjoint_phaseOp_ofReal (C : ZSubspaceCollection 𝕜 ι H) (z : ι → ℝ) :
    IsSelfAdjoint (C.phaseOp (fun i ↦ (z i : 𝕜))) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', C.adjoint_phaseOp]
  congr 1; funext i; exact RCLike.conj_ofReal _

private theorem inner_phaseProj_eq (C : ZSubspaceCollection 𝕜 ι H) (x : H) (i : ι) :
    ⟪x, C.phaseProj i x⟫_𝕜 = ((‖C.phaseProj i x‖ ^ 2 : ℝ) : 𝕜) := by
  conv_lhs => rw [← C.phaseProj_comp_same i]
  rw [comp_apply, ← adjoint_inner_left, (C.isSelfAdjoint_phaseProj i).adjoint_eq,
    inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), RCLike.ofReal_pow]

private theorem norm_sq_eq_sum_phaseProj (C : ZSubspaceCollection 𝕜 ι H) (x : H) :
    ‖x‖ ^ 2 = ∑ i, ‖C.phaseProj i x‖ ^ 2 := by
  have hre := congrArg RCLike.re (show ⟪x, x⟫_𝕜 = ∑ i, ((‖C.phaseProj i x‖ ^ 2 : ℝ) : 𝕜) by
    calc ⟪x, x⟫_𝕜 = ⟪x, (∑ i, C.phaseProj i) x⟫_𝕜 := by
          rw [C.sum_phaseProj_eq_one, one_apply_eq_self]
      _ = ∑ i, ((‖C.phaseProj i x‖ ^ 2 : ℝ) : 𝕜) := by
          rw [sum_apply, inner_sum]
          exact Finset.sum_congr rfl fun i _ ↦ C.inner_phaseProj_eq x i)
  rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), ← RCLike.ofReal_pow (K := 𝕜), map_sum] at hre
  simpa only [RCLike.ofReal_re] using hre

theorem hypH2_phaseOp_of_pos (C : ZSubspaceCollection 𝕜 ι H) {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    HypH2 (C.phaseOp (fun i ↦ (z i : 𝕜))) := by
  have hsa := C.isSelfAdjoint_phaseOp_ofReal z; rw [hypH2_iff_isStrictlyPositive]
  by_cases hempty : IsEmpty ι
  · refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hsa, 1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 := C.norm_sq_eq_sum_phaseProj x
    simp [Finset.univ_eq_empty] at hx0; simp [hx0, phaseOp_def, Finset.univ_eq_empty]
  · have hne : Nonempty ι := not_isEmpty_iff.mp hempty
    refine isStrictlyPositive_iff_exists_coercive.mpr
      ⟨hsa, Finset.univ.inf' Finset.univ_nonempty z,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hz i, fun x ↦ ?_⟩
    have hinner :
        RCLike.re ⟪x, C.phaseOp (fun i ↦ (z i : 𝕜)) x⟫_𝕜 = ∑ i, z i * ‖C.phaseProj i x‖ ^ 2 := by
      rw [phaseOp_def, sum_apply, inner_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_apply, inner_smul_right, C.inner_phaseProj_eq x i, ← RCLike.ofReal_mul,
          RCLike.ofReal_re]
    rw [hinner, C.norm_sq_eq_sum_phaseProj x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le z (Finset.mem_univ i)) (sq_nonneg _)

theorem phaseOp_le_phaseOp (C : ZSubspaceCollection 𝕜 ι H) {z w : ι → ℝ}
    (hzw : ∀ i, z i ≤ w i) : C.phaseOp (fun i ↦ (z i : 𝕜)) ≤ C.phaseOp (fun i ↦ (w i : 𝕜)) := by
  rw [ContinuousLinearMap.le_def, show C.phaseOp (fun i ↦ (w i : 𝕜)) -
      C.phaseOp (fun i ↦ (z i : 𝕜)) = ∑ i, ((w i - z i : ℝ) : 𝕜) • C.phaseProj i from by
    simp only [phaseOp_def, ← Finset.sum_sub_distrib, ← sub_smul, RCLike.ofReal_sub],
    ← nonneg_iff_isPositive]
  refine Finset.sum_nonneg fun i _ ↦ nonneg_iff_isPositive.mpr <| isPositive_def'.mpr
    ⟨by rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, RCLike.conj_ofReal,
        (C.isSelfAdjoint_phaseProj i).adjoint_eq],
      fun x ↦ by
        rw [reApplyInnerSelf_apply, smul_apply, inner_smul_left, RCLike.conj_ofReal,
          RCLike.re_ofReal_mul]
        exact mul_nonneg (sub_nonneg.mpr (hzw i))
          ((nonneg_iff_isPositive.mp (C.nonneg_phaseProj i)).re_inner_nonneg_left x)⟩

/-- Compression `Γ₀ Λᵢ Γ₀|_U` of the `i`-th phase projection onto `C.triple.U`. -/
def phaseCompression (C : ZSubspaceCollection 𝕜 ι H) (i : ι) : ↥C.triple.U →L[𝕜] ↥C.triple.U :=
  C.triple.block00 (C.phaseProj i)
theorem phaseCompression_def (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    C.phaseCompression i = C.triple.block00 (C.phaseProj i) := by rfl
@[simp, grind =] theorem phaseCompression_apply (C : ZSubspaceCollection 𝕜 ι H) (i : ι)
    (u : C.triple.U) : C.phaseCompression i u =
      C.triple.U.orthogonalProjectionOnto ((C.phase i).starProjection u) := by
  simp [phaseCompression_def, phaseProj_apply]

theorem sum_phaseCompression_eq_one (C : ZSubspaceCollection 𝕜 ι H) :
    ∑ i, C.phaseCompression i = 1 := by
  ext u; rw [sum_apply, one_apply_eq_self, Submodule.coe_sum]
  rw [show ∑ i, (C.phaseCompression i u : H) = C.triple.U.starProjection
      ((∑ i, C.phaseProj i) (u : H)) from by
    simp only [phaseCompression_def, C.triple.block00_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ← map_sum, sum_apply],
    C.sum_phaseProj_eq_one, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr u.2]

theorem isSelfAdjoint_phaseCompression (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    IsSelfAdjoint (C.phaseCompression i) := by
  rw [phaseCompression_def, ContinuousLinearMap.isSelfAdjoint_iff', C.triple.adjoint_block00,
    (C.isSelfAdjoint_phaseProj i).adjoint_eq]

theorem nonneg_phaseCompression (C : ZSubspaceCollection 𝕜 ι H) (i : ι) :
    0 ≤ C.phaseCompression i := by
  rw [phaseCompression_def, C.triple.block00_def]
  simpa using conj_le_conj_of_le (C.nonneg_phaseProj i) C.triple.U.subtypeL

/-- Upper `2 × 2` block compression on `WithLp 2 (↥C.triple.U × ↥C.triple.E)`. -/
def upperCompression (C : ZSubspaceCollection 𝕜 ι H) (A : H →L[𝕜] H) :
    WithLp 2 (↥C.triple.U × ↥C.triple.E) →L[𝕜] WithLp 2 (↥C.triple.U × ↥C.triple.E) :=
  C.triple.upperCompression A
theorem upperCompression_def (C : ZSubspaceCollection 𝕜 ι H) (A : H →L[𝕜] H) :
    C.upperCompression A = C.triple.upperCompression A := by rfl
@[simp, grind =] theorem upperCompression_apply (C : ZSubspaceCollection 𝕜 ι H) (A : H →L[𝕜] H)
    (p : WithLp 2 (↥C.triple.U × ↥C.triple.E)) :
    C.upperCompression A p = WithLp.toLp 2
      (C.triple.U.orthogonalProjectionOnto (A (p.fst : H)) +
          C.triple.U.orthogonalProjectionOnto (A (p.snd : H)),
        C.triple.E.orthogonalProjectionOnto (A (p.fst : H)) +
          C.triple.E.orthogonalProjectionOnto (A (p.snd : H))) := by simp [upperCompression_def]

/-- Subspace compression `(Γ₀ + Γ₁) A (Γ₀ + Γ₁)|_{U ⊕⊥ E}` on `↥(C.triple.U ⊔ C.triple.E)`. -/
def upperSubspaceCompression (C : ZSubspaceCollection 𝕜 ι H) (A : H →L[𝕜] H) :
    ↥(C.triple.U ⊔ C.triple.E) →L[𝕜] ↥(C.triple.U ⊔ C.triple.E) :=
  C.triple.upperSubspaceCompression A
theorem upperSubspaceCompression_def (C : ZSubspaceCollection 𝕜 ι H) (A : H →L[𝕜] H) :
    C.upperSubspaceCompression A = C.triple.upperSubspaceCompression A := by rfl
@[simp, grind =] theorem upperSubspaceCompression_apply (C : ZSubspaceCollection 𝕜 ι H)
    (A : H →L[𝕜] H) (x : ↥(C.triple.U ⊔ C.triple.E)) : C.upperSubspaceCompression A x =
      (C.triple.U ⊔ C.triple.E).orthogonalProjectionOnto (A (x : H)) := by
  simp [upperSubspaceCompression_def]

end ZSubspaceCollection

end SubspaceCollection

/-! ### 2. Rotated Polyplane Domain, Realization, Duality, and Wiener Bounds -/

section RotatedPolyplaneAndConsequences

/-- Rotated upper-half polyplane domain `D = ⋃_{θ ∈ [0, 2π)} (e^{iθ} ℂ⁺)^ι`
(`defDomainDRotatedPolyplanes`). -/
def rotatedPolyplaneDomain (ι : Type*) : Set (ι → ℂ) :=
  {z : ι → ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
    ∀ i, ∃ w : ℂ, 0 < w.im ∧ z i = Complex.exp ((θ : ℂ) * Complex.I) * w}
theorem rotatedPolyplaneDomain_def (ι : Type*) : rotatedPolyplaneDomain ι =
    {z : ι → ℂ | ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∀ i, ∃ w : ℂ, 0 < w.im ∧ z i = Complex.exp ((θ : ℂ) * Complex.I) * w} := by rfl
@[simp, grind =] theorem mem_rotatedPolyplaneDomain_iff {ι : Type*} (z : ι → ℂ) :
    z ∈ rotatedPolyplaneDomain ι ↔
      ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        ∀ i, 0 < (Complex.exp (-((θ : ℂ) * Complex.I)) * z i).im := by
  rw [rotatedPolyplaneDomain_def]
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨?_, fun him ↦ ?_⟩
  · rintro ⟨w, hw, hz⟩
    rwa [hz, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · exact ⟨Complex.exp (-((θ : ℂ) * Complex.I)) * z i, him,
      by rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]⟩

theorem ne_zero_of_mem_rotatedPolyplaneDomain {ι : Type*} {z : ι → ℂ}
    (hz : z ∈ rotatedPolyplaneDomain ι) (i : ι) : z i ≠ 0 := by
  obtain ⟨θ, _, hθ⟩ := (mem_rotatedPolyplaneDomain_iff z).mp hz
  intro hzi; have hi := hθ i; rw [hzi, mul_zero, Complex.zero_im] at hi; exact lt_irrefl 0 hi

theorem pos_real_mem_rotatedPolyplaneDomain {ι : Type*} {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    (fun i ↦ (z i : ℂ)) ∈ rotatedPolyplaneDomain ι := by
  refine (mem_rotatedPolyplaneDomain_iff _).mpr
    ⟨3 * Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, fun i ↦ ?_⟩
  have hexp : Complex.exp (-(((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = Complex.I := by
    rw [show -(((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        -(Real.pi * Complex.I) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_mul_I]
    simp
  rw [hexp]; simpa using hz i

theorem inv_mem_rotatedPolyplaneDomain {ι : Type*} {z : ι → ℂ}
    (hz : z ∈ rotatedPolyplaneDomain ι) : (fun i ↦ (z i)⁻¹) ∈ rotatedPolyplaneDomain ι := by
  obtain ⟨θ, ⟨hθ0, hθ2π⟩, hθ⟩ := (mem_rotatedPolyplaneDomain_iff z).mp hz
  let θ' : ℝ := if θ ≤ Real.pi then Real.pi - θ else 3 * Real.pi - θ
  refine (mem_rotatedPolyplaneDomain_iff _).mpr ⟨θ', by
    dsimp [θ']; split_ifs with h
    · exact ⟨sub_nonneg.mpr h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], by linarith⟩, fun i ↦ ?_⟩
  set w : ℂ := Complex.exp (-((θ : ℂ) * Complex.I)) * z i
  have hzw : z i = Complex.exp ((θ : ℂ) * Complex.I) * w := by
    dsimp [w]; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hθ_sum : Complex.exp (-((θ' : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) =
      -1 := by
    rw [← Complex.exp_add]; dsimp [θ']; split_ifs
    · rw [show -(((Real.pi - θ : ℝ) : ℂ) * Complex.I) + -((θ : ℂ) * Complex.I) =
          -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    · rw [show -(((3 * Real.pi - θ : ℝ) : ℂ) * Complex.I) + -((θ : ℂ) * Complex.I) =
          -(((3 : ℕ) : ℂ) * (Real.pi * Complex.I)) by push_cast; ring,
        Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; norm_num
  rw [hzw, mul_inv, ← Complex.exp_neg, ← mul_assoc, hθ_sum, neg_one_mul, Complex.neg_im,
    Complex.inv_im, neg_div, neg_neg]
  exact div_pos (hθ i) (Complex.normSq_pos.mpr fun hw0 ↦ by
    have hwpos := hθ i; dsimp [w] at hw0
    rw [hw0, Complex.zero_im] at hwpos; exact lt_irrefl 0 hwpos)

private theorem hypLM_sum_of_isSelfAdjoint_nonneg_sum_eq_one {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : ι → (E →L[ℂ] E)) (hsa : ∀ i, IsSelfAdjoint (P i)) (hnonneg : ∀ i, 0 ≤ P i)
    (hsum : ∑ i, P i = 1) {z : ι → ℂ} (hz : z ∈ rotatedPolyplaneDomain ι) :
    HypLM (∑ i, z i • P i) := by
  by_cases hempty : IsEmpty ι
  · refine (hypLM_iff_coercive _).mpr ⟨1, 1, one_ne_zero, zero_lt_one, fun x ↦ ?_⟩
    have h10 : (1 : E →L[ℂ] E) = 0 := by rw [← hsum, Finset.univ_eq_empty, Finset.sum_empty]
    simp [show x = 0 by simpa using DFunLike.congr_fun h10 x]
  · have hne : Nonempty ι := not_isEmpty_iff.mp hempty
    obtain ⟨θ, _, hθ⟩ := (mem_rotatedPolyplaneDomain_iff z).mp hz
    let lam : ℂ := -Complex.I * Complex.exp (-((θ : ℂ) * Complex.I))
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦
      (Complex.exp (-((θ : ℂ) * Complex.I)) * z i).im
    refine (hypLM_iff_coercive _).mpr ⟨lam, δ,
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _),
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hθ i, fun x ↦ ?_⟩
    have hreal (i : ι) : ⟪x, P i x⟫_ℂ = ((RCLike.re ⟪x, P i x⟫_ℂ : ℝ) : ℂ) := by
      have him' := congrArg Complex.im (show star ⟪x, P i x⟫_ℂ = ⟪x, P i x⟫_ℂ by
        rw [RCLike.star_def, inner_conj_symm, ← adjoint_inner_left, (hsa i).adjoint_eq])
      simp only [Complex.star_def, Complex.conj_im] at him'
      exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith)
    have hsum_norm : ∑ i, RCLike.re ⟪x, P i x⟫_ℂ = ‖x‖ ^ 2 := by
      have hre := congrArg RCLike.re (show (∑ i, ⟪x, P i x⟫_ℂ) = ⟪x, x⟫_ℂ by
        rw [← inner_sum, ← sum_apply, hsum, one_apply_eq_self])
      rw [map_sum, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow (K := ℂ)] at hre
      simpa only [RCLike.ofReal_re] using hre
    have hre_aux (u : ℂ) (r : ℝ) : (-Complex.I * u * (r : ℂ)).re = u.im * r := by
      simp [Complex.mul_re]
    have hinner : RCLike.re (lam * ⟪x, (∑ i, z i • P i) x⟫_ℂ) =
        ∑ i, (Complex.exp (-((θ : ℂ) * Complex.I)) * z i).im * RCLike.re ⟪x, P i x⟫_ℂ := by
      rw [sum_apply, inner_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [smul_apply, inner_smul_right, hreal i]
      simpa only [lam, mul_assoc, RCLike.re_to_complex] using
        hre_aux (Complex.exp (-((θ : ℂ) * Complex.I)) * z i) (RCLike.re ⟪x, P i x⟫_ℂ)
    rw [hinner, ← hsum_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le _ (Finset.mem_univ i))
      ((nonneg_iff_isPositive.mp (hnonneg i)).re_inner_nonneg_right x)

theorem hypLM_phaseOp_of_mem_rotatedPolyplaneDomain {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : ZSubspaceCollection ℂ ι H) {z : ι → ℂ} (hz : z ∈ rotatedPolyplaneDomain ι) :
    HypLM (C.phaseOp z) := by
  rw [C.phaseOp_def]
  exact hypLM_sum_of_isSelfAdjoint_nonneg_sum_eq_one C.phaseProj C.isSelfAdjoint_phaseProj
    C.nonneg_phaseProj C.sum_phaseProj_eq_one hz

/-- **Bessmertnyi Realization of the Effective Operator** (`prop:EffOpBessRealization`):
for `z ∈ D`, the multiphase `Z`-problem is uniquely solvable, `L_*(z)` is the unique effective
operator, and `L_*(z)` is the Schur complement of the normalized PSD operator pencil
`A(z) = ∑ i, z i • Aᵢ` compressed to `U ⊕⊥ E`. -/
theorem prop_effOpBessRealization {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (C : ZSubspaceCollection ℂ ι H)
    {z : ι → ℂ} (hz : z ∈ rotatedPolyplaneDomain ι) :
    let A : ι → WithLp 2 (↥C.triple.U × ↥C.triple.E) →L[ℂ]
        WithLp 2 (↥C.triple.U × ↥C.triple.E) := fun i ↦ C.upperCompression (C.phaseProj i)
    let Asub : ι → ↥(C.triple.U ⊔ C.triple.E) →L[ℂ] ↥(C.triple.U ⊔ C.triple.E) :=
      fun i ↦ C.upperSubspaceCompression (C.phaseProj i)
    let Az : WithLp 2 (↥C.triple.U × ↥C.triple.E) →L[ℂ]
        WithLp 2 (↥C.triple.U × ↥C.triple.E) := C.upperCompression (C.phaseOp z)
    HypLM (C.phaseOp z) ∧ HypH0 C.triple (C.phaseOp z) ∧
    ((∀ E₀ : C.triple.U, ∃! sol : C.triple.U × C.triple.E × C.triple.J,
        IsZSolution C.triple (C.phaseOp z) E₀ sol.1 sol.2.1 sol.2.2) ∧
      (∀ (E₀ J₀ : C.triple.U) (E : C.triple.E) (J : C.triple.J),
        IsZSolution C.triple (C.phaseOp z) E₀ J₀ E J ↔
          J₀ = effectiveOp C.triple (C.phaseOp z) E₀ ∧
          E = -(Ring.inverse (C.triple.block11 (C.phaseOp z))
            (C.triple.block10 (C.phaseOp z) E₀)) ∧
          J = C.triple.block20 (C.phaseOp z) E₀ +
            C.triple.block21 (C.phaseOp z) E)) ∧
    IsEffectiveOperator C.triple (C.phaseOp z) (effectiveOp C.triple (C.phaseOp z)) ∧
    (∀ M : ↥C.triple.U →L[ℂ] ↥C.triple.U,
      IsEffectiveOperator C.triple (C.phaseOp z) M → M = effectiveOp C.triple (C.phaseOp z)) ∧
    (∀ i, IsSelfAdjoint (A i) ∧ 0 ≤ A i) ∧ (∀ i, IsSelfAdjoint (Asub i) ∧ 0 ≤ Asub i) ∧
    ∑ i, A i = 1 ∧ ∑ i, Asub i = 1 ∧
    Az = ∑ i, z i • A i ∧ C.upperSubspaceCompression (C.phaseOp z) = ∑ i, z i • Asub i ∧
    (∀ i, (C.triple.upperEquiv : ↥(C.triple.U ⊔ C.triple.E) →L[ℂ]
          WithLp 2 (↥C.triple.U × ↥C.triple.E)) ∘L Asub i ∘L
          (C.triple.upperEquiv.symm :
            WithLp 2 (↥C.triple.U × ↥C.triple.E) →L[ℂ] ↥(C.triple.U ⊔ C.triple.E)) = A i) ∧
    IsUnit Az.blockEntry22 ∧ effectiveOp C.triple (C.phaseOp z) =
      opSchurComplement22 Az.blockEntry11 Az.blockEntry12 Az.blockEntry21
        (Ring.inverse Az.blockEntry22) := by
  have hLM := hypLM_phaseOp_of_mem_rotatedPolyplaneDomain C hz
  have h0 := hypH0_of_hypLM C.triple hLM
  obtain ⟨hsol, heff, huniq⟩ := thm_mainClassicalZProbEffOp C.triple h0
  refine ⟨hLM, h0, hsol, heff, huniq,
    fun i ↦ ⟨C.triple.isSelfAdjoint_upperCompression (C.isSelfAdjoint_phaseProj i),
      C.triple.nonneg_upperCompression (C.nonneg_phaseProj i)⟩,
    fun i ↦ ⟨C.triple.isSelfAdjoint_upperSubspaceCompression (C.isSelfAdjoint_phaseProj i),
      C.triple.nonneg_upperSubspaceCompression (C.nonneg_phaseProj i)⟩,
    by have h := (C.triple.upperCompression_sum Finset.univ (fun _ ↦ (1 : ℂ)) C.phaseProj).symm
       simp only [one_smul, C.sum_phaseProj_eq_one, C.triple.upperCompression_one] at h
       simpa [ZSubspaceCollection.upperCompression_def] using h,
    by have h :=
         (C.triple.upperSubspaceCompression_sum Finset.univ (fun _ ↦ (1 : ℂ)) C.phaseProj).symm
       simp only [one_smul, C.sum_phaseProj_eq_one, C.triple.upperSubspaceCompression_one] at h
       simpa [ZSubspaceCollection.upperSubspaceCompression_def] using h,
    by simp [ZSubspaceCollection.upperCompression_def, C.phaseOp_def,
      C.triple.upperCompression_sum],
    by simp [ZSubspaceCollection.upperSubspaceCompression_def, C.phaseOp_def,
      C.triple.upperSubspaceCompression_sum],
    fun i ↦ C.triple.conj_upperEquiv_upperSubspaceCompression (C.phaseProj i),
    by simpa [ZSubspaceCollection.upperCompression_def] using
      (hypH0_def C.triple (C.phaseOp z)).mp h0,
    by simp [ZSubspaceCollection.upperCompression_def, effectiveOp_def]⟩

/-- **Abstract Multiphase Keller–Dykhne–Mendelson Duality**
(`cor:AbstractMultiPhaseKellerDykhneMendelsonDuality`): under a skew-adjoint orthogonal
involution `R` with `R* = R⁻¹ = -R`, `R U ⊆ U`, `R E ⊆ J`, `R J ⊆ E`, and `R Pᵢ ⊆ Pᵢ`,
equality holds on all subspaces, `R` commutes with every `Λᵢ`, and for every `z ∈ D`,
`z⁻¹ ∈ D` and `L_*(z) = R_U ∘L [L_*(z⁻¹)]⁻¹ ∘L R_U⁻¹`. -/
theorem cor_abstractMultiPhaseKellerDykhneMendelsonDuality {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : ZSubspaceCollection ℂ ι H) {R : H →L[ℂ] H}
    (hR_unit : IsUnit R) (hR_adj : R.adjoint = Ring.inverse R)
    (hR_neg : Ring.inverse R = -R)
    (hRU : ∀ x ∈ C.triple.U, R x ∈ C.triple.U) (hRE : ∀ x ∈ C.triple.E, R x ∈ C.triple.J)
    (hRJ : ∀ x ∈ C.triple.J, R x ∈ C.triple.E)
    (hRP : ∀ i, ∀ x ∈ C.phase i, R x ∈ C.phase i) :
    (R '' (C.triple.U : Set H) = (C.triple.U : Set H) ∧
      R '' (C.triple.E : Set H) = (C.triple.J : Set H) ∧
      R '' (C.triple.J : Set H) = (C.triple.E : Set H) ∧
      ∀ i, R '' (C.phase i : Set H) = (C.phase i : Set H)) ∧
    (∀ i, R ∘L C.phaseProj i = C.phaseProj i ∘L R) ∧
    ∀ {z : ι → ℂ}, z ∈ rotatedPolyplaneDomain ι →
      let zinv : ι → ℂ := fun i ↦ (z i)⁻¹
      let RU : ↥C.triple.U →L[ℂ] ↥C.triple.U := R.restrict hRU
      zinv ∈ rotatedPolyplaneDomain ι ∧ IsUnit RU ∧
        IsUnit (effectiveOp C.triple (C.phaseOp zinv)) ∧
        effectiveOp C.triple (C.phaseOp z) =
          RU ∘L Ring.inverse (effectiveOp C.triple (C.phaseOp zinv)) ∘L Ring.inverse RU := by
  have hRR_apply (x : H) : R (R x) = -x := by
    have h1 : R ∘L (-R) = 1 := by
      rw [← ContinuousLinearMap.mul_def, ← hR_neg]; exact Ring.mul_inverse_cancel R hR_unit
    simpa only [comp_apply, map_neg, neg_apply, one_apply_eq_self, neg_eq_iff_eq_neg] using
      DFunLike.congr_fun h1 x
  have himgP (i : ι) : R '' (C.phase i : Set H) = (C.phase i : Set H) :=
    Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ hRP i x hx) fun y hy ↦
      ⟨-R y, (C.phase i).neg_mem (hRP i y hy), by rw [map_neg, hRR_apply, neg_neg]⟩
  have hcomm (i : ι) : R ∘L C.phaseProj i = C.phaseProj i ∘L R := by
    have htot : (⨆ j, C.phase j)ᗮ = ⊥ := by rw [C.iSup_eq_top, Submodule.top_orthogonal_eq_bot]
    rw [C.phaseProj_def]
    exact (Submodule.isReducing_coe_iff_commute_starProjection.mp
      ((OrthogonalFamily.of_pairwise C.orthoPhase).isReducing_of_mapsTo htot hRP i)).symm.eq
  obtain ⟨⟨hU, hE, hJ⟩, hKDM⟩ :=
    cor_abstractKellerDykhneMendelsonDuality C.triple hR_unit hR_adj hR_neg hRU hRE hRJ
  refine ⟨⟨hU, hE, hJ, himgP⟩, hcomm, fun {z} hz ↦ ?_⟩
  obtain ⟨hRU_unit, _, hConjUnit, hEq⟩ := hKDM (hypLM_phaseOp_of_mem_rotatedPolyplaneDomain C hz)
  have hconj :
      Ring.inverse R ∘L Ring.inverse (C.phaseOp z) ∘L R = C.phaseOp (fun i ↦ (z i)⁻¹) := by
    rw [C.ringInverse_phaseOp (ne_zero_of_mem_rotatedPolyplaneDomain hz)]
    have hcomm_op : C.phaseOp (fun i ↦ (z i)⁻¹) ∘L R = R ∘L C.phaseOp (fun i ↦ (z i)⁻¹) := by
      ext x; simp only [comp_apply, C.phaseOp_def, sum_apply, smul_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← comp_apply (C.phaseProj i), ← hcomm i]; rfl
    rw [hcomm_op, ← comp_assoc, show Ring.inverse R ∘L R = 1 by
      rw [← ContinuousLinearMap.mul_def]; exact Ring.inverse_mul_cancel R hR_unit, one_def, id_comp]
  rw [hconj] at hConjUnit hEq; exact ⟨inv_mem_rotatedPolyplaneDomain hz, hRU_unit, hConjUnit, hEq⟩

/-- **Abstract Multiphase Wiener Bounds and Monotonicity** (`cor:AbstWienerBounds`):
over any `RCLike 𝕜` scalar field,
(i) for positive `z : ι → ℝ`, `(∑ i, zᵢ⁻¹ Γ₀ Λᵢ Γ₀|_U)⁻¹ ≤ L_*(z) ≤ ∑ i, zᵢ Γ₀ Λᵢ Γ₀|_U`;
(ii) if `0 < zᵢ ≤ wᵢ`, then `L_*(z) ≤ L_*(w)`. -/
theorem cor_abstWienerBounds {𝕜 ι H : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (C : ZSubspaceCollection 𝕜 ι H) :
    (∀ z : ι → ℝ, (∀ i, 0 < z i) →
      IsUnit (∑ i, ((z i)⁻¹ : 𝕜) • C.phaseCompression i) ∧
      Ring.inverse (∑ i, ((z i)⁻¹ : 𝕜) • C.phaseCompression i) ≤
        effectiveOp C.triple (C.phaseOp (fun i ↦ (z i : 𝕜))) ∧
      effectiveOp C.triple (C.phaseOp (fun i ↦ (z i : 𝕜))) ≤
        ∑ i, (z i : 𝕜) • C.phaseCompression i) ∧
    (∀ z w : ι → ℝ, (∀ i, 0 < z i) → (∀ i, z i ≤ w i) →
      effectiveOp C.triple (C.phaseOp (fun i ↦ (z i : 𝕜))) ≤
        effectiveOp C.triple (C.phaseOp (fun i ↦ (w i : 𝕜)))) := by
  refine ⟨fun z hz ↦ ?_, fun z w hz hzw ↦ prop_effectiveOp_monotone C.triple
    (C.hypH2_phaseOp_of_pos hz) (C.hypH2_phaseOp_of_pos fun i ↦ lt_of_lt_of_le (hz i) (hzw i))
    (C.phaseOp_le_phaseOp hzw)⟩
  let Lz : H →L[𝕜] H := C.phaseOp (fun i ↦ (z i : 𝕜))
  obtain ⟨_, _, _, _, _, _, hunit, _, hlower, hupper⟩ :=
    thm_thomsonMinimizationPrinciple C.triple (C.hypH2_phaseOp_of_pos hz)
  have h00 : C.triple.block00 Lz = ∑ i, (z i : 𝕜) • C.phaseCompression i := by
    ext u; simp [Lz, C.phaseOp_def, C.triple.block00_apply, C.phaseCompression_apply, map_sum]
  have hinv00 :
      C.triple.block00 (Ring.inverse Lz) = ∑ i, ((z i)⁻¹ : 𝕜) • C.phaseCompression i := by
    rw [show Ring.inverse Lz = C.phaseOp (fun i ↦ ((z i)⁻¹ : 𝕜)) from by
      simpa [Lz, RCLike.ofReal_inv] using C.ringInverse_phaseOp fun i ↦ by
        exact_mod_cast (hz i).ne']
    ext u; simp [C.phaseOp_def, C.triple.block00_apply, C.phaseCompression_apply, map_sum]
  rw [hinv00] at hunit hlower; rw [h00] at hupper; exact ⟨hunit, hlower, hupper⟩

end RotatedPolyplaneAndConsequences

/-! ### 3. Unitary Range Restriction and Bessmertnyi Pencil Characterization -/

section PencilCharacterization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `V† ∘L V = 1`, then the range of `V` is a closed submodule. -/
theorem isClosed_range_of_adjoint_comp_eq_one {Vsp Wsp : Type*}
    [NormedAddCommGroup Vsp] [InnerProductSpace 𝕜 Vsp] [CompleteSpace Vsp]
    [NormedAddCommGroup Wsp] [InnerProductSpace 𝕜 Wsp] [CompleteSpace Wsp]
    (V : Vsp →L[𝕜] Wsp) (hV : V.adjoint ∘L V = 1) :
    IsClosed (LinearMap.range (V : Vsp →ₗ[𝕜] Wsp) : Set Wsp) := by
  have hleft : Function.LeftInverse V.adjoint V := fun x ↦ by
    simpa [comp_apply] using DFunLike.congr_fun hV x
  exact hleft.isClosed_range V.adjoint.continuous V.continuous

/-- **Unitary Range Restriction Lemma** (`lem:TUnitaryTransRestrV`):
if `V : Vsp →L[𝕜] Wsp` satisfies `V† ∘L V = 1`, then `range V` is closed,
`V ∘L V†` is the orthogonal projection onto `range V`, and the restrictions
`T : Vsp →L[𝕜] range V`, `S : range V →L[𝕜] Vsp` satisfy `S ∘L T = 1`, `T ∘L S = 1`,
`T† = S`, and `S† = T`. -/
theorem lem_tUnitaryTransRestrV {Vsp Wsp : Type*}
    [NormedAddCommGroup Vsp] [InnerProductSpace 𝕜 Vsp] [CompleteSpace Vsp]
    [NormedAddCommGroup Wsp] [InnerProductSpace 𝕜 Wsp] [CompleteSpace Wsp]
    (V : Vsp →L[𝕜] Wsp) (hV : V.adjoint ∘L V = 1) :
    let R : Submodule 𝕜 Wsp := LinearMap.range (V : Vsp →ₗ[𝕜] Wsp)
    IsClosed (R : Set Wsp) ∧
      ∀ [CompleteSpace ↥R],
        V ∘L V.adjoint = R.starProjection ∧
        let T : Vsp →L[𝕜] ↥R := V.codRestrict R fun v ↦ ⟨v, rfl⟩
        let S : ↥R →L[𝕜] Vsp := V.adjoint ∘L R.subtypeL
        S ∘L T = 1 ∧ T ∘L S = 1 ∧ T.adjoint = S ∧ S.adjoint = T := by
  intro R; refine ⟨isClosed_range_of_adjoint_comp_eq_one V hV, fun [CompleteSpace ↥R] ↦ ?_⟩
  have hVadj_V (v : Vsp) : V.adjoint (V v) = v := by
    simpa [comp_apply] using DFunLike.congr_fun hV v
  have hproj : V ∘L V.adjoint = R.starProjection := by
    ext w; rw [comp_apply]
    refine (Submodule.eq_starProjection_of_mem_orthogonal
      (LinearMap.mem_range.mpr ⟨V.adjoint w, rfl⟩) ?_).symm
    rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩; change ⟪V v, w - V (V.adjoint w)⟫_𝕜 = 0
    rw [inner_sub_right, ← adjoint_inner_left V (V.adjoint w) (V v), hVadj_V,
      adjoint_inner_right V v w, sub_self]
  have hST : (V.adjoint ∘L R.subtypeL) ∘L (V.codRestrict R fun v ↦ ⟨v, rfl⟩) = 1 := by
    ext v; exact hVadj_V v
  have hTS : (V.codRestrict R fun v ↦ ⟨v, rfl⟩) ∘L (V.adjoint ∘L R.subtypeL) = 1 := by
    ext y; have hy := DFunLike.congr_fun hproj (y : Wsp)
    rw [comp_apply, Submodule.starProjection_eq_self_iff.mpr y.2] at hy; exact hy
  have hTadj : (V.codRestrict R fun v ↦ ⟨v, rfl⟩).adjoint = V.adjoint ∘L R.subtypeL := by
    symm; rw [eq_adjoint_iff]; intro y v; exact adjoint_inner_left V v (y : Wsp)
  exact ⟨hproj, hST, hTS, hTadj, by rw [← hTadj, adjoint_adjoint]⟩

section BessmertnyiPencil

universe u₁ u₂ u₃

section PencilOps

variable {H₀ H₁ ι : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [Fintype ι]

/-- Homogeneous linear operator pencil `A(z) = ∑ i, z i • A i` on `WithLp 2 (H₀ × H₁)`. -/
def pencilOp (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (z : ι → ℂ) :
    WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁) := ∑ i, z i • A i
theorem pencilOp_def (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (z : ι → ℂ) :
    pencilOp A z = ∑ i, z i • A i := by rfl
@[simp, grind =] theorem pencilOp_apply (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁)))
    (z : ι → ℂ) (x : WithLp 2 (H₀ × H₁)) : pencilOp A z x = ∑ i, z i • A i x := by
  simp [pencilOp_def]

/-- Schur complement `A(z) / A₁₁(z)` of the pencil `A(z) = ∑ i, z i • A i` on `H₀`. -/
def pencilSchur (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (z : ι → ℂ) :
    H₀ →L[ℂ] H₀ :=
  let Az := pencilOp A z
  opSchurComplement22 Az.blockEntry11 Az.blockEntry12 Az.blockEntry21
    (Ring.inverse Az.blockEntry22)
theorem pencilSchur_def (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (z : ι → ℂ) :
    pencilSchur A z = let Az := pencilOp A z
      opSchurComplement22 Az.blockEntry11 Az.blockEntry12 Az.blockEntry21
        (Ring.inverse Az.blockEntry22) := by rfl
@[simp, grind =] theorem pencilSchur_apply
    (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (z : ι → ℂ) (x₀ : H₀) :
    pencilSchur A z x₀ = (pencilOp A z).blockEntry11 x₀ - (pencilOp A z).blockEntry12
      (Ring.inverse (pencilOp A z).blockEntry22 ((pencilOp A z).blockEntry21 x₀)) := by
  rw [pencilSchur_def, opSchurComplement22_apply]

theorem hypLM_pencilOp_of_mem_rotatedPolyplaneDomain [CompleteSpace H₀] [CompleteSpace H₁]
    (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (hAsa : ∀ i, IsSelfAdjoint (A i))
    (hAnonneg : ∀ i, 0 ≤ A i) (hAsum : ∑ i, A i = 1) {z : ι → ℂ}
    (hz : z ∈ rotatedPolyplaneDomain ι) : HypLM (pencilOp A z) := by
  rw [pencilOp_def]; exact hypLM_sum_of_isSelfAdjoint_nonneg_sum_eq_one A hAsa hAnonneg hAsum hz

theorem isUnit_blockEntry22_pencilOp_of_mem_rotatedPolyplaneDomain [CompleteSpace H₀]
    [CompleteSpace H₁] (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁)))
    (hAsa : ∀ i, IsSelfAdjoint (A i)) (hAnonneg : ∀ i, 0 ≤ A i) (hAsum : ∑ i, A i = 1)
    {z : ι → ℂ} (hz : z ∈ rotatedPolyplaneDomain ι) : IsUnit (pencilOp A z).blockEntry22 := by
  obtain ⟨lam, δ, hlam, hδ, hcoer⟩ := (hypLM_iff_coercive (pencilOp A z)).mp
    (hypLM_pencilOp_of_mem_rotatedPolyplaneDomain A hAsa hAnonneg hAsum hz)
  refine isUnit_of_hypLM ((hypLM_iff_coercive (pencilOp A z).blockEntry22).mpr
    ⟨lam, δ, hlam, hδ, fun x₁ ↦ ?_⟩)
  have hinner : ⟪x₁, (pencilOp A z).blockEntry22 x₁⟫_ℂ =
      ⟪WithLp.inrL 2 ℂ H₀ H₁ x₁, pencilOp A z (WithLp.inrL 2 ℂ H₀ H₁ x₁)⟫_ℂ := by
    rw [blockEntry22_def, comp_apply, comp_apply, ← WithLp.adjoint_inrL, adjoint_inner_right]
  rw [hinner, ← (WithLp.inrLi 2 ℂ H₀ H₁).norm_map x₁]; exact hcoer _

end PencilOps

private def bessCoordPhase (E : Type u₁) (ι : Type u₂) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (i : ι) : Submodule ℂ (PiLp 2 fun _ : ι ↦ E) where
  carrier := {v | ∀ j, j ≠ i → v j = 0}
  zero_mem' _ _ := rfl
  add_mem' hu hv j hj := by rw [PiLp.add_apply, hu j hj, hv j hj, add_zero]
  smul_mem' _ _ hv j hj := by rw [PiLp.smul_apply, hv j hj, smul_zero]

private theorem isClosed_bessCoordPhase {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (i : ι) :
    IsClosed (bessCoordPhase E ι i : Set (PiLp 2 fun _ : ι ↦ E)) := by
  rw [show (bessCoordPhase E ι i : Set (PiLp 2 fun _ : ι ↦ E)) =
    ⋂ (j : ι) (_ : j ≠ i), (fun v : PiLp 2 fun _ : ι ↦ E ↦ v j) ⁻¹' {0} by
      ext v; simp [Set.mem_iInter]; rfl]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ E) j).continuous

private theorem pairwise_isOrtho_bessCoordPhase {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Pairwise fun i j ↦ (bessCoordPhase E ι i).IsOrtho (bessCoordPhase E ι j) := by
  intro i j hij u hu v hv; rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  if hki : k = i then subst hki; rw [hv k hij, inner_zero_left]
  else rw [hu k hki, inner_zero_right]

private theorem iSup_bessCoordPhase_eq_top {E ι : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] : (⨆ i, bessCoordPhase E ι i) = ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  classical
  rw [eq_top_iff]; intro v _
  have hv : v = ∑ i, PiLp.single 2 i (v i) := by
    ext j; change v.ofLp j = (∑ i, PiLp.single 2 i (v i)).ofLp j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j))), PiLp.single_eq_same]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i fun j hj ↦ by simp [hj]

private def bessV {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Vi : ι → E →L[ℂ] E) : E →L[ℂ] PiLp 2 fun _ : ι ↦ E :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi Vi

private theorem adjoint_bessV_apply {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Vi : ι → E →L[ℂ] E)
    (v : PiLp 2 fun _ : ι ↦ E) : (bessV Vi).adjoint v = ∑ i, (Vi i).adjoint (v i) := by
  have h : ∑ i, (Vi i).adjoint ∘L PiLp.proj 2 (fun _ : ι ↦ E) i = (bessV Vi).adjoint := by
    rw [eq_adjoint_iff]; intro w x
    simp only [sum_apply, comp_apply, PiLp.proj_apply, sum_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ adjoint_inner_left (Vi i) x (w i)
  simpa [sum_apply, comp_apply, PiLp.proj_apply] using DFunLike.congr_fun h.symm v

private theorem bessV_proj_eq_one_helpers {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Fintype ι]
    (Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))
    (hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1) :
    let H := PiLp 2 fun _ : ι ↦ WithLp 2 (H₀ × H₁)
    let V0 := bessV Vi ∘L WithLp.inlL 2 ℂ H₀ H₁
    let V1 := bessV Vi ∘L WithLp.inrL 2 ℂ H₀ H₁
    (V0.adjoint ∘L V0 = 1) ∧ (V1.adjoint ∘L V1 = 1) ∧
    (LinearMap.range (V0 : H₀ →ₗ[ℂ] H)).IsOrtho (LinearMap.range (V1 : H₁ →ₗ[ℂ] H)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [adjoint_comp, WithLp.adjoint_inlL, comp_assoc, ← comp_assoc (bessV Vi).adjoint, hVadj_V,
      one_def, id_comp, WithLp.fstL_comp_inlL]; rfl
  · rw [adjoint_comp, WithLp.adjoint_inrL, comp_assoc, ← comp_assoc (bessV Vi).adjoint, hVadj_V,
      one_def, id_comp, WithLp.sndL_comp_inrL]; rfl
  · rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x₀, rfl⟩ _ ⟨x₁, rfl⟩
    change ⟪bessV Vi (WithLp.inlL 2 ℂ H₀ H₁ x₀), bessV Vi (WithLp.inrL 2 ℂ H₀ H₁ x₁)⟫_ℂ = 0
    rw [← adjoint_inner_left, ← comp_apply, hVadj_V, one_apply_eq_self, WithLp.prod_inner_apply]
    simp

private def bessCollection {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Fintype ι]
    (Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))
    (hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1) :
    ZSubspaceCollection ℂ ι (PiLp 2 fun _ : ι ↦ WithLp 2 (H₀ × H₁)) :=
  let H := PiLp 2 fun _ : ι ↦ WithLp 2 (H₀ × H₁)
  let V0 := bessV Vi ∘L WithLp.inlL 2 ℂ H₀ H₁; let V1 := bessV Vi ∘L WithLp.inrL 2 ℂ H₀ H₁
  let U := LinearMap.range (V0 : H₀ →ₗ[ℂ] H); let Esub := LinearMap.range (V1 : H₁ →ₗ[ℂ] H)
  have hh := bessV_proj_eq_one_helpers Vi hVadj_V
  have hUc := isClosed_range_of_adjoint_comp_eq_one V0 hh.1
  have hEc := isClosed_range_of_adjoint_comp_eq_one V1 hh.2.1
  have := hUc.completeSpace_coe; have := hEc.completeSpace_coe
  have : (U ⊔ Esub).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho hh.2.2
  { triple :=
      { U := U, E := Esub, J := (U ⊔ Esub)ᗮ, isClosedU := hUc, isClosedE := hEc,
        isClosedJ := (U ⊔ Esub).isClosed_orthogonal, orthoUE := hh.2.2,
        orthoUJ := fun _ hx _ hy ↦ inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal _ _).mp hy _ (Submodule.mem_sup_left hx)),
        orthoEJ := fun _ hx _ hy ↦ inner_eq_zero_symm.mp
          ((Submodule.mem_orthogonal _ _).mp hy _ (Submodule.mem_sup_right hx)),
        sup_eq_top := Submodule.sup_orthogonal_of_hasOrthogonalProjection }
    phase := bessCoordPhase (WithLp 2 (H₀ × H₁)) ι
    isClosedPhase := fun i ↦ isClosed_bessCoordPhase i
    orthoPhase := pairwise_isOrtho_bessCoordPhase, iSup_eq_top := iSup_bessCoordPhase_eq_top }

private theorem bessCollection_phaseProj_apply {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [Fintype ι] [DecidableEq ι] (Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))
    (hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1) (i : ι)
    (v : PiLp 2 fun _ : ι ↦ WithLp 2 (H₀ × H₁)) :
    (bessCollection Vi hVadj_V).phaseProj i v = PiLp.single 2 i (v i) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal (fun j hj ↦ PiLp.single_eq_of_ne 2 hj _) ?_
  rw [Submodule.mem_orthogonal]; intro w hw; rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun k _ ↦
    if hki : k = i then by subst hki; simp else by rw [hw k hki, inner_zero_left]

private theorem bessCollection_V_conj_phaseOp {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Fintype ι]
    (A Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))
    (hVi_sa : ∀ i, IsSelfAdjoint (Vi i)) (hVi_sq : ∀ i, Vi i ∘L Vi i = A i)
    (hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1) (z : ι → ℂ) :
    (bessV Vi).adjoint ∘L (bessCollection Vi hVadj_V).phaseOp z ∘L bessV Vi = pencilOp A z := by
  classical
  have hPi (i : ι) : (bessV Vi).adjoint ∘L (bessCollection Vi hVadj_V).phaseProj i ∘L bessV Vi =
      A i := by
    ext x; rw [comp_apply, comp_apply, adjoint_bessV_apply, bessCollection_phaseProj_apply,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
      PiLp.single_eq_same, (hVi_sa i).adjoint_eq]
    exact DFunLike.congr_fun (hVi_sq i) x
  ext x; simp only [ZSubspaceCollection.phaseOp_def, pencilOp_def, comp_apply, sum_apply,
    smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [comp_apply] using congrArg (z i • ·) (DFunLike.congr_fun (hPi i) x)

private theorem bessW_comp_adjoint_eq_starProjection {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (W : E →L[ℂ] F) (K : Submodule ℂ F) [K.HasOrthogonalProjection]
    (hW_adj : W.adjoint ∘L W = 1) (hK_range : ∀ x, W x ∈ K)
    (hK_mem : ∀ w, w ∈ K → ∃ x, W x = w) : W ∘L W.adjoint = K.starProjection := by
  have hW : ∀ x, W.adjoint (W x) = x := fun x ↦ by rw [← comp_apply, hW_adj, one_apply_eq_self]
  ext w; rw [comp_apply]
  refine (Submodule.eq_starProjection_of_mem_orthogonal (hK_range (W.adjoint w)) ?_).symm
  rw [Submodule.mem_orthogonal]; intro u hu; obtain ⟨x, rfl⟩ := hK_mem u hu
  change ⟪W x, w - W (W.adjoint w)⟫_ℂ = 0
  rw [inner_sub_right, ← adjoint_inner_left W (W.adjoint w) (W x), hW,
    adjoint_inner_right W x w, sub_self]

private def bessEquiv {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Fintype ι]
    (Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))
    (hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1) :
    H₀ ≃ₗᵢ[ℂ] (bessCollection Vi hVadj_V).triple.U :=
  let H := PiLp 2 fun _ : ι ↦ WithLp 2 (H₀ × H₁); let C := bessCollection Vi hVadj_V
  let V0 := bessV Vi ∘L WithLp.inlL 2 ℂ H₀ H₁
  let T_clm : H₀ →L[ℂ] C.triple.U := V0.codRestrict C.triple.U fun v ↦ ⟨v, rfl⟩
  let S_clm : C.triple.U →L[ℂ] H₀ := V0.adjoint ∘L C.triple.U.subtypeL
  have hST : S_clm ∘L T_clm = 1 := ContinuousLinearMap.ext fun x₀ ↦ by
    change V0.adjoint (V0 x₀) = x₀
    rw [← comp_apply, (bessV_proj_eq_one_helpers Vi hVadj_V).1, one_apply_eq_self]
  have hTS : T_clm ∘L S_clm = 1 := ContinuousLinearMap.ext fun y ↦ Subtype.ext <| by
    have hy := DFunLike.congr_fun (bessW_comp_adjoint_eq_starProjection V0 C.triple.U
      (bessV_proj_eq_one_helpers Vi hVadj_V).1 (fun v ↦ ⟨v, rfl⟩) fun _ hx ↦ hx) (y : H)
    rw [comp_apply, Submodule.starProjection_eq_self_iff.mpr y.2] at hy; exact hy
  have hTadj : T_clm.adjoint = S_clm := by
    symm; rw [eq_adjoint_iff]; intro y x₀; exact adjoint_inner_left V0 x₀ (y : H)
  { toLinearMap := T_clm.toLinearMap, invFun := S_clm
    left_inv := fun x ↦ DFunLike.congr_fun hST x, right_inv := fun y ↦ DFunLike.congr_fun hTS y
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      change ‖T_clm x‖ ^ 2 = ‖x‖ ^ 2
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_left, hTadj,
        ← comp_apply, hST, one_apply_eq_self] }

private theorem bessCollection_schur {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Fintype ι]
    (A Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))
    (hVi_sa : ∀ i, IsSelfAdjoint (Vi i)) (hVi_sq : ∀ i, Vi i ∘L Vi i = A i)
    (hAsa : ∀ i, IsSelfAdjoint (A i)) (hAnonneg : ∀ i, 0 ≤ A i) (hAsum : ∑ i, A i = 1)
    (hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1) :
    let C := bessCollection Vi hVadj_V
    ∃ T : H₀ ≃ₗᵢ[ℂ] C.triple.U, ∀ {z : ι → ℂ}, z ∈ rotatedPolyplaneDomain ι →
      pencilSchur A z = (T : H₀ →L[ℂ] C.triple.U).adjoint ∘L
        effectiveOp C.triple (C.phaseOp z) ∘L (T : H₀ →L[ℂ] C.triple.U) := by
  let H := PiLp 2 fun _ : ι ↦ WithLp 2 (H₀ × H₁); let V := bessV Vi
  let V0 := V ∘L WithLp.inlL 2 ℂ H₀ H₁; let V1 := V ∘L WithLp.inrL 2 ℂ H₀ H₁
  let C := bessCollection Vi hVadj_V; let T : H₀ ≃ₗᵢ[ℂ] C.triple.U := bessEquiv Vi hVadj_V
  refine ⟨T, fun {z} hz ↦ ?_⟩
  have h0 := hypH0_of_hypLM C.triple (hypLM_phaseOp_of_mem_rotatedPolyplaneDomain C hz)
  have hAz22 := isUnit_blockEntry22_pencilOp_of_mem_rotatedPolyplaneDomain A hAsa hAnonneg hAsum hz
  have hh := bessV_proj_eq_one_helpers Vi hVadj_V
  have hV_proj : V ∘L V.adjoint = (C.triple.U ⊔ C.triple.E).starProjection := by
    have hsum_V : V ∘L V.adjoint = V0 ∘L V0.adjoint + V1 ∘L V1.adjoint := by
      rw [← id_comp (V.adjoint), ← WithLp.inlL_comp_fstL_add_inrL_comp_sndL 2 ℂ H₀ H₁]
      simp only [V0, V1, adjoint_comp, WithLp.adjoint_inlL, WithLp.adjoint_inrL,
        add_comp, comp_add, comp_assoc]
    rw [hsum_V, bessW_comp_adjoint_eq_starProjection V0 C.triple.U hh.1 (fun v ↦ ⟨v, rfl⟩)
        (fun _ hx ↦ hx), bessW_comp_adjoint_eq_starProjection V1 C.triple.E hh.2.1
        (fun v ↦ ⟨v, rfl⟩) (fun _ hx ↦ hx),
      Submodule.starProjection_sup_of_isOrtho C.triple.orthoUE]
  refine ContinuousLinearMap.ext fun x₀ ↦ ?_
  set Az := pencilOp A z; set w₀ : H₀ := pencilSchur A z x₀
  set x₁ : H₁ := -(Ring.inverse Az.blockEntry22 (Az.blockEntry21 x₀))
  have hAz_apply : Az (WithLp.toLp 2 (x₀, x₁)) = WithLp.inlL 2 ℂ H₀ H₁ w₀ := by
    have h2 : Az.blockEntry21 x₀ + Az.blockEntry22 x₁ = 0 := by
      have hm := DFunLike.congr_fun (Ring.mul_inverse_cancel Az.blockEntry22 hAz22)
        (Az.blockEntry21 x₀)
      simp only [x₁, map_neg, ContinuousLinearMap.mul_def, comp_apply, one_apply_eq_self] at hm ⊢
      rw [hm, add_neg_cancel]
    rw [← blockOp_blockEntries Az, blockOp_apply]; apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ h2; change Az.blockEntry11 x₀ + Az.blockEntry12 x₁ = w₀
    simp only [w₀, x₁, Az, pencilSchur_apply, sub_eq_add_neg, map_neg]
  have hupper_eq : (C.triple.U ⊔ C.triple.E).starProjection
      (C.phaseOp z ((T x₀ : H) + (V1 x₁ : H))) = (T w₀ : H) := by
    rw [show (T x₀ : H) + (V1 x₁ : H) = V (WithLp.toLp 2 (x₀, x₁)) from by
        rw [show WithLp.toLp 2 (x₀, x₁) = WithLp.inlL 2 ℂ H₀ H₁ x₀ + WithLp.inrL 2 ℂ H₀ H₁ x₁
          from WithLp.ofLp_injective 2 <| Prod.ext (add_zero _).symm (zero_add _).symm, map_add]
        rfl,
      ← hV_proj, comp_apply, ← comp_apply V.adjoint, ← comp_apply (V.adjoint ∘L C.phaseOp z),
      comp_assoc, bessCollection_V_conj_phaseOp A Vi hVi_sa hVi_sq hVadj_V z, hAz_apply]; rfl
  let e_E : C.triple.E := ⟨V1 x₁, ⟨x₁, rfl⟩⟩
  let j_J : C.triple.J :=
    C.triple.J.orthogonalProjectionOnto (C.phaseOp z ((T x₀ : H) + (e_E : H)))
  have hsol : IsZSolution C.triple (C.phaseOp z) (T x₀) (T w₀) e_E j_J := by
    rw [isZSolution_def]
    have hsup : C.triple.projU + C.triple.projE = (C.triple.U ⊔ C.triple.E).starProjection := by
      rw [C.triple.projU_def, C.triple.projE_def]
      exact (Submodule.starProjection_sup_of_isOrtho C.triple.orthoUE).symm
    have hdecomp := DFunLike.congr_fun C.triple.projU_add_projE_add_projJ
      (C.phaseOp z ((T x₀ : H) + (e_E : H)))
    rw [add_apply, hsup, one_apply_eq_self] at hdecomp
    have he_eq : (e_E : H) = V1 x₁ := rfl
    rw [he_eq] at hdecomp ⊢; rw [hupper_eq] at hdecomp
    rw [show (j_J : H) = C.triple.projJ (C.phaseOp z ((T x₀ : H) + V1 x₁)) by
      simp [j_J, C.triple.projJ_def, Submodule.coe_orthogonalProjectionOnto_apply, he_eq], hdecomp]
  have hEff : T w₀ = effectiveOp C.triple (C.phaseOp z) (T x₀) :=
    (isEffectiveOperator_def _ _ _).mp (thm_mainClassicalZProbEffOp C.triple h0).2.1
      (T x₀) (T w₀) e_E j_J hsol
  rw [comp_apply, comp_apply, LinearIsometryEquiv.adjoint_eq_symm]
  change w₀ = T.symm (effectiveOp C.triple (C.phaseOp z) (T x₀)); rw [← hEff, T.symm_apply_apply]

/-- **Bessmertnyi Characterization via Effective Operators** (`thm:BessNHPSDPCharViaEffOp`):
the Schur complement `f(z) = A(z) / A₁₁(z)` of any normalized homogeneous positive semidefinite
operator pencil `A(z) = ∑ i, z i • Aᵢ` on `WithLp 2 (H₀ × H₁)` is well-defined on `D` and
unitarily equivalent to the effective operator `L_*(z)` of an abstract multiphase composite
`C : ZSubspaceCollection ℂ ι H` via a constant unitary `T : H₀ ≃ₗᵢ[ℂ] C.triple.U`. -/
theorem thm_bessNHPSDPCharViaEffOp {H₀ : Type u₁} {H₁ : Type u₂} {ι : Type u₃}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Fintype ι]
    (A : ι → (WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁))) (hAsa : ∀ i, IsSelfAdjoint (A i))
    (hAnonneg : ∀ i, 0 ≤ A i) (hAsum : ∑ i, A i = 1) :
    (∀ {z : ι → ℂ}, z ∈ rotatedPolyplaneDomain ι →
      HypLM (pencilOp A z) ∧ IsUnit (pencilOp A z).blockEntry22) ∧
    ∃ (H : Type (max u₁ u₂ u₃)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (C : ZSubspaceCollection ℂ ι H) (T : H₀ ≃ₗᵢ[ℂ] C.triple.U),
      ∀ {z : ι → ℂ}, z ∈ rotatedPolyplaneDomain ι →
        pencilSchur A z = (T : H₀ →L[ℂ] C.triple.U).adjoint ∘L
          effectiveOp C.triple (C.phaseOp z) ∘L (T : H₀ →L[ℂ] C.triple.U) := by
  refine ⟨fun {z} hz ↦ ⟨hypLM_pencilOp_of_mem_rotatedPolyplaneDomain A hAsa hAnonneg hAsum hz,
      isUnit_blockEntry22_pencilOp_of_mem_rotatedPolyplaneDomain A hAsa hAnonneg hAsum hz⟩, ?_⟩
  let Vi : ι → WithLp 2 (H₀ × H₁) →L[ℂ] WithLp 2 (H₀ × H₁) := fun i ↦ CFC.sqrt (A i)
  have hVi_sa (i : ι) : IsSelfAdjoint (Vi i) :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (A i))).isSelfAdjoint
  have hVadj_V : (bessV Vi).adjoint ∘L bessV Vi = 1 := by
    ext x; rw [comp_apply, adjoint_bessV_apply, one_apply_eq_self]
    calc ∑ i, (Vi i).adjoint ((bessV Vi) x i)
        = ∑ i, (Vi i ∘L Vi i) x := Finset.sum_congr rfl fun i _ ↦ by
          rw [(hVi_sa i).adjoint_eq]; rfl
      _ = (∑ i, A i) x := by
          rw [sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self (A i) (hAnonneg i)]
      _ = x := by rw [hAsum, one_apply_eq_self]
  obtain ⟨T, hEq⟩ := bessCollection_schur A Vi hVi_sa
    (fun i ↦ CFC.sqrt_mul_sqrt_self (A i) (hAnonneg i)) hAsa hAnonneg hAsum hVadj_V
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, T, fun hz ↦ hEq hz⟩

end BessmertnyiPencil

end PencilCharacterization

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete 2-phase witness on `EuclideanSpace ℂ (Fin 3)` with skew-adjoint orthogonal
involution `R` satisfying all hypotheses of `cor_abstractMultiPhaseKellerDykhneMendelsonDuality`
and nontrivial phase projections `C.phaseProj 0 ≠ C.triple.projU`. -/
theorem exists_zSubspaceCollection_witness :
    ∃ (C : ZSubspaceCollection ℂ (Fin 2) (EuclideanSpace ℂ (Fin 3)))
      (R : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)),
      IsUnit R ∧ R.adjoint = Ring.inverse R ∧ Ring.inverse R = -R ∧
      (∀ x ∈ C.triple.U, R x ∈ C.triple.U) ∧ (∀ x ∈ C.triple.E, R x ∈ C.triple.J) ∧
      (∀ x ∈ C.triple.J, R x ∈ C.triple.E) ∧ (∀ i, ∀ x ∈ C.phase i, R x ∈ C.phase i) ∧
      C.phaseProj 0 ≠ C.triple.projU ∧ C.phase 0 ≠ ⊥ ∧ C.phase 1 ≠ ⊥ := by
  let e : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  let U : Submodule ℂ _ := ℂ ∙ e 0; let E : Submodule ℂ _ := ℂ ∙ e 1
  let J : Submodule ℂ _ := ℂ ∙ e 2
  have horth_e {i j : Fin 3} (hij : i ≠ j) : (ℂ ∙ e i).IsOrtho (ℂ ∙ e j) := by
    rw [Submodule.isOrtho_span]; rintro _ ⟨rfl⟩ _ ⟨rfl⟩
    simp [e, EuclideanSpace.inner_single_left, hij]
  have htop_triple : U ⊔ E ⊔ J = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hm (k : Fin 3) (c : ℂ) : c • e k ∈ ℂ ∙ e k :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [show x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 by
      ext i; fin_cases i <;> simp [e, EuclideanSpace.single]]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (hm 0 _) (hm 1 _)) (hm 2 _)
  let T : OrthogonalTriple ℂ (EuclideanSpace ℂ (Fin 3)) :=
    { U := U, E := E, J := J, isClosedU := U.isClosed_of_finiteDimensional,
      isClosedE := E.isClosed_of_finiteDimensional, isClosedJ := J.isClosed_of_finiteDimensional,
      orthoUE := horth_e (by decide), orthoUJ := horth_e (by decide),
      orthoEJ := horth_e (by decide), sup_eq_top := htop_triple }
  let u₁ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 1, -Complex.I]
  let u₂ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![2, -1, Complex.I]
  let u₃ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 1, Complex.I]
  let P : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := ![ℂ ∙ u₁, (ℂ ∙ u₂) ⊔ (ℂ ∙ u₃)]
  have hP01 : (ℂ ∙ u₁).IsOrtho ((ℂ ∙ u₂) ⊔ (ℂ ∙ u₃)) := by
    rw [Submodule.isOrtho_sup_right, Submodule.isOrtho_span, Submodule.isOrtho_span]
    refine ⟨fun _ h1 _ h2 ↦ ?_, fun _ h1 _ h2 ↦ ?_⟩ <;> rcases h1, h2 with ⟨rfl, rfl⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u₁, u₂, RCLike.inner_apply]; ring
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [u₁, u₃, RCLike.inner_apply]
  have hPortho : Pairwise fun i j ↦ (P i).IsOrtho (P j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [P, hP01.symm]
  have hPsup : (⨆ i, P i) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let c₁ := (x 0 + x 1 + Complex.I * x 2) / 3; let c₂ := (2 * x 0 - x 1 - Complex.I * x 2) / 6
    let c₃ := (x 1 - Complex.I * x 2) / 2
    rw [show x = c₁ • u₁ + (c₂ • u₂ + c₃ • u₃) by
      ext i; fin_cases i <;> simp [c₁, c₂, c₃, u₁, u₂, u₃] <;> ring_nf; simp [Complex.I_sq]]
    exact sup_le (le_iSup P 0) (le_iSup P 1) <| Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  let C : ZSubspaceCollection ℂ (Fin 2) (EuclideanSpace ℂ (Fin 3)) :=
    { triple := T, phase := P, isClosedPhase := fun i ↦ (P i).isClosed_of_finiteDimensional,
      orthoPhase := hPortho, iSup_eq_top := hPsup }
  let R : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![Complex.I * x 0, -x 2, x 1]
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp; ring }
  have hRR : R ∘L R = -1 := by
    ext x i; fin_cases i <;> simp [R]; ring_nf; simp [Complex.I_sq]
  have hmul1 : R * (-R) = 1 := by rw [ContinuousLinearMap.mul_def, comp_neg, hRR, neg_neg]
  have hRunit : IsUnit R := isUnit_iff_exists.mpr
    ⟨-R, hmul1, by rw [ContinuousLinearMap.mul_def, neg_comp, hRR, neg_neg]⟩
  have hRinv : Ring.inverse R = -R := by
    rw [← mul_one (Ring.inverse R), ← hmul1, ← mul_assoc, Ring.inverse_mul_cancel R hRunit, one_mul]
  have hRadj : R.adjoint = Ring.inverse R := by
    rw [hRinv]; refine ((eq_adjoint_iff (-R) R).mpr fun x y ↦ ?_).symm
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [R, RCLike.inner_apply]; ring
  have hspan {v w : EuclideanSpace ℂ (Fin 3)} (c : ℂ) (hRv : ∀ i, (R v) i = c * w i)
      {x : EuclideanSpace ℂ (Fin 3)} (hx : x ∈ ℂ ∙ v) : R x ∈ ℂ ∙ w := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, show R v = c • w from by ext i; exact hRv i, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hRP : ∀ i, ∀ x ∈ C.phase i, R x ∈ C.phase i := fun i x hx ↦ by
    fin_cases i
    · exact hspan Complex.I (fun j ↦ by fin_cases j <;> simp [R, u₁]) hx
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]; exact Submodule.add_mem_sup
        (hspan Complex.I (fun j ↦ by fin_cases j <;> simp [R, u₂]) hy)
        (hspan (-Complex.I) (fun j ↦ by fin_cases j <;> simp [R, u₃]) hz)
  have hneq : C.phaseProj 0 ≠ C.triple.projU := fun heq ↦ by
    have he0 : C.phaseProj 0 (e 0) = e 0 := by
      rw [heq, C.triple.projU_def,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _)]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (he0 ▸ Submodule.starProjection_apply_mem (C.phase 0) (e 0))
    have ha0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) ha
    have ha1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) ha
    simp [u₁, e, EuclideanSpace.single] at ha0 ha1; simp [ha1] at ha0
  have hP0_ne : C.phase 0 ≠ ⊥ := fun h0 ↦ by
    have hm : u₁ ∈ (⊥ : Submodule ℂ _) := h0 ▸ Submodule.mem_span_singleton_self u₁
    rw [Submodule.mem_bot] at hm; simpa [u₁] using congrArg (fun v : EuclideanSpace ℂ _ ↦ v 0) hm
  have hP1_ne : C.phase 1 ≠ ⊥ := fun h0 ↦ by
    have hm : u₂ ∈ (⊥ : Submodule ℂ _) :=
      h0 ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self u₂)
    rw [Submodule.mem_bot] at hm; simpa [u₂] using congrArg (fun v : EuclideanSpace ℂ _ ↦ v 0) hm
  exact ⟨C, R, hRunit, hRadj, hRinv,
    fun x hx ↦ hspan Complex.I (fun j ↦ by fin_cases j <;> simp [R, e, EuclideanSpace.single]) hx,
    fun x hx ↦ hspan 1 (fun j ↦ by fin_cases j <;> simp [R, e, EuclideanSpace.single]) hx,
    fun x hx ↦ hspan (-1) (fun j ↦ by fin_cases j <;> simp [R, e, EuclideanSpace.single]) hx,
    hRP, hneq, hP0_ne, hP1_ne⟩

/-- Concrete non-diagonal normalized PSD pencil witness `A₀, A₁` on `WithLp 2 (ℂ × ℂ)`
exercising `thm_bessNHPSDPCharViaEffOp`. -/
theorem exists_bessmertnyi_pencil_witness :
    ∃ A : Fin 2 → (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)),
      (∀ i, IsSelfAdjoint (A i) ∧ 0 ≤ A i) ∧
      ∑ i, A i = 1 ∧ (A 0).blockEntry12 ≠ 0 ∧ (A 1).blockEntry12 ≠ 0 := by
  let h : ℂ := ((2⁻¹ : ℝ) : ℂ)
  let mkM (s : ℂ) : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    blockOp (h • 1) (s • (h • 1)) (s • (h • 1)) (h • 1)
  have hsa1 : IsSelfAdjoint (h • (1 : ℂ →L[ℂ] ℂ)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, adjoint_one, Complex.conj_ofReal]
  have hmk (s : ℂ) (hs : s = 1 ∨ s = -1) : IsSelfAdjoint (mkM s) ∧ 0 ≤ mkM s := by
    have hsa : IsSelfAdjoint (mkM s) := isSelfAdjoint_blockOp_iff.mpr
      ⟨hsa1, hsa1, by rcases hs with rfl | rfl <;> simp [hsa1.adjoint_eq]⟩
    refine ⟨hsa, ?_⟩
    rw [← show (mkM s).adjoint ∘L mkM s = mkM s by
      rw [hsa.adjoint_eq]; rcases hs with rfl | rfl <;>
      · rw [blockOp_comp_blockOp, blockOp_eq_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [h] <;> norm_num]
    exact nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self (mkM s))
  let A : Fin 2 → (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) := ![mkM 1, mkM (-1)]
  refine ⟨A, fun i ↦ by fin_cases i; exacts [hmk 1 (Or.inl rfl), hmk (-1) (Or.inr rfl)],
    by rw [Fin.sum_univ_two]; ext p; exact WithLp.ofLp_injective 2 <|
      Prod.ext (by simp [A, mkM, h]; ring) (by simp [A, mkM, h]; ring),
    fun h0 ↦ by simpa [A, mkM, h] using DFunLike.congr_fun h0 1,
    fun h0 ↦ by simpa [A, mkM, h] using DFunLike.congr_fun h0 1⟩

end Witnesses

end Papers.arxiv_2512_09860

end
