module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Designing optimal dual frames for $\ell^p-$average error optimization",
   arXiv:2508.07158, https://arxiv.org/abs/2508.07158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import TauCeti.Analysis.InnerProductSpace.Frame

/-!
# Dual Frames, Uniform Duals, and Erasure Error Operators

Foundational Section 2 theory for `Arxiv_lp_average.tex`
(`arXiv:2508.07158`, Section 2):

* **Dual frames & perturbation parameterization**: `IsDualFrame`, symmetry `isDualFrame_comm`,
  duality of `FiniteFrame.canonicalDual` (`IsFrame.isDualFrame_canonicalDual`), closed-form
  canonical duals of tight and Parseval frames (`IsTight.canonicalDual_eq_inv_smul`,
  `IsParseval.canonicalDual_eq_self`), perturbation characterization
  `isDualFrame_iff_exists_perturbation`, and finite-dimensional trace identities
  `IsDualFrame.sum_inner_eq_finrank` and `sum_inner_perturbation_eq_zero`.
* **Minimal $\ell^2$-norm coefficient identity (`\label{olethm1}`, Proposition 2.5)**:
  `IsFrame.sum_norm_sq_eq_canonicalDual_add`.
* **Uniform dual frames (Definitions 2.1 & 2.3, Remark 2.2 `\label{rem3point2}`, Proposition 2.6)**:
  `IsOneUniformDual`, `IsOneUniformDual.inner_eq_finrank_div_card`,
  `IsTight.isOneUniformDual_canonicalDual`, `IsTwoUniformDual`, and the off-diagonal energy
  lower bound `IsOneUniformDual.finrank_sub_sq_div_card_le_sum_offDiag`.
* **Continuous analysis, synthesis, and erasure error operators**: `analysisCLM`, `synthesisCLM`,
  diagonal erasure projection `erasureDiagOp`, and the erasure error operator
  `erasureErrorOp 𝕜 F G Λ = synthesisCLM 𝕜 G ∘L erasureDiagOp 𝕜 Λ ∘L analysisCLM 𝕜 F`, including
  the full-index identity `IsDualFrame.erasureErrorOp_univ` and the rank-one single-erasure formula
  `erasureErrorOp_singleton_eq_rankOne`.
-/

@[expose] public section
noncomputable section

open FiniteFrame
open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2508_07158

/-! ### Dual Frame Predicate and Canonical Dual Formulas -/

section DualFrames

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `G : ι → E` is a dual frame of `F : ι → E` over `𝕜` if every `x : E`
admits the reconstruction `∑ i, ⟪F i, x⟫_𝕜 • G i = x` (`\eqref{eqn2point1reconstruction}`). -/
def IsDualFrame (F G : ι → E) : Prop :=
  ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x

variable (𝕜) in
/-- Definitional equation for `IsDualFrame`. -/
theorem isDualFrame_def (F G : ι → E) :
    IsDualFrame 𝕜 F G = (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x) := rfl

/-- Characterization of `IsDualFrame`. -/
@[simp, grind =]
theorem isDualFrame_iff {F G : ι → E} :
    IsDualFrame 𝕜 F G ↔ ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • G i = x := Iff.rfl

/-- Reconstruction formula `∑ i, ⟪F i, x⟫_𝕜 • G i = x` for a dual pair `(F, G)`. -/
theorem IsDualFrame.reconstruction {F G : ι → E} (h : IsDualFrame 𝕜 F G) (x : E) :
    ∑ i, ⟪F i, x⟫_𝕜 • G i = x := h x

/-- Symmetry of the dual frame relation: `G` is a dual of `F` if and only if `F` is a dual of `G`.
-/
theorem isDualFrame_comm {F G : ι → E} :
    IsDualFrame 𝕜 F G ↔ IsDualFrame 𝕜 G F := by
  suffices h : ∀ {A B : ι → E}, IsDualFrame 𝕜 A B → IsDualFrame 𝕜 B A from ⟨h, h⟩
  intro A B hAB x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  have hswap : ⟪y, ∑ i, ⟪B i, x⟫_𝕜 • A i⟫_𝕜 = ⟪∑ i, ⟪A i, y⟫_𝕜 • B i, x⟫_𝕜 := by
    rw [inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
  rw [hswap, hAB y]

/-- Symmetry in dot-notation: if `G` is a dual of `F`, then `F` is a dual of `G`. -/
theorem IsDualFrame.symm {F G : ι → E} (h : IsDualFrame 𝕜 F G) : IsDualFrame 𝕜 G F :=
  isDualFrame_comm.mp h

/-- Dual reconstruction formula `∑ i, ⟪G i, x⟫_𝕜 • F i = x` for a dual pair `(F, G)`. -/
theorem IsDualFrame.dual_reconstruction {F G : ι → E} (h : IsDualFrame 𝕜 F G) (x : E) :
    ∑ i, ⟪G i, x⟫_𝕜 • F i = x :=
  h.symm x

/-- Symmetry of the orthogonality constraint `∀ x, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0`. -/
theorem sum_inner_smul_eq_zero_comm {F U : ι → E} :
    (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0) ↔ (∀ x : E, ∑ i, ⟪U i, x⟫_𝕜 • F i = 0) := by
  suffices h : ∀ {A B : ι → E},
      (∀ x : E, ∑ i, ⟪A i, x⟫_𝕜 • B i = 0) → (∀ x : E, ∑ i, ⟪B i, x⟫_𝕜 • A i = 0) from ⟨h, h⟩
  intro A B hAB x
  refine ext_inner_left 𝕜 fun y ↦ ?_
  have hswap : ⟪y, ∑ i, ⟪B i, x⟫_𝕜 • A i⟫_𝕜 = ⟪∑ i, ⟪A i, y⟫_𝕜 • B i, x⟫_𝕜 := by
    rw [inner_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
  rw [hswap, hAB y, inner_zero_left, inner_zero_right]

section CompleteDuals

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The canonical dual frame `FiniteFrame.canonicalDual 𝕜 F` is a dual frame of `F`. -/
theorem isDualFrame_canonicalDual {F : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F (canonicalDual 𝕜 F) :=
  hF.sum_inner_smul_canonicalDual

/-- For an `A`-tight frame `F`, the canonical dual frame satisfies
`canonicalDual 𝕜 F i = ((A⁻¹ : ℝ) : 𝕜) • F i`. -/
theorem canonicalDual_eq_inv_smul {A : ℝ} {F : ι → E}
    (hF : IsTight 𝕜 A F) (i : ι) :
    canonicalDual 𝕜 F i = ((A⁻¹ : ℝ) : 𝕜) • F i := by
  have hsp : IsStrictlyPositive (frameOp 𝕜 F) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp hF.isFrame
  obtain ⟨hA, hS⟩ := isTight_iff_frameOp_eq_smul_one.mp hF
  have hS' : frameOp 𝕜 F = ((A : ℝ) : 𝕜) • (1 : E →L[𝕜] E) := by
    rw [hS, ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]
  set R : E →L[𝕜] E := (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • (1 : E →L[𝕜] E)
  have hR : R = (frameOp 𝕜 F).invSqrt := by
    refine (ContinuousLinearMap.eq_invSqrt_iff hsp).mpr ⟨?_, ?_⟩
    · rw [ContinuousLinearMap.le_def, sub_zero, ContinuousLinearMap.isPositive_def']
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
      · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, one_apply_eq_self,
          inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg A)) (sq_nonneg ‖x‖)
    · ext x
      simp only [R, hS', ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, smul_smul,
        ← RCLike.ofReal_mul]
      have hmul : (Real.sqrt A)⁻¹ * A * (Real.sqrt A)⁻¹ = 1 := by
        calc (Real.sqrt A)⁻¹ * A * (Real.sqrt A)⁻¹
            = (Real.sqrt A)⁻¹ * (Real.sqrt A * Real.sqrt A) * (Real.sqrt A)⁻¹ := by
                rw [Real.mul_self_sqrt hA.le]
          _ = ((Real.sqrt A)⁻¹ * Real.sqrt A) * (Real.sqrt A * (Real.sqrt A)⁻¹) := by ring
          _ = 1 := by
                have hne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
                rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, mul_one]
      rw [← mul_assoc, hmul, RCLike.ofReal_one, one_smul]
  rw [canonicalDual_apply, ContinuousLinearMap.comp_apply, ← hR]
  simp only [R, smul_apply, one_apply_eq_self, smul_smul, ← RCLike.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hA.le]

/-- For a Parseval frame `F`, the canonical dual frame coincides with `F`. -/
theorem canonicalDual_eq_self {F : ι → E} (hF : IsParseval 𝕜 F) :
    canonicalDual 𝕜 F = F := by
  funext i
  rw [canonicalDual_eq_inv_smul hF.isTight i, inv_one, RCLike.ofReal_one, one_smul]

/-- Characterization of all dual frames of `F` as perturbations `G i = canonicalDual 𝕜 F i + U i`
satisfying `∀ x, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0`. -/
theorem isDualFrame_iff_exists_perturbation {F G : ι → E} (hF : IsFrame 𝕜 F) :
    IsDualFrame 𝕜 F G ↔
      ∃ U : ι → E, (∀ i, G i = canonicalDual 𝕜 F i + U i) ∧
        (∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0) := by
  refine ⟨fun hG ↦ ?_, fun ⟨U, hGU, hU⟩ x ↦ ?_⟩
  · refine ⟨fun i ↦ G i - canonicalDual 𝕜 F i, fun i ↦ (add_sub_cancel _ _).symm, fun x ↦ ?_⟩
    simp only [smul_sub, Finset.sum_sub_distrib, hG x, hF.sum_inner_smul_canonicalDual x, sub_self]
  · simp only [hGU, smul_add, Finset.sum_add_distrib, hF.sum_inner_smul_canonicalDual x, hU x,
      add_zero]

end CompleteDuals

end DualFrames

/-! ### Continuous Analysis, Synthesis, and Erasure Error Operators -/

section ErasureOperators

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- The continuous analysis operator `T_F : E →L[𝕜] EuclideanSpace 𝕜 ι`, `x ↦ (⟪F i, x⟫_𝕜)_i`. -/
def analysisCLM (F : ι → E) : E →L[𝕜] EuclideanSpace 𝕜 ι :=
  (TauCeti.analysisMap 𝕜 F).mkContinuousOfExistsBound
    ⟨Real.sqrt (∑ i, ‖F i‖ ^ 2), fun x ↦ by
      have hsq : ‖TauCeti.analysisMap 𝕜 F x‖ ^ 2 ≤ (∑ i, ‖F i‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [TauCeti.norm_analysisMap_sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖⟪F i, x⟫_𝕜‖ ^ 2 ≤ (‖F i‖ * ‖x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
          _ = ‖F i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
      have hnonneg : 0 ≤ Real.sqrt (∑ i, ‖F i‖ ^ 2) * ‖x‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
      refine (sq_le_sq₀ (norm_nonneg _) hnonneg).mp ?_
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hsq⟩

/-- The underlying linear map of `analysisCLM 𝕜 F` is `TauCeti.analysisMap 𝕜 F`. -/
@[simp]
theorem toLinearMap_analysisCLM (F : ι → E) :
    (analysisCLM 𝕜 F).toLinearMap = TauCeti.analysisMap 𝕜 F := rfl

/-- Component evaluation of `analysisCLM 𝕜 F`. -/
@[simp, grind =]
theorem analysisCLM_apply (F : ι → E) (x : E) (i : ι) :
    analysisCLM 𝕜 F x i = ⟪F i, x⟫_𝕜 :=
  TauCeti.analysisMap_apply F x i

variable (𝕜) in
/-- The continuous synthesis operator `T_G^* : EuclideanSpace 𝕜 ι →L[𝕜] E`, `a ↦ ∑ i, a i • G i`.
-/
def synthesisCLM (G : ι → E) : EuclideanSpace 𝕜 ι →L[𝕜] E :=
  (TauCeti.synthesisMap 𝕜 G).toContinuousLinearMap

/-- The underlying linear map of `synthesisCLM 𝕜 G` is `TauCeti.synthesisMap 𝕜 G`. -/
@[simp]
theorem toLinearMap_synthesisCLM (G : ι → E) :
    (synthesisCLM 𝕜 G).toLinearMap = TauCeti.synthesisMap 𝕜 G := by
  ext a
  simp [synthesisCLM, TauCeti.synthesisMap_apply]

/-- Evaluation of `synthesisCLM 𝕜 G` at `a : EuclideanSpace 𝕜 ι`. -/
@[simp, grind =]
theorem synthesisCLM_apply (G : ι → E) (a : EuclideanSpace 𝕜 ι) :
    synthesisCLM 𝕜 G a = ∑ i, a i • G i :=
  TauCeti.synthesisMap_apply G a

/-- Synthesis and analysis operators are formal adjoints: `⟪T_G^* a, x⟫ = ⟪a, T_G x⟫`. -/
theorem inner_synthesisCLM_left (G : ι → E) (a : EuclideanSpace 𝕜 ι) (x : E) :
    ⟪synthesisCLM 𝕜 G a, x⟫_𝕜 = ⟪a, analysisCLM 𝕜 G x⟫_𝕜 :=
  TauCeti.inner_synthesisMap_left G a x

variable (𝕜) in
/-- Diagonal coordinate projection `D_Λ : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι` supported on
`Λ : Finset ι`. -/
def erasureDiagOp (Λ : Finset ι) : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι :=
  let _ := Classical.decEq ι
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ WithLp.toLp 2 fun i ↦ if i ∈ Λ then a i else 0
      map_add' := fun a b ↦ by
        ext i
        by_cases hi : i ∈ Λ <;> simp [hi]
      map_smul' := fun c a ↦ by
        ext i
        by_cases hi : i ∈ Λ <;> simp [hi] }

/-- Component evaluation of `erasureDiagOp 𝕜 Λ` for `i ∈ Λ`. -/
theorem erasureDiagOp_apply_of_mem {Λ : Finset ι} {i : ι} (hi : i ∈ Λ)
    (a : EuclideanSpace 𝕜 ι) :
    erasureDiagOp 𝕜 Λ a i = a i := by
  classical
  change (if _ then a i else 0) = a i
  exact ite_eq_left_iff.mpr fun hni ↦ absurd hi hni

/-- Component evaluation of `erasureDiagOp 𝕜 Λ` for `i ∉ Λ`. -/
theorem erasureDiagOp_apply_of_notMem {Λ : Finset ι} {i : ι} (hi : i ∉ Λ)
    (a : EuclideanSpace 𝕜 ι) :
    erasureDiagOp 𝕜 Λ a i = 0 := by
  classical
  change (if _ then a i else 0) = 0
  exact ite_eq_right_iff.mpr fun hmi ↦ absurd hmi hi

/-- Component evaluation of `erasureDiagOp 𝕜 Λ` with explicit `DecidableEq ι`. -/
@[simp, grind =]
theorem erasureDiagOp_apply [DecidableEq ι] (Λ : Finset ι) (a : EuclideanSpace 𝕜 ι) (i : ι) :
    erasureDiagOp 𝕜 Λ a i = if i ∈ Λ then a i else 0 := by
  by_cases hi : i ∈ Λ
  · rw [erasureDiagOp_apply_of_mem hi, ite_eq_left_iff.mpr fun hni ↦ absurd hi hni]
  · rw [erasureDiagOp_apply_of_notMem hi, ite_eq_right_iff.mpr fun hmi ↦ absurd hmi hi]

/-- The diagonal erasure projection for the empty index set is `0`. -/
@[simp]
theorem erasureDiagOp_empty : erasureDiagOp 𝕜 (∅ : Finset ι) = 0 := by
  ext a i
  simp [erasureDiagOp_apply_of_notMem]

/-- The diagonal erasure projection for the full index set `Finset.univ` is `1`. -/
@[simp]
theorem erasureDiagOp_univ : erasureDiagOp 𝕜 (Finset.univ : Finset ι) = 1 := by
  ext a i
  simp [erasureDiagOp_apply_of_mem]

/-- `erasureDiagOp 𝕜 Λ` is idempotent (`D_Λ ∘ D_Λ = D_Λ`). -/
@[simp]
theorem erasureDiagOp_comp_self (Λ : Finset ι) :
    erasureDiagOp 𝕜 Λ ∘L erasureDiagOp 𝕜 Λ = erasureDiagOp 𝕜 Λ := by
  ext a i
  by_cases hi : i ∈ Λ
  · simp [erasureDiagOp_apply_of_mem hi]
  · simp [erasureDiagOp_apply_of_notMem hi]

/-- `erasureDiagOp 𝕜 Λ` is self-adjoint on `EuclideanSpace 𝕜 ι`. -/
theorem isSelfAdjoint_erasureDiagOp (Λ : Finset ι) :
    IsSelfAdjoint (erasureDiagOp 𝕜 Λ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro a b
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ Λ
  · simp [erasureDiagOp_apply_of_mem hi]
  · simp [erasureDiagOp_apply_of_notMem hi]

/-- The Hilbert-space adjoint of `erasureDiagOp 𝕜 Λ` is `erasureDiagOp 𝕜 Λ`. -/
@[simp]
theorem adjoint_erasureDiagOp (Λ : Finset ι) :
    (erasureDiagOp 𝕜 Λ).adjoint = erasureDiagOp 𝕜 Λ :=
  (isSelfAdjoint_erasureDiagOp Λ).adjoint_eq

variable (𝕜) in
/-- The erasure error operator `E_Λ = T_G^* D_Λ T_F : E →L[𝕜] E` associated to families
`F, G : ι → E` and an erased index set `Λ : Finset ι`. -/
def erasureErrorOp (F G : ι → E) (Λ : Finset ι) : E →L[𝕜] E :=
  synthesisCLM 𝕜 G ∘L erasureDiagOp 𝕜 Λ ∘L analysisCLM 𝕜 F

variable (𝕜) in
/-- Definitional equation for `erasureErrorOp`. -/
theorem erasureErrorOp_def (F G : ι → E) (Λ : Finset ι) :
    erasureErrorOp 𝕜 F G Λ = synthesisCLM 𝕜 G ∘L erasureDiagOp 𝕜 Λ ∘L analysisCLM 𝕜 F := rfl

/-- Evaluation of `erasureErrorOp 𝕜 F G Λ` at `x : E`:
`E_Λ x = ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i`. -/
@[simp, grind =]
theorem erasureErrorOp_apply (F G : ι → E) (Λ : Finset ι) (x : E) :
    erasureErrorOp 𝕜 F G Λ x = ∑ i ∈ Λ, ⟪F i, x⟫_𝕜 • G i := by
  simp only [erasureErrorOp_def, ContinuousLinearMap.comp_apply, synthesisCLM_apply]
  rw [← Finset.sum_subset (Finset.subset_univ Λ)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [erasureDiagOp_apply_of_mem hi, analysisCLM_apply]
  · intro i _ hi
    rw [erasureDiagOp_apply_of_notMem hi, zero_smul]

/-- The erasure error operator for the empty erasure set is `0`. -/
@[simp]
theorem erasureErrorOp_empty (F G : ι → E) :
    erasureErrorOp 𝕜 F G ∅ = 0 := by
  ext x
  simp

/-- For a dual frame pair `(F, G)`, erasing all indices yields the identity operator `1`. -/
theorem IsDualFrame.erasureErrorOp_univ {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    erasureErrorOp 𝕜 F G Finset.univ = 1 := by
  ext x
  simp [h x]

/-- For a single erased index `{i}`, `erasureErrorOp 𝕜 F G {i}` equals the rank-one operator
`InnerProductSpace.rankOne 𝕜 (G i) (F i)`. -/
theorem erasureErrorOp_singleton_eq_rankOne (F G : ι → E) (i : ι) :
    erasureErrorOp 𝕜 F G {i} = InnerProductSpace.rankOne 𝕜 (G i) (F i) := by
  ext x
  simp [InnerProductSpace.rankOne_apply]

section CompleteAdjoints

variable [CompleteSpace E]

/-- On a complete Hilbert space, `(analysisCLM 𝕜 F).adjoint = synthesisCLM 𝕜 F`. -/
@[simp]
theorem adjoint_analysisCLM (F : ι → E) :
    (analysisCLM 𝕜 F).adjoint = synthesisCLM 𝕜 F := by
  ext a
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_synthesisCLM_left]

/-- On a complete Hilbert space, `(synthesisCLM 𝕜 G).adjoint = analysisCLM 𝕜 G`. -/
@[simp]
theorem adjoint_synthesisCLM (G : ι → E) :
    (synthesisCLM 𝕜 G).adjoint = analysisCLM 𝕜 G := by
  rw [← adjoint_analysisCLM, ContinuousLinearMap.adjoint_adjoint]

/-- On a complete Hilbert space, `(erasureErrorOp 𝕜 F G Λ).adjoint = erasureErrorOp 𝕜 G F Λ`. -/
@[simp]
theorem adjoint_erasureErrorOp (F G : ι → E) (Λ : Finset ι) :
    (erasureErrorOp 𝕜 F G Λ).adjoint = erasureErrorOp 𝕜 G F Λ := by
  simp only [erasureErrorOp_def, ContinuousLinearMap.adjoint_comp, adjoint_synthesisCLM,
    adjoint_erasureDiagOp, adjoint_analysisCLM, ContinuousLinearMap.comp_assoc]

end CompleteAdjoints

end ErasureOperators

/-! ### Finite-Dimensional Trace Identities -/

section TraceIdentities

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- Trace of the full-index operator `erasureErrorOp 𝕜 A B Finset.univ`:
`tr (x ↦ ∑ i, ⟪A i, x⟫_𝕜 • B i) = ∑ i, ⟪A i, B i⟫_𝕜`. -/
theorem trace_erasureErrorOp_univ (A B : ι → E) :
    LinearMap.trace 𝕜 E (erasureErrorOp 𝕜 A B Finset.univ).toLinearMap =
      ∑ i, ⟪A i, B i⟫_𝕜 := by
  let b : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, erasureErrorOp_apply, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : ∑ j : Fin (finrank 𝕜 E), ⟪b j, B i⟫_𝕜 • b j = B i := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr (B i)
  calc ∑ j : Fin (finrank 𝕜 E), ⟪b j, ⟪A i, b j⟫_𝕜 • B i⟫_𝕜
      = ∑ j : Fin (finrank 𝕜 E), ⟪A i, ⟪b j, B i⟫_𝕜 • b j⟫_𝕜 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right, inner_smul_right, mul_comm]
    _ = ⟪A i, ∑ j : Fin (finrank 𝕜 E), ⟪b j, B i⟫_𝕜 • b j⟫_𝕜 := (inner_sum _ _ _).symm
    _ = ⟪A i, B i⟫_𝕜 := by rw [hrepr]

/-- Trace identity for any dual pair `(F, G)` in a finite-dimensional Hilbert space:
`∑ i, ⟪G i, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜)`. -/
theorem IsDualFrame.sum_inner_eq_finrank {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    ∑ i, ⟪G i, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜) := by
  rw [← trace_erasureErrorOp_univ G F, h.symm.erasureErrorOp_univ]
  simp

/-- Conjugate trace identity `∑ i, ⟪F i, G i⟫_𝕜 = (finrank 𝕜 E : 𝕜)` for a dual pair `(F, G)`. -/
theorem IsDualFrame.sum_inner_eq_finrank' {F G : ι → E} (h : IsDualFrame 𝕜 F G) :
    ∑ i, ⟪F i, G i⟫_𝕜 = (finrank 𝕜 E : 𝕜) :=
  h.symm.sum_inner_eq_finrank

/-- If `∀ x, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0`, then `∑ i, ⟪U i, F i⟫_𝕜 = 0` and
`∑ i, ⟪F i, U i⟫_𝕜 = 0`. -/
theorem sum_inner_perturbation_eq_zero {F U : ι → E}
    (hU : ∀ x : E, ∑ i, ⟪F i, x⟫_𝕜 • U i = 0) :
    ∑ i, ⟪U i, F i⟫_𝕜 = 0 ∧ ∑ i, ⟪F i, U i⟫_𝕜 = 0 := by
  have hopFU : erasureErrorOp 𝕜 F U Finset.univ = 0 := by
    ext x
    rw [erasureErrorOp_apply, zero_apply]
    exact hU x
  have hopUF : erasureErrorOp 𝕜 U F Finset.univ = 0 := by
    ext x
    rw [erasureErrorOp_apply, zero_apply]
    exact sum_inner_smul_eq_zero_comm.mp hU x
  have hopUF_lin : (erasureErrorOp 𝕜 U F Finset.univ).toLinearMap = 0 := by
    rw [hopUF]; rfl
  have hopFU_lin : (erasureErrorOp 𝕜 F U Finset.univ).toLinearMap = 0 := by
    rw [hopFU]; rfl
  refine ⟨?_, ?_⟩
  · rw [← trace_erasureErrorOp_univ U F, hopUF_lin, map_zero]
  · rw [← trace_erasureErrorOp_univ F U, hopFU_lin, map_zero]

end TraceIdentities

/-! ### Minimal $\ell^2$-Norm Coefficient Identity (Proposition 2.5) -/

section CanonicalDualMinimality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [Fintype ι]

/-- **Proposition 2.5**: For any representation `x = ∑ i, c i • F i` of `x`
in terms of a frame `F`,
`∑ i, ‖c i‖ ^ 2 = ∑ i, ‖⟪canonicalDual 𝕜 F i, x⟫_𝕜‖ ^ 2 +`
`∑ i, ‖c i - ⟪canonicalDual 𝕜 F i, x⟫_𝕜‖ ^ 2`. -/
theorem sum_norm_sq_eq_canonicalDual_add {F : ι → E} (hF : IsFrame 𝕜 F)
    {c : ι → 𝕜} {x : E} (hx : x = ∑ i, c i • F i) :
    ∑ i, ‖c i‖ ^ 2 =
      ∑ i, ‖⟪canonicalDual 𝕜 F i, x⟫_𝕜‖ ^ 2 +
        ∑ i, ‖c i - ⟪canonicalDual 𝕜 F i, x⟫_𝕜‖ ^ 2 := by
  let d : ι → 𝕜 := fun i ↦ ⟪canonicalDual 𝕜 F i, x⟫_𝕜
  let Sinv : E →L[𝕜] E := (frameOp 𝕜 F).invSqrt ∘L (frameOp 𝕜 F).invSqrt
  have hSinv_adj : Sinv.adjoint = Sinv := by
    simp [Sinv, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
  have horth : ∑ i, ⟪d i, c i - d i⟫_𝕜 = 0 := by
    have hterm : ∀ i : ι, ⟪d i, c i - d i⟫_𝕜 = ⟪Sinv x, (c i - d i) • F i⟫_𝕜 := fun i ↦ by
      have hd : starRingEnd 𝕜 (d i) = ⟪Sinv x, F i⟫_𝕜 := by
        have hd' : d i = ⟪F i, Sinv x⟫_𝕜 := by
          calc d i = ⟪Sinv (F i), x⟫_𝕜 := rfl
            _ = ⟪F i, Sinv.adjoint x⟫_𝕜 :=
                  (ContinuousLinearMap.adjoint_inner_right Sinv (F i) x).symm
            _ = ⟪F i, Sinv x⟫_𝕜 := by rw [hSinv_adj]
        rw [hd', inner_conj_symm]
      rw [RCLike.inner_apply, hd, inner_smul_right, mul_comm]
    simp_rw [hterm]
    rw [← inner_sum]
    have hdiff : ∑ i, (c i - d i) • F i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hx, d,
        hF.sum_canonicalDual_inner_smul x, sub_self]
    rw [hdiff, inner_zero_right]
  have hpyth : ∀ i : ι,
      ‖c i‖ ^ 2 = ‖d i‖ ^ 2 + 2 * RCLike.re ⟪d i, c i - d i⟫_𝕜 + ‖c i - d i‖ ^ 2 :=
    fun i ↦ by
      have hsplit : c i = d i + (c i - d i) := (add_sub_cancel _ _).symm
      conv_lhs => rw [hsplit]
      exact norm_add_sq _ _
  calc ∑ i, ‖c i‖ ^ 2
      = ∑ i, (‖d i‖ ^ 2 + 2 * RCLike.re ⟪d i, c i - d i⟫_𝕜 + ‖c i - d i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ hpyth i
    _ = (∑ i, ‖d i‖ ^ 2) + 2 * RCLike.re (∑ i, ⟪d i, c i - d i⟫_𝕜) + ∑ i, ‖c i - d i‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, map_sum]
    _ = ∑ i, ‖d i‖ ^ 2 + ∑ i, ‖c i - d i‖ ^ 2 := by
          rw [horth, map_zero, mul_zero, add_zero]

/-- Corollary of Proposition 2.5: the canonical dual coefficients minimize the `ℓ²` norm among all
representations `x = ∑ i, c i • F i`. -/
theorem sum_canonicalDual_inner_norm_sq_le {F : ι → E} (hF : IsFrame 𝕜 F)
    {c : ι → 𝕜} {x : E} (hx : x = ∑ i, c i • F i) :
    ∑ i, ‖⟪canonicalDual 𝕜 F i, x⟫_𝕜‖ ^ 2 ≤ ∑ i, ‖c i‖ ^ 2 := by
  rw [sum_norm_sq_eq_canonicalDual_add hF hx]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end CanonicalDualMinimality

/-! ### 1-Uniform and 2-Uniform Dual Frames (Definitions 2.1, 2.3, Remark 2.2, Proposition 2.6) -/

section UniformDuals

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- **Definition 2.1**: A dual frame `G : ι → E` of `F : ι → E` is `1`-uniform over `𝕜` if all
diagonal inner products `⟪G i, F i⟫_𝕜` are equal. -/
def IsOneUniformDual (F G : ι → E) : Prop :=
  IsDualFrame 𝕜 F G ∧ ∃ c : 𝕜, ∀ i, ⟪G i, F i⟫_𝕜 = c

variable (𝕜) in
/-- Definitional equation for `IsOneUniformDual`. -/
theorem isOneUniformDual_def (F G : ι → E) :
    IsOneUniformDual 𝕜 F G = (IsDualFrame 𝕜 F G ∧ ∃ c : 𝕜, ∀ i, ⟪G i, F i⟫_𝕜 = c) := rfl

/-- Characterization of `IsOneUniformDual`. -/
@[simp, grind =]
theorem isOneUniformDual_iff {F G : ι → E} :
    IsOneUniformDual 𝕜 F G ↔ IsDualFrame 𝕜 F G ∧ ∃ c : 𝕜, ∀ i, ⟪G i, F i⟫_𝕜 = c := Iff.rfl

/-- A `1`-uniform dual frame is a dual frame. -/
theorem IsOneUniformDual.isDualFrame {F G : ι → E} (h : IsOneUniformDual 𝕜 F G) :
    IsDualFrame 𝕜 F G := h.1

variable (𝕜) in
/-- **Definition 2.3**: A `1`-uniform dual frame `G : ι → E` of `F : ι → E` is `2`-uniform over `𝕜`
if there exists `c' : 𝕜` such that `⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c'` for all `i ≠ j`. -/
def IsTwoUniformDual (F G : ι → E) : Prop :=
  IsOneUniformDual 𝕜 F G ∧ ∃ c' : 𝕜, ∀ i j, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c'

variable (𝕜) in
/-- Definitional equation for `IsTwoUniformDual`. -/
theorem isTwoUniformDual_def (F G : ι → E) :
    IsTwoUniformDual 𝕜 F G =
      (IsOneUniformDual 𝕜 F G ∧ ∃ c' : 𝕜, ∀ i j, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c') := rfl

/-- Characterization of `IsTwoUniformDual`. -/
@[simp, grind =]
theorem isTwoUniformDual_iff {F G : ι → E} :
    IsTwoUniformDual 𝕜 F G ↔
      IsOneUniformDual 𝕜 F G ∧ ∃ c' : 𝕜, ∀ i j, i ≠ j → ⟪G j, F i⟫_𝕜 * ⟪G i, F j⟫_𝕜 = c' := Iff.rfl

/-- A `2`-uniform dual frame is a `1`-uniform dual frame. -/
theorem IsTwoUniformDual.isOneUniformDual {F G : ι → E} (h : IsTwoUniformDual 𝕜 F G) :
    IsOneUniformDual 𝕜 F G := h.1

/-- For an equal-norm tight frame `F`, its canonical dual is a `1`-uniform dual of `F`. -/
theorem isOneUniformDual_canonicalDual [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {A : ℝ} {F : ι → E}
    (hF : IsTight 𝕜 A F) (heq : IsEqualNorm F) :
    IsOneUniformDual 𝕜 F (canonicalDual 𝕜 F) := by
  refine ⟨isDualFrame_canonicalDual hF.isFrame, ?_⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i ↦ IsEmpty.elim ‹IsEmpty ι› i⟩
  · refine ⟨((A⁻¹ * ‖F i₀‖ ^ 2 : ℝ) : 𝕜), fun i ↦ ?_⟩
    rw [canonicalDual_eq_inv_smul hF i, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, heq.norm_eq i i₀]

section FiniteDimensionalUniform

variable [FiniteDimensional 𝕜 E] [Nonempty ι]

/-- **Remark 2.2**: If `G` is a `1`-uniform dual of `F`, then every
diagonal inner product equals `(finrank 𝕜 E : 𝕜) / (Fintype.card ι : 𝕜)`. -/
theorem IsOneUniformDual.inner_eq_finrank_div_card {F G : ι → E}
    (h : IsOneUniformDual 𝕜 F G) (i : ι) :
    ⟪G i, F i⟫_𝕜 = (finrank 𝕜 E : 𝕜) / (Fintype.card ι : 𝕜) := by
  obtain ⟨hdual, c, hc⟩ := h
  have htr : (Fintype.card ι : 𝕜) * c = (finrank 𝕜 E : 𝕜) := by
    calc (Fintype.card ι : 𝕜) * c
        = ∑ _ : ι, c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ j : ι, ⟪G j, F j⟫_𝕜 := Finset.sum_congr rfl fun j _ ↦ (hc j).symm
      _ = (finrank 𝕜 E : 𝕜) := hdual.sum_inner_eq_finrank
  have hcard : (Fintype.card ι : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hc i, eq_div_iff hcard, mul_comm, htr]

/-- **Proposition 2.6**: For any frame `F` and `1`-uniform dual `G` of `F`,
`(finrank 𝕜 E : ℝ) - (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ)` is bounded above by
`∑ i, ∑ j ∈ Finset.univ.erase i, ‖⟪G j, F i⟫_𝕜‖ ^ 2`. -/
theorem IsOneUniformDual.finrank_sub_sq_div_card_le_sum_offDiag
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] [DecidableEq ι]
    {F G : ι → E} (hF : IsFrame 𝕜 F) (hG : IsOneUniformDual 𝕜 F G) :
    (finrank 𝕜 E : ℝ) - (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ‖⟪G j, F i⟫_𝕜‖ ^ 2 := by
  let Sinv : E →L[𝕜] E := (frameOp 𝕜 F).invSqrt ∘L (frameOp 𝕜 F).invSqrt
  have hSinv_adj : Sinv.adjoint = Sinv := by
    simp [Sinv, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_invSqrt]
  have hrow : ∀ i : ι,
      ∑ j, ‖⟪canonicalDual 𝕜 F j, F i⟫_𝕜‖ ^ 2 ≤ ∑ j, ‖⟪G j, F i⟫_𝕜‖ ^ 2 := fun i ↦
    sum_canonicalDual_inner_norm_sq_le hF (hG.isDualFrame.dual_reconstruction (F i)).symm
  have htot :
      ∑ i, ∑ j, ‖⟪canonicalDual 𝕜 F j, F i⟫_𝕜‖ ^ 2 ≤ ∑ i, ∑ j, ‖⟪G j, F i⟫_𝕜‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hrow i
  have hlhs_complex :
      (∑ i, ∑ j, (‖⟪canonicalDual 𝕜 F j, F i⟫_𝕜‖ ^ 2 : 𝕜)) = (finrank 𝕜 E : 𝕜) := by
    have hinner_eq : ∀ i j : ι,
        (‖⟪canonicalDual 𝕜 F j, F i⟫_𝕜‖ ^ 2 : 𝕜) =
          ⟪canonicalDual 𝕜 F i, ⟪canonicalDual 𝕜 F j, F i⟫_𝕜 • F j⟫_𝕜 := fun i j ↦ by
      have hconj : starRingEnd 𝕜 ⟪canonicalDual 𝕜 F j, F i⟫_𝕜 = ⟪canonicalDual 𝕜 F i, F j⟫_𝕜 := by
        have hd' : ⟪canonicalDual 𝕜 F j, F i⟫_𝕜 = ⟪F j, canonicalDual 𝕜 F i⟫_𝕜 := by
          calc ⟪canonicalDual 𝕜 F j, F i⟫_𝕜
              = ⟪Sinv (F j), F i⟫_𝕜 := rfl
            _ = ⟪F j, Sinv.adjoint (F i)⟫_𝕜 :=
                  (ContinuousLinearMap.adjoint_inner_right Sinv (F j) (F i)).symm
            _ = ⟪F j, canonicalDual 𝕜 F i⟫_𝕜 := by rw [hSinv_adj]; rfl
        rw [hd', inner_conj_symm]
      rw [← RCLike.conj_mul, hconj, inner_smul_right, mul_comm]
    simp_rw [hinner_eq, ← inner_sum, hF.sum_canonicalDual_inner_smul]
    exact (isDualFrame_canonicalDual hF).sum_inner_eq_finrank
  have hlhs : ∑ i, ∑ j, ‖⟪canonicalDual 𝕜 F j, F i⟫_𝕜‖ ^ 2 = (finrank 𝕜 E : ℝ) := by
    have hre := congrArg RCLike.re hlhs_complex
    simpa [map_sum] using hre
  have hdiag : ∀ i : ι,
      ‖⟪G i, F i⟫_𝕜‖ ^ 2 = ((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ)) ^ 2 := fun i ↦ by
    have hval : ⟪G i, F i⟫_𝕜 = (((finrank 𝕜 E : ℝ) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) := by
      rw [hG.inner_eq_finrank_div_card i, RCLike.ofReal_div, RCLike.ofReal_natCast,
        RCLike.ofReal_natCast]
    rw [hval, RCLike.norm_ofReal, sq_abs]
  have hrhs_split :
      ∑ i, ∑ j, ‖⟪G j, F i⟫_𝕜‖ ^ 2 =
        (finrank 𝕜 E : ℝ) ^ 2 / (Fintype.card ι : ℝ) +
          ∑ i, ∑ j ∈ Finset.univ.erase i, ‖⟪G j, F i⟫_𝕜‖ ^ 2 := by
    have hsplit_i : ∀ i : ι,
        ∑ j, ‖⟪G j, F i⟫_𝕜‖ ^ 2 =
          ‖⟪G i, F i⟫_𝕜‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖⟪G j, F i⟫_𝕜‖ ^ 2 := fun i ↦
      (Finset.add_sum_erase Finset.univ (fun j ↦ ‖⟪G j, F i⟫_𝕜‖ ^ 2) (Finset.mem_univ i)).symm
    simp_rw [hsplit_i, Finset.sum_add_distrib, hdiag]
    congr 1
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  linarith

end FiniteDimensionalUniform

end UniformDuals

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The Mercedes--Benz equal-norm Parseval frame in `EuclideanSpace ℝ (Fin 2)` is a `1`-uniform
dual of itself. -/
theorem isOneUniformDual_mercedesBenzParsevalFrameFinTwo :
    IsOneUniformDual ℝ mercedesBenzParsevalFrameFinTwo mercedesBenzParsevalFrameFinTwo := by
  have h := isEqualNormParseval_mercedesBenzParsevalFrameFinTwo
  simpa only [canonicalDual_eq_self h.isParseval] using
    isOneUniformDual_canonicalDual h.isParseval.isTight h.isEqualNorm

/-- Separation witness: `splitParsevalFrameFinTwo` is a dual frame of itself yet is not a
`1`-uniform dual. -/
theorem not_isOneUniformDual_splitParsevalFrameFinTwo :
    ¬ IsOneUniformDual ℝ splitParsevalFrameFinTwo splitParsevalFrameFinTwo := by
  intro h
  refine not_isEqualNorm_splitParsevalFrameFinTwo (isEqualNorm_iff_norm_sq.mpr fun i j ↦ ?_)
  have hi := h.inner_eq_finrank_div_card i
  have hj := h.inner_eq_finrank_div_card j
  rw [inner_self_eq_norm_sq_to_K] at hi hj
  exact_mod_cast hi.trans hj.symm

end Witnesses

end Papers.arxiv_2508_07158
