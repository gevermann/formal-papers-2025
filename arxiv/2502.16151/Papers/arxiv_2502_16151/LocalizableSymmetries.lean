module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.AdjointBundleForms
public import Mathlib.Algebra.Lie.Quotient
public import TauCeti.Geometry.Lie.Exponential.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Lie.Adjoint.Exponential.Basic

/-!
# Infinitesimal Localizable Symmetries, Lie Quotient, and `𝒢^∞_0`

Formalization of the first half of Section 4.3 (`SciPostversion2__1_.tex:513-544`) of Borsboom
and Posthuma (`arXiv:2502.16151v4`):

* Infinitesimal localizable symmetries (`IsLocalizable`, `localizableLieIdeal`) and equivalence
  with boundary-vanishing parameters (`localizableLieIdeal_eq_boundaryZeroLieIdeal`).
* Lie algebra quotients `boundaryConstantQuotientLieEquiv` (`Lie(𝒢^I) / 𝔊_∞ ≃ₗ⁅ℝ⁆ 𝔤`) and
  `boundaryConstantQuotientLocalizableEquiv` (`Lie(𝒢^I) / 𝔊 ≃ₗ⁅ℝ⁆ 𝔤`).
* Core group quotient `boundaryConstantModTrivialEquiv` (`𝒢^I / 𝒢^∞ ≃* G`).
* Exponentially generated subgroup `expGeneratedSubgroup IG G` (`𝒢^∞_0`) and its normality inside
  `boundaryConstantGaugeSubgroup IG G`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2502_16151

open scoped Papers.arxiv_2502_16151

/-! ### Infinitesimal Localizable Symmetries (`SciPostversion2__1_.tex:515-534`) -/

section LocalizableSymmetries

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]

/-- Definition of an **infinitesimal localizable symmetry** (`SciPostversion2__1_.tex:515-522`):
`ξ ∈ CompactLieGaugeAlg IG G` vanishes on `∂D³`, and for all open `U, V ⊂ CompactSpace3` with
disjoint closures there exists `ξ' ∈ Lie(𝒢^I)` agreeing with `ξ` on `U` and vanishing on `V`. -/
def IsLocalizable (ξ : CompactLieGaugeAlg IG G) : Prop :=
  (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ξ x = 0) ∧
    ∀ U V : Set CompactSpace3, IsOpen U → IsOpen V → Disjoint (closure U) (closure V) →
      ∃ ξ' ∈ boundaryConstantLieSubalgebra IG G,
        (∀ x ∈ U, ξ' x = ξ x) ∧ (∀ x ∈ V, ξ' x = 0)

theorem isLocalizable_def (ξ : CompactLieGaugeAlg IG G) :
    IsLocalizable ξ ↔
      (∀ x : CompactSpace3, ‖(x : Space3)‖ = 1 → ξ x = 0) ∧
        ∀ U V : Set CompactSpace3, IsOpen U → IsOpen V → Disjoint (closure U) (closure V) →
          ∃ ξ' ∈ boundaryConstantLieSubalgebra IG G,
            (∀ x ∈ U, ξ' x = ξ x) ∧ (∀ x ∈ V, ξ' x = 0) :=
  Iff.rfl

/-- In Yang-Mills theory on `D³`, localizability coincides with vanishing on `∂D³ = S²`
(`SciPostversion2__1_.tex:527-534`). -/
theorem isLocalizable_iff_mem_boundaryZeroLieIdeal (ξ : CompactLieGaugeAlg IG G) :
    IsLocalizable ξ ↔ ξ ∈ boundaryZeroLieIdeal IG G := by
  refine ⟨fun ⟨hz, _⟩ ↦ (mem_boundaryZeroLieIdeal_iff IG G ξ).mpr hz, fun hmem ↦ ?_⟩
  have hzero := (mem_boundaryZeroLieIdeal_iff IG G ξ).mp hmem
  refine ⟨hzero, fun U V _ _ hd ↦ ?_⟩
  have : CompactSpace CompactSpace3 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : IsManifold (𝓡∂ 3) ∞ CompactSpace3 := IsManifold.of_le (n := (⊤ : ℕ∞ω)) (by simp)
  obtain ⟨f, hfV, hfU, _⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 3) (n := ⊤)
    isClosed_closure isClosed_closure hd.symm
  let ξ' : CompactLieGaugeAlg IG G :=
    ⟨⟨fun x ↦ f x • ξ x, (f.contMDiff.of_le le_rfl).smul ξ.contMDiff⟩⟩
  refine ⟨ξ', (mem_boundaryConstantLieSubalgebra_iff IG G ξ').mpr fun x hx ↦ ?_,
    fun x hxU ↦ ?_, fun x hxV ↦ ?_⟩
  · change f x • ξ x = f northPole3 • ξ northPole3
    rw [hzero x hx, hzero northPole3 northPole3_norm, smul_zero, smul_zero]
  · change f x • ξ x = ξ x; rw [hfU (subset_closure hxU), Pi.one_apply, one_smul]
  · change f x • ξ x = 0; rw [hfV (subset_closure hxV), Pi.zero_apply, zero_smul]

variable (IG G) in
/-- The Lie ideal `𝔊 ⊂ C^∞(D³, 𝔤)` of infinitesimal localizable symmetries
(`SciPostversion2__1_.tex:513`). -/
def localizableLieIdeal : LieIdeal ℝ (CompactLieGaugeAlg IG G) where
  carrier := {ξ | IsLocalizable ξ}
  zero_mem' := (isLocalizable_iff_mem_boundaryZeroLieIdeal 0).mpr (zero_mem _)
  add_mem' hξ hη := (isLocalizable_iff_mem_boundaryZeroLieIdeal _).mpr
    (add_mem ((isLocalizable_iff_mem_boundaryZeroLieIdeal _).mp hξ)
      ((isLocalizable_iff_mem_boundaryZeroLieIdeal _).mp hη))
  smul_mem' c _ hξ := (isLocalizable_iff_mem_boundaryZeroLieIdeal _).mpr
    (Submodule.smul_mem _ c ((isLocalizable_iff_mem_boundaryZeroLieIdeal _).mp hξ))
  lie_mem hξ := (isLocalizable_iff_mem_boundaryZeroLieIdeal _).mpr
    (LieSubmodule.lie_mem _ ((isLocalizable_iff_mem_boundaryZeroLieIdeal _).mp hξ))

@[simp]
theorem mem_localizableLieIdeal_iff (ξ : CompactLieGaugeAlg IG G) :
    ξ ∈ localizableLieIdeal IG G ↔ IsLocalizable ξ :=
  Iff.rfl

/-- `SciPostversion2__1_.tex:527-534`: the Lie ideal of infinitesimal localizable symmetries
equals `𝔊_∞`. -/
theorem localizableLieIdeal_eq_boundaryZeroLieIdeal :
    localizableLieIdeal IG G = boundaryZeroLieIdeal IG G := by
  ext ξ; rw [mem_localizableLieIdeal_iff, isLocalizable_iff_mem_boundaryZeroLieIdeal]

end LocalizableSymmetries

/-! ### Lie Algebra Quotient (`SciPostversion2__1_.tex:513, 531`) -/

section LieQuotient

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]

/-- Boundary evaluation `ξ ↦ ξ(northPole3)` from `Lie(𝒢^I)` to `𝔤 = AdjointLieFiber IG G`. -/
def boundaryEvalLie : boundaryConstantLieSubalgebra IG G →ₗ⁅ℝ⁆ AdjointLieFiber IG G where
  toFun ξ := ξ.1 northPole3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem boundaryEvalLie_def (ξ : boundaryConstantLieSubalgebra IG G) :
    boundaryEvalLie IG G ξ = ξ.1 northPole3 := (rfl)

@[simp]
theorem boundaryEvalLie_apply (ξ : boundaryConstantLieSubalgebra IG G) :
    boundaryEvalLie IG G ξ = ξ.1 northPole3 := (rfl)

theorem boundaryEvalLie_surjective :
    Function.Surjective (boundaryEvalLie IG G) := fun v ↦
  let ξ₀ : CompactLieGaugeAlg IG G := ⟨⟨fun _ ↦ v, contMDiff_const⟩⟩
  ⟨⟨ξ₀, (mem_boundaryConstantLieSubalgebra_iff IG G ξ₀).mpr fun _ _ ↦ rfl⟩, rfl⟩

theorem boundaryEvalLie_ker :
    (boundaryEvalLie IG G).ker =
      (boundaryZeroLieIdeal IG G).comap (boundaryConstantLieSubalgebra IG G).incl := by
  ext ⟨ξ, hξ⟩
  simp only [LieHom.mem_ker, boundaryEvalLie_apply, LieIdeal.mem_comap,
    LieSubalgebra.coe_incl, mem_boundaryZeroLieIdeal_iff]
  exact ⟨fun h0 x hx ↦ ((mem_boundaryConstantLieSubalgebra_iff IG G ξ).mp hξ x hx).trans h0,
    fun h0 ↦ h0 northPole3 northPole3_norm⟩

/-- Lie algebra isomorphism `Lie(𝒢^I) / 𝔊_∞ ≃ₗ⁅ℝ⁆ 𝔤` (`SciPostversion2__1_.tex:513, 531`). -/
def boundaryConstantQuotientLieEquiv :
    (boundaryConstantLieSubalgebra IG G ⧸
      (boundaryZeroLieIdeal IG G).comap (boundaryConstantLieSubalgebra IG G).incl) ≃ₗ⁅ℝ⁆
      AdjointLieFiber IG G :=
  { (Submodule.quotEquivOfEq _ _ (congrArg LieSubmodule.toSubmodule
      (boundaryEvalLie_ker IG G).symm)).trans
      ((boundaryEvalLie IG G).quotKerEquivRange.toLinearEquiv.trans
        ((LinearEquiv.ofEq _ _ (by
          rw [LieHom.range_toSubmodule,
            LinearMap.range_eq_top.mpr (boundaryEvalLie_surjective IG G)])).trans
          Submodule.topEquiv)) with
    map_lie' := fun {x y} ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H x => induction y using Submodule.Quotient.induction_on with
        | H y => exact LieHom.map_lie (boundaryEvalLie IG G) x y }

/-- Lie algebra isomorphism `Lie(𝒢^I) / 𝔊 ≃ₗ⁅ℝ⁆ 𝔤` modulo localizable symmetries. -/
def boundaryConstantQuotientLocalizableEquiv :
    (boundaryConstantLieSubalgebra IG G ⧸
      (localizableLieIdeal IG G).comap (boundaryConstantLieSubalgebra IG G).incl) ≃ₗ⁅ℝ⁆
      AdjointLieFiber IG G :=
  { (Submodule.quotEquivOfEq _
      ((boundaryZeroLieIdeal IG G).comap (boundaryConstantLieSubalgebra IG G).incl).toSubmodule
      (by rw [localizableLieIdeal_eq_boundaryZeroLieIdeal])).trans
      (boundaryConstantQuotientLieEquiv IG G).toLinearEquiv with
    map_lie' := fun {x y} ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H x => induction y using Submodule.Quotient.induction_on with
        | H y =>
          simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply,
            LieEquiv.coe_toLinearEquiv, Submodule.quotEquivOfEq_mk]
          exact LieHom.map_lie (boundaryConstantQuotientLieEquiv IG G).toLieHom
            (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y) }

end LieQuotient

/-! ### Core Gauge Group Quotient and `𝒢^∞_0` (`SciPostversion2__1_.tex:525, 538-544`) -/

section CoreGroupQuotients

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G]

theorem boundaryGaugeValue_surjective :
    Function.Surjective (boundaryGaugeValue IG G) := fun c ↦
  let g₀ : CompactGaugeGroup IG G := ⟨fun _ ↦ c, contMDiff_const⟩
  ⟨⟨g₀, (mem_boundaryConstantGaugeSubgroup_iff IG G g₀).mpr fun _ _ ↦ rfl⟩,
    boundaryGaugeValue_def IG G _⟩

theorem boundaryGaugeValue_ker :
    (boundaryGaugeValue IG G).ker =
      (boundaryTrivialGaugeSubgroup IG G).comap (boundaryConstantGaugeSubgroup IG G).subtype := by
  ext ⟨g, hg⟩
  simp only [MonoidHom.mem_ker, boundaryGaugeValue_def, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_boundaryTrivialGaugeSubgroup_iff]
  exact ⟨fun h0 x hx ↦ ((mem_boundaryConstantGaugeSubgroup_iff IG G g).mp hg x hx).trans h0,
    fun h0 ↦ h0 northPole3 northPole3_norm⟩

instance instNormalBoundaryTrivialComap :
    ((boundaryTrivialGaugeSubgroup IG G).comap
      (boundaryConstantGaugeSubgroup IG G).subtype).Normal := by
  rw [← boundaryGaugeValue_ker IG G]
  exact (boundaryGaugeValue IG G).normal_ker

/-- Group isomorphism `𝒢^I / 𝒢^∞ ≃* G` (`SciPostversion2__1_.tex:496, 538-544`). -/
def boundaryConstantModTrivialEquiv :
    (boundaryConstantGaugeSubgroup IG G ⧸
      (boundaryTrivialGaugeSubgroup IG G).comap
        (boundaryConstantGaugeSubgroup IG G).subtype) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (boundaryGaugeValue_ker IG G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (boundaryGaugeValue IG G)
      (boundaryGaugeValue_surjective IG G))

end CoreGroupQuotients

section ExpGroup

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  [LieGroup IG ∞ G] [CompleteSpace EG] [FiniteDimensional ℝ EG]

/-- Pointwise exponential map from `C^∞(D³, 𝔤)` to `C^∞(D³, G)`. -/
def expGaugeMap (ξ : CompactLieGaugeAlg IG G) : CompactGaugeGroup IG G :=
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  ⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (ξ x).val,
    (contMDiff_mulInvariantExp (I := IG) (G := G)).comp
      (((AdjointLieFiber.toModelEquiv IG G).toContinuousLinearEquiv.contDiff.contMDiff.comp
        ξ.contMDiff).congr fun x ↦ (AdjointLieFiber.toModelEquiv_apply (ξ x)).symm)⟩

theorem expGaugeMap_def (ξ : CompactLieGaugeAlg IG G) :
    expGaugeMap IG G ξ =
      (let _ : T2Space G := IG.t2Space_of_lieGroup ∞
       let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
       let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
       ⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (ξ x).val,
        (contMDiff_mulInvariantExp (I := IG) (G := G)).comp
          (((AdjointLieFiber.toModelEquiv IG G).toContinuousLinearEquiv.contDiff.contMDiff.comp
            ξ.contMDiff).congr fun x ↦ (AdjointLieFiber.toModelEquiv_apply (ξ x)).symm)⟩) :=
  (rfl)

@[simp]
theorem expGaugeMap_apply (ξ : CompactLieGaugeAlg IG G) (x : CompactSpace3) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
    let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    expGaugeMap IG G ξ x = mulInvariantExp (I := IG) (G := G) (ξ x).val :=
  (rfl)

theorem expGaugeMap_mem_boundaryTrivialGaugeSubgroup
    {ξ : CompactLieGaugeAlg IG G} (hξ : ξ ∈ boundaryZeroLieIdeal IG G) :
    expGaugeMap IG G ξ ∈ boundaryTrivialGaugeSubgroup IG G := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  rw [mem_boundaryTrivialGaugeSubgroup_iff]
  intro x hx
  rw [expGaugeMap_apply, (mem_boundaryZeroLieIdeal_iff IG G ξ).mp hξ x hx,
    AdjointLieFiber.val_zero, mulInvariantExp_zero]

/-- Exponential of a boundary-vanishing Lie algebra parameter as an element of `𝒢^I`. -/
def expGaugeToConstant (ξ : boundaryZeroLieIdeal IG G) : boundaryConstantGaugeSubgroup IG G :=
  ⟨expGaugeMap IG G ξ.1,
    boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup IG G
      (expGaugeMap_mem_boundaryTrivialGaugeSubgroup IG G ξ.2)⟩

@[simp]
theorem expGaugeToConstant_apply (ξ : boundaryZeroLieIdeal IG G) (x : CompactSpace3) :
    let _ : T2Space G := IG.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
    let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
    (expGaugeToConstant IG G ξ).1 x = mulInvariantExp (I := IG) (G := G) (ξ.1 x).val :=
  (rfl)

/-- Subgroup `𝒢^∞_0 ⊂ 𝒢^I` generated by exponentials of infinitesimal localizable symmetries
(`SciPostversion2__1_.tex:525, 538-540`). -/
def expGeneratedSubgroup : Subgroup (boundaryConstantGaugeSubgroup IG G) :=
  Subgroup.closure (Set.range (expGaugeToConstant IG G))

theorem expGeneratedSubgroup_def :
    expGeneratedSubgroup IG G = Subgroup.closure (Set.range (expGaugeToConstant IG G)) := (rfl)

theorem expGeneratedSubgroup_le_boundaryTrivial :
    expGeneratedSubgroup IG G ≤
      (boundaryTrivialGaugeSubgroup IG G).comap (boundaryConstantGaugeSubgroup IG G).subtype := by
  rw [expGeneratedSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨ξ, rfl⟩
  exact expGaugeMap_mem_boundaryTrivialGaugeSubgroup IG G ξ.2

/-- `𝒢^∞_0` viewed as a subgroup of `𝒢^∞ = boundaryTrivialGaugeSubgroup IG G`. -/
def expGeneratedTrivialSubgroup : Subgroup (boundaryTrivialGaugeSubgroup IG G) :=
  (expGeneratedSubgroup IG G).comap
    (Subgroup.inclusion (boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup IG G))

theorem mem_expGeneratedTrivialSubgroup_iff (g : boundaryTrivialGaugeSubgroup IG G) :
    g ∈ expGeneratedTrivialSubgroup IG G ↔
      ⟨g.1, boundaryTrivialGaugeSubgroup_le_boundaryConstantGaugeSubgroup IG G g.2⟩ ∈
        expGeneratedSubgroup IG G :=
  Iff.rfl

instance instNormalExpGeneratedSubgroup : (expGeneratedSubgroup IG G).Normal := by
  let _ : T2Space G := IG.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold IG G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  refine ⟨fun n hn g ↦ ?_⟩
  rw [expGeneratedSubgroup_def] at hn ⊢
  induction hn using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨ξ, hξ⟩, rfl⟩ := hy
    let η : CompactLieGaugeAlg IG G :=
      ⟨⟨fun x ↦ g.1 x • ξ x, ContMDiff.smul g.1.contMDiff ξ.contMDiff⟩⟩
    have hη : η ∈ boundaryZeroLieIdeal IG G := (mem_boundaryZeroLieIdeal_iff IG G η).mpr
      fun x hx ↦ by
        change g.1 x • ξ x = 0
        rw [(mem_boundaryZeroLieIdeal_iff IG G ξ).mp hξ x hx, smul_zero]
    refine Subgroup.subset_closure ⟨⟨η, hη⟩, ?_⟩
    ext x
    change mulInvariantExp (I := IG) (G := G) (g.1 x • ξ x).val =
      g.1 x * mulInvariantExp (I := IG) (G := G) (ξ x).val * (g.1 x)⁻¹
    rw [AdjointLieFiber.val_gsmul, ← TauCeti.Lie.tangentAd_apply,
      TauCeti.Lie.conj_mulInvariantExp]
  | one => simp
  | mul a b _ _ ha hb => simpa [mul_assoc] using (Subgroup.closure _).mul_mem ha hb
  | inv a _ ha => simpa [mul_assoc] using (Subgroup.closure _).inv_mem ha

instance instNormalExpGeneratedTrivialSubgroup : (expGeneratedTrivialSubgroup IG G).Normal :=
  Subgroup.Normal.comap (instNormalExpGeneratedSubgroup IG G) _

end ExpGroup

end Papers.arxiv_2502_16151
