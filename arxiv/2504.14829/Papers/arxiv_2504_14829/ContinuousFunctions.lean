module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Amartya Goswami,
   "M-ideals: from Banach spaces to rings", arXiv:2504.14829, https://arxiv.org/abs/2504.14829v3,
   DOI: https://doi.org/10.1016/j.jpaa.2026.108389. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Ideals
public import Papers.arxiv_2504_14829.Defs
public import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal

import PaperLib.Analysis.BanachAlgebra.ApproximateUnit
import PaperLib.Analysis.Normed.MStructureTransport
import PaperLib.Analysis.OperatorAlgebras.EffrosRuan

/-!
# Ring M-Ideals in Continuous Function Algebras and Bounded Sequence Algebras

Classification of nonzero ring `M`-ideals and essential ideals in `C(K, 𝕜)` for compact Hausdorff
spaces `K` and `RCLike` scalar fields `𝕜`, unit-interval specialization on `C([0, 1], 𝕜)`, and
separation witnesses between Banach space `M`-ideals (`Submodule.IsMIdeal`) and ring `M`-ideals
(`IsMIdeal`) in `C([0, 1], ℝ)`, `C([0, 1], ℂ)`, and `ℓ^∞(ℕ, 𝕜)`, following Blecher & Goswami
(`arXiv:2504.14829v3`, `paper.tex`).

## Main declarations

* `Papers.arxiv_2504_14829.isolatedPointChar`, `isAtom_span_isolatedPointChar`,
  `isMIdeal_span_isolatedPointChar`: characteristic function of an isolated point and minimality.
* `Papers.arxiv_2504_14829.zeroLocus`, `isEssential_continuousMap_iff_dense_setOfIdeal`,
  `isEssential_continuousMap_iff_interior_zeroLocus_eq_empty`,
  `isEssential_continuousMap_topologicalClosure_iff`: characterizations of essential ideals.
* `Papers.arxiv_2504_14829.isMIdeal_continuousMap_iff`, `not_isOpen_singleton_unitInterval`,
  `isMIdeal_continuousMap_unitInterval_iff`: classification of nonzero ring `M`-ideals in `C(K, 𝕜)`
  and `C([0, 1], 𝕜)`.
* `Papers.arxiv_2504_14829.unitIntervalVanishingIdeal`,
  `isClosed_and_not_isMIdeal_unitIntervalVanishingIdeal`, `unitIntervalVanishingIdealComplex`,
  `unitIntervalVanishingSubmodule`, `unitIntervalVanishingSubmoduleComplex`,
  `isBanachMIdeal_and_not_isRingMIdeal_unitIntervalVanishingIdeal`,
  `isBanachMIdeal_and_not_isRingMIdeal_unitIntervalVanishingIdealComplex`,
  `finitelySupportedLpIdeal`, `finitelySupportedLpSubmodule`,
  `isEssential_and_isMIdeal_and_not_isClosed_finitelySupportedLpIdeal`,
  `isEssential_and_isMIdeal_and_not_banachMIdeal_finitelySupportedLpIdeal`,
  `exists_countable_isMIdeal_iInf_not_isMIdeal_unitInterval`: separation examples and infinite
  intersection counterexample.

## Source correspondence

* `Remark \ref{cke}` (lines 135–150): `unitIntervalVanishingIdeal`,
  `isClosed_and_not_isMIdeal_unitIntervalVanishingIdeal`, `unitIntervalVanishingIdealComplex`,
  `unitIntervalVanishingSubmodule`, `unitIntervalVanishingSubmoduleComplex`,
  `isBanachMIdeal_and_not_isRingMIdeal_unitIntervalVanishingIdeal`,
  `isBanachMIdeal_and_not_isRingMIdeal_unitIntervalVanishingIdealComplex`,
  `finitelySupportedLpIdeal`, `finitelySupportedLpSubmodule`,
  `isEssential_finitelySupportedLpIdeal`, `isMIdeal_finitelySupportedLpIdeal`,
  `not_isClosed_finitelySupportedLpIdeal`,
  `isEssential_and_isMIdeal_and_not_isClosed_finitelySupportedLpIdeal`,
  `isEssential_and_isMIdeal_and_not_banachMIdeal_finitelySupportedLpIdeal`.
* Infinite intersection counterexample (lines 221–230):
  `exists_countable_isMIdeal_iInf_not_isMIdeal_unitInterval`.
* `Theorem \ref{ck}` (lines 379–408): `isolatedPointChar`, `isAtom_span_isolatedPointChar`,
  `isMIdeal_span_isolatedPointChar`, `zeroLocus`, `zeroLocus_topologicalClosure`,
  `isEssential_continuousMap_iff_dense_setOfIdeal`,
  `isEssential_continuousMap_iff_interior_zeroLocus_eq_empty`,
  `isEssential_continuousMap_topologicalClosure_iff`, `isMIdeal_continuousMap_iff`.
* Unit-interval consequence (lines 410–411): `not_isOpen_singleton_unitInterval`,
  `isMIdeal_continuousMap_unitInterval_iff`,
  `isMIdeal_continuousMap_unitInterval_iff_eq_bot_or_isEssential`.
-/

public section

namespace Papers.arxiv_2504_14829

open Set Topology TwoSidedIdeal

/-! ### 1. Characteristic functions of isolated points and minimal ideals in `C(K, 𝕜)` -/

section IsolatedPoints

variable {K 𝕜 : Type*} [TopologicalSpace K] [T2Space K] [RCLike 𝕜]

private theorem continuous_isolatedPointIndicator {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    Continuous (fun x : K ↦ by classical exact if x = x₀ then (1 : 𝕜) else 0) := by
  classical
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = x₀
  · subst hx
    exact (continuousAt_const : ContinuousAt (fun _ : K ↦ (1 : 𝕜)) x).congr
      (Filter.eventuallyEq_of_mem (hx₀.mem_nhds rfl) fun y hy ↦ by
        simp only [Set.mem_singleton_iff] at hy; simp [hy])
  · exact (continuousAt_const : ContinuousAt (fun _ : K ↦ (0 : 𝕜)) x).congr
      (Filter.eventuallyEq_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hx) fun y hy ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy; simp [hy])

variable (K 𝕜) in
/-- Continuous characteristic function `1_{x₀} ∈ C(K, 𝕜)` of an isolated point `x₀ : K`. -/
noncomputable def isolatedPointChar {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) : C(K, 𝕜) where
  toFun x := by classical exact if x = x₀ then 1 else 0
  continuous_toFun := continuous_isolatedPointIndicator hx₀

/-- Explicit underlying function of `isolatedPointChar`. -/
theorem isolatedPointChar_def {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    (isolatedPointChar K 𝕜 hx₀ : K → 𝕜) =
      fun x ↦ by classical exact if x = x₀ then 1 else 0 := by rfl

/-- Evaluation of `isolatedPointChar` at `x₀` equals `1`. -/
@[simp]
theorem isolatedPointChar_apply_self {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    isolatedPointChar K 𝕜 hx₀ x₀ = 1 := by
  classical change (if x₀ = x₀ then (1 : 𝕜) else 0) = 1; simp

/-- Evaluation of `isolatedPointChar` away from `x₀` equals `0`. -/
theorem isolatedPointChar_apply_of_ne {x₀ x : K} (hx₀ : IsOpen ({x₀} : Set K)) (hx : x ≠ x₀) :
    isolatedPointChar K 𝕜 hx₀ x = 0 := by
  classical change (if x = x₀ then (1 : 𝕜) else 0) = 0; simp [hx]

/-- The characteristic function of an isolated point in `C(K, 𝕜)` is nonzero. -/
theorem isolatedPointChar_ne_zero {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    isolatedPointChar K 𝕜 hx₀ ≠ 0 := fun h ↦ by
  have h1 : isolatedPointChar K 𝕜 hx₀ x₀ = 0 := by rw [h]; rfl
  rw [isolatedPointChar_apply_self] at h1; exact one_ne_zero h1

/-- `f ∈ C(K, 𝕜)` lies in `span {1_{x₀}}` if and only if `f` vanishes outside `{x₀}`. -/
theorem mem_span_isolatedPointChar_iff {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) {f : C(K, 𝕜)} :
    f ∈ TwoSidedIdeal.span ({isolatedPointChar K 𝕜 hx₀} : Set C(K, 𝕜)) ↔
      ∀ ⦃x : K⦄, x ≠ x₀ → f x = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction hf using TwoSidedIdeal.span_induction with
    | mem g hg =>
      rw [Set.mem_singleton_iff] at hg; subst hg
      exact fun _ hx ↦ isolatedPointChar_apply_of_ne hx₀ hx
    | zero => intro _ _; rfl
    | add _ _ _ _ ih₁ ih₂ => intro x hx; simp [ih₁ hx, ih₂ hx]
    | neg _ _ ih => intro x hx; simp [ih hx]
    | left_absorb _ _ _ ih => intro x hx; simp [ih hx]
    | right_absorb _ _ _ ih => intro x hx; simp [ih hx]
  · have hfeq : f = ContinuousMap.const K (f x₀) * isolatedPointChar K 𝕜 hx₀ := by
      ext x; by_cases hx : x = x₀
      · subst hx; simp
      · simp [hf hx, isolatedPointChar_apply_of_ne hx₀ hx]
    exact hfeq ▸ (TwoSidedIdeal.span _).mul_mem_left _ _ (TwoSidedIdeal.subset_span rfl)

private theorem mem_fromIdeal_comm {R : Type*} [CommRing R] {J : Ideal R} {x : R} :
    x ∈ TwoSidedIdeal.fromIdeal J ↔ x ∈ J := by
  change x ∈ TwoSidedIdeal.orderIsoIdeal (TwoSidedIdeal.orderIsoIdeal.symm J) ↔ x ∈ J
  rw [TwoSidedIdeal.orderIsoIdeal.apply_symm_apply J]

private theorem idealOfSet_mono {X R : Type*} [TopologicalSpace X] [Semiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] {s t : Set X} (hst : s ⊆ t) :
    ContinuousMap.idealOfSet R s ≤ ContinuousMap.idealOfSet R t :=
  fun _ hf ↦ ContinuousMap.mem_idealOfSet.mpr fun _ hx ↦
    ContinuousMap.mem_idealOfSet.mp hf (fun hxs ↦ hx (hst hxs))

private theorem exists_ne_zero_of_ne_bot {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : ∃ f ∈ I, f ≠ 0 := by
  by_contra! hall; exact hI (le_bot_iff.mp fun f hf ↦ by rw [mem_bot]; exact hall f hf)

/-- `span {1_{x₀}}` coincides with `fromIdeal (ContinuousMap.idealOfSet 𝕜 {x₀})`. -/
theorem span_isolatedPointChar_eq_fromIdeal_idealOfSet {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    TwoSidedIdeal.span ({isolatedPointChar K 𝕜 hx₀} : Set C(K, 𝕜)) =
      TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet 𝕜 ({x₀} : Set K)) := by
  ext f
  simp only [mem_span_isolatedPointChar_iff hx₀, mem_fromIdeal_comm, ContinuousMap.mem_idealOfSet,
    Set.mem_compl_iff, Set.mem_singleton_iff]

/-- The principal two-sided ideal generated by `1_{x₀}` is minimal (`IsAtom`) in `C(K, 𝕜)`. -/
theorem isAtom_span_isolatedPointChar {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    IsAtom (TwoSidedIdeal.span ({isolatedPointChar K 𝕜 hx₀} : Set C(K, 𝕜))) := by
  let e := isolatedPointChar K 𝕜 hx₀
  refine ⟨fun hbot ↦ isolatedPointChar_ne_zero (K := K) (𝕜 := 𝕜) hx₀ ?_, fun J hJlt ↦ ?_⟩
  · have he_bot : e ∈ (⊥ : TwoSidedIdeal C(K, 𝕜)) :=
      hbot ▸ TwoSidedIdeal.subset_span (Set.mem_singleton e)
    rwa [mem_bot] at he_bot
  · by_contra hJne
    obtain ⟨g, hgJ, hg0⟩ := exists_ne_zero_of_ne_bot hJne
    have hvan := (mem_span_isolatedPointChar_iff hx₀).mp (hJlt.le hgJ)
    have hgx₀ : g x₀ ≠ 0 := fun h0 ↦ hg0 <| ContinuousMap.ext fun x ↦ by
      by_cases hx : x = x₀; · exact hx ▸ h0
      · exact hvan hx
    have he_eq : ContinuousMap.const K (g x₀)⁻¹ * g = e := ContinuousMap.ext fun x ↦ by
      by_cases hx : x = x₀
      · subst hx; change (g x)⁻¹ * g x = e x
        rw [inv_mul_cancel₀ hgx₀, isolatedPointChar_apply_self]
      · change (g x₀)⁻¹ * g x = e x; rw [hvan hx, mul_zero, isolatedPointChar_apply_of_ne hx₀ hx]
    have heJ : e ∈ J := he_eq ▸ J.mul_mem_left _ _ hgJ
    exact hJlt.not_ge (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr heJ))

/-- The minimal two-sided ideal generated by `1_{x₀}` is a ring `M`-ideal of `C(K, 𝕜)`. -/
theorem isMIdeal_span_isolatedPointChar {x₀ : K} (hx₀ : IsOpen ({x₀} : Set K)) :
    IsMIdeal (TwoSidedIdeal.span ({isolatedPointChar K 𝕜 hx₀} : Set C(K, 𝕜))) :=
  isMIdeal_of_isAtom (isAtom_span_isolatedPointChar hx₀)

end IsolatedPoints

/-! ### 2. Zero loci and essential ideals in `C(K, 𝕜)` -/

section ZeroLocus

variable {K 𝕜 : Type*} [TopologicalSpace K] [RCLike 𝕜]

/-- The common zero locus `Z(I) = ⋂_{f ∈ I} f⁻¹({0})` of a two-sided ideal `I` in `C(K, 𝕜)`. -/
def zeroLocus (I : TwoSidedIdeal C(K, 𝕜)) : Set K := {x : K | ∀ f ∈ I, f x = 0}

/-- Definitional formula for `zeroLocus`. -/
theorem zeroLocus_def (I : TwoSidedIdeal C(K, 𝕜)) : zeroLocus I = {x : K | ∀ f ∈ I, f x = 0} := by
  rfl

/-- Pointwise membership in `zeroLocus I`. -/
@[grind =]
theorem mem_zeroLocus_iff {I : TwoSidedIdeal C(K, 𝕜)} {x : K} :
    x ∈ zeroLocus I ↔ ∀ f ∈ I, f x = 0 := by rfl

/-- `zeroLocus I` is the complement of `ContinuousMap.setOfIdeal I.asIdeal`. -/
theorem zeroLocus_eq_compl_setOfIdeal (I : TwoSidedIdeal C(K, 𝕜)) :
    zeroLocus I = (ContinuousMap.setOfIdeal I.asIdeal)ᶜ :=
  Set.ext fun _ ↦ by
    simp only [mem_zeroLocus_iff, Set.mem_compl_iff, ContinuousMap.notMem_setOfIdeal, mem_asIdeal]

/-- `Z(I)` has empty interior iff `ContinuousMap.setOfIdeal I.asIdeal` is dense in `K`. -/
theorem interior_zeroLocus_eq_empty_iff_dense (I : TwoSidedIdeal C(K, 𝕜)) :
    interior (zeroLocus I) = ∅ ↔ Dense (ContinuousMap.setOfIdeal I.asIdeal) := by
  rw [zeroLocus_eq_compl_setOfIdeal, interior_compl, compl_empty_iff, dense_iff_closure_eq]

end ZeroLocus

section EssentialAndClassification

variable {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [RCLike 𝕜]

private theorem setOfIdeal_topologicalClosure_eq (I : TwoSidedIdeal C(K, 𝕜)) :
    ContinuousMap.setOfIdeal I.topologicalClosure.asIdeal =
      ContinuousMap.setOfIdeal I.asIdeal := by
  have hcl : I.topologicalClosure.asIdeal = I.asIdeal.closure := by
    ext f; change f ∈ I.topologicalClosure ↔ f ∈ closure (I.asIdeal : Set C(K, 𝕜))
    rw [mem_topologicalClosure, coe_asIdeal]
  rw [hcl, ← ContinuousMap.idealOfSet_ofIdeal_eq_closure,
    ContinuousMap.setOfIdeal_ofSet_of_isOpen (𝕜 := 𝕜) (ContinuousMap.setOfIdeal_open I.asIdeal)]

/-- Taking the topological closure of an ideal in `C(K, 𝕜)` preserves `Z(I)`: `Z(Ī) = Z(I)`. -/
@[simp]
theorem zeroLocus_topologicalClosure (I : TwoSidedIdeal C(K, 𝕜)) :
    zeroLocus I.topologicalClosure = zeroLocus I := by
  rw [zeroLocus_eq_compl_setOfIdeal, setOfIdeal_topologicalClosure_eq,
    ← zeroLocus_eq_compl_setOfIdeal]

variable (𝕜) in
private theorem exists_mem_idealOfSet_apply_eq_one {W : Set K}
    (hW : IsOpen W) {w : K} (hw : w ∈ W) :
    ∃ u : C(K, 𝕜), u ∈ ContinuousMap.idealOfSet 𝕜 W ∧ u w = 1 := by
  obtain ⟨u₀, hu₀_zero, hu₀_one, -⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    isClosed_singleton (Set.disjoint_singleton_right.mpr fun hwc ↦ hwc hw)
  refine ⟨⟨fun x ↦ algebraMap ℝ 𝕜 (u₀ x), RCLike.continuous_ofReal.comp u₀.continuous⟩,
    ContinuousMap.mem_idealOfSet.mpr fun x hx ↦ ?_, ?_⟩
  · have h0 : u₀ x = 0 := hu₀_zero hx
    change algebraMap ℝ 𝕜 (u₀ x) = 0; rw [h0, map_zero]
  · have h1 : u₀ w = 1 := hu₀_one rfl
    change algebraMap ℝ 𝕜 (u₀ w) = 1; rw [h1, map_one]

/-- A nonzero ideal `I` of `C(K, 𝕜)` is essential iff `setOfIdeal I.asIdeal` is dense in `K`. -/
theorem isEssential_continuousMap_iff_dense_setOfIdeal {I : TwoSidedIdeal C(K, 𝕜)} (hI : I ≠ ⊥) :
    IsEssential I ↔ Dense (ContinuousMap.setOfIdeal I.asIdeal) := by
  let U := ContinuousMap.setOfIdeal I.asIdeal
  refine ⟨fun hess ↦ ?_, fun hdense ↦ isEssential_def.mpr ⟨hI, fun J hJ ↦ ?_⟩⟩
  · by_contra hnd
    have ⟨w, hw⟩ : (closure U)ᶜ.Nonempty :=
      Set.nonempty_compl.mpr fun hcl ↦ hnd (dense_iff_closure_eq.mpr hcl)
    obtain ⟨u, huW, huw⟩ := exists_mem_idealOfSet_apply_eq_one 𝕜 isClosed_closure.isOpen_compl hw
    let L := TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet 𝕜 (closure U)ᶜ)
    have hL_ne : L ≠ ⊥ := fun hbot ↦ by
      have hu0 : u ∈ (⊥ : TwoSidedIdeal C(K, 𝕜)) := hbot ▸ mem_fromIdeal_comm.mpr huW
      rw [mem_bot] at hu0; exact one_ne_zero (huw ▸ congrArg (fun f : C(K, 𝕜) ↦ f w) hu0)
    refine hess.inf_ne_bot hL_ne (le_bot_iff.mp fun h ⟨hhI, hhL⟩ ↦ ?_)
    rw [mem_bot]; ext x
    by_cases hxU : x ∈ U
    · exact ContinuousMap.mem_idealOfSet.mp (mem_fromIdeal_comm.mp hhL)
        (Set.notMem_compl_iff.mpr (subset_closure hxU))
    · exact (ContinuousMap.notMem_setOfIdeal (I := I.asIdeal)).mp hxU hhI
  · obtain ⟨g, hgJ, hg0⟩ := exists_ne_zero_of_ne_bot hJ
    have ⟨x, hx⟩ : ∃ x : K, g x ≠ 0 := by by_contra! hall; exact hg0 (ContinuousMap.ext hall)
    obtain ⟨z, hz_ne, hzU⟩ := hdense.inter_open_nonempty {z : K | g z ≠ 0}
      (isOpen_ne_fun g.continuous continuous_const) ⟨x, hx⟩
    obtain ⟨f, hfI, hfz⟩ := ContinuousMap.mem_setOfIdeal.mp hzU
    intro hbot
    have hfg0 : f * g ∈ (⊥ : TwoSidedIdeal C(K, 𝕜)) :=
      hbot ▸ ⟨I.mul_mem_right f g hfI, J.mul_mem_left f g hgJ⟩
    rw [mem_bot] at hfg0
    exact mul_ne_zero hfz hz_ne (congrArg (fun q : C(K, 𝕜) ↦ q z) hfg0)

/-- A nonzero ideal `I` of `C(K, 𝕜)` is essential iff `Z(I)` has empty interior. -/
theorem isEssential_continuousMap_iff_interior_zeroLocus_eq_empty
    {I : TwoSidedIdeal C(K, 𝕜)} (hI : I ≠ ⊥) :
    IsEssential I ↔ interior (zeroLocus I) = ∅ := by
  rw [isEssential_continuousMap_iff_dense_setOfIdeal hI, interior_zeroLocus_eq_empty_iff_dense]

/-- A two-sided ideal `I` of `C(K, 𝕜)` is essential iff `I.topologicalClosure` is essential. -/
theorem isEssential_continuousMap_topologicalClosure_iff {I : TwoSidedIdeal C(K, 𝕜)} :
    IsEssential I.topologicalClosure ↔ IsEssential I := by
  by_cases hI : I = ⊥
  · subst hI
    have : IsClosed ((⊥ : TwoSidedIdeal C(K, 𝕜)) : Set C(K, 𝕜)) :=
      (show ((⊥ : TwoSidedIdeal C(K, 𝕜)) : Set C(K, 𝕜)) = {0} by ext; simp) ▸ isClosed_singleton
    rw [TwoSidedIdeal.topologicalClosure_eq_self ⊥]
  · have hIbar : I.topologicalClosure ≠ ⊥ := fun h0 ↦
      hI (le_bot_iff.mp (I.le_topologicalClosure.trans_eq h0))
    rw [isEssential_continuousMap_iff_dense_setOfIdeal hIbar,
      isEssential_continuousMap_iff_dense_setOfIdeal hI, setOfIdeal_topologicalClosure_eq]

/-! ### 3. Classification of ring `M`-ideals in `C(K, 𝕜)` and `C([0, 1], 𝕜)` -/

/-- **Classification of Nonzero Ring `M`-Ideals in `C(K, 𝕜)`**: a nonzero two-sided ideal `I` of
`C(K, 𝕜)` is a ring `M`-ideal iff `I` is essential or singly generated by `isolatedPointChar` at an
isolated point of `K`. -/
theorem isMIdeal_continuousMap_iff {I : TwoSidedIdeal C(K, 𝕜)} (hI : I ≠ ⊥) :
    IsMIdeal I ↔
      IsEssential I ∨
        ∃ (x₀ : K) (hx₀ : IsOpen ({x₀} : Set K)),
          I = TwoSidedIdeal.span {isolatedPointChar K 𝕜 hx₀} := by
  refine ⟨fun hm ↦ ?_, fun h ↦
    h.elim IsEssential.isMIdeal fun ⟨_, hx₀, hEq⟩ ↦ hEq ▸ isMIdeal_span_isolatedPointChar hx₀⟩
  by_cases hess : IsEssential I
  · exact Or.inl hess
  · right
    let U := ContinuousMap.setOfIdeal I.asIdeal
    have hU_open : IsOpen U := ContinuousMap.setOfIdeal_open I.asIdeal
    obtain ⟨f₀, hf₀I, hf₀_ne⟩ := exists_ne_zero_of_ne_bot hI
    have ⟨x₀, hx₀U⟩ : U.Nonempty := by
      by_contra hUemp
      exact hf₀_ne (ContinuousMap.ext fun x ↦
        (ContinuousMap.notMem_setOfIdeal (I := I.asIdeal)).mp (fun hx ↦ hUemp ⟨x, hx⟩) hf₀I)
    by_cases hsing : U = {x₀}
    · have hx₀_open : IsOpen ({x₀} : Set K) := hsing ▸ hU_open
      refine ⟨x₀, hx₀_open, le_antisymm (fun h hhI ↦ (mem_span_isolatedPointChar_iff hx₀_open).mpr
        fun y hy ↦ (ContinuousMap.notMem_setOfIdeal (I := I.asIdeal)).mp
          (show y ∉ U by rw [hsing]; exact hy) hhI) ?_⟩
      obtain ⟨f, hfI, hfx₀⟩ := ContinuousMap.mem_setOfIdeal.mp hx₀U
      have he_eq : ContinuousMap.const K (f x₀)⁻¹ * f = isolatedPointChar K 𝕜 hx₀_open := by
        ext y; by_cases hy : y = x₀
        · subst hy; change (f y)⁻¹ * f y = isolatedPointChar K 𝕜 hx₀_open y
          rw [inv_mul_cancel₀ hfx₀, isolatedPointChar_apply_self]
        · have hyU : y ∉ U := by rw [hsing]; exact hy
          change (f x₀)⁻¹ * f y = isolatedPointChar K 𝕜 hx₀_open y
          rw [(ContinuousMap.notMem_setOfIdeal (I := I.asIdeal)).mp hyU hfI, mul_zero,
            isolatedPointChar_apply_of_ne hx₀_open hy]
      exact TwoSidedIdeal.span_le.mpr
        (Set.singleton_subset_iff.mpr (he_eq ▸ I.mul_mem_left _ _ hfI))
    · exfalso
      have ⟨x₂, hx₂U, hx₂_ne⟩ : ∃ x₂ ∈ U, x₂ ≠ x₀ := by
        by_contra! hall
        exact hsing (Set.Subset.antisymm hall (Set.singleton_subset_iff.mpr hx₀U))
      have ⟨w, hwW⟩ : (closure U)ᶜ.Nonempty := Set.nonempty_compl.mpr fun hcl ↦
        hess ((isEssential_continuousMap_iff_dense_setOfIdeal hI).mpr
          (dense_iff_closure_eq.mpr hcl))
      let W := (closure U)ᶜ
      obtain ⟨O₁, O₂, hO₁, hO₂, hx₀O₁, hx₂O₂, hdisjO⟩ := t2_separation hx₂_ne.symm
      let W₁ := U ∩ O₁
      let W₂ := U ∩ O₂
      let J₁ := TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet 𝕜 (W ∪ W₁))
      let J₂ := TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet 𝕜 (W ∪ W₂))
      obtain ⟨u₀, hu₀W, hu₀w⟩ :=
        exists_mem_idealOfSet_apply_eq_one 𝕜 isClosed_closure.isOpen_compl hwW
      obtain ⟨u₁, hu₁W₁, hu₁x₀⟩ :=
        exists_mem_idealOfSet_apply_eq_one 𝕜 (hU_open.inter hO₁) ⟨hx₀U, hx₀O₁⟩
      obtain ⟨u₂, hu₂W₂, hu₂x₂⟩ :=
        exists_mem_idealOfSet_apply_eq_one 𝕜 (hU_open.inter hO₂) ⟨hx₂U, hx₂O₂⟩
      obtain ⟨f₁, hf₁I, hf₁x₀⟩ := ContinuousMap.mem_setOfIdeal.mp hx₀U
      obtain ⟨f₂, hf₂I, hf₂x₂⟩ := ContinuousMap.mem_setOfIdeal.mp hx₂U
      have hJ₁₂ : J₁ ⊓ J₂ ≠ ⊥ := fun hbot ↦ by
        have hu₀_zero : u₀ ∈ (⊥ : TwoSidedIdeal C(K, 𝕜)) := hbot ▸
          (⟨mem_fromIdeal_comm.mpr (idealOfSet_mono Set.subset_union_left hu₀W),
            mem_fromIdeal_comm.mpr (idealOfSet_mono Set.subset_union_left hu₀W)⟩ : u₀ ∈ J₁ ⊓ J₂)
        rw [mem_bot] at hu₀_zero
        exact one_ne_zero (hu₀w ▸ congrArg (fun q : C(K, 𝕜) ↦ q w) hu₀_zero)
      have hIJ_ne : ∀ (J : TwoSidedIdeal C(K, 𝕜)) {u f : C(K, 𝕜)} {z : K},
          u ∈ J → u z = 1 → f ∈ I → f z ≠ 0 → I ⊓ J ≠ ⊥ :=
        fun J {u f z} huJ huz hfI hfz hbot ↦ by
          have h0 : f * u ∈ (⊥ : TwoSidedIdeal C(K, 𝕜)) :=
            hbot ▸ (⟨I.mul_mem_right f u hfI, J.mul_mem_left f u huJ⟩ : f * u ∈ I ⊓ J)
          rw [mem_bot] at h0
          have hval : f z * u z = 0 := congrArg (fun q : C(K, 𝕜) ↦ q z) h0
          rw [huz, mul_one] at hval; exact hfz hval
      have hIJ₁ := hIJ_ne J₁
        (mem_fromIdeal_comm.mpr (idealOfSet_mono (Set.subset_union_right (s := W)) hu₁W₁))
        hu₁x₀ hf₁I hf₁x₀
      have hIJ₂ := hIJ_ne J₂
        (mem_fromIdeal_comm.mpr (idealOfSet_mono (Set.subset_union_right (s := W)) hu₂W₂))
        hu₂x₂ hf₂I hf₂x₂
      refine hm.inf_ne_bot hJ₁₂ hIJ₁ hIJ₂ (le_bot_iff.mp fun h ⟨hhI, hhJ₁, hhJ₂⟩ ↦ ?_)
      rw [mem_bot]; ext z
      by_cases hzU : z ∈ U
      · have hz_notW : z ∉ W := fun hzW ↦ hzW (subset_closure hzU)
        by_cases hzW₁ : z ∈ W₁
        · exact ContinuousMap.mem_idealOfSet.mp (mem_fromIdeal_comm.mp hhJ₂)
            (fun hu ↦ hu.elim hz_notW fun hzW₂ ↦ Set.disjoint_left.mp hdisjO hzW₁.2 hzW₂.2)
        · exact ContinuousMap.mem_idealOfSet.mp (mem_fromIdeal_comm.mp hhJ₁)
            (fun hu ↦ hu.elim hz_notW hzW₁)
      · exact (ContinuousMap.notMem_setOfIdeal (I := I.asIdeal)).mp hzU hhI

/-- No point of the compact unit interval `[0, 1]` is isolated (`IsOpen {x₀}`). -/
theorem not_isOpen_singleton_unitInterval (x₀ : Set.Icc (0 : ℝ) 1) :
    ¬ IsOpen ({x₀} : Set (Set.Icc (0 : ℝ) 1)) := by
  intro hopen
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₀ rfl
  rcases lt_or_eq_of_le x₀.2.2 with hx_lt | hx_eq
  · let δ : ℝ := min (ε / 2) ((1 - x₀.1) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by linarith)
    let y : Set.Icc (0 : ℝ) 1 :=
      ⟨x₀.1 + δ, ⟨by linarith [x₀.2.1], by linarith [min_le_right (ε / 2) ((1 - x₀.1) / 2)]⟩⟩
    have hy_ball : y ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show y.1 - x₀.1 = δ by dsimp [y]; ring,
        abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    linarith [congrArg Subtype.val (Set.mem_singleton_iff.mp (hball hy_ball)),
      show y.1 = x₀.1 + δ from rfl]
  · let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let y : Set.Icc (0 : ℝ) 1 :=
      ⟨1 - δ, ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩⟩
    have hy_ball : y ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show y.1 - x₀.1 = -δ by dsimp [y]; linarith, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    linarith [congrArg Subtype.val (Set.mem_singleton_iff.mp (hball hy_ball)),
      show y.1 = 1 - δ from rfl]

/-- On `C([0, 1], 𝕜)`, a nonzero two-sided ideal is a ring `M`-ideal iff it is essential. -/
theorem isMIdeal_continuousMap_unitInterval_iff
    {I : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, 𝕜)} (hI : I ≠ ⊥) :
    IsMIdeal I ↔ IsEssential I := by
  rw [isMIdeal_continuousMap_iff hI]
  exact ⟨fun h ↦ h.elim id fun ⟨x₀, hx₀, _⟩ ↦ absurd hx₀ (not_isOpen_singleton_unitInterval x₀),
    Or.inl⟩

/-- Unconditional characterization of all ring `M`-ideals in `C([0, 1], 𝕜)`. -/
theorem isMIdeal_continuousMap_unitInterval_iff_eq_bot_or_isEssential
    {I : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, 𝕜)} :
    IsMIdeal I ↔ I = ⊥ ∨ IsEssential I := by
  by_cases hI : I = ⊥ <;> simp [hI, isMIdeal_continuousMap_unitInterval_iff]

end EssentialAndClassification

/-! ### 4. Separation between Banach space `M`-ideals and ring `M`-ideals -/

section BanachVsRingSeparation

/-- Closed vanishing ideal `J_[0, 1/3]` in `C([0, 1], ℝ)` of functions vanishing on `[0, 1/3]`. -/
def unitIntervalVanishingIdeal : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet ℝ {x : Set.Icc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1})

/-- Definitional formula for `unitIntervalVanishingIdeal`. -/
theorem unitIntervalVanishingIdeal_def : unitIntervalVanishingIdeal =
    TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet ℝ {x | (1 / 3 : ℝ) < x.1}) := by rfl

/-- Pointwise membership in `unitIntervalVanishingIdeal`: `f` vanishes on `[0, 1/3]`. -/
@[grind =]
theorem mem_unitIntervalVanishingIdeal_iff {f : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    f ∈ unitIntervalVanishingIdeal ↔ ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f x = 0 := by
  rw [unitIntervalVanishingIdeal_def, mem_fromIdeal_comm, ContinuousMap.mem_idealOfSet]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

/-- `unitIntervalVanishingIdeal` in `C([0, 1], ℝ)` is norm-closed, nonzero, and proper, yet
fails to be a ring `M`-ideal. -/
theorem isClosed_and_not_isMIdeal_unitIntervalVanishingIdeal :
    IsClosed (unitIntervalVanishingIdeal : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ∧
      unitIntervalVanishingIdeal ≠ ⊥ ∧
      unitIntervalVanishingIdeal ≠ ⊤ ∧
      ¬ IsMIdeal unitIntervalVanishingIdeal := by
  have hcoe : (unitIntervalVanishingIdeal : Set C(Set.Icc (0 : ℝ) 1, ℝ)) =
      (ContinuousMap.idealOfSet ℝ {x : Set.Icc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1} :
        Set C(Set.Icc (0 : ℝ) 1, ℝ)) := Set.ext fun _ ↦ mem_fromIdeal_comm
  have hne_bot : unitIntervalVanishingIdeal ≠ ⊥ := fun hbot ↦ by
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ max 0 (x.1 - 1 / 3),
        continuous_const.max (continuous_subtype_val.sub continuous_const)⟩
    have hf0 : f ∈ (⊥ : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ)) := hbot ▸
      mem_unitIntervalVanishingIdeal_iff.mpr fun _ hx ↦ max_eq_left (by linarith)
    rw [mem_bot] at hf0
    have hval : max (0 : ℝ) (1 - 1 / 3) = 0 :=
      congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨1, ⟨zero_le_one, le_rfl⟩⟩) hf0
    linarith [le_max_right (0 : ℝ) (1 - 1 / 3)]
  have hne_top : unitIntervalVanishingIdeal ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ unitIntervalVanishingIdeal := htop ▸ mem_top _
    exact one_ne_zero
      (mem_unitIntervalVanishingIdeal_iff.mp h1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (by norm_num))
  refine ⟨hcoe ▸ ContinuousMap.idealOfSet_closed ℝ _, hne_bot, hne_top, fun hm ↦ ?_⟩
  have hd : Dense (ContinuousMap.setOfIdeal unitIntervalVanishingIdeal.asIdeal) :=
    (isEssential_continuousMap_iff_dense_setOfIdeal hne_bot).mp
      ((isMIdeal_continuousMap_unitInterval_iff hne_bot).mp hm)
  obtain ⟨z, hzW, hzU⟩ := hd.inter_open_nonempty {x : Set.Icc (0 : ℝ) 1 | x.1 < 1 / 3}
    (isOpen_lt continuous_subtype_val continuous_const)
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, by change (0 : ℝ) < 1 / 3; norm_num⟩
  obtain ⟨g, hgI, hgz⟩ := ContinuousMap.mem_setOfIdeal.mp hzU
  exact hgz (mem_unitIntervalVanishingIdeal_iff.mp (mem_asIdeal.mp hgI) z
    (le_of_lt (hzW : z.1 < 1 / 3)))

/-- Closed vanishing ideal `J_[0, 1/3]` in `C([0, 1], ℂ)` of functions vanishing on `[0, 1/3]`. -/
noncomputable def unitIntervalVanishingIdealComplex : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℂ) :=
  TwoSidedIdeal.fromIdeal
    (ContinuousMap.idealOfSet ℂ {x : Set.Icc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1})

/-- Pointwise membership in `unitIntervalVanishingIdealComplex`: `f` vanishes on `[0, 1/3]`. -/
@[grind =]
theorem mem_unitIntervalVanishingIdealComplex_iff {f : C(Set.Icc (0 : ℝ) 1, ℂ)} :
    f ∈ unitIntervalVanishingIdealComplex ↔
      ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f x = 0 := by
  change f ∈ TwoSidedIdeal.fromIdeal
    (ContinuousMap.idealOfSet ℂ {x : Set.Icc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1}) ↔ _
  rw [mem_fromIdeal_comm, ContinuousMap.mem_idealOfSet]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]

/-- Banach-space `𝕜`-submodule `J_[0, 1/3]` in `C([0, 1], 𝕜)` of functions vanishing on
`[0, 1/3]`. -/
def unitIntervalVanishingSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) where
  carrier := {f : C(Set.Icc (0 : ℝ) 1, 𝕜) | ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f x = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  smul_mem' c _ ha x hx := by simp [ha x hx]

/-- Pointwise membership in `unitIntervalVanishingSubmodule`: `f` vanishes on `[0, 1/3]`. -/
@[grind =]
theorem mem_unitIntervalVanishingSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    {f : C(Set.Icc (0 : ℝ) 1, 𝕜)} :
    f ∈ unitIntervalVanishingSubmodule 𝕜 ↔
      ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f x = 0 :=
  Iff.rfl

/-- Banach-space `ℂ`-submodule `J_[0, 1/3]` in `C([0, 1], ℂ)` of functions vanishing on
`[0, 1/3]`. -/
noncomputable abbrev unitIntervalVanishingSubmoduleComplex :
    Submodule ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  unitIntervalVanishingSubmodule ℂ

/-- Pointwise membership in `unitIntervalVanishingSubmoduleComplex`: `f` vanishes on
`[0, 1/3]`. -/
@[grind =]
theorem mem_unitIntervalVanishingSubmoduleComplex_iff {f : C(Set.Icc (0 : ℝ) 1, ℂ)} :
    f ∈ unitIntervalVanishingSubmoduleComplex ↔
      ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f x = 0 :=
  Iff.rfl

private noncomputable def unitIntervalRamp (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    C(Set.Icc (0 : ℝ) 1, 𝕜) where
  toFun x := algebraMap ℝ 𝕜 (max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3))))
  continuous_toFun := RCLike.continuous_ofReal.comp
    (continuous_const.max
      (continuous_const.min (continuous_const.mul (continuous_subtype_val.sub continuous_const))))

private lemma unitIntervalRamp_apply_of_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≤ 1 / 3) :
    unitIntervalRamp 𝕜 n x = 0 := by
  have hle : ((n : ℝ) + 1) * (x.1 - 1 / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hx)
  have hmin : min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3)) ≤ 0 := (min_le_right _ _).trans hle
  change algebraMap ℝ 𝕜 (max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3)))) = 0
  rw [max_eq_left hmin, map_zero]

private lemma unitIntervalRamp_norm_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖unitIntervalRamp 𝕜 n‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  change ‖algebraMap ℝ 𝕜 (max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3))))‖ ≤ 1
  rw [RCLike.norm_ofReal, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

private lemma unitIntervalRamp_sub_one_norm_le (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (x : Set.Icc (0 : ℝ) 1) :
    ‖unitIntervalRamp 𝕜 n x - 1‖ ≤ 1 := by
  have h0 : 0 ≤ max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3))) := le_max_left _ _
  have h1 : max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3))) ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  change ‖algebraMap ℝ 𝕜 (max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3)))) - 1‖ ≤ 1
  rw [← map_one (algebraMap ℝ 𝕜), ← map_sub, RCLike.norm_ofReal, abs_le]
  constructor <;> linarith

private lemma unitIntervalRamp_mul_tendsto {𝕜 : Type*} [RCLike 𝕜] {f : C(Set.Icc (0 : ℝ) 1, 𝕜)}
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f x = 0) :
    Filter.Tendsto (fun n : ℕ ↦ unitIntervalRamp 𝕜 n * f) Filter.atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num, by norm_num⟩
  have hfx₀ : f x₀ = 0 := hf x₀ (le_rfl)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_).trans_lt (half_lt_self hε)
  change ‖unitIntervalRamp 𝕜 n x * f x - f x‖ ≤ ε / 2
  by_cases hx1 : x.1 ≤ 1 / 3
  · rw [hf x hx1, mul_zero, sub_zero, norm_zero]; positivity
  · by_cases hx2 : x.1 < 1 / 3 + δ
    · have hdist : dist x x₀ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge hx1))]
        exact sub_lt_iff_lt_add'.mpr hx2
      have hfx_norm : ‖f x‖ < ε / 2 := by
        simpa [dist_eq_norm, hfx₀] using hδ hdist
      calc ‖unitIntervalRamp 𝕜 n x * f x - f x‖
          = ‖(unitIntervalRamp 𝕜 n x - 1) * f x‖ := by ring_nf
        _ = ‖unitIntervalRamp 𝕜 n x - 1‖ * ‖f x‖ := norm_mul _ _
        _ ≤ 1 * (ε / 2) := mul_le_mul (unitIntervalRamp_sub_one_norm_le 𝕜 n x) hfx_norm.le
            (norm_nonneg _) zero_le_one
        _ = ε / 2 := one_mul _
    · have hx_ge : δ ≤ x.1 - 1 / 3 := by linarith [not_lt.mp hx2]
      have hn_gt : 1 / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      have hprod_ge : 1 ≤ ((n : ℝ) + 1) * (x.1 - 1 / 3) := by
        have h1 : 1 < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hn_gt
        exact h1.le.trans (mul_le_mul_of_nonneg_left hx_ge (by positivity))
      have hramp1 : unitIntervalRamp 𝕜 n x = 1 := by
        change algebraMap ℝ 𝕜 (max 0 (min 1 (((n : ℝ) + 1) * (x.1 - 1 / 3)))) = 1
        rw [min_eq_left hprod_ge, max_eq_right zero_le_one, map_one]
      rw [hramp1, one_mul, sub_self, norm_zero]; positivity

private lemma isClosed_unitIntervalVanishingSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    IsClosed (unitIntervalVanishingSubmodule 𝕜 : Set C(Set.Icc (0 : ℝ) 1, 𝕜)) := by
  have hcoe : (unitIntervalVanishingSubmodule 𝕜 : Set C(Set.Icc (0 : ℝ) 1, 𝕜)) =
      (ContinuousMap.idealOfSet 𝕜 {x : Set.Icc (0 : ℝ) 1 | (1 / 3 : ℝ) < x.1} :
        Set C(Set.Icc (0 : ℝ) 1, 𝕜)) := by
    ext f; rw [SetLike.mem_coe, mem_unitIntervalVanishingSubmodule_iff, SetLike.mem_coe,
      ContinuousMap.mem_idealOfSet]; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [hcoe]; exact ContinuousMap.idealOfSet_closed 𝕜 _

private theorem isMIdeal_unitIntervalVanishingSubmodule_complex :
    (unitIntervalVanishingSubmodule ℂ).IsMIdeal := by
  let C := C(Set.Icc (0 : ℝ) 1, ℂ)
  let A : Subalgebra ℂ C := ⊤
  let e : ↥A ≃ₗᵢ[ℂ] C :=
    { toFun := Subtype.val, invFun f := ⟨f, trivial⟩, left_inv _ := rfl, right_inv _ := rfl,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, norm_map' _ := rfl }
  let J : Submodule ℂ ↥A :=
    { carrier := {f : ↥A | ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 3 → f.1 x = 0}
      zero_mem' _ _ := rfl
      add_mem' {a b} ha hb x hx := by
        change (a.1 + b.1) x = 0; rw [ContinuousMap.add_apply, ha x hx, hb x hx, add_zero]
      smul_mem' c {a} ha x hx := by
        change (c • a.1) x = 0; rw [ContinuousMap.smul_apply, ha x hx, smul_zero] }
  have hmap : J.map (e : ↥A →ₗ[ℂ] C) = unitIntervalVanishingSubmodule ℂ := by
    ext f; simp only [Submodule.mem_map]
    exact ⟨fun ⟨g, hg, hgf⟩ x hx ↦ hgf ▸ hg x hx, fun hf ↦ ⟨⟨f, trivial⟩, hf, rfl⟩⟩
  rw [← hmap, e.isMIdeal_map, Subalgebra.isMIdeal_submodule_iff A J]
  have hclosed : IsClosed (J : Set ↥A) :=
    (isClosed_unitIntervalVanishingSubmodule ℂ).preimage continuous_subtype_val
  have hideal : ∀ a ∈ J, ∀ b : ↥A, a * b ∈ J ∧ b * a ∈ J := fun a ha b ↦
    ⟨fun x hx ↦ by change a.1 x * b.1 x = 0; rw [ha x hx, zero_mul],
     fun x hx ↦ by change b.1 x * a.1 x = 0; rw [ha x hx, mul_zero]⟩
  let I : NonUnitalSubalgebra ℂ ↥A :=
    { carrier := (J : Set ↥A), zero_mem' := J.zero_mem, add_mem' := J.add_mem,
      smul_mem' c _ hx := J.smul_mem c hx, mul_mem' ha _ := (hideal _ ha _).1 }
  refine ⟨hclosed, hideal, I, rfl, NormedRing.HasContractiveApproximateUnit.of_net (Λ := ℕ)
    (fun n ↦ ⟨⟨unitIntervalRamp ℂ n, trivial⟩, fun _ hx ↦ unitIntervalRamp_apply_of_le ℂ n hx⟩)
    (fun n ↦ unitIntervalRamp_norm_le ℂ n) (fun f ↦ ?_) (fun f ↦ ?_)⟩ <;>
  · have ht := unitIntervalRamp_mul_tendsto f.2
    rw [Metric.tendsto_atTop] at ht ⊢; intro ε hε; obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    first
    | exact hN n hn
    | simpa [Subtype.dist_eq, show (f.1.1 : C) * unitIntervalRamp ℂ n =
        unitIntervalRamp ℂ n * f.1.1 from mul_comm _ _] using hN n hn

private def unitIntervalOfRealMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private def unitIntervalReMap (F : C(Set.Icc (0 : ℝ) 1, ℂ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (F x).re, Complex.continuous_re.comp F.continuous⟩

private def unitIntervalImMap (F : C(Set.Icc (0 : ℝ) 1, ℂ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (F x).im, Complex.continuous_im.comp F.continuous⟩

private def unitIntervalConjMap (F : C(Set.Icc (0 : ℝ) 1, ℂ)) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ starRingEnd ℂ (F x), Complex.continuous_conj.comp F.continuous⟩

private lemma unitIntervalReMap_smul (c : ℂ) (F : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    unitIntervalReMap (c • F) = c.re • unitIntervalReMap F - c.im • unitIntervalImMap F :=
  ContinuousMap.ext fun x ↦ Complex.mul_re c (F x)

private lemma unitIntervalImMap_smul (c : ℂ) (F : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    unitIntervalImMap (c • F) = c.im • unitIntervalReMap F + c.re • unitIntervalImMap F :=
  ContinuousMap.ext fun x ↦ by
    change (c * F x).im = c.im * (F x).re + c.re * (F x).im; rw [Complex.mul_im]; ring

private lemma norm_unitIntervalOfRealMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖unitIntervalOfRealMap f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
  · change ‖(f x : ℂ)‖ ≤ ‖f‖; rw [Complex.norm_real]; exact ContinuousMap.norm_coe_le_norm f x
  · have h := ContinuousMap.norm_coe_le_norm (unitIntervalOfRealMap f) x
    change ‖(f x : ℂ)‖ ≤ _ at h; rwa [Complex.norm_real] at h

private lemma norm_unitIntervalConjMap (F : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ‖unitIntervalConjMap F‖ = ‖F‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun x ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
  · change ‖starRingEnd ℂ (F x)‖ ≤ ‖F‖
    rw [RCLike.norm_conj]; exact ContinuousMap.norm_coe_le_norm F x
  · rw [← RCLike.norm_conj (F x)]; exact ContinuousMap.norm_coe_le_norm (unitIntervalConjMap F) x

private noncomputable def realDualToComplexFun (φ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :
    StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun F := (φ (unitIntervalReMap F) : ℂ) + Complex.I * (φ (unitIntervalImMap F) : ℂ)
      map_add' F₁ F₂ := by
        have hre : unitIntervalReMap (F₁ + F₂) = unitIntervalReMap F₁ + unitIntervalReMap F₂ :=
          ContinuousMap.ext fun _ ↦ Complex.add_re _ _
        have him : unitIntervalImMap (F₁ + F₂) = unitIntervalImMap F₁ + unitIntervalImMap F₂ :=
          ContinuousMap.ext fun _ ↦ Complex.add_im _ _
        rw [hre, him, map_add, map_add]; push_cast; ring
      map_smul' c F := by
        rw [unitIntervalReMap_smul, unitIntervalImMap_smul, map_sub, map_add,
          map_smul, map_smul, map_smul, map_smul]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring }
    ‖φ‖ fun F ↦ by
      set w : ℂ := (φ (unitIntervalReMap F) : ℂ) + Complex.I * (φ (unitIntervalImMap F) : ℂ)
      change ‖w‖ ≤ ‖φ‖ * ‖F‖
      by_cases hw : w = 0
      · rw [hw, norm_zero]; positivity
      · let u : ℂ := starRingEnd ℂ w / (‖w‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_div, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw)]
        have huw : u * w = (‖w‖ : ℂ) := by
          dsimp [u]; rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
        have hlin : (φ (unitIntervalReMap (u • F)) : ℂ) +
            Complex.I * (φ (unitIntervalImMap (u • F)) : ℂ) = u * w := by
          rw [unitIntervalReMap_smul, unitIntervalImMap_smul, map_sub, map_add,
            map_smul, map_smul, map_smul, map_smul]
          apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]; ring
        have hre_w : ‖w‖ = φ (unitIntervalReMap (u • F)) := by
          simpa using congrArg Complex.re (huw.symm.trans hlin.symm)
        have hre_norm : ‖unitIntervalReMap (u • F)‖ ≤ ‖F‖ := by
          refine (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun x ↦ ?_
          change ‖(u * F x).re‖ ≤ ‖F‖; rw [Real.norm_eq_abs]
          refine (Complex.abs_re_le_norm (u * F x)).trans ?_
          rw [norm_mul, hu_norm, one_mul]; exact ContinuousMap.norm_coe_le_norm F x
        rw [hre_w]
        exact (Real.le_norm_self _).trans
          ((φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hre_norm (norm_nonneg φ)))

private lemma realDualToComplexFun_apply (φ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ))
    (F : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    realDualToComplexFun φ F =
      (φ (unitIntervalReMap F) : ℂ) + Complex.I * (φ (unitIntervalImMap F) : ℂ) := rfl

private lemma norm_realDualToComplexFun (φ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖realDualToComplexFun φ‖ = ‖φ‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _)
    (φ.opNorm_le_bound (norm_nonneg _) fun f ↦ ?_)
  have hre : unitIntervalReMap (unitIntervalOfRealMap f) = f := ContinuousMap.ext fun _ ↦ rfl
  have him : unitIntervalImMap (unitIntervalOfRealMap f) = 0 := ContinuousMap.ext fun _ ↦ rfl
  have hval : realDualToComplexFun φ (unitIntervalOfRealMap f) = (φ f : ℂ) := by
    rw [realDualToComplexFun_apply, hre, him, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
  have hle := (realDualToComplexFun φ).le_opNorm (unitIntervalOfRealMap f)
  rwa [hval, Complex.norm_real, norm_unitIntervalOfRealMap] at hle

private noncomputable def realDualToComplexCLM :
    StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun := realDualToComplexFun
      map_add' φ₁ φ₂ := by ext F; simp [realDualToComplexFun_apply]; ring
      map_smul' r φ := by ext F; simp [realDualToComplexFun_apply]; ring }
    1 fun φ ↦ by
      rw [one_mul]; change ‖realDualToComplexFun φ‖ ≤ ‖φ‖; exact (norm_realDualToComplexFun φ).le

private lemma realDualToComplexCLM_apply (φ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ))
    (F : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    realDualToComplexCLM φ F =
      (φ (unitIntervalReMap F) : ℂ) + Complex.I * (φ (unitIntervalImMap F) : ℂ) := rfl

private noncomputable def complexDualToRealFun (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) :
    StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun f := (ψ (unitIntervalOfRealMap f)).re
      map_add' f₁ f₂ := by
        have hadd : unitIntervalOfRealMap (f₁ + f₂) =
            unitIntervalOfRealMap f₁ + unitIntervalOfRealMap f₂ :=
          ContinuousMap.ext fun _ ↦ Complex.ofReal_add _ _
        rw [hadd, map_add, Complex.add_re]
      map_smul' r f := by
        have hsmul : unitIntervalOfRealMap (r • f) = (r : ℂ) • unitIntervalOfRealMap f :=
          ContinuousMap.ext fun x ↦ Complex.ofReal_mul r (f x)
        rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl }
    ‖ψ‖ fun f ↦ by
      change ‖(ψ (unitIntervalOfRealMap f)).re‖ ≤ ‖ψ‖ * ‖f‖; rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans
        ((ψ.le_opNorm _).trans_eq (by rw [norm_unitIntervalOfRealMap]))

private lemma complexDualToRealFun_apply (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    complexDualToRealFun ψ f = (ψ (unitIntervalOfRealMap f)).re := rfl

private noncomputable def complexDualToRealCLM :
    StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℝ] StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := complexDualToRealFun
      map_add' ψ₁ ψ₂ := by ext f; simp [complexDualToRealFun_apply]
      map_smul' r ψ := by ext f; simp [complexDualToRealFun_apply] }
    1 fun ψ ↦ by
      rw [one_mul]; change ‖complexDualToRealFun ψ‖ ≤ ‖ψ‖
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg ψ) _

private lemma complexDualToRealCLM_apply (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ))
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    complexDualToRealCLM ψ f = (ψ (unitIntervalOfRealMap f)).re := rfl

private lemma complexDualToRealCLM_realDualToComplexCLM
    (φ : StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) :
    complexDualToRealCLM (realDualToComplexCLM φ) = φ := by
  ext f
  have hre : unitIntervalReMap (unitIntervalOfRealMap f) = f := ContinuousMap.ext fun _ ↦ rfl
  have him : unitIntervalImMap (unitIntervalOfRealMap f) = 0 := ContinuousMap.ext fun _ ↦ rfl
  rw [complexDualToRealCLM_apply, realDualToComplexCLM_apply, hre, him, map_zero,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re]

private noncomputable def unitIntervalConjDual (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) :
    StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun F := starRingEnd ℂ (ψ (unitIntervalConjMap F))
      map_add' F₁ F₂ := by
        have hadd : unitIntervalConjMap (F₁ + F₂) =
            unitIntervalConjMap F₁ + unitIntervalConjMap F₂ :=
          ContinuousMap.ext fun _ ↦ map_add (starRingEnd ℂ) _ _
        rw [hadd, map_add, map_add]
      map_smul' c F := by
        have hsmul : unitIntervalConjMap (c • F) = (starRingEnd ℂ c) • unitIntervalConjMap F :=
          ContinuousMap.ext fun x ↦ map_mul (starRingEnd ℂ) c (F x)
        rw [hsmul, map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul,
          starRingEnd_self_apply] }
    ‖ψ‖ fun F ↦ by
      change ‖starRingEnd ℂ (ψ (unitIntervalConjMap F))‖ ≤ ‖ψ‖ * ‖F‖; rw [RCLike.norm_conj]
      exact (ψ.le_opNorm _).trans_eq (by rw [norm_unitIntervalConjMap])

private lemma unitIntervalConjDual_apply (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ))
    (F : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    unitIntervalConjDual ψ F = starRingEnd ℂ (ψ (unitIntervalConjMap F)) := rfl

private lemma unitIntervalConjDual_involutive (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) :
    unitIntervalConjDual (unitIntervalConjDual ψ) = ψ := by
  ext F
  have hcc : unitIntervalConjMap (unitIntervalConjMap F) = F :=
    ContinuousMap.ext fun x ↦ starRingEnd_self_apply (F x)
  rw [unitIntervalConjDual_apply, unitIntervalConjDual_apply, hcc, starRingEnd_self_apply]

private lemma norm_unitIntervalConjDual (ψ : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) :
    ‖unitIntervalConjDual ψ‖ = ‖ψ‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg ψ) _) ?_
  calc ‖ψ‖ = ‖unitIntervalConjDual (unitIntervalConjDual ψ)‖ := by
        rw [unitIntervalConjDual_involutive]
    _ ≤ ‖unitIntervalConjDual ψ‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private noncomputable def unitIntervalConjProj
    (P : StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ))
    (hP : NormedSpace.IsLProjection (StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) P) :
    StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) →L[ℂ] StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  LinearMap.mkContinuous
    { toFun ψ := unitIntervalConjDual (P (unitIntervalConjDual ψ))
      map_add' ψ₁ ψ₂ := by
        have hadd : unitIntervalConjDual (ψ₁ + ψ₂) =
            unitIntervalConjDual ψ₁ + unitIntervalConjDual ψ₂ := by
          ext F; simp [unitIntervalConjDual_apply]
        rw [hadd, map_add]; ext F; simp [unitIntervalConjDual_apply]
      map_smul' c ψ := by
        have hsmul : unitIntervalConjDual (c • ψ) = starRingEnd ℂ c • unitIntervalConjDual ψ := by
          ext F; simp [unitIntervalConjDual_apply]
        rw [hsmul, map_smul]; ext F; simp [unitIntervalConjDual_apply] }
    1 fun ψ ↦ by
      rw [one_mul]; change ‖unitIntervalConjDual (P (unitIntervalConjDual ψ))‖ ≤ ‖ψ‖
      rw [norm_unitIntervalConjDual]
      exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        hP.opNorm_le_one)).trans_eq (norm_unitIntervalConjDual ψ)

private theorem isMIdeal_unitIntervalVanishingSubmodule_real :
    (unitIntervalVanishingSubmodule ℝ).IsMIdeal := by
  let C_R := C(Set.Icc (0 : ℝ) 1, ℝ)
  let C_C := C(Set.Icc (0 : ℝ) 1, ℂ)
  let J_R := unitIntervalVanishingSubmodule ℝ
  let J_C := unitIntervalVanishingSubmodule ℂ
  obtain ⟨_, hLS_C⟩ := Submodule.isMIdeal_iff.mp isMIdeal_unitIntervalVanishingSubmodule_complex
  obtain ⟨P_C, hP_C, hP_range⟩ := Submodule.isLSummand_iff.mp hLS_C
  let Q := unitIntervalConjProj P_C hP_C
  have hQ_apply (ψ : StrongDual ℂ C_C) :
      Q ψ = unitIntervalConjDual (P_C (unitIntervalConjDual ψ)) := rfl
  have hQ : NormedSpace.IsLProjection (StrongDual ℂ C_C) Q := by
    rw [NormedSpace.isLProjection_iff]; refine ⟨?_, fun ψ ↦ ?_⟩
    · ext ψ F; change (Q (Q ψ)) F = Q ψ F
      rw [hQ_apply, hQ_apply, unitIntervalConjDual_involutive]
      have hid := DFunLike.congr_fun hP_C.mul_self (unitIntervalConjDual ψ)
      change P_C (P_C _) = P_C _ at hid; rw [hid]
    · have hsub : (1 - Q) ψ = unitIntervalConjDual ((1 - P_C) (unitIntervalConjDual ψ)) := by
        ext F
        change ψ F - Q ψ F =
          unitIntervalConjDual (unitIntervalConjDual ψ - P_C (unitIntervalConjDual ψ)) F
        have hinvol := DFunLike.congr_fun (unitIntervalConjDual_involutive ψ) F
        rw [unitIntervalConjDual_apply] at hinvol
        rw [hQ_apply, unitIntervalConjDual_apply, unitIntervalConjDual_apply]; simp [hinvol]
      change ‖ψ‖ = ‖Q ψ‖ + ‖(1 - Q) ψ‖
      have hpe := hP_C.norm_eq (unitIntervalConjDual ψ)
      change ‖unitIntervalConjDual ψ‖ =
        ‖P_C (unitIntervalConjDual ψ)‖ + ‖(1 - P_C) (unitIntervalConjDual ψ)‖ at hpe
      rw [hsub, norm_unitIntervalConjDual, hQ_apply, norm_unitIntervalConjDual, ← hpe,
        norm_unitIntervalConjDual]
  have hQ_range : LinearMap.range Q.toLinearMap =
      J_C.orthogonalBilin (topDualPairing ℂ C_C).flip := by
    ext ψ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonalBilin,
      LinearMap.flip_apply, topDualPairing_apply]
    constructor
    · rintro ⟨η, rfl⟩ F hF
      have hFc : unitIntervalConjMap F ∈ J_C := fun x hx ↦ by
        change starRingEnd ℂ (F x) = 0; rw [hF x hx, map_zero]
      have hmem : P_C (unitIntervalConjDual η) ∈
          J_C.orthogonalBilin (topDualPairing ℂ C_C).flip := hP_range ▸ LinearMap.mem_range_self _ _
      rw [Submodule.mem_orthogonalBilin] at hmem
      have hz := hmem (unitIntervalConjMap F) hFc; change P_C _ _ = 0 at hz
      change (Q η) F = 0; rw [hQ_apply, unitIntervalConjDual_apply, hz, map_zero]
    · intro hψ
      have hc : unitIntervalConjDual ψ ∈ J_C.orthogonalBilin (topDualPairing ℂ C_C).flip := by
        rw [Submodule.mem_orthogonalBilin]; intro F hF
        have hFc : unitIntervalConjMap F ∈ J_C := fun x hx ↦ by
          change starRingEnd ℂ (F x) = 0; rw [hF x hx, map_zero]
        change starRingEnd ℂ (ψ (unitIntervalConjMap F)) = 0; rw [hψ _ hFc, map_zero]
      rw [← hP_range, LinearMap.mem_range] at hc; obtain ⟨ξ, hξ⟩ := hc
      have hid := DFunLike.congr_fun hP_C.mul_self ξ
      change P_C (P_C ξ) = P_C ξ at hid; rw [show P_C ξ = unitIntervalConjDual ψ from hξ] at hid
      exact ⟨ψ, by rw [hQ_apply, hid, unitIntervalConjDual_involutive]⟩
  have hconj_comm (ψ : StrongDual ℂ C_C) :
      unitIntervalConjDual (P_C (unitIntervalConjDual ψ)) = P_C ψ :=
    DFunLike.congr_fun (hQ.eq_of_range_eq hP_C (hQ_range.trans hP_range.symm)) ψ
  have hconj_fixed (φ : StrongDual ℝ C_R) :
      unitIntervalConjDual (realDualToComplexCLM φ) = realDualToComplexCLM φ := by
    ext F
    have hre : unitIntervalReMap (unitIntervalConjMap F) = unitIntervalReMap F :=
      ContinuousMap.ext fun _ ↦ Complex.conj_re _
    have him : unitIntervalImMap (unitIntervalConjMap F) = - unitIntervalImMap F :=
      ContinuousMap.ext fun _ ↦ Complex.conj_im _
    rw [unitIntervalConjDual_apply, realDualToComplexCLM_apply, realDualToComplexCLM_apply,
      hre, him, map_neg]; apply Complex.ext <;> simp
  have hconj_retract {ψ : StrongDual ℂ C_C} (hψ : unitIntervalConjDual ψ = ψ) :
      realDualToComplexCLM (complexDualToRealCLM ψ) = ψ := by
    ext F
    have hF : F = unitIntervalOfRealMap (unitIntervalReMap F) +
        Complex.I • unitIntervalOfRealMap (unitIntervalImMap F) := by
      ext x; change F x = ((F x).re : ℂ) + Complex.I * ((F x).im : ℂ)
      exact (Complex.re_add_im (F x)).symm.trans (by ring)
    have hreal (f : C_R) : ((ψ (unitIntervalOfRealMap f)).re : ℂ) = ψ (unitIntervalOfRealMap f) :=
      Complex.ext rfl <| by
        simp only [Complex.ofReal_im]; symm; rw [← Complex.conj_eq_iff_im]
        have hcc : unitIntervalConjMap (unitIntervalOfRealMap f) = unitIntervalOfRealMap f :=
          ContinuousMap.ext fun x ↦ Complex.conj_ofReal (f x)
        have h1 := DFunLike.congr_fun hψ (unitIntervalOfRealMap f)
        rwa [unitIntervalConjDual_apply, hcc] at h1
    conv_rhs => rw [hF]
    rw [map_add, map_smul, smul_eq_mul, realDualToComplexCLM_apply,
      complexDualToRealCLM_apply, complexDualToRealCLM_apply, hreal, hreal]
  let P_R : StrongDual ℝ C_R →L[ℝ] StrongDual ℝ C_R :=
    complexDualToRealCLM.comp ((P_C.restrictScalars ℝ).comp realDualToComplexCLM)
  have hlift (φ : StrongDual ℝ C_R) :
      realDualToComplexCLM (P_R φ) = P_C (realDualToComplexCLM φ) := by
    apply hconj_retract; have h1 := hconj_comm (realDualToComplexCLM φ); rwa [hconj_fixed φ] at h1
  refine Submodule.isMIdeal_iff.mpr
    ⟨isClosed_unitIntervalVanishingSubmodule ℝ, Submodule.isLSummand_iff.mpr ⟨P_R, ?_, ?_⟩⟩
  · rw [NormedSpace.isLProjection_iff]; refine ⟨?_, fun φ ↦ ?_⟩
    · ext φ f
      have hid := DFunLike.congr_fun hP_C.mul_self (realDualToComplexCLM φ)
      change P_C (P_C _) = P_C _ at hid
      change complexDualToRealCLM (P_C (realDualToComplexCLM (P_R φ))) f = P_R φ f
      rw [hlift, hid]; rfl
    · have hsub : (1 - P_R) φ = complexDualToRealCLM ((1 - P_C) (realDualToComplexCLM φ)) := by
        change φ - P_R φ =
          complexDualToRealCLM (realDualToComplexCLM φ - P_C (realDualToComplexCLM φ))
        rw [map_sub, complexDualToRealCLM_realDualToComplexCLM]; rfl
      have hle : ‖φ‖ ≤ ‖P_R φ‖ + ‖(1 - P_R) φ‖ :=
        calc ‖φ‖ = ‖P_R φ + (1 - P_R) φ‖ := by congr 1; change φ = P_R φ + (φ - P_R φ); abel
          _ ≤ ‖P_R φ‖ + ‖(1 - P_R) φ‖ := norm_add_le _ _
      have hge1 : ‖P_R φ‖ ≤ ‖P_C (realDualToComplexCLM φ)‖ :=
        (complexDualToRealCLM.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
          (LinearMap.mkContinuous_norm_le _ zero_le_one _))
      have hge2 : ‖(1 - P_R) φ‖ ≤ ‖(1 - P_C) (realDualToComplexCLM φ)‖ := by
        rw [hsub]; exact (complexDualToRealCLM.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
      change ‖φ‖ = ‖P_R φ‖ + ‖(1 - P_R) φ‖
      exact le_antisymm hle <| (add_le_add hge1 hge2).trans_eq
        ((hP_C.norm_eq (realDualToComplexCLM φ)).symm.trans (norm_realDualToComplexFun φ))
  · ext φ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonalBilin,
      LinearMap.flip_apply, topDualPairing_apply]
    constructor
    · rintro ⟨η, rfl⟩ f hf
      have hfC : unitIntervalOfRealMap f ∈ J_C := fun x hx ↦ by
        change (f x : ℂ) = 0; rw [hf x hx, Complex.ofReal_zero]
      have hmem : P_C (realDualToComplexCLM η) ∈
          J_C.orthogonalBilin (topDualPairing ℂ C_C).flip := hP_range ▸ LinearMap.mem_range_self _ _
      rw [Submodule.mem_orthogonalBilin] at hmem
      have hz := hmem (unitIntervalOfRealMap f) hfC; change P_C _ _ = 0 at hz
      change (P_R η) f = 0; dsimp [P_R]; rw [complexDualToRealCLM_apply, hz, Complex.zero_re]
    · intro hφ
      have hφC : realDualToComplexCLM φ ∈ J_C.orthogonalBilin (topDualPairing ℂ C_C).flip := by
        rw [Submodule.mem_orthogonalBilin]; intro F hF
        have hreF : unitIntervalReMap F ∈ J_R := fun x hx ↦ by
          change (F x).re = 0; rw [hF x hx, Complex.zero_re]
        have himF : unitIntervalImMap F ∈ J_R := fun x hx ↦ by
          change (F x).im = 0; rw [hF x hx, Complex.zero_im]
        change realDualToComplexCLM φ F = 0
        rw [realDualToComplexCLM_apply, hφ _ hreF, hφ _ himF]; simp
      rw [← hP_range, LinearMap.mem_range] at hφC; obtain ⟨ξ, hξ⟩ := hφC
      have hid := DFunLike.congr_fun hP_C.mul_self ξ
      change P_C (P_C ξ) = P_C ξ at hid; rw [show P_C ξ = realDualToComplexCLM φ from hξ] at hid
      exact ⟨φ, by dsimp [P_R]; rw [hid, complexDualToRealCLM_realDualToComplexCLM]⟩

private def ringHomCMap {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖) (f : C(Set.Icc (0 : ℝ) 1, 𝕜₀)) :
    C(Set.Icc (0 : ℝ) 1, 𝕜) :=
  ⟨fun x ↦ e (f x), (AddMonoidHomClass.isometry_of_norm e he).continuous.comp f.continuous⟩

private lemma norm_ringHomCMap {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖) (f : C(Set.Icc (0 : ℝ) 1, 𝕜₀)) :
    ‖ringHomCMap e he f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
  · change ‖e (f x)‖ ≤ ‖f‖; rw [he]; exact ContinuousMap.norm_coe_le_norm f x
  · rw [← he (f x)]; exact ContinuousMap.norm_coe_le_norm (ringHomCMap e he f) x

private noncomputable def ringHomDualMap {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (e' : 𝕜 →+* 𝕜₀) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖)
    (he' : ∀ d : 𝕜, ‖e' d‖ = ‖d‖) (hee' : ∀ d : 𝕜, e (e' d) = d)
    (φ : StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)) :
    StrongDual 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) :=
  LinearMap.mkContinuous
    { toFun g := e (φ (ringHomCMap e' he' g))
      map_add' g₁ g₂ := by
        have hadd : ringHomCMap e' he' (g₁ + g₂) =
            ringHomCMap e' he' g₁ + ringHomCMap e' he' g₂ :=
          ContinuousMap.ext fun x ↦ map_add e' (g₁ x) (g₂ x)
        rw [hadd, map_add, map_add]
      map_smul' d g := by
        have hsmul : ringHomCMap e' he' (d • g) = e' d • ringHomCMap e' he' g :=
          ContinuousMap.ext fun x ↦ map_mul e' d (g x)
        rw [hsmul, map_smul, smul_eq_mul, map_mul, hee']; rfl }
    ‖φ‖ fun g ↦ by
      change ‖e (φ (ringHomCMap e' he' g))‖ ≤ ‖φ‖ * ‖g‖
      rw [he]; exact (φ.le_opNorm _).trans_eq (by rw [norm_ringHomCMap])

private lemma ringHomDualMap_apply {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (e' : 𝕜 →+* 𝕜₀) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖)
    (he' : ∀ d : 𝕜, ‖e' d‖ = ‖d‖) (hee' : ∀ d : 𝕜, e (e' d) = d)
    (φ : StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)) (g : C(Set.Icc (0 : ℝ) 1, 𝕜)) :
    ringHomDualMap e e' he he' hee' φ g = e (φ (ringHomCMap e' he' g)) := rfl

private lemma ringHomDualMap_symm {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (e' : 𝕜 →+* 𝕜₀) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖)
    (he' : ∀ d : 𝕜, ‖e' d‖ = ‖d‖) (hee' : ∀ d : 𝕜, e (e' d) = d) (he'e : ∀ c : 𝕜₀, e' (e c) = c)
    (φ : StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)) :
    ringHomDualMap e' e he' he he'e (ringHomDualMap e e' he he' hee' φ) = φ := by
  ext f
  have hcomp : ringHomCMap e' he' (ringHomCMap e he f) = f := ContinuousMap.ext fun x ↦ he'e (f x)
  rw [ringHomDualMap_apply, ringHomDualMap_apply, hcomp, he'e]

private lemma norm_ringHomDualMap {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (e' : 𝕜 →+* 𝕜₀) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖)
    (he' : ∀ d : 𝕜, ‖e' d‖ = ‖d‖) (hee' : ∀ d : 𝕜, e (e' d) = d) (he'e : ∀ c : 𝕜₀, e' (e c) = c)
    (φ : StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)) :
    ‖ringHomDualMap e e' he he' hee' φ‖ = ‖φ‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _) ?_
  calc ‖φ‖ = ‖ringHomDualMap e' e he' he he'e (ringHomDualMap e e' he he' hee' φ)‖ := by
        rw [ringHomDualMap_symm]
    _ ≤ ‖ringHomDualMap e e' he he' hee' φ‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private noncomputable def ringEquivProj {𝕜₀ 𝕜 : Type*} [RCLike 𝕜₀] [RCLike 𝕜]
    (e : 𝕜₀ →+* 𝕜) (e' : 𝕜 →+* 𝕜₀) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖)
    (he' : ∀ d : 𝕜, ‖e' d‖ = ‖d‖) (hee' : ∀ d : 𝕜, e (e' d) = d) (he'e : ∀ c : 𝕜₀, e' (e c) = c)
    (P₀ : StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀) →L[𝕜₀] StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀))
    (hP₀ : NormedSpace.IsLProjection (StrongDual 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)) P₀) :
    StrongDual 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) →L[𝕜] StrongDual 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) :=
  LinearMap.mkContinuous
    { toFun ψ := ringHomDualMap e e' he he' hee' (P₀ (ringHomDualMap e' e he' he he'e ψ))
      map_add' ψ₁ ψ₂ := by
        have hadd : ringHomDualMap e' e he' he he'e (ψ₁ + ψ₂) =
            ringHomDualMap e' e he' he he'e ψ₁ + ringHomDualMap e' e he' he he'e ψ₂ := by
          ext f; simp [ringHomDualMap_apply]
        rw [hadd, map_add]; ext g; simp [ringHomDualMap_apply]
      map_smul' d ψ := by
        have hsmul : ringHomDualMap e' e he' he he'e (d • ψ) =
            e' d • ringHomDualMap e' e he' he he'e ψ := by
          ext f; simp [ringHomDualMap_apply]
        rw [hsmul, map_smul]; ext g; simp [ringHomDualMap_apply, hee'] }
    1 fun ψ ↦ by
      rw [one_mul]
      change ‖ringHomDualMap e e' he he' hee' (P₀ (ringHomDualMap e' e he' he he'e ψ))‖ ≤ ‖ψ‖
      rw [norm_ringHomDualMap e e' he he' hee' he'e]
      exact ((P₀.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        hP₀.opNorm_le_one)).trans_eq (norm_ringHomDualMap e' e he' he he'e hee' ψ)

private lemma isMIdeal_unitIntervalVanishingSubmodule_of_ringHom {𝕜₀ 𝕜 : Type*}
    [RCLike 𝕜₀] [RCLike 𝕜] (e : 𝕜₀ →+* 𝕜) (e' : 𝕜 →+* 𝕜₀) (he : ∀ c : 𝕜₀, ‖e c‖ = ‖c‖)
    (he' : ∀ d : 𝕜, ‖e' d‖ = ‖d‖) (hee' : ∀ d : 𝕜, e (e' d) = d) (he'e : ∀ c : 𝕜₀, e' (e c) = c)
    (h₀ : (unitIntervalVanishingSubmodule 𝕜₀).IsMIdeal) :
    (unitIntervalVanishingSubmodule 𝕜).IsMIdeal := by
  obtain ⟨_, hLS₀⟩ := Submodule.isMIdeal_iff.mp h₀
  obtain ⟨P₀, hP₀, hP₀_range⟩ := Submodule.isLSummand_iff.mp hLS₀
  let F := ringHomDualMap e e' he he' hee'
  let R := ringHomDualMap e' e he' he he'e
  let P := ringEquivProj e e' he he' hee' he'e P₀ hP₀
  have hP_apply (ψ : StrongDual 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜)) : P ψ = F (P₀ (R ψ)) := rfl
  refine Submodule.isMIdeal_iff.mpr
    ⟨isClosed_unitIntervalVanishingSubmodule 𝕜, Submodule.isLSummand_iff.mpr ⟨P, ?_, ?_⟩⟩
  · rw [NormedSpace.isLProjection_iff]
    refine ⟨?_, fun ψ ↦ ?_⟩
    · ext ψ g; change (P (P ψ)) g = P ψ g
      rw [hP_apply, hP_apply]; dsimp only [F, R]; rw [ringHomDualMap_symm]
      have hid := DFunLike.congr_fun hP₀.mul_self (ringHomDualMap e' e he' he he'e ψ)
      change P₀ (P₀ _) = P₀ _ at hid; rw [hid]
    · have hsub : (1 - P) ψ = F ((1 - P₀) (R ψ)) := by
        ext g; change ψ g - F (P₀ (R ψ)) g = F (R ψ - P₀ (R ψ)) g
        have hinv : F (R ψ) g = ψ g := by dsimp only [F, R]; rw [ringHomDualMap_symm]
        rw [← hinv]
        change e ((R ψ) (ringHomCMap e' he' g)) - e ((P₀ (R ψ)) (ringHomCMap e' he' g)) =
          e ((R ψ - P₀ (R ψ)) (ringHomCMap e' he' g))
        rw [sub_apply, map_sub]
      change ‖ψ‖ = ‖P ψ‖ + ‖(1 - P) ψ‖
      have hpe := hP₀.norm_eq (R ψ)
      change ‖R ψ‖ = ‖P₀ (R ψ)‖ + ‖(1 - P₀) (R ψ)‖ at hpe
      rw [hsub, norm_ringHomDualMap e e' he he' hee' he'e, hP_apply,
        norm_ringHomDualMap e e' he he' hee' he'e, ← hpe,
        norm_ringHomDualMap e' e he' he he'e hee']
  · ext ψ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonalBilin,
      LinearMap.flip_apply, topDualPairing_apply]
    constructor
    · rintro ⟨η, rfl⟩ g hg
      have hmem0 : ringHomCMap e' he' g ∈ unitIntervalVanishingSubmodule 𝕜₀ :=
        fun x hx ↦ by change e' (g x) = 0; rw [hg x hx, map_zero]
      have hmem : P₀ (R η) ∈ (unitIntervalVanishingSubmodule 𝕜₀).orthogonalBilin
          (topDualPairing 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)).flip :=
        hP₀_range ▸ LinearMap.mem_range_self _ _
      rw [Submodule.mem_orthogonalBilin] at hmem
      have hz : P₀ (R η) (ringHomCMap e' he' g) = 0 := hmem _ hmem0
      change (P η) g = 0; rw [hP_apply, ringHomDualMap_apply, hz, map_zero]
    · intro hψ
      have hR_mem : R ψ ∈ (unitIntervalVanishingSubmodule 𝕜₀).orthogonalBilin
          (topDualPairing 𝕜₀ C(Set.Icc (0 : ℝ) 1, 𝕜₀)).flip := by
        rw [Submodule.mem_orthogonalBilin]; intro f hf
        have hf1 : ringHomCMap e he f ∈ unitIntervalVanishingSubmodule 𝕜 :=
          fun x hx ↦ by change e (f x) = 0; rw [hf x hx, map_zero]
        change R ψ f = 0; rw [ringHomDualMap_apply, hψ _ hf1, map_zero]
      rw [← hP₀_range, LinearMap.mem_range] at hR_mem; obtain ⟨ξ, hξ⟩ := hR_mem
      have hid := DFunLike.congr_fun hP₀.mul_self ξ
      change P₀ (P₀ ξ) = P₀ ξ at hid; rw [show P₀ ξ = R ψ from hξ] at hid
      exact ⟨ψ, by rw [hP_apply, hid]; dsimp only [F, R]; rw [ringHomDualMap_symm]⟩

private theorem isMIdeal_unitIntervalVanishingSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    (unitIntervalVanishingSubmodule 𝕜).IsMIdeal := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · let e := RCLike.realRingEquiv hI
    exact isMIdeal_unitIntervalVanishingSubmodule_of_ringHom e.symm.toRingHom e.toRingHom
      (fun r ↦ (RCLike.realLinearIsometryEquiv hI).symm.norm_map r)
      (fun c ↦ (RCLike.realLinearIsometryEquiv hI).norm_map c)
      e.symm_apply_apply e.apply_symm_apply isMIdeal_unitIntervalVanishingSubmodule_real
  · let e := RCLike.complexRingEquiv hI
    exact isMIdeal_unitIntervalVanishingSubmodule_of_ringHom e.symm.toRingHom e.toRingHom
      (fun z ↦ (RCLike.complexLinearIsometryEquiv hI).symm.norm_map z)
      (fun c ↦ (RCLike.complexLinearIsometryEquiv hI).norm_map c)
      e.symm_apply_apply e.apply_symm_apply isMIdeal_unitIntervalVanishingSubmodule_complex

private lemma unitIntervalVanishingSubmodule_ne_bot (𝕜 : Type*) [RCLike 𝕜] :
    unitIntervalVanishingSubmodule 𝕜 ≠ ⊥ := fun hbot ↦ by
  have h0 : unitIntervalRamp 𝕜 0 ∈ (⊥ : Submodule 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜)) := hbot ▸
    mem_unitIntervalVanishingSubmodule_iff.mpr fun _ hx ↦ unitIntervalRamp_apply_of_le 𝕜 0 hx
  rw [Submodule.mem_bot] at h0
  have hval : unitIntervalRamp 𝕜 0 ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 0 :=
    congrArg (fun g : C(Set.Icc (0 : ℝ) 1, 𝕜) ↦ g ⟨1, ⟨zero_le_one, le_rfl⟩⟩) h0
  change algebraMap ℝ 𝕜 (max 0 (min 1 ((((0 : ℕ) : ℝ) + 1) * (1 - 1 / 3)))) = 0 at hval
  have hre := (algebraMap ℝ 𝕜).injective (hval.trans (map_zero (algebraMap ℝ 𝕜)).symm)
  norm_num at hre

private lemma unitIntervalVanishingSubmodule_ne_top (𝕜 : Type*) [RCLike 𝕜] :
    unitIntervalVanishingSubmodule 𝕜 ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : C(Set.Icc (0 : ℝ) 1, 𝕜)) ∈ unitIntervalVanishingSubmodule 𝕜 :=
    htop ▸ Submodule.mem_top
  exact one_ne_zero
    (mem_unitIntervalVanishingSubmodule_iff.mp h1 ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (by norm_num))

/-- Concrete separation in `C([0, 1], ℝ)`: `unitIntervalVanishingSubmodule ℝ` is a nonzero,
proper Banach-space `M`-ideal (`Submodule.IsMIdeal`), yet `unitIntervalVanishingIdeal` fails to
be a ring `M`-ideal (`IsMIdeal`). -/
theorem isBanachMIdeal_and_not_isRingMIdeal_unitIntervalVanishingIdeal :
    (unitIntervalVanishingSubmodule ℝ).IsMIdeal ∧
      unitIntervalVanishingSubmodule ℝ ≠ ⊥ ∧
      unitIntervalVanishingSubmodule ℝ ≠ ⊤ ∧
      ¬ IsMIdeal unitIntervalVanishingIdeal :=
  ⟨isMIdeal_unitIntervalVanishingSubmodule ℝ,
   unitIntervalVanishingSubmodule_ne_bot ℝ,
   unitIntervalVanishingSubmodule_ne_top ℝ,
   isClosed_and_not_isMIdeal_unitIntervalVanishingIdeal.2.2.2⟩

/-- Concrete separation in `C([0, 1], ℂ)`: `unitIntervalVanishingSubmoduleComplex` is a nonzero,
proper Banach-space `M`-ideal (`Submodule.IsMIdeal`), yet `unitIntervalVanishingIdealComplex` fails
to be a ring `M`-ideal (`IsMIdeal`). -/
theorem isBanachMIdeal_and_not_isRingMIdeal_unitIntervalVanishingIdealComplex :
    unitIntervalVanishingSubmoduleComplex.IsMIdeal ∧
      unitIntervalVanishingSubmoduleComplex ≠ ⊥ ∧
      unitIntervalVanishingSubmoduleComplex ≠ ⊤ ∧
      ¬ IsMIdeal unitIntervalVanishingIdealComplex := by
  refine ⟨isMIdeal_unitIntervalVanishingSubmodule ℂ,
    unitIntervalVanishingSubmodule_ne_bot ℂ,
    unitIntervalVanishingSubmodule_ne_top ℂ, fun hm ↦ ?_⟩
  have hne_bot_id : unitIntervalVanishingIdealComplex ≠ ⊥ := fun hbot ↦
    unitIntervalVanishingSubmodule_ne_bot ℂ <| Submodule.ext fun f ↦ by
      simp only [Submodule.mem_bot, mem_unitIntervalVanishingSubmodule_iff,
        ← mem_unitIntervalVanishingIdealComplex_iff, hbot, TwoSidedIdeal.mem_bot]
  have hd : Dense (ContinuousMap.setOfIdeal unitIntervalVanishingIdealComplex.asIdeal) :=
    (isEssential_continuousMap_iff_dense_setOfIdeal hne_bot_id).mp
      ((isMIdeal_continuousMap_unitInterval_iff hne_bot_id).mp hm)
  obtain ⟨z, hzW, hzU⟩ := hd.inter_open_nonempty {x : Set.Icc (0 : ℝ) 1 | x.1 < 1 / 3}
    (isOpen_lt continuous_subtype_val continuous_const)
    ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, by change (0 : ℝ) < 1 / 3; norm_num⟩
  obtain ⟨g, hgI, hgz⟩ := ContinuousMap.mem_setOfIdeal.mp hzU
  exact hgz (mem_unitIntervalVanishingIdealComplex_iff.mp (mem_asIdeal.mp hgI) z
    (le_of_lt (hzW : z.1 < 1 / 3)))

/-- Two-sided ideal of finitely supported sequences inside `ℓ^∞(ℕ, 𝕜) = lp (fun _ : ℕ ↦ 𝕜) ⊤`. -/
noncomputable def finitelySupportedLpIdeal (𝕜 : Type*) [RCLike 𝕜] :
    TwoSidedIdeal (lp (fun _ : ℕ ↦ 𝕜) ⊤) :=
  TwoSidedIdeal.mk' {f : lp (fun _ : ℕ ↦ 𝕜) ⊤ | (Function.support (⇑f)).Finite}
    (by
      change (Function.support (⇑(0 : lp (fun _ : ℕ ↦ 𝕜) ⊤))).Finite
      rw [lp.coeFn_zero, Function.support_zero]; exact Set.finite_empty)
    (fun {f g} hf hg ↦ (hf.union hg).subset (Function.support_add ⇑f ⇑g))
    (fun {f} hf ↦ by
      change (Function.support (⇑(-f))).Finite; rwa [lp.coeFn_neg, Function.support_neg])
    (fun {a f} hf ↦ hf.subset (Function.support_mul_subset_right ⇑a ⇑f))
    (fun {f b} hf ↦ hf.subset (Function.support_mul_subset_left ⇑f ⇑b))

/-- Explicit carrier formula for `finitelySupportedLpIdeal`. -/
theorem finitelySupportedLpIdeal_def (𝕜 : Type*) [RCLike 𝕜] :
    (finitelySupportedLpIdeal 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) =
      {f : lp (fun _ : ℕ ↦ 𝕜) ⊤ | (Function.support (⇑f)).Finite} := by
  rw [finitelySupportedLpIdeal, coe_mk']

/-- Membership characterization for `finitelySupportedLpIdeal`. -/
@[grind =]
theorem mem_finitelySupportedLpIdeal_iff {𝕜 : Type*} [RCLike 𝕜] {f : lp (fun _ : ℕ ↦ 𝕜) ⊤} :
    f ∈ finitelySupportedLpIdeal 𝕜 ↔ (Function.support (⇑f)).Finite := by
  rw [← SetLike.mem_coe, finitelySupportedLpIdeal_def]; rfl

/-- `finitelySupportedLpIdeal 𝕜` is an essential two-sided ideal of `ℓ^∞(ℕ, 𝕜)`. -/
theorem isEssential_finitelySupportedLpIdeal (𝕜 : Type*) [RCLike 𝕜] :
    IsEssential (finitelySupportedLpIdeal 𝕜) := by
  have hsingle_mem :
      ∀ n : ℕ, lp.single (E := fun _ : ℕ ↦ 𝕜) ⊤ n (1 : 𝕜) ∈ finitelySupportedLpIdeal 𝕜 :=
    fun n ↦ mem_finitelySupportedLpIdeal_iff.mpr <| (Set.finite_singleton n).subset fun m hm ↦
      by_contra fun hmn ↦ hm (lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) ⊤ n (1 : 𝕜) hmn)
  refine isEssential_def.mpr ⟨fun hbot ↦ ?_, fun I hI ↦ ?_⟩
  · have h0 : lp.single (E := fun _ : ℕ ↦ 𝕜) ⊤ 0 (1 : 𝕜) ∈
        (⊥ : TwoSidedIdeal (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := hbot ▸ hsingle_mem 0
    rw [mem_bot] at h0
    have hval : lp.single (E := fun _ : ℕ ↦ 𝕜) ⊤ 0 (1 : 𝕜) 0 = 0 :=
      congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) ⊤ ↦ f 0) h0
    rw [lp.single_apply_self] at hval; exact one_ne_zero hval
  · obtain ⟨g, hgI, hg0⟩ := exists_ne_zero_of_ne_bot hI
    have ⟨n, hgn⟩ : ∃ n : ℕ, g n ≠ 0 := by by_contra! hall; exact hg0 (lp.ext (funext hall))
    let e := lp.single (E := fun _ : ℕ ↦ 𝕜) ⊤ n (1 : 𝕜)
    intro hbot
    have heg0 : e * g ∈ (⊥ : TwoSidedIdeal (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := hbot ▸
      (⟨(finitelySupportedLpIdeal 𝕜).mul_mem_right e g (hsingle_mem n),
        I.mul_mem_left e g hgI⟩ : e * g ∈ finitelySupportedLpIdeal 𝕜 ⊓ I)
    rw [mem_bot] at heg0
    have hval : e n * g n = 0 := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) ⊤ ↦ f n) heg0
    rw [lp.single_apply_self, one_mul] at hval; exact hgn hval

/-- `finitelySupportedLpIdeal 𝕜` is a ring `M`-ideal of `ℓ^∞(ℕ, 𝕜)`. -/
theorem isMIdeal_finitelySupportedLpIdeal (𝕜 : Type*) [RCLike 𝕜] :
    IsMIdeal (finitelySupportedLpIdeal 𝕜) :=
  (isEssential_finitelySupportedLpIdeal 𝕜).isMIdeal

/-- `finitelySupportedLpIdeal 𝕜` is not norm-closed in `ℓ^∞(ℕ, 𝕜)`. -/
theorem not_isClosed_finitelySupportedLpIdeal (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsClosed (finitelySupportedLpIdeal 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := by
  intro hclosed
  have hnorm_inv : ∀ n : ℕ, ‖(algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹‖ = ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have hf_mem : Memℓp (fun n : ℕ ↦ (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹) ⊤ :=
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only; rw [hnorm_inv n]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  let f : lp (fun _ : ℕ ↦ 𝕜) ⊤ := ⟨fun n ↦ (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹, hf_mem⟩
  have hf_cl : f ∈ closure (finitelySupportedLpIdeal 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) := by
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have htrunc_mem :
        Memℓp (fun n : ℕ ↦ if n < N then (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹ else 0) ⊤ :=
      memℓp_infty ⟨1, by
        rintro _ ⟨n, rfl⟩; dsimp only; split_ifs
        · rw [hnorm_inv n]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        · rw [norm_zero]; exact zero_le_one⟩
    let fN : lp (fun _ : ℕ ↦ 𝕜) ⊤ :=
      ⟨fun n ↦ if n < N then (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹ else 0, htrunc_mem⟩
    have hfN_ideal : fN ∈ finitelySupportedLpIdeal 𝕜 :=
      mem_finitelySupportedLpIdeal_iff.mpr <| (Set.finite_lt_nat N).subset fun n hn ↦ by
        rw [Set.mem_ofPred_eq]; by_contra hlt; apply hn
        change (if n < N then _ else 0) = 0; rw [ite_eq_right_iff]; exact fun h ↦ absurd h hlt
    refine ⟨fN, hfN_ideal, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖f - fN‖ ≤ ((N : ℝ) + 1)⁻¹ := lp.norm_le_of_forall_le (by positivity) fun n ↦ by
      change ‖f n - fN n‖ ≤ ((N : ℝ) + 1)⁻¹
      by_cases hlt : n < N
      · rw [show f n - fN n = 0 by
          change (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹ - (if n < N then _ else 0) = 0; simp [hlt],
          norm_zero]; positivity
      · rw [show f n - fN n = (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹ by
          change (algebraMap ℝ 𝕜 ((n : ℝ) + 1))⁻¹ - (if n < N then _ else 0) = _; simp [hlt],
          hnorm_inv n]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (not_lt.mp hlt) 1)
    exact hle.trans_lt (by rw [inv_lt_comm₀ (by positivity) hε, ← one_div]; linarith)
  have hf_ideal : f ∈ finitelySupportedLpIdeal 𝕜 := by
    rwa [← SetLike.mem_coe, ← hclosed.closure_eq]
  have hsupp_univ : Function.support (⇑f) = Set.univ := Set.ext fun _ ↦
    ⟨fun _ ↦ trivial, fun _ ↦ inv_ne_zero (RCLike.ofReal_ne_zero.mpr (by positivity))⟩
  exact Set.infinite_univ (hsupp_univ ▸ mem_finitelySupportedLpIdeal_iff.mp hf_ideal)

/-- Converse separation in `ℓ^∞(ℕ, 𝕜)`: `finitelySupportedLpIdeal 𝕜` is essential and a ring
`M`-ideal of `ℓ^∞(ℕ, 𝕜)`, yet is not norm-closed. -/
theorem isEssential_and_isMIdeal_and_not_isClosed_finitelySupportedLpIdeal
    (𝕜 : Type*) [RCLike 𝕜] :
    IsEssential (finitelySupportedLpIdeal 𝕜) ∧
      IsMIdeal (finitelySupportedLpIdeal 𝕜) ∧
      ¬ IsClosed (finitelySupportedLpIdeal 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) :=
  ⟨isEssential_finitelySupportedLpIdeal 𝕜,
   isMIdeal_finitelySupportedLpIdeal 𝕜,
   not_isClosed_finitelySupportedLpIdeal 𝕜⟩

/-- Banach-space `𝕜`-submodule of finitely supported sequences inside
`ℓ^∞(ℕ, 𝕜) = lp (fun _ : ℕ ↦ 𝕜) ⊤`. -/
def finitelySupportedLpSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ⊤) where
  carrier := {f : lp (fun _ : ℕ ↦ 𝕜) ⊤ | (Function.support (⇑f)).Finite}
  zero_mem' := by
    change (Function.support (⇑(0 : lp (fun _ : ℕ ↦ 𝕜) ⊤))).Finite
    rw [lp.coeFn_zero, Function.support_zero]; exact Set.finite_empty
  add_mem' {f g} hf hg := by
    change (Function.support (⇑(f + g))).Finite
    rw [lp.coeFn_add]
    exact (hf.union hg).subset (Function.support_add ⇑f ⇑g)
  smul_mem' c {f} hf := by
    change (Function.support (⇑(c • f))).Finite
    rw [lp.coeFn_smul]
    exact hf.subset (Function.support_smul_subset_right (fun _ : ℕ ↦ c) ⇑f)

/-- Membership characterization for `finitelySupportedLpSubmodule`. -/
@[grind =]
theorem mem_finitelySupportedLpSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    {f : lp (fun _ : ℕ ↦ 𝕜) ⊤} :
    f ∈ finitelySupportedLpSubmodule 𝕜 ↔ (Function.support (⇑f)).Finite :=
  Iff.rfl

/-- Converse Banach-space vs ring `M`-ideal separation in `ℓ^∞(ℕ, 𝕜)`: `finitelySupportedLpIdeal 𝕜`
is essential and a ring `M`-ideal (`IsMIdeal`), yet `finitelySupportedLpSubmodule 𝕜` is not a
Banach-space `M`-ideal (`Submodule.IsMIdeal`). -/
theorem isEssential_and_isMIdeal_and_not_banachMIdeal_finitelySupportedLpIdeal
    (𝕜 : Type*) [RCLike 𝕜] :
    IsEssential (finitelySupportedLpIdeal 𝕜) ∧
      IsMIdeal (finitelySupportedLpIdeal 𝕜) ∧
      ¬ (finitelySupportedLpSubmodule 𝕜).IsMIdeal :=
  ⟨isEssential_finitelySupportedLpIdeal 𝕜,
   isMIdeal_finitelySupportedLpIdeal 𝕜,
   fun hm ↦ not_isClosed_finitelySupportedLpIdeal 𝕜 <| by
     have hcoe : (finitelySupportedLpIdeal 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) =
         (finitelySupportedLpSubmodule 𝕜 : Set (lp (fun _ : ℕ ↦ 𝕜) ⊤)) :=
       Set.ext fun _ ↦ mem_finitelySupportedLpIdeal_iff.trans
         mem_finitelySupportedLpSubmodule_iff.symm
     exact hcoe ▸ (Submodule.isMIdeal_iff.mp hm).1⟩

private theorem zeroLocus_fromIdeal_idealOfSet_unitInterval
    {U : Set (Set.Icc (0 : ℝ) 1)} (hU : IsOpen U) :
    zeroLocus (TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet ℝ U)) = Uᶜ := by
  rw [zeroLocus_eq_compl_setOfIdeal]
  have hEq : (TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet ℝ U)).asIdeal =
      ContinuousMap.idealOfSet ℝ U :=
    Ideal.ext fun _ ↦ by rw [mem_asIdeal, mem_fromIdeal_comm]
  rw [hEq, ContinuousMap.setOfIdeal_ofSet_of_isOpen ℝ hU]

/-- **Failure of Countable Intersection Closure in `C([0, 1], ℝ)`**: there exists a countable
family `J : ℕ → TwoSidedIdeal C([0, 1], ℝ)` of essential ring `M`-ideals whose intersection
`⨅ n, J n` is not a ring `M`-ideal. -/
theorem exists_countable_isMIdeal_iInf_not_isMIdeal_unitInterval :
    ∃ J : ℕ → TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ n : ℕ, IsEssential (J n) ∧ IsMIdeal (J n)) ∧ ¬ IsMIdeal (⨅ n, J n) := by
  let S : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 ≤ 1 / 2 ∧ ∃ q : ℚ, (q : ℝ) = x.1}
  have : Countable S := Function.Injective.countable (f := fun x : S ↦ Classical.choose x.2.2)
    fun x y hxy ↦ Subtype.ext <| Subtype.ext <| by
      dsimp only at hxy; rw [← Classical.choose_spec x.2.2, ← Classical.choose_spec y.2.2, hxy]
  have : Nonempty S := ⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, by norm_num, 0, Rat.cast_zero⟩⟩
  obtain ⟨r, hr⟩ := exists_surjective_nat S
  let E : ℕ → Set (Set.Icc (0 : ℝ) 1) :=
    fun n ↦ (fun k ↦ (r k).1) '' {k : ℕ | k < n + 1}
  have hE_fin : ∀ n, (E n).Finite := fun n ↦ (Set.finite_lt_nat (n + 1)).image _
  have hE_closed : ∀ n, IsClosed (E n) := fun n ↦ (hE_fin n).isClosed
  have hE_int : ∀ n, interior (E n) = ∅ := fun n ↦ by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hsing : ({x} : Set (Set.Icc (0 : ℝ) 1)) = interior (E n) ∩ (E n \ {x})ᶜ :=
      Set.ext fun y ↦
        ⟨fun hy ↦ ⟨hy ▸ hx, fun ⟨_, hne⟩ ↦ hne hy⟩,
         fun ⟨hy_int, hy_not⟩ ↦ by_contra fun hne ↦ hy_not ⟨interior_subset hy_int, hne⟩⟩
    have hopen : IsOpen ({x} : Set (Set.Icc (0 : ℝ) 1)) :=
      hsing ▸ isOpen_interior.inter ((hE_fin n).subset Set.sdiff_subset).isClosed.isOpen_compl
    exact not_isOpen_singleton_unitInterval x hopen
  let J : ℕ → TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun n ↦ TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet ℝ (E n)ᶜ)
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hmem_J (n : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : f ∈ J n ↔ ∀ x ∈ E n, f x = 0 := by
    rw [mem_fromIdeal_comm, ContinuousMap.mem_idealOfSet, compl_compl]
  have hJ_ess : ∀ n, IsEssential (J n) ∧ IsMIdeal (J n) := fun n ↦ by
    have hx₁ : x₁ ∈ (E n)ᶜ := fun ⟨k, _, hkx⟩ ↦ by
      have hval : (1 : ℝ) = (r k).1.1 := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ z.1) hkx.symm
      linarith [(r k).2.1, hval]
    obtain ⟨u, hu_mem, hu_one⟩ :=
      exists_mem_idealOfSet_apply_eq_one ℝ (hE_closed n).isOpen_compl hx₁
    have hJn_ne : J n ≠ ⊥ := fun hbot ↦ by
      have hu0 : u ∈ (⊥ : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ)) :=
        hbot ▸ mem_fromIdeal_comm.mpr hu_mem
      rw [mem_bot] at hu0
      exact one_ne_zero (hu_one ▸ congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g x₁) hu0)
    have hJn_ess : IsEssential (J n) := by
      rw [isEssential_continuousMap_iff_interior_zeroLocus_eq_empty hJn_ne,
        zeroLocus_fromIdeal_idealOfSet_unitInterval (hE_closed n).isOpen_compl,
        compl_compl, hE_int n]
    exact ⟨hJn_ess, hJn_ess.isMIdeal⟩
  let J₀ : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ) :=
    TwoSidedIdeal.fromIdeal (ContinuousMap.idealOfSet ℝ {x : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < x.1})
  have hmem_J₀ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
      f ∈ J₀ ↔ ∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ 1 / 2 → f x = 0 := by
    rw [mem_fromIdeal_comm, ContinuousMap.mem_idealOfSet]
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hiInf_eq : (⨅ n, J n) = J₀ := by
    ext f
    rw [TwoSidedIdeal.mem_iInf, hmem_J₀]
    refine ⟨fun hf x hx_le ↦ ?_, fun hf n ↦ (hmem_J n f).mpr fun x ⟨k, _, hkx⟩ ↦ ?_⟩
    · have hS_zero : ∀ y ∈ S, f y = 0 := fun y hy ↦ by
        obtain ⟨n, hn⟩ := hr ⟨y, hy⟩
        exact (hmem_J n f).mp (hf n) y ⟨n, Nat.lt_succ_self n, congrArg Subtype.val hn⟩
      by_contra hfx
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp f.continuous.continuousAt |f x| (abs_pos.mpr hfx)
      rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
      · exact hfx (hS_zero x ⟨hx_le, 0, by rw [Rat.cast_zero, ← hx0]⟩)
      · obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (max_lt hx_pos (sub_lt_self x.1 hδ_pos))
        have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := le_trans (le_max_left _ _) hq_gt.le
        have hq_le_one : (q : ℝ) ≤ 1 := hq_lt.le.trans x.2.2
        let y : Set.Icc (0 : ℝ) 1 := ⟨(q : ℝ), ⟨hq_nonneg, hq_le_one⟩⟩
        have hyS : y ∈ S := ⟨hq_lt.le.trans hx_le, q, rfl⟩
        have hdist_yx : dist y x < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hq_lt)]
          linarith [le_max_right (0 : ℝ) (x.1 - δ), hq_gt]
        have hdist_fy : dist (f y) (f x) < |f x| := hδ hdist_yx
        rw [hS_zero y hyS, Real.dist_eq, zero_sub, abs_neg] at hdist_fy
        exact lt_irrefl _ hdist_fy
    · exact hkx ▸ hf (r k).1 (r k).2.1
  have hJ₀_ne : J₀ ≠ ⊥ := fun hbot ↦ by
    obtain ⟨u, hu_mem, hu_one⟩ := exists_mem_idealOfSet_apply_eq_one ℝ
      (isOpen_lt continuous_const continuous_subtype_val)
      (show x₁ ∈ {x : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < x.1} by
        change (1 / 2 : ℝ) < 1; norm_num)
    have hu0 : u ∈ (⊥ : TwoSidedIdeal C(Set.Icc (0 : ℝ) 1, ℝ)) :=
      hbot ▸ mem_fromIdeal_comm.mpr hu_mem
    rw [mem_bot] at hu0
    exact one_ne_zero (hu_one ▸ congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g x₁) hu0)
  have hJ₀_not : ¬ IsMIdeal J₀ := fun hm ↦ by
    have hd : Dense (ContinuousMap.setOfIdeal J₀.asIdeal) :=
      (isEssential_continuousMap_iff_dense_setOfIdeal hJ₀_ne).mp
        ((isMIdeal_continuousMap_unitInterval_iff hJ₀_ne).mp hm)
    obtain ⟨z, hzW, hzU⟩ := hd.inter_open_nonempty {x : Set.Icc (0 : ℝ) 1 | x.1 < 1 / 2}
      (isOpen_lt continuous_subtype_val continuous_const)
      ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, by change (0 : ℝ) < 1 / 2; norm_num⟩
    obtain ⟨g, hgI, hgz⟩ := ContinuousMap.mem_setOfIdeal.mp hzU
    exact hgz ((hmem_J₀ g).mp (mem_asIdeal.mp hgI) z (le_of_lt (hzW : z.1 < 1 / 2)))
  exact ⟨J, hJ_ess, hiInf_eq ▸ hJ₀_not⟩

end BanachVsRingSeparation

end Papers.arxiv_2504_14829
