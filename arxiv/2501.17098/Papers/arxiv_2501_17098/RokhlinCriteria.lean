module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.PolishRokhlin
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.PartitionBackAndForth
public import Papers.arxiv_2501_17098.FraisseMeasure
public import Papers.arxiv_2501_17098.Ultrahomogeneous
public import Papers.arxiv_2501_17098.BalancedMatrices
public import Papers.arxiv_2501_17098.MatrixTopologyAndLifts

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Dynamical Criteria for the Rokhlin and Strong Rokhlin Properties

Formalizes the second half of Section 4 (`\label{sec:amalgam-1}`, lines 664–782) of Doucha,
Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`), connecting directedness and weak
amalgamation of the category `\mathcal{M}_V` (`BalancedPartMatrix V μ`)—and its cofinal
subcategory `\mathcal{C}_V` (`IsCyclePartMatrix`)—to the Rokhlin and strong Rokhlin properties of
`\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` (`MeasurePreservingHomeo μ`):

1. **Lemma 4.6 (`\label{le:IsoConjugate}`)**: `conj_mem_matrixCompatSet_of_hom`.
2. **Corollary 4.7 (`\label{cor:MM-compatible-nonempty}`)**: `matrixCompatSet_nonempty` (under the
   standing Section 4 hypothesis that `μ` is good with `clopenValuesSet μ = V`).
3. **Realizing Fraïssé chains**: `exists_isRealizingFraisseChain`.
4. **Theorem 4.8 (`\label{th:Dense}`)**: `isDirectedCat_balancedPartMatrix_iff_hasRokhlinProperty`.
5. **Theorem 4.9 (`\label{th:CAMImpliesNonMeager}`)**:
   `exists_nonmeager_conjugacyClass_of_hasWeakAmalgamation`.
6. **Corollary 4.10 (`\label{co:Directed&CAMImpliesNonMeager}`)**:
   `hasStrongRokhlinProperty_of_isDirectedCat_and_hasWeakAmalgamation`.
7. **Subcategory reductions to `\mathcal{C}_V`**: `isDirectedCat_balancedPartMatrix_of_cycle` and
   `hasWeakAmalgamation_balancedPartMatrix_of_cycle_cofinal`.

-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

section PrivateHelpers

private lemma nnreal_sum_eq_of_ennreal_eq {ι : Type*} (s : Finset ι) (a : ℝ≥0) (f : ι → ℝ≥0)
    (h : (a : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞)) : (a : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  have h1 : (a : ℝ≥0∞) = ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) := by simpa using h
  simpa [NNReal.coe_sum] using congrArg NNReal.toReal (ENNReal.coe_inj.mp h1)

private lemma homeo_image_eq_symm_preimage (φ : CantorSpace ≃ₜ CantorSpace) (s : Set CantorSpace) :
    (φ : CantorSpace → CantorSpace) '' s = φ.symm ⁻¹' s := by
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hys, rfl⟩; simpa using hys, fun hx ↦ ⟨φ.symm x, hx, φ.apply_symm_apply x⟩⟩

private lemma homeo_symm_image_eq_preimage (φ : CantorSpace ≃ₜ CantorSpace) (s : Set CantorSpace) :
    (φ.symm : CantorSpace → CantorSpace) '' s = φ ⁻¹' s :=
  homeo_image_eq_symm_preimage φ.symm s

private lemma isClopen_homeo_image (φ : CantorSpace ≃ₜ CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) :
    IsClopen ((φ : CantorSpace → CantorSpace) '' (U : Set CantorSpace)) := by
  rw [homeo_image_eq_symm_preimage]; exact U.isClopen.preimage φ.symm.continuous

private lemma clopenPartition_meas_pos {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (P : ClopenPartition) (p : P.cells) : 0 < ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  have hne0 := hfull.open_pos _ p.1.isClopen.isOpen (P.nonempty_cells p.1 p.2)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))

private lemma sum_clopenPartition_meas_eq_one (P : ClopenPartition)
    (μ : ProbabilityMeasure CantorSpace) :
    (∑ p : P.cells, ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ)) = 1 := by
  have hunion := measure_biUnion_finset (μ := (μ : Measure CantorSpace)) P.pairwiseDisjoint
    (fun p _ ↦ p.isClopen.isClosed.measurableSet)
  rw [P.iUnion_eq_univ, measure_univ] at hunion
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hunion
  rw [Finset.sum_coe_sort P.cells (fun p ↦ ((μ (p : Set CantorSpace) : ℝ≥0) : ℝ))]
  exact (nnreal_sum_eq_of_ennreal_eq P.cells 1 (fun p ↦ μ (p : Set CantorSpace)) hunion).symm

private lemma measure_clopen_eq_sum_cells {μ : ProbabilityMeasure CantorSpace}
    (Q : ClopenPartition) (U : TopologicalSpace.Clopens CantorSpace) :
    ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) =
      ∑ q : Q.cells, ((μ ((U : Set CantorSpace) ∩ (q.1 : Set CantorSpace)) : ℝ≥0) : ℝ) := by
  have hmeas : (μ : Measure CantorSpace) (U : Set CantorSpace) =
      ∑ q ∈ Q.cells, (μ : Measure CantorSpace) ((U : Set CantorSpace) ∩ (q : Set CantorSpace)) := by
    conv_lhs =>
      rw [show (U : Set CantorSpace) =
            ⋃ q ∈ Q.cells, ((U : Set CantorSpace) ∩ (q : Set CantorSpace))
          by rw [← inter_iUnion₂, Q.iUnion_eq_univ, inter_univ]]
    exact measure_biUnion_finset (fun _ hq₁ _ hq₂ hne ↦
        (Q.pairwiseDisjoint hq₁ hq₂ hne).mono inter_subset_right inter_subset_right)
      fun q _ ↦ U.isClopen.isClosed.measurableSet.inter q.isClopen.isClosed.measurableSet
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas
  rw [Finset.sum_coe_sort Q.cells
    (fun x ↦ ((μ ((U : Set CantorSpace) ∩ (x : Set CantorSpace)) : ℝ≥0) : ℝ))]
  exact nnreal_sum_eq_of_ennreal_eq Q.cells (μ (U : Set CantorSpace))
    (fun x ↦ μ ((U : Set CantorSpace) ∩ (x : Set CantorSpace))) hmeas

private noncomputable def mapClopenPartition (φ : CantorSpace ≃ₜ CantorSpace)
    (P : ClopenPartition) : ClopenPartition := by
  classical
  exact
    { cells := P.cells.image fun p : TopologicalSpace.Clopens CantorSpace ↦
        ⟨(φ : CantorSpace → CantorSpace) '' (p : Set CantorSpace), isClopen_homeo_image φ p⟩
      nonempty_cells := fun _ hc ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc; exact (P.nonempty_cells p hp).image _
      pairwiseDisjoint := fun _ hc₁ _ hc₂ hne ↦ by
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hc₂
        exact (P.pairwiseDisjoint hp₁ hp₂ fun h ↦ hne (by subst h; rfl)).image
          φ.injective.injOn (subset_univ _) (subset_univ _)
      iUnion_eq_univ := by
        ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
        obtain ⟨p, hxp, -⟩ := P.existsUnique_mem (φ.symm x)
        exact ⟨⟨_, isClopen_homeo_image φ p.1⟩, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩,
          ⟨φ.symm x, hxp, φ.apply_symm_apply x⟩⟩ }

private noncomputable def mapClopenPartitionEquiv (φ : CantorSpace ≃ₜ CantorSpace)
    (P : ClopenPartition) : P.cells ≃ (mapClopenPartition φ P).cells := by
  classical
  let mapCell : TopologicalSpace.Clopens CantorSpace → TopologicalSpace.Clopens CantorSpace :=
    fun p ↦ ⟨(φ : CantorSpace → CantorSpace) '' (p : Set CantorSpace), isClopen_homeo_image φ p⟩
  have hinj : Function.Injective mapCell := fun _ _ h ↦
    TopologicalSpace.Clopens.ext (φ.injective.image_injective (congrArg SetLike.coe h))
  exact
    { toFun := fun p ↦ ⟨mapCell p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun c ↦ ⟨(Finset.mem_image.mp (c.2 : c.1 ∈ P.cells.image mapCell)).choose,
        (Finset.mem_image.mp (c.2 : c.1 ∈ P.cells.image mapCell)).choose_spec.1⟩
      left_inv := fun p ↦ Subtype.ext <| hinj <|
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩)).choose_spec.2
      right_inv := fun c ↦
        Subtype.ext (Finset.mem_image.mp (c.2 : c.1 ∈ P.cells.image mapCell)).choose_spec.2 }

private lemma mapClopenPartitionEquiv_symm_coe (φ : CantorSpace ≃ₜ CantorSpace)
    (P : ClopenPartition) (c : (mapClopenPartition φ P).cells) :
    (c.1 : Set CantorSpace) =
      (φ : CantorSpace → CantorSpace) ''
        (((mapClopenPartitionEquiv φ P).symm c).1 : Set CantorSpace) :=
  congrArg (fun x : (mapClopenPartition φ P).cells ↦ (x.1 : Set CantorSpace))
    ((mapClopenPartitionEquiv φ P).apply_symm_apply c).symm

private lemma homeo_inter_row_sum {μ : ProbabilityMeasure CantorSpace}
    (f : MeasurePreservingHomeo μ) (Q : ClopenPartition) (q : Q.cells) :
    (∑ q' : Q.cells, ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)) = ((μ (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  let imgClopen : TopologicalSpace.Clopens CantorSpace :=
    ⟨(f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace), isClopen_homeo_image f.1 q.1⟩
  have h1 := measure_clopen_eq_sum_cells (μ := μ) Q imgClopen
  have hpres : (μ : Measure CantorSpace) (q.1 : Set CantorSpace) =
      (μ : Measure CantorSpace) (imgClopen : Set CantorSpace) := by
    have hmp := (mem_measurePreservingHomeo_iff.mp f.2).measure_preimage
      imgClopen.isClopen.isClosed.measurableSet.nullMeasurableSet
    rwa [show f.1 ⁻¹' (imgClopen : Set CantorSpace) = (q.1 : Set CantorSpace) from
      f.1.injective.preimage_image (q.1 : Set CantorSpace)] at hmp
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_inj] at hpres
  exact h1.symm.trans (congrArg NNReal.toReal hpres.symm)

private lemma homeo_inter_col_sum {μ : ProbabilityMeasure CantorSpace}
    (f : MeasurePreservingHomeo μ) (Q : ClopenPartition) (q' : Q.cells) :
    (∑ q : Q.cells, ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)) = ((μ (q'.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  let Q_img := mapClopenPartition f.1 Q; let eQ := mapClopenPartitionEquiv f.1 Q
  rw [measure_clopen_eq_sum_cells Q_img q'.1, ← eQ.sum_comp (fun x : Q_img.cells ↦
    ((μ ((q'.1 : Set CantorSpace) ∩ (x.1 : Set CantorSpace)) : ℝ≥0) : ℝ))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show ((eQ q).1 : Set CantorSpace) =
    (f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace) from rfl, inter_comm]

private lemma subdivide_clopenPartition {Q : ClopenPartition}
    {ι : Q.cells → Type*} [∀ q, Finite (ι q)]
    (part : ∀ q, ι q → TopologicalSpace.Clopens CantorSpace)
    (hne : ∀ q x, (part q x : Set CantorSpace).Nonempty)
    (hdisj : ∀ q, Pairwise (Disjoint on fun x ↦ (part q x : Set CantorSpace)))
    (hunion : ∀ q, (⋃ x, (part q x : Set CantorSpace)) = (q.1 : Set CantorSpace)) :
    ∃ (Q' : ClopenPartition) (e : Q'.cells ≃ Σ q : Q.cells, ι q) (π : Q'.Refines Q),
      (∀ a, (e.symm a).1 = part a.1 a.2) ∧ (∀ c, π.toFun c = (e c).1) := by
  classical
  have : ∀ q, Fintype (ι q) := fun q ↦ Fintype.ofFinite (ι q)
  let cell (a : Σ q : Q.cells, ι q) := part a.1 a.2
  have hsub : ∀ a, (cell a : Set CantorSpace) ⊆ (a.1.1 : Set CantorSpace) := fun a ↦ by
    dsimp only [cell]; rw [← hunion a.1]
    exact subset_iUnion (fun x : ι a.1 ↦ (part a.1 x : Set CantorSpace)) a.2
  have hdisj_all :
      Pairwise (Disjoint on fun a : Σ q : Q.cells, ι q ↦ (cell a : Set CantorSpace)) := by
    rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩ hne'
    by_cases hq : q₁ = q₂
    · subst hq; exact hdisj q₁ fun hx ↦ hne' (congrArg (Sigma.mk q₁) hx)
    · exact (Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hq)).mono (hsub _) (hsub _)
  have hinj : Function.Injective cell := fun a b h ↦ by
    by_contra hne'; have hd := hdisj_all hne'; dsimp only [onFun] at hd
    rw [h, disjoint_self, Set.bot_eq_empty] at hd
    obtain ⟨z, hz⟩ := hne b.1 b.2
    change z ∈ (cell b : Set CantorSpace) at hz; rw [hd] at hz; exact hz
  let Q' : ClopenPartition :=
    { cells := Finset.univ.image cell
      nonempty_cells := fun _ hc ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc; exact hne a.1 a.2
      pairwiseDisjoint := fun _ hc₁ _ hc₂ hne' ↦ by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hc₂
        exact hdisj_all fun h ↦ hne' (congrArg cell h)
      iUnion_eq_univ := by
        ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_iUnion, exists_prop,
          exists_exists_eq_and, mem_univ, iff_true]
        obtain ⟨q, hzq, -⟩ := Q.existsUnique_mem z; rw [← hunion q] at hzq
        obtain ⟨x, hzx⟩ := mem_iUnion.mp hzq; exact ⟨⟨q, x⟩, hzx⟩ }
  let e : Q'.cells ≃ Σ q : Q.cells, ι q :=
    { toFun := fun c ↦ (Finset.mem_image.mp c.2).choose
      invFun := fun a ↦ ⟨cell a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      left_inv := fun c ↦ Subtype.ext (Finset.mem_image.mp c.2).choose_spec.2
      right_inv := fun a ↦ hinj
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).choose_spec.2 }
  exact ⟨Q', e, { toFun := fun c ↦ (e c).1, subset := fun c ↦
    ((Finset.mem_image.mp c.2).choose_spec.2).symm ▸ hsub (e c) }, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma exists_clopen_subpartition_measure
    {μ : ProbabilityMeasure CantorSpace} (hsub : HasSubsetCondition μ)
    (U : TopologicalSpace.Clopens CantorSpace) :
    ∀ (m : ℕ) (_ : 0 < m) (w : Fin m → ℝ),
      (∀ i, w i ∈ clopenValuesSet μ ∧ 0 < w i) →
      (∑ i, w i = ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ)) →
      ∃ part : Fin m → TopologicalSpace.Clopens CantorSpace,
        (∀ i, (part i : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) ∧
        (⋃ i, (part i : Set CantorSpace)) = (U : Set CantorSpace) ∧
        (∀ i, ((μ (part i : Set CantorSpace) : ℝ≥0) : ℝ) = w i)
  | 0, hm, _, _, _ => absurd hm (Nat.not_lt_zero 0)
  | 1, _, w, hw, hsum => by
    have hw0 : ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) = w 0 := by rw [← hsum, Fin.sum_univ_one]
    have hUne : (U : Set CantorSpace).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hw0; linarith [(hw 0).2]
    refine ⟨fun _ ↦ U, fun _ ↦ hUne, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by ext x; simp, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0; exact hw0
  | m + 2, _, w, hw, hsum => by
    have hsplit : w 0 + ∑ j : Fin (m + 1), w j.succ = ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [← Fin.sum_univ_succ, hsum]
    have htail_pos : 0 < ∑ j : Fin (m + 1), w j.succ :=
      Finset.sum_pos (fun j _ ↦ (hw j.succ).2) Finset.univ_nonempty
    obtain ⟨A₀, hA₀⟩ := (hw 0).1
    obtain ⟨W₀, hW₀U, hW₀A₀⟩ := hsub A₀ U (by linarith)
    have hW₀_real : ((μ (W₀ : Set CantorSpace) : ℝ≥0) : ℝ) = w 0 := by rw [hW₀A₀, hA₀]
    have hW₀_ne : (W₀ : Set CantorSpace).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hW₀_real; linarith [(hw 0).2]
    let U₁ : TopologicalSpace.Clopens CantorSpace := U \ W₀
    have hU₁_real : ((μ (U₁ : Set CantorSpace) : ℝ≥0) : ℝ) = ∑ j : Fin (m + 1), w j.succ := by
      have hmeas_diff := measure_sdiff (μ := (μ : Measure CantorSpace)) hW₀U
        W₀.isClopen.isClosed.measurableSet.nullMeasurableSet (measure_ne_top _ _)
      simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas_diff
      rw [← ENNReal.coe_sub, ENNReal.coe_inj] at hmeas_diff
      have hle : μ (W₀ : Set CantorSpace) ≤ μ (U : Set CantorSpace) := by
        rw [hW₀A₀]; exact NNReal.coe_le_coe.mp (by linarith)
      have hr := congrArg NNReal.toReal hmeas_diff; rw [NNReal.coe_sub hle, hW₀_real] at hr
      dsimp only [U₁]; rw [TopologicalSpace.Clopens.coe_sdiff]; linarith
    obtain ⟨part_tail, hne_tail, hdisj_tail, hunion_tail, hmeas_tail⟩ :=
      exists_clopen_subpartition_measure hsub U₁ (m + 1) (Nat.succ_pos m)
        (fun j ↦ w j.succ) (fun j ↦ hw j.succ) hU₁_real.symm
    refine ⟨Fin.cases W₀ part_tail, fun i ↦ Fin.cases hW₀_ne hne_tail i, ?_, ?_,
      fun i ↦ Fin.cases hW₀_real hmeas_tail i⟩
    · intro i; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro j hij; revert hij; refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        exact disjoint_sdiff_self_right.mono_right (hunion_tail ▸ subset_iUnion _ j')
      · intro j hij; revert hij
        refine Fin.cases (fun _ ↦ ?_)
          (fun j' hij ↦ hdisj_tail fun h ↦ hij (congrArg Fin.succ h)) j
        exact (disjoint_sdiff_self_right.mono_right (hunion_tail ▸ subset_iUnion _ i')).symm
    · ext x; simp only [mem_iUnion]
      dsimp only [U₁] at hunion_tail; rw [TopologicalSpace.Clopens.coe_sdiff] at hunion_tail
      rw [← union_sdiff_cancel hW₀U, ← hunion_tail, mem_union, mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ by revert hi; exact Fin.cases Or.inl (fun i' hi ↦ Or.inr ⟨i', hi⟩) i,
        fun h ↦ h.elim (fun hx0 ↦ ⟨0, hx0⟩) (fun ⟨i', hxi'⟩ ↦ ⟨i'.succ, hxi'⟩)⟩

private lemma exists_clopenPartition_refines_clopenPartition (P : ClopenPartition) :
    ∃ N : ℕ, Nonempty ((cylinderPartition N).Refines P) := by
  classical
  choose nx hnx using fun p : P.cells ↦ exists_cylinderPartition_refines_clopen p.1
  let N : ℕ := Finset.univ.sup nx
  have hcell : ∀ c : (cylinderPartition N).cells,
      ∃ p : P.cells, (c.1 : Set CantorSpace) ⊆ (p.1 : Set CantorSpace) := by
    intro c; obtain ⟨x, hxc⟩ := (cylinderPartition N).nonempty_cells c.1 c.2
    obtain ⟨p, hxp, -⟩ := P.existsUnique_mem x; refine ⟨p, ?_⟩
    let ρ := cylinderPartition_refines_of_le (Finset.le_sup (f := nx) (Finset.mem_univ p))
    rcases hnx p (ρ.toFun c) with hsub | hdisj
    · exact (ρ.subset c).trans hsub
    · exact absurd hxp (Set.disjoint_left.mp hdisj (ρ.subset c hxc))
  choose toP htoP using hcell; exact ⟨N, ⟨⟨toP, htoP⟩⟩⟩

private noncomputable def balancedPartMatrixOfHomeo {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace} (hVμ : clopenValuesSet μ = V)
    (Q : ClopenPartition) (f : MeasurePreservingHomeo μ) : BalancedPartMatrix V μ where
  P := Q
  mat q q' :=
    ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
      (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ)
  mem_V q q' := hVμ ▸ apply_clopens_mem_clopenValuesSet μ
    (⟨(f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace),
      isClopen_homeo_image f.1 q.1⟩ ⊓ q'.1)
  isBalanced :=
    ⟨⟨fun _ _ ↦ NNReal.coe_nonneg _,
      fun q ↦ (homeo_inter_row_sum f Q q).trans (homeo_inter_col_sum f Q q).symm⟩,
     by simp_rw [Matrix.of_apply, homeo_inter_row_sum f Q, sum_clopenPartition_meas_eq_one Q μ]⟩
  compatible := homeo_inter_row_sum f Q

private lemma clopen_eq_biUnion_filter_of_refines {Q P : ClopenPartition} [DecidableEq P.cells]
    (π : Q.Refines P) (a : P.cells) :
    (a.1 : Set CantorSpace) =
      ⋃ q ∈ Finset.univ.filter (fun q : Q.cells ↦ π.toFun q = a), (q.1 : Set CantorSpace) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
  refine ⟨fun hxa ↦ ?_, fun ⟨q, hqa, hxq⟩ ↦ hqa ▸ π.subset q hxq⟩
  obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x; refine ⟨q, Subtype.ext ?_, hxq⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.pairwiseDisjoint (π.toFun q).2 a.2 hne) (π.subset q hxq) hxa

private lemma measure_inter_biUnion_filter {μ : ProbabilityMeasure CantorSpace}
    (f : MeasurePreservingHomeo μ) {Q : ClopenPartition}
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (p₁ : Q.cells → ι₁) (p₂ : Q.cells → ι₂) (a₁ : ι₁) (a₂ : ι₂) :
    ((μ (((f.1 : CantorSpace → CantorSpace) ''
        (⋃ q ∈ Finset.univ.filter (fun q : Q.cells ↦ p₁ q = a₁), (q.1 : Set CantorSpace))) ∩
        (⋃ q' ∈ Finset.univ.filter (fun q' : Q.cells ↦ p₂ q' = a₂),
          (q'.1 : Set CantorSpace))) : ℝ≥0) : ℝ) =
      ∑ q ∈ Finset.univ.filter (fun q : Q.cells ↦ p₁ q = a₁),
        ∑ q' ∈ Finset.univ.filter (fun q' : Q.cells ↦ p₂ q' = a₂),
          ((μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
            (q'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) := by
  let F₁ := Finset.univ.filter (fun q : Q.cells ↦ p₁ q = a₁)
  let F₂ := Finset.univ.filter (fun q' : Q.cells ↦ p₂ q' = a₂)
  have hinter : ((f.1 : CantorSpace → CantorSpace) '' (⋃ q ∈ F₁, (q.1 : Set CantorSpace))) ∩
      (⋃ q' ∈ F₂, (q'.1 : Set CantorSpace)) =
      ⋃ q ∈ F₁, ⋃ q' ∈ F₂,
        ((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
          (q'.1 : Set CantorSpace) := by
    rw [image_iUnion₂, iUnion₂_inter]; simp only [inter_iUnion₂]
  have hmeas_q' (q q' : Q.cells) : MeasurableSet
      (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) :=
    (isClopen_homeo_image f.1 q.1).isClosed.measurableSet.inter
      q'.1.isClopen.isClosed.measurableSet
  have hdisj_q : (F₁ : Set Q.cells).PairwiseDisjoint (fun q ↦ ⋃ q' ∈ F₂,
      ((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
        (q'.1 : Set CantorSpace)) := by
    intro q₁ _ q₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
    simp only [mem_iUnion, mem_inter_iff, mem_image, exists_prop] at hy₁ hy₂
    obtain ⟨_, _, ⟨x₁, hxq₁, rfl⟩, _⟩ := hy₁; obtain ⟨_, _, ⟨x₂, hxq₂, heq⟩, _⟩ := hy₂
    have hxeq := f.1.injective heq; subst hxeq
    exact Set.disjoint_left.mp (Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)) hxq₁ hxq₂
  have hmeas' : (μ : Measure CantorSpace)
      (((f.1 : CantorSpace → CantorSpace) '' (⋃ q ∈ F₁, (q.1 : Set CantorSpace))) ∩
        (⋃ q' ∈ F₂, (q'.1 : Set CantorSpace))) =
      ∑ q ∈ F₁, ∑ q' ∈ F₂, (μ : Measure CantorSpace)
        (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩
          (q'.1 : Set CantorSpace)) := by
    rw [hinter, measure_biUnion_finset (μ := (μ : Measure CantorSpace)) hdisj_q
      (fun q _ ↦ Finset.measurableSet_biUnion _ fun q' _ ↦ hmeas_q' q q')]
    refine Finset.sum_congr rfl fun q _ ↦ measure_biUnion_finset ?_ fun q' _ ↦ hmeas_q' q q'
    intro q₁ _ q₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y ⟨_, hyq₁⟩ ⟨_, hyq₂⟩
    exact Set.disjoint_left.mp (Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)) hyq₁ hyq₂
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hmeas'
  simpa only [NNReal.coe_sum] using nnreal_sum_eq_of_ennreal_eq F₁
    (μ (((f.1 : CantorSpace → CantorSpace) '' (⋃ q ∈ F₁, (q.1 : Set CantorSpace))) ∩
      (⋃ q' ∈ F₂, (q'.1 : Set CantorSpace))))
    (fun q : Q.cells ↦ ∑ q' ∈ F₂,
      μ (((f.1 : CantorSpace → CantorSpace) '' (q.1 : Set CantorSpace)) ∩ (q'.1 : Set CantorSpace)))
    (by simpa [NNReal.coe_sum] using hmeas')

private lemma isPiLift_balancedPartMatrixOfHomeo {V : Set ℝ}
    {μ : ProbabilityMeasure CantorSpace} (hVμ : clopenValuesSet μ = V)
    {A : BalancedPartMatrix V μ} {f : MeasurePreservingHomeo μ}
    (hf : f ∈ matrixCompatSet μ A) {Q : ClopenPartition} (π : Q.Refines A.P) :
    IsPiLift (balancedPartMatrixOfHomeo hVμ Q f) A := by
  classical
  have hmor : IsBalancedMor (Matrix.of (balancedPartMatrixOfHomeo hVμ Q f).mat)
      (Matrix.of A.mat) π.toFun := by
    refine (isBalancedMor_iff_filter _ _ π.toFun).mpr ⟨π.surjective, fun a a' ↦ ?_⟩
    simp only [Matrix.of_apply, balancedPartMatrixOfHomeo]
    rw [← hf a a', clopen_eq_biUnion_filter_of_refines π a,
      clopen_eq_biUnion_filter_of_refines π a']
    exact measure_inter_biUnion_filter f π.toFun π.toFun a a'
  exact ⟨BalancedPartMatrixHom.mkOfIsBalancedMor π.toFun hmor, π.subset⟩

end PrivateHelpers

/-! ### 1. Conjugation Compatibility and Nonemptiness of Basic Sets (Lemma 4.6, Corollary 4.7) -/

section ConjugationAndNonempty

private lemma measure_conj_inter_eq_sum_of_partMor {μ : ProbabilityMeasure CantorSpace}
    {R Q : ClopenPartition} [DecidableEq Q.cells] (p : R.cells → Q.cells)
    {f g : MeasurePreservingHomeo μ} (hg : g ∈ partMorSet μ p) (α α' : Q.cells) :
    ((μ ((((g * f * g⁻¹).1 : CantorSpace → CantorSpace) '' (α.1 : Set CantorSpace)) ∩
      (α'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) =
      ∑ β ∈ Finset.univ.filter (fun β : R.cells ↦ p β = α),
        ∑ β' ∈ Finset.univ.filter (fun β' : R.cells ↦ p β' = α'),
          ((μ (((f.1 : CantorSpace → CantorSpace) '' (β.1 : Set CantorSpace)) ∩
            (β'.1 : Set CantorSpace)) : ℝ≥0) : ℝ) := by
  have hpre_cell : ∀ a : Q.cells,
      (g.1 : CantorSpace → CantorSpace) ⁻¹' (a.1 : Set CantorSpace) =
        ⋃ β ∈ Finset.univ.filter (fun β : R.cells ↦ p β = a), (β.1 : Set CantorSpace) := by
    intro a; ext x; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    refine ⟨fun hgx ↦ ?_, fun ⟨β, hpβ, hxβ⟩ ↦ hpβ ▸ hg β ⟨x, hxβ, rfl⟩⟩
    obtain ⟨β, hxβ, -⟩ := R.existsUnique_mem x; refine ⟨β, Subtype.ext ?_, hxβ⟩
    by_contra hne
    exact Set.disjoint_left.mp (Q.pairwiseDisjoint (p β).2 a.2 hne) (hg β ⟨x, hxβ, rfl⟩) hgx
  let S : Set CantorSpace :=
    ((f.1 : CantorSpace → CantorSpace) ''
      ((g.1 : CantorSpace → CantorSpace) ⁻¹' (α.1 : Set CantorSpace))) ∩
      ((g.1 : CantorSpace → CantorSpace) ⁻¹' (α'.1 : Set CantorSpace))
  have hinter_g :
      (((g * f * g⁻¹).1 : CantorSpace → CantorSpace) '' (α.1 : Set CantorSpace)) ∩
        (α'.1 : Set CantorSpace) = (g.1 : CantorSpace → CantorSpace) '' S := by
    ext y; simp only [S, mem_inter_iff, mem_image, mem_preimage, Subgroup.coe_mul,
      Subgroup.coe_inv, Homeomorph.mul_apply, Homeomorph.inv_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hxa, rfl⟩, hyα'⟩
      exact ⟨f.1 (g.1.symm x), ⟨⟨g.1.symm x, by simpa using hxa, rfl⟩, by simpa using hyα'⟩, rfl⟩
    · rintro ⟨_, ⟨⟨⟨z, hgz, rfl⟩, hfzα'⟩, rfl⟩⟩; exact ⟨⟨g.1 z, hgz, by simp⟩, hfzα'⟩
  have hmeas_g : (μ : Measure CantorSpace)
      ((((g * f * g⁻¹).1 : CantorSpace → CantorSpace) '' (α.1 : Set CantorSpace)) ∩
        (α'.1 : Set CantorSpace)) = (μ : Measure CantorSpace) S := by
    rw [hinter_g, homeo_image_eq_symm_preimage]
    refine (mem_measurePreservingHomeo_iff.mp g⁻¹.2).measure_preimage ?_
    exact (((isClopen_homeo_image f.1
      ⟨_, α.1.isClopen.preimage g.1.continuous⟩).isClosed.measurableSet).inter
      (α'.1.isClopen.isClosed.measurableSet.preimage g.1.continuous.measurable)).nullMeasurableSet
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_inj] at hmeas_g
  rw [congrArg NNReal.toReal hmeas_g]; dsimp only [S]; rw [hpre_cell α, hpre_cell α']
  exact measure_inter_biUnion_filter f p p α α'

/-- **Lemma 4.6 (`\label{le:IsoConjugate}`)**: If `p : B ⟶ A` is an `\mathcal{M}_V`-morphism,
`f ∈ [B]`, and `g ∈ [p]`, then `g * f * g⁻¹ ∈ [A]`. -/
theorem conj_mem_matrixCompatSet_of_hom {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (p : B ⟶ A)
    {f g : MeasurePreservingHomeo μ} (hf : f ∈ matrixCompatSet μ B)
    (hg : g ∈ partMorSet μ p.toFun) :
    g * f * g⁻¹ ∈ matrixCompatSet μ A := by
  classical
  intro α α'
  rw [measure_conj_inter_eq_sum_of_partMor p.toFun hg α α']
  have hmor := (isBalancedMor_iff_filter (Matrix.of B.mat) (Matrix.of A.mat) p.toFun).mp
    p.isBalancedMor
  simp only [Matrix.of_apply] at hmor
  rw [hmor.2 α α']
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun β' _ ↦ hf β β'

private lemma partMorSet_nonempty_of_hom {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) {B A : BalancedPartMatrix V μ} (p : B ⟶ A) :
    (partMorSet μ p.toFun).Nonempty := by
  classical
  have hult := isUltrahomogeneousMeasure_of_isGoodMeasure hgood
  let fib (a : A.P.cells) : Finset B.P.cells :=
    Finset.univ.filter (fun b : B.P.cells ↦ p.toFun b = a)
  have hfib_pos : ∀ a : A.P.cells, 0 < (fib a).card := fun a ↦ by
    obtain ⟨b, hb⟩ := p.isBalancedMor.1 a
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let eFib (a : A.P.cells) : Fin (fib a).card ≃ fib a := (Finset.equivFin (fib a)).symm
  have hsub_a : ∀ a : A.P.cells,
      ∃ part : fib a → TopologicalSpace.Clopens CantorSpace,
        (∀ x, (part x : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun x ↦ (part x : Set CantorSpace)) ∧
        (⋃ x, (part x : Set CantorSpace)) = (a.1 : Set CantorSpace) ∧
        (∀ x, ((μ (part x : Set CantorSpace) : ℝ≥0) : ℝ) =
          ((μ (x.1.1 : Set CantorSpace) : ℝ≥0) : ℝ)) := by
    intro a
    have hsum : (∑ i : Fin (fib a).card, ((μ ((eFib a i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ)) =
        ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
      have hfib_eq := p.sum_fiber_eq a; dsimp only at hfib_eq
      rw [(eFib a).sum_comp (fun x : fib a ↦ ((μ (x.1.1 : Set CantorSpace) : ℝ≥0) : ℝ)),
        Finset.sum_coe_sort (fib a) (fun b : B.P.cells ↦ ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ)),
        Finset.sum_filter]
      convert hfib_eq.symm
    obtain ⟨part, hne, hdisj, hunion, hmeas⟩ :=
      exists_clopen_subpartition_measure hgood.2.2 a.1 (fib a).card
        (hfib_pos a) (fun i ↦ ((μ ((eFib a i).1.1 : Set CantorSpace) : ℝ≥0) : ℝ))
        (fun i ↦ ⟨apply_clopens_mem_clopenValuesSet μ _,
          clopenPartition_meas_pos hgood.1 B.P (eFib a i).1⟩) hsum
    refine ⟨fun x ↦ part ((eFib a).symm x), fun x ↦ hne _,
      fun x y hxy ↦ hdisj ((eFib a).symm.injective.ne hxy), ?_, fun x ↦ ?_⟩
    · rw [← hunion]; ext z; simp only [mem_iUnion]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨(eFib a).symm x, hx⟩, fun ⟨i, hi⟩ ↦ ⟨eFib a i, by simpa using hi⟩⟩
    · rw [hmeas ((eFib a).symm x)]
      exact congrArg (fun y : fib a ↦ ((μ (y.1.1 : Set CantorSpace) : ℝ≥0) : ℝ))
        ((eFib a).apply_symm_apply x)
  choose part hpart_ne hpart_disj hpart_union hpart_meas using hsub_a
  obtain ⟨R, eR, _, hR_symm, _⟩ := subdivide_clopenPartition part hpart_ne hpart_disj hpart_union
  let eBR : B.P.cells ≃ (Σ a : A.P.cells, fib a) :=
    { toFun := fun b ↦ ⟨p.toFun b, ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      invFun := fun x ↦ x.2.1, left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨a, ⟨b, hb⟩⟩; have hpa : p.toFun b = a := (Finset.mem_filter.mp hb).2
        subst hpa; rfl }
  let e : B.P.cells ≃ R.cells := eBR.trans eR.symm
  have hIso : IsPartialMeasureIso μ B.P R e := fun b ↦ Subtype.ext <| by
    change ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      ((μ ((eR.symm (eBR b)).1 : Set CantorSpace) : ℝ≥0) : ℝ)
    rw [hR_symm (eBR b), hpart_meas]; rfl
  obtain ⟨g, hg_img⟩ := hult.2 B.P R e hIso
  refine ⟨g, fun b ↦ ?_⟩
  rw [hg_img b]; dsimp only [e, Equiv.trans_apply]
  rw [congrArg SetLike.coe (hR_symm (eBR b)), ← hpart_union (p.toFun b)]
  exact subset_iUnion (fun x : fib (p.toFun b) ↦ (part (p.toFun b) x : Set CantorSpace)) _

/-- **Corollary 4.7 (`\label{cor:MM-compatible-nonempty}`)**: For every `A ∈ \mathcal{M}_V`,
the compatibility neighborhood `[A]` is nonempty. -/
theorem matrixCompatSet_nonempty {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hVμ : clopenValuesSet μ = V)
    (A : BalancedPartMatrix V μ) :
    (matrixCompatSet μ A).Nonempty := by
  classical
  have hfull := hgood.1
  have hmax := ((isGoodMeasure_iff_maximal_and_ultrahomogeneous hfull).mpr hgood).1
  obtain ⟨C, hC_cyc, ⟨p⟩⟩ := isCofinalSubcat_isCyclePartMatrix hV hfull hmax hVμ A
  let σ : C.P.cells → C.P.cells := fun c ↦ (hC_cyc c).choose
  have hσ_zero : ∀ c c' : C.P.cells, c' ≠ σ c → C.mat c c' = 0 := fun c c' hne ↦
    le_antisymm (not_lt.mp fun hpos ↦ hne ((hC_cyc c).choose_spec.2 c' hpos))
      (C.isBalanced.1.1 c c')
  have hrow_σ : ∀ c : C.P.cells, C.mat c (σ c) = ((μ (c.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
    intro c; rw [← C.compatible c, Finset.sum_eq_single (σ c) (fun c' _ hne ↦ hσ_zero c c' hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hσ_surj : Function.Surjective σ := fun c' ↦ by
    have hcol_pos : 0 < ∑ c : C.P.cells, C.mat c c' := by
      have h1 := C.isBalanced.1.2 c'; simp only [Matrix.of_apply] at h1
      rw [← h1, C.compatible c']; exact clopenPartition_meas_pos hfull C.P c'
    by_contra hno; push Not at hno
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun c _ ↦ hσ_zero c c' (Ne.symm (hno c))]
  let eσ : C.P.cells ≃ C.P.cells :=
    Equiv.ofBijective σ (Finite.surjective_iff_bijective.mp hσ_surj)
  have hIso : IsPartialMeasureIso μ C.P C.P eσ := fun c ↦ Subtype.ext <| by
    have h1 := C.isBalanced.1.2 (σ c); simp only [Matrix.of_apply] at h1
    change ((μ (c.1 : Set CantorSpace) : ℝ≥0) : ℝ) = ((μ ((σ c).1 : Set CantorSpace) : ℝ≥0) : ℝ)
    rw [← C.compatible (σ c), h1, Finset.sum_eq_single c
      (fun q _ hne ↦ hσ_zero q (σ c) fun h ↦ hne (eσ.injective h.symm))
      (fun h ↦ absurd (Finset.mem_univ _) h)]; exact (hrow_σ c).symm
  obtain ⟨φ, hφ_img⟩ := (isUltrahomogeneousMeasure_of_isGoodMeasure hgood).2 C.P C.P eσ hIso
  have hφC : φ ∈ matrixCompatSet μ C := fun c c' ↦ by
    rw [hφ_img c]
    by_cases hcc' : c' = eσ c
    · subst hcc'; rw [inter_self]
      exact (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (hIso c)).symm.trans (hrow_σ c).symm
    · rw [(C.P.pairwiseDisjoint (eσ c).2 c'.2 (Subtype.coe_ne_coe.mpr (Ne.symm hcc'))).inter_eq]
      simp [hσ_zero c c' hcc']
  obtain ⟨g, hg⟩ := partMorSet_nonempty_of_hom hgood p
  exact ⟨g * φ * g⁻¹, conj_mem_matrixCompatSet_of_hom p hφC hg⟩

end ConjugationAndNonempty

/-! ### 2. Realizing Fraïssé Chain Existence -/

section RealizingChain

/-- Local category instance on `MeasPartition V` for Fraïssé-chain constructions. -/
local instance instCategoryMeasPartitionLocal (V : Set ℝ) :
    Category.{0, 0} (MeasPartition V) where
  Hom A B := MeasPartitionHom A B; id A := MeasPartitionHom.id A
  comp f g := MeasPartitionHom.comp g f; id_comp _ := MeasPartitionHom.ext fun _ ↦ rfl
  comp_id _ := MeasPartitionHom.ext fun _ ↦ rfl; assoc _ _ _ := MeasPartitionHom.ext fun _ ↦ rfl

private structure RealizingStep (V : Set ℝ)
    (ch : CatChain.{0, 0} (MeasPartition V)) (k : ℕ) where
  idx : ℕ
  Q : ClopenPartition
  e : Q.cells ≃ (ch.obj idx).P.cells
  cQ : Q.Refines (cylinderPartition k)

private noncomputable def realizingStep0 {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    RealizingStep V ch 0 := by
  classical
  let h0 := hFraisse.1 (trivialMeasPartition V hV)
  let r₀ : MeasPartitionHom (ch.obj h0.choose) (trivialMeasPartition V hV) := h0.choose_spec.some
  have hne : Nonempty (ch.obj h0.choose).P.cells := by
    obtain ⟨c, -⟩ := r₀.surjective ⟨⊤, Finset.mem_singleton_self _⟩; exact ⟨c⟩
  let hQ := exists_clopenPartition_equiv_fintype (ch.obj h0.choose).P.cells
  exact ⟨h0.choose, hQ.choose, hQ.choose_spec.choose.symm,
    ⟨fun _ ↦ ⟨⟨PiNat.wordCylinder [], PiNat.isClopen_wordCylinder []⟩,
      (mem_cylinderPartition_cells_iff 0 _).mpr ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩,
     fun _ _ _ ↦ by simp⟩⟩

private noncomputable def realizingStepSucc {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch)
    (k : ℕ) (s : RealizingStep V ch k) :
    Σ' (s' : RealizingStep V ch (k + 1)) (hidx : s.idx ≤ s'.idx) (π : s'.Q.Refines s.Q),
      ∀ q : s'.Q.cells, s.e (π.toFun q) = (ch.proj hidx).toFun (s'.e q) :=
  let h := exists_next_fraisse_clopenPartition hV ch hFraisse k s.idx s.Q s.e
  ⟨⟨h.choose, h.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose,
      h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩,
    Nat.le_of_lt h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩

private noncomputable def realizingSeq {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ k : ℕ, RealizingStep V ch k :=
  Nat.rec (realizingStep0 hV ch hFraisse) fun k prev ↦ (realizingStepSucc hV ch hFraisse k prev).1

private lemma realizingIdxLe {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ {k m : ℕ}, k ≤ m → (realizingSeq hV ch hFraisse k).idx ≤ (realizingSeq hV ch hFraisse m).idx
  | _, 0, hkm => (Nat.eq_zero_of_le_zero hkm) ▸ le_rfl
  | _, m + 1, hkm => (eq_or_lt_of_le hkm).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (realizingIdxLe hV ch hFraisse (Nat.lt_succ_iff.mp hlt)).trans
      (realizingStepSucc hV ch hFraisse m _).2.1

private noncomputable def realizingRefinesLe {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ {k m : ℕ}, k ≤ m →
      (realizingSeq hV ch hFraisse m).Q.Refines (realizingSeq hV ch hFraisse k).Q
  | _, 0, hkm => (Nat.eq_zero_of_le_zero hkm) ▸ ClopenPartition.Refines.id _
  | k, m + 1, hkm => if h : k = m + 1 then h ▸ ClopenPartition.Refines.id _
    else (realizingRefinesLe hV ch hFraisse (Nat.lt_succ_iff.mp (lt_of_le_of_ne hkm h))).comp
      (realizingStepSucc hV ch hFraisse m _).2.2.1

private lemma realizingCompatLe {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (q : (realizingSeq hV ch hFraisse m).Q.cells),
      (realizingSeq hV ch hFraisse k).e ((realizingRefinesLe hV ch hFraisse hkm).toFun q) =
        (ch.proj (realizingIdxLe hV ch hFraisse hkm)).toFun ((realizingSeq hV ch hFraisse m).e q)
  | _, 0, hkm, _ => by
    obtain rfl := Nat.eq_zero_of_le_zero hkm
    simp only [realizingRefinesLe, CatChain.proj_refl]; rfl
  | k, m + 1, hkm, q => by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp only [realizingRefinesLe, ↓reduceDIte, CatChain.proj_refl]; rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      have hne : k ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hkm')
      have hdef : (realizingRefinesLe hV ch hFraisse hkm).toFun q =
          (realizingRefinesLe hV ch hFraisse hkm').toFun
            ((realizingStepSucc hV ch hFraisse m
              (realizingSeq hV ch hFraisse m)).2.2.1.toFun q) := by
        simp only [realizingRefinesLe, hne, ↓reduceDIte]; rfl
      rw [hdef, realizingCompatLe hV ch hFraisse hkm',
        (realizingStepSucc hV ch hFraisse m (realizingSeq hV ch hFraisse m)).2.2.2 q]
      exact (congrArg (fun f : ch.obj (realizingSeq hV ch hFraisse (m + 1)).idx ⟶
          ch.obj (realizingSeq hV ch hFraisse k).idx ↦
          f.toFun ((realizingSeq hV ch hFraisse (m + 1)).e q))
        (ch.proj_trans (realizingIdxLe hV ch hFraisse hkm')
          (realizingStepSucc hV ch hFraisse m _).2.1)).symm

private lemma exists_realizing_limit_measure {V : Set ℝ} (hV : IsGroupLike V)
    (ch : CatChain.{0, 0} (MeasPartition V)) (hFraisse : IsFraisseChain.{0, 0} ch) :
    ∃ ν : ProbabilityMeasure CantorSpace,
      IsGoodMeasure ν ∧ clopenValuesSet ν = V ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ q₀ : (realizingSeq hV ch hFraisse k).Q.cells,
        ((ν (q₀.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
          (ch.obj (realizingSeq hV ch hFraisse k).idx).val
            ((realizingSeq hV ch hFraisse k).e q₀) := by
  classical
  let st := realizingSeq hV ch hFraisse
  let x_q (k : ℕ) (q : (st k).Q.cells) : CantorSpace := ((st k).Q.nonempty_cells q.1 q.2).choose
  have hx_q_mem (k : ℕ) (q : (st k).Q.cells) : x_q k q ∈ (q.1 : Set CantorSpace) :=
    ((st k).Q.nonempty_cells q.1 q.2).choose_spec
  let w_step {k : ℕ} (s : RealizingStep V ch k) (q : s.Q.cells) : ℝ≥0 :=
    ⟨(ch.obj s.idx).val (s.e q), ((ch.obj s.idx).pos _).le⟩
  let w_q (k : ℕ) (q : (st k).Q.cells) : ℝ≥0 := w_step (st k) q
  have hw_q_sum (k : ℕ) : ∑ q : (st k).Q.cells, w_q k q = 1 :=
    NNReal.eq ((NNReal.coe_sum _ _).trans
      (((st k).e.sum_comp (ch.obj (st k).idx).val).trans (ch.obj (st k).idx).sum_eq_one))
  let pt (n : ℕ) (q : (st (n + 1)).Q.cells) : ∀ i : Finset.Iic n, Bool :=
    Preorder.frestrictLe n (x_q (n + 1) q)
  let P (n : ℕ) : Measure (∀ i : Finset.Iic n, Bool) :=
    ∑ q : (st (n + 1)).Q.cells, (w_q (n + 1) q : ℝ≥0∞) • Measure.dirac (pt n q)
  have hsum_meas : ∀ {n : ℕ} {α : Type} (s : Finset α)
      (m : α → Measure (∀ i : Finset.Iic n, Bool))
      (S : Set (∀ i : Finset.Iic n, Bool)), (∑ q ∈ s, m q) S = ∑ q ∈ s, m q S := by
    intro n α s m S; induction s using Finset.induction_on <;> simp [*]
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ ⟨by
    dsimp only [P]; rw [hsum_meas Finset.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    have hcast : (∑ q : (st (n + 1)).Q.cells, (w_q (n + 1) q : ℝ≥0∞)) =
        ↑(∑ q : (st (n + 1)).Q.cells, w_q (n + 1) q) := by push_cast; rfl
    rw [hcast, hw_q_sum (n + 1), ENNReal.coe_one]⟩
  have hP_coh : ∀ n : ℕ,
      (P (n + 1)).map (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Bool) n.le_succ) = P n := by
    intro n
    let step := realizingStepSucc hV ch hFraisse (n + 1) (st (n + 1))
    let π_step := step.2.2.1
    have hpt_proj : ∀ q' : (st (n + 2)).Q.cells,
        Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Bool) n.le_succ (pt (n + 1) q') =
          pt n (π_step.toFun q') := fun q' ↦ funext fun (i : Finset.Iic n) ↦
      eq_on_lt_of_refines_cylinderPartition (st (n + 1)).cQ (π_step.toFun q')
        (π_step.subset q' (hx_q_mem (n + 2) q')) (hx_q_mem (n + 1) _)
        (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2))
    have hfib_w : ∀ q : (st (n + 1)).Q.cells,
        w_step (st (n + 1)) q = ∑ q' ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
          w_step step.1 q' := by
      intro q; apply NNReal.eq; rw [NNReal.coe_sum]; dsimp only [w_step]
      have h1 := (ch.proj step.2.1).sum_fiber_filter_eq ((st (n + 1)).e q)
      have h2 := sum_fiber_equiv step.1.e (ch.proj step.2.1).toFun ((st (n + 1)).e q)
        (ch.obj step.1.idx).val
      have h3 : Finset.univ.filter (fun q' : step.1.Q.cells ↦
          (ch.proj step.2.1).toFun (step.1.e q') = (st (n + 1)).e q) =
          Finset.univ.filter (fun q' : step.1.Q.cells ↦ π_step.toFun q' = q) := by
        ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← step.2.2.2 q']; exact (st (n + 1)).e.injective.eq_iff
      rw [h3] at h2; exact h1.trans h2.symm
    have hmeas_f : Measurable (Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ Bool) n.le_succ) := by
      fun_prop
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hmeas_f hS]; dsimp only [P]; rw [hsum_meas, hsum_meas]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hmeas_f hS),
      Measure.dirac_apply' _ hS, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, hpt_proj]
    change (∑ x : step.1.Q.cells,
        (w_step step.1 x : ℝ≥0∞) * (if pt n (π_step.toFun x) ∈ S then 1 else 0)) =
      ∑ x : (st (n + 1)).Q.cells,
        (w_step (st (n + 1)) x : ℝ≥0∞) * (if pt n x ∈ S then 1 else 0)
    rw [← Finset.sum_fiberwise_of_maps_to (g := π_step.toFun) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsum_eq : (∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
        (w_step step.1 x : ℝ≥0∞) * (if pt n (π_step.toFun x) ∈ S then 1 else 0)) =
        (∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
          (w_step step.1 x : ℝ≥0∞)) * (if pt n q ∈ S then 1 else 0) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [(Finset.mem_filter.mp hx).2]
    have hcast : (∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q),
        (w_step step.1 x : ℝ≥0∞)) =
        ↑(∑ x ∈ Finset.univ.filter (fun q' ↦ π_step.toFun q' = q), w_step step.1 x) := by
      push_cast; rfl
    rw [hsum_eq, hcast, ← hfib_w q]
  obtain ⟨ν_raw, hν_prob_inst, hν_proj⟩ :=
    TauCeti.Measure.exists_map_frestrictLe_eq (X := fun _ : ℕ ↦ Bool) P hP_coh
  let ν : ProbabilityMeasure CantorSpace := ⟨ν_raw, hν_prob_inst⟩
  have hν_cyl : ∀ (n : ℕ) (c : (cylinderPartition (n + 1)).cells),
      ((ν (c.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        ∑ q ∈ Finset.univ.filter (fun q : (st (n + 1)).Q.cells ↦ (st (n + 1)).cQ.toFun q = c),
          (ch.obj (st (n + 1)).idx).val ((st (n + 1)).e q) := by
    intro n c
    obtain ⟨w_c, hcw⟩ := (mem_cylinderPartition_cells_iff (n + 1) c.1).mp c.2
    let y_c : ∀ i : Finset.Iic n, Bool :=
      fun i ↦ w_c ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
    have hpre_c : (c.1 : Set CantorSpace) =
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Bool) n) ⁻¹' ({y_c} : Set _) := by
      ext x; rw [← hcw, mem_preimage, mem_singleton_iff]
      simp only [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff,
        List.length_ofFn, List.getElem_ofFn, funext_iff, Preorder.frestrictLe_apply, y_c]
      exact ⟨fun h i ↦ h i.1 (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)),
        fun h i hi ↦ h ⟨i, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hi)⟩⟩
    have hpt_eq : ∀ q : (st (n + 1)).Q.cells, pt n q = y_c ↔ (st (n + 1)).cQ.toFun q = c := by
      intro q
      have hmem_iff : x_q (n + 1) q ∈ (c.1 : Set CantorSpace) ↔ pt n q = y_c := by
        rw [hpre_c, mem_preimage, mem_singleton_iff]
      rw [← hmem_iff]
      refine ⟨fun hxq ↦ Subtype.ext ?_, fun hc_eq ↦ ?_⟩
      · by_contra hne
        exact Set.disjoint_left.mp
          ((cylinderPartition (n + 1)).pairwiseDisjoint ((st (n + 1)).cQ.toFun q).2 c.2 hne)
          ((st (n + 1)).cQ.subset q (hx_q_mem _ q)) hxq
      · rw [← hc_eq]; exact (st (n + 1)).cQ.subset q (hx_q_mem _ q)
    have hm_c : (ν (c.1 : Set CantorSpace) : ℝ≥0∞) = P n {y_c} := by
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hpre_c, ← hν_proj n,
        Measure.map_apply (by fun_prop) (measurableSet_singleton y_c)]; rfl
    dsimp only [P] at hm_c; rw [hsum_meas] at hm_c
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y_c),
      Set.indicator_apply, mem_singleton_iff, Pi.one_apply] at hm_c
    have hsum_enn : (∑ q : (st (n + 1)).Q.cells,
        (w_q (n + 1) q : ℝ≥0∞) * (if pt n q = y_c then 1 else 0)) =
        ↑(∑ q ∈ Finset.univ.filter (fun q : (st (n + 1)).Q.cells ↦ (st (n + 1)).cQ.toFun q = c),
          w_q (n + 1) q) := by
      push_cast; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : (st (n + 1)).cQ.toFun q = c
      · simp [hq, (hpt_eq q).mpr hq]
      · have hpt : pt n q ≠ y_c := fun h ↦ hq ((hpt_eq q).mp h); simp [hq, hpt]
    rw [hsum_enn, ENNReal.coe_inj] at hm_c
    have hr := congrArg NNReal.toReal hm_c; push_cast at hr; exact hr
  have hν_cell : ∀ (k : ℕ), 1 ≤ k → ∀ q₀ : (st k).Q.cells,
      ((ν (q₀.1 : Set CantorSpace) : ℝ≥0) : ℝ) =
        (ch.obj (st k).idx).val ((st k).e q₀) := by
    intro k hk q₀
    obtain ⟨N₀, hN₀⟩ := exists_cylinderPartition_refines_clopen q₀.1
    let M : ℕ := max k (max N₀ 1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, M = n + 1 :=
      ⟨M - 1, (Nat.sub_add_cancel (le_trans (le_max_right _ _) (le_max_right _ _))).symm⟩
    have hkM : k ≤ n + 1 := hn ▸ le_max_left _ _
    have hN₀M : N₀ ≤ n + 1 := hn ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    let Sc : Finset (cylinderPartition (n + 1)).cells :=
      Finset.univ.filter (fun c ↦ (c.1 : Set CantorSpace) ⊆ (q₀.1 : Set CantorSpace))
    have hq₀_union : (q₀.1 : Set CantorSpace) = ⋃ c ∈ Sc, (c.1 : Set CantorSpace) := by
      ext x; simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨c, hc, hxc⟩ ↦ hc hxc⟩
      obtain ⟨c, hxc, -⟩ := (cylinderPartition (n + 1)).existsUnique_mem x; refine ⟨c, ?_, hxc⟩
      rcases hN₀ ((cylinderPartition_refines_of_le hN₀M).toFun c) with hsub | hdisj
      · exact ((cylinderPartition_refines_of_le hN₀M).subset c).trans hsub
      · exact absurd hx
          (Set.disjoint_left.mp hdisj ((cylinderPartition_refines_of_le hN₀M).subset c hxc))
    have hfib_iff : ∀ q : (st (n + 1)).Q.cells,
        (st (n + 1)).cQ.toFun q ∈ Sc ↔ (realizingRefinesLe hV ch hFraisse hkM).toFun q = q₀ := by
      intro q; simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hsub ↦ Subtype.ext ?_, fun hπ ↦ ?_⟩
      · by_contra hne
        exact Set.disjoint_left.mp
          ((st k).Q.pairwiseDisjoint ((realizingRefinesLe hV ch hFraisse hkM).toFun q).2 q₀.2 hne)
          ((realizingRefinesLe hV ch hFraisse hkM).subset q (hx_q_mem _ q))
          (hsub ((st (n + 1)).cQ.subset q (hx_q_mem _ q)))
      · rcases hN₀ ((cylinderPartition_refines_of_le hN₀M).toFun ((st (n + 1)).cQ.toFun q)) with
            hsub | hdisj
        · exact ((cylinderPartition_refines_of_le hN₀M).subset _).trans hsub
        · exfalso; exact Set.disjoint_left.mp hdisj
            ((cylinderPartition_refines_of_le hN₀M).subset _
              ((st (n + 1)).cQ.subset q (hx_q_mem _ q)))
            (hπ ▸ (realizingRefinesLe hV ch hFraisse hkM).subset q (hx_q_mem _ q))
    rw [hq₀_union, measure_biUnion_cells_real ν Sc]; simp_rw [hν_cyl n]
    have hsum_part : (∑ c ∈ Sc, ∑ q ∈ Finset.univ.filter
        (fun q : (st (n + 1)).Q.cells ↦ (st (n + 1)).cQ.toFun q = c),
          (ch.obj (st (n + 1)).idx).val ((st (n + 1)).e q)) =
        ∑ q ∈ Finset.univ.filter
          (fun q : (st (n + 1)).Q.cells ↦ (realizingRefinesLe hV ch hFraisse hkM).toFun q = q₀),
          (ch.obj (st (n + 1)).idx).val ((st (n + 1)).e q) := by
      rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hne (h1.symm.trans h2))]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, hcS, hqc⟩ ↦ (hfib_iff q).mp (hqc ▸ hcS),
        fun hq ↦ ⟨(st (n + 1)).cQ.toFun q, (hfib_iff q).mpr hq, rfl⟩⟩
    rw [hsum_part, (ch.proj (realizingIdxLe hV ch hFraisse hkM)).sum_fiber_filter_eq ((st k).e q₀),
      ← sum_fiber_equiv (st (n + 1)).e (ch.proj (realizingIdxLe hV ch hFraisse hkM)).toFun
        ((st k).e q₀) (ch.obj (st (n + 1)).idx).val]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← realizingCompatLe hV ch hFraisse hkM q]; exact (st k).e.injective.eq_iff.symm
  have hidx_ge : ∀ m : ℕ, m ≤ (st m).idx :=
    Nat.rec (Nat.zero_le _) fun m ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih
      (exists_next_fraisse_clopenPartition hV ch hFraisse m
        (st m).idx (st m).Q (st m).e).choose_spec.choose)
  have hclopen_decomp : ∀ U : TopologicalSpace.Clopens CantorSpace,
      ∃ (k : ℕ) (hk : 1 ≤ k) (S : Finset (st k).Q.cells),
        (U : Set CantorSpace) = ⋃ q ∈ S, (q.1 : Set CantorSpace) := by
    intro U; obtain ⟨N₀, hN₀⟩ := exists_cylinderPartition_refines_clopen U
    refine ⟨max N₀ 1, le_max_right N₀ 1,
      Finset.univ.filter (fun q ↦ (q.1 : Set CantorSpace) ⊆ (U : Set CantorSpace)), ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq, hxq⟩ ↦ hq hxq⟩
    obtain ⟨q, hxq, -⟩ := (st (max N₀ 1)).Q.existsUnique_mem x; refine ⟨q, ?_, hxq⟩
    let ρ := cylinderPartition_refines_of_le (le_max_left N₀ 1)
    rcases hN₀ (ρ.toFun ((st (max N₀ 1)).cQ.toFun q)) with hsub | hdisj
    · exact ((st (max N₀ 1)).cQ.subset q).trans ((ρ.subset _).trans hsub)
    · exact absurd hx (Set.disjoint_left.mp hdisj (ρ.subset _ ((st (max N₀ 1)).cQ.subset q hxq)))
  have hfull_ν : Measure.IsOpenPosMeasure (ν : Measure CantorSpace) := by
    refine ⟨fun U hUo ⟨x, hxU⟩ ↦ ?_⟩
    have hnhds : U ∈ 𝓝 x := hUo.mem_nhds hxU; rw [nhds_pi] at hnhds
    obtain ⟨I, hI, t, ht_mem, ht_sub⟩ := Filter.mem_pi.mp hnhds
    let n : ℕ := hI.toFinset.sup id + 1
    let c : (cylinderPartition n).cells :=
      ⟨⟨PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ x i), PiNat.isClopen_wordCylinder _⟩,
        (mem_cylinderPartition_cells_iff n _).mpr ⟨fun i : Fin n ↦ x i, rfl⟩⟩
    have hc_sub : (c.1 : Set CantorSpace) ⊆ U := by
      intro z hz; refine ht_sub fun i hi ↦ ?_
      rw [TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff] at hz
      have hin : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hI.mem_toFinset.mpr hi))
      have hzi := hz i (by rw [List.length_ofFn]; exact hin)
      simp only [List.getElem_ofFn] at hzi; rw [hzi]; exact mem_of_mem_nhds (ht_mem i)
    obtain ⟨q, hq⟩ := (st n).cQ.surjective c
    have hq_pos : 0 < ((ν (q.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
      rw [hν_cell n (Nat.succ_pos _) q]; exact (ch.obj (st n).idx).pos _
    intro hU0
    have hle := measure_mono (μ := (ν : Measure CantorSpace))
      (((st n).cQ.subset q).trans (hq ▸ hc_sub))
    rw [hU0, nonpos_iff_eq_zero, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_eq_zero] at hle
    simp [hle] at hq_pos
  have hV_ν : clopenValuesSet ν = V := by
    ext r; simp only [clopenValuesSet_def, mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨U, rfl⟩
      obtain ⟨k, hk, Sq, hU_union⟩ := hclopen_decomp U
      rw [hU_union, measure_biUnion_cells_real ν Sq]; simp_rw [hν_cell k hk]; clear hU_union
      have hsum_le : (∑ q ∈ Sq, (ch.obj (st k).idx).val ((st k).e q)) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun q ↦ ((ch.obj (st k).idx).pos _).le).trans_eq
          (((st k).e.sum_comp (ch.obj (st k).idx).val).trans (ch.obj (st k).idx).sum_eq_one)
      induction Sq using Finset.induction_on with
      | empty => simp [hV.zero_mem]
      | @insert q S hqS ih =>
        rw [Finset.sum_insert hqS] at hsum_le ⊢
        exact hV.add_mem_of_le_one ((ch.obj (st k).idx).mem_V _)
          (ih (by linarith [((ch.obj (st k).idx).pos ((st k).e q)).le])) hsum_le
    · intro hrV
      rcases eq_or_lt_of_le (hV.nonneg hrV) with rfl | hr_pos
      · exact ⟨⊥, by simp⟩
      · rcases eq_or_lt_of_le (hV.le_one hrV) with rfl | hr_lt1
        · exact ⟨⊤, by simp⟩
        · have : Nonempty (Fin 2) := ⟨0⟩
          obtain ⟨PA, eA, -⟩ := exists_clopenPartition_equiv_fintype (Fin 2)
          let A : MeasPartition V :=
            { P := PA, val := fun p ↦ (![r, 1 - r] : Fin 2 → ℝ) (eA.symm p),
              mem_V := fun p ↦ by
                generalize hi : eA.symm p = i; fin_cases i <;> simp [hrV, hV.one_sub_mem hrV],
              pos := fun p ↦ by
                generalize hi : eA.symm p = i; fin_cases i <;> simp [hr_pos, sub_pos.mpr hr_lt1],
              sum_eq_one := by
                rw [← eA.sum_comp (fun p : PA.cells ↦ (![r, 1 - r] : Fin 2 → ℝ) (eA.symm p))]
                simp [Fin.sum_univ_two] }
          obtain ⟨j, ⟨rA⟩⟩ := hFraisse.1 A
          let k : ℕ := max j 1
          let p : ch.obj (st k).idx ⟶ A :=
            ch.proj ((hidx_ge j).trans (realizingIdxLe hV ch hFraisse (le_max_left j 1))) ≫ rA
          let S0 := Finset.univ.filter (fun q ↦ p.toFun ((st k).e q) = eA 0)
          refine ⟨S0.sup fun q ↦ q.1, ?_⟩
          rw [finset_sup_coe_eq_iUnion, measure_biUnion_cells_real ν S0]
          simp_rw [hν_cell k (le_max_right j 1)]
          rw [sum_fiber_equiv (st k).e p.toFun (eA 0) (ch.obj (st k).idx).val,
            ← p.sum_fiber_filter_eq (eA 0)]; simp [A]
  have hsub_ν : HasSubsetCondition ν := by
    intro A B hlt
    rcases eq_or_lt_of_le (NNReal.coe_nonneg (ν (A : Set CantorSpace))) with ha0 | ha_pos
    · refine ⟨⊥, empty_subset _, Subtype.ext ?_⟩
      have h0 : ((ν (⊥ : TopologicalSpace.Clopens CantorSpace) : ℝ≥0) : ℝ) = 0 := by simp
      exact h0.trans ha0
    · by_cases hb1 : ((ν (B : Set CantorSpace) : ℝ≥0) : ℝ) = 1
      · have hBuniv : (B : Set CantorSpace) = Set.univ := by
          by_contra hne
          have hc_pos :=
            hfull_ν.open_pos _ B.isClopen.isClosed.isOpen_compl (nonempty_compl.mpr hne)
          have hprob := prob_compl_eq_one_sub (μ := ν) B.isClopen.isClosed.measurableSet
          have hb_nn : ν (B : Set CantorSpace) = 1 := Subtype.ext hb1
          simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hc_pos hprob
          rw [hb_nn, ENNReal.coe_one, tsub_self] at hprob; exact hc_pos hprob
        exact ⟨A, hBuniv ▸ subset_univ _, rfl⟩
      · have hb_lt1 : ((ν (B : Set CantorSpace) : ℝ≥0) : ℝ) < 1 :=
          lt_of_le_of_ne (by exact_mod_cast ν.apply_le_one _) hb1
        set a : ℝ := ((ν (A : Set CantorSpace) : ℝ≥0) : ℝ)
        set b : ℝ := ((ν (B : Set CantorSpace) : ℝ≥0) : ℝ)
        have haV : a ∈ V := hV_ν ▸ (⟨A, rfl⟩ : a ∈ clopenValuesSet ν)
        have hbV : b ∈ V := hV_ν ▸ (⟨B, rfl⟩ : b ∈ clopenValuesSet ν)
        obtain ⟨k, hk, SB, hB_union⟩ := hclopen_decomp B
        have hb_sum : (∑ q ∈ SB, (ch.obj (st k).idx).val ((st k).e q)) = b := by
          have hb1' := measure_biUnion_cells_real ν SB
          rw [← hB_union] at hb1'; simp_rw [hν_cell k hk] at hb1'; exact hb1'.symm
        let TB : Finset (ch.obj (st k).idx).P.cells := SB.image (st k).e
        have hTB_sum : (∑ c ∈ TB, (ch.obj (st k).idx).val c) = b := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (st k).e.injective h)]; exact hb_sum
        have hTB_pos : 0 < TB.card := Finset.card_pos.mpr <| by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.sum_empty] at hTB_sum; linarith
        let eTB : Fin TB.card ≃ TB := (Finset.equivFin TB).symm
        obtain ⟨m, hm_pos, z, g₀, g₁, hz_prop, hg₀_sum, hg₁_sum⟩ :=
          hV.exists_common_partition hTB_pos (by omega : 0 < 2)
            (fun i ↦ (ch.obj (st k).idx).val (eTB i).1)
            (fun i ↦ ⟨(ch.obj (st k).idx).mem_V _, (ch.obj (st k).idx).pos _⟩) ![a, b - a]
            (fun j ↦ by fin_cases j <;> simp [haV, ha_pos, hV.sub_mem_of_le haV hbV hlt.le,
              sub_pos.mpr hlt])
            (by rw [Fin.sum_univ_two, eTB.sum_comp (fun x : TB ↦ (ch.obj (st k).idx).val x.1),
                  Finset.sum_coe_sort TB (ch.obj (st k).idx).val]; dsimp; linarith)
        let ι := (Σ c : TB, { s : Fin m // g₀ s = eTB.symm c }) ⊕
          { c : (ch.obj (st k).idx).P.cells // c ∉ TB }
        have : Nonempty ι :=
          ⟨Sum.inl ⟨eTB (g₀ ⟨0, hm_pos⟩), ⟨⟨0, hm_pos⟩, (eTB.symm_apply_apply _).symm⟩⟩⟩
        obtain ⟨PL, eL_symm, -⟩ := exists_clopenPartition_equiv_fintype ι
        let eL : PL.cells ≃ ι := eL_symm.symm
        let valL : ι → ℝ
          | Sum.inl ⟨_, s⟩ => z s.1
          | Sum.inr c => (ch.obj (st k).idx).val c.1
        let projL : ι → (ch.obj (st k).idx).P.cells
          | Sum.inl ⟨c, _⟩ => c.1
          | Sum.inr c => c.1
        let L : MeasPartition V :=
          { P := PL, val := fun l ↦ valL (eL l),
            mem_V := fun l ↦ by
              rcases eL l with ⟨_, s⟩ | c
              · exact (hz_prop s.1).1
              · exact (ch.obj _).mem_V c.1
            pos := fun l ↦ by
              rcases eL l with ⟨_, s⟩ | c
              · exact (hz_prop s.1).2
              · exact (ch.obj _).pos c.1
            sum_eq_one := by
              change (∑ l : PL.cells, valL (eL l)) = 1
              rw [eL.sum_comp valL, Fintype.sum_sum_type, Fintype.sum_sigma]
              have hleft : (∑ c : TB, ∑ s : { s : Fin m // g₀ s = eTB.symm c }, z s.1) =
                  ∑ c : TB, (ch.obj (st k).idx).val c.1 := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [← Finset.sum_subtype (Finset.univ.filter (fun s : Fin m ↦ g₀ s = eTB.symm c))
                  (fun _ ↦ by simp) z]
                have h1 := hg₀_sum (eTB.symm c); rw [eTB.apply_symm_apply] at h1; exact h1.symm
              have hright : (∑ a₂ : { c : (ch.obj (st k).idx).P.cells // c ∉ TB },
                  valL (Sum.inr a₂)) =
                  ∑ c ∈ Finset.univ.filter (· ∉ TB), (ch.obj (st k).idx).val c :=
                (Finset.sum_subtype (Finset.univ.filter (· ∉ TB)) (fun _ ↦ by simp)
                  (ch.obj (st k).idx).val).symm
              rw [hleft, Finset.sum_coe_sort TB (ch.obj (st k).idx).val, hright]
              have hTB_filt : ∑ c ∈ TB, (ch.obj (st k).idx).val c =
                  ∑ c ∈ Finset.univ.filter (· ∈ TB), (ch.obj (st k).idx).val c :=
                Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl
              rw [hTB_filt]
              exact (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ TB)
                (ch.obj (st k).idx).val).trans (ch.obj (st k).idx).sum_eq_one }
        let π_L : MeasPartitionHom L (ch.obj (st k).idx) :=
          { toFun := fun l ↦ projL (eL l)
            surjective := fun c ↦ by
              by_cases hc : c ∈ TB
              · obtain ⟨s, hs⟩ : ∃ s : Fin m, g₀ s = eTB.symm ⟨c, hc⟩ := by
                  by_contra hemp; push Not at hemp
                  have h1 := hg₀_sum (eTB.symm ⟨c, hc⟩)
                  rw [Finset.filter_eq_empty_iff.mpr (fun s _ ↦ hemp s), Finset.sum_empty,
                    eTB.apply_symm_apply] at h1
                  linarith [(ch.obj (st k).idx).pos c]
                exact ⟨eL.symm (Sum.inl ⟨⟨c, hc⟩, ⟨s, hs⟩⟩), by simp [eL, projL]⟩
              · exact ⟨eL.symm (Sum.inr ⟨c, hc⟩), by simp [eL, projL]⟩
            sum_fiber_eq := fun c ↦ by
              have h1 : (∑ x : ι, if projL x = c then valL x else 0) =
                  (ch.obj (st k).idx).val c := by
                rw [Fintype.sum_sum_type, Fintype.sum_sigma]
                by_cases hc : c ∈ TB
                · have hright : (∑ d : { d : (ch.obj (st k).idx).P.cells // d ∉ TB },
                      if d.1 = c then (ch.obj (st k).idx).val d.1 else 0) = 0 :=
                    Finset.sum_eq_zero fun d _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd hc (h ▸ d.2)
                  rw [hright, add_zero, Finset.sum_eq_single (⟨c, hc⟩ : TB)
                    (fun d _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
                      ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne)
                    (fun h ↦ absurd (Finset.mem_univ _) h)]
                  simp only [valL, ↓reduceIte]
                  rw [← Finset.sum_subtype (Finset.univ.filter (fun s ↦ g₀ s = eTB.symm ⟨c, hc⟩))
                    (fun _ ↦ by simp) z]
                  have h2 := hg₀_sum (eTB.symm ⟨c, hc⟩); rw [eTB.apply_symm_apply] at h2
                  exact h2.symm
                · have hleft : (∑ d : TB, ∑ s : { s : Fin m // g₀ s = eTB.symm d },
                      if d.1 = c then z s.1 else 0) = 0 :=
                    Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun _ _ ↦
                      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ d.2) hc
                  dsimp only [projL, valL]
                  rw [hleft, zero_add, Finset.sum_eq_single (⟨c, hc⟩ : { d // d ∉ TB })
                    (fun d _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne)
                    (fun h ↦ absurd (Finset.mem_univ _) h)]
                  simp
              refine h1.symm.trans
                ((eL.sum_comp (fun x : ι ↦ if projL x = c then valL x else 0)).symm.trans ?_)
              dsimp only [L]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> rfl }
        obtain ⟨j, hij, r, hr_comm⟩ := hFraisse.2 (st k).idx L π_L
        let m_step : ℕ := max k j
        have hk_m : k ≤ m_step := le_max_left k j
        have hj_m : j ≤ (st m_step).idx :=
          (hidx_ge j).trans (realizingIdxLe hV ch hFraisse (le_max_right k j))
        let p : ch.obj (st m_step).idx ⟶ L := ch.proj hj_m ≫ r
        have hp_comm : p ≫ π_L = ch.proj (realizingIdxLe hV ch hFraisse hk_m) := by
          dsimp only [p]; rw [Category.assoc, hr_comm]; exact (ch.proj_trans hij hj_m).symm
        let TA : Finset L.P.cells := Finset.univ.filter fun l : L.P.cells ↦
          ∃ (c : TB) (s : Fin m) (hs : g₀ s = eTB.symm c), eL l = Sum.inl ⟨c, ⟨s, hs⟩⟩ ∧ g₁ s = 0
        let SW := Finset.univ.filter (fun q : (st m_step).Q.cells ↦ p.toFun ((st m_step).e q) ∈ TA)
        let W : TopologicalSpace.Clopens CantorSpace := SW.sup fun q ↦ q.1
        have hW_set : (W : Set CantorSpace) = ⋃ q ∈ SW, (q.1 : Set CantorSpace) :=
          finset_sup_coe_eq_iUnion SW fun q ↦ q.1
        refine ⟨W, ?_, Subtype.ext ?_⟩
        · intro x hxW; rw [hW_set, mem_iUnion₂] at hxW; obtain ⟨q, hqW, hxq⟩ := hxW
          obtain ⟨c, s, hs, hel, -⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hqW).2).2
          have hπ_eq : π_L.toFun (p.toFun ((st m_step).e q)) =
              (st k).e ((realizingRefinesLe hV ch hFraisse hk_m).toFun q) :=
            (congrArg (fun f : ch.obj (st m_step).idx ⟶ ch.obj (st k).idx ↦
              f.toFun ((st m_step).e q)) hp_comm).trans
              (realizingCompatLe hV ch hFraisse hk_m q).symm
          have hcTB : (st k).e ((realizingRefinesLe hV ch hFraisse hk_m).toFun q) ∈ TB := by
            rw [← hπ_eq]; change projL (eL _) ∈ TB; rw [hel]; exact c.2
          obtain ⟨q', hq'SB, hq'_eq⟩ := Finset.mem_image.mp hcTB
          rw [hB_union]
          exact mem_iUnion₂.mpr ⟨q', hq'SB,
            (st k).e.injective hq'_eq ▸ (realizingRefinesLe hV ch hFraisse hk_m).subset q hxq⟩
        · change ((ν (W : Set CantorSpace) : ℝ≥0) : ℝ) = a
          rw [hW_set, measure_biUnion_cells_real ν SW]; simp_rw [hν_cell m_step (le_trans hk hk_m)]
          have hsum_SW : (∑ q ∈ SW, (ch.obj (st m_step).idx).val ((st m_step).e q)) =
              ∑ l ∈ TA, L.val l := by
            have hSW_eq : SW = TA.biUnion (fun l ↦ Finset.univ.filter
                (fun q : (st m_step).Q.cells ↦ p.toFun ((st m_step).e q) = l)) := by
              ext q; simp only [SW, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact ⟨fun h ↦ ⟨p.toFun ((st m_step).e q), h, rfl⟩, fun ⟨l, hl, hql⟩ ↦ hql ▸ hl⟩
            rw [hSW_eq, Finset.sum_biUnion (fun _ _ _ _ hne ↦
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [sum_fiber_equiv (st m_step).e p.toFun l (ch.obj (st m_step).idx).val,
              ← p.sum_fiber_filter_eq l]
          have hsum_TA : (∑ l ∈ TA, L.val l) = a := by
            have ha0 : ![a, b - a] 0 = a := rfl; rw [← ha0, hg₁_sum 0]
            let idxTA (l : L.P.cells) (hl : l ∈ TA) : Fin m :=
              (Finset.mem_filter.mp hl).2.choose_spec.choose
            have mk_inl_eq : ∀ {c₁ c₂ : TB} {s₁ s₂ : Fin m}
                (hs1' : g₀ s₁ = eTB.symm c₁) (hs2' : g₀ s₂ = eTB.symm c₂),
                c₁ = c₂ → s₁ = s₂ →
                (Sum.inl ⟨c₁, ⟨s₁, hs1'⟩⟩ : ι) = Sum.inl ⟨c₂, ⟨s₂, hs2'⟩⟩ := by
              rintro _ _ _ _ _ _ rfl rfl; rfl
            have inl_snd_eq : ∀ {c₁ c₂ : TB} {s₁ s₂ : Fin m}
                {hs1' : g₀ s₁ = eTB.symm c₁} {hs2' : g₀ s₂ = eTB.symm c₂},
                (Sum.inl ⟨c₁, ⟨s₁, hs1'⟩⟩ : ι) = Sum.inl ⟨c₂, ⟨s₂, hs2'⟩⟩ → s₁ = s₂ := by
              rintro _ _ _ _ _ _ h; cases h; rfl
            refine Finset.sum_bij idxTA
              (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hl).2.choose_spec.choose_spec.choose_spec.2⟩)
              (fun l₁ hl₁ l₂ hl₂ h ↦ by
                have h1 := (Finset.mem_filter.mp hl₁).2.choose_spec.choose_spec.choose_spec.1
                have h2 := (Finset.mem_filter.mp hl₂).2.choose_spec.choose_spec.choose_spec.1
                have hs1 := (Finset.mem_filter.mp hl₁).2.choose_spec.choose_spec.choose
                have hs2 := (Finset.mem_filter.mp hl₂).2.choose_spec.choose_spec.choose
                have hc_eq := eTB.symm.injective (hs1.symm.trans ((congrArg g₀ h).trans hs2))
                apply eL.injective; rw [h1, h2]; exact mk_inl_eq hs1 hs2 hc_eq h)
              (fun s hs ↦ by
                have hs0 : g₁ s = 0 := (Finset.mem_filter.mp hs).2
                let c : TB := eTB (g₀ s)
                let hs_fib : g₀ s = eTB.symm c := (eTB.symm_apply_apply _).symm
                let l := eL.symm (Sum.inl ⟨c, ⟨s, hs_fib⟩⟩)
                have hl_eq : eL l = Sum.inl ⟨c, ⟨s, hs_fib⟩⟩ := eL.apply_symm_apply _
                have hl_mem : l ∈ TA :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, s, hs_fib, hl_eq, hs0⟩
                refine ⟨l, hl_mem, ?_⟩
                have hspec := (Finset.mem_filter.mp hl_mem).2.choose_spec.choose_spec.choose_spec.1
                exact inl_snd_eq (hspec.symm.trans hl_eq))
              (fun l hl ↦ by
                have h1 := (Finset.mem_filter.mp hl).2.choose_spec.choose_spec.choose_spec.1
                change valL (eL l) = z (idxTA l hl); rw [h1])
          exact hsum_SW.trans hsum_TA
  exact ⟨ν, isGoodMeasure_of_isOpenPosMeasure_and_hasSubsetCondition hfull_ν hsub_ν, hV_ν, hν_cell⟩

/-- Every group-like set `V` and good measure `μ` with `clopenValuesSet μ = V` admits a realizing
Fraïssé chain in `\mathcal{F}_V`. -/
theorem exists_isRealizingFraisseChain {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hgood : IsGoodMeasure μ)
    (hVμ : clopenValuesSet μ = V) :
    ∃ ch : MeasPartitionChain V, IsRealizingFraisseChain μ ch := by
  classical
  have : Countable (MeasPartition V) := countable_measPartition hV
  have : Nonempty (MeasPartition V) := ⟨trivialMeasPartition V hV⟩
  have : ∀ X Y : MeasPartition V, Countable (X ⟶ Y) := fun X Y ↦ countable_measPartitionHom X Y
  obtain ⟨ch₀, hFraisse₀⟩ := exists_isFraisseChain
    (fun E₁ E₂ ↦ let ⟨G, p₁, p₂, _⟩ := directed_measPartition hV E₁ E₂; ⟨G, ⟨p₁⟩, ⟨p₂⟩⟩)
    (fun {E₀ E₁ E₂} f₁ f₂ ↦ amalgamation_measPartition hV E₁ E₂ E₀ f₁ f₂)
  obtain ⟨ν, hgood_ν, hV_ν, hν_cell⟩ := exists_realizing_limit_measure hV ch₀ hFraisse₀
  obtain ⟨φ, hmap⟩ := exists_homeomorph_map_eq_of_isGoodMeasure hgood_ν hgood (hV_ν.trans hVμ.symm)
  let st := realizingSeq hV ch₀ hFraisse₀
  let R (n : ℕ) := mapClopenPartition φ (st (n + 1)).Q
  let eQR (n : ℕ) := mapClopenPartitionEquiv φ (st (n + 1)).Q
  let objR (n : ℕ) : MeasPartition V :=
    { P := R n, val := fun r ↦ ((μ (r.1 : Set CantorSpace) : ℝ≥0) : ℝ),
      mem_V := fun r ↦ hVμ.subset ⟨r.1, rfl⟩,
      pos := fun r ↦ clopenPartition_meas_pos hgood.1 (R n) r,
      sum_eq_one := sum_clopenPartition_meas_eq_one (R n) μ }
  let eIdx (n : ℕ) := (eQR n).symm.trans (st (n + 1)).e
  have hval_eq : ∀ (n : ℕ) (r : (objR n).P.cells),
      (objR n).val r = (ch₀.obj (st (n + 1)).idx).val (eIdx n r) := by
    intro n r
    have hm : μ (r.1 : Set CantorSpace) = ν (((eQR n).symm r).1 : Set CantorSpace) := by
      rw [← hmap, mapHomeomorph_apply, mapClopenPartitionEquiv_symm_coe φ (st (n + 1)).Q r,
        homeo_symm_image_eq_preimage, φ.injective.preimage_image]
    exact (congrArg NNReal.toReal hm).trans (hν_cell (n + 1) (Nat.le_add_left 1 n) _)
  let πQ (n : ℕ) := (realizingStepSucc hV ch₀ hFraisse₀ (n + 1) (st (n + 1))).2.2.1
  let hstep_ref : ∀ n : ℕ, (R (n + 1)).Refines (R n) := fun n ↦
    { toFun := fun r ↦ eQR n ((πQ n).toFun ((eQR (n + 1)).symm r))
      subset := fun r ↦ by
        rw [mapClopenPartitionEquiv_symm_coe φ (st (n + 2)).Q r]
        exact image_mono ((πQ n).subset _) }
  let hstep_mor : ∀ n : ℕ, MeasPartitionHom (objR (n + 1)) (objR n) := fun n ↦
    { toFun := (hstep_ref n).toFun, surjective := (hstep_ref n).surjective
      sum_fiber_eq := fun r ↦ by
        have hm := measure_biUnion_cells_real μ
          (Finset.univ.filter (fun r' : (R (n + 1)).cells ↦ (hstep_ref n).toFun r' = r))
        rw [← clopen_eq_biUnion_filter_of_refines (hstep_ref n) r, Finset.sum_filter] at hm
        convert hm }
  let ch : MeasPartitionChain V := { obj := objR, step := hstep_mor }
  have hstep_compat : ∀ (n : ℕ) (r : (objR (n + 1)).P.cells),
      eIdx n ((ch.step n).toFun r) =
        (ch₀.proj (realizingStepSucc hV ch₀ hFraisse₀ (n + 1) (st (n + 1))).2.1).toFun
          (eIdx (n + 1) r) := by
    intro n r; change eIdx n (eQR n ((πQ n).toFun ((eQR (n + 1)).symm r))) = _
    dsimp only [eIdx, Equiv.trans_apply]; rw [(eQR n).symm_apply_apply]
    exact (realizingStepSucc hV ch₀ hFraisse₀ (n + 1) (st (n + 1))).2.2.2 ((eQR (n + 1)).symm r)
  have hproj_compat : ∀ {i j : ℕ} (hij : i ≤ j) (r : (objR j).P.cells),
      eIdx i ((ch.proj hij).toFun r) =
        (ch₀.proj (realizingIdxLe hV ch₀ hFraisse₀ (Nat.add_le_add_right hij 1))).toFun
          (eIdx j r) := by
    intro i j; induction j with
    | zero =>
      intro hij _; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
      simp only [MeasPartitionChain.proj_refl, MeasPartitionHom.id_toFun, CatChain.proj_refl]; rfl
    | succ j ih =>
      intro hij r; rcases eq_or_lt_of_le hij with rfl | hlt
      · simp only [MeasPartitionChain.proj_refl, MeasPartitionHom.id_toFun, CatChain.proj_refl]; rfl
      · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
        rw [ch.proj_succ hij', MeasPartitionHom.comp_toFun, ih hij', hstep_compat j r]
        exact (congrArg (fun f : ch₀.obj (st (j + 2)).idx ⟶ ch₀.obj (st (i + 1)).idx ↦
          f.toFun (eIdx (j + 1) r)) (ch₀.proj_trans (realizingIdxLe hV ch₀ hFraisse₀
            (Nat.add_le_add_right hij' 1))
            (realizingStepSucc hV ch₀ hFraisse₀ (j + 1) (st (j + 1))).2.1)).symm
  have hidx_ge : ∀ m : ℕ, m ≤ (st m).idx := Nat.rec (Nat.zero_le _) fun m ih ↦
    Nat.succ_le_of_lt (lt_of_le_of_lt ih (exists_next_fraisse_clopenPartition hV ch₀ hFraisse₀ m
      (st m).idx (st m).Q (st m).e).choose_spec.choose)
  let transportDom {m : ℕ} {A : MeasPartition V}
      (f : ch₀.obj (st (m + 1)).idx ⟶ A) : ch.obj m ⟶ A :=
    { toFun := fun r ↦ f.toFun (eIdx m r), surjective := f.surjective.comp (eIdx m).surjective
      sum_fiber_eq := fun a ↦ by
        rw [f.sum_fiber_eq a, ← (eIdx m).sum_comp (fun c ↦
          let _ := Classical.propDecidable; if f.toFun c = a then (ch₀.obj _).val c else 0)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hval_eq m r] }
  refine ⟨ch, ?_, ?_, ?_, ?_, ?_⟩
  · intro A; obtain ⟨m, ⟨rA⟩⟩ := hFraisse₀.1 A
    exact ⟨m, ⟨transportDom (ch₀.proj ((Nat.le_succ m).trans (hidx_ge (m + 1))) ≫ rA)⟩⟩
  · intro i A π
    let π' : A ⟶ ch₀.obj (st (i + 1)).idx :=
      { toFun := fun a ↦ eIdx i (π.toFun a), surjective := (eIdx i).surjective.comp π.surjective
        sum_fiber_eq := fun c ↦ by
          have hc : c = eIdx i ((eIdx i).symm c) := ((eIdx i).apply_symm_apply c).symm
          rw [hc, ← hval_eq i ((eIdx i).symm c), π.sum_fiber_eq ((eIdx i).symm c)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases h2 : π.toFun a = (eIdx i).symm c
          · simp only [h2, ↓reduceIte]
          · have h3 : eIdx i (π.toFun a) ≠ eIdx i ((eIdx i).symm c) :=
              fun h ↦ h2 ((eIdx i).injective h)
            simp only [h2, h3, ↓reduceIte] }
    obtain ⟨m, him, r₀, hr₀_comm⟩ := hFraisse₀.2 (st (i + 1)).idx A π'
    let j : ℕ := max i m
    have hm_idxj : m ≤ (st (j + 1)).idx :=
      (le_max_right i m).trans ((Nat.le_succ j).trans (hidx_ge (j + 1)))
    refine ⟨j, le_max_left i m, transportDom (ch₀.proj hm_idxj ≫ r₀),
      MeasPartitionHom.ext fun x ↦ ?_⟩
    apply (eIdx i).injective; rw [hproj_compat (le_max_left i m) x]
    exact (congrArg (fun g : ch₀.obj _ ⟶ ch₀.obj _ ↦ g.toFun _) hr₀_comm).trans
      (congrArg (fun g : ch₀.obj _ ⟶ ch₀.obj _ ↦ g.toFun _) (ch₀.proj_trans him hm_idxj)).symm
  · intro n r; exact (hstep_ref n).subset r
  · intro _ _; rfl
  · intro P
    obtain ⟨N, ⟨π_cyl⟩⟩ :=
      exists_clopenPartition_refines_clopenPartition (mapClopenPartition φ.symm P)
    let ρ := cylinderPartition_refines_of_le (Nat.le_succ N)
    let eP_pull := mapClopenPartitionEquiv φ.symm P
    refine ⟨N, ⟨{ toFun := fun r ↦ eP_pull.symm (π_cyl.toFun (ρ.toFun ((st (N + 1)).cQ.toFun
      ((eQR N).symm r)))), subset := fun r ↦ ?_ }⟩⟩
    let q := (eQR N).symm r; let p_pull := π_cyl.toFun (ρ.toFun ((st (N + 1)).cQ.toFun q))
    rw [mapClopenPartitionEquiv_symm_coe φ (st (N + 1)).Q r]
    rintro _ ⟨x, hxq, rfl⟩
    have hxp := ((st (N + 1)).cQ.subset q).trans ((ρ.subset _).trans (π_cyl.subset _)) hxq
    rw [mapClopenPartitionEquiv_symm_coe φ.symm P p_pull] at hxp
    rcases hxp with ⟨z, hzp, hzx⟩; rwa [show φ x = z by rw [← hzx, φ.apply_symm_apply]]

end RealizingChain

/-! ### 3. Directedness Characterization of the Rokhlin Property (Theorem 4.8) -/

section DirectednessCriterion

/-- **Theorem 4.8 (`\label{th:Dense}`)**: When `V` is group-like and `μ` is a good Borel
probability measure on `2^ℕ` with `clopenValuesSet μ = V`, the category `\mathcal{M}_V` is
directed if and only if `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the Rokhlin property. -/
theorem isDirectedCat_balancedPartMatrix_iff_hasRokhlinProperty
    {V : Set ℝ} (hV : IsGroupLike V) {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hVμ : clopenValuesSet μ = V) :
    IsDirectedCat (BalancedPartMatrix V μ) ↔
      HasRokhlinProperty (MeasurePreservingHomeo μ) := by
  classical
  have hfull := hgood.1
  have hbas := isTopologicalBasis_matrixCompatSet (V := V) hfull hVμ.subset
  refine ⟨fun hdir ↦ ?_, fun hrokh ↦ ?_⟩
  · have : Countable V := hV.countable
    let W (A : BalancedPartMatrix V μ) : Set (MeasurePreservingHomeo μ) :=
      { f : MeasurePreservingHomeo μ | ∃ φ : MeasurePreservingHomeo μ,
        φ * f * φ⁻¹ ∈ matrixCompatSet μ A }
    have hW_open : ∀ A : BalancedPartMatrix V μ, IsOpen (W A) := fun A ↦ by
      rw [show W A = ⋃ φ : MeasurePreservingHomeo μ,
          (fun f : MeasurePreservingHomeo μ ↦ φ * f * φ⁻¹) ⁻¹' matrixCompatSet μ A by
        ext f; simp [W]]
      exact isOpen_iUnion fun φ ↦ (isClopen_matrixCompatSet μ A).isOpen.preimage
        ((continuous_const.mul continuous_id).mul continuous_const)
    have hW_dense : ∀ A : BalancedPartMatrix V μ, Dense (W A) := fun A ↦ by
      rw [hbas.dense_iff]; intro U hU _; rcases hU with ⟨B, rfl⟩
      obtain ⟨C, ⟨p⟩, ⟨q⟩⟩ := hdir A B
      obtain ⟨hp, hhp⟩ := partMorSet_nonempty_of_hom hgood p
      obtain ⟨hq, hhq⟩ := partMorSet_nonempty_of_hom hgood q
      obtain ⟨f₀, hf₀⟩ := matrixCompatSet_nonempty hV hgood hVμ C
      refine ⟨hq * f₀ * hq⁻¹, conj_mem_matrixCompatSet_of_hom q hf₀ hhq, ⟨hp * hq⁻¹, ?_⟩⟩
      rw [show (hp * hq⁻¹) * (hq * f₀ * hq⁻¹) * (hp * hq⁻¹)⁻¹ = hp * f₀ * hp⁻¹ by simp [mul_assoc]]
      exact conj_mem_matrixCompatSet_of_hom p hf₀ hhp
    obtain ⟨f, hf_all⟩ := (dense_iInter_of_isOpen hW_open hW_dense).nonempty
    refine ⟨f, ?_⟩; rw [hbas.dense_iff]; intro U hU _; rcases hU with ⟨A, rfl⟩
    obtain ⟨φ, hφA⟩ := mem_iInter.mp hf_all A; exact ⟨φ * f * φ⁻¹, hφA, ⟨φ, rfl⟩⟩
  · obtain ⟨f, hdense⟩ := hrokh
    obtain ⟨ch, hch⟩ := exists_isRealizingFraisseChain hV hgood hVμ
    let B (n : ℕ) : BalancedPartMatrix V μ := balancedPartMatrixOfHomeo hVμ (ch.obj n).P f
    have hfB : ∀ n : ℕ, f ∈ matrixCompatSet μ (B n) := fun _ _ _ ↦ rfl
    have hproj_ref : ∀ {m n : ℕ} (hmn : m ≤ n), (ch.proj hmn).IsClopenRefinement := by
      intro m n; induction n with
      | zero => intro hmn; obtain rfl := Nat.eq_zero_of_le_zero hmn; intro q; simp
      | succ k ihk =>
        intro hmn; rcases eq_or_lt_of_le hmn with rfl | hlt
        · intro q; simp
        · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
          rw [ch.proj_succ hmk]; intro q
          exact (hch.2.2.1 k q).trans (ihk hmk ((ch.step k).toFun q))
    have hB_hom : ∀ {m n : ℕ} (hmn : m ≤ n), Nonempty (B n ⟶ B m) := fun hmn ↦
      ⟨(isPiLift_balancedPartMatrixOfHomeo hVμ (hfB _)
        { toFun := (ch.proj hmn).toFun, subset := hproj_ref hmn }).choose⟩
    have hex_hom : ∀ A : BalancedPartMatrix V μ, ∃ n : ℕ, Nonempty (B n ⟶ A) := fun A ↦ by
      obtain ⟨g, hgA, h, rfl⟩ := hdense.inter_open_nonempty (matrixCompatSet μ A)
        (isClopen_matrixCompatSet μ A).isOpen (matrixCompatSet_nonempty hV hgood hVμ A)
      let eP_pull := mapClopenPartitionEquiv h.1.symm A.P
      obtain ⟨n, ⟨π⟩⟩ := hch.2.2.2.2 (mapClopenPartition h.1.symm A.P)
      let p : (ch.obj n).P.cells → A.P.cells := fun q ↦ eP_pull.symm (π.toFun q)
      have hh_part : h ∈ partMorSet μ p := by
        rintro q _ ⟨x, hxq, rfl⟩; have hx_pull := π.subset q hxq
        rw [mapClopenPartitionEquiv_symm_coe h.1.symm A.P (π.toFun q)] at hx_pull
        rcases hx_pull with ⟨z, hzp, hzx⟩; rwa [show h.1 x = z by rw [← hzx, h.1.apply_symm_apply]]
      have hp_surj : Function.Surjective p := fun a ↦ by
        obtain ⟨y, hya⟩ := A.P.nonempty_cells a.1 a.2
        obtain ⟨q, hxq, -⟩ := (ch.obj n).P.existsUnique_mem (h.1.symm y)
        have hy_pq : y ∈ ((p q).1 : Set CantorSpace) := by
          have h1 := hh_part q ⟨h.1.symm y, hxq, rfl⟩; rwa [h.1.apply_symm_apply] at h1
        refine ⟨q, Subtype.ext ?_⟩; by_contra hne
        exact Set.disjoint_left.mp (A.P.pairwiseDisjoint (p q).2 a.2 hne) hy_pq hya
      have hmor : IsBalancedMor (Matrix.of (B n).mat) (Matrix.of A.mat) p := by
        refine (isBalancedMor_iff_filter _ _ p).mpr ⟨hp_surj, fun a a' ↦ ?_⟩
        simp only [Matrix.of_apply, B, balancedPartMatrixOfHomeo]
        rw [← hgA a a']; exact measure_conj_inter_eq_sum_of_partMor p hh_part a a'
      exact ⟨n, ⟨BalancedPartMatrixHom.mkOfIsBalancedMor p hmor⟩⟩
    intro A₀ A₁
    obtain ⟨n₀, ⟨r₀⟩⟩ := hex_hom A₀; obtain ⟨n₁, ⟨r₁⟩⟩ := hex_hom A₁
    obtain ⟨u₀⟩ := hB_hom (le_max_left n₀ n₁); obtain ⟨u₁⟩ := hB_hom (le_max_right n₀ n₁)
    exact ⟨B (max n₀ n₁), ⟨u₀ ≫ r₀⟩, ⟨u₁ ≫ r₁⟩⟩

end DirectednessCriterion

/-! ### 4. Weak Amalgamation and Strong Rokhlin Property (Theorem 4.9, Corollary 4.10) -/

section WeakAmalgamationAndStrongRokhlin

/-- **Theorem 4.9 (`\label{th:CAMImpliesNonMeager}`)**: When `V` is group-like, `μ` is a good
Borel probability measure on `2^ℕ` with `clopenValuesSet μ = V`, and `\mathcal{M}_V` has weak
amalgamation, `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` admits a non-meager conjugacy class. -/
theorem exists_nonmeager_conjugacyClass_of_hasWeakAmalgamation
    {V : Set ℝ} (hV : IsGroupLike V) {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hVμ : clopenValuesSet μ = V)
    (hwam : HasWeakAmalgamation (BalancedPartMatrix V μ)) :
    ∃ g : MeasurePreservingHomeo μ, ¬ IsMeagre (conjugacyClass g) := by
  classical
  have hfull := hgood.1
  have hmax := ((isGoodMeasure_iff_maximal_and_ultrahomogeneous hfull).mpr hgood).1
  have hbas := isTopologicalBasis_matrixCompatSet (V := V) hfull hVμ.subset
  obtain ⟨ch, hch⟩ := exists_isRealizingFraisseChain hV hgood hVμ
  refine exists_nonmeager_conjugacyClass_of_rosendal fun U₀ hU₀o h1U₀ W hWo ⟨w₀, hw₀W⟩ ↦ ?_
  obtain ⟨U₁, U₂, hU₁o, hU₂o, h1U₁, h1U₂, hU₁₂_sub⟩ := isOpen_prod_iff.mp
    (hU₀o.preimage (continuous_fst.mul continuous_snd.inv :
      Continuous fun p : MeasurePreservingHomeo μ × MeasurePreservingHomeo μ ↦ p.1 * p.2⁻¹))
    1 1 (by simpa using h1U₀)
  let U := (U₁ ∩ U₂) ∩ (Inv.inv ⁻¹' (U₁ ∩ U₂))
  have hUo : IsOpen U := (hU₁o.inter hU₂o).inter ((hU₁o.inter hU₂o).preimage continuous_inv)
  have h1U : (1 : MeasurePreservingHomeo μ) ∈ U := ⟨⟨h1U₁, h1U₂⟩, by simpa using ⟨h1U₁, h1U₂⟩⟩
  have hUU : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U₀ := fun x hx y hy ↦ by
    simpa using hU₁₂_sub (mk_mem_prod hx.1.1 hy.2.2)
  obtain ⟨_, ⟨⟨A, rfl⟩, h1A⟩, hAU⟩ := hbas.nhds_hasBasis.mem_iff.mp (hUo.mem_nhds h1U)
  obtain ⟨_, ⟨⟨A_W, rfl⟩, hw₀AW⟩, hAW_W⟩ := hbas.nhds_hasBasis.mem_iff.mp (hWo.mem_nhds hw₀W)
  let A_star := balancedPartMatrixOfHomeo hVμ (A_W.P.sup A.P) w₀
  let π_A := A_W.P.refinesRight A.P
  have hAstar_W : matrixCompatSet μ A_star ⊆ W :=
    ((isPiLift_balancedPartMatrixOfHomeo hVμ hw₀AW
      (A_W.P.refinesLeft A.P)).matrixCompatSet_subset).trans hAW_W
  have hpart_A_sub_U : partMorSet μ (_root_.id : A.P.cells → A.P.cells) ⊆ U := by
    intro g hg; refine hAU fun a a' ↦ ?_
    have hcell_eq : (g.1 : CantorSpace → CantorSpace) '' (a.1 : Set CantorSpace) =
        (a.1 : Set CantorSpace) := by
      refine Subset.antisymm (hg a) fun y hya ↦ ?_
      obtain ⟨b, hxb, -⟩ := A.P.existsUnique_mem (g.1.symm y)
      have hab : a = b := by
        by_contra hne
        exact Set.disjoint_left.mp (A.P.pairwiseDisjoint a.2 b.2 (Subtype.coe_ne_coe.mpr hne))
          hya (hg b ⟨g.1.symm y, hxb, g.1.apply_symm_apply y⟩)
      subst hab; exact ⟨g.1.symm y, hxb, g.1.apply_symm_apply y⟩
    rw [hcell_eq, ← h1A a a',
      show ((1 : MeasurePreservingHomeo μ).1 : CantorSpace → CantorSpace) = _root_.id from rfl,
      image_id]
  obtain ⟨B₀, p₀, hwam_B₀⟩ := hwam A_star
  obtain ⟨_, B, _, r_B, hr_B_sub⟩ := exists_reverseProjection_of_fraisse hV hfull hmax hVμ hch p₀
  let p_B : B ⟶ A_star := r_B ≫ p₀
  have hbas_B := isTopologicalBasis_piLift (V := V) hfull hVμ.subset B
  refine ⟨matrixCompatSet μ B, (isClopen_matrixCompatSet μ B).isOpen,
    matrixCompatSet_nonempty hV hgood hVμ B,
    IsPiLift.matrixCompatSet_subset ⟨p_B, hr_B_sub⟩ |>.trans hAstar_W, ?_⟩
  intro W₁ hW₁o ⟨w₁, hw₁⟩ hW₁B W₂ hW₂o ⟨w₂, hw₂⟩ hW₂B
  obtain ⟨_, ⟨⟨C, ⟨p_CB, hp_CB_sub⟩, rfl⟩, _⟩, hCB_sub⟩ := hbas_B.nhds_hasBasis.mem_iff.mp
    ((hW₁o.preimage continuous_subtype_val).mem_nhds
      (show (⟨w₁, hW₁B hw₁⟩ : matrixCompatSet μ B) ∈ Subtype.val ⁻¹' W₁ from hw₁))
  obtain ⟨_, ⟨⟨D, ⟨p_DB, hp_DB_sub⟩, rfl⟩, _⟩, hDB_sub⟩ := hbas_B.nhds_hasBasis.mem_iff.mp
    ((hW₂o.preimage continuous_subtype_val).mem_nhds
      (show (⟨w₂, hW₂B hw₂⟩ : matrixCompatSet μ B) ∈ Subtype.val ⁻¹' W₂ from hw₂))
  obtain ⟨E, s_C, s_D, hcomm_E⟩ := hwam_B₀ (p_CB ≫ r_B) (p_DB ≫ r_B)
  have hcomm_Astar : s_C ≫ p_CB ≫ p_B = s_D ≫ p_DB ≫ p_B := by
    dsimp only [p_B]; simp only [← Category.assoc] at hcomm_E ⊢; rw [hcomm_E]
  obtain ⟨_, F, _, r, hr_sub⟩ :=
    exists_reverseProjection_of_fraisse hV hfull hmax hVμ hch (s_D ≫ p_DB ≫ p_B)
  obtain ⟨f_F, hf_F⟩ := matrixCompatSet_nonempty hV hgood hVμ F
  obtain ⟨g_C, hg_C⟩ := partMorSet_nonempty_of_hom hgood (r ≫ s_C)
  obtain ⟨g_D, hg_D⟩ := partMorSet_nonempty_of_hom hgood (r ≫ s_D)
  have hg_in_U : ∀ {X : BalancedPartMatrix V μ} {s_X : E ⟶ X} {p_XB : X ⟶ B}
      {g_X : MeasurePreservingHomeo μ}, g_X ∈ partMorSet μ (r ≫ s_X).toFun →
      (∀ c : X.P.cells, (c.1 : Set CantorSpace) ⊆ ((p_XB.toFun c).1 : Set CantorSpace)) →
      (∀ x : F.P.cells,
        (x.1 : Set CantorSpace) ⊆ (((r ≫ s_X ≫ p_XB ≫ p_B).toFun x).1 : Set CantorSpace)) →
      g_X ∈ U := by
    intro X s_X p_XB g_X hg_X hp_XB_sub hr_sub_X
    refine hpart_A_sub_U fun a y hya ↦ ?_; rcases hya with ⟨z, hza, rfl⟩
    obtain ⟨x, hzx, -⟩ := F.P.existsUnique_mem z
    have h3 : π_A.toFun ((r ≫ s_X ≫ p_XB ≫ p_B).toFun x) = a := by
      apply Subtype.ext; by_contra hne
      exact Set.disjoint_left.mp
        (A.P.pairwiseDisjoint (π_A.toFun ((r ≫ s_X ≫ p_XB ≫ p_B).toFun x)).2 a.2 hne)
        (π_A.subset _ (hr_sub_X x hzx)) hza
    rw [← h3]; exact π_A.subset _ ((hp_XB_sub _).trans (hr_B_sub _) (hg_X x ⟨z, hzx, rfl⟩))
  have hg_C_in_U : g_C ∈ U := hg_in_U hg_C hp_CB_sub fun x ↦ by
    rw [show r ≫ s_C ≫ p_CB ≫ p_B = r ≫ s_D ≫ p_DB ≫ p_B by rw [hcomm_Astar]]; exact hr_sub x
  have hg_D_in_U : g_D ∈ U := hg_in_U hg_D hp_DB_sub hr_sub
  have hC_mem := conj_mem_matrixCompatSet_of_hom (r ≫ s_C) hf_F hg_C
  have hD_mem := conj_mem_matrixCompatSet_of_hom (r ≫ s_D) hf_F hg_D
  refine ⟨g_D * g_C⁻¹, hUU g_D hg_D_in_U g_C⁻¹ ⟨hg_C_in_U.2, by simpa using hg_C_in_U.1⟩,
    g_D * f_F * g_D⁻¹, ⟨g_C * f_F * g_C⁻¹, @hCB_sub
      ⟨_, IsPiLift.matrixCompatSet_subset ⟨p_CB, hp_CB_sub⟩ hC_mem⟩ hC_mem, by simp [mul_assoc]⟩,
    @hDB_sub ⟨_, IsPiLift.matrixCompatSet_subset ⟨p_DB, hp_DB_sub⟩ hD_mem⟩ hD_mem⟩

/-- **Corollary 4.10 (`\label{co:Directed&CAMImpliesNonMeager}`)**: If `V` is group-like, `μ` is a
good Borel probability measure on `2^ℕ` with `clopenValuesSet μ = V`, and `\mathcal{M}_V` is
directed and has weak amalgamation, then `\mathrm{Homeo}(2^{\mathbb{N}}, \mu)` has the strong
Rokhlin property. -/
theorem hasStrongRokhlinProperty_of_isDirectedCat_and_hasWeakAmalgamation
    {V : Set ℝ} (hV : IsGroupLike V) {μ : ProbabilityMeasure CantorSpace}
    (hgood : IsGoodMeasure μ) (hVμ : clopenValuesSet μ = V)
    (hdir : IsDirectedCat (BalancedPartMatrix V μ))
    (hwam : HasWeakAmalgamation (BalancedPartMatrix V μ)) :
    HasStrongRokhlinProperty (MeasurePreservingHomeo μ) :=
  hasStrongRokhlinProperty_of_hasRokhlinProperty_and_exists_nonmeager
    ((isDirectedCat_balancedPartMatrix_iff_hasRokhlinProperty hV hgood hVμ).mp hdir)
    (exists_nonmeager_conjugacyClass_of_hasWeakAmalgamation hV hgood hVμ hwam)

end WeakAmalgamationAndStrongRokhlin

/-! ### 5. Subcategory Reductions to Cycle Matrices `\mathcal{C}_V` -/

section CycleSubcategoryReductions

/-- Directedness of `\mathcal{M}_V` follows from directedness of the cofinal subcategory
`\mathcal{C}_V` of cycle partition matrices. -/
theorem isDirectedCat_balancedPartMatrix_of_cycle
    {V : Set ℝ} (hV : IsGroupLike V) {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V)
    (hdir : IsDirectedCat
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix)) :
    IsDirectedCat (BalancedPartMatrix V μ) :=
  ((isCofinalSubcat_isCyclePartMatrix hV hfull hmax hVμ).isDirectedCat_iff).mpr
    fun A₀ hA₀ A₁ hA₁ ↦
      let ⟨B, ⟨q₀⟩, ⟨q₁⟩⟩ := hdir ⟨A₀, hA₀⟩ ⟨A₁, hA₁⟩; ⟨B.obj, B.property, ⟨q₀.hom⟩, ⟨q₁.hom⟩⟩

/-- Weak amalgamation of `\mathcal{M}_V` follows from cofinal amalgamation of the cofinal
subcategory `\mathcal{C}_V` of cycle partition matrices. -/
theorem hasWeakAmalgamation_balancedPartMatrix_of_cycle_cofinal
    {V : Set ℝ} (hV : IsGroupLike V) {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V)
    (hcam : HasCofinalAmalgamation
      (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix)) :
    HasWeakAmalgamation (BalancedPartMatrix V μ) := by
  rcases hcam with ⟨S₀, hcof₀, hamalg₀⟩
  refine HasCofinalAmalgamation.hasWeakAmalgamation
    ⟨ObjectProperty.FullSubcategory.obj '' S₀, fun A ↦ ?_, ?_⟩
  · obtain ⟨C, hC_cyc, ⟨p⟩⟩ := isCofinalSubcat_isCyclePartMatrix hV hfull hmax hVμ A
    obtain ⟨B, hBS₀, ⟨q⟩⟩ := hcof₀ ⟨C, hC_cyc⟩
    exact ⟨B.obj, ⟨B, hBS₀, rfl⟩, ⟨q.hom ≫ p⟩⟩
  · rintro A B₀ B₁ ⟨A', hA', rfl⟩ ⟨B₀', hB₀', rfl⟩ ⟨B₁', hB₁', rfl⟩ r₀ r₁
    obtain ⟨D', hD', s₀, s₁, hcomm⟩ := hamalg₀ hA' hB₀' hB₁' ⟨r₀⟩ ⟨r₁⟩
    exact ⟨D'.obj, ⟨D', hD', rfl⟩, s₀.hom, s₁.hom, congrArg InducedCategory.Hom.hom hcomm⟩

end CycleSubcategoryReductions

end Papers.arxiv_2501_17098
