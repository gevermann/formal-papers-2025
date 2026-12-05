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

public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.Ultrahomogeneous

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Measure.ProjectiveLimit.Nat

/-!
# Clopen-Measure, Cylinder-Extension, and Good-Measure Helpers

This module provides shared helper lemmas for `Papers.«arxiv-2501.17098».ExamplesAndGenericity`:

1. Real-valued clopen measure arithmetic (`clopenMeas`) and countable clopen partitions
   (`prefixClopen`, `prefixPartition`).
2. Projective cylinder extension (`exists_measure_of_cylinder_weights`) via
   `TauCeti.Measure.exists_map_frestrictLe_eq`.
3. Good-measure invariance under homeomorphisms (`isGoodMeasure_mapHomeomorph`), maximality of
   good measures (`isMaximalMeasure_of_isGoodMeasure`), and back-and-forth conjugacy
   (`exists_homeomorph_map_eq_of_isGoodMeasureAux`,
   `isUltrahomogeneousMeasure_of_isGoodMeasureAux`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

section ClopenMeasureHelpers

/-- Real-valued measure `((μ U : ℝ≥0) : ℝ)` of a clopen subset `U` of `CantorSpace`. -/
noncomputable def clopenMeas (μ : ProbabilityMeasure CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) : ℝ :=
  ((μ (U : Set CantorSpace) : ℝ≥0) : ℝ)

lemma clopenMeas_nonneg (μ : ProbabilityMeasure CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) : 0 ≤ clopenMeas μ U :=
  NNReal.coe_nonneg _

lemma clopenMeas_le_one (μ : ProbabilityMeasure CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) : clopenMeas μ U ≤ 1 :=
  NNReal.coe_le_one.mpr (μ.apply_le_one _)

@[simp]
lemma clopenMeas_bot (μ : ProbabilityMeasure CantorSpace) :
    clopenMeas μ ⊥ = 0 := by
  simp [clopenMeas]

@[simp]
lemma clopenMeas_top (μ : ProbabilityMeasure CantorSpace) :
    clopenMeas μ ⊤ = 1 := by
  simp [clopenMeas]

lemma clopenMeas_sup_of_disjoint (μ : ProbabilityMeasure CantorSpace)
    {U W : TopologicalSpace.Clopens CantorSpace}
    (hdisj : Disjoint (U : Set CantorSpace) (W : Set CantorSpace)) :
    clopenMeas μ (U ⊔ W) = clopenMeas μ U + clopenMeas μ W := by
  have hunion : (μ : Measure CantorSpace) ((U : Set CantorSpace) ∪ (W : Set CantorSpace)) =
      (μ : Measure CantorSpace) (U : Set CantorSpace) +
        (μ : Measure CantorSpace) (W : Set CantorSpace) :=
    measure_union hdisj W.isClopen.isClosed.measurableSet
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.coe_add, ENNReal.coe_inj]
    at hunion
  exact congrArg NNReal.toReal hunion

lemma clopenMeas_compl (μ : ProbabilityMeasure CantorSpace)
    (U : TopologicalSpace.Clopens CantorSpace) :
    clopenMeas μ Uᶜ = 1 - clopenMeas μ U := by
  have h := clopenMeas_sup_of_disjoint μ (U := U) (W := Uᶜ) disjoint_compl_right
  rw [sup_compl_eq_top, clopenMeas_top] at h
  linarith

lemma clopenMeas_sdiff (μ : ProbabilityMeasure CantorSpace)
    {U W : TopologicalSpace.Clopens CantorSpace}
    (hsub : (W : Set CantorSpace) ⊆ (U : Set CantorSpace)) :
    clopenMeas μ (U \ W) = clopenMeas μ U - clopenMeas μ W := by
  have hdisj : Disjoint (W : Set CantorSpace) ((U \ W : TopologicalSpace.Clopens CantorSpace) :
      Set CantorSpace) := disjoint_sdiff_self_right
  have hsup : W ⊔ (U \ W) = U :=
    TopologicalSpace.Clopens.ext (union_sdiff_cancel hsub)
  have h := clopenMeas_sup_of_disjoint μ hdisj
  rw [hsup] at h
  linarith

lemma clopenMeas_pos_of_nonempty {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    {U : TopologicalSpace.Clopens CantorSpace} (hU : (U : Set CantorSpace).Nonempty) :
    0 < clopenMeas μ U := by
  have hne0 := hfull.open_pos _ U.isClopen.isOpen hU
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hne0
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mp hne0))

lemma clopenMeas_eq_zero_iff {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (U : TopologicalSpace.Clopens CantorSpace) :
    clopenMeas μ U = 0 ↔ U = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ by simp [hbot]⟩
  by_contra hne
  have hUne : (U : Set CantorSpace).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun hemp ↦ hne (TopologicalSpace.Clopens.ext hemp)
  linarith [clopenMeas_pos_of_nonempty hfull hUne]

lemma clopenMeas_biUnion_finset {ι : Type*} (μ : ProbabilityMeasure CantorSpace)
    (S : Finset ι) (f : ι → TopologicalSpace.Clopens CantorSpace)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun i ↦ (f i : Set CantorSpace))) :
    ((μ (⋃ i ∈ S, (f i : Set CantorSpace)) : ℝ≥0) : ℝ) =
      ∑ i ∈ S, clopenMeas μ (f i) := by
  have hm := measure_biUnion_finset (μ := (μ : Measure CantorSpace)) hdisj
    (fun i _ ↦ (f i).isClopen.isClosed.measurableSet)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hm
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hm
  have hnn : μ (⋃ i ∈ S, (f i : Set CantorSpace)) = ∑ i ∈ S, μ (f i : Set CantorSpace) := by
    rw [← ENNReal.coe_inj]
    push_cast
    exact hm
  change ((μ (⋃ i ∈ S, (f i : Set CantorSpace)) : ℝ≥0) : ℝ) =
    ∑ i ∈ S, ((μ (f i : Set CantorSpace) : ℝ≥0) : ℝ)
  rw [hnn, NNReal.coe_sum]

lemma exists_finset_wordCylinder_eq_clopen (U : TopologicalSpace.Clopens CantorSpace) :
    ∃ S : Finset (List Bool),
      (U : Set CantorSpace) = ⋃ w ∈ S, PiNat.wordCylinder w := by
  classical
  let W := { w : List Bool // PiNat.wordCylinder w ⊆ (U : Set CantorSpace) }
  have hcov : (U : Set CantorSpace) ⊆ ⋃ w : W, PiNat.wordCylinder w.1 := by
    intro x hxU
    obtain ⟨n, hcyl⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen U.isClopen.isOpen hxU
    refine mem_iUnion.mpr ⟨⟨List.ofFn fun i : Fin n ↦ x i, hcyl⟩, ?_⟩
    rw [PiNat.mem_wordCylinder_iff]
    intro _ _
    simp
  obtain ⟨S, hS_cov⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun w : W ↦ PiNat.wordCylinder w.1) (fun w ↦ PiNat.isOpen_wordCylinder w.1) hcov
  refine ⟨S.image Subtype.val, ?_⟩
  ext z
  simp only [Finset.mem_image, mem_iUnion, exists_prop]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS_cov hz)
    exact ⟨w.1, ⟨w, hwS, rfl⟩, hzw⟩
  · rintro ⟨_, ⟨w, _, rfl⟩, hzw⟩
    exact w.2 hzw

lemma countable_clopens_cantorSpace :
    Countable (TopologicalSpace.Clopens CantorSpace) := by
  classical
  let fromFinset : Finset (List Bool) → TopologicalSpace.Clopens CantorSpace :=
    fun S ↦ ⟨⋃ w ∈ S, PiNat.wordCylinder w, by
      induction S using Finset.induction_on with
      | empty => simp [isClopen_empty]
      | @insert a S _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (PiNat.isClopen_wordCylinder a).union ih⟩
  refine Function.Surjective.countable (f := fromFinset) fun U ↦ ?_
  obtain ⟨S, hS⟩ := exists_finset_wordCylinder_eq_clopen U
  exact ⟨S, TopologicalSpace.Clopens.ext hS.symm⟩

/-- Cylinder clopen subset of `CantorSpace` determined by fixing coordinates `0 .. n` to `s`. -/
def prefixClopen (n : ℕ) (s : ∀ _ : Finset.Iic n, Bool) :
    TopologicalSpace.Clopens CantorSpace :=
  ⟨PiNat.wordCylinder (List.ofFn fun i : Fin (n + 1) ↦
    s ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.2)⟩),
    PiNat.isClopen_wordCylinder _⟩

lemma mem_prefixClopen_iff (n : ℕ) (s : ∀ _ : Finset.Iic n, Bool) (x : CantorSpace) :
    x ∈ (prefixClopen n s : Set CantorSpace) ↔ ∀ i : Finset.Iic n, x i.1 = s i := by
  simp only [prefixClopen, TopologicalSpace.Clopens.coe_mk, PiNat.mem_wordCylinder_iff,
    List.length_ofFn, List.getElem_ofFn]
  refine ⟨fun h i ↦ h i.1 (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)), fun h _ hi ↦ ?_⟩
  exact h ⟨_, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hi)⟩

/-- Partition of `CantorSpace` into all cylinder clopen sets of prefix length `n + 1`. -/
noncomputable def prefixPartition (n : ℕ) : ClopenPartition where
  cells := by
    classical
    exact Finset.univ.image (prefixClopen n)
  nonempty_cells := by
    classical
    intro c hc
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hc
    exact PiNat.wordCylinder_nonempty _
  pairwiseDisjoint := by
    classical
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp hc₂
    dsimp only [onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_prefixClopen_iff] at hx₁ hx₂
    exact hne (congrArg (prefixClopen n) (funext fun i ↦ (hx₁ i).symm.trans (hx₂ i)))
  iUnion_eq_univ := by
    classical
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_iUnion, exists_prop,
      exists_exists_eq_and, mem_univ, iff_true]
    exact ⟨fun i ↦ x i.1, (mem_prefixClopen_iff n _ x).mpr fun _ ↦ rfl⟩

lemma prefixClopen_inj (n : ℕ) : Function.Injective (prefixClopen n) := by
  intro s₁ s₂ h
  have hx : (fun m ↦ if hm : m ≤ n then s₁ ⟨m, Finset.mem_Iic.mpr hm⟩ else false) ∈
      (prefixClopen n s₁ : Set CantorSpace) := by
    rw [mem_prefixClopen_iff]
    intro i
    simp [Finset.mem_Iic.mp i.2]
  rw [h, mem_prefixClopen_iff] at hx
  funext i
  simpa [Finset.mem_Iic.mp i.2] using hx i

lemma exists_prefixPartition_refines_clopen (U : TopologicalSpace.Clopens CantorSpace) :
    ∃ n : ℕ, ∀ p : (prefixPartition n).cells,
      (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
        Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_wordCylinder_eq_clopen U
  refine ⟨S.sup (fun w : List Bool ↦ w.length), fun p ↦ ?_⟩
  obtain ⟨s, -, hps⟩ := Finset.mem_image.mp p.2
  rw [← hps]
  by_cases hdisj : Disjoint (prefixClopen (S.sup fun w : List Bool ↦ w.length) s : Set CantorSpace)
      (U : Set CantorSpace)
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hxs, hxU⟩ := hdisj
    rw [hS] at hxU
    obtain ⟨w, hwS, hxw⟩ := mem_iUnion₂.mp hxU
    refine Or.inl fun z hzs ↦ ?_
    rw [hS]
    refine mem_iUnion₂.mpr ⟨w, hwS, ?_⟩
    rw [PiNat.mem_wordCylinder_iff] at hxw ⊢
    rw [mem_prefixClopen_iff] at hxs hzs
    intro i hi
    have hle : i ≤ S.sup (fun w : List Bool ↦ w.length) :=
      le_trans (Nat.le_of_lt hi) (Finset.le_sup (f := fun w : List Bool ↦ w.length) hwS)
    rw [hzs ⟨i, Finset.mem_Iic.mpr hle⟩, ← hxs ⟨i, Finset.mem_Iic.mpr hle⟩]
    exact hxw i hi

/-- Extend a prefix assignment `s` on `Finset.Iic n` by appending `b` at coordinate `n + 1`. -/
def snocBool (n : ℕ) (s : ∀ _ : Finset.Iic n, Bool) (b : Bool) :
    ∀ _ : Finset.Iic (n + 1), Bool :=
  fun i ↦ if h : i.1 ≤ n then s ⟨i.1, Finset.mem_Iic.mpr h⟩ else b

lemma frestrictLe_snocBool (n : ℕ) (s : ∀ _ : Finset.Iic n, Bool) (b : Bool) :
    Preorder.frestrictLe₂ (π := fun _ ↦ Bool) n.le_succ (snocBool n s b) = s := by
  funext i
  simp [Preorder.frestrictLe₂, Finset.restrict₂, snocBool, Finset.mem_Iic.mp i.2]

lemma snocBool_false_ne_true (n : ℕ) (s : ∀ _ : Finset.Iic n, Bool) :
    snocBool n s false ≠ snocBool n s true := by
  intro h
  have h1 := congrFun h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
  simp [snocBool] at h1

lemma eq_snocBool_iff (n : ℕ) (s : ∀ _ : Finset.Iic n, Bool)
    (s' : ∀ _ : Finset.Iic (n + 1), Bool) :
    Preorder.frestrictLe₂ (π := fun _ ↦ Bool) n.le_succ s' = s ↔
      s' = snocBool n s false ∨ s' = snocBool n s true := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hb : s' ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ = false
    · left
      funext i
      by_cases hi : i.1 ≤ n
      · have h1 := congrFun h ⟨i.1, Finset.mem_Iic.mpr hi⟩
        simpa [Preorder.frestrictLe₂, Finset.restrict₂, snocBool, hi] using h1
      · have hi_eq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := by
          apply Subtype.ext
          have := Finset.mem_Iic.mp i.2
          change i.1 = n + 1
          omega
        subst hi_eq
        simp [snocBool, hb]
    · right
      funext i
      by_cases hi : i.1 ≤ n
      · have h1 := congrFun h ⟨i.1, Finset.mem_Iic.mpr hi⟩
        simpa [Preorder.frestrictLe₂, Finset.restrict₂, snocBool, hi] using h1
      · have hi_eq : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := by
          apply Subtype.ext
          have := Finset.mem_Iic.mp i.2
          change i.1 = n + 1
          omega
        subst hi_eq
        have hb' : s' ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ = true := by
          cases hval : s' ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ <;> simp_all
        simp [snocBool, hb']
  · rintro (rfl | rfl) <;> exact frestrictLe_snocBool n s _

/-- Construct a Borel probability measure on `CantorSpace` from coherent cylinder weights. -/
lemma exists_measure_of_cylinder_weights
    (w : ∀ n, (∀ _ : Finset.Iic n, Bool) → ℝ)
    (hw_nonneg : ∀ n s, 0 ≤ w n s)
    (hw_sum : ∀ n, ∑ s : ∀ _ : Finset.Iic n, Bool, w n s = 1)
    (hw_coh : ∀ n s, w n s = w (n + 1) (snocBool n s false) + w (n + 1) (snocBool n s true)) :
    ∃ μ : ProbabilityMeasure CantorSpace,
      ∀ n s, clopenMeas μ (prefixClopen n s) = w n s := by
  classical
  let X : ℕ → Type := fun _ ↦ Bool
  let Pmeas (n : ℕ) : Measure (∀ i : Finset.Iic n, X i.1) :=
    Measure.sum fun s : ∀ i : Finset.Iic n, X i.1 ↦ ENNReal.ofReal (w n s) • Measure.dirac s
  have hPmeas_apply : ∀ (n : ℕ) (S : Set (∀ i : Finset.Iic n, X i.1)),
      Pmeas n S = ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ S), ENNReal.ofReal (w n s) := by
    intro n S
    rw [Measure.sum_apply _ MeasurableSet.of_discrete, Finset.sum_filter]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ S <;> simp [hs]
  have hPprob : ∀ n, IsProbabilityMeasure (Pmeas n) := by
    intro n
    refine ⟨?_⟩
    rw [hPmeas_apply]
    simp only [mem_univ, Finset.filter_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hw_nonneg n s), hw_sum n, ENNReal.ofReal_one]
  have hPcoh : ∀ n, (Pmeas (n + 1)).map (Preorder.frestrictLe₂ n.le_succ) = Pmeas n := by
    intro n
    ext S _
    rw [Measure.map_apply (by fun_prop) MeasurableSet.of_discrete, hPmeas_apply, hPmeas_apply]
    have hpair_sum : ∀ s : ∀ _ : Finset.Iic n, Bool,
        ENNReal.ofReal (w (n + 1) (snocBool n s false)) +
          ENNReal.ofReal (w (n + 1) (snocBool n s true)) =
        ∑ s' ∈ ({snocBool n s false, snocBool n s true} :
          Finset (∀ _ : Finset.Iic (n + 1), Bool)), ENNReal.ofReal (w (n + 1) s') := by
      intro s
      rw [Finset.sum_pair (snocBool_false_ne_true n s)]
    have hpre : (∑ s' ∈ Finset.univ.filter
          (fun s' : ∀ i : Finset.Iic (n + 1), X i.1 ↦ s' ∈ Preorder.frestrictLe₂ n.le_succ ⁻¹' S),
          ENNReal.ofReal (w (n + 1) s')) =
        ∑ s ∈ Finset.univ.filter (fun s : ∀ i : Finset.Iic n, X i.1 ↦ s ∈ S),
          (ENNReal.ofReal (w (n + 1) (snocBool n s false)) +
            ENNReal.ofReal (w (n + 1) (snocBool n s true))) := by
      simp_rw [hpair_sum]
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext s'
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, mem_preimage]
        exact ⟨by rintro ⟨a, ha, hsn⟩; rwa [(eq_snocBool_iff n a s').mpr hsn],
          fun h ↦ ⟨_, h, (eq_snocBool_iff n _ s').mp rfl⟩⟩
      · intro s₁ _ s₂ _ hne
        dsimp only [onFun]
        rw [Finset.disjoint_left]
        intro s' hs1 hs2
        simp only [Finset.mem_insert, Finset.mem_singleton, ← eq_snocBool_iff] at hs1 hs2
        exact hne (hs1.symm.trans hs2)
    rw [hpre]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← ENNReal.ofReal_add (hw_nonneg _ _) (hw_nonneg _ _), ← hw_coh n s]
  have : ∀ n, IsProbabilityMeasure (Pmeas n) := hPprob
  obtain ⟨μ, hμ_prob, hμ_proj⟩ :=
    TauCeti.Measure.exists_map_frestrictLe_eq (X := X) Pmeas hPcoh
  have : IsProbabilityMeasure μ := hμ_prob
  refine ⟨μ.toProbabilityMeasure, fun n s ↦ ?_⟩
  have hpre : (Preorder.frestrictLe n) ⁻¹' ({s} : Set (∀ i : Finset.Iic n, X i.1)) =
      (prefixClopen n s : Set CantorSpace) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_prefixClopen_iff, Preorder.frestrictLe]
    exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  have h1 := congrArg (fun ν : Measure (∀ i : Finset.Iic n, X i.1) ↦ ν {s}) (hμ_proj n)
  rw [Measure.map_apply (Preorder.measurable_frestrictLe n) MeasurableSet.of_discrete, hpre,
    hPmeas_apply] at h1
  simp only [mem_singleton_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_singleton] at h1
  have hnn_eq : ((μ.toProbabilityMeasure (prefixClopen n s : Set CantorSpace) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (w n s) := by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, Measure.coe_toProbabilityMeasure]
    exact h1
  have hreal := congrArg ENNReal.toReal hnn_eq
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (hw_nonneg n s)] at hreal
  exact hreal

lemma clopenMeas_eq_sum_prefix_of_refines (μ : ProbabilityMeasure CantorSpace)
    {N : ℕ} {U : TopologicalSpace.Clopens CantorSpace}
    [DecidablePred fun s : ∀ _ : Finset.Iic N, Bool ↦
      (prefixClopen N s : Set CantorSpace) ⊆ (U : Set CantorSpace)]
    (href : ∀ p : (prefixPartition N).cells,
      (p.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
        Disjoint (p.1 : Set CantorSpace) (U : Set CantorSpace)) :
    clopenMeas μ U =
      ∑ s ∈ Finset.univ.filter (fun s : ∀ _ : Finset.Iic N, Bool ↦
        (prefixClopen N s : Set CantorSpace) ⊆ (U : Set CantorSpace)),
        clopenMeas μ (prefixClopen N s) := by
  classical
  let S : Finset (∀ _ : Finset.Iic N, Bool) :=
    Finset.univ.filter (fun s ↦ (prefixClopen N s : Set CantorSpace) ⊆ (U : Set CantorSpace))
  have hunion : (U : Set CantorSpace) = ⋃ s ∈ S, (prefixClopen N s : Set CantorSpace) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
    refine ⟨fun hxU ↦ ?_, fun ⟨s, hs, hxs⟩ ↦ hs hxs⟩
    let s : ∀ _ : Finset.Iic N, Bool := fun i ↦ x i.1
    have hxs : x ∈ (prefixClopen N s : Set CantorSpace) :=
      (mem_prefixClopen_iff N s x).mpr fun _ ↦ rfl
    rcases href ⟨prefixClopen N s, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩ with
      hsub | hdisj
    · exact ⟨s, hsub, hxs⟩
    · exact absurd hxU (Set.disjoint_left.mp hdisj hxs)
  have hdisj : (S : Set (∀ _ : Finset.Iic N, Bool)).PairwiseDisjoint
      (fun s ↦ (prefixClopen N s : Set CantorSpace)) := by
    intro s₁ _ s₂ _ hne
    exact (prefixPartition N).pairwiseDisjoint
      (Finset.mem_image.mpr ⟨s₁, Finset.mem_univ s₁, rfl⟩)
      (Finset.mem_image.mpr ⟨s₂, Finset.mem_univ s₂, rfl⟩)
      (fun h ↦ hne (prefixClopen_inj N h))
  have hm := clopenMeas_biUnion_finset μ S (prefixClopen N) hdisj
  rw [← hunion] at hm
  exact hm

/-- Pullback of a clopen subset `U` of `CantorSpace` along a continuous self-map `f`. -/
def pullClopenCont {f : CantorSpace → CantorSpace} (hf : Continuous f)
    (U : TopologicalSpace.Clopens CantorSpace) : TopologicalSpace.Clopens CantorSpace :=
  ⟨f ⁻¹' (U : Set CantorSpace), U.isClopen.preimage hf⟩

lemma mapHomeomorph_apply_eq_pull (φ : CantorSpace ≃ₜ CantorSpace)
    (μ : ProbabilityMeasure CantorSpace) (U : TopologicalSpace.Clopens CantorSpace) :
    mapHomeomorph φ μ (U : Set CantorSpace) =
      μ (pullClopenCont φ.continuous U : Set CantorSpace) := by
  rw [mapHomeomorph_apply]
  congr 1
  ext x
  simp only [pullClopenCont, TopologicalSpace.Clopens.coe_mk, mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨φ x, hx, φ.symm_apply_apply x⟩⟩

lemma isGoodMeasure_mapHomeomorph (φ : CantorSpace ≃ₜ CantorSpace)
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ) :
    IsGoodMeasure (mapHomeomorph φ μ) := by
  refine ⟨isOpenPosMeasure_mapHomeomorph φ hμ.1, ⟨fun x ↦ ?_⟩, fun A B hAB ↦ ?_⟩
  · have hcoe : ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
        (μ : Measure CantorSpace).map φ :=
      ProbabilityMeasure.toMeasure_map μ
    have hpre : (φ : CantorSpace → CantorSpace) ⁻¹' {x} = {φ.symm x} := by
      ext y; simp [φ.eq_symm_apply]
    rw [hcoe, Measure.map_apply φ.continuous.measurable (measurableSet_singleton x), hpre]
    exact hμ.2.1.measure_singleton (φ.symm x)
  · simp only [mapHomeomorph_apply_eq_pull] at hAB
    obtain ⟨W', hW'sub, hW'eq⟩ :=
      hμ.2.2 (pullClopenCont φ.continuous A) (pullClopenCont φ.continuous B) hAB
    refine ⟨pullClopenCont φ.symm.continuous W', fun x hx ↦ ?_, ?_⟩
    · have hx' : φ.symm x ∈ (pullClopenCont φ.continuous B : Set CantorSpace) := hW'sub hx
      simpa [pullClopenCont] using hx'
    · rw [mapHomeomorph_apply_eq_pull]
      have hpull : pullClopenCont φ.continuous (pullClopenCont φ.symm.continuous W') = W' := by
        ext x; simp [pullClopenCont]
      rw [hpull, hW'eq, mapHomeomorph_apply_eq_pull]

lemma exists_clopen_subpartition_measure_of_hasSubsetCondition
    {μ : ProbabilityMeasure CantorSpace}
    (hfull : Measure.IsOpenPosMeasure (μ : Measure CantorSpace))
    (hsub : HasSubsetCondition μ)
    (U : TopologicalSpace.Clopens CantorSpace) :
    ∀ {m : ℕ} (_ : 0 < m) (v : Fin m → ℝ),
      (∀ i, v i ∈ clopenValuesSet μ ∧ 0 < v i) →
      (∑ i, v i = clopenMeas μ U) →
      ∃ part : Fin m → TopologicalSpace.Clopens CantorSpace,
        (∀ i, (part i : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) ∧
        (⋃ i, (part i : Set CantorSpace)) = (U : Set CantorSpace) ∧
        (∀ i, clopenMeas μ (part i) = v i)
  | 0, hm, _, _, _ => absurd hm (Nat.not_lt_zero 0)
  | 1, _, v, hv, hsum => by
    have hv0 : v 0 = clopenMeas μ U := by simpa using hsum
    have hUne : (U : Set CantorSpace).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hU0 : clopenMeas μ U = 0 := by
        rw [show U = ⊥ from TopologicalSpace.Clopens.ext hemp, clopenMeas_bot]
      linarith [(hv 0).2]
    refine ⟨fun _ ↦ U, fun _ ↦ hUne, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by ext x; simp, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, hv0]
  | m + 2, _, v, hv, hsum => by
    obtain ⟨A, hA⟩ := (hv 0).1
    have hlt : clopenMeas μ A < clopenMeas μ U := by
      change clopenMeas μ A = v 0 at hA
      have hpos_rest : 0 < ∑ i : Fin (m + 1), v i.succ :=
        Finset.sum_pos (fun i _ ↦ (hv i.succ).2) Finset.univ_nonempty
      rw [hA, ← hsum, Fin.sum_univ_succ]
      linarith
    obtain ⟨W0, hW0sub, hW0eq⟩ := hsub A U hlt
    have hW0_meas : clopenMeas μ W0 = v 0 := by
      change ((μ (W0 : Set CantorSpace) : ℝ≥0) : ℝ) = v 0
      rw [hW0eq, hA]
    have hW0_ne : (W0 : Set CantorSpace).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have : clopenMeas μ W0 = 0 := by
        rw [show W0 = ⊥ from TopologicalSpace.Clopens.ext hemp, clopenMeas_bot]
      linarith [(hv 0).2]
    have hrest_sum : ∑ i : Fin (m + 1), v i.succ = clopenMeas μ (U \ W0) := by
      have hs := hsum
      rw [Fin.sum_univ_succ] at hs
      rw [clopenMeas_sdiff μ hW0sub, ← hs, hW0_meas]
      ring
    obtain ⟨part, hne, hdisj, hunion, hmeas⟩ :=
      exists_clopen_subpartition_measure_of_hasSubsetCondition hfull hsub (U \ W0)
        (Nat.succ_pos m) (fun i ↦ v i.succ) (fun i ↦ hv i.succ) hrest_sum
    refine ⟨Fin.cases W0 part, Fin.cases hW0_ne hne, ?_, ?_, Fin.cases hW0_meas hmeas⟩
    · intro i j hij
      dsimp only [onFun]
      revert hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j
        have hsub' : (part j' : Set CantorSpace) ⊆
            ((U \ W0 : TopologicalSpace.Clopens _) : Set _) := by
          rw [← hunion]; exact subset_iUnion (fun k ↦ (part k : Set CantorSpace)) j'
        exact disjoint_sdiff_self_right.mono_right hsub'
      · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j
        · have hsub' : (part i' : Set CantorSpace) ⊆
              ((U \ W0 : TopologicalSpace.Clopens _) : Set _) := by
            rw [← hunion]; exact subset_iUnion (fun k ↦ (part k : Set CantorSpace)) i'
          exact (disjoint_sdiff_self_right.mono_right hsub').symm
        · exact hdisj fun h ↦ hij' (congrArg Fin.succ h)
    · ext x
      simp only [mem_iUnion]
      rw [← union_sdiff_cancel hW0sub, mem_union, ← TopologicalSpace.Clopens.coe_sdiff,
        ← hunion, mem_iUnion]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.cases Or.inl (fun i' hi ↦ Or.inr ⟨i', hi⟩) i
      · rintro (hx0 | ⟨i', hxi'⟩)
        · exact ⟨0, hx0⟩
        · exact ⟨i'.succ, hxi'⟩

lemma isMaximalMeasure_of_isGoodMeasure {μ : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) : IsMaximalMeasure μ := by
  classical
  refine ⟨fun n v hn hv hsum ↦ ?_, fun v hv w hw ↦ ?_⟩
  · obtain ⟨part, hne, hdisj, hunion, hmeas⟩ :=
      exists_clopen_subpartition_measure_of_hasSubsetCondition hμ.1 hμ.2.2 ⊤ hn v hv
        (by rw [clopenMeas_top]; exact hsum)
    have hinj : Function.Injective part := by
      intro i j hij
      by_contra hne_ij
      have hd := hdisj hne_ij
      dsimp only [onFun] at hd
      rw [hij, disjoint_self, Set.bot_eq_empty] at hd
      obtain ⟨x, hx⟩ := hne j
      rw [hd] at hx
      exact hx
    let P : ClopenPartition :=
      { cells := Finset.univ.image part
        nonempty_cells := by
          intro c hc; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc; exact hne i
        pairwiseDisjoint := by
          intro c₁ hc₁ c₂ hc₂ hne_c
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc₁
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc₂
          exact hdisj fun hij ↦ hne_c (congrArg part hij)
        iUnion_eq_univ := by
          ext x
          simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
          have hx : x ∈ ((⊤ : TopologicalSpace.Clopens CantorSpace) : Set CantorSpace) := trivial
          rw [← hunion] at hx
          obtain ⟨i, hi⟩ := mem_iUnion.mp hx
          exact ⟨part i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩ }
    let e : Fin n ≃ P.cells :=
      { toFun := fun i ↦ ⟨part i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        invFun := fun c ↦ (Finset.mem_image.mp c.2).choose
        left_inv := fun i ↦ hinj
          (Finset.mem_image.mp (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
        right_inv := fun c ↦ Subtype.ext (Finset.mem_image.mp c.2).choose_spec.2 }
    exact ⟨P, e, fun i ↦ hmeas i⟩
  · have hgl := isGroupLike_clopenValuesSet hμ
    rcases le_total w v with hwv | hvw
    · rw [abs_of_nonneg (sub_nonneg.mpr hwv)]
      exact hgl.sub_mem_of_le hw hv hwv
    · rw [abs_of_nonpos (sub_nonpos.mpr hvw), neg_sub]
      exact hgl.sub_mem_of_le hv hw hvw

private lemma exists_left_refinement_iso
    {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hV : clopenValuesSet μ = clopenValuesSet ν)
    (P R Q : ClopenPartition) (f : P.cells ≃ R.cells)
    (hf : ∀ p : P.cells, clopenMeas μ p.1 = clopenMeas ν (f p).1)
    (πQ : Q.Refines P) :
    ∃ (R' : ClopenPartition) (πR' : R'.Refines R) (f' : Q.cells ≃ R'.cells),
      (∀ q : Q.cells, clopenMeas μ q.1 = clopenMeas ν (f' q).1) ∧
      (∀ q : Q.cells, πR'.toFun (f' q) = f (πQ.toFun q)) := by
  classical
  let S (p : P.cells) : Finset Q.cells :=
    Finset.univ.filter (fun q : Q.cells ↦ πQ.toFun q = p)
  have hS_ne : ∀ p : P.cells, (S p).Nonempty := by
    intro p
    obtain ⟨x, hxp⟩ := P.nonempty_cells p.1 p.2
    obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, Subtype.ext ?_⟩⟩
    by_contra hne
    exact Set.disjoint_left.mp (P.pairwiseDisjoint (πQ.toFun q).2 p.2 hne)
      (πQ.subset q hxq) hxp
  have hS_sum : ∀ p : P.cells, ∑ q ∈ S p, clopenMeas μ q.1 = clopenMeas ν (f p).1 := by
    intro p
    have hunion : (p.1 : Set CantorSpace) = ⋃ q ∈ S p, (q.1 : Set CantorSpace) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
      refine ⟨fun hxp ↦ ?_, fun ⟨q, hqp, hxq⟩ ↦ hqp ▸ πQ.subset q hxq⟩
      obtain ⟨q, hxq, -⟩ := Q.existsUnique_mem x
      refine ⟨q, Subtype.ext ?_, hxq⟩
      by_contra hne
      exact Set.disjoint_left.mp (P.pairwiseDisjoint (πQ.toFun q).2 p.2 hne)
        (πQ.subset q hxq) hxp
    have hdisj : (S p : Set Q.cells).PairwiseDisjoint (fun q ↦ (q.1 : Set CantorSpace)) :=
      fun q₁ _ q₂ _ hne ↦ Q.pairwiseDisjoint q₁.2 q₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hm := clopenMeas_biUnion_finset μ (S p) (fun q ↦ q.1) hdisj
    rw [← hunion] at hm
    change clopenMeas μ p.1 = ∑ q ∈ S p, clopenMeas μ q.1 at hm
    exact hm.symm.trans (hf p)
  let eS (p : P.cells) : Fin (S p).card ≃ S p := (Finset.equivFin (S p)).symm
  have hpart_ex : ∀ p : P.cells,
      ∃ part : Fin (S p).card → TopologicalSpace.Clopens CantorSpace,
        (∀ i, (part i : Set CantorSpace).Nonempty) ∧
        Pairwise (Disjoint on fun i ↦ (part i : Set CantorSpace)) ∧
        (⋃ i, (part i : Set CantorSpace)) = ((f p).1 : Set CantorSpace) ∧
        (∀ i, clopenMeas ν (part i) = clopenMeas μ (eS p i).1.1) := by
    intro p
    refine exists_clopen_subpartition_measure_of_hasSubsetCondition hν.1 hν.2.2 (f p).1
      (Finset.card_pos.mpr (hS_ne p)) (fun i ↦ clopenMeas μ (eS p i).1.1)
      (fun i ↦ ⟨hV ▸ apply_clopens_mem_clopenValuesSet μ (eS p i).1.1,
        clopenMeas_pos_of_nonempty hμ.1 (Q.nonempty_cells _ (eS p i).1.2)⟩) ?_
    rw [(eS p).sum_comp (fun x : S p ↦ clopenMeas μ x.1.1),
      Finset.sum_coe_sort (S p) (fun q : Q.cells ↦ clopenMeas μ q.1)]
    exact hS_sum p
  choose sub hsub_ne hsub_disj hsub_union hsub_meas using hpart_ex
  let idxOf (q : Q.cells) : Fin (S (πQ.toFun q)).card :=
    (eS (πQ.toFun q)).symm ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩
  let g (q : Q.cells) : TopologicalSpace.Clopens CantorSpace :=
    sub (πQ.toFun q) (idxOf q)
  have hg_sub : ∀ q : Q.cells,
      (g q : Set CantorSpace) ⊆ ((f (πQ.toFun q)).1 : Set CantorSpace) := by
    intro q
    rw [← hsub_union (πQ.toFun q)]
    exact subset_iUnion (fun i ↦ (sub (πQ.toFun q) i : Set CantorSpace)) (idxOf q)
  have hg_gen : ∀ (q : Q.cells) (p' : P.cells) (hp' : πQ.toFun q = p'),
      g q = sub p' ((eS p').symm ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp'⟩⟩) := by
    intro q p' hp'
    subst hp'
    rfl
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    obtain ⟨y, hy⟩ := hsub_ne (πQ.toFun q₁) (idxOf q₁)
    have hy1 : y ∈ ((f (πQ.toFun q₁)).1 : Set CantorSpace) := hg_sub q₁ hy
    have hy2 : y ∈ ((f (πQ.toFun q₂)).1 : Set CantorSpace) := hg_sub q₂ (hq ▸ hy)
    have hfp : f (πQ.toFun q₁) = f (πQ.toFun q₂) := by
      by_contra hne
      exact Set.disjoint_left.mp
        (R.pairwiseDisjoint (f (πQ.toFun q₁)).2 (f (πQ.toFun q₂)).2
          (Subtype.coe_ne_coe.mpr hne)) hy1 hy2
    have hp : πQ.toFun q₁ = πQ.toFun q₂ := f.injective hfp
    let p := πQ.toFun q₁
    have hsub_ab :
        sub p ((eS p).symm ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, rfl⟩⟩) =
        sub p ((eS p).symm ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, hp.symm⟩⟩) :=
      (hg_gen q₁ p rfl).symm.trans (hq.trans (hg_gen q₂ p hp.symm))
    have hi_eq : (eS p).symm ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, rfl⟩⟩ =
        (eS p).symm ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, hp.symm⟩⟩ := by
      by_contra hne_i
      have hd := hsub_disj p hne_i
      dsimp only [onFun] at hd
      rw [hsub_ab, disjoint_self, Set.bot_eq_empty] at hd
      obtain ⟨z, hz⟩ :=
        hsub_ne p ((eS p).symm ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, hp.symm⟩⟩)
      rw [hd] at hz
      exact hz
    exact congrArg Subtype.val ((eS p).symm.injective hi_eq)
  let R' : ClopenPartition :=
    { cells := Finset.univ.image g
      nonempty_cells := by
        intro c hc; obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hc; exact hsub_ne _ _
      pairwiseDisjoint := by
        intro c₁ hc₁ c₂ hc₂ hne
        obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.mp hc₁
        obtain ⟨q₂, -, rfl⟩ := Finset.mem_image.mp hc₂
        have hqne : q₁ ≠ q₂ := fun h ↦ hne (congrArg g h)
        by_cases hp : πQ.toFun q₁ = πQ.toFun q₂
        · let p := πQ.toFun q₁
          rw [hg_gen q₁ p rfl, hg_gen q₂ p hp.symm]
          have hne_i : (eS p).symm ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, rfl⟩⟩ ≠
              (eS p).symm ⟨q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ q₂, hp.symm⟩⟩ := by
            intro hi
            exact hqne (congrArg Subtype.val ((eS p).symm.injective hi))
          exact hsub_disj p hne_i
        · have hfp_ne : f (πQ.toFun q₁) ≠ f (πQ.toFun q₂) := fun h ↦ hp (f.injective h)
          exact (R.pairwiseDisjoint (f (πQ.toFun q₁)).2 (f (πQ.toFun q₂)).2
            (Subtype.coe_ne_coe.mpr hfp_ne)).mono (hg_sub q₁) (hg_sub q₂)
      iUnion_eq_univ := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_iUnion, exists_prop,
          mem_univ, iff_true]
        obtain ⟨r, hyr, -⟩ := R.existsUnique_mem y
        let p := f.symm r
        have hyfp : y ∈ ((f p).1 : Set CantorSpace) := by
          have hfp : f p = r := f.apply_symm_apply r
          rwa [hfp]
        rw [← hsub_union p] at hyfp
        obtain ⟨i, hyi⟩ := mem_iUnion.mp hyfp
        let q : Q.cells := (eS p i).1
        have hqp : πQ.toFun q = p := (Finset.mem_filter.mp (eS p i).2).2
        have hgq : g q = sub p i := by
          rw [hg_gen q p hqp]
          have hsub_eq : (⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩⟩ : S p) =
              eS p i := Subtype.ext rfl
          rw [hsub_eq, (eS p).symm_apply_apply]
        exact ⟨g q, ⟨q, rfl⟩, hgq.symm ▸ hyi⟩ }
  let f' : Q.cells ≃ R'.cells :=
    { toFun := fun q ↦ ⟨g q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩⟩
      invFun := fun r' ↦ (Finset.mem_image.mp r'.2).choose
      left_inv := fun q ↦ hg_inj
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)).choose_spec.2
      right_inv := fun r' ↦ Subtype.ext (Finset.mem_image.mp r'.2).choose_spec.2 }
  let πR' : R'.Refines R :=
    { toFun := fun r' ↦ f (πQ.toFun (f'.symm r'))
      subset := fun r' ↦ by
        have hr' : (r'.1 : Set CantorSpace) = (g (f'.symm r') : Set CantorSpace) :=
          congrArg (fun c : TopologicalSpace.Clopens CantorSpace ↦ (c : Set CantorSpace))
            (Finset.mem_image.mp r'.2).choose_spec.2.symm
        rw [hr']
        exact hg_sub (f'.symm r') }
  refine ⟨R', πR', f', fun q ↦ ?_, fun q ↦ ?_⟩
  · have hm := hsub_meas (πQ.toFun q) (idxOf q)
    have hq_eq : (eS (πQ.toFun q) (idxOf q)).1 = q := by
      dsimp only [idxOf]
      exact congrArg Subtype.val ((eS (πQ.toFun q)).apply_symm_apply _)
    rw [hq_eq] at hm
    exact hm.symm
  · dsimp only [πR']
    rw [f'.symm_apply_apply]

private structure BackForthNode (μ ν : ProbabilityMeasure CantorSpace) where
  P : ClopenPartition
  R : ClopenPartition
  f : P.cells ≃ R.cells
  hf : ∀ p : P.cells, clopenMeas μ p.1 = clopenMeas ν (f p).1

private lemma exists_next_backForthNode
    {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hV : clopenValuesSet μ = clopenValuesSet ν)
    (n : ℕ) (node : BackForthNode μ ν) :
    ∃ (next : BackForthNode μ ν)
      (πP : next.P.Refines node.P) (πR : next.R.Refines node.R)
      (_ : next.P.Refines (prefixPartition n)) (_ : next.R.Refines (prefixPartition n)),
      ∀ q : next.P.cells, πR.toFun (next.f q) = node.f (πP.toFun q) := by
  let P' := node.P.sup (prefixPartition n)
  obtain ⟨R', πR', f', hf', hcomm'⟩ :=
    exists_left_refinement_iso hμ hν hV node.P node.R P' node.f node.hf
      (node.P.refinesLeft (prefixPartition n))
  let R'' := R'.sup (prefixPartition n)
  obtain ⟨P'', πP'', f''_symm, hf'', hcomm''⟩ :=
    exists_left_refinement_iso hν hμ hV.symm R' P' R'' f'.symm
      (fun r' ↦ by
        have h1 := hf' (f'.symm r')
        rw [f'.apply_symm_apply] at h1
        exact h1.symm)
      (R'.refinesLeft (prefixPartition n))
  let f'' : P''.cells ≃ R''.cells := f''_symm.symm
  refine ⟨⟨P'', R'', f'', fun p'' ↦ ?_⟩,
    { toFun := fun p'' ↦ (node.P.refinesLeft (prefixPartition n)).toFun (πP''.toFun p'')
      subset := fun p'' ↦ (πP''.subset p'').trans ((node.P.refinesLeft _).subset _) },
    { toFun := fun r'' ↦ πR'.toFun ((R'.refinesLeft (prefixPartition n)).toFun r'')
      subset := fun r'' ↦ ((R'.refinesLeft _).subset r'').trans (πR'.subset _) },
    { toFun := fun p'' ↦ (node.P.refinesRight (prefixPartition n)).toFun (πP''.toFun p'')
      subset := fun p'' ↦ (πP''.subset p'').trans ((node.P.refinesRight _).subset _) },
    R'.refinesRight (prefixPartition n),
    fun p'' ↦ ?_⟩
  · have h1 := hf'' (f'' p'')
    dsimp only [f''] at h1
    rw [f''_symm.apply_symm_apply] at h1
    exact h1.symm
  · have hc := hcomm'' (f'' p'')
    dsimp only [f''] at hc
    rw [f''_symm.apply_symm_apply] at hc
    have hc' := congrArg f' hc
    rw [f'.apply_symm_apply] at hc'
    dsimp only [f'']
    rw [← hc', hcomm']

private lemma exists_homeomorph_extending_iso_aux
    {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hV : clopenValuesSet μ = clopenValuesSet ν)
    (P₀ R₀ : ClopenPartition) (f₀ : P₀.cells ≃ R₀.cells)
    (hf₀ : ∀ p : P₀.cells, clopenMeas μ p.1 = clopenMeas ν (f₀ p).1) :
    ∃ φ : CantorSpace ≃ₜ CantorSpace,
      mapHomeomorph φ μ = ν ∧
      ∀ p : P₀.cells,
        (φ : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
          ((f₀ p).1 : Set CantorSpace) := by
  classical
  let step (n : ℕ) (node : BackForthNode μ ν) :=
    exists_next_backForthNode hμ hν hV n node
  let seq : ℕ → BackForthNode μ ν :=
    Nat.rec ⟨P₀, R₀, f₀, hf₀⟩ fun n prev ↦ (step n prev).choose
  let πP (n : ℕ) : (seq (n + 1)).P.Refines (seq n).P := (step n (seq n)).choose_spec.choose
  let πR (n : ℕ) : (seq (n + 1)).R.Refines (seq n).R :=
    (step n (seq n)).choose_spec.choose_spec.choose
  let cP (n : ℕ) : (seq (n + 1)).P.Refines (prefixPartition n) :=
    (step n (seq n)).choose_spec.choose_spec.choose_spec.choose
  let cR (n : ℕ) : (seq (n + 1)).R.Refines (prefixPartition n) :=
    (step n (seq n)).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hcomm : ∀ n (q : (seq (n + 1)).P.cells),
      (πR n).toFun ((seq (n + 1)).f q) = (seq n).f ((πP n).toFun q) :=
    fun n ↦ (step n (seq n)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let cellP (n : ℕ) (x : CantorSpace) : (seq n).P.cells :=
    ((seq n).P.existsUnique_mem x).choose
  have hmemP : ∀ n x, x ∈ ((cellP n x).1 : Set CantorSpace) :=
    fun n x ↦ ((seq n).P.existsUnique_mem x).choose_spec.1
  have hcellP_eq : ∀ n x (p : (seq n).P.cells), x ∈ (p.1 : Set CantorSpace) → cellP n x = p :=
    fun n x p hxp ↦ ((seq n).P.existsUnique_mem x).unique (hmemP n x) hxp
  have hπP_cell : ∀ n x, (πP n).toFun (cellP (n + 1) x) = cellP n x :=
    fun n x ↦ (hcellP_eq n x _ ((πP n).subset _ (hmemP (n + 1) x))).symm
  let K (n : ℕ) (x : CantorSpace) : Set CantorSpace :=
    (((seq n).f (cellP n x)).1 : Set CantorSpace)
  have hK_step : ∀ n x, K (n + 1) x ⊆ K n x := by
    intro n x y hy
    have hsub := (πR n).subset ((seq (n + 1)).f (cellP (n + 1) x)) hy
    rw [hcomm, hπP_cell] at hsub
    exact hsub
  have hK_ex : ∀ x, ∃ y, ∀ n, y ∈ K n x := by
    intro x
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ K n x) (fun n ↦ hK_step n x)
      (fun n ↦ (seq n).R.nonempty_cells _ ((seq n).f (cellP n x)).2)
      ((seq 0).f (cellP 0 x)).1.isClopen.isClosed.isCompact
      (fun n ↦ ((seq n).f (cellP n x)).1.isClopen.isClosed)
    exact ⟨y, mem_iInter.mp hy⟩
  have hK_coord : ∀ n {x y₁ y₂}, y₁ ∈ K (n + 1) x → y₂ ∈ K (n + 1) x → y₁ n = y₂ n := by
    intro n x y₁ y₂ hy1 hy2
    obtain ⟨s, -, hcs⟩ := Finset.mem_image.mp ((cR n).toFun ((seq (n + 1)).f (cellP (n + 1) x))).2
    have h1 := (cR n).subset _ hy1
    have h2 := (cR n).subset _ hy2
    rw [← hcs, mem_prefixClopen_iff] at h1 h2
    exact (h1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).trans (h2 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).symm
  let h (x : CantorSpace) : CantorSpace := (hK_ex x).choose
  have hh_mem : ∀ x n, h x ∈ K n x := fun x ↦ (hK_ex x).choose_spec
  have hh_cont : Continuous h := by
    refine continuous_pi fun n ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
    refine ContinuousAt.congr_of_eventuallyEq (f := fun _ ↦ h x n) continuousAt_const ?_
    filter_upwards [((seq (n + 1)).P.existsUnique_mem x).choose.1.isClopen.isOpen.mem_nhds
      (hmemP (n + 1) x)] with x' hx'
    have hce : cellP (n + 1) x' = cellP (n + 1) x := hcellP_eq (n + 1) x' _ hx'
    have hm1 : h x' ∈ K (n + 1) x := by
      have hm := hh_mem x' (n + 1)
      dsimp only [K] at hm ⊢
      rwa [hce] at hm
    exact hK_coord n hm1 (hh_mem x (n + 1))
  have hh_inj : Function.Injective h := by
    intro x₁ x₂ hheq
    funext n
    have hy : h x₁ ∈ K (n + 1) x₁ ∩ K (n + 1) x₂ := ⟨hh_mem x₁ (n + 1), hheq ▸ hh_mem x₂ (n + 1)⟩
    have hf_eq : (seq (n + 1)).f (cellP (n + 1) x₁) = (seq (n + 1)).f (cellP (n + 1) x₂) := by
      by_contra hne
      exact Set.disjoint_left.mp
        ((seq (n + 1)).R.pairwiseDisjoint ((seq (n + 1)).f (cellP (n + 1) x₁)).2
          ((seq (n + 1)).f (cellP (n + 1) x₂)).2 (Subtype.coe_ne_coe.mpr hne)) hy.1 hy.2
    have hce := (seq (n + 1)).f.injective hf_eq
    obtain ⟨s, -, hcs⟩ := Finset.mem_image.mp ((cP n).toFun (cellP (n + 1) x₂)).2
    have h1 := (cP n).subset _ (hce ▸ hmemP (n + 1) x₁)
    have h2 := (cP n).subset _ (hmemP (n + 1) x₂)
    rw [← hcs, mem_prefixClopen_iff] at h1 h2
    exact (h1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).trans (h2 ⟨n, Finset.mem_Iic.mpr le_rfl⟩).symm
  let cellR (n : ℕ) (y : CantorSpace) : (seq n).R.cells :=
    ((seq n).R.existsUnique_mem y).choose
  have hmemR : ∀ n y, y ∈ ((cellR n y).1 : Set CantorSpace) :=
    fun n y ↦ ((seq n).R.existsUnique_mem y).choose_spec.1
  have hcellR_eq : ∀ n y (r : (seq n).R.cells), y ∈ (r.1 : Set CantorSpace) → cellR n y = r :=
    fun n y r hyr ↦ ((seq n).R.existsUnique_mem y).unique (hmemR n y) hyr
  have hh_surj : Function.Surjective h := by
    intro y
    let L (n : ℕ) : Set CantorSpace := (((seq n).f.symm (cellR n y)).1 : Set CantorSpace)
    have hL_step : ∀ n, L (n + 1) ⊆ L n := by
      intro n x hx
      have hsub := (πP n).subset ((seq (n + 1)).f.symm (cellR (n + 1) y)) hx
      have hcomm_symm : (πP n).toFun ((seq (n + 1)).f.symm (cellR (n + 1) y)) =
          (seq n).f.symm (cellR n y) := by
        apply (seq n).f.injective
        rw [← hcomm, (seq (n + 1)).f.apply_symm_apply, (seq n).f.apply_symm_apply]
        exact (hcellR_eq n y _ ((πR n).subset _ (hmemR (n + 1) y))).symm
      rwa [hcomm_symm] at hsub
    obtain ⟨x, hxL⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed L hL_step
        (fun n ↦ (seq n).P.nonempty_cells _ ((seq n).f.symm (cellR n y)).2)
        ((seq 0).f.symm (cellR 0 y)).1.isClopen.isClosed.isCompact
        (fun n ↦ ((seq n).f.symm (cellR n y)).1.isClopen.isClosed)
    refine ⟨x, ?_⟩
    funext n
    have hyK : y ∈ K (n + 1) x := by
      have hce : cellP (n + 1) x = (seq (n + 1)).f.symm (cellR (n + 1) y) :=
        hcellP_eq (n + 1) x _ (mem_iInter.mp hxL (n + 1))
      dsimp only [K]
      rw [hce, (seq (n + 1)).f.apply_symm_apply]
      exact hmemR (n + 1) y
    exact hK_coord n (hh_mem x (n + 1)) hyK
  let φ : CantorSpace ≃ₜ CantorSpace :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hh_inj, hh_surj⟩) hh_cont
  have himg_all : ∀ n (p : (seq n).P.cells),
      (φ : CantorSpace → CantorSpace) '' (p.1 : Set CantorSpace) =
        (((seq n).f p).1 : Set CantorSpace) := by
    intro n p
    ext y
    change (∃ x ∈ (p.1 : Set CantorSpace), h x = y) ↔ y ∈ (((seq n).f p).1 : Set CantorSpace)
    refine ⟨?_, fun hyp ↦ ?_⟩
    · rintro ⟨x, hxp, rfl⟩
      have hce := hcellP_eq n x p hxp
      have hm := hh_mem x n
      dsimp only [K] at hm
      rwa [hce] at hm
    · obtain ⟨x, rfl⟩ := hh_surj y
      refine ⟨x, ?_, rfl⟩
      have hf_eq : (seq n).f (cellP n x) = (seq n).f p := by
        by_contra hne
        exact Set.disjoint_left.mp
          ((seq n).R.pairwiseDisjoint ((seq n).f (cellP n x)).2 ((seq n).f p).2
            (Subtype.coe_ne_coe.mpr hne)) (hh_mem x n) hyp
      rw [← (seq n).f.injective hf_eq]
      exact hmemP n x
  refine ⟨φ, ?_, fun p ↦ himg_all 0 p⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.map (φ : CantorSpace → CantorSpace) : ProbabilityMeasure CantorSpace) :
      Measure CantorSpace) = (ν : Measure CantorSpace)
  rw [ProbabilityMeasure.toMeasure_map]
  refine measure_ext_of_wordCylinder (fun w ↦ ?_)
  cases w with
  | nil => simp
  | cons a ws =>
    let N := (a :: ws).length
    let U : TopologicalSpace.Clopens CantorSpace :=
      ⟨PiNat.wordCylinder (a :: ws), PiNat.isClopen_wordCylinder _⟩
    have hU_ref : ∀ r : (seq (N + 1)).R.cells,
        (r.1 : Set CantorSpace) ⊆ (U : Set CantorSpace) ∨
          Disjoint (r.1 : Set CantorSpace) (U : Set CantorSpace) := by
      intro r
      obtain ⟨s, -, hcs⟩ := Finset.mem_image.mp ((cR N).toFun r).2
      have hsub := (cR N).subset r
      rw [← hcs] at hsub
      by_cases hs : ∀ i : Fin N, s ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt i.2)⟩ = (a :: ws)[i.1]
      · left
        refine hsub.trans fun z hz ↦ ?_
        rw [mem_prefixClopen_iff] at hz
        change z ∈ PiNat.wordCylinder (a :: ws)
        rw [PiNat.mem_wordCylinder_iff]
        intro i hi
        exact (hz ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt hi)⟩).trans (hs ⟨i, hi⟩)
      · right
        push Not at hs
        obtain ⟨i, hne⟩ := hs
        rw [Set.disjoint_left]
        intro z hzr hzU
        have hzs := hsub hzr
        rw [mem_prefixClopen_iff] at hzs
        change z ∈ PiNat.wordCylinder (a :: ws) at hzU
        rw [PiNat.mem_wordCylinder_iff] at hzU
        exact hne ((hzs ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt i.2)⟩).symm.trans (hzU i.1 i.2))
    let SR : Finset (seq (N + 1)).R.cells :=
      Finset.univ.filter (fun r : (seq (N + 1)).R.cells ↦
        (r.1 : Set CantorSpace) ⊆ (U : Set CantorSpace))
    have hU_union : (U : Set CantorSpace) = ⋃ r ∈ SR, (r.1 : Set CantorSpace) := by
      ext y
      simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
      refine ⟨fun hyU ↦ ?_, fun ⟨r, hrU, hyr⟩ ↦ hrU hyr⟩
      rcases hU_ref (cellR (N + 1) y) with hsub | hdisj
      · exact ⟨cellR (N + 1) y, hsub, hmemR (N + 1) y⟩
      · exact absurd hyU (Set.disjoint_left.mp hdisj (hmemR (N + 1) y))
    have hpre_union : (φ : CantorSpace → CantorSpace) ⁻¹' (U : Set CantorSpace) =
        ⋃ r ∈ SR, (((seq (N + 1)).f.symm r).1 : Set CantorSpace) := by
      ext x
      simp only [mem_preimage, hU_union, mem_iUnion, exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, hrSR, hxr⟩
        refine ⟨r, hrSR, ?_⟩
        have himg := himg_all (N + 1) ((seq (N + 1)).f.symm r)
        rw [(seq (N + 1)).f.apply_symm_apply] at himg
        rw [← himg] at hxr
        rcases hxr with ⟨x', hx', hxx'⟩
        rwa [← φ.injective hxx']
      · rintro ⟨r, hrSR, hxp⟩
        refine ⟨r, hrSR, ?_⟩
        have himg := himg_all (N + 1) ((seq (N + 1)).f.symm r)
        rw [(seq (N + 1)).f.apply_symm_apply] at himg
        rw [← himg]
        exact ⟨x, hxp, rfl⟩
    change (Measure.map (φ : CantorSpace → CantorSpace) (μ : Measure CantorSpace))
        (U : Set CantorSpace) =
      (ν : Measure CantorSpace) (U : Set CantorSpace)
    rw [Measure.map_apply φ.continuous.measurable U.isClopen.isClosed.measurableSet,
      hpre_union, measure_biUnion_finset, hU_union, measure_biUnion_finset]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmeas := (seq (N + 1)).hf ((seq (N + 1)).f.symm r)
      rw [(seq (N + 1)).f.apply_symm_apply] at hmeas
      have hnn : (μ (((seq (N + 1)).f.symm r).1 : Set CantorSpace) : ℝ≥0) =
          ν (r.1 : Set CantorSpace) := NNReal.coe_injective hmeas
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact congrArg ENNReal.ofNNReal hnn
    · intro r₁ _ r₂ _ hne
      exact (seq (N + 1)).R.pairwiseDisjoint r₁.2 r₂.2 (Subtype.coe_ne_coe.mpr hne)
    · intro r _
      exact r.1.isClopen.isClosed.measurableSet
    · intro r₁ _ r₂ _ hne
      exact (seq (N + 1)).P.pairwiseDisjoint ((seq (N + 1)).f.symm r₁).2
        ((seq (N + 1)).f.symm r₂).2 (Subtype.coe_ne_coe.mpr ((seq (N + 1)).f.symm.injective.ne hne))
    · intro r _
      exact ((seq (N + 1)).f.symm r).1.isClopen.isClosed.measurableSet

lemma exists_homeomorph_map_eq_of_isGoodMeasureAux
    {μ ν : ProbabilityMeasure CantorSpace}
    (hμ : IsGoodMeasure μ) (hν : IsGoodMeasure ν)
    (hV : clopenValuesSet μ = clopenValuesSet ν) :
    ∃ φ : CantorSpace ≃ₜ CantorSpace, mapHomeomorph φ μ = ν := by
  obtain ⟨φ, hmap, -⟩ := exists_homeomorph_extending_iso_aux hμ hν hV
    trivialClopenPartition trivialClopenPartition (Equiv.refl _) fun p ↦ by
      have hp : p.1 = ⊤ := Finset.mem_singleton.mp p.2
      simp [hp]
  exact ⟨φ, hmap⟩

lemma isUltrahomogeneousMeasure_of_isGoodMeasureAux
    {μ : ProbabilityMeasure CantorSpace} (hμ : IsGoodMeasure μ) :
    IsUltrahomogeneousMeasure μ := by
  refine ⟨hμ.1, fun P R f hiso ↦ ?_⟩
  obtain ⟨φ, hmap, himg⟩ := exists_homeomorph_extending_iso_aux hμ hμ rfl P R f
    fun p ↦ congrArg NNReal.toReal (hiso p)
  have hmp : φ ∈ MeasurePreservingHomeo μ := by
    rw [mem_measurePreservingHomeo_iff]
    refine ⟨φ.continuous.measurable, ?_⟩
    have hcoe : ((mapHomeomorph φ μ : ProbabilityMeasure CantorSpace) : Measure CantorSpace) =
        (μ : Measure CantorSpace).map φ :=
      ProbabilityMeasure.toMeasure_map μ
    rw [← hcoe, hmap]
  exact ⟨⟨φ, hmp⟩, himg⟩

end ClopenMeasureHelpers

end Papers.arxiv_2501_17098
