module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.Defs

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Standing Sequence Predicates and Achievement-Set Topology

This module provides the standing monotonicity/boundedness predicates and topological closure
results for achievement sets used throughout the formalization of Jacek Marchwicki and Błażej
Żmija's *Bounded ranges of cardinal functions* (`arXiv:2508.13016`), inside
`namespace Papers.arxiv_2508_13016`:

1. **Standing predicates**: `IsBoundedRange`, `IsPositiveAntitone`, `IsIntervalFilling`,
   `achievementSet_eq_Icc_of_isSingleInterval`, and `isSingleInterval_Icc_zero`.
2. **Cantor-set helpers**: `no_Icc_of_isCantorSet`, `not_isOpen_singleton_of_isCantorSet`,
   `isCantorSet_of_cardinalRange_eq_singleton`, `isCantorSet_iUnion_translate`, and
   `isCantorSet_union_self_add`.
3. **Cantorval helpers**: `isCantorval_translate`, `isCantorval_iUnion_separated_translate`, and
   `isCantorval_union_self_add`.

## Main declarations

- `Papers.arxiv_2508_13016.IsBoundedRange`
- `Papers.arxiv_2508_13016.IsPositiveAntitone`
- `Papers.arxiv_2508_13016.IsIntervalFilling`
- `Papers.arxiv_2508_13016.achievementSet_eq_Icc_of_isSingleInterval`
- `Papers.arxiv_2508_13016.isCantorSet_of_cardinalRange_eq_singleton`
- `Papers.arxiv_2508_13016.isCantorSet_iUnion_translate`
- `Papers.arxiv_2508_13016.isCantorSet_union_self_add`
- `Papers.arxiv_2508_13016.isCantorval_translate`
- `Papers.arxiv_2508_13016.isCantorval_iUnion_separated_translate`
- `Papers.arxiv_2508_13016.isCantorval_union_self_add`

## Source correspondence

- `arXiv:2508.13016`, Introduction and Convention (`IsBoundedRange`, `IsPositiveAntitone`,
  `IsIntervalFilling`), Section 1 (`{1} ∈ C` characterization), Section 2 (preservation of Cantor
  sets and Cantorvals under finite translation unions and self-addition).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Boundedness, standing assumptions, and interval-filling predicates -/

/-- A set of cardinals is bounded if there is a finite upper bound `N : ℕ`. -/
def IsBoundedRange (M : Set Cardinal) : Prop :=
  ∃ N : ℕ, ∀ c ∈ M, c ≤ (N : Cardinal)

theorem isBoundedRange_def (M : Set Cardinal) :
    IsBoundedRange M ↔ ∃ N : ℕ, ∀ c ∈ M, c ≤ (N : Cardinal) :=
  Iff.rfl

@[simp]
theorem isBoundedRange_iff {M : Set Cardinal} :
    IsBoundedRange M ↔ ∃ N : ℕ, ∀ c ∈ M, c ≤ (N : Cardinal) :=
  Iff.rfl

/-- Standing convention: `x` is strictly positive, nonincreasing, and summable. -/
def IsPositiveAntitone (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ Antitone x ∧ Summable x

theorem isPositiveAntitone_def (x : ℕ → ℝ) :
    IsPositiveAntitone x ↔ (∀ n, 0 < x n) ∧ Antitone x ∧ Summable x :=
  Iff.rfl

@[simp]
theorem isPositiveAntitone_iff {x : ℕ → ℝ} :
    IsPositiveAntitone x ↔ (∀ n, 0 < x n) ∧ Antitone x ∧ Summable x :=
  Iff.rfl

theorem IsPositiveAntitone.pos {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (n : ℕ) : 0 < x n :=
  hx.1 n

theorem IsPositiveAntitone.nonneg {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (n : ℕ) : 0 ≤ x n :=
  (hx.1 n).le

theorem IsPositiveAntitone.ne_zero {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (n : ℕ) : x n ≠ 0 :=
  (hx.1 n).ne'

theorem IsPositiveAntitone.antitone {x : ℕ → ℝ} (hx : IsPositiveAntitone x) : Antitone x :=
  hx.2.1

theorem IsPositiveAntitone.summable {x : ℕ → ℝ} (hx : IsPositiveAntitone x) : Summable x :=
  hx.2.2

theorem IsPositiveAntitone.tailSeq {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (k : ℕ) :
    IsPositiveAntitone (tailSeq k x) := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_, summable_tailSeq hx.summable⟩
  · simp only [tailSeq_apply]
    exact hx.pos (n + k)
  · simp only [tailSeq_apply]
    exact hx.antitone (Nat.add_le_add_right hmn k)

/-- An interval-filling sequence: positive, nonincreasing, summable, with achievement set a
single nontrivial closed interval. -/
def IsIntervalFilling (x : ℕ → ℝ) : Prop :=
  IsPositiveAntitone x ∧ IsSingleInterval (achievementSet x)

theorem isIntervalFilling_def (x : ℕ → ℝ) :
    IsIntervalFilling x ↔ IsPositiveAntitone x ∧ IsSingleInterval (achievementSet x) :=
  Iff.rfl

@[simp]
theorem isIntervalFilling_iff {x : ℕ → ℝ} :
    IsIntervalFilling x ↔ IsPositiveAntitone x ∧ IsSingleInterval (achievementSet x) :=
  Iff.rfl

/-- For any nonnegative summable sequence `x`, `achievementSet x = [0, ∑' n, x n]` when it is a
single interval. -/
theorem achievementSet_eq_Icc_of_isSingleInterval {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hI : IsSingleInterval (achievementSet x)) :
    achievementSet x = Set.Icc 0 (∑' n, x n) := by
  rw [isSingleInterval_def] at hI
  obtain ⟨a, b, hab, heq⟩ := hI
  have hsub : achievementSet x ⊆ Set.Icc 0 (∑' n, x n) := achievementSet_subset_Icc hx0 hxs
  have h0 : (0 : ℝ) ∈ Set.Icc a b := heq ▸ zero_mem_achievementSet x
  have hS : (∑' n, x n) ∈ Set.Icc a b := heq ▸ tsum_mem_achievementSet x
  have ha0 : a = 0 := by
    have ha_mem : a ∈ achievementSet x := heq ▸ ⟨le_rfl, hab.le⟩
    linarith [(hsub ha_mem).1, h0.1]
  have hbS : b = ∑' n, x n := by
    have hb_mem : b ∈ achievementSet x := heq ▸ ⟨hab.le, le_rfl⟩
    linarith [(hsub hb_mem).2, hS.2]
  rw [heq, ha0, hbS]

theorem IsIntervalFilling.achievementSet_eq {x : ℕ → ℝ} (hx : IsIntervalFilling x) :
    achievementSet x = Set.Icc 0 (∑' n, x n) :=
  achievementSet_eq_Icc_of_isSingleInterval hx.1.nonneg hx.1.summable hx.2

theorem isSingleInterval_Icc_zero {S : ℝ} (hS : 0 < S) :
    IsSingleInterval (Set.Icc 0 S) := by
  rw [isSingleInterval_def]
  exact ⟨0, S, hS, rfl⟩

/-! ### Topological helper lemmas for Cantor sets -/

private lemma totallyDisconnectedSpace_of_no_Icc {K : Set ℝ}
    (hno : ∀ a b : ℝ, a < b → ¬ Set.Icc a b ⊆ K) :
    TotallyDisconnectedSpace K where
  isTotallyDisconnected_univ := by
    intro s _ hs x hx y hy
    by_contra hxy
    have himg : IsPreconnected ((Subtype.val : K → ℝ) '' s) :=
      hs.image Subtype.val continuous_subtype_val.continuousOn
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hsub : Set.Icc x.1 y.1 ⊆ (Subtype.val : K → ℝ) '' s :=
        himg.Icc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      exact hno x.1 y.1 hlt (hsub.trans (Subtype.coe_image_subset K s))
    · have hsub : Set.Icc y.1 x.1 ⊆ (Subtype.val : K → ℝ) '' s :=
        himg.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
      exact hno y.1 x.1 hlt (hsub.trans (Subtype.coe_image_subset K s))

private lemma no_Icc_of_totallyDisconnected {K : Set ℝ}
    [TotallyDisconnectedSpace K] {a b : ℝ} (hab : a < b) :
    ¬ Set.Icc a b ⊆ K := by
  intro hsub
  have : PreconnectedSpace (Set.Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f : Set.Icc a b → K := fun t ↦ ⟨t.1, hsub t.2⟩
  have hconn : IsPreconnected (f '' Set.univ) :=
    isPreconnected_univ.image f (continuous_subtype_val.subtype_mk _).continuousOn
  have hsub_s := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hconn
  have heq := congrArg Subtype.val (hsub_s (mem_image_of_mem f (mem_univ ⟨a, le_rfl, hab.le⟩))
    (mem_image_of_mem f (mem_univ ⟨b, hab.le, le_rfl⟩)))
  exact hab.ne heq

/-- No nontrivial closed interval is contained in a Cantor set. -/
theorem no_Icc_of_isCantorSet {K : Set ℝ} (hK : IsCantorSet K) {a b : ℝ} (hab : a < b) :
    ¬ Set.Icc a b ⊆ K := by
  rw [isCantorSet_def] at hK
  obtain ⟨e⟩ := hK
  let e' : K ≃ₜ (ℕ → Bool) := e.trans cantorSetHomeomorphNatToBool
  have : TotallyDisconnectedSpace K :=
    { isTotallyDisconnected_univ := by
        intro s _ hs x hx y hy
        have himg : IsPreconnected (e' '' s) := hs.image e' e'.continuous.continuousOn
        have hsub : (e' '' s).Subsingleton :=
          TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) himg
        exact e'.injective (hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)) }
  exact no_Icc_of_totallyDisconnected hab

/-- No singleton is open in a Cantor set. -/
theorem not_isOpen_singleton_of_isCantorSet {K : Set ℝ} (hK : IsCantorSet K) (x : K) :
    ¬ IsOpen ({x} : Set K) := by
  rw [isCantorSet_def] at hK
  obtain ⟨e⟩ := hK
  intro hx
  have himg : IsOpen (e '' ({x} : Set K)) := e.isOpenMap _ hx
  rw [image_singleton] at himg
  exact TopologicalSpace.not_isOpen_singleton_cantorSet (e x) himg

/-- If `achievementSet x` is infinite and `cardinalRange x = {1}`, then `achievementSet x` is a
Cantor set. -/
theorem isCantorSet_of_cardinalRange_eq_singleton {x : ℕ → ℝ} (hx_sum : Summable x)
    (hinf : (achievementSet x).Infinite) (hrng : cardinalRange x = {1}) :
    IsCantorSet (achievementSet x) := by
  have hall1 : ∀ t ∈ achievementSet x, cardinalFun x t = 1 := fun t ht ↦ by
    have hmem : cardinalFun x t ∈ ({1} : Set Cardinal) :=
      hrng ▸ mem_cardinalRange_iff.mpr ⟨t, ht, rfl⟩
    simpa using hmem
  have hinj : Function.Injective (subsum x) := by
    intro ε₁ ε₂ heq
    have ht : subsum x ε₁ ∈ achievementSet x := mem_achievementSet_iff.mpr ⟨ε₁, rfl⟩
    have h1 := hall1 _ ht
    rw [cardinalFun_def, Cardinal.eq_one_iff_unique] at h1
    exact congrArg Subtype.val (@Subsingleton.elim _ h1.1 ⟨ε₁, rfl⟩ ⟨ε₂, heq.symm⟩)
  let e : ({n : ℕ // x n ≠ 0} → Bool) ≃ₜ achievementSet x :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun ε ↦ ⟨subsum x ε, mem_achievementSet_iff.mpr ⟨ε, rfl⟩⟩)
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
         fun ⟨y, hy⟩ ↦ let ⟨ε, hε⟩ := mem_achievementSet_iff.mp hy; ⟨ε, Subtype.ext hε⟩⟩)
      ((continuous_subsum hx_sum).subtype_mk _)
  have hinf_supp : Infinite {n : ℕ // x n ≠ 0} := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    rw [achievementSet_def] at hinf
    exact hinf (Set.finite_range _)
  have : Nonempty (achievementSet x) := ⟨⟨0, zero_mem_achievementSet x⟩⟩
  have hno_iso : ∀ ε : {n : ℕ // x n ≠ 0} → Bool, ¬ IsOpen ({ε} : Set _) :=
    TopologicalSpace.not_isOpen_singleton_pi
  have hno_iso_A : ∀ y : achievementSet x, ¬ IsOpen ({y} : Set (achievementSet x)) := by
    intro y hy
    have himg : IsOpen (e.symm '' ({y} : Set (achievementSet x))) := e.symm.isOpenMap _ hy
    rw [image_singleton] at himg
    exact hno_iso _ himg
  have : CompactSpace (achievementSet x) := e.compactSpace
  have htd : TotallyDisconnectedSpace (achievementSet x) :=
    { isTotallyDisconnected_univ := by
        intro s _ hs a ha b hb
        have himg : IsPreconnected (e.symm '' s) :=
          hs.image e.symm e.symm.continuous.continuousOn
        have hsub : (e.symm '' s).Subsingleton :=
          TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) himg
        exact e.symm.injective (hsub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)) }
  rw [isCantorSet_def]
  exact (TopologicalSpace.nonempty_homeomorph_cantorSet_iff_metrizable _).mpr
    ⟨inferInstance, inferInstance, htd, inferInstance, hno_iso_A⟩

/-- A nonempty finite union of translates of a Cantor set in `ℝ` is a Cantor set. -/
theorem isCantorSet_iUnion_translate {K : Set ℝ} (hK : IsCantorSet K) (F : Finset ℝ)
    (hF : F.Nonempty) : IsCantorSet (⋃ f ∈ F, (f + ·) '' K) := by
  have hK_orig := hK
  rw [isCantorSet_def] at hK ⊢
  obtain ⟨e⟩ := hK
  have hK_comp : IsCompact K := by
    have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
    have : CompactSpace K := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hK_ne : K.Nonempty :=
    ⟨(e.symm (cantorSetHomeomorphNatToBool.symm (fun _ ↦ false))).1, (e.symm _).2⟩
  let L : Set ℝ := ⋃ f ∈ F, (f + ·) '' K
  have hL_comp : IsCompact L := F.finite_toSet.isCompact_biUnion fun _ _ ↦
    hK_comp.image (continuous_const.add continuous_id)
  have hL_ne : L.Nonempty := by
    obtain ⟨f, hf⟩ := hF
    obtain ⟨x, hx⟩ := hK_ne
    exact ⟨f + x, mem_biUnion hf ⟨x, hx, rfl⟩⟩
  have hL_no_Icc : ∀ a b : ℝ, a < b → ¬ Set.Icc a b ⊆ L := by
    have haux : ∀ S : Finset ℝ, ∀ a b : ℝ, a < b →
        ¬ Set.Icc a b ⊆ ⋃ f ∈ S, (f + ·) '' K := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro a b hab hsub
        have : a ∈ (∅ : Set ℝ) := by simpa using hsub ⟨le_rfl, hab.le⟩
        exact this
      | @insert f S hf ih =>
        intro a b hab hsub
        have hf_closed : IsClosed ((f + ·) '' K) :=
          (hK_comp.image (continuous_const.add continuous_id)).isClosed
        have hf_no_Icc : ∀ u v : ℝ, u < v → ¬ Set.Icc u v ⊆ (f + ·) '' K := by
          intro u v huv hsubf
          have hsubK : Set.Icc (u - f) (v - f) ⊆ K := by
            intro t ht
            have hmem : f + t ∈ (f + ·) '' K :=
              hsubf ⟨by linarith [ht.1], by linarith [ht.2]⟩
            obtain ⟨z, hz, hzf⟩ := hmem
            dsimp only at hzf
            rwa [show t = z by linarith]
          exact no_Icc_of_isCantorSet hK_orig (by linarith : u - f < v - f) hsubK
        have hex : ∃ t ∈ Set.Ioo a b, t ∉ (f + ·) '' K := by
          by_contra hall
          push Not at hall
          let m := (a + b) / 2
          have hm : m = (a + b) / 2 := rfl
          exact hf_no_Icc ((a + m) / 2) ((m + b) / 2) (by linarith [hm])
            fun t ht ↦ hall t ⟨by linarith [ht.1, hm], by linarith [ht.2, hm]⟩
        obtain ⟨t, htIoo, ht_not⟩ := hex
        obtain ⟨r, hr, hball⟩ :=
          Metric.isOpen_iff.mp (hf_closed.isOpen_compl.inter isOpen_Ioo) t ⟨ht_not, htIoo⟩
        refine ih (t - r / 2) (t + r / 2) (by linarith) fun u hu ↦ ?_
        have hdist : dist u t < r := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2]
        have hu_in := hball hdist
        have hu_L := hsub ⟨hu_in.2.1.le, hu_in.2.2.le⟩
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hu_L ⊢
        rcases hu_L with ⟨g, rfl | hg, hgu⟩
        · exact False.elim (hu_in.1 hgu)
        · exact ⟨g, hg, hgu⟩
    exact haux F
  have hL_td : TotallyDisconnectedSpace L := totallyDisconnectedSpace_of_no_Icc hL_no_Icc
  have hL_no_iso : ∀ x : L, ¬ IsOpen ({x} : Set L) := by
    rintro ⟨x, hx⟩ hopen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUo, hUeq⟩ := hopen
    simp only [L, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨f, hf, y, hy, rfl⟩ := hx
    have hinv_mem : ∀ z : (f + ·) '' K, z.1 - f ∈ K := fun z ↦ by
      obtain ⟨w, hw, hwz⟩ := z.2
      dsimp only at hwz
      rwa [show z.1 - f = w by linarith]
    let φ : K ≃ₜ ((f + ·) '' K) :=
      { toFun := fun z ↦ ⟨f + z.1, z.1, z.2, rfl⟩
        invFun := fun z ↦ ⟨z.1 - f, hinv_mem z⟩
        left_inv := fun _ ↦ Subtype.ext (by ring)
        right_inv := fun _ ↦ Subtype.ext (by ring)
        continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.sub continuous_const)
          hinv_mem }
    have hsub_open : IsOpen ({⟨y, hy⟩} : Set K) := by
      rw [← φ.isOpen_image]
      have himg_eq : φ '' ({⟨y, hy⟩} : Set K) =
          (Subtype.val : (f + ·) '' K → ℝ) ⁻¹' U := by
        ext ⟨z, hz⟩
        simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_preimage]
        constructor
        · rintro ⟨w, rfl, hw⟩
          have hzw : z = f + y := congrArg Subtype.val hw.symm
          have hmem : (⟨f + y, mem_biUnion hf ⟨y, hy, rfl⟩⟩ : L) ∈ ({⟨f + y, _⟩} : Set L) :=
            rfl
          rw [← hUeq] at hmem
          simpa [hzw] using hmem
        · intro hzU
          have hmemL : (⟨z, mem_biUnion hf hz⟩ : L) ∈ Subtype.val ⁻¹' U := hzU
          rw [hUeq] at hmemL
          have hzy : z = f + y := congrArg Subtype.val hmemL
          exact ⟨⟨y, hy⟩, rfl, Subtype.ext hzy.symm⟩
      rw [himg_eq]
      exact hUo.preimage continuous_subtype_val
    exact not_isOpen_singleton_of_isCantorSet hK_orig ⟨y, hy⟩ hsub_open
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL_comp
  have : Nonempty L := hL_ne.to_subtype
  exact (TopologicalSpace.nonempty_homeomorph_cantorSet_iff_metrizable L).mpr
    ⟨inferInstance, inferInstance, hL_td, inferInstance, hL_no_iso⟩

/-- If `K ⊆ [0, S]` is a Cantor set, then `K ∪ (S + ·) '' K` is also a Cantor set. -/
theorem isCantorSet_union_self_add {K : Set ℝ} (hK : IsCantorSet K) {S : ℝ}
    (hK_sub : K ⊆ Set.Icc 0 S) :
    IsCantorSet (K ∪ (S + ·) '' K) := by
  have hK' := hK
  rw [isCantorSet_def] at hK'
  obtain ⟨e⟩ := hK'
  have hK_comp : IsCompact K := by
    have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
    have : CompactSpace K := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  have hK_ne : K.Nonempty :=
    ⟨(e.symm (cantorSetHomeomorphNatToBool.symm (fun _ ↦ false))).1, (e.symm _).2⟩
  let L : Set ℝ := K ∪ (S + ·) '' K
  have hL_comp : IsCompact L := hK_comp.union (hK_comp.image (continuous_const.add continuous_id))
  have hL_ne : L.Nonempty := hK_ne.inl
  have hL_no_Icc : ∀ a b : ℝ, a < b → ¬ Set.Icc a b ⊆ L := by
    intro a b hab hsub
    rcases lt_or_ge a S with haS | hSa
    · let b' := (a + min b S) / 2
      have hb' : b' = (a + min b S) / 2 := rfl
      have hab' : a < b' := by linarith [lt_min hab haS, hb']
      have hb'S : b' < S := by linarith [min_le_right b S, hb']
      have hsubK : Set.Icc a b' ⊆ K := by
        intro t ht
        have hmem : t ∈ L :=
          hsub ⟨ht.1, ht.2.trans (by linarith [hab, min_le_left b S, hb'])⟩
        rcases hmem with htK | ⟨y, hy, hyt⟩
        · exact htK
        · exfalso
          dsimp only at hyt
          have hy0 := (hK_sub hy).1
          linarith [ht.2]
      exact no_Icc_of_isCantorSet hK hab' hsubK
    · let a' := (a + b) / 2
      have ha' : a' = (a + b) / 2 := rfl
      have ha'b : a' < b := by linarith [ha']
      have hSa' : S < a' := by linarith [ha']
      have hsubK : Set.Icc (a' - S) (b - S) ⊆ K := by
        intro t ht
        have hmem : S + t ∈ L := hsub ⟨by linarith [ht.1, hab, ha'], by linarith [ht.2]⟩
        rcases hmem with htK | ⟨y, hy, hyt⟩
        · exfalso
          have hle := (hK_sub htK).2
          linarith [ht.1]
        · dsimp only at hyt
          rwa [show t = y by linarith]
      exact no_Icc_of_isCantorSet hK (by linarith : a' - S < b - S) hsubK
  have hL_td : TotallyDisconnectedSpace L := totallyDisconnectedSpace_of_no_Icc hL_no_Icc
  have hL_no_iso : ∀ x : L, ¬ IsOpen ({x} : Set L) := by
    rintro ⟨x, hx⟩ hopen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUo, hUeq⟩ := hopen
    have hLU : L ∩ U = {x} := by
      ext t
      constructor
      · rintro ⟨htL, htU⟩
        have hmem := congrArg (fun T : Set L ↦ (⟨t, htL⟩ : L) ∈ T) hUeq
        exact congrArg Subtype.val (hmem.mp htU)
      · intro htx
        rw [Set.mem_singleton_iff] at htx
        subst htx
        have hmem := congrArg (fun T : Set L ↦ (⟨t, hx⟩ : L) ∈ T) hUeq
        exact ⟨hx, hmem.mpr rfl⟩
    rcases hx with hxK | ⟨y, hy, hxy⟩
    · have hopen_K : IsOpen ({⟨x, hxK⟩} : Set K) := by
        rw [isOpen_induced_iff]
        refine ⟨U, hUo, ?_⟩
        ext ⟨t, htK⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro htU
          have htL : t ∈ L ∩ U := ⟨Or.inl htK, htU⟩
          rw [hLU] at htL
          exact Subtype.ext htL
        · intro hteq
          have htx : t = x := congrArg Subtype.val hteq
          subst htx
          have hxLU : t ∈ L ∩ U := hLU ▸ Set.mem_singleton t
          exact hxLU.2
      exact not_isOpen_singleton_of_isCantorSet hK ⟨x, hxK⟩ hopen_K
    · dsimp only at hxy
      have hopen_K : IsOpen ({⟨y, hy⟩} : Set K) := by
        rw [isOpen_induced_iff]
        refine ⟨(S + ·) ⁻¹' U, hUo.preimage (continuous_const.add continuous_id), ?_⟩
        ext ⟨t, htK⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro htU
          have htL : S + t ∈ L ∩ U := ⟨Or.inr ⟨t, htK, rfl⟩, htU⟩
          rw [hLU, Set.mem_singleton_iff] at htL
          exact Subtype.ext (by linarith)
        · intro hteq
          have hty : t = y := congrArg Subtype.val hteq
          subst hty
          have hxLU : x ∈ L ∩ U := hLU ▸ Set.mem_singleton x
          simpa [hxy] using hxLU.2
      exact not_isOpen_singleton_of_isCantorSet hK ⟨y, hy⟩ hopen_K
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL_comp
  have : Nonempty L := hL_ne.to_subtype
  rw [isCantorSet_def]
  exact (TopologicalSpace.nonempty_homeomorph_cantorSet_iff_metrizable L).mpr
    ⟨inferInstance, inferInstance, hL_td, inferInstance, hL_no_iso⟩

/-! ### Topological helper lemmas for Cantorvals -/

/-- Translating a Cantorval preserves the Cantorval property. -/
theorem isCantorval_translate {K : Set ℝ} (hK : IsCantorval K) (c : ℝ) :
    IsCantorval ((c + ·) '' K) := by
  rw [isCantorval_def] at hK ⊢
  rcases hK with ⟨hcomp, hne, hclos, hint, hno_open⟩
  let h : ℝ ≃ₜ ℝ := Homeomorph.addLeft c
  refine ⟨hcomp.image h.continuous, hne.image h, ?_, ?_, ?_⟩
  · change closure (interior (h '' K)) = h '' K
    rw [← h.image_interior, ← h.image_closure, hclos]
  · change (interior (h '' K)).Nonempty
    rw [← h.image_interior]
    exact hint.image h
  · intro a b hab hsub hopen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hUo, hUeq⟩ := hopen
    refine hno_open (a - c) (b - c) (by linarith) (fun t ht ↦ ?_) ?_
    · have hmem : c + t ∈ (c + ·) '' K := hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨z, hz, hzt⟩ := hmem
      dsimp only at hzt
      rwa [show t = z by linarith]
    · rw [isOpen_induced_iff]
      refine ⟨(c + ·) ⁻¹' U, hUo.preimage (continuous_const.add continuous_id), ?_⟩
      ext ⟨t, ht⟩
      have hmem := congrArg
        (fun S : Set ((c + ·) '' K) ↦ (⟨c + t, t, ht, rfl⟩ : (c + ·) '' K) ∈ S) hUeq
      simpa [Set.mem_preimage, Set.mem_Icc, sub_eq_add_neg, le_sub_iff_add_le,
        sub_le_iff_le_add, add_comm] using hmem

/-- A nonempty finite union of strictly separated translates of a Cantorval `K ⊆ [0, S]` is a
Cantorval. -/
theorem isCantorval_iUnion_separated_translate {K : Set ℝ} (hK : IsCantorval K)
    {S : ℝ} (hK_sub : K ⊆ Set.Icc 0 S) (F : Finset ℝ) (hF : F.Nonempty)
    (hsep : ∀ f₁ ∈ F, ∀ f₂ ∈ F, f₁ < f₂ → f₁ + S < f₂) :
    IsCantorval (⋃ f ∈ F, (f + ·) '' K) := by
  have hK' := (isCantorval_def K).mp hK
  rcases hK' with ⟨hK_comp, hK_ne, hK_clos, hK_int, hK_no⟩
  let L : Set ℝ := ⋃ f ∈ F, (f + ·) '' K
  have hcomp : IsCompact L := F.finite_toSet.isCompact_biUnion fun _ _ ↦
    hK_comp.image (continuous_const.add continuous_id)
  have hne : L.Nonempty := by
    obtain ⟨f, hf⟩ := hF
    obtain ⟨x, hx⟩ := hK_ne
    exact ⟨f + x, mem_biUnion hf ⟨x, hx, rfl⟩⟩
  have hclos : closure (interior L) = L := by
    refine subset_antisymm (hcomp.isClosed.closure_subset_iff.mpr interior_subset) ?_
    intro x hx
    simp only [L, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨f, hf, y, hy, rfl⟩ := hx
    have htr := (isCantorval_def _).mp (isCantorval_translate hK f)
    have hsub : (f + ·) '' K ⊆ L := Set.subset_biUnion_of_mem (u := fun g ↦ (g + ·) '' K) hf
    have hmem_cl : f + y ∈ closure (interior ((f + ·) '' K)) := by
      rw [htr.2.2.1]; exact ⟨y, hy, rfl⟩
    exact closure_mono (interior_mono hsub) hmem_cl
  have hint : (interior L).Nonempty := by
    obtain ⟨f, hf⟩ := hF
    have htr := (isCantorval_def _).mp (isCantorval_translate hK f)
    obtain ⟨x, hx⟩ := htr.2.2.2.1
    exact ⟨x, interior_mono (Set.subset_biUnion_of_mem (u := fun g ↦ (g + ·) '' K) hf) hx⟩
  rw [isCantorval_def]
  refine ⟨hcomp, hne, hclos, hint, ?_⟩
  intro a b hab hsub hopen
  have hconn : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
  have hex_f : ∃ f ∈ F, Set.Icc a b ⊆ (f + ·) '' K := by
    have ha : a ∈ L := hsub ⟨le_rfl, hab.le⟩
    simp only [L, Set.mem_iUnion, exists_prop] at ha
    obtain ⟨f, hf, y, hy, hfy⟩ := ha
    refine ⟨f, hf, fun t ht ↦ ?_⟩
    have hmem : t ∈ L := hsub ht
    simp only [L, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨g, hg, z, hz, hgz⟩ := hmem
    dsimp only at hfy hgz
    have hf_sub : (f + ·) '' K ⊆ Set.Icc f (f + S) := by
      rintro w ⟨u, hu, rfl⟩
      exact ⟨by linarith [(hK_sub hu).1], by linarith [(hK_sub hu).2]⟩
    have ha_in : a ∈ Set.Icc f (f + S) := hf_sub ⟨y, hy, hfy⟩
    by_cases hfg : f = g
    · exact hfg ▸ ⟨z, hz, hgz⟩
    · rcases lt_or_gt_of_ne hfg with hlt | hlt
      · let G : Finset ℝ := F.filter (fun q ↦ f < q)
        have hG_ne : G.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨hg, hlt⟩⟩
        let g₀ : ℝ := G.min' hG_ne
        have hg₀_mem := Finset.mem_filter.mp (G.min'_mem hG_ne)
        have hg₀_gap : f + S < g₀ := hsep f hf g₀ hg₀_mem.1 hg₀_mem.2
        let mid : ℝ := (f + S + g₀) / 2
        have hmid : mid = (f + S + g₀) / 2 := rfl
        have hS0 : 0 ≤ S := (hK_sub hy).1.trans (hK_sub hy).2
        have hcov : Set.Icc a b ⊆ Set.Iio mid ∪ Set.Ioi mid := by
          intro w hw
          have hwL := hsub hw
          simp only [Set.mem_iUnion, exists_prop] at hwL
          obtain ⟨q, hq, u, hu, hwq⟩ := hwL
          dsimp only at hwq
          subst hwq
          have huS := hK_sub hu
          rcases lt_trichotomy q f with hqf | rfl | hqf
          · left
            change q + u < mid
            have hqf_gap : q + S < f := hsep q hq f hf hqf
            linarith [huS.2, hmid]
          · left
            change q + u < mid
            linarith [huS.2, hmid]
          · right
            change mid < q + u
            have hg₀_le : g₀ ≤ q := Finset.min'_le G q (Finset.mem_filter.mpr ⟨hq, hqf⟩)
            linarith [huS.1, hmid]
        have hne1 : (Set.Icc a b ∩ Set.Iio mid).Nonempty := by
          refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
          change a < mid
          linarith [ha_in.2, hmid]
        have hne2 : (Set.Icc a b ∩ Set.Ioi mid).Nonempty := by
          refine ⟨t, ht, ?_⟩
          change mid < t
          have hg₀_le : g₀ ≤ g := Finset.min'_le G g (Finset.mem_filter.mpr ⟨hg, hlt⟩)
          linarith [(hK_sub hz).1, hmid]
        obtain ⟨w, _, hw1, hw2⟩ := hconn _ _ isOpen_Iio isOpen_Ioi hcov hne1 hne2
        exact False.elim (lt_asymm (Set.mem_Iio.mp hw1) (Set.mem_Ioi.mp hw2))
      · let G : Finset ℝ := F.filter (fun q ↦ q < f)
        have hG_ne : G.Nonempty := ⟨g, Finset.mem_filter.mpr ⟨hg, hlt⟩⟩
        let g₀ : ℝ := G.max' hG_ne
        have hg₀_mem := Finset.mem_filter.mp (G.max'_mem hG_ne)
        have hg₀_gap : g₀ + S < f := hsep g₀ hg₀_mem.1 f hf hg₀_mem.2
        let mid : ℝ := (g₀ + S + f) / 2
        have hmid : mid = (g₀ + S + f) / 2 := rfl
        have hcov : Set.Icc a b ⊆ Set.Iio mid ∪ Set.Ioi mid := by
          intro w hw
          have hwL := hsub hw
          simp only [Set.mem_iUnion, exists_prop] at hwL
          obtain ⟨q, hq, u, hu, hwq⟩ := hwL
          dsimp only at hwq
          subst hwq
          have huS := hK_sub hu
          rcases lt_or_ge q f with hqf | hfq
          · left
            change q + u < mid
            have hq_le : q ≤ g₀ := Finset.le_max' G q (Finset.mem_filter.mpr ⟨hq, hqf⟩)
            linarith [huS.2, hmid]
          · right
            change mid < q + u
            linarith [huS.1, hmid]
        have hne1 : (Set.Icc a b ∩ Set.Iio mid).Nonempty := by
          refine ⟨t, ht, ?_⟩
          change t < mid
          have hg_le : g ≤ g₀ := Finset.le_max' G g (Finset.mem_filter.mpr ⟨hg, hlt⟩)
          linarith [(hK_sub hz).2, hmid]
        have hne2 : (Set.Icc a b ∩ Set.Ioi mid).Nonempty := by
          refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
          change mid < a
          linarith [ha_in.1, hmid]
        obtain ⟨w, _, hw1, hw2⟩ := hconn _ _ isOpen_Iio isOpen_Ioi hcov hne1 hne2
        exact False.elim (lt_asymm (Set.mem_Iio.mp hw1) (Set.mem_Ioi.mp hw2))
  obtain ⟨f, hf, hsub_f⟩ := hex_f
  have htr := (isCantorval_def _).mp (isCantorval_translate hK f)
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUo, hUeq⟩ := hopen
  refine htr.2.2.2.2 a b hab hsub_f ?_
  rw [isOpen_induced_iff]
  refine ⟨U, hUo, ?_⟩
  ext ⟨z, hz⟩
  have hmem := congrArg (fun T : Set L ↦ (⟨z, mem_biUnion hf hz⟩ : L) ∈ T) hUeq
  simpa using hmem

/-- If `K ⊆ [0, S]` is a Cantorval containing `0` and `S`, then `K ∪ (S + ·) '' K` is also a
Cantorval. -/
theorem isCantorval_union_self_add {K : Set ℝ} (hK : IsCantorval K) {S : ℝ}
    (hK_sub : K ⊆ Set.Icc 0 S) (h0 : (0 : ℝ) ∈ K) (hS_mem : S ∈ K) :
    IsCantorval (K ∪ (S + ·) '' K) := by
  have hK' := (isCantorval_def K).mp hK
  rcases hK' with ⟨hK_comp, hK_ne, hK_clos, hK_int, hK_no⟩
  let L : Set ℝ := K ∪ (S + ·) '' K
  have htr_cv := isCantorval_translate hK S
  have htr := (isCantorval_def _).mp htr_cv
  have hcomp : IsCompact L := hK_comp.union htr.1
  have hne : L.Nonempty := hK_ne.inl
  have hclos : closure (interior L) = L := by
    refine subset_antisymm (hcomp.isClosed.closure_subset_iff.mpr interior_subset) ?_
    rintro x (hx | hx)
    · have : x ∈ closure (interior K) := by rw [hK_clos]; exact hx
      exact closure_mono (interior_mono Set.subset_union_left) this
    · have : x ∈ closure (interior ((S + ·) '' K)) := by rw [htr.2.2.1]; exact hx
      exact closure_mono (interior_mono Set.subset_union_right) this
  have hint : (interior L).Nonempty := by
    obtain ⟨x, hx⟩ := hK_int
    exact ⟨x, interior_mono Set.subset_union_left hx⟩
  rw [isCantorval_def]
  refine ⟨hcomp, hne, hclos, hint, ?_⟩
  intro a b hab hsub hopen
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hUo, hUeq⟩ := hopen
  have hLU : L ∩ U = Set.Icc a b := by
    ext t
    constructor
    · rintro ⟨htL, htU⟩
      have := congrArg (fun T : Set L ↦ (⟨t, htL⟩ : L) ∈ T) hUeq
      simpa using this.mp htU
    · intro ht
      have htL := hsub ht
      have := congrArg (fun T : Set L ↦ (⟨t, htL⟩ : L) ∈ T) hUeq
      exact ⟨htL, this.mpr ht⟩
  rcases le_or_gt b S with hbS | hSb
  · have hsubK : Set.Icc a b ⊆ K := by
      intro t ht
      rcases hsub ht with htK | ⟨y, hy, hyt⟩
      · exact htK
      · dsimp only at hyt
        have hy0 := (hK_sub hy).1
        have hS_eq : t = S := by linarith [ht.2]
        rwa [hS_eq]
    refine hK_no a b hab hsubK ?_
    rw [isOpen_induced_iff]
    refine ⟨U, hUo, ?_⟩
    ext ⟨t, htK⟩
    simp only [Set.mem_preimage]
    constructor
    · intro htU
      have : t ∈ L ∩ U := ⟨Or.inl htK, htU⟩
      rwa [hLU] at this
    · intro ht
      have : t ∈ L ∩ U := hLU ▸ ht
      exact this.2
  · by_cases haS : S ≤ a
    · have hsubR : Set.Icc a b ⊆ (S + ·) '' K := by
        intro t ht
        rcases hsub ht with htK | htR
        · have ht_le := (hK_sub htK).2
          have ht_eq : t = S := by linarith [ht.1]
          exact ⟨0, h0, by linarith⟩
        · exact htR
      refine htr.2.2.2.2 a b hab hsubR ?_
      rw [isOpen_induced_iff]
      refine ⟨U, hUo, ?_⟩
      ext ⟨t, htR⟩
      simp only [Set.mem_preimage]
      constructor
      · intro htU
        have : t ∈ L ∩ U := ⟨Or.inr htR, htU⟩
        rwa [hLU] at this
      · intro ht
        have : t ∈ L ∩ U := hLU ▸ ht
        exact this.2
    · have ha_lt : a < S := lt_of_not_ge haS
      have hsubK : Set.Icc a S ⊆ K := by
        intro t ht
        rcases hsub ⟨ht.1, ht.2.trans hSb.le⟩ with htK | ⟨y, hy, hyt⟩
        · exact htK
        · dsimp only at hyt
          have hy0 := (hK_sub hy).1
          have hS_eq : t = S := by linarith [ht.2]
          rwa [hS_eq]
      refine hK_no a S ha_lt hsubK ?_
      rw [isOpen_induced_iff]
      refine ⟨U, hUo, ?_⟩
      ext ⟨t, htK⟩
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor
      · intro htU
        have htab : t ∈ Set.Icc a b := hLU ▸ ⟨Or.inl htK, htU⟩
        exact ⟨htab.1, (hK_sub htK).2⟩
      · intro ht
        have : t ∈ L ∩ U := hLU ▸ ⟨ht.1, ht.2.trans hSb.le⟩
        exact this.2

end Papers.arxiv_2508_13016
