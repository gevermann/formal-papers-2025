module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.ZeroSum
public import Papers.arxiv_2512_17790.AlgebraBasics
public import Papers.arxiv_2512_17790.Blueprints
public import Papers.arxiv_2512_17790.BlueprintPartition
public import Papers.arxiv_2512_17790.WellBehaved
public import Papers.arxiv_2512_17790.Gadgets

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Embedding Algorithm and Zero-Sum Extraction (Sections 7.3–7.4)

Formalization of Sections 7.3–7.4 (`\label{sub1}`, `\label{Amain}`, `\label{embG}`) of Katz,
Lian, Malekshahian, and Shapiro (`arXiv:2512.17790`), including the Phase 1 to Phase 2 pool
reset `phase2PoolAfter`, `FinderRun`/`FinderResult`, `AlgoRun`, the remainder embedding `F_rem`,
and `Theorem \ref{embG}` (`exists_zeroSum_copy_of_completeEmbeddingOutput`). All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset
open scoped Pointwise

/-! ### 1. Phase 1 to Phase 2 Pool Reset and Color-Class Lower Bounds -/

section LargeColorClasses
variable {R₀ Γ₀ : Type*} [DecidableEq Γ₀]

/-- Every nonempty `C`-color class in `R` has cardinality at least `2 * Δ ^ 2`. -/
def HasLargeColorClasses (C : R₀ → Γ₀) (Δ : ℕ) (R : Finset R₀) : Prop :=
  ∀ t : Γ₀, (R.filter fun x ↦ C x = t).Nonempty → 2 * Δ ^ 2 ≤ (R.filter fun x ↦ C x = t).card

theorem hasLargeColorClasses_def (C : R₀ → Γ₀) (Δ : ℕ) (R : Finset R₀) :
    HasLargeColorClasses C Δ R = ∀ t : Γ₀, (R.filter fun x ↦ C x = t).Nonempty →
      2 * Δ ^ 2 ≤ (R.filter fun x ↦ C x = t).card := by rfl

@[simp] theorem hasLargeColorClasses_iff (C : R₀ → Γ₀) (Δ : ℕ) (R : Finset R₀) :
    HasLargeColorClasses C Δ R ↔ ∀ t : Γ₀, (R.filter fun x ↦ C x = t).Nonempty →
      2 * Δ ^ 2 ≤ (R.filter fun x ↦ C x = t).card := by rfl

private lemma hasLargeColorClasses_filter_self (C : R₀ → Γ₀) (Δ : ℕ) (A : Finset R₀) :
    HasLargeColorClasses C Δ
      (A.filter fun v ↦ 2 * Δ ^ 2 ≤ (A.filter fun w ↦ C w = C v).card) := by
  intro t ⟨x₀, hx₀⟩; obtain ⟨hx₀F, hx₀C⟩ := mem_filter.mp hx₀
  have hc : 2 * Δ ^ 2 ≤ (A.filter fun y ↦ C y = t).card := by
    simpa [hx₀C] using (mem_filter.mp hx₀F).2
  exact hc.trans (card_le_card fun y hy ↦ let ⟨hyA, hyC⟩ := mem_filter.mp hy
    mem_filter.mpr ⟨mem_filter.mpr ⟨hyA, by simpa [hyC] using hc⟩, hyC⟩)

private lemma card_fiber_sdiff_filter_le [DecidableEq R₀] (C : R₀ → Γ₀) (B : ℕ)
    (A : Finset R₀) (t : Γ₀) :
    ((A \ A.filter fun x ↦ B ≤ (A.filter fun y ↦ C y = C x).card).filter
      fun x ↦ C x = t).card ≤ B - 1 := by
  by_cases hne : ((A \ A.filter fun x ↦ B ≤ (A.filter fun y ↦ C y = C x).card).filter
      fun x ↦ C x = t).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨hx₀S, hx₀C⟩ := mem_filter.mp hx₀
    have hlt : (A.filter fun y ↦ C y = C x₀).card < B := by
      by_contra! hge; exact (mem_sdiff.mp hx₀S).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx₀S).1, hge⟩)
    have hsub : (A \ A.filter fun x ↦ B ≤ (A.filter fun y ↦ C y = C x).card).filter
        (fun x ↦ C x = t) ⊆ A.filter (fun y ↦ C y = C x₀) := fun x hx ↦
      mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2.trans hx₀C.symm⟩
    have := (card_le_card hsub).trans_lt hlt; omega
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

theorem hasLargeColorClasses_filter_step [DecidableEq R₀] (C : R₀ → Γ₀) (Δ : ℕ)
    (R S : Finset R₀) : HasLargeColorClasses C Δ
      ((R \ S).filter fun v ↦ 2 * Δ ^ 2 ≤ ((R \ S).filter fun w ↦ C w = C v).card) :=
  hasLargeColorClasses_filter_self C Δ (R \ S)

/-- Single-step vertex-loss bound when removing `S ⊆ R` and small color classes. -/
theorem card_sdiff_filter_step_le [DecidableEq R₀] (C : R₀ → Γ₀) (Δ : ℕ) {R S : Finset R₀}
    (hR : HasLargeColorClasses C Δ R) (hSR : S ⊆ R) :
    R.card - ((R \ S).filter fun v ↦
        2 * Δ ^ 2 ≤ ((R \ S).filter fun w ↦ C w = C v).card).card ≤
      S.card + (2 * Δ ^ 2 - 1) * (S.image C).card := by
  let Rtmp := R \ S
  let R' := Rtmp.filter fun v ↦ 2 * Δ ^ 2 ≤ (Rtmp.filter fun w ↦ C w = C v).card
  have h1 : Rtmp.card + S.card = R.card := card_sdiff_add_card_eq_card hSR
  have h2 : (Rtmp \ R').card + R'.card = Rtmp.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hL_col : ∀ v ∈ Rtmp \ R', C v ∈ S.image C := fun v hv ↦ by
    obtain ⟨hvT, hvN⟩ := mem_sdiff.mp hv; by_contra hnot
    have heq : Rtmp.filter (fun w ↦ C w = C v) = R.filter (fun w ↦ C w = C v) := by
      ext w; simp only [Rtmp, mem_filter, mem_sdiff]
      exact ⟨fun ⟨⟨hwR, _⟩, hwC⟩ ↦ ⟨hwR, hwC⟩, fun ⟨hwR, hwC⟩ ↦
        ⟨⟨hwR, fun hwS ↦ hnot (mem_image.mpr ⟨w, hwS, hwC⟩)⟩, hwC⟩⟩
    exact hvN (mem_filter.mpr ⟨hvT, heq ▸ hR (C v) ⟨v, mem_filter.mpr ⟨sdiff_subset hvT, rfl⟩⟩⟩)
  have hL_le : (Rtmp \ R').card ≤ (2 * Δ ^ 2 - 1) * (S.image C).card := by
    rw [card_eq_sum_card_fiberwise hL_col]
    exact (sum_le_sum fun t _ ↦ card_fiber_sdiff_filter_le C (2 * Δ ^ 2) Rtmp t).trans
      (by rw [sum_const, smul_eq_mul, mul_comm])
  change R.card - R'.card ≤ S.card + (2 * Δ ^ 2 - 1) * (S.image C).card; omega

/-- Single-step vertex-loss bound on a monochromatic `0`-colored pool `R`. -/
theorem card_sdiff_filter_step_le_of_const {M : Type*} [Zero M] [DecidableEq M] [DecidableEq R₀]
    (C : R₀ → M) (Δ : ℕ) {R S : Finset R₀} (h0 : ∀ x ∈ R, C x = 0) (hSR : S ⊆ R) :
    R.card - ((R \ S).filter fun v ↦
        2 * Δ ^ 2 ≤ ((R \ S).filter fun w ↦ C w = C v).card).card ≤
      S.card + (2 * Δ ^ 2 - 1) := by
  let Rtmp := R \ S
  let R' := Rtmp.filter fun v ↦ 2 * Δ ^ 2 ≤ (Rtmp.filter fun w ↦ C w = C v).card
  change R.card - R'.card ≤ S.card + (2 * Δ ^ 2 - 1)
  have h1 : Rtmp.card + S.card = R.card := card_sdiff_add_card_eq_card hSR
  by_cases hbig : 2 * Δ ^ 2 ≤ Rtmp.card
  · have hR' : R' = Rtmp := filter_eq_self.mpr fun v hv ↦ by
      rwa [filter_eq_self.mpr fun w hw ↦
        (h0 w (sdiff_subset hw)).trans (h0 v (sdiff_subset hv)).symm]
    rw [hR']; omega
  · omega
end LargeColorClasses

section PoolReset
variable {R₀ Γ₀ : Type*} [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ}
  (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) (U : Finset R₀)

/-- Filtered Phase 2 vertex pool after excluding `U` consumed in Phase 1. -/
noncomputable def phase2PoolAfter : Finset R₀ :=
  let _ := Classical.decEq Γ₀
  (wb.R \ U).filter fun x ↦ 2 * Δ ^ 2 ≤ ((wb.R \ U).filter fun y ↦ wb.C y = wb.C x).card
theorem phase2PoolAfter_def [DecidableEq Γ₀] : phase2PoolAfter wb Δ U =
    (wb.R \ U).filter fun x ↦ 2 * Δ ^ 2 ≤ ((wb.R \ U).filter fun y ↦ wb.C y = wb.C x).card := by
  ext x; simp only [phase2PoolAfter, mem_filter]
  exact and_congr_right fun _ ↦ iff_of_eq (by congr 2; ext y; simp)
@[simp] theorem mem_phase2PoolAfter [DecidableEq Γ₀] (x : R₀) : x ∈ phase2PoolAfter wb Δ U ↔
    x ∈ wb.R \ U ∧ 2 * Δ ^ 2 ≤ ((wb.R \ U).filter fun y ↦ wb.C y = wb.C x).card := by
  rw [phase2PoolAfter_def, mem_filter]
theorem phase2PoolAfter_subset : phase2PoolAfter wb Δ U ⊆ wb.R \ U := by
  classical
  exact fun _ hx ↦ ((mem_phase2PoolAfter wb Δ U _).mp hx).1
theorem phase2PoolAfter_subset_R : phase2PoolAfter wb Δ U ⊆ wb.R :=
  (phase2PoolAfter_subset wb Δ U).trans sdiff_subset
theorem disjoint_phase2PoolAfter : Disjoint (phase2PoolAfter wb Δ U) U :=
  disjoint_sdiff_self_left.mono_left (phase2PoolAfter_subset wb Δ U)
@[simp] theorem phase2PoolAfter_empty : phase2PoolAfter wb Δ ∅ = phase2Pool wb Δ := by
  classical
  ext x; simp [mem_phase2PoolAfter, mem_phase2Pool]
theorem card_sdiff_phase2PoolAfter_le :
    ((wb.R \ U) \ phase2PoolAfter wb Δ U).card ≤ 2 * Δ ^ 2 * wb.T.card := by
  classical
  rw [phase2PoolAfter_def]
  rw [card_eq_sum_card_fiberwise (f := wb.C) (t := wb.T)
    fun x hx ↦ wb.C_mem x (sdiff_subset (sdiff_subset hx))]
  exact (sum_le_sum fun t _ ↦ (card_fiber_sdiff_filter_le wb.C (2 * Δ ^ 2) (wb.R \ U) t).trans
    (Nat.sub_le _ 1)).trans (by rw [sum_const, smul_eq_mul, mul_comm])
theorem card_le_card_phase2PoolAfter_add :
    (wb.R \ U).card ≤ (phase2PoolAfter wb Δ U).card + 2 * Δ ^ 2 * wb.T.card := by
  have h1 := card_sdiff_add_card_eq_card (phase2PoolAfter_subset wb Δ U)
  have h2 := card_sdiff_phase2PoolAfter_le wb Δ U; omega
theorem card_R_le_card_phase2PoolAfter_add :
    wb.R.card ≤ (phase2PoolAfter wb Δ U).card + U.card + 2 * Δ ^ 2 * wb.T.card := by
  have h1 := card_le_card_phase2PoolAfter_add wb Δ U
  have h2 : wb.R.card ≤ (wb.R \ U).card + U.card :=
    (card_le_card (sdiff_union_self_eq_union (s := wb.R) (t := U) ▸
      subset_union_left)).trans (card_union_le _ _); omega
theorem hasLargeColorClasses_phase2PoolAfter [DecidableEq Γ₀] :
    HasLargeColorClasses wb.C Δ (phase2PoolAfter wb Δ U) := by
  rw [phase2PoolAfter_def]; exact hasLargeColorClasses_filter_self wb.C Δ (wb.R \ U)
theorem card_colorClass_phase2PoolAfter_ge [DecidableEq Γ₀] {t : Γ₀}
    (hne : ((phase2PoolAfter wb Δ U).filter fun x ↦ wb.C x = t).Nonempty) :
    2 * Δ ^ 2 ≤ ((phase2PoolAfter wb Δ U).filter fun x ↦ wb.C x = t).card :=
  hasLargeColorClasses_phase2PoolAfter wb Δ U t hne
theorem hasLargeColorClasses_phase2Pool [DecidableEq Γ₀] :
    HasLargeColorClasses wb.C Δ (phase2Pool wb Δ) :=
  fun _ hne ↦ card_colorClass_phase2Pool_ge wb Δ hne
end PoolReset

/-! ### 2. Coset Containment Predicate and Blueprint-Pair Domain Helpers -/

section Cosets
/-- `S` contains a coset `r + H` of some nontrivial subgroup `H ≠ ⊥`. -/
def HasNontrivialCoset {M : Type*} [AddCommGroup M] (S : Finset M) : Prop :=
  ∃ (H : AddSubgroup M) (r : M), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ S
theorem hasNontrivialCoset_def {M : Type*} [AddCommGroup M] (S : Finset M) :
    HasNontrivialCoset S = ∃ (H : AddSubgroup M) (r : M), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ S := by rfl
@[simp] theorem hasNontrivialCoset_iff {M : Type*} [AddCommGroup M] (S : Finset M) :
    HasNontrivialCoset S ↔ ∃ (H : AddSubgroup M) (r : M), H ≠ ⊥ ∧ ∀ h ∈ H, r + h ∈ S := by rfl
theorem not_hasNontrivialCoset_empty {M : Type*} [AddCommGroup M] :
    ¬ HasNontrivialCoset (∅ : Finset M) := by
  rintro ⟨H, r, _, hr⟩; exact notMem_empty _ (hr 0 H.zero_mem)
theorem not_hasNontrivialCoset_singleton {M : Type*} [AddCommGroup M] (a : M) :
    ¬ HasNontrivialCoset ({a} : Finset M) := by
  rintro ⟨H, r, hH, hr⟩; have hr0 : r = a := by simpa using hr 0 H.zero_mem
  obtain ⟨h, hh, hne⟩ : ∃ h ∈ H, h ≠ 0 := by
    by_contra! hn; exact hH (le_bot_iff.mp fun x hx ↦ AddSubgroup.mem_bot.mpr (hn x hx))
  exact hne (add_left_cancel ((hr0 ▸ mem_singleton.mp (hr h hh)).trans (add_zero a).symm))
end Cosets

section BlueprintDomAndBundles
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Blueprint-pair embedding domain `p.iota ∪ p.zeta.biUnion P0.part`. -/
def pairDom (P0 : Finpartition (Finset.univ : Finset V)) (p : BlueprintPair G) : Finset V :=
  p.iota ∪ p.zeta.biUnion P0.part
theorem pairDom_def (P0 : Finpartition (Finset.univ : Finset V)) (p : BlueprintPair G) :
    pairDom P0 p = p.iota ∪ p.zeta.biUnion P0.part := by rfl
@[simp] theorem mem_pairDom (P0 : Finpartition (Finset.univ : Finset V)) (p : BlueprintPair G)
    (v : V) : v ∈ pairDom P0 p ↔ v ∈ p.iota ∨ ∃ u ∈ p.zeta, v ∈ P0.part u := by simp [pairDom_def]
theorem pairDom_subset_biUnion_vertices (P0 : Finpartition (Finset.univ : Finset V))
    (p : BlueprintPair G) : pairDom P0 p ⊆ p.vertices.biUnion P0.part := fun v hv ↦ by
  rcases (mem_pairDom P0 p v).mp hv with hvi | ⟨u, huz, hvu⟩
  · exact mem_biUnion.mpr ⟨v, p.iota_subset_vertices hvi, P0.mem_part (mem_univ v)⟩
  · exact mem_biUnion.mpr ⟨u, p.zeta_subset_vertices huz, hvu⟩
theorem disjoint_pairDom_of_ne {K₀ : Finset (BlueprintPair G)}
    {P0 : Finpartition (Finset.univ : Finset V)}
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v))
    {p q : BlueprintPair G} (hp : p ∈ K₀) (hq : q ∈ K₀) (hpq : p ≠ q) :
    Disjoint (pairDom P0 p) (pairDom P0 q) := Finset.disjoint_left.mpr fun w hwp hwq ↦ by
  obtain ⟨u, hu, hwu⟩ := mem_biUnion.mp (pairDom_subset_biUnion_vertices P0 p hwp)
  obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp (pairDom_subset_biUnion_vertices P0 q hwq)
  exact Finset.disjoint_left.mp (hP0_disj p hp q hq u hu v hv fun h ↦ Finset.disjoint_left.mp
    ((BlueprintPair.nonOverlapping_iff p q).mp (hK_pw hp hq hpq)) hu (h ▸ hv)) hwu hwv
theorem disjoint_biUnion_pairDom {K₀ A B : Finset (BlueprintPair G)}
    {P0 : Finpartition (Finset.univ : Finset V)}
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v))
    (hA : A ⊆ K₀) (hB : B ⊆ K₀) (hd : Disjoint A B) :
    Disjoint (A.biUnion (pairDom P0)) (B.biUnion (pairDom P0)) :=
  Finset.disjoint_left.mpr fun w hwA hwB ↦ by
    obtain ⟨p, hpA, hwp⟩ := mem_biUnion.mp hwA; obtain ⟨q, hqB, hwq⟩ := mem_biUnion.mp hwB
    exact Finset.disjoint_left.mp (disjoint_pairDom_of_ne hK_pw hP0_disj (hA hpA) (hB hqB)
      fun h ↦ Finset.disjoint_left.mp hd hpA (h ▸ hqB)) hwp hwq

variable [DecidableEq R₀] [AddCommGroup Γ₀] {Γ : AddSubgroup Γ₀} {H' : AddSubgroup Γ}
  [DecidableEq (Γ ⧸ H')] {R : Finset R₀} {c : SimpleGraph.TopEdgeLabeling R₀ (Γ ⧸ H')}
  {C : R₀ → Γ₀} {p : BlueprintPair G} {P0 : Finpartition (Finset.univ : Finset V)} {lam : ℕ}

theorem BlueprintRealization.card_P_le {κ : ℕ} (br : BlueprintRealization Γ H' R c C p P0 lam)
    (hP0 : ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) :
    ∀ r ∈ br.gadget.fixed, #(br.gadget.P r) ≤ κ - 1 := by
  classical
  obtain ⟨f, hf⟩ := br.family.maps_nonempty; intro r hr
  let g : V → R₀ := fun u ↦ if hu : u ∈ br.family.dom then
    (br.family.maps_exists_some_of_mem hf hu).choose else r
  have hg_eq : ∀ u ∈ p.zeta, f u = some (g u) := fun u hu ↦ by
    dsimp only [g]; rw [dite_eq_left (br.zeta_subset_dom hu)]
    exact (br.family.maps_exists_some_of_mem hf (br.zeta_subset_dom hu)).choose_spec.2
  have hg_inj : Set.InjOn g p.zeta := fun u hu v hv huv ↦ (br.fixed_const_inj hf hf hu hv).mp
    ((hg_eq u hu).trans (congrArg some huv |>.trans (hg_eq v hv).symm))
  have step {A : Finset V} {B : Finset R₀} (hA : A ⊆ p.zeta)
      (hmap : ∀ u ∈ A, ∀ x, f u = some x → x ∈ B) (hc : #A = #B) (hrB : r ∈ B) :
      #(br.gadget.P r) ≤ κ - 1 := by
    have himg : A.image g = B := eq_of_subset_of_card_le
      (image_subset_iff.mpr fun u hu ↦ hmap u hu _ (hg_eq u (hA hu)))
      (by rw [card_image_of_injOn (hg_inj.mono hA), hc])
    obtain ⟨u, hu, hgu⟩ := mem_image.mp (himg ▸ hrB)
    rw [br.bundle_card f hf u (hA hu) r (hgu ▸ hg_eq u (hA hu))]
    exact Nat.sub_le_sub_right (hP0 u (hA hu)) 1
  rw [Gadget.fixed_def, mem_union, mem_union] at hr; rcases hr with (hr1 | hr2) | hrM
  · exact step (p.zeta_eq_union ▸ subset_union_left.trans subset_union_left)
      (br.zeta₁Only_mem f hf) (p.card_zeta₁Only.trans br.gadget.card_D₁.symm) hr1
  · exact step (p.zeta_eq_union ▸ subset_union_right)
      (br.zeta₂Only_mem f hf) (p.card_zeta₂Only.trans br.gadget.card_D₂.symm) hr2
  · exact step p.commonFixed_subset_zeta (br.commonFixed_mem f hf)
      (p.card_commonFixed.trans br.gadget.card_M.symm) hrM

theorem BlueprintRealization.card_gadget_vertices_le {κ Δ : ℕ}
    (br : BlueprintRealization Γ H' R c C p P0 lam) (hκ : 1 ≤ κ)
    (hP0 : ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) (h1 : p.type₁ ≤ Δ) (h2 : p.type₂ ≤ Δ) :
    #br.gadget.vertices ≤ 2 * lam - 2 + 2 * Δ * κ := by
  have := br.gadget.card_vertices_le hκ (br.card_P_le hP0)
  have := Nat.mul_le_mul_right κ (by omega : p.type₁ + p.type₂ ≤ 2 * Δ); omega

theorem BlueprintRealization.bundle_color (br : BlueprintRealization Γ H' R c C p P0 lam)
    {u : V} (hu : u ∈ p.zeta) {f : V → Option R₀} (hf : f ∈ br.family.maps) {v : V}
    (hv : v ∈ P0.part u) : ∃ r₁ r₂ : R₀, f u = some r₁ ∧ f v = some r₂ ∧ C r₂ = C r₁ := by
  obtain ⟨r₁, _, hr₁⟩ := br.family.maps_exists_some_of_mem hf (br.zeta_subset_dom hu)
  by_cases heq : v = u
  · subst heq; exact ⟨r₁, r₁, hr₁, hr₁, rfl⟩
  · have hvs : v ∈ P0.part u \ {u} := mem_sdiff.mpr ⟨hv, notMem_singleton.mpr heq⟩
    obtain ⟨r₂, _, hr₂⟩ := br.family.maps_exists_some_of_mem hf
      (br.bundle_mem_dom_not_free hu hvs).1
    have hr₁_fixed : r₁ ∈ br.gadget.fixed := by
      rw [Gadget.fixed_def, mem_union, mem_union]
      rcases mem_union.mp (p.zeta_eq_union ▸ hu) with h | h2
      · exact (mem_union.mp h).elim (fun h1 ↦ Or.inl (Or.inl (br.zeta₁Only_mem f hf u h1 r₁ hr₁)))
          (fun hm ↦ Or.inr (br.commonFixed_mem f hf u hm r₁ hr₁))
      · exact Or.inl (Or.inr (br.zeta₂Only_mem f hf u h2 r₁ hr₁))
    exact ⟨r₁, r₂, hr₁, hr₂, br.gadget.P_color r₁ (Gadget.fixed_def br.gadget ▸ hr₁_fixed) r₂
      (br.bundle_mem f hf u hu v hvs r₁ r₂ hr₁ hr₂)⟩

omit [AddCommGroup Γ₀] in
private lemma bundle_color_oplus {F₁ F₂ : RealizationFamily G R₀} {hdom : Disjoint F₁.dom F₂.dom}
    {hpool : Disjoint F₁.pool F₂.pool} {U₁ U₂ : Finset (BlueprintPair G)}
    (hd₁ : F₁.dom = U₁.biUnion (pairDom P0)) (hd₂ : F₂.dom = U₂.biUnion (pairDom P0))
    (hc₁ : ∀ p ∈ U₁, ∀ u ∈ p.zeta, ∀ f ∈ F₁.maps, ∀ v ∈ P0.part u,
      ∃ r₁ r₂, f u = some r₁ ∧ f v = some r₂ ∧ C r₂ = C r₁)
    (hc₂ : ∀ p ∈ U₂, ∀ u ∈ p.zeta, ∀ f ∈ F₂.maps, ∀ v ∈ P0.part u,
      ∃ r₁ r₂, f u = some r₁ ∧ f v = some r₂ ∧ C r₂ = C r₁) :
    ∀ p ∈ U₁ ∪ U₂, ∀ u ∈ p.zeta, ∀ f ∈ (F₁.oplus F₂ hdom hpool).maps, ∀ v ∈ P0.part u,
      ∃ r₁ r₂, f u = some r₁ ∧ f v = some r₂ ∧ C r₂ = C r₁ := by
  intro p hp u hu f hf v hv
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := (RealizationFamily.mem_maps_oplus _ _ _ _ f).mp hf
  have hm {U : Finset (BlueprintPair G)} (hpU : p ∈ U) {w : V} (hw : w ∈ P0.part u) :
      w ∈ U.biUnion (pairDom P0) :=
    mem_biUnion.mpr ⟨p, hpU, (mem_pairDom P0 p w).mpr (Or.inr ⟨u, hu, hw⟩)⟩
  rcases mem_union.mp hp with hp1 | hp2
  · rw [mergeOpt_eq_left_of_isSome
        ((F₁.maps_dom f₁ hf₁ u).mpr (hd₁ ▸ hm hp1 (P0.mem_part (mem_univ u)))),
      mergeOpt_eq_left_of_isSome ((F₁.maps_dom f₁ hf₁ v).mpr (hd₁ ▸ hm hp1 hv))]
    exact hc₁ p hp1 u hu f₁ hf₁ v hv
  · rw [mergeOpt_eq_right_of_eq_none (F₁.maps_eq_none_of_notMem hf₁
        (Finset.disjoint_right.mp hdom (hd₂ ▸ hm hp2 (P0.mem_part (mem_univ u))))),
      mergeOpt_eq_right_of_eq_none (F₁.maps_eq_none_of_notMem hf₁
        (Finset.disjoint_right.mp hdom (hd₂ ▸ hm hp2 hv)))]
    exact hc₂ p hp2 u hu f₂ hf₂ v hv
end BlueprintDomAndBundles

/-! ### 3. `Realization-Finder` (`\label{Amain}`) -/

section RealizationFinder
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ}

/-- Shifted quotient edge coloring `c₁ / H'`. -/
noncomputable def finderColoring (wb : WellBehavedTuple c₀ Δ' κ) (H' : AddSubgroup wb.Γ) :
    SimpleGraph.TopEdgeLabeling R₀ (wb.Γ ⧸ H') :=
  (shiftedEdgeColoring wb).compRight (QuotientAddGroup.mk' H')
theorem finderColoring_def (wb : WellBehavedTuple c₀ Δ' κ) (H' : AddSubgroup wb.Γ) :
    finderColoring wb H' = (shiftedEdgeColoring wb).compRight (QuotientAddGroup.mk' H') := by rfl

/-- State maintained by `Realization-Finder` (`\label{Amain}`). -/
structure FinderState (wb : WellBehavedTuple c₀ Δ' κ)
    (P0 : Finpartition (Finset.univ : Finset V))
    (R_init : Finset R₀) (K_init : Finset (BlueprintPair G)) where
  /-- Remaining vertex pool `R`. -/ R : Finset R₀
  /-- Remaining blueprint pairs `K`. -/ K : Finset (BlueprintPair G)
  /-- Accumulated realization family `F`. -/ F : RealizationFamily G R₀
  /-- Blueprint pairs realized so far. -/ usedPairs : Finset (BlueprintPair G)
  /-- `R ⊆ R_init`. -/ R_sub : R ⊆ R_init
  /-- `F.pool ⊆ R_init \ R`. -/ pool_sub : F.pool ⊆ R_init \ R
  /-- `usedPairs ⊆ K_init`. -/ usedPairs_sub : usedPairs ⊆ K_init
  /-- `K = K_init \ usedPairs`. -/ K_eq : K = K_init \ usedPairs
  /-- `F.dom = usedPairs.biUnion (pairDom P0)`. -/ dom_eq : F.dom = usedPairs.biUnion (pairDom P0)
  /-- `F.free = usedPairs.biUnion BlueprintPair.iota`. -/
  free_eq : F.free = usedPairs.biUnion BlueprintPair.iota
  /-- Every fixed bundle `P0.part u` (`u ∈ p.zeta`, `p ∈ usedPairs`) is `wb.C`-monochromatic. -/
  bundle_color : ∀ p ∈ usedPairs, ∀ u ∈ p.zeta, ∀ f ∈ F.maps, ∀ v ∈ P0.part u,
    ∃ r₁ r₂ : R₀, f u = some r₁ ∧ f v = some r₂ ∧ wb.C r₂ = wb.C r₁

namespace FinderState
section InitAPI
variable (wb : WellBehavedTuple c₀ Δ' κ) (P0 : Finpartition (Finset.univ : Finset V))
  (R_init : Finset R₀) (K_init : Finset (BlueprintPair G))
/-- Initial state of `Realization-Finder`. -/
def init : FinderState wb P0 R_init K_init where
  R := R_init; K := K_init; F := RealizationFamily.empty G R₀; usedPairs := ∅
  R_sub := Subset.rfl; pool_sub := (by simp); usedPairs_sub := empty_subset _; K_eq := (by simp)
  dom_eq := (by simp); free_eq := (by simp); bundle_color := fun _ hp ↦ (notMem_empty _ hp).elim
@[simp] theorem init_R : (init wb P0 R_init K_init).R = R_init := by rfl
@[simp] theorem init_K : (init wb P0 R_init K_init).K = K_init := by rfl
@[simp] theorem init_F : (init wb P0 R_init K_init).F = RealizationFamily.empty G R₀ := by rfl
@[simp] theorem init_usedPairs : (init wb P0 R_init K_init).usedPairs = ∅ := by rfl
end InitAPI

section StepAPI
variable {wb : WellBehavedTuple c₀ Δ' κ} {P0 : Finpartition (Finset.univ : Finset V)}
  {R_init : Finset R₀} {K_init : Finset (BlueprintPair G)} (st : FinderState wb P0 R_init K_init)
  {H' : AddSubgroup wb.Γ} [DecidableEq (wb.Γ ⧸ H')] {lam : ℕ} (Δ : ℕ)
  (hK_pw : (K_init : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
  (hP0_disj : ∀ p ∈ K_init, ∀ q ∈ K_init, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v))
  (pair : BlueprintPair G) (hpair : pair ∈ st.K)
  (br : BlueprintRealization wb.Γ H' st.R (finderColoring wb H') wb.C pair P0 lam)

/-- One realization step of `Realization-Finder` (`zero_sum.tex:921-928`). -/
noncomputable def step : FinderState wb P0 R_init K_init :=
  let _ := Classical.decEq Γ₀
  let Rtmp := st.R \ br.gadget.vertices
  let R' := Rtmp.filter fun v ↦ 2 * Δ ^ 2 ≤ (Rtmp.filter fun w ↦ wb.C w = wb.C v).card
  let hpairK : pair ∈ K_init := sdiff_subset (st.K_eq ▸ hpair)
  let hpair_not : pair ∉ st.usedPairs := (mem_sdiff.mp (st.K_eq ▸ hpair)).2
  let hdom : Disjoint st.F.dom br.family.dom := by
    rw [st.dom_eq, br.dom_eq, ← pairDom_def P0 pair]
    exact Finset.disjoint_left.mpr fun w hw1 hw2 ↦ let ⟨q, hq, hwq⟩ := mem_biUnion.mp hw1
      Finset.disjoint_left.mp (disjoint_pairDom_of_ne hK_pw hP0_disj
        (st.usedPairs_sub hq) hpairK fun h ↦ hpair_not (h ▸ hq)) hwq hw2
  let hpool : Disjoint st.F.pool br.family.pool := Finset.disjoint_left.mpr fun r hr1 hr2 ↦
    (mem_sdiff.mp (st.pool_sub hr1)).2 (br.gadget.vertices_subset (br.pool_eq ▸ hr2))
  { R := R', K := st.K.erase pair, F := st.F.oplus br.family hdom hpool
    usedPairs := insert pair st.usedPairs
    R_sub := (filter_subset _ _).trans (sdiff_subset.trans st.R_sub)
    pool_sub := fun r hr ↦ by
      rw [RealizationFamily.pool_oplus] at hr; rcases mem_union.mp hr with hr1 | hr2
      · obtain ⟨hi, hn⟩ := mem_sdiff.mp (st.pool_sub hr1)
        exact mem_sdiff.mpr ⟨hi, fun h ↦ hn (sdiff_subset (filter_subset _ _ h))⟩
      · exact mem_sdiff.mpr ⟨st.R_sub (br.gadget.vertices_subset (br.pool_eq ▸ hr2)),
          fun h ↦ (mem_sdiff.mp (filter_subset _ _ h)).2 (br.pool_eq ▸ hr2)⟩
    usedPairs_sub := insert_subset_iff.mpr ⟨hpairK, st.usedPairs_sub⟩
    K_eq := by ext q; simp only [st.K_eq, mem_erase, mem_sdiff, mem_insert, not_or]; tauto
    dom_eq := by
      rw [RealizationFamily.dom_oplus, st.dom_eq, br.dom_eq, biUnion_insert, union_comm]; rfl
    free_eq := by
      rw [RealizationFamily.free_oplus, st.free_eq, br.free_eq, biUnion_insert, union_comm]
    bundle_color := by
      rw [insert_eq, union_comm]
      exact bundle_color_oplus st.dom_eq (by rw [br.dom_eq, singleton_biUnion, pairDom_def])
        st.bundle_color fun q hq u hu f hf v hv ↦ by
          obtain rfl := mem_singleton.mp hq; exact br.bundle_color hu hf hv }

theorem step_R_def [DecidableEq Γ₀] : (st.step Δ hK_pw hP0_disj pair hpair br).R =
    (st.R \ br.gadget.vertices).filter fun v ↦
      2 * Δ ^ 2 ≤ ((st.R \ br.gadget.vertices).filter fun w ↦ wb.C w = wb.C v).card := by
  ext v; simp only [step, mem_filter]
  exact and_congr_right fun _ ↦ iff_of_eq (by congr 2; ext w; simp)
@[simp] theorem step_K : (st.step Δ hK_pw hP0_disj pair hpair br).K = st.K.erase pair := by rfl
@[simp] theorem step_usedPairs :
    (st.step Δ hK_pw hP0_disj pair hpair br).usedPairs = insert pair st.usedPairs := by rfl
@[simp] theorem step_F_dom : (st.step Δ hK_pw hP0_disj pair hpair br).F.dom =
    st.F.dom ∪ br.family.dom := by dsimp only [step]; rw [RealizationFamily.dom_oplus]
@[simp] theorem step_F_free : (st.step Δ hK_pw hP0_disj pair hpair br).F.free =
    st.F.free ∪ br.family.free := by dsimp only [step]; rw [RealizationFamily.free_oplus]
@[simp] theorem step_F_pool : (st.step Δ hK_pw hP0_disj pair hpair br).F.pool =
    st.F.pool ∪ br.family.pool := by dsimp only [step]; rw [RealizationFamily.pool_oplus]
theorem card_step_usedPairs :
    (st.step Δ hK_pw hP0_disj pair hpair br).usedPairs.card = st.usedPairs.card + 1 := by
  rw [step_usedPairs, card_insert_of_notMem (mem_sdiff.mp (st.K_eq ▸ hpair)).2]
theorem step_evalSet_eq : ∃ cShift : wb.Γ ⧸ H',
    evalSet wb.Γ H' (finderColoring wb H') wb.C (st.step Δ hK_pw hP0_disj pair hpair br).F =
      evalSet wb.Γ H' (finderColoring wb H') wb.C st.F +
        evalSet wb.Γ H' (finderColoring wb H') wb.C br.family + {cShift} :=
  evalSet_oplus wb.Γ H' (finderColoring wb H') wb.C st.F br.family _ _
end StepAPI
end FinderState

/-- Inductive trace of `Realization-Finder` (`\label{Amain}`) from `FinderState.init`. -/
inductive FinderRun (wb : WellBehavedTuple c₀ Δ' κ) (P0 : Finpartition (Finset.univ : Finset V))
    (H' : AddSubgroup wb.Γ) [DecidableEq (wb.Γ ⧸ H')] (R_init : Finset R₀)
    (K_init : Finset (BlueprintPair G)) (lam Δ : ℕ)
    (hK_pw : (K_init : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K_init, ∀ q ∈ K_init, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) : FinderState wb P0 R_init K_init → Type _ where
  | init {st} (h_init : st = FinderState.init wb P0 R_init K_init) :
      FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st
  | step {st st'} (prev : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st)
      (hno : ¬ HasNontrivialCoset (evalSet wb.Γ H' (finderColoring wb H') wb.C st.F))
      (pair : BlueprintPair G) (hpair : pair ∈ st.K)
      (br : BlueprintRealization wb.Γ H' st.R (finderColoring wb H') wb.C pair P0 lam)
      (h_eq : st' = st.step Δ hK_pw hP0_disj pair hpair br) :
      FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st'

/-- Terminal output of `Realization-Finder` (`\label{Amain}`). -/
structure FinderResult (wb : WellBehavedTuple c₀ Δ' κ)
    (P0 : Finpartition (Finset.univ : Finset V)) (H' : AddSubgroup wb.Γ)
    [DecidableEq (wb.Γ ⧸ H')] (R_init : Finset R₀) (K_init : Finset (BlueprintPair G))
    (lam Δ : ℕ) (hK_pw : (K_init : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K_init, ∀ q ∈ K_init, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) where
  /-- Terminal finder state. -/ state : FinderState wb P0 R_init K_init
  /-- Trace witnessing how `state` was reached. -/
  run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj state
  /-- Nontrivial subgroup `H ≤ wb.Γ ⧸ H'`. -/ H : AddSubgroup (wb.Γ ⧸ H')
  /-- Coset representative `r ∈ wb.Γ ⧸ H'`. -/ r : wb.Γ ⧸ H'
  /-- `H` is nontrivial. -/ H_ne_bot : H ≠ ⊥
  /-- `evalSet` contains `r + H`. -/
  coset_mem : ∀ h ∈ H, r + h ∈ evalSet wb.Γ H' (finderColoring wb H') wb.C state.F

section FinderRunBounds
variable {wb : WellBehavedTuple c₀ Δ' κ} {P0 : Finpartition (Finset.univ : Finset V)}
  {H' : AddSubgroup wb.Γ} [DecidableEq (wb.Γ ⧸ H')] {R_init : Finset R₀}
  {K_init : Finset (BlueprintPair G)} {lam Δ : ℕ}
  {hK_pw : (K_init : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
  {hP0_disj : ∀ p ∈ K_init, ∀ q ∈ K_init, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v)}

theorem FinderRun.eq_init_of_not_usedPairs_nonempty {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st)
    (hne : ¬ st.usedPairs.Nonempty) : st = FinderState.init wb P0 R_init K_init := by
  cases run with
  | init h => exact h
  | step _ _ pair hpair br h =>
    rw [h, FinderState.step_usedPairs _ Δ hK_pw hP0_disj pair hpair br] at hne
    exact absurd ⟨pair, mem_insert_self _ _⟩ hne

theorem FinderRun.card_usedPairs_le_evalSet {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st) (hlam : 1 ≤ lam)
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ H' (finderColoring wb H') wb.C st.F)) :
    st.usedPairs.card * (lam - 1) + (if st.usedPairs.Nonempty then 1 else 0) ≤
      (evalSet wb.Γ H' (finderColoring wb H') wb.C st.F).card := by
  induction run with
  | init h => subst h; simp
  | @step st st' prev hno_prev pair hpair br h_eq ih =>
    subst h_eq; rw [FinderState.card_step_usedPairs,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨pair, mem_insert_self _ _⟩ h]
    have hbr := card_evalSet_ge_of_blueprintRealization br
    obtain ⟨cShift, hcEq⟩ := FinderState.step_evalSet_eq st Δ hK_pw hP0_disj pair hpair br
    by_cases hne : st.usedPairs.Nonempty
    · have ih' := ih hno_prev; rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h] at ih'
      have hk := kneser_step_add_singleton_le
        (evalSet_nonempty wb.Γ H' (finderColoring wb H') wb.C st.F)
        (evalSet_nonempty wb.Γ H' (finderColoring wb H') wb.C br.family) cShift (hcEq ▸ hno)
      rw [← hcEq] at hk
      have : (st.usedPairs.card + 1) * (lam - 1) + 1 =
        st.usedPairs.card * (lam - 1) + 1 + (lam - 1) := by ring
      omega
    · have hst := prev.eq_init_of_not_usedPairs_nonempty hne
      have hev0 : evalSet wb.Γ H' (finderColoring wb H') wb.C st.F = {0} := by
        rw [hst, FinderState.init_F, evalSet_empty]
      have hcard0 : st.usedPairs.card = 0 := by rw [hst, FinderState.init_usedPairs, card_empty]
      rw [hcEq, hev0, singleton_add, card_add_singleton, card_vadd_finset, hcard0]; omega

theorem FinderRun.card_usedPairs_lt_of_nontrivial {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st) (hlam : 1 ≤ lam)
    (hm : 1 < Nat.card (wb.Γ ⧸ H'))
    (hno : ¬ HasNontrivialCoset (evalSet wb.Γ H' (finderColoring wb H') wb.C st.F)) :
    st.usedPairs.card * (lam - 1) + (if st.usedPairs.Nonempty then 1 else 0) <
      Nat.card (wb.Γ ⧸ H') := by
  have _ : Nontrivial (wb.Γ ⧸ H') := Finite.one_lt_card_iff_nontrivial.mp hm
  exact (run.card_usedPairs_le_evalSet hlam hno).trans_lt (card_lt_natCard_of_no_coset _ hno)

theorem FinderResult.usedPairs_nonempty
    (res : FinderResult wb P0 H' R_init K_init lam Δ hK_pw hP0_disj) :
    res.state.usedPairs.Nonempty := by
  cases hrun : res.run with
  | init h =>
    have hcos : HasNontrivialCoset ({0} : Finset (wb.Γ ⧸ H')) :=
      ⟨res.H, res.r, res.H_ne_bot, by
        simpa [h, FinderState.init_F, evalSet_empty] using res.coset_mem⟩
    exact absurd hcos (not_hasNontrivialCoset_singleton (0 : wb.Γ ⧸ H'))
  | step _ _ pair _ _ h => rw [h, FinderState.step_usedPairs]; exact ⟨pair, mem_insert_self _ _⟩

theorem FinderResult.card_usedPairs_bound
    (res : FinderResult wb P0 H' R_init K_init lam Δ hK_pw hP0_disj) (hlam : 1 ≤ lam) :
    (res.state.usedPairs.card - 1) * (lam - 1) + 1 ≤
      Nat.card (wb.Γ ⧸ H') - Nat.card (wb.Γ ⧸ liftSubgroup H' res.H) := by
  cases hrun : res.run with
  | init h =>
    have hcos : HasNontrivialCoset ({0} : Finset (wb.Γ ⧸ H')) :=
      ⟨res.H, res.r, res.H_ne_bot, by
        simpa [h, FinderState.init_F, evalSet_empty] using res.coset_mem⟩
    exact absurd hcos (not_hasNontrivialCoset_singleton (0 : wb.Γ ⧸ H'))
  | @step st _ prev hno_prev pair hpair br h_eq =>
    rw [h_eq, FinderState.card_step_usedPairs, Nat.add_sub_cancel]
    by_cases hne : st.usedPairs.Nonempty
    · have ih := prev.card_usedPairs_le_evalSet hlam hno_prev
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h] at ih
      have := (card_le_natCard_sub_natCard_quotient_of_no_coset res.H _
        fun ⟨r, hr⟩ ↦ hno_prev ⟨res.H, r, res.H_ne_bot, hr⟩).2
      rw [natCard_quotient_liftSubgroup_eq H' res.H]; omega
    · rw [prev.eq_init_of_not_usedPairs_nonempty hne, FinderState.init_usedPairs, card_empty]
      have := two_mul_natCard_quotient_liftSubgroup_le H' res.H_ne_bot
      have : 0 < Nat.card (wb.Γ ⧸ liftSubgroup H' res.H) := Nat.card_pos; omega

theorem FinderResult.card_usedPairs_le_of_two
    (res : FinderResult wb P0 H' R_init K_init 2 Δ hK_pw hP0_disj) :
    res.state.usedPairs.card ≤
      Nat.card (wb.Γ ⧸ H') - Nat.card (wb.Γ ⧸ liftSubgroup H' res.H) := by
  have := res.card_usedPairs_bound (by omega); have := card_pos.mpr res.usedPairs_nonempty; omega

theorem FinderRun.hasLargeColorClasses_of_init [DecidableEq Γ₀]
    {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st)
    (hinit : HasLargeColorClasses wb.C Δ R_init) : HasLargeColorClasses wb.C Δ st.R := by
  cases run with
  | init h => rwa [h, FinderState.init_R]
  | step _ _ _ _ _ h =>
    rw [h, FinderState.step_R_def]; exact hasLargeColorClasses_filter_step wb.C Δ _ _

theorem FinderRun.hasLargeColorClasses_of_nonempty [DecidableEq Γ₀]
    {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st)
    (hne : st.usedPairs.Nonempty) : HasLargeColorClasses wb.C Δ st.R := by
  cases run with
  | init h => exfalso; rw [h, FinderState.init_usedPairs] at hne; exact not_nonempty_empty hne
  | step _ _ _ _ _ h =>
    rw [h, FinderState.step_R_def]; exact hasLargeColorClasses_filter_step wb.C Δ _ _

private lemma finderRun_card_R_sub_le {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st) (M : ℕ)
    (hstep : ∀ {st₀} (_ : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st₀)
      (pair : BlueprintPair G) (hpair : pair ∈ st₀.K)
      (br : BlueprintRealization wb.Γ H' st₀.R (finderColoring wb H') wb.C pair P0 lam),
      st₀.R.card - (st₀.step Δ hK_pw hP0_disj pair hpair br).R.card ≤ M) :
    R_init.card - st.R.card ≤ st.usedPairs.card * M := by
  classical
  induction run with
  | init h => subst h; simp
  | @step st₀ st' prev _ pair hpair br h_eq ih =>
    have hRsub : st'.R.card ≤ st₀.R.card := by
      rw [h_eq, FinderState.step_R_def]; exact card_le_card ((filter_subset _ _).trans sdiff_subset)
    subst h_eq; have := hstep prev pair hpair br; have := card_le_card st₀.R_sub
    rw [FinderState.card_step_usedPairs, Nat.add_mul, one_mul]; omega

theorem FinderRun.card_R_sub_le_of_hasLargeColorClasses [DecidableEq Γ₀]
    {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st)
    (hinit : HasLargeColorClasses wb.C Δ R_init) (hκ : 1 ≤ κ)
    (hdeg : ∀ p ∈ K_init, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K_init, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) :
    R_init.card - st.R.card ≤ st.usedPairs.card *
        ((2 * lam - 2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1) * (2 * lam - 2 + 2 * Δ)) :=
  finderRun_card_R_sub_le run _ fun {st₀} prev pair hpair br ↦ by
    have hst := card_sdiff_filter_step_le wb.C Δ (prev.hasLargeColorClasses_of_init hinit)
      br.gadget.vertices_subset
    rw [← FinderState.step_R_def st₀ Δ hK_pw hP0_disj pair hpair br] at hst
    have hpK : pair ∈ K_init := sdiff_subset (st₀.K_eq ▸ hpair)
    have hgv := br.card_gadget_vertices_le hκ (hP0_κ pair hpK) (hdeg pair hpK).1 (hdeg pair hpK).2
    have hgc : #(br.gadget.vertices.image wb.C) ≤ 2 * lam - 2 + 2 * Δ := by
      have := br.gadget.card_image_C_vertices_le; have := (hdeg pair hpK).1
      have := (hdeg pair hpK).2; omega
    have := Nat.mul_le_mul_left (2 * Δ ^ 2 - 1) hgc; omega

theorem FinderRun.card_R_sub_le_of_color_zero {st : FinderState wb P0 R_init K_init}
    (run : FinderRun wb P0 H' R_init K_init lam Δ hK_pw hP0_disj st)
    (h0 : ∀ x ∈ R_init, wb.C x = 0) (hκ : 1 ≤ κ)
    (hdeg : ∀ p ∈ K_init, p.type₁ ≤ Δ ∧ p.type₂ ≤ Δ)
    (hP0_κ : ∀ p ∈ K_init, ∀ u ∈ p.zeta, #(P0.part u) ≤ κ) :
    R_init.card - st.R.card ≤
      st.usedPairs.card * ((2 * lam - 2 + 2 * Δ * κ) + (2 * Δ ^ 2 - 1)) :=
  finderRun_card_R_sub_le run _ fun {st₀} _ pair hpair br ↦ by
    classical
    have hst := card_sdiff_filter_step_le_of_const wb.C Δ
      (fun x hx ↦ h0 x (st₀.R_sub hx)) br.gadget.vertices_subset
    rw [← FinderState.step_R_def st₀ Δ hK_pw hP0_disj pair hpair br] at hst
    have hpK : pair ∈ K_init := sdiff_subset (st₀.K_eq ▸ hpair)
    have hgv := br.card_gadget_vertices_le hκ (hP0_κ pair hpK) (hdeg pair hpK).1 (hdeg pair hpK).2
    omega
end FinderRunBounds
end RealizationFinder

/-! ### 4. `Embedding-Algorithm` (`\label{sub1}`) and Phase Transition Invariants -/

section EmbeddingAlgorithm
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ}

/-- Outer loop state of `Embedding-Algorithm` (`\label{sub1}`). -/
structure AlgoPhaseState (wb : WellBehavedTuple c₀ Δ' κ)
    (P0 : Finpartition (Finset.univ : Finset V)) (K₀ : Finset (BlueprintPair G)) (Δ : ℕ) where
  /-- Current subgroup `H' ≤ wb.Γ`. -/ H' : AddSubgroup wb.Γ
  /-- Remaining vertex pool `R`. -/ R : Finset R₀
  /-- Remaining blueprint pairs `K`. -/ K : Finset (BlueprintPair G)
  /-- Accumulated realization family `F`. -/ F : RealizationFamily G R₀
  /-- All blueprint pairs realized so far. -/ usedPairs : Finset (BlueprintPair G)
  /-- Whether the pool is still inside `phase1Pool wb`. -/ inPhase1 : Bool
  /-- Vertices of `phase1Pool wb` consumed in Phase 1. -/ phase1U : Finset R₀
  /-- `R ⊆ wb.R`. -/ R_sub_wb : R ⊆ wb.R
  /-- While in Phase 1, `R ⊆ phase1Pool wb`. -/ R_sub_phase1 : inPhase1 = true → R ⊆ phase1Pool wb
  /-- `F.pool ⊆ wb.R \ R`. -/ pool_sub : F.pool ⊆ wb.R \ R
  /-- While in Phase 1, `F.pool ⊆ phase1Pool wb \ R`. -/
  pool_sub_phase1 : inPhase1 = true → F.pool ⊆ phase1Pool wb \ R
  /-- `phase1U ⊆ phase1Pool wb`. -/ phase1U_sub_phase1 : phase1U ⊆ phase1Pool wb
  /-- While in Phase 1, `phase1U = phase1Pool wb \ R`. -/
  phase1U_eq : inPhase1 = true → phase1U = phase1Pool wb \ R
  /-- In Phase 2, `R` is disjoint from `phase1U`. -/
  disj_phase1U : inPhase1 = false → Disjoint R phase1U
  /-- `usedPairs ⊆ K₀`. -/ usedPairs_sub : usedPairs ⊆ K₀
  /-- `K = K₀ \ usedPairs`. -/ K_eq : K = K₀ \ usedPairs
  /-- `F.dom = usedPairs.biUnion (pairDom P0)`. -/ dom_eq : F.dom = usedPairs.biUnion (pairDom P0)
  /-- `F.free = usedPairs.biUnion BlueprintPair.iota`. -/
  free_eq : F.free = usedPairs.biUnion BlueprintPair.iota
  /-- Every fixed bundle `P0.part u` (`u ∈ p.zeta`, `p ∈ usedPairs`) is `wb.C`-monochromatic. -/
  bundle_color : ∀ p ∈ usedPairs, ∀ u ∈ p.zeta, ∀ f ∈ F.maps, ∀ v ∈ P0.part u,
    ∃ r₁ r₂ : R₀, f u = some r₁ ∧ f v = some r₂ ∧ wb.C r₂ = wb.C r₁
  /-- Inductive coset invariant (`\label{embG}` claim): `r + H' ⊆ evalMapSub ... F`. -/
  coset_witness : ∃ r : wb.Γ, ∀ h ∈ H', ∃ f ∈ F.maps,
    evalMapSub wb.Γ (shiftedEdgeColoring wb) wb.C F f = r + h

namespace AlgoPhaseState
section Helpers
variable {wb : WellBehavedTuple c₀ Δ' κ} {P0 : Finpartition (Finset.univ : Finset V)}
  {K₀ : Finset (BlueprintPair G)} {Δ : ℕ} (st : AlgoPhaseState wb P0 K₀ Δ)
/-- True iff the current iteration transitions from Phase 1 to Phase 2. -/
noncomputable def needReset : Bool :=
  st.inPhase1 && decide (alpha Δ * Nat.card (wb.Γ ⧸ st.H') < Nat.card Γ₀)
theorem needReset_def : st.needReset =
    (st.inPhase1 && decide (alpha Δ * Nat.card (wb.Γ ⧸ st.H') < Nat.card Γ₀)) := by rfl
@[simp] theorem needReset_eq_true_iff : st.needReset = true ↔
    st.inPhase1 = true ∧ alpha Δ * Nat.card (wb.Γ ⧸ st.H') < Nat.card Γ₀ := by simp [needReset_def]
@[simp] theorem needReset_eq_false_iff : st.needReset = false ↔
    st.inPhase1 = false ∨ Nat.card Γ₀ ≤ alpha Δ * Nat.card (wb.Γ ⧸ st.H') := by
  cases h : st.inPhase1 <;> simp [needReset_def, h, not_lt]
/-- Effective Phase 1 flag after checking whether `needReset` fires. -/
noncomputable def inPhase1Eff : Bool := st.inPhase1 && !st.needReset
theorem inPhase1Eff_def : st.inPhase1Eff = (st.inPhase1 && !st.needReset) := by rfl
@[simp] theorem inPhase1Eff_eq_true_iff : st.inPhase1Eff = true ↔
    st.inPhase1 = true ∧ Nat.card Γ₀ ≤ alpha Δ * Nat.card (wb.Γ ⧸ st.H') := by
  simp [inPhase1Eff_def, needReset_eq_false_iff]; cases st.inPhase1 <;> simp
@[simp] theorem inPhase1Eff_eq_false_iff : st.inPhase1Eff = false ↔
    st.inPhase1 = false ∨ alpha Δ * Nat.card (wb.Γ ⧸ st.H') < Nat.card Γ₀ := by
  simp [inPhase1Eff_def]; cases st.inPhase1 <;> simp
/-- Multiplicity parameter `λ` (`beta Δ` in Phase 1, `2` in Phase 2). -/
noncomputable def effLam : ℕ := if st.inPhase1Eff then beta Δ else 2
theorem effLam_def : st.effLam = if st.inPhase1Eff then beta Δ else 2 := by rfl
theorem effLam_of_inPhase1Eff (h : st.inPhase1Eff = true) : st.effLam = beta Δ := by
  simp [effLam_def, h]
theorem effLam_of_not_inPhase1Eff (h : st.inPhase1Eff = false) : st.effLam = 2 := by
  simp [effLam_def, h]
theorem one_le_effLam (hΔ : 1 ≤ Δ) : 1 ≤ st.effLam := by
  rw [effLam_def]; split_ifs; exacts [beta_pos hΔ, by omega]
/-- Effective pool passed to `Realization-Finder` after any Phase 1 to Phase 2 reset. -/
noncomputable def effPool : Finset R₀ :=
  if st.needReset then phase2PoolAfter wb Δ st.phase1U else st.R
theorem effPool_def :
    st.effPool = if st.needReset then phase2PoolAfter wb Δ st.phase1U else st.R := by rfl
theorem effPool_of_needReset (h : st.needReset = true) :
    st.effPool = phase2PoolAfter wb Δ st.phase1U := by
  rw [effPool_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
theorem effPool_of_not_needReset (h : st.needReset = false) : st.effPool = st.R := by
  rw [effPool_def, ite_eq_right_iff.mpr fun hn ↦ absurd (h ▸ hn) (by decide)]
theorem effPool_subset_wb_R : st.effPool ⊆ wb.R := by
  rw [effPool_def]; split_ifs; exacts [phase2PoolAfter_subset_R wb Δ st.phase1U, st.R_sub_wb]
theorem effPool_subset_phase1_of_inPhase1Eff (h : st.inPhase1Eff = true) :
    st.effPool ⊆ phase1Pool wb := by
  obtain ⟨h1, h2⟩ := (inPhase1Eff_eq_true_iff st).mp h
  rw [st.effPool_of_not_needReset ((needReset_eq_false_iff st).mpr (Or.inr h2))]
  exact st.R_sub_phase1 h1
theorem disjoint_pool_effPool : Disjoint st.F.pool st.effPool := by
  rw [effPool_def]; split_ifs with hnr
  · have h1 := ((needReset_eq_true_iff st).mp hnr).1
    exact (disjoint_phase2PoolAfter wb Δ st.phase1U).symm.mono_left
      ((st.phase1U_eq h1).symm ▸ st.pool_sub_phase1 h1)
  · exact disjoint_sdiff_self_left.mono_left st.pool_sub
theorem disjoint_effPool_phase1U_of_not_inPhase1Eff (h : st.inPhase1Eff = false) :
    Disjoint st.effPool st.phase1U := by
  rw [effPool_def]; split_ifs with hnr
  · exact disjoint_phase2PoolAfter wb Δ st.phase1U
  · have hnr0 : st.needReset = false := Bool.eq_false_iff.mpr hnr
    rw [inPhase1Eff_def, hnr0] at h; exact st.disj_phase1U (by simpa using h)
theorem K_pairwise (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping) :
    (st.K : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping :=
  hK_pw.mono (st.K_eq ▸ sdiff_subset)
theorem K_P0_disjoint
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) : ∀ p ∈ st.K, ∀ q ∈ st.K, ∀ u ∈ p.vertices,
    ∀ v ∈ q.vertices, u ≠ v → Disjoint (P0.part u) (P0.part v) := fun p hp q hq ↦
  hP0_disj p (sdiff_subset (st.K_eq ▸ hp)) q (sdiff_subset (st.K_eq ▸ hq))
end Helpers

section InitAPI
variable (wb : WellBehavedTuple c₀ Δ' κ) (P0 : Finpartition (Finset.univ : Finset V))
  (K₀ : Finset (BlueprintPair G)) (Δ : ℕ)
/-- Initial Phase 0 state of `Embedding-Algorithm`. -/
noncomputable def init : AlgoPhaseState wb P0 K₀ Δ :=
  let b := decide (Nat.card Γ₀ ≤ alpha Δ * Nat.card wb.Γ)
  { H' := ⊥, R := if b then phase1Pool wb else phase2Pool wb Δ, K := K₀
    F := RealizationFamily.empty G R₀, usedPairs := ∅, inPhase1 := b, phase1U := ∅
    R_sub_wb := by split_ifs; exacts [phase1Pool_subset_R wb, phase2Pool_subset_R wb Δ]
    R_sub_phase1 := fun hb ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    pool_sub := (by simp), pool_sub_phase1 := fun _ ↦ (by simp)
    phase1U_sub_phase1 := empty_subset _
    phase1U_eq := fun hb ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, sdiff_self, bot_eq_empty]
    disj_phase1U := fun _ ↦ disjoint_empty_right _, usedPairs_sub := empty_subset _
    K_eq := (by simp), dom_eq := (by simp), free_eq := (by simp)
    bundle_color := fun _ hp ↦ (notMem_empty _ hp).elim
    coset_witness := ⟨0, fun h hh ↦ ⟨fun _ ↦ none, by simp, by
      rw [AddSubgroup.mem_bot.mp hh, add_zero, evalMapSub_def]; simp⟩⟩ }
@[simp] theorem init_H' : (init wb P0 K₀ Δ).H' = ⊥ := by rfl
@[simp] theorem init_R : (init wb P0 K₀ Δ).R =
    if decide (Nat.card Γ₀ ≤ alpha Δ * Nat.card wb.Γ) then phase1Pool wb else phase2Pool wb Δ :=
  by rfl
@[simp] theorem init_K : (init wb P0 K₀ Δ).K = K₀ := by rfl
@[simp] theorem init_F : (init wb P0 K₀ Δ).F = RealizationFamily.empty G R₀ := by rfl
@[simp] theorem init_usedPairs : (init wb P0 K₀ Δ).usedPairs = ∅ := by rfl
@[simp] theorem init_inPhase1 :
    (init wb P0 K₀ Δ).inPhase1 = decide (Nat.card Γ₀ ≤ alpha Δ * Nat.card wb.Γ) := by rfl
@[simp] theorem init_phase1U : (init wb P0 K₀ Δ).phase1U = ∅ := by rfl
end InitAPI

section StepAPI
variable {wb : WellBehavedTuple c₀ Δ' κ} {P0 : Finpartition (Finset.univ : Finset V)}
  {K₀ : Finset (BlueprintPair G)} {Δ : ℕ} (st : AlgoPhaseState wb P0 K₀ Δ)
  [DecidableEq (wb.Γ ⧸ st.H')]
  (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
  (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v))
  (res : FinderResult wb P0 st.H' st.effPool st.K st.effLam Δ
    (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj))

/-- One outer iteration of `Embedding-Algorithm` (`zero_sum.tex:885-895`). -/
noncomputable def step : AlgoPhaseState wb P0 K₀ Δ :=
  let _ := Classical.decEq wb.Γ
  let hres_sub := res.state.usedPairs_sub
  let hdom : Disjoint st.F.dom res.state.F.dom := by
    rw [st.dom_eq, res.state.dom_eq]
    exact disjoint_biUnion_pairDom hK_pw hP0_disj st.usedPairs_sub
      (hres_sub.trans (st.K_eq ▸ sdiff_subset)) (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (mem_sdiff.mp (st.K_eq ▸ hres_sub h2)).2 h1)
  let hpool : Disjoint st.F.pool res.state.F.pool :=
    st.disjoint_pool_effPool.mono_right (sdiff_subset.trans' res.state.pool_sub)
  { H' := liftSubgroup st.H' res.H, R := res.state.R, K := res.state.K
    F := st.F.oplus res.state.F hdom hpool, usedPairs := st.usedPairs ∪ res.state.usedPairs
    inPhase1 := st.inPhase1Eff
    phase1U := if st.inPhase1Eff then phase1Pool wb \ res.state.R else st.phase1U
    R_sub_wb := res.state.R_sub.trans st.effPool_subset_wb_R
    R_sub_phase1 := fun h1 ↦ res.state.R_sub.trans (st.effPool_subset_phase1_of_inPhase1Eff h1)
    pool_sub := fun r hr ↦ by
      rw [RealizationFamily.pool_oplus] at hr; rcases mem_union.mp hr with hr1 | hr2
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (st.pool_sub hr1)).1, fun hrR ↦
          Finset.disjoint_left.mp st.disjoint_pool_effPool hr1 (res.state.R_sub hrR)⟩
      · exact mem_sdiff.mpr ⟨st.effPool_subset_wb_R (mem_sdiff.mp (res.state.pool_sub hr2)).1,
          (mem_sdiff.mp (res.state.pool_sub hr2)).2⟩
    pool_sub_phase1 := fun h1 r hr ↦ by
      obtain ⟨h1_old, hle⟩ := (inPhase1Eff_eq_true_iff st).mp h1
      have heff := st.effPool_of_not_needReset ((needReset_eq_false_iff st).mpr (Or.inr hle))
      rw [RealizationFamily.pool_oplus] at hr; rcases mem_union.mp hr with hr1 | hr2
      · obtain ⟨hp1, hnR⟩ := mem_sdiff.mp (st.pool_sub_phase1 h1_old hr1)
        exact mem_sdiff.mpr ⟨hp1, fun hrR ↦ hnR (heff ▸ res.state.R_sub hrR)⟩
      · exact mem_sdiff.mpr ⟨st.effPool_subset_phase1_of_inPhase1Eff h1
          (mem_sdiff.mp (res.state.pool_sub hr2)).1, (mem_sdiff.mp (res.state.pool_sub hr2)).2⟩
    phase1U_sub_phase1 := by split_ifs; exacts [sdiff_subset, st.phase1U_sub_phase1]
    phase1U_eq := fun h1 ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    disj_phase1U := fun h0 ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (h0 ▸ h) (by decide)]
      exact (st.disjoint_effPool_phase1U_of_not_inPhase1Eff h0).mono_left res.state.R_sub
    usedPairs_sub := union_subset st.usedPairs_sub (hres_sub.trans (st.K_eq ▸ sdiff_subset))
    K_eq := by ext p; simp only [res.state.K_eq, st.K_eq, mem_sdiff, mem_union]; tauto
    dom_eq := by rw [RealizationFamily.dom_oplus, st.dom_eq, res.state.dom_eq, ← union_biUnion]
    free_eq := by rw [RealizationFamily.free_oplus, st.free_eq, res.state.free_eq, ← union_biUnion]
    bundle_color := bundle_color_oplus st.dom_eq res.state.dom_eq st.bundle_color
      res.state.bundle_color
    coset_witness := by
      obtain ⟨r₀, hr₀⟩ := st.coset_witness
      obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk'_surjective st.H' res.r
      have hB : ∀ q ∈ res.H, ∃ b ∈ evalSetSub wb.Γ (shiftedEdgeColoring wb) wb.C res.state.F,
          QuotientAddGroup.mk' st.H' b = QuotientAddGroup.mk' st.H' r₁ + q := fun q hq ↦ by
        have hm := res.coset_mem q hq
        rw [finderColoring_def, ← evalSet_compRight wb.Γ st.H', mem_image] at hm
        obtain ⟨b, hbB, hbeq⟩ := hm; exact ⟨b, hbB, hbeq.trans (hr₁ ▸ rfl)⟩
      have hAB := coset_add_liftSubgroup_subset
        (fun h hh ↦ (mem_evalSetSub _ _ _ _ _).mpr (hr₀ h hh)) hB
      obtain ⟨cShift, hcEq⟩ := evalSetSub_oplus wb.Γ (shiftedEdgeColoring wb) wb.C st.F
        res.state.F hdom hpool
      refine ⟨(r₀ + r₁) + cShift, fun x hx ↦ (mem_evalSetSub _ _ _ _ _).mp ?_⟩
      rw [show ((r₀ + r₁) + cShift) + x = ((r₀ + r₁) + x) + cShift by abel, hcEq]
      exact mem_add.mpr ⟨(r₀ + r₁) + x, hAB x hx, cShift, mem_singleton_self _, rfl⟩ }
@[simp] theorem step_H' : (st.step hK_pw hP0_disj res).H' = liftSubgroup st.H' res.H := by rfl
@[simp] theorem step_R : (st.step hK_pw hP0_disj res).R = res.state.R := by rfl
@[simp] theorem step_K : (st.step hK_pw hP0_disj res).K = res.state.K := by rfl
@[simp] theorem step_usedPairs :
    (st.step hK_pw hP0_disj res).usedPairs = st.usedPairs ∪ res.state.usedPairs := by rfl
@[simp] theorem step_inPhase1 : (st.step hK_pw hP0_disj res).inPhase1 = st.inPhase1Eff := by rfl
@[simp] theorem step_phase1U : (st.step hK_pw hP0_disj res).phase1U =
    if st.inPhase1Eff then phase1Pool wb \ res.state.R else st.phase1U := by rfl
@[simp] theorem step_F_dom : (st.step hK_pw hP0_disj res).F.dom =
    st.F.dom ∪ res.state.F.dom := by dsimp only [step]; rw [RealizationFamily.dom_oplus]
@[simp] theorem step_F_free : (st.step hK_pw hP0_disj res).F.free =
    st.F.free ∪ res.state.F.free := by dsimp only [step]; rw [RealizationFamily.free_oplus]
@[simp] theorem step_F_pool : (st.step hK_pw hP0_disj res).F.pool =
    st.F.pool ∪ res.state.F.pool := by dsimp only [step]; rw [RealizationFamily.pool_oplus]
theorem card_step_usedPairs : (st.step hK_pw hP0_disj res).usedPairs.card =
    st.usedPairs.card + res.state.usedPairs.card := by
  rw [step_usedPairs]; exact card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦
    (mem_sdiff.mp (st.K_eq ▸ res.state.usedPairs_sub h2)).2 h1)
end StepAPI
end AlgoPhaseState

/-- Inductive trace of the outer loop of `Embedding-Algorithm` (`\label{sub1}`). -/
inductive AlgoRun (wb : WellBehavedTuple c₀ Δ' κ) (P0 : Finpartition (Finset.univ : Finset V))
    (K₀ : Finset (BlueprintPair G)) (Δ : ℕ)
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) : AlgoPhaseState wb P0 K₀ Δ → Type _ where
  | init {st} (h_init : st = AlgoPhaseState.init wb P0 K₀ Δ) : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st
  | step {st st'} (prev : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
      (hm : 1 < Nat.card (wb.Γ ⧸ st.H')) [DecidableEq (wb.Γ ⧸ st.H')]
      (res : FinderResult wb P0 st.H' st.effPool st.K st.effLam Δ
        (st.K_pairwise hK_pw) (st.K_P0_disjoint hP0_disj))
      (h_eq : st' = st.step hK_pw hP0_disj res) : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st'

section AlgoRunInvariants
variable {wb : WellBehavedTuple c₀ Δ' κ} {P0 : Finpartition (Finset.univ : Finset V)}
  {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
  {hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping}
  {hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
    Disjoint (P0.part u) (P0.part v)}
theorem AlgoRun.hasLargeColorClasses_of_not_inPhase1 [DecidableEq Γ₀]
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (h0 : st.inPhase1 = false) : HasLargeColorClasses wb.C Δ st.R := by
  cases run with
  | init h =>
    subst h; simp only [AlgoPhaseState.init_inPhase1] at h0
    rw [AlgoPhaseState.init_R, ite_eq_right_iff.mpr fun h ↦ absurd (h0 ▸ h) (by decide)]
    exact hasLargeColorClasses_phase2Pool wb Δ
  | step _ _ res h =>
    rw [h, AlgoPhaseState.step_R]
    exact res.run.hasLargeColorClasses_of_nonempty res.usedPairs_nonempty
theorem AlgoRun.hasLargeColorClasses_effPool_of_not_inPhase1Eff [DecidableEq Γ₀]
    {st : AlgoPhaseState wb P0 K₀ Δ} (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st)
    (heff : st.inPhase1Eff = false) : HasLargeColorClasses wb.C Δ st.effPool := by
  by_cases hnr : st.needReset = true
  · rw [st.effPool_of_needReset hnr]; exact hasLargeColorClasses_phase2PoolAfter wb Δ st.phase1U
  · have hnr0 : st.needReset = false := Bool.eq_false_iff.mpr hnr
    rw [st.effPool_of_not_needReset hnr0]; rw [AlgoPhaseState.inPhase1Eff_def, hnr0] at heff
    exact run.hasLargeColorClasses_of_not_inPhase1 (by simpa using heff)
theorem AlgoRun.R_subset_phase2PoolAfter_of_not_inPhase1 {st : AlgoPhaseState wb P0 K₀ Δ}
    (run : AlgoRun wb P0 K₀ Δ hK_pw hP0_disj st) (h0 : st.inPhase1 = false) :
    st.R ⊆ phase2PoolAfter wb Δ st.phase1U := by
  induction run with
  | init h =>
    subst h; simp only [AlgoPhaseState.init_inPhase1] at h0
    rw [AlgoPhaseState.init_R, ite_eq_right_iff.mpr fun h ↦ absurd (h0 ▸ h) (by decide),
      AlgoPhaseState.init_phase1U, phase2PoolAfter_empty]
  | @step st_p st' _ _ _ res h_eq ih =>
    subst h_eq; rw [AlgoPhaseState.step_inPhase1] at h0
    rw [AlgoPhaseState.step_R, AlgoPhaseState.step_phase1U,
      ite_eq_right_iff.mpr fun h ↦ absurd (h0 ▸ h) (by decide)]
    refine res.state.R_sub.trans ?_
    by_cases hnr : st_p.needReset = true
    · rw [st_p.effPool_of_needReset hnr]
    · have hnr0 : st_p.needReset = false := Bool.eq_false_iff.mpr hnr
      rw [st_p.effPool_of_not_needReset hnr0]; rw [AlgoPhaseState.inPhase1Eff_def, hnr0] at h0
      exact ih (by simpa using h0)
end AlgoRunInvariants
end EmbeddingAlgorithm

/-! ### 5. Remainder Partition, Greedy Completion, and `Theorem \ref{embG}` -/

section GraphHelpers
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

private lemma sum_edgeFinset_sym2_add {M : Type*} [AddCommMonoid M] (F : V → M) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ F x + F y, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ v : V, G.degree v • F v := by
  classical
  have heq : ∀ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ F x + F y, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ v : V, if v ∈ e then F v else 0 := fun e he ↦ by
    induction e using Sym2.inductionOn with | hf x y =>
    have hne : x ≠ y := G.ne_of_adj (G.mem_edgeFinset.mp he)
    simp only [Sym2.lift_mk, Sym2.mem_iff]
    rw [show ∑ v : V, (if v = x ∨ v = y then F v else 0) = ∑ v : V,
        ((if v = x then F v else 0) + (if v = y then F v else 0)) from sum_congr rfl fun v _ ↦ by
      by_cases hx : v = x <;> by_cases hy : v = y <;> simp [hx, hy, hne, hne.symm],
      sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp
  rw [sum_congr rfl heq, sum_comm]; refine sum_congr rfl fun v _ ↦ ?_
  have hc : (G.edgeFinset.filter fun e ↦ v ∈ e) = G.incidenceFinset v := by
    ext e; simp only [mem_filter, mem_edgeFinset, mem_incidenceFinset, incidenceSet,
      Set.mem_ofPred_eq, and_comm]
  rw [← sum_filter, sum_const, hc, G.card_incidenceFinset_eq_degree]

private lemma copy_edgeSum_eq_sum_edgeColorSym2 [DecidableEq R₀] [AddCommMonoid Γ₀]
    (c : SimpleGraph.TopEdgeLabeling R₀ Γ₀) (f : G.Copy (⊤ : SimpleGraph R₀)) :
    f.edgeSum c = ∑ e ∈ G.edgeFinset, edgeColorSym2 c (e.map f) := by
  rw [SimpleGraph.Copy.edgeSum_eq_sum, show ∑ e : G.edgeSet, c (f.mapEdgeSet e) =
      ∑ e : G.edgeSet, edgeColorSym2 c (e.1.map f) from sum_congr rfl fun ⟨e, he⟩ _ ↦ by
    induction e using Sym2.inductionOn with | hf x y =>
    simp only [SimpleGraph.Copy.mapEdgeSet]; rw [Sym2.map_mk, edgeColorSym2_mk]
    exact (edgeColor_of_ne c (f.injective.ne (G.ne_of_adj he))).symm, ← sum_coe_sort G.edgeFinset]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ G.mem_edgeFinset.symm) _ _ fun _ ↦ rfl
end GraphHelpers

section GreedyHelper
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [DecidableEq V] [Fintype R₀] [DecidableEq R₀]
  [AddCommGroup Γ₀] [Finite Γ₀] {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ}

private lemma exists_greedy_part_map (wb : WellBehavedTuple c₀ Δ' κ) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    {R_rem : Finset R₀} (hR : R_rem ⊆ wb.R) (partsSet : Finset (Finset V))
    (hP_pw : (partsSet : Set (Finset V)).PairwiseDisjoint id)
    (hP_card : ∀ π ∈ partsSet, #π ≤ 2 * Δ ^ 2)
    (hR_size : (∑ π ∈ partsSet, #π) + 2 * Δ ^ 2 * wb.T.card ≤ R_rem.card) :
    ∃ F_rem : RealizationFamily G R₀,
      F_rem.dom = partsSet.biUnion id ∧ F_rem.free = ∅ ∧ F_rem.pool ⊆ R_rem ∧
      F_rem.pool.card ≤ ∑ π ∈ partsSet, #π ∧ ∀ π ∈ partsSet, ∃ t : Γ₀,
        ∀ f ∈ F_rem.maps, ∀ v ∈ π, ∃ r : R₀, f v = some r ∧ wb.C r = t := by
  classical
  induction partsSet using Finset.induction_on with
  | empty => exact ⟨RealizationFamily.empty G R₀, by simp, by simp, by simp, by simp, by simp⟩
  | @insert π partsSet hπ_not ih =>
    have hsum_ins := sum_insert hπ_not (f := fun s : Finset V ↦ #s); rw [hsum_ins] at hR_size
    obtain ⟨F₁, hF₁_dom, hF₁_free, hF₁_pool, hF₁_pcard, hF₁_col⟩ :=
      ih (hP_pw.subset (coe_subset.mpr (subset_insert _ _)))
        (fun π' hπ' ↦ hP_card π' (mem_insert_of_mem hπ')) (by omega)
    by_cases hπ_emp : π = ∅
    · exact ⟨F₁, by rw [biUnion_insert, id_eq, hπ_emp, empty_union, hF₁_dom], hF₁_free, hF₁_pool,
        hF₁_pcard.trans (by omega), fun π' hπ' ↦ (mem_insert.mp hπ').elim
          (fun h ↦ ⟨0, fun _ _ _ hv ↦ by simp [h, hπ_emp] at hv⟩) (hF₁_col π')⟩
    · obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.mpr hπ_emp
      let R_cur := R_rem \ F₁.pool
      have hsub := card_sdiff_add_card_eq_card hF₁_pool
      change R_cur.card + F₁.pool.card = R_rem.card at hsub
      obtain ⟨x₀, hx₀⟩ :=
        card_pos.mp (show 0 < R_cur.card by have := card_pos.mpr ⟨v₀, hv₀⟩; omega)
      have hT_pos : 0 < wb.T.card := card_pos.mpr ⟨wb.C x₀, wb.C_mem x₀ (hR (sdiff_subset hx₀))⟩
      have hclass_ex : ∃ t ∈ wb.T, 2 * Δ ^ 2 ≤ (R_cur.filter fun y ↦ wb.C y = t).card := by
        by_contra! hlt
        have : R_cur.card ≤ (2 * Δ ^ 2 - 1) * wb.T.card := by
          rw [card_eq_sum_card_fiberwise (f := wb.C) (t := wb.T)
            fun x hx ↦ wb.C_mem x (hR (sdiff_subset hx))]
          exact (sum_le_sum fun t ht ↦ Nat.le_sub_one_of_lt (hlt t ht)).trans
            (by rw [sum_const, smul_eq_mul, mul_comm])
        have hΔ2 : 1 ≤ 2 * Δ ^ 2 := by have := Nat.one_le_pow 2 Δ hΔ; omega
        have : (2 * Δ ^ 2 - 1 + 1) * wb.T.card = 2 * Δ ^ 2 * wb.T.card := by
          rw [Nat.sub_add_cancel hΔ2]
        nlinarith
      obtain ⟨t, _, ht_card⟩ := hclass_ex
      obtain ⟨hat, hhat_sub, hhat_card⟩ :=
        exists_subset_card_eq ((hP_card π (mem_insert_self _ _)).trans ht_card)
      let e := equivOfCardEq hhat_card.symm
      let g : V → R₀ := fun v ↦ if hv : v ∈ π then (e ⟨v, hv⟩).1 else (e ⟨v₀, hv₀⟩).1
      have hg_pool : ∀ v ∈ π, g v ∈ hat := fun v hv ↦ by
        dsimp only [g]; rw [dite_eq_left hv]; exact (e ⟨v, hv⟩).2
      have hg_inj : Set.InjOn g π := fun u hu v hv huv ↦ by
        dsimp only [g] at huv
        rw [dite_eq_left (mem_coe.mp hu), dite_eq_left (mem_coe.mp hv)] at huv
        exact Subtype.ext_iff.mp (e.injective (Subtype.ext huv))
      let F_π := RealizationFamily.ofInjOn G π hat g hg_pool hg_inj
      have hdom : Disjoint F₁.dom F_π.dom := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        rw [hF₁_dom, mem_biUnion] at hw1; rw [RealizationFamily.dom_ofInjOn] at hw2
        obtain ⟨π', hπ', hw'⟩ := hw1
        exact Finset.disjoint_left.mp (hP_pw (mem_insert_of_mem hπ') (mem_insert_self _ _)
          fun h ↦ hπ_not (h.symm ▸ hπ')) hw' hw2
      have hpool : Disjoint F₁.pool F_π.pool := by
        rw [RealizationFamily.pool_ofInjOn]
        exact disjoint_sdiff_self_right.mono_right (hhat_sub.trans (filter_subset _ _))
      refine ⟨F₁.oplus F_π hdom hpool,
        by rw [RealizationFamily.dom_oplus, hF₁_dom, RealizationFamily.dom_ofInjOn,
          biUnion_insert, id_eq, union_comm],
        by rw [RealizationFamily.free_oplus, hF₁_free, RealizationFamily.free_ofInjOn, union_empty],
        by rw [RealizationFamily.pool_oplus, RealizationFamily.pool_ofInjOn]
           exact union_subset hF₁_pool (hhat_sub.trans ((filter_subset _ _).trans sdiff_subset)),
        by rw [RealizationFamily.pool_oplus, RealizationFamily.pool_ofInjOn]
           exact (card_union_le _ _).trans (by rw [hhat_card, hsum_ins]; omega), fun π' hπ' ↦ ?_⟩
      rcases mem_insert.mp hπ' with rfl | hπ''
      · refine ⟨t, fun f hf v hv ↦ ?_⟩
        obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := (RealizationFamily.mem_maps_oplus _ _ _ _ f).mp hf
        rw [mergeOpt_eq_right_of_eq_none (F₁.maps_eq_none_of_notMem hf₁
          (Finset.disjoint_right.mp hdom (by rw [RealizationFamily.dom_ofInjOn]; exact hv)))]
        rw [RealizationFamily.maps_ofInjOn, mem_singleton] at hf₂; subst hf₂
        exact ⟨g v, ite_eq_left_iff.mpr fun h ↦ absurd hv h,
          (mem_filter.mp (hhat_sub (hg_pool v hv))).2⟩
      · obtain ⟨t', ht'⟩ := hF₁_col π' hπ''; refine ⟨t', fun f hf v hv ↦ ?_⟩
        obtain ⟨f₁, hf₁, _, _, rfl⟩ := (RealizationFamily.mem_maps_oplus _ _ _ _ f).mp hf
        rw [mergeOpt_eq_left_of_isSome ((F₁.maps_dom f₁ hf₁ v).mpr
          (hF₁_dom ▸ mem_biUnion.mpr ⟨π', hπ'', hv⟩))]
        exact ht' f₁ hf₁ v hv
end GreedyHelper

section ZeroSumExtraction
variable {V R₀ Γ₀ : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Fintype R₀] [DecidableEq R₀] [AddCommGroup Γ₀] [Finite Γ₀]
  {c₀ : SimpleGraph.TopEdgeLabeling R₀ Γ₀} {Δ' κ : ℕ}

/-- Remainder vertex partition `\overline{\Pi}` (`zero_sum.tex:897`). -/
def remainderParts (K₀ K_rem : Finset (BlueprintPair G))
    (P0 : Finpartition (Finset.univ : Finset V)) : Finset (Finset V) :=
  nonBlueprintParts K₀ P0 ∪ (K_rem.biUnion BlueprintPair.zeta).image P0.part ∪
    (K_rem.biUnion BlueprintPair.iota).image (fun u ↦ ({u} : Finset V))
theorem remainderParts_def (K₀ K_rem : Finset (BlueprintPair G))
    (P0 : Finpartition (Finset.univ : Finset V)) : remainderParts K₀ K_rem P0 =
    nonBlueprintParts K₀ P0 ∪ (K_rem.biUnion BlueprintPair.zeta).image P0.part ∪
      (K_rem.biUnion BlueprintPair.iota).image (fun u ↦ ({u} : Finset V)) := by rfl
@[simp] theorem mem_remainderParts (K₀ K_rem : Finset (BlueprintPair G))
    (P0 : Finpartition (Finset.univ : Finset V)) (π : Finset V) :
    π ∈ remainderParts K₀ K_rem P0 ↔ π ∈ nonBlueprintParts K₀ P0 ∨
      (∃ v ∈ K_rem.biUnion BlueprintPair.zeta, P0.part v = π) ∨
      (∃ u ∈ K_rem.biUnion BlueprintPair.iota, ({u} : Finset V) = π) := by
  simp [remainderParts_def]
theorem remainderParts_subset_parts {K₀ K_rem : Finset (BlueprintPair G)}
    (P0 : Finpartition (Finset.univ : Finset V)) (hsub : K_rem ⊆ K₀)
    (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u}) : remainderParts K₀ K_rem P0 ⊆ P0.parts :=
  fun π hπ ↦ by
    rcases (mem_remainderParts K₀ K_rem P0 π).mp hπ with hnb | ⟨v, _, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ((mem_nonBlueprintParts K₀ P0 π).mp hnb).1
    · exact P0.part_mem.mpr (mem_univ v)
    · obtain ⟨p, hp, hui⟩ := mem_biUnion.mp hu
      rw [← hiota p (hsub hp) u hui]; exact P0.part_mem.mpr (mem_univ u)
theorem kappa_dvd_sum_degree_mem_remainderParts {K₀ K_rem : Finset (BlueprintPair G)}
    (P0 : Finpartition (Finset.univ : Finset V)) (hsub : K_rem ⊆ K₀)
    (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u})
    (hdvd : ∀ π ∈ P0.parts, κ ∣ ∑ u ∈ π, G.degree u) :
    ∀ π ∈ remainderParts K₀ K_rem P0, κ ∣ ∑ u ∈ π, G.degree u := fun π hπ ↦
  hdvd π (remainderParts_subset_parts P0 hsub hiota hπ)

theorem remainderParts_biUnion_eq_compl {K₀ usedPairs : Finset (BlueprintPair G)}
    (P0 : Finpartition (Finset.univ : Finset V)) (hsub : usedPairs ⊆ K₀)
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v))
    (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u}) :
    (remainderParts K₀ (K₀ \ usedPairs) P0).biUnion id =
      Finset.univ \ usedPairs.biUnion (pairDom P0) := by
  have hpart := parts_eq_nonBlueprintParts_union K₀ P0 hK_pw hP0_disj hiota
  ext w; simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and]; constructor
  · rintro ⟨π, hπ, hwπ⟩ ⟨p, hp, hwp⟩
    have hdisj {q : BlueprintPair G} (hq : q ∈ K₀ \ usedPairs) :=
      Finset.disjoint_left.mp (disjoint_pairDom_of_ne hK_pw hP0_disj (hsub hp)
        (sdiff_subset hq) fun h ↦ (mem_sdiff.mp hq).2 (h ▸ hp)) hwp
    rcases (mem_remainderParts K₀ (K₀ \ usedPairs) P0 π).mp hπ with
      hnb | ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
    · rcases (mem_pairDom P0 p w).mp hwp with hwi | ⟨u, huz, hwu⟩
      · exact ((mem_nonBlueprintParts K₀ P0 π).mp hnb).2 p (hsub hp) w
          (p.iota_subset_vertices hwi) hwπ
      · have hπeq := P0.part_eq_of_mem ((mem_nonBlueprintParts K₀ P0 π).mp hnb).1 hwπ
        rw [P0.part_eq_of_mem (P0.part_mem.mpr (mem_univ u)) hwu] at hπeq
        exact ((mem_nonBlueprintParts K₀ P0 π).mp hnb).2 p (hsub hp) u
          (p.zeta_subset_vertices huz) (hπeq ▸ P0.mem_part (mem_univ u))
    · obtain ⟨q, hq, hvz⟩ := mem_biUnion.mp hv
      exact hdisj hq ((mem_pairDom P0 q w).mpr (Or.inr ⟨v, hvz, hwπ⟩))
    · obtain ⟨q, hq, hui⟩ := mem_biUnion.mp hu; rw [mem_singleton] at hwπ; subst hwπ
      exact hdisj hq ((mem_pairDom P0 q w).mpr (Or.inl hui))
  · intro hnot; have hw_part := hpart.1 ▸ P0.part_mem.mpr (mem_univ w)
    simp only [mem_union] at hw_part; rcases hw_part with (hnb | hv) | hu
    · exact ⟨P0.part w, (mem_remainderParts _ _ _ _).mpr (Or.inl hnb), P0.mem_part (mem_univ w)⟩
    · obtain ⟨v, hv, hveq⟩ := mem_image.mp hv; obtain ⟨p, hp, hvz⟩ := mem_biUnion.mp hv
      exact ⟨P0.part w, (mem_remainderParts _ _ _ _).mpr (Or.inr (Or.inl ⟨v, mem_biUnion.mpr
        ⟨p, mem_sdiff.mpr ⟨hp, fun hpu ↦ hnot ⟨p, hpu, (mem_pairDom P0 p w).mpr (Or.inr
          ⟨v, hvz, hveq ▸ P0.mem_part (mem_univ w)⟩)⟩⟩, hvz⟩, hveq⟩)), P0.mem_part (mem_univ w)⟩
    · obtain ⟨u, hu, hueq⟩ := mem_image.mp hu; obtain ⟨p, hp, hui⟩ := mem_biUnion.mp hu
      have hw_eq : w = u := mem_singleton.mp (hueq ▸ P0.mem_part (mem_univ w))
      exact ⟨{u}, (mem_remainderParts _ _ _ _).mpr (Or.inr (Or.inr ⟨u, mem_biUnion.mpr
        ⟨p, mem_sdiff.mpr ⟨hp, fun hpu ↦ hnot ⟨p, hpu, (mem_pairDom P0 p w).mpr (Or.inl
          (hw_eq ▸ hui))⟩⟩, hui⟩, rfl⟩)), hw_eq ▸ mem_singleton_self u⟩

/-- Final output of `Embedding-Algorithm` (`\label{sub1}`). -/
structure CompleteEmbeddingOutput (wb : WellBehavedTuple c₀ Δ' κ)
    (P0 : Finpartition (Finset.univ : Finset V)) (K₀ : Finset (BlueprintPair G)) (Δ : ℕ) where
  /-- Terminal outer-loop state. -/ final : AlgoPhaseState wb P0 K₀ Δ
  /-- Termination condition `|wb.Γ / final.H'| = 1`. -/
  card_quotient_eq_one : Nat.card (wb.Γ ⧸ final.H') = 1
  /-- Remainder realization `F_{k+1}`. -/ F_rem : RealizationFamily G R₀
  /-- `F_rem.dom = Finset.univ \ final.F.dom`. -/ rem_dom_eq : F_rem.dom = Finset.univ \ final.F.dom
  /-- `F_rem.free = ∅`. -/ rem_free_eq : F_rem.free = ∅
  /-- `F_rem.pool ⊆ final.R`. -/ rem_pool_sub : F_rem.pool ⊆ final.R
  /-- `F_rem` maps every remainder part monochromatically under `wb.C`. -/
  rem_bundle_color : ∀ π ∈ remainderParts K₀ final.K P0,
    ∃ t : Γ₀, ∀ f ∈ F_rem.maps, ∀ v ∈ π, ∃ r : R₀, f v = some r ∧ wb.C r = t

theorem CompleteEmbeddingOutput.H'_eq_top {wb : WellBehavedTuple c₀ Δ' κ}
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
    (out : CompleteEmbeddingOutput wb P0 K₀ Δ) : out.final.H' = ⊤ := by
  have _ : Subsingleton (wb.Γ ⧸ out.final.H') :=
    Finite.card_le_one_iff_subsingleton.mp out.card_quotient_eq_one.le
  rw [eq_top_iff]; intro g _; rw [← QuotientAddGroup.eq_zero_iff]; exact Subsingleton.elim _ _

theorem exists_completeEmbeddingOutput_of_algoRun {wb : WellBehavedTuple c₀ Δ' κ}
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
    (final : AlgoPhaseState wb P0 K₀ Δ) (hcard : Nat.card (wb.Γ ⧸ final.H') = 1)
    (hΔ : 1 ≤ Δ) (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u})
    (hP0_card : ∀ π ∈ P0.parts, #π ≤ 2 * Δ ^ 2)
    (hR_size : Fintype.card V + 2 * Δ ^ 2 * wb.T.card ≤ final.R.card) :
    Nonempty (CompleteEmbeddingOutput wb P0 K₀ Δ) := by
  let partsRem := remainderParts K₀ final.K P0
  have hP_sub : partsRem ⊆ P0.parts :=
    remainderParts_subset_parts P0 (final.K_eq ▸ sdiff_subset) hiota
  have hP_pw : (partsRem : Set (Finset V)).PairwiseDisjoint id :=
    fun a ha b hb hab ↦ P0.disjoint (hP_sub ha) (hP_sub hb) hab
  have hbi_eq : partsRem.biUnion id = Finset.univ \ final.F.dom := by
    rw [final.dom_eq, show partsRem = remainderParts K₀ (K₀ \ final.usedPairs) P0 by
      rw [← final.K_eq]]
    exact remainderParts_biUnion_eq_compl P0 final.usedPairs_sub hK_pw hP0_disj hiota
  have hsum_le : ∑ π ∈ partsRem, #π ≤ Fintype.card V := by
    rw [show (∑ π ∈ partsRem, #π) = ∑ π ∈ partsRem, #(id π) from rfl,
      ← card_biUnion fun a ha b hb hab ↦ hP_pw ha hb hab]; exact card_le_univ _
  obtain ⟨F_rem, hdom, hfree, hpool, _, hcol⟩ := exists_greedy_part_map (G := G) wb Δ hΔ
    final.R_sub_wb partsRem hP_pw (fun π hπ ↦ hP0_card π (hP_sub hπ)) (by omega)
  exact ⟨⟨final, hcard, F_rem, hdom.trans hbi_eq, hfree, hpool, hcol⟩⟩

theorem exists_completeEmbeddingOutput_of_eight_mul {wb : WellBehavedTuple c₀ Δ' κ}
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
    (final : AlgoPhaseState wb P0 K₀ Δ) (hcard : Nat.card (wb.Γ ⧸ final.H') = 1)
    (hΔ : 1 ≤ Δ) (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u})
    (hP0_card : ∀ π ∈ P0.parts, #π ≤ 2 * Δ ^ 2)
    (hR_size : 8 * Δ ^ 2 * Nat.card Γ₀ ≤ final.R.card) :
    Nonempty (CompleteEmbeddingOutput wb P0 K₀ Δ) := by
  have : 1 ≤ Δ ^ 2 := Nat.one_le_pow 2 Δ hΔ; have := wb.card_T_le_natCard
  have : 2 * Nat.card Γ₀ ≤ 2 * Δ ^ 2 * Nat.card Γ₀ := by nlinarith
  have : 2 * Δ ^ 2 * wb.T.card ≤ 2 * Δ ^ 2 * Nat.card Γ₀ := Nat.mul_le_mul_left _ ‹_›
  exact exists_completeEmbeddingOutput_of_algoRun final hcard hΔ hK_pw hP0_disj hiota hP0_card
    (by nlinarith : Fintype.card V + 2 * Δ ^ 2 * wb.T.card ≤ final.R.card)

/-- **Theorem `\ref{embG}`**: if `Embedding-Algorithm` terminates with `CompleteEmbeddingOutput`,
there exists a zero-sum copy of `G` in `K_{R₀}` under `c₀`. -/
theorem exists_zeroSum_copy_of_completeEmbeddingOutput {wb : WellBehavedTuple c₀ Δ' κ}
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
    (out : CompleteEmbeddingOutput wb P0 K₀ Δ) (hdvd : Nat.card Γ₀ ∣ Fintype.card G.edgeSet)
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u})
    (hP0_dvd : ∀ π ∈ P0.parts, κ ∣ ∑ u ∈ π, G.degree u) :
    ∃ f : G.Copy (⊤ : SimpleGraph R₀), f.edgeSum c₀ = 0 := by
  classical
  have hdom : Disjoint out.final.F.dom out.F_rem.dom := out.rem_dom_eq ▸ disjoint_sdiff_self_right
  have hpool : Disjoint out.final.F.pool out.F_rem.pool :=
    (disjoint_sdiff_self_left.mono_left out.final.pool_sub).mono_right out.rem_pool_sub
  let F_full := out.final.F.oplus out.F_rem hdom hpool
  have hfull_dom : F_full.dom = Finset.univ := by
    rw [RealizationFamily.dom_oplus, out.rem_dom_eq, union_sdiff_of_subset (subset_univ _)]
  have hfull_free : F_full.free = out.final.usedPairs.biUnion BlueprintPair.iota := by
    rw [RealizationFamily.free_oplus, out.rem_free_eq, out.final.free_eq, union_empty]
  have hfull_pool : F_full.pool ⊆ wb.R := by
    rw [RealizationFamily.pool_oplus]
    exact union_subset (out.final.pool_sub.trans sdiff_subset)
      (out.rem_pool_sub.trans out.final.R_sub_wb)
  obtain ⟨f₀, hf₀⟩ := F_full.maps_nonempty
  obtain ⟨g₀, hg₀_eq, _, hg₀_pool, hg₀_const⟩ := F_full.exists_inj_map_of_dom_univ hfull_dom hf₀
  let Pi_fixed := (out.final.usedPairs.biUnion BlueprintPair.zeta).image P0.part ∪
    remainderParts K₀ out.final.K P0
  have hPi_parts : Pi_fixed ⊆ P0.parts := union_subset
    (image_subset_iff.mpr fun v _ ↦ P0.part_mem.mpr (mem_univ v))
    (remainderParts_subset_parts P0 (out.final.K_eq ▸ sdiff_subset) hiota)
  have hrem_cov :
      (remainderParts K₀ out.final.K P0).biUnion id = Finset.univ \ out.final.F.dom := by
    rw [out.final.K_eq, remainderParts_biUnion_eq_compl P0 out.final.usedPairs_sub hK_pw hP0_disj
      hiota, out.final.dom_eq]
  have hPi_cover : Pi_fixed.biUnion id = Finset.univ \ F_full.free := by
    ext v; simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and]; constructor
    · rintro ⟨π, hπ, hvπ⟩ hv_free
      rw [hfull_free, mem_biUnion] at hv_free; obtain ⟨p, hp, hvp⟩ := hv_free
      rcases mem_union.mp hπ with hused | hrem
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hused; obtain ⟨q, hq, huq⟩ := mem_biUnion.mp hu
        have huv : u ≠ v := fun heq ↦ by
          subst heq; by_cases hpq : p = q
          · exact Finset.disjoint_left.mp p.disjoint_iota_zeta hvp (hpq ▸ huq)
          · exact Finset.disjoint_left.mp ((BlueprintPair.nonOverlapping_iff p q).mp
              (hK_pw (out.final.usedPairs_sub hp) (out.final.usedPairs_sub hq) hpq))
              (p.iota_subset_vertices hvp) (q.zeta_subset_vertices huq)
        exact Finset.disjoint_left.mp (hP0_disj q (out.final.usedPairs_sub hq) p
          (out.final.usedPairs_sub hp) u (q.zeta_subset_vertices huq) v
          (p.iota_subset_vertices hvp) huv) hvπ (P0.mem_part (mem_univ v))
      · exact (mem_sdiff.mp (hrem_cov ▸ mem_biUnion.mpr ⟨π, hrem, hvπ⟩)).2
          (out.final.dom_eq ▸ mem_biUnion.mpr ⟨p, hp, (mem_pairDom P0 p v).mpr (Or.inl hvp)⟩)
    · intro hv_nf; by_cases hv_dom : v ∈ out.final.F.dom
      · rw [out.final.dom_eq, mem_biUnion] at hv_dom; obtain ⟨p, hp, hvp⟩ := hv_dom
        rcases (mem_pairDom P0 p v).mp hvp with hvi | ⟨u, huz, hvu⟩
        · exact absurd (hfull_free ▸ mem_biUnion.mpr ⟨p, hp, hvi⟩) hv_nf
        · exact ⟨P0.part u, mem_union_left _ (mem_image.mpr
            ⟨u, mem_biUnion.mpr ⟨p, hp, huz⟩, rfl⟩), hvu⟩
      · obtain ⟨π, hπ, hvπ⟩ := mem_biUnion.mp (hrem_cov.symm ▸ mem_sdiff.mpr ⟨mem_univ v, hv_dom⟩)
        exact ⟨π, mem_union_right _ hπ, hvπ⟩
  let g'_val : Γ₀ := ∑ v ∈ Finset.univ \ F_full.free, G.degree v • wb.C (g₀ v)
  have hg'_mem : g'_val ∈ wb.Γ := by
    rw [show g'_val = ∑ π ∈ Pi_fixed, ∑ v ∈ π, G.degree v • wb.C (g₀ v) by
      dsimp only [g'_val]; rw [← hPi_cover, sum_biUnion fun a ha b hb ↦
        P0.disjoint (hPi_parts ha) (hPi_parts hb)]; rfl]
    refine wb.Γ.sum_mem fun π hπ ↦ ?_
    obtain ⟨f₁, hf₁, f₂, hf₂, hf₀_eq⟩ := (RealizationFamily.mem_maps_oplus _ _ _ _ f₀).mp hf₀
    have hπ_const : ∃ t : Γ₀, (∀ v ∈ π, wb.C (g₀ v) = t) ∧ κ • t ∈ wb.Γ := by
      rcases mem_union.mp hπ with hused | hrem
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hused; obtain ⟨p, hp, huz⟩ := mem_biUnion.mp hu
        have hmem_dom {w : V} (hw : w ∈ P0.part u) : w ∈ out.final.F.dom := out.final.dom_eq ▸
          mem_biUnion.mpr ⟨p, hp, (mem_pairDom P0 p w).mpr (Or.inr ⟨u, huz, hw⟩)⟩
        refine ⟨wb.C (g₀ u), fun v hv ↦ ?_, kappa_nsmul_mem_of_mem_R wb (hfull_pool (hg₀_pool u))⟩
        obtain ⟨r₁, r₂, hr₁, hr₂, hCeq⟩ := out.final.bundle_color p hp u huz f₁ hf₁ v hv
        have hfu : f₀ u = f₁ u := by rw [← hf₀_eq, mergeOpt_eq_left_of_isSome
          ((out.final.F.maps_dom f₁ hf₁ u).mpr (hmem_dom (P0.mem_part (mem_univ u))))]
        have hfv : f₀ v = f₁ v := by rw [← hf₀_eq,
          mergeOpt_eq_left_of_isSome ((out.final.F.maps_dom f₁ hf₁ v).mpr (hmem_dom hv))]
        rw [Option.some.inj ((hg₀_eq u).symm.trans (hfu.trans hr₁)),
          Option.some.inj ((hg₀_eq v).symm.trans (hfv.trans hr₂)), hCeq]
      · obtain ⟨t, ht⟩ := out.rem_bundle_color π hrem
        obtain ⟨v₀, hv₀⟩ := P0.nonempty_of_mem_parts (hPi_parts hπ)
        have hπ_rem : π ⊆ out.F_rem.dom :=
          (out.rem_dom_eq.trans hrem_cov.symm) ▸ subset_biUnion_of_mem id hrem
        have hv_rem : ∀ v ∈ π, wb.C (g₀ v) = t := fun v hv ↦ by
          obtain ⟨r, hr_eq, hr_C⟩ := ht f₂ hf₂ v hv
          have hfv : f₀ v = f₂ v := by rw [← hf₀_eq, mergeOpt_eq_right_of_eq_none
            (out.final.F.maps_eq_none_of_notMem hf₁ (mem_sdiff.mp (out.rem_dom_eq ▸ hπ_rem hv)).2)]
          rw [Option.some.inj ((hg₀_eq v).symm.trans (hfv.trans hr_eq)), hr_C]
        exact ⟨t, hv_rem, (hv_rem v₀ hv₀) ▸ kappa_nsmul_mem_of_mem_R wb (hfull_pool (hg₀_pool v₀))⟩
    obtain ⟨t, ht, hκt⟩ := hπ_const; obtain ⟨m, hm⟩ := hP0_dvd π (hPi_parts hπ)
    rw [sum_congr rfl fun v hv ↦ by rw [ht v hv], ← Finset.sum_smul, hm, mul_nsmul]
    exact wb.Γ.nsmul_mem hκt m
  let g' : wb.Γ := ⟨g'_val, hg'_mem⟩
  have hex_f : ∃ f ∈ F_full.maps, evalMapSub wb.Γ (shiftedEdgeColoring wb) wb.C F_full f = -g' := by
    obtain ⟨r, hr⟩ := out.final.coset_witness
    obtain ⟨cShift, hcEq⟩ := evalSetSub_oplus wb.Γ (shiftedEdgeColoring wb) wb.C out.final.F
      out.F_rem hdom hpool
    obtain ⟨f₂, hf₂⟩ := out.F_rem.maps_nonempty
    let b := evalMapSub wb.Γ (shiftedEdgeColoring wb) wb.C out.F_rem f₂
    exact (mem_evalSetSub _ _ _ _ _).mp <| hcEq ▸ mem_add.mpr
      ⟨(-g' - b - cShift) + b, mem_add.mpr ⟨-g' - b - cShift, (mem_evalSetSub _ _ _ _ _).mpr <|
        let ⟨f₁, hf₁, hev₁⟩ := hr (-g' - b - cShift - r) (out.H'_eq_top ▸ AddSubgroup.mem_top _)
        ⟨f₁, hf₁, hev₁.trans (add_sub_cancel r _)⟩, b,
        (mem_evalSetSub _ _ _ _ _).mpr ⟨f₂, hf₂, rfl⟩, rfl⟩, cShift, mem_singleton_self _, by abel⟩
  obtain ⟨f, hf, hfeval⟩ := hex_f
  obtain ⟨g, hg_eq, hg_inj, hg_pool, _⟩ := F_full.exists_inj_map_of_dom_univ hfull_dom hf
  refine ⟨⟨⟨g, fun hadj ↦ hg_inj.ne (G.ne_of_adj hadj)⟩, hg_inj⟩, ?_⟩
  have hfree_mem : ∀ u ∈ F_full.free, G.degree u • wb.C (g u) ∈ wb.Γ := fun u hu ↦ by
    obtain ⟨p, hp, hui⟩ := mem_biUnion.mp (hfull_free ▸ hu)
    have h := hP0_dvd (P0.part u) (P0.part_mem.mpr (mem_univ u))
    rw [hiota p (out.final.usedPairs_sub hp) u hui, sum_singleton] at h
    exact nsmul_mem_of_dvd_of_mem_R wb (hfull_pool (hg_pool u)) h
  have heval := evalMap_full_eq wb.Γ (shiftedEdgeColoring wb) wb.C hfull_dom hg_eq hfree_mem
  rw [hfeval] at heval
  have hs_zero : Fintype.card G.edgeSet • wb.s = 0 := by
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, mul_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard wb.s), smul_zero]
  have hedge_eq : ∀ e ∈ G.edgeFinset, edgeColorSym2 c₀ (e.map g) =
      ((edgeColorSym2 (shiftedEdgeColoring wb) (e.map g) : wb.Γ) : Γ₀) + wb.s +
        Sym2.lift ⟨fun x y ↦ wb.C (g x) + wb.C (g y), fun _ _ ↦ add_comm _ _⟩ e := fun e he ↦ by
    induction e using Sym2.inductionOn with | hf x y =>
    have hne : g x ≠ g y := hg_inj.ne (G.ne_of_adj (G.mem_edgeFinset.mp he))
    simp only [Sym2.map_mk, edgeColorSym2_mk, Sym2.lift_mk]
    rw [edgeColor_of_ne c₀ hne, edgeColor_of_ne (shiftedEdgeColoring wb) hne,
      c₀_get_eq_shiftedEdgeColoring wb (hfull_pool (hg_pool x)) (hfull_pool (hg_pool y)) hne,
      add_assoc]
  have hrem_eq : ∑ v ∈ Finset.univ \ F_full.free, G.degree v • wb.C (g v) = g'_val :=
    sum_congr rfl fun v hv ↦ by
      rw [Option.some.inj ((hg_eq v).symm.trans (hg₀_const f hf v (mem_sdiff.mp hv).2))]
  calc (⟨⟨g, fun hadj ↦ hg_inj.ne (G.ne_of_adj hadj)⟩, hg_inj⟩ :
          G.Copy (⊤ : SimpleGraph R₀)).edgeSum c₀
      = ∑ e ∈ G.edgeFinset, edgeColorSym2 c₀ (e.map g) := copy_edgeSum_eq_sum_edgeColorSym2 c₀ _
    _ = ∑ e ∈ G.edgeFinset, (((edgeColorSym2 (shiftedEdgeColoring wb) (e.map g) : wb.Γ) : Γ₀) +
          wb.s + Sym2.lift ⟨fun x y ↦ wb.C (g x) + wb.C (g y), fun _ _ ↦ add_comm _ _⟩ e) :=
        sum_congr rfl hedge_eq
    _ = (∑ e ∈ G.edgeFinset, ((edgeColorSym2 (shiftedEdgeColoring wb) (e.map g) : wb.Γ) : Γ₀)) +
          #G.edgeFinset • wb.s + ∑ v : V, G.degree v • wb.C (g v) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const,
          sum_edgeFinset_sym2_add (G := G) (fun v ↦ wb.C (g v))]
    _ = (∑ u ∈ F_full.free, G.degree u • wb.C (g u) + ∑ e ∈ G.edgeFinset,
          ((edgeColorSym2 (shiftedEdgeColoring wb) (e.map g) : wb.Γ) : Γ₀)) + g'_val := by
        rw [G.edgeFinset_card, hs_zero, add_zero, ← sum_sdiff (subset_univ F_full.free), hrem_eq]
        abel
    _ = (((-g' : wb.Γ) : Γ₀) + g'_val) := by rw [← heval]
    _ = 0 := neg_add_cancel g'_val

theorem exists_zeroSum_copy_of_algoRun {wb : WellBehavedTuple c₀ Δ' κ}
    {P0 : Finpartition (Finset.univ : Finset V)} {K₀ : Finset (BlueprintPair G)} {Δ : ℕ}
    (final : AlgoPhaseState wb P0 K₀ Δ) (hcard : Nat.card (wb.Γ ⧸ final.H') = 1)
    (hΔ : 1 ≤ Δ) (hV : Fintype.card V ≤ 2 * Nat.card Γ₀)
    (hdvd : Nat.card Γ₀ ∣ Fintype.card G.edgeSet)
    (hK_pw : (K₀ : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hP0_disj : ∀ p ∈ K₀, ∀ q ∈ K₀, ∀ u ∈ p.vertices, ∀ v ∈ q.vertices, u ≠ v →
      Disjoint (P0.part u) (P0.part v)) (hiota : ∀ p ∈ K₀, ∀ u ∈ p.iota, P0.part u = {u})
    (hP0_card : ∀ π ∈ P0.parts, #π ≤ 2 * Δ ^ 2)
    (hP0_dvd : ∀ π ∈ P0.parts, κ ∣ ∑ u ∈ π, G.degree u)
    (hR_size : 8 * Δ ^ 2 * Nat.card Γ₀ ≤ final.R.card) :
    ∃ f : G.Copy (⊤ : SimpleGraph R₀), f.edgeSum c₀ = 0 :=
  let ⟨out⟩ := exists_completeEmbeddingOutput_of_eight_mul final hcard hΔ hV hK_pw hP0_disj
    hiota hP0_card hR_size
  exists_zeroSum_copy_of_completeEmbeddingOutput out hdvd hK_pw hP0_disj hiota hP0_dvd
end ZeroSumExtraction

end Papers.arxiv_2512_17790
end
