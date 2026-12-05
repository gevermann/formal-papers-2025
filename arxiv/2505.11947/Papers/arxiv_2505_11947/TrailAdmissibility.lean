module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Papers.arxiv_2505_11947.ZigZagProduct

/-!
# Coordinate Support-Tree Bit Sequences and Tree-Based Characterization

Coordinatewise support-tree admissibility encodings on `N`-fences, `M`-fences, `W`-fences,
and crowns, yielding the `W`-fence characterization of tree-basedness (`arXiv:2505.11947v1`).

## Main declarations

- `IsRootedBinaryPhylogeneticNetwork.not_exists_isAdmissibleOn_of_isWFence`,
  `IsRootedBinaryPhylogeneticNetwork.isAdmissibleOn_nFence_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isAdmissibleOn_mFence_iff_bitSeq`,
  `IsRootedBinaryPhylogeneticNetwork.isAdmissibleOn_crown_iff_bitSeq`

## Source correspondence

- `takatora-counting.tex`: Section 2.2 (
  parts 2–3, Eq. `(1)` ).
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function Relation SimpleGraph

section TrailAdmissibility
variable {V : Type*} [Fintype V] {N : Digraph V}
namespace IsRootedBinaryPhylogeneticNetwork

private lemma isAdmissibleOn_iff_aAdmissibleOn_and_head_xor {Z : Subdigraph N} {S : Set (V × V)} :
    IsAdmissibleOn N Z S ↔ IsAAdmissibleOn N Z S ∧
      ∀ d₁ ∈ Z.edgeSet, ∀ d₂ ∈ Z.edgeSet, d₁ ≠ d₂ → d₁.2 = d₂.2 → (d₁ ∈ S ↔ d₂ ∉ S) := by
  rw [isAdmissibleOn_iff, isAAdmissibleOn_iff]
  refine ⟨fun ⟨hsub, h1, h2, h3⟩ ↦ ⟨⟨hsub, h1, h2, fun u₁ u₂ v ha₁ ha₂ hne ↦
      (h3 u₁ u₂ v ha₁ ha₂ hne).elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1)⟩,
    fun ⟨u₁, v₁⟩ hd₁ ⟨u₂, v₂⟩ hd₂ hne hh ↦ ?_⟩,
    fun ⟨⟨hsub, h1, h2, _⟩, hxor⟩ ↦ ⟨hsub, h1, h2, fun u₁ u₂ v ha₁ ha₂ hne ↦ ?_⟩⟩
  · dsimp at hh; subst hh
    rcases h3 u₁ u₂ v₁ (Z.mem_edgeSet_iff.mp hd₁) (Z.mem_edgeSet_iff.mp hd₂)
      (fun h ↦ hne (Prod.ext h rfl)) with ⟨hs, hns⟩ | ⟨hs, hns⟩ <;> tauto
  · have hx := hxor (u₁, v) (Z.mem_edgeSet_iff.mpr ha₁) (u₂, v) (Z.mem_edgeSet_iff.mpr ha₂)
      (fun h ↦ hne (Prod.mk.inj h).1) rfl
    by_cases h : (u₁, v) ∈ S <;> [exact .inl ⟨h, hx.mp h⟩; exact .inr ⟨by tauto, h⟩]

lemma chain_of_hfRep {Z : Subdigraph N} {e : Fin Z.edgeCount ≃ Z.edgeSet}
    {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩)) :
    ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1 := fun i hi ↦ by
  refine ⟨fun h ↦ by
    have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at hv; omega, ?_⟩
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · right
    rw [show (⟨k + k, Nat.lt_of_succ_lt hi⟩ : Fin Z.edgeCount) = ⟨2 * k, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨k + k + 1, hi⟩ : Fin Z.edgeCount) = ⟨2 * k + 1, by omega⟩ from
        Fin.ext (by dsimp; omega),
      he0 k (by omega), he1 k (by omega)]
  · left; rw [he1 k (by omega), show (⟨2 * k + 1 + 1, hi⟩ : Fin Z.edgeCount) =
      ⟨2 * (k + 1), by omega⟩ from Fin.ext (by dsimp; omega), he0 (k + 1) (by omega)]
    dsimp; exact congrArg v (Fin.ext (by dsimp; omega))

lemma chain_of_tfRep {Z : Subdigraph N} {e : Fin Z.edgeCount ≃ Z.edgeSet}
    {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩)) :
    ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      AreZigZagAdj (e ⟨i, Nat.lt_of_succ_lt hi⟩).1 (e ⟨i + 1, hi⟩).1 := fun i hi ↦ by
  refine ⟨fun h ↦ by
    have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at hv; omega, ?_⟩
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [show (⟨k + k, Nat.lt_of_succ_lt hi⟩ : Fin Z.edgeCount) = ⟨2 * k, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨k + k + 1, hi⟩ : Fin Z.edgeCount) = ⟨2 * k + 1, by omega⟩ from
        Fin.ext (by dsimp; omega),
      he0 k (by omega), he1 k (by omega)]
  · right; rw [he1 k (by omega), show (⟨2 * k + 1 + 1, hi⟩ : Fin Z.edgeCount) =
      ⟨2 * (k + 1), by omega⟩ from Fin.ext (by dsimp; omega), he0 (k + 1) (by omega)]
    dsimp; exact congrArg v (Fin.ext (by dsimp; omega))

private lemma even_true_of_hfRep_xor {Z : Subdigraph N} {e : Fin Z.edgeCount ≃ Z.edgeSet}
    {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    {b : Fin Z.edgeCount → Bool} (hm : 1 ≤ Z.edgeCount)
    (hb0 : b ⟨0, hm⟩ = true)
    (hcons : ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
      b ⟨i, Nat.lt_of_succ_lt hi⟩ = true ∨ b ⟨i + 1, hi⟩ = true)
    (hxor : ∀ d₁ ∈ Z.edgeSet, ∀ d₂ ∈ Z.edgeSet, d₁ ≠ d₂ → d₁.2 = d₂.2 →
      (d₁ ∈ ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
        d₂ ∉ ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)))) :
    (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) → b ⟨2 * k, by omega⟩ ≠ b ⟨2 * k + 1, hk⟩) ∧
    (∀ k : ℕ, (hk : 2 * k < Z.edgeCount) → b ⟨2 * k, hk⟩ = true) := by
  have hpair : ∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
      b ⟨2 * k, by omega⟩ ≠ b ⟨2 * k + 1, hk⟩ := fun k hk ↦ by
    have hx := hxor (e ⟨2 * k, by omega⟩).1 (e _).2 (e ⟨2 * k + 1, hk⟩).1 (e _).2
      (fun h ↦ by have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at hv; omega)
      (by rw [he0 k (by omega), he1 k hk])
    rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff] at hx
    revert hx; cases b ⟨2 * k, by omega⟩ <;> cases b ⟨2 * k + 1, hk⟩ <;> simp
  refine ⟨hpair, fun k ↦ ?_⟩
  induction k with
  | zero => exact fun _ ↦ hb0
  | succ k ih =>
    intro hk; have hk0 := ih (by omega); have hp := hpair k (by omega)
    have hk1 : b ⟨2 * k + 1, by omega⟩ = false := by
      revert hk0 hp; cases b ⟨2 * k, by omega⟩ <;> cases b ⟨2 * k + 1, by omega⟩ <;> simp
    have hc := (hcons (2 * k + 1) (by omega)).resolve_left (by simp [hk1])
    rwa [show (⟨2 * k + 1 + 1, _⟩ : Fin Z.edgeCount) = ⟨2 * (k + 1), hk⟩ from
      Fin.ext (by dsimp; omega)] at hc

/-- A `W`-fence admits no admissible subset (`𝒮(Z) = ∅`). -/
theorem not_exists_isAdmissibleOn_of_isWFence (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hW : IsWFence N Z) : ¬ ∃ S : Set (V × V), IsAdmissibleOn N Z S := by
  classical
  rintro ⟨S, hS⟩
  obtain ⟨hF, ⟨r, hr⟩, hm2, e, v, he0, he1⟩ := hW
  let b := (bitSeqEquivEdgeSubset e).symm
    ⟨Z.edgeFinset.filter (· ∈ S), fun x hx ↦
      Z.mem_edgeSet_iff.mpr (Z.mem_edgeFinset_iff.mp (Finset.mem_filter.mp hx).1)⟩
  have hb_set : ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) = S :=
    bitSeqOfSet_eq e hS.subset_edgeSet
  have hchain := chain_of_hfRep he0 he1
  obtain ⟨hAA, hxor⟩ := isAdmissibleOn_iff_aAdmissibleOn_and_head_xor.mp (hb_set.symm ▸ hS)
  obtain ⟨hb0, hbl, hcons⟩ := (hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain b).mp hAA
  obtain ⟨hpair, hev_true⟩ := even_true_of_hfRep_xor he0 he1 hF.one_le_edgeCount hb0 hcons hxor
  have hl0 := hev_true (r - 1) (by omega)
  have hl1 : b ⟨2 * (r - 1) + 1, by omega⟩ = true := by
    rwa [show (⟨2 * (r - 1) + 1, _⟩ : Fin Z.edgeCount) = ⟨Z.edgeCount - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)]
  exact hpair (r - 1) (by omega) (hl0.trans hl1.symm)

/-- On an `N`-fence representation `(e, v)`, `IsAdmissibleOn N Z` corresponds to the unique
alternating sequence `b i = decide (Even i.1)`. -/
theorem isAdmissibleOn_nFence_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) (hodd : Odd Z.edgeCount)
    {e : Fin Z.edgeCount ≃ Z.edgeSet} {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 2, by omega⟩, v ⟨2 * k + 1, by omega⟩))
    (b : Fin Z.edgeCount → Bool) :
    IsAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      ∀ i : Fin Z.edgeCount, b i = decide (Even i.1) := by
  have hm : 1 ≤ Z.edgeCount := hF.one_le_edgeCount
  obtain ⟨r, hr⟩ := hodd
  have hchain := chain_of_hfRep he0 he1
  obtain ⟨hadj, -⟩ := hN.fence_adj_and_deg_iff hF e hchain
  rw [isAdmissibleOn_iff_aAdmissibleOn_and_head_xor,
    hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain]
  constructor
  · rintro ⟨⟨hb0, -, hcons⟩, hxor⟩
    obtain ⟨hpair, hev_true⟩ := even_true_of_hfRep_xor he0 he1 hF.one_le_edgeCount hb0 hcons hxor
    intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (⟨k + k, hi⟩ : Fin Z.edgeCount) = ⟨2 * k, by omega⟩ from
          Fin.ext (by dsimp; omega),
        hev_true k (by omega), decide_eq_true ⟨k, two_mul k⟩]
    · have hk0 := hev_true k (by omega); have hp := hpair k hi
      have hk1 : b ⟨2 * k + 1, hi⟩ = false := by
        revert hk0 hp; cases b ⟨2 * k, by omega⟩ <;> cases b ⟨2 * k + 1, hi⟩ <;> simp
      rw [hk1, decide_eq_false (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
  · intro hb
    refine ⟨⟨by rw [hb]; simp, by
        rw [hb]; exact decide_eq_true ⟨r, by dsimp; omega⟩, fun i hi ↦ ?_⟩,
      fun d₁ hd₁ d₂ hd₂ hne hh ↦ ?_⟩
    · rw [hb, hb]; rcases Nat.even_or_odd i with hev | ho
      · exact .inl (decide_eq_true hev)
      · exact .inr (decide_eq_true (by
          obtain ⟨k, rfl⟩ := ho
          exact ⟨k + 1, by dsimp; omega⟩))
    · obtain ⟨i, hi⟩ := e.surjective ⟨d₁, hd₁⟩; obtain ⟨j, hj⟩ := e.surjective ⟨d₂, hd₂⟩
      have hd₁i : d₁ = (e i).1 := (congrArg Subtype.val hi).symm
      have hd₂j : d₂ = (e j).1 := (congrArg Subtype.val hj).symm
      rw [hd₁i, hd₂j] at hne hh ⊢
      rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff, hb i, hb j]
      have hadj_ij := (hadj i j).mp ⟨hne, .inr hh⟩
      rcases hadj_ij with h1 | h2
      · by_cases hevi : Even i.1
        · have hnj : ¬ Even j.1 := by rw [← h1, Nat.even_add_one]; exact not_not.mpr hevi
          simp [hevi, hnj]
        · exfalso; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hevi
          have hi_lt : 2 * k + 1 < Z.edgeCount := hk ▸ i.2
          have hj_lt : 2 * (k + 1) < Z.edgeCount := by omega
          have hti : (e i).1.1 = (e j).1.1 := by
            rw [show i = ⟨2 * k + 1, hi_lt⟩ from Fin.ext hk, he1 k hi_lt,
              show j = ⟨2 * (k + 1), hj_lt⟩ from Fin.ext (by dsimp; omega),
              he0 (k + 1) hj_lt]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
          exact hne (Prod.ext hti hh)
      · by_cases hevj : Even j.1
        · have hni : ¬ Even i.1 := by rw [← h2, Nat.even_add_one]; exact not_not.mpr hevj
          simp [hevj, hni]
        · exfalso; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hevj
          have hj_lt : 2 * k + 1 < Z.edgeCount := hk ▸ j.2
          have hi_lt : 2 * (k + 1) < Z.edgeCount := by omega
          have htj : (e j).1.1 = (e i).1.1 := by
            rw [show j = ⟨2 * k + 1, hj_lt⟩ from Fin.ext hk, he1 k hj_lt,
              show i = ⟨2 * (k + 1), hi_lt⟩ from Fin.ext (by dsimp; omega),
              he0 (k + 1) hi_lt]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
          exact hne (Prod.ext htj.symm hh)

lemma mFence_transition_of_local {m : ℕ} (hev : Even m) (hm2 : 2 ≤ m) {b : Fin m → Bool}
    (hb0 : b ⟨0, by omega⟩ = true) (hbm : b ⟨m - 1, by omega⟩ = true)
    (hor : ∀ k : ℕ, (hk : 2 * k + 1 < m) →
      b ⟨2 * k, by omega⟩ = true ∨ b ⟨2 * k + 1, hk⟩ = true)
    (hne : ∀ k : ℕ, (hk : 2 * k + 2 < m) → b ⟨2 * k + 1, by omega⟩ ≠ b ⟨2 * k + 2, hk⟩) :
    ∃ p : ℕ, ∃ _ : p ≤ (m - 2) / 2,
      b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
      (∀ k : ℕ, (hk : k < p) →
        b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true) ∧
      (∀ k : ℕ, p ≤ k → (hk : k < (m - 2) / 2) →
        b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false) := by
  obtain ⟨r0, hr0⟩ := hev; set r := (m - 2) / 2
  have h2r : 2 * r + 2 = m := by omega
  have hstep : ∀ j : ℕ, (hj : j + 1 < r) → b ⟨2 * j + 1, by omega⟩ = true →
      b ⟨2 * (j + 1) + 1, by omega⟩ = true := fun j hj hbj ↦ by
    have hnej := hne j (by omega)
    have hb2 : b ⟨2 * j + 2, by omega⟩ = false := by
      revert hbj hnej; cases b ⟨2 * j + 1, by omega⟩ <;> cases b ⟨2 * j + 2, by omega⟩ <;> simp
    exact (hor (j + 1) (by omega)).resolve_left (by
      rw [show (⟨2 * (j + 1), by omega⟩ : Fin m) = ⟨2 * j + 2, by omega⟩ from rfl, hb2]; decide)
  have hmono : ∀ j k : ℕ, j ≤ k → (hj : j < r) → (hk : k < r) →
      b ⟨2 * j + 1, by omega⟩ = true → b ⟨2 * k + 1, by omega⟩ = true := fun j k hjk ↦ by
    induction k, hjk using Nat.le_induction with
    | base => exact fun _ _ h ↦ h
    | succ k _ ih => exact fun hj hk h ↦ hstep k hk (ih hj (by omega) h)
  by_cases hex : ∃ k : Fin r, b ⟨2 * k.1 + 1, by omega⟩ = true
  · classical
    let hex' : ∃ k : ℕ, ∃ _ : k < r, b ⟨2 * k + 1, by omega⟩ = true :=
      let ⟨k, hk⟩ := hex; ⟨k.1, k.2, hk⟩
    let p := Nat.find hex'; obtain ⟨hp_lt, hp_spec⟩ := Nat.find_spec hex'
    refine ⟨p, hp_lt.le, hb0, hbm, fun k hk ↦ ?_, fun k hpk hk ↦ ?_⟩
    · have h1 := Bool.eq_false_iff.mpr fun h ↦ Nat.find_min hex' hk ⟨by omega, h⟩
      have hnek := hne k (by omega)
      exact ⟨h1, by revert h1 hnek; cases b ⟨2 * k + 2, by omega⟩ <;> simp⟩
    · have h1 := hmono p k hpk hp_lt hk hp_spec; have hnek := hne k (by omega)
      exact ⟨h1, by revert h1 hnek; cases b ⟨2 * k + 2, by omega⟩ <;> simp⟩
  · push Not at hex
    refine ⟨r, le_rfl, hb0, hbm, fun k hk ↦ ?_, fun k hpk hk ↦ by omega⟩
    have h1 := Bool.eq_false_iff.mpr (hex ⟨k, hk⟩); have hnek := hne k (by omega)
    exact ⟨h1, by revert h1 hnek; cases b ⟨2 * k + 2, by omega⟩ <;> simp⟩

lemma local_of_mFence_transition {m : ℕ} (hev : Even m) (hm2 : 2 ≤ m) {b : Fin m → Bool}
    (hb0 : b ⟨0, by omega⟩ = true) (hbm : b ⟨m - 1, by omega⟩ = true)
    {p : ℕ} (hp : p ≤ (m - 2) / 2)
    (hlt : ∀ k : ℕ, (hk : k < p) →
      b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true)
    (hge : ∀ k : ℕ, p ≤ k → (hk : k < (m - 2) / 2) →
      b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false) :
    b ⟨0, by omega⟩ = true ∧ b ⟨m - 1, by omega⟩ = true ∧
    (∀ k : ℕ, (hk : 2 * k + 1 < m) → b ⟨2 * k, by omega⟩ = true ∨ b ⟨2 * k + 1, hk⟩ = true) ∧
    (∀ k : ℕ, (hk : 2 * k + 2 < m) → b ⟨2 * k + 1, by omega⟩ ≠ b ⟨2 * k + 2, hk⟩) := by
  obtain ⟨r0, hr0⟩ := hev; set r := (m - 2) / 2
  refine ⟨hb0, hbm, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk0; · exact .inl hb0
    by_cases hkr : k = r
    · exact .inr ((Fin.ext (by dsimp; omega) :
        (⟨2 * k + 1, hk⟩ : Fin m) = ⟨m - 1, by omega⟩) ▸ hbm)
    · by_cases hjp : k - 1 < p
      · exact .inl ((Fin.ext (by dsimp; omega) :
          (⟨2 * k, by omega⟩ : Fin m) = ⟨2 * (k - 1) + 2, by omega⟩) ▸ (hlt (k - 1) hjp).2)
      · exact .inr (hge k (by omega) (by omega)).1
  · by_cases hkp : k < p
    · obtain ⟨h1, h2⟩ := hlt k hkp; simp [h1, h2]
    · obtain ⟨h1, h2⟩ := hge k (by omega) (by omega); simp [h1, h2]

/-- On an `M`-fence representation `(e, v)`, `IsAdmissibleOn N Z` corresponds to the `m / 2`
transition sequences `⟨1(01)^p(10)^q 1⟩` (`p ≤ (m - 2) / 2`). -/
theorem isAdmissibleOn_mFence_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hF : IsFence N Z) (hev : Even Z.edgeCount) (hm2 : 2 ≤ Z.edgeCount)
    {e : Fin Z.edgeCount ≃ Z.edgeSet} {v : Fin (Z.edgeCount + 1) → V}
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))
    (b : Fin Z.edgeCount → Bool) :
    IsAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      ∃ p : ℕ, ∃ _ : p ≤ (Z.edgeCount - 2) / 2,
        b ⟨0, by omega⟩ = true ∧ b ⟨Z.edgeCount - 1, by omega⟩ = true ∧
        (∀ k : ℕ, (hk : k < p) →
          b ⟨2 * k + 1, by omega⟩ = false ∧ b ⟨2 * k + 2, by omega⟩ = true) ∧
        (∀ k : ℕ, p ≤ k → (hk : k < (Z.edgeCount - 2) / 2) →
          b ⟨2 * k + 1, by omega⟩ = true ∧ b ⟨2 * k + 2, by omega⟩ = false) := by
  have hchain := chain_of_tfRep he0 he1
  obtain ⟨hadj, -⟩ := hN.fence_adj_and_deg_iff hF e hchain
  rw [isAdmissibleOn_iff_aAdmissibleOn_and_head_xor,
    hN.isAAdmissibleOn_fence_iff_bitSeq hF e hchain]
  have hm_lt : Z.edgeCount - 1 < Z.edgeCount := Nat.sub_lt (by omega) Nat.one_pos
  have hlocal_iff :
      ((b ⟨0, hF.one_le_edgeCount⟩ = true ∧
        b ⟨Z.edgeCount - 1, Nat.sub_lt hF.one_le_edgeCount Nat.one_pos⟩ = true ∧
        ∀ i : ℕ, (hi : i + 1 < Z.edgeCount) →
          b ⟨i, Nat.lt_of_succ_lt hi⟩ = true ∨ b ⟨i + 1, hi⟩ = true) ∧
        ∀ d₁ ∈ Z.edgeSet, ∀ d₂ ∈ Z.edgeSet, d₁ ≠ d₂ → d₁.2 = d₂.2 →
          (d₁ ∈ ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
            d₂ ∉ ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)))) ↔
      (b ⟨0, by omega⟩ = true ∧ b ⟨Z.edgeCount - 1, hm_lt⟩ = true ∧
        (∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
          b ⟨2 * k, by omega⟩ = true ∨ b ⟨2 * k + 1, hk⟩ = true) ∧
        ∀ k : ℕ, (hk : 2 * k + 2 < Z.edgeCount) →
          b ⟨2 * k + 1, by omega⟩ ≠ b ⟨2 * k + 2, hk⟩) := by
    constructor
    · rintro ⟨⟨hb0, hbl, hcons⟩, hxor⟩
      refine ⟨hb0, hbl, fun k hk ↦ hcons (2 * k) hk, fun k hk ↦ ?_⟩
      have hx := hxor (e ⟨2 * k + 1, by omega⟩).1 (e _).2 (e ⟨2 * k + 2, hk⟩).1 (e _).2
        (fun h ↦ by have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at hv; omega)
        (by rw [he1 k (by omega), show (⟨2 * k + 2, hk⟩ : Fin Z.edgeCount) =
              ⟨2 * (k + 1), by omega⟩ from Fin.ext (by dsimp; omega), he0 (k + 1) (by omega)]
            dsimp; exact congrArg v (Fin.ext (by dsimp; omega)))
      rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff] at hx
      revert hx; cases b ⟨2 * k + 1, by omega⟩ <;> cases b ⟨2 * k + 2, hk⟩ <;> simp
    · rintro ⟨hb0, hbl, hor, hne_k⟩
      refine ⟨⟨hb0, hbl, fun i hi ↦ ?_⟩, fun d₁ hd₁ d₂ hd₂ hne hh ↦ ?_⟩
      · rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · simpa [two_mul] using hor k (by omega)
        · have hk := hne_k k hi
          revert hk; cases b ⟨2 * k + 1, _⟩ <;> cases b ⟨2 * k + 1 + 1, hi⟩ <;> simp
      · obtain ⟨i, hi⟩ := e.surjective ⟨d₁, hd₁⟩; obtain ⟨j, hj⟩ := e.surjective ⟨d₂, hd₂⟩
        have hd₁i : d₁ = (e i).1 := (congrArg Subtype.val hi).symm
        have hd₂j : d₂ = (e j).1 := (congrArg Subtype.val hj).symm
        rw [hd₁i, hd₂j] at hne hh ⊢
        rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff]
        have hadj_ij := (hadj i j).mp ⟨hne, .inr hh⟩
        have hstep : ∀ a b_idx : Fin Z.edgeCount, a.1 + 1 = b_idx.1 →
            (e a).1.2 = (e b_idx).1.2 → b a ≠ b b_idx := fun a b_idx hab hhead ↦ by
          rcases Nat.even_or_odd a.1 with ⟨k, hk⟩ | ⟨k, hk⟩
          · exfalso
            have ha_eq : a = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
            have hb_eq : b_idx = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hta : (e a).1.1 = (e b_idx).1.1 := by
              have h0 := he0 k (by omega); have h1 := he1 k (by omega)
              exact ((congrArg (fun x ↦ (e x).1.1) ha_eq).trans (congrArg Prod.fst h0)).trans
                (((congrArg (fun x ↦ (e x).1.1) hb_eq).trans (congrArg Prod.fst h1)).symm)
            exact (e.injective (Subtype.ext (Prod.ext hta hhead)) |> congrArg Fin.val) |>
              fun hv ↦ by omega
          · have hk2 : 2 * k + 2 < Z.edgeCount := by have := b_idx.2; omega
            have ha_eq : a = ⟨2 * k + 1, by omega⟩ := Fin.ext hk
            have hb_eq : b_idx = ⟨2 * k + 2, hk2⟩ := Fin.ext (by dsimp; omega)
            have hne' := hne_k k hk2
            have ha_b : b a = b ⟨2 * k + 1, by omega⟩ := congrArg b ha_eq
            have hb_b : b b_idx = b ⟨2 * k + 2, hk2⟩ := congrArg b hb_eq
            exact ha_b ▸ hb_b ▸ hne'
        rcases hadj_ij with h1 | h2
        · have hne_b := hstep i j h1 hh; revert hne_b; cases b i <;> cases b j <;> simp
        · have hne_b := (hstep j i h2 hh.symm).symm
          revert hne_b; cases b i <;> cases b j <;> simp
  rw [hlocal_iff]
  exact ⟨fun ⟨hb0, hbm, hor, hne⟩ ↦ mFence_transition_of_local hev hm2 hb0 hbm hor hne,
    fun ⟨p, hp, hb0, hbm, hlt, hge⟩ ↦ local_of_mFence_transition hev hm2 hb0 hbm hp hlt hge⟩

lemma chain_of_crownRep {Z : Subdigraph N} (hev : Even Z.edgeCount)
    (hm4 : 4 ≤ Z.edgeCount) {e : Fin Z.edgeCount ≃ Z.edgeSet}
    {v : Fin (Z.edgeCount + 1) → V}
    (hclose : v ⟨Z.edgeCount, Nat.lt_succ_self _⟩ = v ⟨0, Nat.zero_lt_succ _⟩)
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩)) :
    ∀ i : Fin Z.edgeCount,
      AreZigZagAdj (e i).1 (e ⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩).1 := by
  obtain ⟨r, hr⟩ := hev
  intro i
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at hv
    by_cases hlt : i.1 + 1 < Z.edgeCount
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show i.1 + 1 = Z.edgeCount by omega, Nat.mod_self] at hv; omega
  · rcases Nat.even_or_odd i.1 with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have hlt1 : 2 * k + 1 < Z.edgeCount := by omega
      have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
      have hn_eq : (⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩ : Fin Z.edgeCount) =
          ⟨2 * k + 1, hlt1⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hl : (e ⟨2 * k, by omega⟩).1.1 = (e ⟨2 * k + 1, hlt1⟩).1.1 := by
        rw [he0 k (by omega), he1 k hlt1]
      rwa [← hi_eq, ← hn_eq] at hl
    · right
      have hlt1 : 2 * k + 1 < Z.edgeCount := by omega
      have hi_eq : i = ⟨2 * k + 1, hlt1⟩ := Fin.ext hk
      by_cases hlt : i.1 + 1 < Z.edgeCount
      · have hn_eq : (⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩ : Fin Z.edgeCount) =
            ⟨2 * (k + 1), by omega⟩ := Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega)
        have hl : (e ⟨2 * k + 1, hlt1⟩).1.2 = (e ⟨2 * (k + 1), by omega⟩).1.2 := by
          rw [he1 k hlt1, he0 (k + 1) (by omega)]
          dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
        rwa [← hi_eq, ← hn_eq] at hl
      · have hn_eq : (⟨(i.1 + 1) % Z.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩ : Fin Z.edgeCount) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [show i.1 + 1 = Z.edgeCount by omega, Nat.mod_self])
        have hl : (e ⟨2 * k + 1, hlt1⟩).1.2 = (e ⟨0, by omega⟩).1.2 := by
          rw [he1 k hlt1, he0 0 (by omega)]; dsimp
          exact (congrArg v (Fin.ext (by dsimp; omega) :
            (⟨2 * k + 2, _⟩ : Fin (Z.edgeCount + 1)) = ⟨Z.edgeCount, _⟩)).trans hclose
        rwa [← hi_eq, ← hn_eq] at hl

/-- On a crown representation `(e, v)`, `IsAdmissibleOn N Z` corresponds to the two alternating
sequences `b i = decide (Even i.1)` and `b i = decide (Odd i.1)`. -/
theorem isAdmissibleOn_crown_iff_bitSeq (hN : IsRootedBinaryPhylogeneticNetwork N)
    {Z : Subdigraph N} (hC : IsCrown N Z)
    {e : Fin Z.edgeCount ≃ Z.edgeSet} {v : Fin (Z.edgeCount + 1) → V}
    (hclose : v ⟨Z.edgeCount, Nat.lt_succ_self _⟩ = v ⟨0, Nat.zero_lt_succ _⟩)
    (he0 : ∀ k, (hk : 2 * k < Z.edgeCount) →
      (e ⟨2 * k, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k, by omega⟩))
    (he1 : ∀ k, (hk : 2 * k + 1 < Z.edgeCount) →
      (e ⟨2 * k + 1, hk⟩).1 = (v ⟨2 * k + 1, by omega⟩, v ⟨2 * k + 2, by omega⟩))
    (b : Fin Z.edgeCount → Bool) :
    IsAdmissibleOn N Z ((bitSeqEquivEdgeSubset e b).1 : Set (V × V)) ↔
      (∀ i : Fin Z.edgeCount, b i = decide (Even i.1)) ∨
        (∀ i : Fin Z.edgeCount, b i = decide (Odd i.1)) := by
  obtain ⟨r, hr⟩ := hC.2.1; have hm4 : 4 ≤ Z.edgeCount := hC.2.2.1
  have hchain := chain_of_crownRep ⟨r, hr⟩ hm4 hclose he0 he1
  have hadj := hN.crown_adj_iff hC e hchain
  rw [isAdmissibleOn_iff_aAdmissibleOn_and_head_xor,
    hN.isAAdmissibleOn_crown_iff_bitSeq hC e hchain]
  constructor
  · rintro ⟨hcons, hxor⟩
    have hne_head : ∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
        b ⟨2 * k + 1, hk⟩ ≠
          b ⟨(2 * k + 2) % Z.edgeCount, Nat.mod_lt _ (by omega)⟩ := fun k hk ↦ by
      let j₁ : Fin Z.edgeCount := ⟨2 * k + 1, hk⟩
      let j₂ : Fin Z.edgeCount := ⟨(2 * k + 2) % Z.edgeCount, Nat.mod_lt _ (by omega)⟩
      have hne_j : (e j₁).1 ≠ (e j₂).1 := fun h ↦ by
        have hv := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp [j₁, j₂] at hv
        by_cases hlt : 2 * k + 2 < Z.edgeCount
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show 2 * k + 2 = Z.edgeCount by omega, Nat.mod_self] at hv; omega
      have hhead_j : (e j₁).1.2 = (e j₂).1.2 := by
        dsimp [j₁, j₂]; rw [he1 k hk]
        by_cases hlt : 2 * k + 2 < Z.edgeCount
        · rw [show (⟨(2 * k + 2) % Z.edgeCount, _⟩ : Fin Z.edgeCount) =
              ⟨2 * (k + 1), by omega⟩ from Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hlt]; omega),
            he0 (k + 1) (by omega)]; dsimp; exact congrArg v (Fin.ext (by dsimp; omega))
        · rw [show (⟨(2 * k + 2) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = ⟨0, by omega⟩ from
              Fin.ext (by dsimp; rw [show 2 * k + 2 = Z.edgeCount by omega, Nat.mod_self]),
            he0 0 (by omega)]; dsimp
          exact (congrArg v (Fin.ext (by dsimp; omega) :
            (⟨2 * k + 2, _⟩ : Fin (Z.edgeCount + 1)) = ⟨Z.edgeCount, _⟩)).trans hclose
      have hx := hxor (e j₁).1 (e j₁).2 (e j₂).1 (e j₂).2 hne_j hhead_j
      rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff] at hx
      revert hx; cases b j₁ <;> cases b j₂ <;> simp
    have hno_tt : ¬ ∃ k : ℕ, ∃ hk : 2 * k + 1 < Z.edgeCount,
        b ⟨2 * k, by omega⟩ = true ∧ b ⟨2 * k + 1, hk⟩ = true := by
      rintro ⟨k₀, hk₀, ht0, ht1⟩
      have hk₀_lt : k₀ < r := by omega
      have hprop : ∀ t : ℕ, ∃ hk : 2 * ((k₀ + t) % r) + 1 < Z.edgeCount,
          b ⟨2 * ((k₀ + t) % r) + 1, hk⟩ = true := fun t ↦ by
        induction t with
        | zero =>
          have hq : (k₀ + 0) % r = k₀ := by rw [Nat.add_zero, Nat.mod_eq_of_lt hk₀_lt]
          refine ⟨by omega, ?_⟩
          exact (Fin.ext (by dsimp; exact congrArg (fun x ↦ 2 * x + 1) hq) :
            (⟨2 * ((k₀ + 0) % r) + 1, by omega⟩ : Fin Z.edgeCount) = ⟨2 * k₀ + 1, hk₀⟩) ▸ ht1
        | succ t ih =>
          obtain ⟨hq1, ih'⟩ := ih
          set q := (k₀ + t) % r
          have hq_lt : q < r := Nat.mod_lt _ (by omega)
          have hneq := hne_head q hq1
          have hfalse : b ⟨(2 * q + 2) % Z.edgeCount, Nat.mod_lt _ (by omega)⟩ = false := by
            revert ih' hneq
            cases b ⟨2 * q + 1, hq1⟩ <;> cases b ⟨(2 * q + 2) % Z.edgeCount, _⟩ <;> simp
          set q' := (k₀ + (t + 1)) % r
          have hq'_lt : q' < r := Nat.mod_lt _ (by omega)
          have hq'_mod : (2 * q + 2) % Z.edgeCount = 2 * q' := by
            have hstep : k₀ + (t + 1) = k₀ + t + 1 := by omega
            have hq'_step : q' = (q + 1) % r := by
              dsimp [q', q]; rw [hstep, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < r by omega)]
            by_cases hqr : q + 1 = r
            · have hq'0 : q' = 0 := by rw [hq'_step, hqr, Nat.mod_self]
              rw [hq'0, show 2 * q + 2 = Z.edgeCount by omega, Nat.mod_self]
            · have hq's : q' = q + 1 := by rw [hq'_step, Nat.mod_eq_of_lt (by omega)]
              rw [hq's, Nat.mod_eq_of_lt (by omega)]; omega
          have hfalse' : b ⟨2 * q', by omega⟩ = false := by
            rwa [show (⟨2 * q', _⟩ : Fin Z.edgeCount) = ⟨(2 * q + 2) % Z.edgeCount, _⟩ from
              Fin.ext hq'_mod.symm]
          have hc := (hcons ⟨2 * q', by omega⟩).resolve_left (by simp [hfalse'])
          refine ⟨by omega, ?_⟩
          rwa [show (⟨2 * q' + 1, _⟩ : Fin Z.edgeCount) =
            ⟨(2 * q' + 1) % Z.edgeCount, _⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega)).symm]
      obtain ⟨hqL1, hlast'⟩ := hprop (r - 1)
      set qL := (k₀ + (r - 1)) % r
      have hqL_lt : qL < r := Nat.mod_lt _ (by omega)
      have hmod_r1 : qL = if k₀ = 0 then r - 1 else k₀ - 1 := by
        dsimp [qL]; by_cases hk0 : k₀ = 0
        · simp [hk0]
        · rw [show k₀ + (r - 1) = (k₀ - 1) + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim]
      have h2k0 : (2 * qL + 2) % Z.edgeCount = 2 * k₀ := by
        rw [hmod_r1]; split_ifs with hk0
        · rw [hk0, show 2 * (r - 1) + 2 = Z.edgeCount by omega, Nat.mod_self]
        · rw [show 2 * (k₀ - 1) + 2 = 2 * k₀ by omega, Nat.mod_eq_of_lt (by omega)]
      have hlt_0 : 2 * k₀ < Z.edgeCount := by omega
      have ht0_mod : b ⟨(2 * qL + 2) % Z.edgeCount, Nat.mod_lt _ (by omega)⟩ = true := by
        rwa [show (⟨(2 * qL + 2) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = ⟨2 * k₀, hlt_0⟩ from
          Fin.ext h2k0]
      exact hne_head qL hqL1 (hlast'.trans ht0_mod.symm)
    have hpair_ne : ∀ k : ℕ, (hk : 2 * k + 1 < Z.edgeCount) →
        b ⟨2 * k, by omega⟩ ≠ b ⟨2 * k + 1, hk⟩ := fun k hk ↦ by
      have hc := hcons ⟨2 * k, by omega⟩
      rw [show (⟨(2 * k + 1) % Z.edgeCount, _⟩ : Fin Z.edgeCount) = ⟨2 * k + 1, hk⟩ from
        Fin.ext (Nat.mod_eq_of_lt hk)] at hc
      have hnt : ¬ (b ⟨2 * k, by omega⟩ = true ∧ b ⟨2 * k + 1, hk⟩ = true) :=
        fun h ↦ hno_tt ⟨k, hk, h.1, h.2⟩
      revert hc hnt; cases b ⟨2 * k, by omega⟩ <;> cases b ⟨2 * k + 1, hk⟩ <;> simp
    by_cases hb0 : b ⟨0, by omega⟩ = true
    · left
      have hev_k : ∀ k : ℕ, (hk : k < r) →
          b ⟨2 * k, by omega⟩ = true ∧ b ⟨2 * k + 1, by omega⟩ = false := fun k ↦ by
        induction k with
        | zero =>
          intro hk; have hp := hpair_ne 0 (by omega)
          exact ⟨hb0, by revert hb0 hp; cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> simp⟩
        | succ k ih =>
          intro hk; obtain ⟨-, hk1⟩ := ih (by omega)
          have hnh := hne_head k (by omega)
          have hk2 : b ⟨2 * (k + 1), by omega⟩ = true := by
            rw [show (⟨(2 * k + 2) % Z.edgeCount, _⟩ : Fin Z.edgeCount) =
                ⟨2 * (k + 1), by omega⟩ from
                Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)] at hnh
            revert hk1 hnh
            cases b ⟨2 * k + 1, by omega⟩ <;> cases b ⟨2 * (k + 1), by omega⟩ <;> simp
          have hp := hpair_ne (k + 1) (by omega)
          exact ⟨hk2, by
            revert hk2 hp
            cases b ⟨2 * (k + 1), by omega⟩ <;> cases b ⟨2 * (k + 1) + 1, by omega⟩ <;> simp⟩
      intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show (⟨k + k, hi⟩ : Fin Z.edgeCount) = ⟨2 * k, by omega⟩ from
            Fin.ext (by dsimp; omega),
          (hev_k k (by omega)).1, decide_eq_true ⟨k, two_mul k⟩]
      · rw [(hev_k k (by omega)).2, decide_eq_false (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
    · right
      rw [Bool.not_eq_true] at hb0
      have hodd_k : ∀ k : ℕ, (hk : k < r) →
          b ⟨2 * k, by omega⟩ = false ∧ b ⟨2 * k + 1, by omega⟩ = true := fun k ↦ by
        induction k with
        | zero =>
          intro hk; have hp := hpair_ne 0 (by omega)
          exact ⟨hb0, by revert hb0 hp; cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> simp⟩
        | succ k ih =>
          intro hk; obtain ⟨-, hk1⟩ := ih (by omega)
          have hnh := hne_head k (by omega)
          have hk2 : b ⟨2 * (k + 1), by omega⟩ = false := by
            rw [show (⟨(2 * k + 2) % Z.edgeCount, _⟩ : Fin Z.edgeCount) =
                ⟨2 * (k + 1), by omega⟩ from
                Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)] at hnh
            revert hk1 hnh
            cases b ⟨2 * k + 1, by omega⟩ <;> cases b ⟨2 * (k + 1), by omega⟩ <;> simp
          have hp := hpair_ne (k + 1) (by omega)
          exact ⟨hk2, by
            revert hk2 hp
            cases b ⟨2 * (k + 1), by omega⟩ <;> cases b ⟨2 * (k + 1) + 1, by omega⟩ <;> simp⟩
      intro ⟨i, hi⟩; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hkf : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
        simpa [hkf] using (Fin.ext (by dsimp; omega) :
          (⟨2 * k, by omega⟩ : Fin Z.edgeCount) = ⟨k + k, hi⟩) ▸ (hodd_k k (by omega)).1
      · rw [(hodd_k k (by omega)).2, decide_eq_true ⟨k, rfl⟩]
  · intro hb_alt
    have hnext_ev : ∀ i : Fin Z.edgeCount,
        Even ((i.1 + 1) % Z.edgeCount) ↔ ¬ Even i.1 := fun i ↦ by
      by_cases hlt : i.1 + 1 < Z.edgeCount
      · rw [Nat.mod_eq_of_lt hlt, Nat.even_add_one]
      · rw [show i.1 + 1 = Z.edgeCount by omega, Nat.mod_self]; simp only [Even.zero, true_iff]
        rintro ⟨k, hk⟩; omega
    refine ⟨fun i ↦ ?_, fun d₁ hd₁ d₂ hd₂ hne hh ↦ ?_⟩
    · rcases hb_alt with hev_b | hodd_b
      · rw [hev_b, hev_b]; by_cases hi : Even i.1
        · exact .inl (decide_eq_true hi)
        · exact .inr (decide_eq_true ((hnext_ev i).mpr hi))
      · rw [hodd_b, hodd_b]; by_cases hi : Odd i.1
        · exact .inl (decide_eq_true hi)
        · exact .inr (decide_eq_true (Nat.not_even_iff_odd.mp
            (mt (hnext_ev i).mp (not_not.mpr (Nat.not_odd_iff_even.mp hi)))))
    · obtain ⟨i, hi⟩ := e.surjective ⟨d₁, hd₁⟩; obtain ⟨j, hj⟩ := e.surjective ⟨d₂, hd₂⟩
      have hd₁i : d₁ = (e i).1 := (congrArg Subtype.val hi).symm
      have hd₂j : d₂ = (e j).1 := (congrArg Subtype.val hj).symm
      rw [hd₁i, hd₂j] at hne hh ⊢
      rw [mem_coe_bitSeqEquivEdgeSubset_iff, mem_coe_bitSeqEquivEdgeSubset_iff]
      have hpar_diff : Even i.1 ↔ ¬ Even j.1 := by
        rcases (hadj i j).mp ⟨hne, .inr hh⟩ with h1 | h2
        · rw [← h1, hnext_ev i]; tauto
        · rw [← h2, hnext_ev j]
      rcases hb_alt with hev_b | hodd_b
      · rw [hev_b i, hev_b j]
        by_cases hevi : Even i.1 <;> simp [hevi, hpar_diff.mp, mt hpar_diff.mpr]
      · rw [hodd_b i, hodd_b j]
        simp only [← Nat.not_even_iff_odd]
        by_cases hevi : Even i.1 <;> simp [hevi, hpar_diff.mp, mt hpar_diff.mpr]

lemma sum_fin_two_mul : ∀ (r : ℕ) (f : Fin (2 * r) → ℕ),
    ∑ i : Fin (2 * r), f i = ∑ k : Fin r, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩)
  | 0, _ => by simp
  | r + 1, f => by
    let e : Fin ((2 * r + 1) + 1) ≃ Fin (2 * (r + 1)) := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      sum_fin_two_mul r _, add_assoc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_ <;>
      exact congrArg₂ (· + ·) (congrArg f (Fin.ext (by simp [e])))
        (congrArg f (Fin.ext (by simp [e])))

lemma pair_sum_ge_and_eq {m r : ℕ} (b : Fin m → Bool) (f g : Fin r → Fin m)
    (hor : ∀ k : Fin r, b (f k) = true ∨ b (g k) = true) :
    r ≤ ∑ k : Fin r, ((if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0)) ∧
      ((∑ k : Fin r, ((if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0))) =
        r → ∀ k : Fin r, b (f k) ≠ b (g k)) := by
  have hge : ∀ k ∈ (Finset.univ : Finset (Fin r)),
      1 ≤ (if b (f k) = true then 1 else 0) + (if b (g k) = true then 1 else 0) := fun k _ ↦ by
    rcases hor k with h | h <;> simp [h]
  refine ⟨by simpa using Finset.sum_le_sum hge, fun heq k ↦ ?_⟩
  have hk := (Finset.sum_eq_sum_iff_of_le hge).mp
    (by simpa [Finset.sum_const] using heq.symm) k (Finset.mem_univ k)
  revert hk; cases b (f k) <;> cases b (g k) <;> simp

lemma bool_ne_of_true {a b : Bool} (ha : a = true) (hne : a ≠ b) : b = false := by
  revert ha hne; cases a <;> cases b <;> simp

lemma card_evenSeq :
    ∀ m : ℕ, (Finset.univ.filter fun i : Fin m ↦ decide (Even i.1) = true).card = (m + 1) / 2
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    have ih := card_evenSeq r
    simp only [Finset.card_filter] at ih ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin r, if decide (Even i.1) = true then 1 else 0) = (r + 1) / 2 := by
      simpa using ih
    simp only [Fin.val_castSucc, Fin.val_last, decide_eq_true_eq] at hsum ⊢
    by_cases hr : Even r
    · have hnr : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using hr
      simp only [hr, hnr, ↓reduceIte]; omega
    · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
      simp only [hr, hr1, ↓reduceIte]; omega


end IsRootedBinaryPhylogeneticNetwork
end TrailAdmissibility
end Papers.arxiv_2505_11947
