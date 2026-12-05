module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.CliqueClassification
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples
import Mathlib.Tactic.FinCases

/-!
# Structural `T`-Triangle Extension Lemmas

This module proves structural extension lemmas for Section 3.1 (`thm:clique_classification`)
and Section 3.2 (`thm:K4-e` and `thm:forbidden`) of `arXiv:2512.10177v1`:
- `tTriangle_neighbor_parts_decomp`: explicit multiset classification of every neighbor `P` of a
  `T`-triangle `{P₁, P₂, P₃}` in `bellGraph G k`;
- `tTriangle_common_neighbors_not_adj`: two distinct common neighbors of a `T`-triangle are never
  adjacent in `bellGraph G k`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset, Cardinality, and Partition Helpers -/

private theorem pairwise_disjoint_cons {α : Type*} [GeneralizedBooleanAlgebra α]
    {a : α} {m : Multiset α} :
    (a ::ₘ m).Pairwise Disjoint ↔ m.Pairwise Disjoint ∧ ∀ b ∈ m, Disjoint a b := by
  constructor
  · rintro ⟨l, hl, hp⟩
    have ha : a ∈ l := Multiset.mem_coe.mp (hl ▸ Multiset.mem_cons_self a m)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    rw [List.pairwise_append] at hp; obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    rw [List.pairwise_cons] at hp₂
    have hm : m = ↑(l₁ ++ l₂) := by
      classical
      refine (Multiset.cons_inj_right a).mp ?_
      calc
        a ::ₘ m = ↑(l₁ ++ a :: l₂) := hl
        _ = ↑l₁ + a ::ₘ ↑l₂ := by rw [← Multiset.coe_add, ← Multiset.cons_coe]
        _ = a ::ₘ (↑l₁ + ↑l₂) := Multiset.add_cons a _ _
        _ = a ::ₘ ↑(l₁ ++ l₂) := by rw [Multiset.coe_add]
    subst hm
    refine ⟨⟨l₁ ++ l₂, rfl, List.pairwise_append.mpr ⟨hp₁, hp₂.2,
      fun x hx y hy ↦ hp₁₂ x hx y (List.mem_cons_of_mem a hy)⟩⟩, fun b hb ↦ ?_⟩
    rcases List.mem_append.mp (Multiset.mem_coe.mp hb) with hb | hb
    · exact (hp₁₂ b hb a List.mem_cons_self).symm
    · exact hp₂.1 b hb
  · rintro ⟨⟨l, rfl, hp⟩, hdisj⟩
    exact ⟨a :: l, rfl, List.pairwise_cons.mpr ⟨fun b hb ↦ hdisj b (Multiset.mem_coe.mpr hb), hp⟩⟩

private theorem pairwise_disjoint_of_add_right {α : Type*} [GeneralizedBooleanAlgebra α]
    {A B : Multiset α} (h : (A + B).Pairwise Disjoint) : B.Pairwise Disjoint := by
  induction A using Multiset.induction_on with
  | empty => simpa using h
  | cons a s ih =>
    rw [Multiset.cons_add] at h
    exact ih (pairwise_disjoint_cons.mp h).1

private def replaceParts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) {L₀ R : Multiset (Set V)} (l₁ : List (Set V))
    (hP : P.parts = L₀ + R) (hcard : l₁.length = L₀.card) (hl₁ : l₁.Pairwise Disjoint)
    (hdisj : ∀ a ∈ l₁, ∀ s ∈ R, Disjoint a s)
    (hcov : ∀ v : V, (∃ s ∈ R, v ∈ s) ∨ ∃ a ∈ l₁, v ∈ a)
    (hind : ∀ a ∈ l₁, G.IsIndepSet a) : StablePartition G k where
  parts := (l₁ : Multiset (Set V)) + R
  card_parts := by
    have hc := P.card_parts
    rw [hP, Multiset.card_add] at hc
    rw [Multiset.card_add, Multiset.coe_card, hcard, hc]
  pairwise_disjoint := by
    obtain ⟨lR, rfl, hplR⟩ := pairwise_disjoint_of_add_right (hP ▸ P.pairwise_disjoint)
    exact ⟨l₁ ++ lR, by simp, List.pairwise_append.mpr
      ⟨hl₁, hplR, fun a ha b hb ↦ hdisj a ha b (Multiset.mem_coe.mpr hb)⟩⟩
  exists_mem v := by
    rcases hcov v with ⟨s, hs, hv⟩ | ⟨a, ha, hv⟩
    · exact ⟨s, Multiset.mem_add.mpr (Or.inr hs), hv⟩
    · exact ⟨a, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr ha)), hv⟩
  isIndepSet_of_mem s hs := by
    rcases Multiset.mem_add.mp hs with hs | hs
    · exact hind s (Multiset.mem_coe.mp hs)
    · exact P.isIndepSet_of_mem (hP ▸ Multiset.mem_add.mpr (Or.inr hs))

private theorem encard_cases_nonempty {α : Type*} {s : Set α} (hs : s.Nonempty) :
    s.encard = 1 ∨ s.encard = 2 ∨ s.encard = 3 ∨ s.encard = 4 ∨ 5 ≤ s.encard := by
  cases h : s.encard with
  | top => exact Or.inr (Or.inr (Or.inr (Or.inr le_top)))
  | coe n =>
    have hn : n ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.cast_zero] at h
      exact hs.ne_empty (Set.encard_eq_zero.mp h)
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with
      rfl | rfl | rfl | rfl | h5
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.cast_le.mpr h5))))

private theorem sdiff_singleton_encard_three {α : Type*} {K : Set α} (h4 : K.encard = 4)
    {P : α} (hP : P ∈ K) : (K \ {P}).encard = 3 := by
  have hadd := Set.encard_sdiff_singleton_add_one hP
  rw [h4] at hadd
  cases h : (K \ {P}).encard with
  | top => simp [h] at hadd
  | coe n =>
    rw [h] at hadd
    have hn : n + 1 = 4 := by exact_mod_cast hadd
    rw [show n = 3 by omega]; rfl

private theorem subset_encard_three_of_encard_four {α : Type*} {K T : Set α}
    (h4 : K.encard = 4) (hTK : T ⊆ K) (hT3 : T.encard = 3) :
    ∃ P ∈ K, T = K \ {P} := by
  have hdiff : (K \ T).encard = 1 := by
    have hadd := Set.encard_sdiff_add_encard_of_subset hTK
    rw [hT3, h4] at hadd
    cases hd : (K \ T).encard with
    | top => simp [hd] at hadd
    | coe n =>
      rw [hd] at hadd
      have hn : n + 3 = 4 := by exact_mod_cast hadd
      rw [show n = 1 by omega]; rfl
  obtain ⟨P, hPs⟩ := Set.encard_eq_one.mp hdiff
  refine ⟨P, (hPs.symm.subset rfl).1, Set.ext fun Q ↦ ⟨fun hQ ↦ ⟨hTK hQ, fun hQP ↦ ?_⟩,
    fun ⟨hQK, hQP⟩ ↦ by_contra fun hQT ↦ hQP (Set.mem_singleton_iff.mp (hPs ▸ ⟨hQK, hQT⟩))⟩⟩
  rw [Set.mem_singleton_iff.mp hQP] at hQ
  exact (hPs.symm.subset rfl).2 hQ

private theorem adjAt_pair_empty_of_ne_sing {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u v : V} (huv : u ≠ v) {R : Multiset (Set V)}
    {P_pair P_sing Q : StablePartition G k}
    (hpair : P_pair.parts = ({u, v} : Set V) ::ₘ ∅ ::ₘ R)
    (hsing : P_sing.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ R)
    (hu : AdjAt G k u P_pair Q) (hne2 : Q ≠ P_sing) :
    ∃ (A : Set V) (R' : Multiset (Set V)), A.Nonempty ∧ R = A ::ₘ R' ∧
      Q.parts = ({v} : Set V) ::ₘ ∅ ::ₘ insert u A ::ₘ R' := by
  obtain ⟨V₁, V₂, R₀, _, hu1, _, hP, hQ⟩ := adjAt_iff_exists_parts.mp hu
  have hpart : P_pair.partOf u = ({u, v} : Set V) :=
    P_pair.partOf_eq_of_mem (hpair ▸ Multiset.mem_cons_self _ _) (Set.mem_insert u {v})
  have hins : insert u V₁ = ({u, v} : Set V) :=
    (P_pair.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert u V₁)).symm.trans
      hpart
  have hV1 : V₁ = {v} := by
    have hdiff := congr_arg (· \ {u}) hins
    rw [Set.insert_sdiff_self_of_notMem hu1, Set.insert_sdiff_self_of_notMem huv] at hdiff
    exact hdiff
  subst hV1
  have hVR : V₂ ::ₘ R₀ = ∅ ::ₘ R :=
    (Multiset.cons_inj_right ({u, v} : Set V)).mp (by rw [← hins, ← hP, hpair])
  have hV2mem : V₂ ∈ (∅ ::ₘ R : Multiset (Set V)) := hVR ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp hV2mem with rfl | hV2R
  · have hR₀ : R₀ = R := (Multiset.cons_inj_right (∅ : Set V)).mp hVR
    have hQeq : Q.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ R := by
      rw [hQ, hR₀, Multiset.cons_swap]; congr 1; ext x; simp
    exact absurd (StablePartition.ext (hQeq.trans hsing.symm)) hne2
  · obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hV2R
    have hV2ne : V₂.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl
      have hR₀ : R₀ = ∅ ::ₘ R' := (Multiset.cons_inj_right (∅ : Set V)).mp hVR
      have hQeq : Q.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ ∅ ::ₘ R' := by
        rw [hQ, hR₀, Multiset.cons_swap]; congr 1; ext x; simp
      exact hne2 (StablePartition.ext (hQeq.trans hsing.symm))
    have hR₀ : R₀ = ∅ ::ₘ R' :=
      (Multiset.cons_inj_right V₂).mp (hVR.trans (Multiset.cons_swap ∅ V₂ R'))
    exact ⟨V₂, R', hV2ne, rfl, by rw [hQ, hR₀, Multiset.cons_swap (insert u V₂) ∅]⟩

private theorem two_parts_triple_cases {V : Type*} {v₁ v₂ v₃ : V}
    {X Y : Set V} (hXT : X ⊆ {v₁, v₂, v₃}) (hYT : Y ⊆ {v₁, v₂, v₃}) (hdisj : Disjoint X Y)
    (hcov : ∀ u ∈ ({v₁, v₂, v₃} : Set V), u ∈ X ∨ u ∈ Y) (R : Multiset (Set V)) :
    X ::ₘ Y ::ₘ R = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∨
    X ::ₘ Y ::ₘ R = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R ∨
    X ::ₘ Y ::ₘ R = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R ∨
    X ::ₘ Y ::ₘ R = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R := by
  have hX : ∀ z, z ∈ X ↔ (z = v₁ ∧ v₁ ∈ X) ∨ (z = v₂ ∧ v₂ ∈ X) ∨ (z = v₃ ∧ v₃ ∈ X) :=
    fun z ↦ ⟨fun hz ↦ by rcases hXT hz with rfl | rfl | rfl <;> simp [hz],
      fun h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h⟩
  have hY : ∀ z, z ∈ Y ↔ (z = v₁ ∧ v₁ ∉ X) ∨ (z = v₂ ∧ v₂ ∉ X) ∨ (z = v₃ ∧ v₃ ∉ X) :=
    fun z ↦ ⟨fun hz ↦ by
      rcases hYT hz with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, Set.disjoint_right.mp hdisj hz⟩
      · exact Or.inr (Or.inl ⟨rfl, Set.disjoint_right.mp hdisj hz⟩)
      · exact Or.inr (Or.inr ⟨rfl, Set.disjoint_right.mp hdisj hz⟩),
      fun h ↦ by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact (hcov z (by simp)).resolve_left h
        · exact (hcov z (by simp)).resolve_left h
        · exact (hcov z (by simp)).resolve_left h⟩
  by_cases h1 : v₁ ∈ X <;> by_cases h2 : v₂ ∈ X <;> by_cases h3 : v₃ ∈ X
  · have eX : X = {v₁, v₂, v₃} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = ∅ := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY]; exact Or.inl rfl
  · have eX : X = {v₁, v₂} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₃} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY, Multiset.cons_swap]; exact Or.inr (Or.inr (Or.inr rfl))
  · have eX : X = {v₁, v₃} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₂} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY, Multiset.cons_swap]; exact Or.inr (Or.inr (Or.inl rfl))
  · have eX : X = {v₁} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₂, v₃} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY]; exact Or.inr (Or.inl rfl)
  · have eX : X = {v₂, v₃} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₁} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY, Multiset.cons_swap]; exact Or.inr (Or.inl rfl)
  · have eX : X = {v₂} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₁, v₃} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY]; exact Or.inr (Or.inr (Or.inl rfl))
  · have eX : X = {v₃} := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₁, v₂} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY]; exact Or.inr (Or.inr (Or.inr rfl))
  · have eX : X = ∅ := Set.ext fun z ↦ by rw [hX z]; simp [h1, h2, h3]
    have eY : Y = {v₁, v₂, v₃} := Set.ext fun z ↦ by rw [hY z]; simp [h1, h2, h3]
    rw [eX, eY, Multiset.cons_swap]; exact Or.inl rfl

/-! ### Structural `T`-Triangle Extension Lemma -/

private theorem restrictTo_ne_of_parts_compl {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ : StablePartition G k} {T A₁ B₁ A₂ B₂ : Set V} {R : Multiset (Set V)}
    (hne : P₁ ≠ P₂) (hA1 : A₁ ⊆ T) (hB1 : B₁ ⊆ T) (hA2 : A₂ ⊆ T) (hB2 : B₂ ⊆ T)
    (hR : ∀ s ∈ R, s ⊆ Tᶜ)
    (hP1 : P₁.parts = A₁ ::ₘ B₁ ::ₘ R) (hP2 : P₂.parts = A₂ ::ₘ B₂ ::ₘ R) :
    P₁.restrictTo T ≠ P₂.restrictTo T := by
  intro heq; apply hne; apply StablePartition.eq_of_forall_partOf_eq; intro u
  by_cases hu : u ∈ T
  · have hsub1 : P₁.partOf u ⊆ T := by
      have hm := P₁.partOf_mem u
      rw [hP1, Multiset.mem_cons, Multiset.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      exacts [hA1, hB1, False.elim (hR _ hm (P₁.mem_partOf_self u) hu)]
    have hsub2 : P₂.partOf u ⊆ T := by
      have hm := P₂.partOf_mem u
      rw [hP2, Multiset.mem_cons, Multiset.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      exacts [hA2, hB2, False.elim (hR _ hm (P₂.mem_partOf_self u) hu)]
    have hmem : P₁.partOf u ∈ P₂.restrictTo T := by
      rw [← heq, StablePartition.restrictTo_def]
      exact Multiset.mem_map.mpr ⟨P₁.partOf u, P₁.partOf_mem u, Set.inter_eq_left.mpr hsub1⟩
    obtain ⟨s, hs, hseq⟩ := Multiset.mem_map.mp (P₂.restrictTo_def T ▸ hmem)
    have hus : u ∈ s := (hseq ▸ P₁.mem_partOf_self u).1
    rw [← P₂.partOf_eq_of_mem hs hus, Set.inter_eq_left.mpr hsub2] at hseq
    exact hseq.symm
  · have hmem1 : P₁.partOf u ∈ R := by
      have hm := P₁.partOf_mem u
      rw [hP1, Multiset.mem_cons, Multiset.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      exacts [False.elim (hu (hA1 (P₁.mem_partOf_self u))),
        False.elim (hu (hB1 (P₁.mem_partOf_self u))), hm]
    exact P₂.partOf_eq_of_mem (hP2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hmem1))
      (P₁.mem_partOf_self u) |>.symm

private theorem tTriangle_partOf_compl_of_parts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ : StablePartition G k} {T A₁ B₁ : Set V} {R : Multiset (Set V)}
    (hA1 : A₁ ⊆ T) (hB1 : B₁ ⊆ T) (hR : ∀ s ∈ R, s ⊆ Tᶜ)
    (hP1 : P₁.parts = A₁ ::ₘ B₁ ::ₘ R) {x : V} (hx : x ∉ T) : P₁.partOf x ⊆ Tᶜ := by
  have hm := P₁.partOf_mem x
  rw [hP1, Multiset.mem_cons, Multiset.mem_cons] at hm
  rcases hm with rfl | rfl | hm
  exacts [False.elim (hx (hA1 (P₁.mem_partOf_self x))),
    False.elim (hx (hB1 (P₁.mem_partOf_self x))), hR _ hm]

private theorem tTriangle_adj_realizer_mem_left {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P : StablePartition G k} {v₁ v₂ v₃ a₁ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    (ha₁ : AdjAt G k a₁ P P₁) (hP2 : (bellGraph G k).Adj P P₂) (hP3 : (bellGraph G k).Adj P P₃) :
    a₁ ∈ ({v₁, v₂, v₃} : Set V) := by
  by_contra ha1T
  set T : Set V := {v₁, v₂, v₃}
  set W : Set V := Tᶜ
  have ha1W : a₁ ∈ W := ha1T
  obtain ⟨R, hR, hcases⟩ := tTriangle_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
  have h12s : ({v₁, v₂} : Set V) ⊆ T := fun x hx ↦ by rcases hx with rfl | rfl <;> simp [T]
  have h13s : ({v₁, v₃} : Set V) ⊆ T := fun x hx ↦ by rcases hx with rfl | rfl <;> simp [T]
  have h23s : ({v₂, v₃} : Set V) ⊆ T := fun x hx ↦ by rcases hx with rfl | rfl <;> simp [T]
  have hpartSub : ∀ S ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)),
      ∃ A B : Set V, A ⊆ T ∧ B ⊆ T ∧ S.parts = A ::ₘ B ::ₘ R := fun S hS ↦ by
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
    · rcases hS with rfl | rfl | rfl
      exacts [⟨{v₁}, {v₂, v₃}, by simp [T], h23s, h1⟩,
        ⟨{v₂}, {v₁, v₃}, by simp [T], h13s, h2⟩, ⟨{v₃}, {v₁, v₂}, by simp [T], h12s, h3⟩]
    · rcases hS with rfl | rfl | rfl
      exacts [⟨{v₁, v₂, v₃}, ∅, Set.Subset.rfl, Set.empty_subset _, h1⟩,
        ⟨{v₁, v₂}, {v₃}, h12s, by simp [T], h2⟩, ⟨{v₁, v₃}, {v₂}, h13s, by simp [T], h3⟩]
    · rcases hS with rfl | rfl | rfl
      exacts [⟨{v₁, v₂}, {v₃}, h12s, by simp [T], h1⟩,
        ⟨{v₁, v₂, v₃}, ∅, Set.Subset.rfl, Set.empty_subset _, h2⟩,
        ⟨{v₂, v₃}, {v₁}, h23s, by simp [T], h3⟩]
    · rcases hS with rfl | rfl | rfl
      exacts [⟨{v₁, v₃}, {v₂}, h13s, by simp [T], h1⟩,
        ⟨{v₂, v₃}, {v₁}, h23s, by simp [T], h2⟩,
        ⟨{v₁, v₂, v₃}, ∅, Set.Subset.rfl, Set.empty_subset _, h3⟩]
  obtain ⟨A₁, B₁, hA1, hB1, hP1parts⟩ := hpartSub P₁ (by simp)
  obtain ⟨A₂, B₂, hA2, hB2, hP2parts⟩ := hpartSub P₂ (by simp)
  obtain ⟨A₃, B₃, hA3, hB3, hP3parts⟩ := hpartSub P₃ (by simp)
  obtain ⟨a₂, ha₂⟩ := bellGraph_adj.mp hP2
  obtain ⟨a₃, ha₃⟩ := bellGraph_adj.mp hP3
  have ha2T : a₂ ∈ T := by
    by_contra ha2nT
    exact restrictTo_ne_of_parts_compl hv₃.ne hA1 hB1 hA2 hB2 hR hP1parts hP2parts
      ((StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem ha1T
        ha₁.eraseVertex_eq).symm.trans
        (StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem ha2nT ha₂.eraseVertex_eq))
  have ha3T : a₃ ∈ T := by
    by_contra ha3nT
    exact restrictTo_ne_of_parts_compl hv₂.symm.ne hA1 hB1 hA3 hB3 hR hP1parts hP3parts
      ((StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem ha1T
        ha₁.eraseVertex_eq).symm.trans
        (StablePartition.restrictTo_eq_of_eraseVertex_eq_of_notMem ha3nT ha₃.eraseVertex_eq))
  have hW := fourth_vertex ht hv12 hv13 hv23 hv₃ hv₁ hv₂ ha₁.adj hP2 hP3
  obtain ⟨V₁, V₂, R₀, hV12, haV1, haV2, hP_eq, hP1_eq⟩ := adjAt_iff_exists_parts.mp ha₁
  have hVW : V₁ ∩ W = V₂ ∩ W := by
    rw [StablePartition.restrictTo_def, StablePartition.restrictTo_def, hP_eq, hP1_eq,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons] at hW
    have hpair : (insert a₁ V₁ ∩ W ::ₘ {V₂ ∩ W} : Multiset (Set V)) =
        V₁ ∩ W ::ₘ {insert a₁ V₂ ∩ W} :=
      add_right_cancel (b := R₀.map (· ∩ W))
        (by simpa [Multiset.cons_add, Multiset.zero_add] using hW)
    have hmem : insert a₁ V₁ ∩ W ∈ (V₁ ∩ W ::ₘ {insert a₁ V₂ ∩ W} : Multiset (Set V)) :=
      hpair ▸ Multiset.mem_cons_self _ _
    have hins : insert a₁ V₁ ∩ W = insert a₁ V₂ ∩ W :=
      Multiset.mem_singleton.mp ((Multiset.mem_cons.mp hmem).resolve_left fun heq ↦
        haV1 ((Set.ext_iff.mp heq a₁).mp ⟨Set.mem_insert a₁ V₁, ha1W⟩).1)
    have hins' : insert a₁ (V₁ ∩ W) = insert a₁ (V₂ ∩ W) := by
      simpa [Set.insert_inter_of_mem ha1W] using hins
    have hdiff := congr_arg (· \ {a₁}) hins'
    rw [Set.insert_sdiff_self_of_notMem (fun (h : a₁ ∈ V₁ ∩ W) ↦ haV1 h.1),
      Set.insert_sdiff_self_of_notMem (fun (h : a₁ ∈ V₂ ∩ W) ↦ haV2 h.1)] at hdiff
    exact hdiff
  have hP1mem_dich : ∀ s ∈ P₁.parts, s ⊆ T ∨ s ⊆ W := fun s hs ↦ by
    rw [hP1parts, Multiset.mem_cons, Multiset.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    exacts [Or.inl hA1, Or.inl hB1, Or.inr (hR s hs)]
  have hV2sub : V₂ ⊆ W := by
    have hm : insert a₁ V₂ ∈ P₁.parts :=
      hP1_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    rcases hP1mem_dich _ hm with hsub | hsub
    · exact absurd (hsub (Set.mem_insert a₁ V₂)) ha1T
    · exact (Set.subset_insert a₁ V₂).trans hsub
  have hV1sub : V₁ ⊆ T := by
    rcases hP1mem_dich V₁ (hP1_eq ▸ Multiset.mem_cons_self _ _) with hsub | hsub
    · exact hsub
    · exfalso; apply hV12
      rw [← Set.inter_eq_left.mpr hsub, hVW, Set.inter_eq_left.mpr hV2sub]
  have hV2empty : V₂ = ∅ := by
    rw [← Set.inter_eq_left.mpr hV2sub, ← hVW]
    exact Set.eq_empty_of_forall_notMem fun x ⟨hxT, hxW⟩ ↦ hxW (hV1sub hxT)
  obtain ⟨u, huV1⟩ := Set.nonempty_iff_ne_empty.mpr (hV2empty ▸ hV12)
  have hPpart : P.partOf a₁ = insert a₁ V₁ :=
    P.partOf_eq_of_mem (hP_eq ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a₁ V₁)
  have hP2a1 := tTriangle_partOf_compl_of_parts hA2 hB2 hR hP2parts ha1T
  have hP3a1 := tTriangle_partOf_compl_of_parts hA3 hB3 hR hP3parts ha1T
  have ha12 : a₁ ≠ a₂ := fun h ↦ ha1T (h ▸ ha2T)
  have ha13 : a₁ ≠ a₃ := fun h ↦ ha1T (h ▸ ha3T)
  have hua2 : u = a₂ := by
    by_contra hne
    have hu_in : u ∈ P.partOf a₁ \ {a₂} := ⟨hPpart ▸ Set.mem_insert_of_mem a₁ huV1, hne⟩
    rw [StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
      ha₂.eraseVertex_eq ha12] at hu_in
    exact hP2a1 hu_in.1 (hV1sub huV1)
  have hua3 : u = a₃ := by
    by_contra hne
    have hu_in : u ∈ P.partOf a₁ \ {a₃} := ⟨hPpart ▸ Set.mem_insert_of_mem a₁ huV1, hne⟩
    rw [StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
      ha₃.eraseVertex_eq ha13] at hu_in
    exact hP3a1 hu_in.1 (hV1sub huV1)
  have hadj23 : AdjAt G k u P₂ P₃ := adjAt_iff.mpr
    ⟨hv₁.ne, (hua2 ▸ ha₂.eraseVertex_eq).symm.trans (hua3 ▸ ha₃.eraseVertex_eq)⟩
  obtain ⟨w₁, _, _, _, _, _, _, he23, _⟩ :=
    (isTClique_triangle_iff_singletons hv₃.adj hv₁.adj hv₂.adj).mp ht
  have hw1 : v₁ = w₁ := Set.mem_singleton_iff.mp ((Set.ext_iff.mp he23 v₁).mp hv₁)
  have huv1 : u = v₁ :=
    hw1 ▸ Set.mem_singleton_iff.mp ((Set.ext_iff.mp he23 u).mp hadj23)
  have hV1_eq : V₁ = {v₁} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (huv1 ▸ huV1))
    by_contra hne
    have hx_in : x ∈ P.partOf a₁ \ {a₂} :=
      ⟨hPpart ▸ Set.mem_insert_of_mem a₁ hx, hua2 ▸ huv1 ▸ hne⟩
    rw [StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
      ha₂.eraseVertex_eq ha12] at hx_in
    exact hP2a1 hx_in.1 (hV1sub hx)
  have hv1_in_P1 : ({v₁} : Set V) ∈ P₁.parts := hV1_eq ▸ hP1_eq ▸ Multiset.mem_cons_self _ _
  rcases hcases with ⟨h1, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
  · have hR₀_eq : ({a₁} : Set V) ::ₘ R₀ = ({v₂, v₃} : Set V) ::ₘ R := by
      apply (Multiset.cons_inj_right ({v₁} : Set V)).mp
      rw [hV1_eq, hV2empty] at hP1_eq
      have hP1' : P₁.parts = ({v₁} : Set V) ::ₘ ({a₁} : Set V) ::ₘ R₀ := by simpa using hP1_eq
      exact hP1'.symm.trans h1
    have hv23_R0 : ({v₂, v₃} : Set V) ∈ R₀ := by
      refine (Multiset.mem_cons.mp (hR₀_eq.symm ▸ Multiset.mem_cons_self _ _)).resolve_left
        fun heq ↦ ha1T ?_
      have hv2_eq : v₂ = a₁ := Set.mem_singleton_iff.mp (heq.symm ▸ Set.mem_insert v₂ {v₃})
      rw [← hv2_eq]; simp [T]
    have hv23_er : ({v₂, v₃} : Set V) ∈ P.eraseVertex v₁ := by
      rw [StablePartition.eraseVertex_def]
      refine Multiset.mem_map.mpr ⟨{v₂, v₃},
        hP_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hv23_R0), ?_⟩
      exact sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun h ↦ by
        rcases h with rfl | rfl <;> contradiction)
    have her12 : P.eraseVertex v₁ = P₂.eraseVertex v₁ := by
      have h12' : P.eraseVertex v₁ = P₃.eraseVertex v₁ := by
        rw [← huv1, hua3]; exact ha₃.eraseVertex_eq
      exact h12'.trans hv₁.symm.eraseVertex_eq
    have hv23_er2 : ({v₂, v₃} : Set V) ∈ P₂.eraseVertex v₁ := her12 ▸ hv23_er
    have hP2er : P₂.eraseVertex v₁ = ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R := by
      have hnv2 : v₁ ∉ ({v₂} : Set V) := Set.mem_singleton_iff.not.mpr hv12
      have hv13d : ({v₁, v₃} : Set V) \ {v₁} = {v₃} :=
        Set.insert_sdiff_self_of_notMem (Set.mem_singleton_iff.not.mpr hv13)
      rw [StablePartition.eraseVertex_def, h2, Multiset.map_cons, Multiset.map_cons,
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hnv2), hv13d]
      congr 2
      exact (Multiset.map_congr rfl fun s hs ↦ sdiff_eq_left.mpr
        (Set.disjoint_singleton_right.mpr fun h ↦ hR s hs h (by simp))).trans
        (Multiset.map_id' R)
    rw [hP2er, Multiset.mem_cons, Multiset.mem_cons] at hv23_er2
    rcases hv23_er2 with heq | heq | hm
    · exact hv23 (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert_of_mem v₂ rfl)).symm
    · exact hv23 (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert v₂ {v₃}))
    · exact hR _ hm (Set.mem_insert v₂ {v₃}) (by simp)
  · have hm := P₁.eq_of_mem_of_mem (h1 ▸ Multiset.mem_cons_self _ _) hv1_in_P1
      (Set.mem_insert v₁ _) rfl
    exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ (Or.inl rfl))).symm
  · have hm := P₁.eq_of_mem_of_mem (h1 ▸ Multiset.mem_cons_self _ _) hv1_in_P1
      (Set.mem_insert v₁ _) rfl
    exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ rfl)).symm
  · have hm := P₁.eq_of_mem_of_mem (h1 ▸ Multiset.mem_cons_self _ _) hv1_in_P1
      (Set.mem_insert v₁ _) rfl
    exact hv13 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ rfl)).symm

private theorem tTriangle_neighbor_of_cyclic {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P : StablePartition G k} {v₁ v₂ v₃ a₁ : V}
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    {R : Multiset (Set V)} (hR : ∀ s ∈ R, s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ)
    (h1 : P₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R)
    (h2 : P₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R)
    (h3 : P₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R)
    (ha₁ : AdjAt G k a₁ P P₁) (ha1T : a₁ ∈ ({v₁, v₂, v₃} : Set V))
    (hP1ne : P ≠ P₁) (hP2ne : P ≠ P₂) (hP3ne : P ≠ P₃)
    (hPsub : ∀ u ∈ ({v₁, v₂, v₃} : Set V), P.partOf u ⊆ {v₁, v₂, v₃}) :
    P.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∨
      ∃ R' : Multiset (Set V), R = ∅ ::ₘ R' ∧
        P.parts = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R' := by
  classical
  set T : Set V := {v₁, v₂, v₃}
  obtain ⟨R_P, hP_eq, hR_P⟩ := P.exists_cons_partOf a₁
  have hsubP : P.partOf a₁ ⊆ T := hPsub a₁ ha1T
  have herP : P.eraseVertex a₁ = (P.partOf a₁ \ {a₁}) ::ₘ R_P := by
    rw [StablePartition.eraseVertex_def, hP_eq, Multiset.map_cons]
    congr 1
    exact (Multiset.map_congr rfl fun s hs ↦
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (hR_P s hs).1)).trans
      (Multiset.map_id' R_P)
  have her1 : P₁.eraseVertex a₁ =
      (({v₁} : Set V) \ {a₁}) ::ₘ (({v₂, v₃} : Set V) \ {a₁}) ::ₘ R := by
    rw [StablePartition.eraseVertex_def, h1, Multiset.map_cons, Multiset.map_cons]
    congr 2
    exact (Multiset.map_congr rfl fun s hs ↦ sdiff_eq_left.mpr
      (Set.disjoint_singleton_right.mpr fun h ↦ hR s hs h ha1T)).trans (Multiset.map_id' R)
  have heq : (P.partOf a₁ \ {a₁}) ::ₘ R_P =
      (({v₁} : Set V) \ {a₁}) ::ₘ (({v₂, v₃} : Set V) \ {a₁}) ::ₘ R :=
    herP.symm.trans (ha₁.eraseVertex_eq.trans her1)
  have htwo_sub : ∀ X Y : Set V, X ⊆ T → Y ⊆ T → P.parts = X ::ₘ Y ::ₘ R →
      P.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R := fun X Y hXT hYT hPXY ↦ by
    have hdisj : Disjoint X Y :=
      (pairwise_disjoint_cons.mp (hPXY ▸ P.pairwise_disjoint)).2 Y (Multiset.mem_cons_self _ _)
    have hcov : ∀ u ∈ T, u ∈ X ∨ u ∈ Y := fun u hu ↦ by
      obtain ⟨s, hs, hus⟩ := P.exists_mem u
      rw [hPXY, Multiset.mem_cons, Multiset.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      exacts [Or.inl hus, Or.inr hus, False.elim (hR s hs hus hu)]
    rcases two_parts_triple_cases hXT hYT hdisj hcov R with heq' | heq' | heq' | heq'
    · rw [hPXY, heq']
    · exact absurd (StablePartition.ext (hPXY.trans (heq'.trans h1.symm))) hP1ne
    · exact absurd (StablePartition.ext (hPXY.trans (heq'.trans h2.symm))) hP2ne
    · exact absurd (StablePartition.ext (hPXY.trans (heq'.trans h3.symm))) hP3ne
  have hmem : P.partOf a₁ \ {a₁} ∈
      (({v₁} : Set V) \ {a₁}) ::ₘ (({v₂, v₃} : Set V) \ {a₁}) ::ₘ R :=
    heq ▸ Multiset.mem_cons_self _ _
  rw [Multiset.mem_cons, Multiset.mem_cons] at hmem
  rcases hmem with hA | hB | hmemR
  · have hR_P : R_P = (({v₂, v₃} : Set V) \ {a₁}) ::ₘ R :=
      (Multiset.cons_inj_right _).mp (hA ▸ heq)
    exact Or.inl (htwo_sub (P.partOf a₁) ({v₂, v₃} \ {a₁}) hsubP
      (Set.sdiff_subset.trans (fun x hx ↦ by rcases hx with rfl | rfl <;> simp [T]))
      (by rw [hP_eq, hR_P]))
  · have hR_P : R_P = (({v₁} : Set V) \ {a₁}) ::ₘ R :=
      (Multiset.cons_inj_right _).mp (hB ▸ heq.trans (Multiset.cons_swap _ _ R))
    exact Or.inl (htwo_sub (P.partOf a₁) ({v₁} \ {a₁}) hsubP
      (Set.sdiff_subset.trans (by simp [T])) (by rw [hP_eq, hR_P]))
  · have hPempty : P.partOf a₁ \ {a₁} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hR _ hmemR hx (hsubP hx.1)
    have hPsing : P.partOf a₁ = {a₁} := by
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by_contra fun hne ↦ by
        have : x ∈ P.partOf a₁ \ {a₁} := ⟨hx, hne⟩
        rw [hPempty] at this; exact this, fun hx ↦ hx ▸ P.mem_partOf_self a₁⟩
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem (hPempty ▸ hmemR)
    have hR_P : R_P = (({v₁} : Set V) \ {a₁}) ::ₘ (({v₂, v₃} : Set V) \ {a₁}) ::ₘ R' := by
      have heq' : (∅ : Set V) ::ₘ R_P =
          (∅ : Set V) ::ₘ (({v₁} : Set V) \ {a₁}) ::ₘ (({v₂, v₃} : Set V) \ {a₁}) ::ₘ R' := by
        have heq1 : (∅ : Set V) ::ₘ R_P =
            (({v₁} : Set V) \ {a₁}) ::ₘ (({v₂, v₃} : Set V) \ {a₁}) ::ₘ ∅ ::ₘ R' := by
          conv_lhs => rw [← hPempty]
          exact heq
        rw [heq1, Multiset.cons_swap _ ∅, Multiset.cons_swap _ ∅]
      exact (Multiset.cons_inj_right _).mp heq'
    rcases ha1T with ha1 | ha1 | ha1
    · rw [ha1] at hP_eq hR_P hPsing
      have h1s : ({v₁} : Set V) \ {v₁} = ∅ := by ext; simp
      have h23s : ({v₂, v₃} : Set V) \ {v₁} = {v₂, v₃} :=
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun h ↦ by
          rcases h with h | h
          · exact hv12 h
          · exact hv13 h)
      rw [hPsing] at hP_eq
      rw [h1s, h23s] at hR_P
      have hPe : P.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R' := by
        rw [hP_eq, hR_P]; congr 1; exact Multiset.cons_swap ∅ ({v₂, v₃}) R'
      exact absurd (StablePartition.ext (hPe.trans h1.symm)) hP1ne
    · rw [ha1] at hP_eq hR_P hPsing
      have h1s : ({v₁} : Set V) \ {v₂} = {v₁} :=
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
          (Set.mem_singleton_iff.not.mpr hv12.symm))
      have h23s : ({v₂, v₃} : Set V) \ {v₂} = {v₃} := by
        rw [Set.insert_sdiff_self_of_notMem
          (Set.mem_singleton_iff.not.mpr hv23)]
      refine Or.inr ⟨R', rfl, ?_⟩
      rw [hP_eq, hPsing, hR_P, h1s, h23s, Multiset.cons_swap]
    · rw [ha1] at hP_eq hR_P hPsing
      have h1s : ({v₁} : Set V) \ {v₃} = {v₁} :=
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
          (Set.mem_singleton_iff.not.mpr hv13.symm))
      have h23s : ({v₂, v₃} : Set V) \ {v₃} = {v₂} := by
        rw [Set.pair_comm,
          Set.insert_sdiff_self_of_notMem (Set.mem_singleton_iff.not.mpr hv23.symm)]
      refine Or.inr ⟨R', rfl, ?_⟩
      rw [hP_eq, hPsing, hR_P, h1s, h23s,
        Multiset.cons_swap ({v₃} : Set V) ({v₁} : Set V),
        Multiset.cons_swap ({v₃} : Set V) ({v₂} : Set V)]

private theorem tTriangle_neighbor_parts_of_radial {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {Q₁ Q₂ Q₃ P : StablePartition G k} {v₁ v₂ v₃ a₁ : V}
    {R : Multiset (Set V)} (hR : ∀ s ∈ R, s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ)
    (h1 : Q₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R)
    (h2 : Q₂.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R)
    (h3 : Q₃.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R)
    (ha₁ : AdjAt G k a₁ P Q₁) (ha1T : a₁ ∈ ({v₁, v₂, v₃} : Set V))
    (hQ1ne : P ≠ Q₁) (hQ2ne : P ≠ Q₂) (hQ3ne : P ≠ Q₃)
    (hPsub : ∀ u ∈ ({v₁, v₂, v₃} : Set V), P.partOf u ⊆ {v₁, v₂, v₃}) :
    P.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R := by
  classical
  set T : Set V := {v₁, v₂, v₃}
  obtain ⟨R_P, hP_eq, hR_P⟩ := P.exists_cons_partOf a₁
  have hsubP : P.partOf a₁ ⊆ T := hPsub a₁ ha1T
  have herP : P.eraseVertex a₁ = (P.partOf a₁ \ {a₁}) ::ₘ R_P := by
    rw [StablePartition.eraseVertex_def, hP_eq, Multiset.map_cons]
    congr 1
    exact (Multiset.map_congr rfl fun s hs ↦
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (hR_P s hs).1)).trans
      (Multiset.map_id' R_P)
  have her1 : Q₁.eraseVertex a₁ = (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ ∅ ::ₘ R := by
    rw [StablePartition.eraseVertex_def, h1, Multiset.map_cons, Multiset.map_cons, Set.empty_sdiff]
    congr 2
    exact (Multiset.map_congr rfl fun s hs ↦ sdiff_eq_left.mpr
      (Set.disjoint_singleton_right.mpr fun h ↦ hR s hs h ha1T)).trans (Multiset.map_id' R)
  have heq : (P.partOf a₁ \ {a₁}) ::ₘ R_P = (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ ∅ ::ₘ R :=
    herP.symm.trans (ha₁.eraseVertex_eq.trans her1)
  have htwo_sub : ∀ X Y : Set V, X ⊆ T → Y ⊆ T → P.parts = X ::ₘ Y ::ₘ R →
      P.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R := fun X Y hXT hYT hPXY ↦ by
    have hdisj : Disjoint X Y :=
      (pairwise_disjoint_cons.mp (hPXY ▸ P.pairwise_disjoint)).2 Y (Multiset.mem_cons_self _ _)
    have hcov : ∀ u ∈ T, u ∈ X ∨ u ∈ Y := fun u hu ↦ by
      obtain ⟨s, hs, hus⟩ := P.exists_mem u
      rw [hPXY, Multiset.mem_cons, Multiset.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      exacts [Or.inl hus, Or.inr hus, False.elim (hR s hs hus hu)]
    rcases two_parts_triple_cases hXT hYT hdisj hcov R with heq' | heq' | heq' | heq'
    · exact absurd (StablePartition.ext (hPXY.trans (heq'.trans h1.symm))) hQ1ne
    · rw [hPXY, heq']
    · exact absurd (StablePartition.ext
        (hPXY.trans (heq'.trans (h3.trans (Multiset.cons_swap _ _ R)).symm))) hQ3ne
    · exact absurd (StablePartition.ext
        (hPXY.trans (heq'.trans (h2.trans (Multiset.cons_swap _ _ R)).symm))) hQ2ne
  have hmem : P.partOf a₁ \ {a₁} ∈ (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ ∅ ::ₘ R :=
    heq ▸ Multiset.mem_cons_self _ _
  rw [Multiset.mem_cons, Multiset.mem_cons] at hmem
  rcases hmem with hA | hB | hmemR
  · have hR_P : R_P = (∅ : Set V) ::ₘ R := (Multiset.cons_inj_right _).mp (hA ▸ heq)
    exact htwo_sub (P.partOf a₁) ∅ hsubP (Set.empty_subset _) (by rw [hP_eq, hR_P])
  · have hR_P : R_P = (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ R :=
      (Multiset.cons_inj_right _).mp (hB ▸ heq.trans (Multiset.cons_swap _ _ R))
    exact htwo_sub (P.partOf a₁) ({v₁, v₂, v₃} \ {a₁}) hsubP Set.sdiff_subset (by rw [hP_eq, hR_P])
  · have hPempty : P.partOf a₁ \ {a₁} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hR _ hmemR hx (hsubP hx.1)
    have hPsing : P.partOf a₁ = {a₁} := by
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨fun hx ↦ by_contra fun hne ↦ by
        have : x ∈ P.partOf a₁ \ {a₁} := ⟨hx, hne⟩
        rw [hPempty] at this; exact this, fun hx ↦ hx ▸ P.mem_partOf_self a₁⟩
    obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem (hPempty ▸ hmemR)
    have hR_P : R_P = (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ R := by
      have heq' : (∅ : Set V) ::ₘ R_P =
          (∅ : Set V) ::ₘ (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ ∅ ::ₘ R' := by
        have heq1 : (∅ : Set V) ::ₘ R_P =
            (({v₁, v₂, v₃} : Set V) \ {a₁}) ::ₘ ∅ ::ₘ R := by
          conv_lhs => rw [← hPempty]
          exact heq
        rw [heq1, hR', Multiset.cons_swap _ ∅]
      rw [hR']; exact (Multiset.cons_inj_right _).mp heq'
    exact htwo_sub {a₁} ({v₁, v₂, v₃} \ {a₁})
      (Set.singleton_subset_iff.mpr ha1T) Set.sdiff_subset
      (by rw [hP_eq, hPsing, hR_P])

private theorem tTriangle_neighbor_of_parts_cases {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    (hP1 : (bellGraph G k).Adj P P₁) (hP2 : (bellGraph G k).Adj P P₂)
    (hP3 : (bellGraph G k).Adj P P₃) {R : Multiset (Set V)}
    (hR : ∀ s ∈ R, s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ)
    (hcases :
      (P₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R ∧
        P₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R) ∨
      (P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₂.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R) ∨
      (P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₁.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R) ∨
      (P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₁.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R ∧
        P₂.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R)) :
    ((P₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R ∧
        P₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R) ∧
       (P.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∨
        ∃ R' : Multiset (Set V), R = ∅ ::ₘ R' ∧
          P.parts = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R')) ∨
    (P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
      P₂.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
      P₃.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R ∧
      P.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R) ∨
    (P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
      P₁.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
      P₃.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R ∧
      P.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R) ∨
    (P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
      P₁.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R ∧
      P₂.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R ∧
      P.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R) := by
  obtain ⟨a₁, ha₁⟩ := bellGraph_adj.mp hP1
  obtain ⟨a₂, ha₂⟩ := bellGraph_adj.mp hP2
  obtain ⟨a₃, ha₃⟩ := bellGraph_adj.mp hP3
  have ha1T : a₁ ∈ ({v₁, v₂, v₃} : Set V) :=
    tTriangle_adj_realizer_mem_left ht hv12 hv13 hv23 hv₃ hv₁ hv₂ ha₁ hP2 hP3
  have ha2T : a₂ ∈ ({v₁, v₂, v₃} : Set V) := by
    have ht' : IsTClique ({P₂, P₃, P₁} : Set (StablePartition G k)) := by
      rwa [show ({P₂, P₃, P₁} : Set (StablePartition G k)) = {P₁, P₂, P₃} by
        ext; simp [or_comm, or_left_comm]]
    have hm := tTriangle_adj_realizer_mem_left ht' hv23 hv12.symm hv13.symm hv₁ hv₂ hv₃ ha₂ hP3 hP1
    rcases hm with rfl | rfl | rfl <;> simp
  have ha3T : a₃ ∈ ({v₁, v₂, v₃} : Set V) := by
    have ht' : IsTClique ({P₃, P₁, P₂} : Set (StablePartition G k)) := by
      rwa [show ({P₃, P₁, P₂} : Set (StablePartition G k)) = {P₁, P₂, P₃} by
        ext; simp [or_comm, or_left_comm]]
    have hm := tTriangle_adj_realizer_mem_left ht' hv13.symm hv23.symm hv12 hv₂ hv₃ hv₁ ha₃ hP1 hP2
    rcases hm with rfl | rfl | rfl <;> simp
  have hPsub : ∀ u ∈ ({v₁, v₂, v₃} : Set V), P.partOf u ⊆ {v₁, v₂, v₃} := by
    intro u hu x hx; by_contra hxT
    have hex : (a₁ ≠ u ∧ AdjAt G k a₁ P P₁) ∨ (a₂ ≠ u ∧ AdjAt G k a₂ P P₂) ∨
        (a₃ ≠ u ∧ AdjAt G k a₃ P P₃) := by
      by_cases h1 : a₁ = u
      · by_cases h2 : a₂ = u
        · by_cases h3 : a₃ = u
          · exfalso
            have hadj12 : AdjAt G k u P₁ P₂ :=
              adjAt_iff.mpr ⟨hv₃.ne, (h1 ▸ ha₁.eraseVertex_eq).symm.trans
                (h2 ▸ ha₂.eraseVertex_eq)⟩
            have hadj23 : AdjAt G k u P₂ P₃ :=
              adjAt_iff.mpr ⟨hv₁.ne, (h2 ▸ ha₂.eraseVertex_eq).symm.trans
                (h3 ▸ ha₃.eraseVertex_eq)⟩
            obtain ⟨_, _, _, _, _, _, he12, he23, _⟩ :=
              (isTClique_triangle_iff_singletons hv₃.adj hv₁.adj hv₂.adj).mp ht
            have h1u : u = v₃ :=
              (Set.mem_singleton_iff.mp ((Set.ext_iff.mp he12 u).mp hadj12)).trans
                (Set.mem_singleton_iff.mp ((Set.ext_iff.mp he12 v₃).mp hv₃)).symm
            have h2u : u = v₁ :=
              (Set.mem_singleton_iff.mp ((Set.ext_iff.mp he23 u).mp hadj23)).trans
                (Set.mem_singleton_iff.mp ((Set.ext_iff.mp he23 v₁).mp hv₁)).symm
            exact hv13 (h2u.symm.trans h1u)
          · exact Or.inr (Or.inr ⟨h3, ha₃⟩)
        · exact Or.inr (Or.inl ⟨h2, ha₂⟩)
      · exact Or.inl ⟨h1, ha₁⟩
    have hPi : ∀ {Q : StablePartition G k} {a : V}, Q ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)) →
        a ∈ ({v₁, v₂, v₃} : Set V) → a ≠ u → AdjAt G k a P Q → False := by
      intro Q a hQ haT hau haQ
      have hxa : x ≠ a := fun h ↦ hxT (h ▸ haT)
      have hu_in : u ∈ P.partOf x \ {a} := by
        refine ⟨?_, hau.symm⟩
        rw [P.partOf_eq_of_mem (P.partOf_mem u) hx]; exact P.mem_partOf_self u
      rw [StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
        haQ.eraseVertex_eq hxa] at hu_in
      have h12s : ({v₁, v₂} : Set V) ⊆ {v₁, v₂, v₃} := fun z hz ↦ by
        rcases hz with rfl | rfl <;> simp
      have h13s : ({v₁, v₃} : Set V) ⊆ {v₁, v₂, v₃} := fun z hz ↦ by
        rcases hz with rfl | rfl <;> simp
      have h23s : ({v₂, v₃} : Set V) ⊆ {v₁, v₂, v₃} := fun z hz ↦ by
        rcases hz with rfl | rfl <;> simp
      have hQsub : Q.partOf x ⊆ ({v₁, v₂, v₃} : Set V)ᶜ := by
        rcases hcases with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c2, c1, c3⟩ | ⟨c3, c1, c2⟩
        · rcases hQ with rfl | rfl | rfl
          exacts [tTriangle_partOf_compl_of_parts (by simp) h23s hR c1 hxT,
            tTriangle_partOf_compl_of_parts (by simp) h13s hR c2 hxT,
            tTriangle_partOf_compl_of_parts (by simp) h12s hR c3 hxT]
        · rcases hQ with rfl | rfl | rfl
          exacts [tTriangle_partOf_compl_of_parts Set.Subset.rfl (Set.empty_subset _) hR c1 hxT,
            tTriangle_partOf_compl_of_parts h12s (by simp) hR c2 hxT,
            tTriangle_partOf_compl_of_parts h13s (by simp) hR c3 hxT]
        · rcases hQ with rfl | rfl | rfl
          exacts [tTriangle_partOf_compl_of_parts h12s (by simp) hR c1 hxT,
            tTriangle_partOf_compl_of_parts Set.Subset.rfl (Set.empty_subset _) hR c2 hxT,
            tTriangle_partOf_compl_of_parts h23s (by simp) hR c3 hxT]
        · rcases hQ with rfl | rfl | rfl
          exacts [tTriangle_partOf_compl_of_parts h13s (by simp) hR c1 hxT,
            tTriangle_partOf_compl_of_parts h23s (by simp) hR c2 hxT,
            tTriangle_partOf_compl_of_parts Set.Subset.rfl (Set.empty_subset _) hR c3 hxT]
      exact hQsub hu_in.1 hu
    rcases hex with ⟨h1, ha⟩ | ⟨h2, ha⟩ | ⟨h3, ha⟩
    exacts [hPi (by simp) ha1T h1 ha, hPi (by simp) ha2T h2 ha, hPi (by simp) ha3T h3 ha]
  rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩
  · exact Or.inl ⟨⟨h1, h2, h3⟩, tTriangle_neighbor_of_cyclic hv12 hv13 hv23 hR h1 h2 h3
      ha₁ ha1T hP1.ne hP2.ne hP3.ne hPsub⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, tTriangle_neighbor_parts_of_radial hR h1 h2 h3
      ha₁ ha1T hP1.ne hP2.ne hP3.ne hPsub⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h1, h3, ?_⟩))
    have hR' : ∀ s ∈ R, s ⊆ ({v₂, v₃, v₁} : Set V)ᶜ := fun s hs x hxs hxT ↦
      hR s hs hxs (by rcases hxT with rfl | rfl | rfl <;> simp)
    have h2' : P₂.parts = ({v₂, v₃, v₁} : Set V) ::ₘ ∅ ::ₘ R := by
      rw [h2]; congr 1; ext; simp [or_comm, or_left_comm]
    have h1' : P₁.parts = ({v₂, v₁} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R := by
      rw [h1, Set.pair_comm]
    have hsub' : ∀ u ∈ ({v₂, v₃, v₁} : Set V), P.partOf u ⊆ {v₂, v₃, v₁} := fun u hu x hx ↦ by
      have hx' := hPsub u (by rcases hu with rfl | rfl | rfl <;> simp) hx
      rcases hx' with rfl | rfl | rfl <;> simp
    have hres := tTriangle_neighbor_parts_of_radial hR' h2' h3 h1'
      ha₂ (by rcases ha2T with rfl | rfl | rfl <;> simp) hP2.ne hP3.ne hP1.ne hsub'
    rwa [Set.pair_comm v₃ v₁] at hres
  · refine Or.inr (Or.inr (Or.inr ⟨h3, h1, h2, ?_⟩))
    have hR' : ∀ s ∈ R, s ⊆ ({v₃, v₁, v₂} : Set V)ᶜ := fun s hs x hxs hxT ↦
      hR s hs hxs (by rcases hxT with rfl | rfl | rfl <;> simp)
    have h3' : P₃.parts = ({v₃, v₁, v₂} : Set V) ::ₘ ∅ ::ₘ R := by
      rw [h3]; congr 1; ext; simp [or_comm, or_left_comm]
    have h1' : P₁.parts = ({v₃, v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R := by
      rw [h1, Set.pair_comm]
    have h2' : P₂.parts = ({v₃, v₂} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R := by
      rw [h2, Set.pair_comm]
    have hsub' : ∀ u ∈ ({v₃, v₁, v₂} : Set V), P.partOf u ⊆ {v₃, v₁, v₂} := fun u hu x hx ↦ by
      have hx' := hPsub u (by rcases hu with rfl | rfl | rfl <;> simp) hx
      rcases hx' with rfl | rfl | rfl <;> simp
    exact tTriangle_neighbor_parts_of_radial hR' h3' h1' h2'
      ha₃ (by rcases ha3T with rfl | rfl | rfl <;> simp) hP3.ne hP1.ne hP2.ne hsub'

/-- Structural `T`-triangle extension lemma: every vertex `P` adjacent in `bellGraph G k` to
all three vertices of a `T`-triangle `{P₁, P₂, P₃}` shares the remainder `R` outside
`{v₁, v₂, v₃}` (up to moving a single `∅` out of `R` in the all-singleton case of a cyclic
`T`-triangle) and matches one of the explicit local partitions on `{v₁, v₂, v₃}`. -/
theorem tTriangle_neighbor_parts_decomp {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    (hP1 : (bellGraph G k).Adj P P₁) (hP2 : (bellGraph G k).Adj P P₂)
    (hP3 : (bellGraph G k).Adj P P₃) :
    ∃ R : Multiset (Set V), (∀ s ∈ R, s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ) ∧
      (((P₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R ∧
          P₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R ∧
          P₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R) ∧
         (P.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∨
          ∃ R' : Multiset (Set V), R = ∅ ::ₘ R' ∧
            P.parts = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R')) ∨
      (P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₂.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R ∧
        P.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R) ∨
      (P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₁.parts = ({v₁, v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R ∧
        P₃.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R ∧
        P.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R) ∨
      (P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R ∧
        P₁.parts = ({v₁, v₃} : Set V) ::ₘ ({v₂} : Set V) ::ₘ R ∧
        P₂.parts = ({v₂, v₃} : Set V) ::ₘ ({v₁} : Set V) ::ₘ R ∧
        P.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R)) := by
  obtain ⟨R, hR, hcases⟩ := tTriangle_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
  exact ⟨R, hR, tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂ hP1 hP2 hP3 hR
    hcases⟩

private theorem not_adj_triple_sing {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P_triple P_sing : StablePartition G k} {v₁ v₂ v₃ : V}
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    {R' : Multiset (Set V)} (hR' : ∀ s ∈ R', s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ)
    (htrip : P_triple.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ ∅ ::ₘ R')
    (hsing : P_sing.parts = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R') :
    ¬ (bellGraph G k).Adj P_triple P_sing := by
  rw [bellGraph_adj]; rintro ⟨x, hx⟩
  have hmem : ({v₁, v₂, v₃} : Set V) \ {x} ∈ P_triple.eraseVertex x := by
    rw [StablePartition.eraseVertex_def, htrip]
    exact Multiset.mem_map.mpr ⟨_, Multiset.mem_cons_self _ _, rfl⟩
  rw [hx.eraseVertex_eq, StablePartition.eraseVertex_def, hsing,
    Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.mem_cons,
    Multiset.mem_cons, Multiset.mem_cons] at hmem
  have htwo : ∀ a b : V, a ≠ b → ({v₁, v₂, v₃} : Set V) \ {x} = {a} \ {x} → False := by
    intro a _ _ heq
    have hchoose : ∃ y ∈ ({v₁, v₂, v₃} : Set V), y ≠ x ∧ y ≠ a := by
      by_cases h1 : x = v₁
      · by_cases ha : a = v₂
        · exact ⟨v₃, by simp, fun h ↦ hv13 (h1.symm.trans h.symm),
            fun h ↦ hv23 (ha.symm.trans h.symm)⟩
        · exact ⟨v₂, by simp, fun h ↦ hv12 (h1.symm.trans h.symm), ha ∘ Eq.symm⟩
      · by_cases ha : a = v₁
        · by_cases h2 : x = v₂
          · exact ⟨v₃, by simp, fun h ↦ hv23 (h2.symm.trans h.symm),
              fun h ↦ hv13 (ha.symm.trans h.symm)⟩
          · exact ⟨v₂, by simp, h2 ∘ Eq.symm, fun h ↦ hv12 (ha.symm.trans h.symm)⟩
        · exact ⟨v₁, by simp, h1 ∘ Eq.symm, ha ∘ Eq.symm⟩
    obtain ⟨y, hyT, hyx, hya⟩ := hchoose
    have hy_in : y ∈ ({v₁, v₂, v₃} : Set V) \ {x} := ⟨hyT, hyx⟩
    rw [heq] at hy_in
    exact hya hy_in.1
  rcases hmem with heq | heq | heq | hm
  exacts [htwo v₁ v₂ hv12 heq, htwo v₂ v₁ hv12.symm heq, htwo v₃ v₁ hv13.symm heq, by
    obtain ⟨s, hs, hseq⟩ := Multiset.mem_map.mp hm
    have hv_in : ∃ y ∈ ({v₁, v₂, v₃} : Set V), y ≠ x := by
      by_cases h1 : x = v₁
      · exact ⟨v₂, by simp, fun h ↦ hv12 (h1.symm.trans h.symm)⟩
      · exact ⟨v₁, by simp, h1 ∘ Eq.symm⟩
    obtain ⟨y, hyT, hyx⟩ := hv_in
    have hy_in : y ∈ ({v₁, v₂, v₃} : Set V) \ {x} := ⟨hyT, hyx⟩
    rw [← hseq] at hy_in
    exact hR' s hs hy_in.1 hyT]

/-- Two distinct common neighbors `P` and `Q` of a `T`-triangle `{P₁, P₂, P₃}` are never adjacent
in `bellGraph G k`. -/
theorem tTriangle_common_neighbors_not_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P Q : StablePartition G k} {v₁ v₂ v₃ : V}
    (ht : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hv₃ : AdjAt G k v₃ P₁ P₂) (hv₁ : AdjAt G k v₁ P₂ P₃) (hv₂ : AdjAt G k v₂ P₃ P₁)
    (hP1 : (bellGraph G k).Adj P P₁) (hP2 : (bellGraph G k).Adj P P₂)
    (hP3 : (bellGraph G k).Adj P P₃)
    (hQ1 : (bellGraph G k).Adj Q P₁) (hQ2 : (bellGraph G k).Adj Q P₂)
    (hQ3 : (bellGraph G k).Adj Q P₃) (hne : P ≠ Q) :
    ¬ (bellGraph G k).Adj P Q := by
  obtain ⟨R, hR, hcases⟩ := tTriangle_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
  rcases hcases with hc | hc | hc | hc
  · have hP := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hP1 hP2 hP3 hR (Or.inl hc)
    have hQ := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hQ1 hQ2 hQ3 hR (Or.inl hc)
    have hk1 : ∀ {h1 : P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h1} ↦ by
      have hm := P₁.eq_of_mem_of_mem (h1 ▸ Multiset.mem_cons_self _ _)
        (hc.1 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v₁ _) rfl
      exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ (Or.inl rfl))).symm
    have hk2 : ∀ {h2 : P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h2} ↦ by
      have hm := P₂.eq_of_mem_of_mem (h2 ▸ Multiset.mem_cons_self _ _)
        (hc.2.1 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert_of_mem v₁ (Or.inl rfl)) rfl
      exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    have hk3 : ∀ {h3 : P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h3} ↦ by
      have hm := P₃.eq_of_mem_of_mem (h3 ▸ Multiset.mem_cons_self _ _)
        (hc.2.2 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert_of_mem v₁ (Or.inr rfl)) rfl
      exact hv13 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    rcases hP with ⟨_, hPc⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · rcases hQ with ⟨_, hQc⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · rcases hPc with hPt | ⟨R', rfl, hPs⟩ <;> rcases hQc with hQt | ⟨R'', hR'', hQs⟩
        · exact absurd (StablePartition.ext (hPt.trans hQt.symm)) hne
        · exact not_adj_triple_sing hv12 hv13 hv23
            (fun s hs ↦ hR s (hR'' ▸ Multiset.mem_cons_of_mem hs)) (hR'' ▸ hPt) hQs
        · intro hadj
          exact not_adj_triple_sing hv12 hv13 hv23
            (fun s hs ↦ hR s (Multiset.mem_cons_of_mem hs)) hQt hPs hadj.symm
        · have hReq : R' = R'' := (Multiset.cons_inj_right (∅ : Set V)).mp hR''
          exact absurd (StablePartition.ext (hPs.trans (hReq ▸ hQs).symm)) hne
      exacts [False.elim (hk1 (h1 := h1)), False.elim (hk2 (h2 := h2)),
        False.elim (hk3 (h3 := h3))]
    exacts [False.elim (hk1 (h1 := h1)), False.elim (hk2 (h2 := h2)),
      False.elim (hk3 (h3 := h3))]
  · have hP := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hP1 hP2 hP3 hR (Or.inr (Or.inl hc))
    have hQ := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hQ1 hQ2 hQ3 hR (Or.inr (Or.inl hc))
    have hk0 : ∀ {h1 : P₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R}, False :=
      fun {h1} ↦ by
        have hm := P₁.eq_of_mem_of_mem (hc.1 ▸ Multiset.mem_cons_self _ _)
          (h1 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v₁ _) rfl
        exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ (Or.inl rfl))).symm
    have hk2 : ∀ {h2 : P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h2} ↦ by
      have hm := P₂.eq_of_mem_of_mem (h2 ▸ Multiset.mem_cons_self _ _)
        (hc.2.1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert_of_mem v₁ (Or.inr rfl)) rfl
      exact hv13 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    have hk3 : ∀ {h3 : P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h3} ↦ by
      have hm := P₃.eq_of_mem_of_mem (h3 ▸ Multiset.mem_cons_self _ _)
        (hc.2.2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert_of_mem v₁ (Or.inl rfl)) rfl
      exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    rcases hP with ⟨⟨h1, _⟩, _⟩ | ⟨_, _, _, hPr⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact False.elim (hk0 (h1 := h1))
    · rcases hQ with ⟨⟨h1, _⟩, _⟩ | ⟨_, _, _, hQr⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      exacts [False.elim (hk0 (h1 := h1)),
        absurd (StablePartition.ext (hPr.trans hQr.symm)) hne,
        False.elim (hk2 (h2 := h2)), False.elim (hk3 (h3 := h3))]
    exacts [False.elim (hk2 (h2 := h2)), False.elim (hk3 (h3 := h3))]
  · have hP := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hP1 hP2 hP3 hR (Or.inr (Or.inr (Or.inl hc)))
    have hQ := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hQ1 hQ2 hQ3 hR (Or.inr (Or.inr (Or.inl hc)))
    have hk0 : ∀ {h2 : P₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R}, False :=
      fun {h2} ↦ by
        have hm := P₂.eq_of_mem_of_mem (hc.1 ▸ Multiset.mem_cons_self _ _)
          (h2 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert_of_mem v₁ (Or.inl rfl)) rfl
        exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    have hk1 : ∀ {h1 : P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h1} ↦ by
      have hm := P₁.eq_of_mem_of_mem (h1 ▸ Multiset.mem_cons_self _ _)
        (hc.2.1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert_of_mem v₁ (Or.inr rfl)) rfl
      exact hv13 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    have hk3 : ∀ {h3 : P₃.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h3} ↦ by
      have hm := P₃.eq_of_mem_of_mem (h3 ▸ Multiset.mem_cons_self _ _)
        (hc.2.2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert v₁ _) rfl
      exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ (Or.inl rfl))).symm
    rcases hP with ⟨⟨_, h2, _⟩, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hPr⟩ | ⟨h3, _⟩
    · exact False.elim (hk0 (h2 := h2))
    · exact False.elim (hk1 (h1 := h1))
    · rcases hQ with ⟨⟨_, h2, _⟩, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hQr⟩ | ⟨h3, _⟩
      exacts [False.elim (hk0 (h2 := h2)), False.elim (hk1 (h1 := h1)),
        absurd (StablePartition.ext (hPr.trans hQr.symm)) hne, False.elim (hk3 (h3 := h3))]
    · exact False.elim (hk3 (h3 := h3))
  · have hP := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hP1 hP2 hP3 hR (Or.inr (Or.inr (Or.inr hc)))
    have hQ := tTriangle_neighbor_of_parts_cases ht hv12 hv13 hv23 hv₃ hv₁ hv₂
      hQ1 hQ2 hQ3 hR (Or.inr (Or.inr (Or.inr hc)))
    have hk0 : ∀ {h3 : P₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R}, False :=
      fun {h3} ↦ by
        have hm := P₃.eq_of_mem_of_mem (hc.1 ▸ Multiset.mem_cons_self _ _)
          (h3 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert_of_mem v₁ (Or.inr rfl)) rfl
        exact hv13 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    have hk1 : ∀ {h1 : P₁.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h1} ↦ by
      have hm := P₁.eq_of_mem_of_mem (h1 ▸ Multiset.mem_cons_self _ _)
        (hc.2.1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert_of_mem v₁ (Or.inl rfl)) rfl
      exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert v₁ _))
    have hk2 : ∀ {h2 : P₂.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R}, False := fun {h2} ↦ by
      have hm := P₂.eq_of_mem_of_mem (h2 ▸ Multiset.mem_cons_self _ _)
        (hc.2.2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
        (Set.mem_insert v₁ _) rfl
      exact hv12 (Set.mem_singleton_iff.mp (hm ▸ Set.mem_insert_of_mem v₁ (Or.inl rfl))).symm
    rcases hP with ⟨⟨_, _, h3⟩, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, hPr⟩
    · exact False.elim (hk0 (h3 := h3))
    · exact False.elim (hk1 (h1 := h1))
    · exact False.elim (hk2 (h2 := h2))
    · rcases hQ with ⟨⟨_, _, h3⟩, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, hQr⟩
      exacts [False.elim (hk0 (h3 := h3)), False.elim (hk1 (h1 := h1)),
        False.elim (hk2 (h2 := h2)), absurd (StablePartition.ext (hPr.trans hQr.symm)) hne]

end Papers.arxiv_2512_10177
