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
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.CliqueClassification
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples
import Papers.arxiv_2512_10177.CliqueExtension

/-!
# The Bell Coloring Graph Clique Classification Theorem

This module completes Section 3.1 of `arXiv:2512.10177v1` (`thm:clique_classification`):
- `exists_fusedTTetrahedron_of_isTTriangle`: every `T`-triangle extends to a fused
  `T`-tetrahedron;
- `exists_isTTriangle_of_isTClique_four` and `four_clique_dichotomy`: every `4`-clique is
  exclusively an `S`-clique, a split `T`-tetrahedron, or a fused `T`-tetrahedron;
- `isSClique_of_five_le`: every clique of order at least `5` in `bellGraph G k` is an `S`-clique;
- `clique_classification_exclusive` and `clique_classification`: the full 5-way exclusive
  classification of nonempty cliques in `bellGraph G k`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset, Set Cardinality, and Partition Helpers -/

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

private theorem sdiff_singleton_eq_self {α : Type*} {s : Set α} {x : α} (hx : x ∉ s) :
    s \ {x} = s :=
  sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hx)

private theorem singleton_sdiff_singleton {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a} : Set α) \ {b} = {a} :=
  sdiff_singleton_eq_self (Set.mem_singleton_iff.not.mpr hab.symm)

private theorem pair_sdiff_left {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α) \ {a} = {b} :=
  Set.insert_sdiff_self_of_notMem (Set.mem_singleton_iff.not.mpr hab)

private theorem pair_sdiff_right {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α) \ {b} = {a} := by
  rw [Set.pair_comm]; exact pair_sdiff_left hab.symm

private theorem encard_cases_two_le {α : Type*} {s : Set α} (h2 : 2 ≤ s.encard) :
    s.encard = 2 ∨ s.encard = 3 ∨ s.encard = 4 ∨ 5 ≤ s.encard := by
  cases h : s.encard with
  | top => exact Or.inr (Or.inr (Or.inr le_top))
  | coe n =>
    rw [h] at h2
    have hn : 2 ≤ n := by exact_mod_cast h2
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | rfl | h5
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Nat.cast_le.mpr h5)))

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

private theorem encard_eq_four_elim {α : Type*} {K : Set α} (h4 : K.encard = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K = {a, b, c, d} := by
  obtain ⟨T, hTK, hT3⟩ := Set.exists_subset_encard_eq (show 3 ≤ K.encard by rw [h4]; decide)
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Set.encard_eq_three.mp hT3
  obtain ⟨a, haK, hTeq⟩ := subset_encard_three_of_encard_four h4 hTK hT3
  have haT : a ∉ ({b, c, d} : Set α) := by rw [hTeq]; exact fun h ↦ h.2 rfl
  have hab : a ≠ b := fun h ↦ haT (h ▸ Set.mem_insert _ _)
  have hac : a ≠ c := fun h ↦ haT (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have had : a ≠ d := fun h ↦ haT (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · by_cases hxa : x = a
    · exact hxa ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem a (by rw [hTeq]; exact ⟨hx, hxa⟩)
  · rcases hx with rfl | rfl | rfl | rfl
    exacts [haK, hTK (by simp), hTK (by simp), hTK (by simp)]

private theorem exists_replaceTwoParts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P₀ : StablePartition G k) {A₀ B₀ : Set V} (A₁ B₁ : Set V) (R : Multiset (Set V))
    (hP₀ : P₀.parts = A₀ ::ₘ B₀ ::ₘ R)
    (hdisjAB : Disjoint A₁ B₁)
    (hdisjR : ∀ s ∈ R, Disjoint A₁ s ∧ Disjoint B₁ s)
    (hcov : ∀ v : V, (∃ s ∈ R, v ∈ s) ∨ v ∈ A₁ ∨ v ∈ B₁)
    (hindA : G.IsIndepSet A₁) (hindB : G.IsIndepSet B₁) :
    ∃ Q : StablePartition G k, Q.parts = A₁ ::ₘ B₁ ::ₘ R := by
  refine ⟨{
    parts := A₁ ::ₘ B₁ ::ₘ R
    card_parts := by
      have hc := P₀.card_parts
      rw [hP₀, Multiset.card_cons, Multiset.card_cons] at hc
      rw [Multiset.card_cons, Multiset.card_cons, hc]
    pairwise_disjoint := by
      have hpR : R.Pairwise Disjoint :=
        (pairwise_disjoint_cons.mp (pairwise_disjoint_cons.mp (hP₀ ▸ P₀.pairwise_disjoint)).1).1
      refine pairwise_disjoint_cons.mpr
        ⟨pairwise_disjoint_cons.mpr ⟨hpR, fun s hs ↦ (hdisjR s hs).2⟩, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact hdisjAB
      · exact (hdisjR s hs).1
    exists_mem := fun v ↦ by
      rcases hcov v with ⟨s, hs, hv⟩ | hv | hv
      · exact ⟨s, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs), hv⟩
      · exact ⟨A₁, Multiset.mem_cons_self _ _, hv⟩
      · exact ⟨B₁, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), hv⟩
    isIndepSet_of_mem := fun s hs ↦ by
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact hindA
      · rcases Multiset.mem_cons.mp hs with rfl | hs
        · exact hindB
        · exact P₀.isIndepSet_of_mem
            (hP₀ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)) }, rfl⟩

private theorem map_sdiff_self_of_notMem {V : Type*} {R : Multiset (Set V)} {v : V}
    (hR : ∀ s ∈ R, v ∉ s) : R.map (· \ {v}) = R :=
  (Multiset.map_congr rfl fun s hs ↦ sdiff_singleton_eq_self (hR s hs)).trans (Multiset.map_id' R)

private theorem eraseVertex_eq_of_two_parts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} {A B : Set V} {R : Multiset (Set V)} {v : V}
    (hP : P.parts = A ::ₘ B ::ₘ R) (hR : ∀ s ∈ R, v ∉ s) :
    P.eraseVertex v = (A \ {v}) ::ₘ (B \ {v}) ::ₘ R := by
  rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons, Multiset.map_cons,
    map_sdiff_self_of_notMem hR]

private theorem eraseVertex_eq_of_three_parts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} {A B C : Set V} {R : Multiset (Set V)} {v : V}
    (hP : P.parts = A ::ₘ B ::ₘ C ::ₘ R) (hR : ∀ s ∈ R, v ∉ s) :
    P.eraseVertex v = (A \ {v}) ::ₘ (B \ {v}) ::ₘ (C \ {v}) ::ₘ R := by
  rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_cons, map_sdiff_self_of_notMem hR]

private theorem isFusedTTetrahedron_of_four_parts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {Q₀ Q₁ Q₂ Q₃ : StablePartition G k} {v₁ v₂ v₃ : V} {R : Multiset (Set V)}
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (hR : ∀ s ∈ R, s ⊆ ({v₁, v₂, v₃} : Set V)ᶜ)
    (h0 : Q₀.parts = ({v₁, v₂, v₃} : Set V) ::ₘ ∅ ::ₘ R)
    (h1 : Q₁.parts = ({v₁} : Set V) ::ₘ ({v₂, v₃} : Set V) ::ₘ R)
    (h2 : Q₂.parts = ({v₂} : Set V) ::ₘ ({v₁, v₃} : Set V) ::ₘ R)
    (h3 : Q₃.parts = ({v₃} : Set V) ::ₘ ({v₁, v₂} : Set V) ::ₘ R) :
    Q₀ ≠ Q₁ ∧ Q₀ ≠ Q₂ ∧ Q₀ ≠ Q₃ ∧ Q₁ ≠ Q₂ ∧ Q₁ ≠ Q₃ ∧ Q₂ ≠ Q₃ ∧
      IsFusedTTetrahedron ({Q₀, Q₁, Q₂, Q₃} : Set (StablePartition G k)) := by
  have hp01 : Q₀.partOf v₁ = {v₁, v₂, v₃} :=
    Q₀.partOf_eq_of_mem (h0 ▸ Multiset.mem_cons_self _ _) (by simp)
  have hp02 : Q₀.partOf v₂ = {v₁, v₂, v₃} :=
    Q₀.partOf_eq_of_mem (h0 ▸ Multiset.mem_cons_self _ _) (by simp)
  have hp03 : Q₀.partOf v₃ = {v₁, v₂, v₃} :=
    Q₀.partOf_eq_of_mem (h0 ▸ Multiset.mem_cons_self _ _) (by simp)
  have hp11 : Q₁.partOf v₁ = {v₁} :=
    Q₁.partOf_eq_of_mem (h1 ▸ Multiset.mem_cons_self _ _) rfl
  have hp12 : Q₁.partOf v₂ = {v₂, v₃} :=
    Q₁.partOf_eq_of_mem (h1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
  have hp21 : Q₂.partOf v₁ = {v₁, v₃} :=
    Q₂.partOf_eq_of_mem (h2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
  have hp22 : Q₂.partOf v₂ = {v₂} :=
    Q₂.partOf_eq_of_mem (h2 ▸ Multiset.mem_cons_self _ _) rfl
  have hp31 : Q₃.partOf v₁ = {v₁, v₂} :=
    Q₃.partOf_eq_of_mem (h3 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
  have hp32 : Q₃.partOf v₂ = {v₁, v₂} :=
    Q₃.partOf_eq_of_mem (h3 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (by simp)
  have hp33 : Q₃.partOf v₃ = {v₃} :=
    Q₃.partOf_eq_of_mem (h3 ▸ Multiset.mem_cons_self _ _) rfl
  have h01 : Q₀ ≠ Q₁ := fun h ↦
    hv12 (Set.mem_singleton_iff.mp (hp11 ▸ h ▸ hp01 ▸ (by simp : v₂ ∈ ({v₁, v₂, v₃} : Set V)))).symm
  have h02 : Q₀ ≠ Q₂ := fun h ↦
    hv12 (Set.mem_singleton_iff.mp (hp22 ▸ h ▸ hp02 ▸ (by simp : v₁ ∈ ({v₁, v₂, v₃} : Set V))) )
  have h03 : Q₀ ≠ Q₃ := fun h ↦
    hv13 (Set.mem_singleton_iff.mp (hp33 ▸ h ▸ hp03 ▸ (by simp : v₁ ∈ ({v₁, v₂, v₃} : Set V))) )
  have h12 : Q₁ ≠ Q₂ := fun h ↦
    hv13 (Set.mem_singleton_iff.mp (hp11 ▸ h ▸ hp21 ▸ (by simp : v₃ ∈ ({v₁, v₃} : Set V)))).symm
  have h13 : Q₁ ≠ Q₃ := fun h ↦
    hv12 (Set.mem_singleton_iff.mp (hp11 ▸ h ▸ hp31 ▸ (by simp : v₂ ∈ ({v₁, v₂} : Set V)))).symm
  have h23 : Q₂ ≠ Q₃ := fun h ↦
    hv12 (Set.mem_singleton_iff.mp (hp22 ▸ h ▸ hp32 ▸ (by simp : v₁ ∈ ({v₁, v₂} : Set V))))
  have hR1 : ∀ s ∈ R, v₁ ∉ s := fun s hs hm ↦ hR s hs hm (by simp)
  have hR2 : ∀ s ∈ R, v₂ ∉ s := fun s hs hm ↦ hR s hs hm (by simp)
  have hR3 : ∀ s ∈ R, v₃ ∉ s := fun s hs hm ↦ hR s hs hm (by simp)
  have dT1 : ({v₁, v₂, v₃} : Set V) \ {v₁} = {v₂, v₃} :=
    Set.insert_sdiff_self_of_notMem (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
  have dT2 : ({v₁, v₂, v₃} : Set V) \ {v₂} = {v₁, v₃} := by
    rw [Set.insert_comm]
    exact Set.insert_sdiff_self_of_notMem (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
  have dT3 : ({v₁, v₂, v₃} : Set V) \ {v₃} = {v₁, v₂} := by
    rw [Set.pair_comm v₂ v₃, Set.insert_comm]
    exact Set.insert_sdiff_self_of_notMem (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
  have h23s1 : ({v₂, v₃} : Set V) \ {v₁} = {v₂, v₃} :=
    sdiff_singleton_eq_self (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
  have h13s2 : ({v₁, v₃} : Set V) \ {v₂} = {v₁, v₃} :=
    sdiff_singleton_eq_self (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
  have h12s3 : ({v₁, v₂} : Set V) \ {v₃} = {v₁, v₂} :=
    sdiff_singleton_eq_self (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
  have a01 : (bellGraph G k).Adj Q₀ Q₁ := (adjAt_iff.mpr ⟨h01, by
    rw [eraseVertex_eq_of_two_parts h0 hR1, eraseVertex_eq_of_two_parts h1 hR1,
      dT1, Set.empty_sdiff, Set.sdiff_self, h23s1, Multiset.cons_swap]⟩).adj
  have a02 : (bellGraph G k).Adj Q₀ Q₂ := (adjAt_iff.mpr ⟨h02, by
    rw [eraseVertex_eq_of_two_parts h0 hR2, eraseVertex_eq_of_two_parts h2 hR2,
      dT2, Set.empty_sdiff, Set.sdiff_self, h13s2, Multiset.cons_swap]⟩).adj
  have a03 : (bellGraph G k).Adj Q₀ Q₃ := (adjAt_iff.mpr ⟨h03, by
    rw [eraseVertex_eq_of_two_parts h0 hR3, eraseVertex_eq_of_two_parts h3 hR3,
      dT3, Set.empty_sdiff, Set.sdiff_self, h12s3, Multiset.cons_swap]⟩).adj
  have a12 : (bellGraph G k).Adj Q₁ Q₂ := (adjAt_iff.mpr ⟨h12, by
    rw [eraseVertex_eq_of_two_parts h1 hR3, eraseVertex_eq_of_two_parts h2 hR3,
      singleton_sdiff_singleton hv13, pair_sdiff_right hv23,
      singleton_sdiff_singleton hv23, pair_sdiff_right hv13, Multiset.cons_swap]⟩).adj
  have a13 : (bellGraph G k).Adj Q₁ Q₃ := (adjAt_iff.mpr ⟨h13, by
    rw [eraseVertex_eq_of_two_parts h1 hR2, eraseVertex_eq_of_two_parts h3 hR2,
      singleton_sdiff_singleton hv12, pair_sdiff_left hv23,
      singleton_sdiff_singleton hv23.symm, pair_sdiff_right hv12, Multiset.cons_swap]⟩).adj
  have a23 : (bellGraph G k).Adj Q₂ Q₃ := (adjAt_iff.mpr ⟨h23, by
    rw [eraseVertex_eq_of_two_parts h2 hR1, eraseVertex_eq_of_two_parts h3 hR1,
      singleton_sdiff_singleton hv12.symm, pair_sdiff_left hv13,
      singleton_sdiff_singleton hv13.symm, pair_sdiff_left hv12, Multiset.cons_swap]⟩).adj
  have hcl : (bellGraph G k).IsClique ({Q₀, Q₁, Q₂, Q₃} : Set (StablePartition G k)) := by
    intro A hA B hB hAB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | exact a01 | exact a01.symm | exact a02 | exact a02.symm |
        exact a03 | exact a03.symm | exact a12 | exact a12.symm | exact a13 | exact a13.symm |
        exact a23 | exact a23.symm
  have h4 : ({Q₀, Q₁, Q₂, Q₃} : Set (StablePartition G k)).encard = 4 := by
    have h3' : ({Q₁, Q₂, Q₃} : Set (StablePartition G k)).encard = 3 :=
      Set.encard_eq_three.mpr ⟨Q₁, Q₂, Q₃, h12, h13, h23, rfl⟩
    rw [Set.encard_insert_of_notMem (by simp [h01, h02, h03]), h3']; rfl
  have split_fail : ∀ {X : StablePartition G k} {u x : V} {A₁ A₂ B₁ B₂ : StablePartition G k}
      {S₁ S₂ : Set V}, x ≠ u → A₁ ≠ A₂ → B₁ ≠ B₂ → A₁ ≠ B₁ → A₁ ≠ B₂ → A₂ ≠ B₁ →
      ({A₁, A₂, B₁, B₂} : Set (StablePartition G k)) ⊆ {Q₀, Q₁, Q₂, Q₃} →
      A₁.partOf x \ {u} = S₁ → A₂.partOf x \ {u} = S₁ →
      B₁.partOf x \ {u} = S₂ → B₂.partOf x \ {u} = S₂ → S₁ ≠ S₂ →
      ¬ (({Q₀, Q₁, Q₂, Q₃} : Set (StablePartition G k)) \ {X}).Pairwise (AdjAt G k u) := by
    intro X u x A₁ A₂ B₁ B₂ S₁ S₂ hxu hA hB h11 h12' h21 hsub hA1 hA2 hB1 hB2 hS hu
    have chk : ∀ P ∈ ({A₁, A₂, B₁, B₂} : Set _), ∀ Q ∈ ({A₁, A₂, B₁, B₂} : Set _),
        P ≠ Q → P.partOf x \ {u} = S₁ → Q.partOf x \ {u} = S₂ →
        P ≠ X → Q ≠ X → False := fun P hP Q hQ hPQ hPS hQS hPX hQX ↦
      hS (hPS.symm.trans ((StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
        (hu ⟨hsub hP, hPX⟩ ⟨hsub hQ, hQX⟩ hPQ).eraseVertex_eq hxu).trans hQS))
    by_cases hX1 : X = A₁
    · exact chk A₂ (by simp) B₁ (by simp) h21 hA2 hB1
        (fun h ↦ hA (h.trans hX1).symm) (fun h ↦ h11 (hX1.symm.trans h.symm))
    · by_cases hX2 : X = B₁
      · exact chk A₁ (by simp) B₂ (by simp) h12' hA1 hB2
          (fun h ↦ hX1 h.symm) (fun h ↦ hB (hX2.symm.trans h.symm))
      · exact chk A₁ (by simp) B₁ (by simp) h11 hA1 hB1 (Ne.symm hX1) (Ne.symm hX2)
  have hface : ∀ X ∈ ({Q₀, Q₁, Q₂, Q₃} : Set (StablePartition G k)),
      IsTTriangle (({Q₀, Q₁, Q₂, Q₃} : Set (StablePartition G k)) \ {X}) := by
    intro X hX
    refine isTTriangle_iff.mpr ⟨isTClique_iff.mpr ⟨hcl.subset Set.sdiff_subset, fun hs ↦ ?_⟩,
      sdiff_singleton_encard_three h4 hX⟩
    obtain ⟨_, u, hu⟩ := isSClique_iff.mp hs
    by_cases hu1 : u = v₁
    · rw [hu1] at hu
      exact split_fail hv12.symm h01 h23 h02 h03 h12 (by intro Z hZ; exact hZ)
        (by rw [hp02, dT1]) (by rw [hp12, h23s1])
        (by rw [hp22, singleton_sdiff_singleton hv12.symm]) (by rw [hp32, pair_sdiff_left hv12])
        (fun (h : ({v₂, v₃} : Set V) = {v₂}) ↦
          hv23 (Set.mem_singleton_iff.mp (h ▸ (by simp : v₃ ∈ ({v₂, v₃} : Set V)))).symm)
        hu
    · by_cases hu2 : u = v₂
      · rw [hu2] at hu
        exact split_fail hv12 h02 h13 h01 h03 h12.symm
          (by intro Z hZ; rcases hZ with rfl | rfl | rfl | rfl <;> simp)
          (by rw [hp01, dT2]) (by rw [hp21, h13s2])
          (by rw [hp11, singleton_sdiff_singleton hv12]) (by rw [hp31, pair_sdiff_right hv12])
          (fun (h : ({v₁, v₃} : Set V) = {v₁}) ↦
            hv13 (Set.mem_singleton_iff.mp (h ▸ (by simp : v₃ ∈ ({v₁, v₃} : Set V)))).symm)
          hu
      · by_cases hu3 : u = v₃
        · rw [hu3] at hu
          exact split_fail hv13 h03 h12 h01 h02 h13.symm
            (by intro Z hZ; rcases hZ with rfl | rfl | rfl | rfl <;> simp)
            (by rw [hp01, dT3]) (by rw [hp31, h12s3])
            (by rw [hp11, singleton_sdiff_singleton hv13]) (by rw [hp21, pair_sdiff_right hv13])
            (fun (h : ({v₁, v₂} : Set V) = {v₁}) ↦
              hv12 (Set.mem_singleton_iff.mp (h ▸ (by simp : v₂ ∈ ({v₁, v₂} : Set V)))).symm)
            hu
        · have huT : u ∉ ({v₁, v₂, v₃} : Set V) := by simp [hu1, hu2, hu3]
          have h0_s : ({v₁, v₂, v₃} : Set V) \ {u} = {v₁, v₂, v₃} := sdiff_singleton_eq_self huT
          have h1_s : ({v₁} : Set V) \ {u} = {v₁} := singleton_sdiff_singleton (Ne.symm hu1)
          have h13_s : ({v₁, v₃} : Set V) \ {u} = {v₁, v₃} :=
            sdiff_singleton_eq_self (fun h ↦ by rcases h with rfl | rfl <;> contradiction)
          have ne_at : ∀ {P Q : StablePartition G k},
              P.partOf v₁ \ {u} ≠ Q.partOf v₁ \ {u} → ¬ AdjAt G k u P Q :=
            fun hne hadj ↦ hne (StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
              hadj.eraseVertex_eq (Ne.symm hu1))
          have h01_n : ¬ AdjAt G k u Q₀ Q₁ := ne_at <| by
            rw [hp01, hp11, h0_s, h1_s]
            exact fun h ↦ hv12
              (Set.mem_singleton_iff.mp (h ▸ (by simp : v₂ ∈ ({v₁, v₂, v₃} : Set V)))).symm
          have h02_n : ¬ AdjAt G k u Q₀ Q₂ := ne_at <| by
            rw [hp01, hp21, h0_s, h13_s]
            exact fun h ↦ hv12 (by
              have hm : v₂ ∈ ({v₁, v₃} : Set V) := h ▸ by simp
              rcases hm with rfl | rfl <;> contradiction)
          have h12_n : ¬ AdjAt G k u Q₁ Q₂ := ne_at <| by
            rw [hp11, hp21, h1_s, h13_s]
            exact fun h ↦ hv13
              (Set.mem_singleton_iff.mp (h.symm ▸ (by simp : v₃ ∈ ({v₁, v₃} : Set V)))).symm
          rcases hX with rfl | rfl | rfl | rfl
          · exact h12_n (hu ⟨by simp, h01.symm⟩ ⟨by simp, h02.symm⟩ h12)
          · exact h02_n (hu ⟨by simp, h01⟩ ⟨by simp, h12.symm⟩ h02)
          · exact h01_n (hu ⟨by simp, h02⟩ ⟨by simp, h12⟩ h01)
          · exact h01_n (hu ⟨by simp, h03⟩ ⟨by simp, h13⟩ h01)
  exact ⟨h01, h02, h03, h12, h13, h23,
    isFusedTTetrahedron_iff_forall_erase.mpr ⟨hcl, h4, hface⟩⟩

/-! ### Extending `T`-Triangles to Fused `T`-Tetrahedra -/

/-- Every `T`-triangle `K` in `bellGraph G k` extends to a fused `T`-tetrahedron by adding a
single partition outside `K`. -/
theorem exists_fusedTTetrahedron_of_isTTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : IsTTriangle K) :
    ∃ P : StablePartition G k, P ∉ K ∧ IsFusedTTetrahedron (insert P K) := by
  have hK' := isTTriangle_iff.mp hK
  obtain ⟨P₁, P₂, P₃, h12, h13, h23, hKeq⟩ := Set.encard_eq_three.mp hK'.2
  have hT : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := hKeq ▸ hK'.1
  have hc12 : (bellGraph G k).Adj P₁ P₂ := hT.isClique (by simp) (by simp) h12
  have hc23 : (bellGraph G k).Adj P₂ P₃ := hT.isClique (by simp) (by simp) h23
  have hc31 : (bellGraph G k).Adj P₃ P₁ := hT.isClique (by simp) (by simp) h13.symm
  obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, he12, he23, he31⟩ :=
    (isTClique_triangle_iff_singletons hc12 hc23 hc31).mp hT
  have hv₃ : AdjAt G k v₃ P₁ P₂ := (Set.ext_iff.mp he12 v₃).mpr rfl
  have hv₁ : AdjAt G k v₁ P₂ P₃ := (Set.ext_iff.mp he23 v₁).mpr rfl
  have hv₂ : AdjAt G k v₂ P₃ P₁ := (Set.ext_iff.mp he31 v₂).mpr rfl
  have hind : G.IsIndepSet ({v₁, v₂, v₃} : Set V) :=
    indep_realizers_of_isTTriangle hT hv12 hv13 hv23 hv₃ hv₁ hv₂
  obtain ⟨R, hR, hcases⟩ := tTriangle_parts_cases hT hv12 hv13 hv23 hv₃ hv₁ hv₂
  have h12s : ({v₁, v₂} : Set V) ⊆ {v₁, v₂, v₃} := fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  have h13s : ({v₁, v₃} : Set V) ⊆ {v₁, v₂, v₃} := fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  have h23s : ({v₂, v₃} : Set V) ⊆ {v₁, v₂, v₃} := fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  have hdisj_compl : ∀ {A : Set V}, A ⊆ {v₁, v₂, v₃} → ∀ s ∈ R, Disjoint A s :=
    fun hA s hs ↦ Set.disjoint_left.mpr fun x hx hxs ↦ hR s hs hxs (hA hx)
  have hcov_of : ∀ {P₀ : StablePartition G k} {A₀ B₀ A₁ B₁ : Set V},
      P₀.parts = A₀ ::ₘ B₀ ::ₘ R → A₀ ⊆ {v₁, v₂, v₃} → B₀ ⊆ {v₁, v₂, v₃} →
      (∀ x ∈ ({v₁, v₂, v₃} : Set V), x ∈ A₁ ∨ x ∈ B₁) →
      ∀ v : V, (∃ s ∈ R, v ∈ s) ∨ v ∈ A₁ ∨ v ∈ B₁ := by
    intro P₀ A₀ B₀ A₁ B₁ hP₀ hA₀ hB₀ hAB v
    obtain ⟨s, hs, hvs⟩ := P₀.exists_mem v
    rw [hP₀, Multiset.mem_cons, Multiset.mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact Or.inr (hAB v (hA₀ hvs))
    · exact Or.inr (hAB v (hB₀ hvs))
    · exact Or.inl ⟨s, hs, hvs⟩
  rcases hcases with ⟨hP1, hP2, hP3⟩ | ⟨hP1, hP2, hP3⟩ | ⟨hP2, hP1, hP3⟩ | ⟨hP3, hP1, hP2⟩
  · obtain ⟨Q₀, hQ0⟩ := exists_replaceTwoParts P₁ ({v₁, v₂, v₃} : Set V) ∅ R hP1
      disjoint_bot_right (fun s hs ↦ ⟨hdisj_compl Set.Subset.rfl s hs, disjoint_bot_left⟩)
      (hcov_of hP1 (by simp) h23s fun x hx ↦ Or.inl hx) hind (by simp)
    obtain ⟨h01, h02, h03, _, _, _, hfus⟩ :=
      isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR hQ0 hP1 hP2 hP3
    exact ⟨Q₀, by rw [hKeq]; simp [h01, h02, h03], hKeq ▸ hfus⟩
  · obtain ⟨Q₁, hQ1⟩ := exists_replaceTwoParts P₁ ({v₁} : Set V) ({v₂, v₃} : Set V) R hP1
      (Set.disjoint_singleton_left.mpr fun h ↦ by rcases h with h | h <;> contradiction)
      (fun s hs ↦ ⟨hdisj_compl (by simp) s hs, hdisj_compl h23s s hs⟩)
      (hcov_of hP1 Set.Subset.rfl (Set.empty_subset _) fun x hx ↦ by
        rcases hx with rfl | rfl | rfl <;> simp)
      (by simp) (hind.mono h23s)
    obtain ⟨h01, _, _, h12', h13', _, hfus⟩ :=
      isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR hP1 hQ1
        (hP3.trans (Multiset.cons_swap _ _ R)) (hP2.trans (Multiset.cons_swap _ _ R))
    have hset : ({P₁, Q₁, P₃, P₂} : Set (StablePartition G k)) = insert Q₁ K := by
      rw [hKeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ⟨Q₁, by rw [hKeq]; simp [h01.symm, h12', h13'], hset ▸ hfus⟩
  · obtain ⟨Q₂, hQ2⟩ := exists_replaceTwoParts P₂ ({v₂} : Set V) ({v₁, v₃} : Set V) R hP2
      (Set.disjoint_singleton_left.mpr fun h ↦ h.elim (hv12 ∘ Eq.symm) hv23)
      (fun s hs ↦ ⟨hdisj_compl (by simp) s hs, hdisj_compl h13s s hs⟩)
      (hcov_of hP2 Set.Subset.rfl (Set.empty_subset _) fun x hx ↦ by
        rcases hx with rfl | rfl | rfl <;> simp)
      (by simp) (hind.mono h13s)
    obtain ⟨_, h02, _, h12', _, h23', hfus⟩ :=
      isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR hP2
        (hP3.trans (Multiset.cons_swap _ _ R)) hQ2 (hP1.trans (Multiset.cons_swap _ _ R))
    have hset : ({P₂, P₃, Q₂, P₁} : Set (StablePartition G k)) = insert Q₂ K := by
      rw [hKeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ⟨Q₂, by rw [hKeq]; simp [h02.symm, h12'.symm, h23'], hset ▸ hfus⟩
  · obtain ⟨Q₃, hQ3⟩ := exists_replaceTwoParts P₃ ({v₃} : Set V) ({v₁, v₂} : Set V) R hP3
      (Set.disjoint_singleton_left.mpr fun h ↦ h.elim (hv13 ∘ Eq.symm) (hv23 ∘ Eq.symm))
      (fun s hs ↦ ⟨hdisj_compl (by simp) s hs, hdisj_compl h12s s hs⟩)
      (hcov_of hP3 Set.Subset.rfl (Set.empty_subset _) fun x hx ↦ by
        rcases hx with rfl | rfl | rfl <;> simp)
      (by simp) (hind.mono h12s)
    obtain ⟨_, _, h03, _, h13', h23', hfus⟩ :=
      isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR hP3
        (hP2.trans (Multiset.cons_swap _ _ R)) (hP1.trans (Multiset.cons_swap _ _ R)) hQ3
    have hset : ({P₃, P₂, P₁, Q₃} : Set (StablePartition G k)) = insert Q₃ K := by
      rw [hKeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact ⟨Q₃, by rw [hKeq]; simp [h03.symm, h13'.symm, h23'.symm], hset ▸ hfus⟩

/-! ### Four-Clique Dichotomy and Five-Clique Rigidity -/

private theorem isSClique_of_four_faces {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P₁ P₂ P₃ P₄ : StablePartition G k}
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h14 : P₁ ≠ P₄)
    (h23 : P₂ ≠ P₃) (h24 : P₂ ≠ P₄) (h34 : P₃ ≠ P₄)
    (hs123 : IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)))
    (hs124 : IsSClique ({P₁, P₂, P₄} : Set (StablePartition G k)))
    (hs134 : IsSClique ({P₁, P₃, P₄} : Set (StablePartition G k)))
    (hs234 : IsSClique ({P₂, P₃, P₄} : Set (StablePartition G k))) :
    IsSClique ({P₁, P₂, P₃, P₄} : Set (StablePartition G k)) := by
  obtain ⟨_, a, ha⟩ := isSClique_iff.mp hs123
  obtain ⟨_, b, hb⟩ := isSClique_iff.mp hs124
  obtain ⟨_, c, hc⟩ := isSClique_iff.mp hs134
  obtain ⟨_, d, hd⟩ := isSClique_iff.mp hs234
  have ha12 := ha (by simp) (by simp) h12; have ha13 := ha (by simp) (by simp) h13
  have ha23 := ha (by simp) (by simp) h23; have hb12 := hb (by simp) (by simp) h12
  have hb14 := hb (by simp) (by simp) h14; have hb24 := hb (by simp) (by simp) h24
  have hc13 := hc (by simp) (by simp) h13; have hc14 := hc (by simp) (by simp) h14
  have hc34 := hc (by simp) (by simp) h34; have hd23 := hd (by simp) (by simp) h23
  have hd24 := hd (by simp) (by simp) h24
  have build : ∀ {u : V}, AdjAt G k u P₁ P₂ → AdjAt G k u P₁ P₃ → AdjAt G k u P₁ P₄ →
      AdjAt G k u P₂ P₃ → AdjAt G k u P₂ P₄ → AdjAt G k u P₃ P₄ →
      IsSClique ({P₁, P₂, P₃, P₄} : Set (StablePartition G k)) := by
    intro u u12 u13 u14 u23 u24 u34
    rw [isSClique_iff_forall]
    refine ⟨u, fun A hA B hB hAB ↦ ?_⟩
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | exact u12 | exact u12.symm | exact u13 | exact u13.symm |
        exact u14 | exact u14.symm | exact u23 | exact u23.symm | exact u24 | exact u24.symm |
        exact u34 | exact u34.symm
  by_cases hab : a = b
  · have hac : a = c := anchor_uniqueness_triple h34 ha13 (hab ▸ hb14) hc13 hc14
    exact build ha12 ha13 (hab ▸ hb14) ha23 (hab ▸ hb24) (hac ▸ hc34)
  · by_cases hac : a = c
    · exact absurd (anchor_uniqueness_triple h24 ha12 (hac ▸ hc14) hb12 hb14) hab
    · by_cases had : a = d
      · exact absurd (anchor_uniqueness_triple h14 ha12.symm (had ▸ hd24) hb12.symm hb24) hab
      · by_cases hbc : b = c
        · exact absurd (anchor_uniqueness_triple h23 hb12 (hbc ▸ hc13) ha12 ha13).symm hab
        · by_cases hbd : b = d
          · exact absurd
              (anchor_uniqueness_triple h13 hb12.symm (hbd ▸ hd23) ha12.symm ha23).symm hab
          · exfalso
            obtain ⟨_, _, _, _, _, _, hdecomp⟩ := adjAt_double_edge_decomp ha12 hb12 hab
            rcases hdecomp with ⟨hP1, _⟩ | ⟨hP2, _⟩
            · have hp1 := P₁.partOf_eq_of_mem (hP1 ▸ Multiset.mem_cons_self _ _)
                (Set.mem_insert a {b})
              obtain ⟨_, _, _, _, _, _, hdecomp'⟩ := adjAt_double_edge_decomp ha13 hc13 hac
              rcases hdecomp' with ⟨hP1', _⟩ | ⟨_, hP1'⟩
              · have hp1' := P₁.partOf_eq_of_mem (hP1' ▸ Multiset.mem_cons_self _ _)
                  (Set.mem_insert a {c})
                have hm : c ∈ ({a, b} : Set V) := by rw [← hp1, hp1']; simp
                rcases hm with rfl | rfl
                exacts [hac rfl, hbc rfl]
              · have hp1' := P₁.partOf_eq_of_mem (hP1' ▸ Multiset.mem_cons_self _ _) rfl
                exact hab
                  (Set.mem_singleton_iff.mp (by rw [← hp1', hp1]; simp : b ∈ ({a} : Set V))).symm
            · have hp2 := P₂.partOf_eq_of_mem (hP2 ▸ Multiset.mem_cons_self _ _)
                (Set.mem_insert a {b})
              obtain ⟨_, _, _, _, _, _, hdecomp'⟩ := adjAt_double_edge_decomp ha23 hd23 had
              rcases hdecomp' with ⟨hP2', _⟩ | ⟨_, hP2'⟩
              · have hp2' := P₂.partOf_eq_of_mem (hP2' ▸ Multiset.mem_cons_self _ _)
                  (Set.mem_insert a {d})
                have hm : d ∈ ({a, b} : Set V) := by rw [← hp2, hp2']; simp
                rcases hm with rfl | rfl
                exacts [had rfl, hbd rfl]
              · have hp2' := P₂.partOf_eq_of_mem (hP2' ▸ Multiset.mem_cons_self _ _) rfl
                exact hab
                  (Set.mem_singleton_iff.mp (by rw [← hp2', hp2]; simp : b ∈ ({a} : Set V))).symm

/-- Every `4`-element `T`-clique in `bellGraph G k` contains a `T`-triangle. -/
theorem exists_isTTriangle_of_isTClique_four {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : IsTClique K) (h4 : K.encard = 4) :
    ∃ T ⊆ K, T.encard = 3 ∧ IsTTriangle T := by
  by_contra hno
  push Not at hno
  have hS : ∀ T ⊆ K, T.encard = 3 → IsSClique T := fun T hTK hT3 ↦ by
    rcases isSClique_xor_isTClique_of_isClique (hK.isClique.subset hTK) with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact hs
    · exact False.elim (hno T hTK hT3 (isTTriangle_iff.mpr ⟨ht, hT3⟩))
  obtain ⟨P₁, P₂, P₃, P₄, h12, h13, h14, h23, h24, h34, hKeq⟩ := encard_eq_four_elim h4
  have h123 := hS _ (by rw [hKeq]; intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.encard_eq_three.mpr ⟨P₁, P₂, P₃, h12, h13, h23, rfl⟩)
  have h124 := hS _ (by rw [hKeq]; intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.encard_eq_three.mpr ⟨P₁, P₂, P₄, h12, h14, h24, rfl⟩)
  have h134 := hS _ (by rw [hKeq]; intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.encard_eq_three.mpr ⟨P₁, P₃, P₄, h13, h14, h34, rfl⟩)
  have h234 := hS _ (by rw [hKeq]; intro x hx; rcases hx with rfl | rfl | rfl <;> simp)
    (Set.encard_eq_three.mpr ⟨P₂, P₃, P₄, h23, h24, h34, rfl⟩)
  exact hK.not_isSClique (hKeq ▸ isSClique_of_four_faces h12 h13 h14 h23 h24 h34
    h123 h124 h134 h234)

/-- Dichotomy for `4`-cliques in `bellGraph G k`: every `4`-clique is an `S`-clique, a split
`T`-tetrahedron, or a fused `T`-tetrahedron. -/
theorem four_clique_dichotomy {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (h4 : K.encard = 4) :
    IsSClique K ∨ IsSplitTTetrahedron K ∨ IsFusedTTetrahedron K := by
  rcases isSClique_xor_isTClique_of_isClique hK with ⟨hs, _⟩ | ⟨hT, _⟩
  · exact Or.inl hs
  · obtain ⟨T, hTK, hT3, hTT⟩ := exists_isTTriangle_of_isTClique_four hT h4
    obtain ⟨P, hPK, hTeq⟩ := subset_encard_three_of_encard_four h4 hTK hT3
    have hPT : P ∉ T := by rw [hTeq]; exact fun h ↦ h.2 rfl
    have hKeq : K = insert P T := by
      rw [hTeq]; ext Q; exact ⟨fun hQ ↦ by by_cases hQP : Q = P <;> simp [hQ, hQP],
        fun hQ ↦ by rcases hQ with rfl | ⟨hQK, _⟩; exacts [hPK, hQK]⟩
    obtain ⟨P₁, P₂, P₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.mp hT3
    have hT' : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := (isTTriangle_iff.mp hTT).1
    have hc12 : (bellGraph G k).Adj P₁ P₂ := hT'.isClique (by simp) (by simp) h12
    have hc23 : (bellGraph G k).Adj P₂ P₃ := hT'.isClique (by simp) (by simp) h23
    have hc31 : (bellGraph G k).Adj P₃ P₁ := hT'.isClique (by simp) (by simp) h13.symm
    obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, he12, he23, he31⟩ :=
      (isTClique_triangle_iff_singletons hc12 hc23 hc31).mp hT'
    have hv₃ : AdjAt G k v₃ P₁ P₂ := (Set.ext_iff.mp he12 v₃).mpr rfl
    have hv₁ : AdjAt G k v₁ P₂ P₃ := (Set.ext_iff.mp he23 v₁).mpr rfl
    have hv₂ : AdjAt G k v₂ P₃ P₁ := (Set.ext_iff.mp he31 v₂).mpr rfl
    have hPP1 : P ≠ P₁ := fun h ↦ hPT (h ▸ by simp)
    have hPP2 : P ≠ P₂ := fun h ↦ hPT (h ▸ by simp)
    have hPP3 : P ≠ P₃ := fun h ↦ hPT (h ▸ by simp)
    obtain ⟨R, hR, hdecomp⟩ := tTriangle_neighbor_parts_decomp hT' hv12 hv13 hv23 hv₃ hv₁ hv₂
      (hK hPK (hTK (by simp)) hPP1) (hK hPK (hTK (by simp)) hPP2) (hK hPK (hTK (by simp)) hPP3)
    rcases hdecomp with ⟨⟨h1, h2, h3⟩, hP_eq | ⟨R', rfl, hPsing⟩⟩ |
        ⟨h1, h2, h3, hP_eq⟩ | ⟨h2, h1, h3, hP_eq⟩ | ⟨h3, h1, h2, hP_eq⟩
    · obtain ⟨_, _, _, _, _, _, hfus⟩ :=
        isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR hP_eq h1 h2 h3
      exact Or.inr (Or.inr (by rwa [← hKeq] at hfus))
    · refine Or.inr (Or.inl (isSplitTTetrahedron_iff.mpr
        ⟨hK, h4, P, hPK, by rwa [← hTeq], fun Q hQK hQP ↦ ?_⟩))
      have hQT : Q ∈ ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
        rw [hTeq]; exact ⟨hQK, hQP⟩
      have hR1 : ∀ s ∈ R', v₁ ∉ s := fun s hs hm ↦ hR s (Multiset.mem_cons_of_mem hs) hm (by simp)
      have hR2 : ∀ s ∈ R', v₂ ∉ s := fun s hs hm ↦ hR s (Multiset.mem_cons_of_mem hs) hm (by simp)
      have hR3 : ∀ s ∈ R', v₃ ∉ s := fun s hs hm ↦ hR s (Multiset.mem_cons_of_mem hs) hm (by simp)
      have hS_tri : ∀ {A B C : StablePartition G k} {u : V},
          A ≠ B → A ≠ C → B ≠ C → A.eraseVertex u = B.eraseVertex u →
          B.eraseVertex u = C.eraseVertex u → {A, B, C} = K \ {Q} →
          IsSTriangle (K \ {Q}) := by
        intro A B C u hAB hAC hBC heAB heBC hset
        refine isSTriangle_iff.mpr ⟨?_, sdiff_singleton_encard_three h4 hQK⟩
        rw [← hset, isSClique_iff_forall]
        refine ⟨u, fun X hX Y hY hXY ↦ adjAt_iff.mpr ⟨hXY, ?_⟩⟩
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
          first | exact absurd rfl hXY | exact heAB | exact heAB.symm |
            exact heBC | exact heBC.symm | exact heAB.trans heBC | exact (heAB.trans heBC).symm
      rcases hQT with rfl | rfl | rfl
      · have hP_er : P.eraseVertex v₁ = ∅ ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts hPsing hR1, Set.sdiff_self,
            singleton_sdiff_singleton hv12.symm, singleton_sdiff_singleton hv13.symm]
        have hP2_er : P₂.eraseVertex v₁ = ∅ ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts h2 hR1, singleton_sdiff_singleton hv12.symm,
            pair_sdiff_left hv13, Set.empty_sdiff, Multiset.cons_swap ({v₃} : Set V),
            Multiset.cons_swap ∅ ({v₂} : Set V)]
        have hP3_er : P₃.eraseVertex v₁ = ∅ ::ₘ ({v₂} : Set V) ::ₘ ({v₃} : Set V) ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts h3 hR1, singleton_sdiff_singleton hv13.symm,
            pair_sdiff_left hv12, Set.empty_sdiff,
            Multiset.cons_swap ({v₃} : Set V) ({v₂} : Set V),
            Multiset.cons_swap ({v₃} : Set V) (∅ : Set V),
            Multiset.cons_swap ({v₂} : Set V) (∅ : Set V)]
        refine hS_tri hPP2 hPP3 h23 (hP_er.trans hP2_er.symm) (hP2_er.trans hP3_er.symm)
          (by rw [hKeq]; ext X; refine ⟨fun h ↦ ?_, fun ⟨h, hne⟩ ↦ ?_⟩
              · rcases h with rfl | rfl | rfl
                exacts [⟨by simp, hPP1⟩, ⟨by simp, h12.symm⟩, ⟨by simp, h13.symm⟩]
              · rcases h with rfl | rfl | rfl | rfl
                exacts [by simp, absurd rfl hne, by simp, by simp])
      · have hP_er : P.eraseVertex v₂ = ({v₁} : Set V) ::ₘ ∅ ::ₘ ({v₃} : Set V) ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts hPsing hR2, singleton_sdiff_singleton hv12,
            Set.sdiff_self, singleton_sdiff_singleton hv23.symm]
        have hP1_er : P₁.eraseVertex v₂ = ({v₁} : Set V) ::ₘ ∅ ::ₘ ({v₃} : Set V) ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts h1 hR2, singleton_sdiff_singleton hv12,
            pair_sdiff_left hv23, Set.empty_sdiff]; congr 1; exact Multiset.cons_swap _ _ _
        have hP3_er : P₃.eraseVertex v₂ = ({v₁} : Set V) ::ₘ ∅ ::ₘ ({v₃} : Set V) ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts h3 hR2, singleton_sdiff_singleton hv23.symm,
            pair_sdiff_right hv12, Set.empty_sdiff,
            Multiset.cons_swap ({v₃} : Set V) ({v₁} : Set V),
            Multiset.cons_swap ({v₃} : Set V) (∅ : Set V)]
        refine hS_tri hPP1 hPP3 h13 (hP_er.trans hP1_er.symm) (hP1_er.trans hP3_er.symm)
          (by rw [hKeq]; ext X; refine ⟨fun h ↦ ?_, fun ⟨h, hne⟩ ↦ ?_⟩
              · rcases h with rfl | rfl | rfl
                exacts [⟨by simp, hPP2⟩, ⟨by simp, h12⟩, ⟨by simp, h23.symm⟩]
              · rcases h with rfl | rfl | rfl | rfl
                exacts [by simp, by simp, absurd rfl hne, by simp])
      · have hP_er : P.eraseVertex v₃ = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ∅ ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts hPsing hR3, singleton_sdiff_singleton hv13,
            singleton_sdiff_singleton hv23, Set.sdiff_self]
        have hP1_er : P₁.eraseVertex v₃ = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ∅ ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts h1 hR3, singleton_sdiff_singleton hv13,
            pair_sdiff_right hv23, Set.empty_sdiff]
        have hP2_er : P₂.eraseVertex v₃ = ({v₁} : Set V) ::ₘ ({v₂} : Set V) ::ₘ ∅ ::ₘ R' := by
          rw [eraseVertex_eq_of_three_parts h2 hR3, singleton_sdiff_singleton hv23,
            pair_sdiff_right hv13, Set.empty_sdiff, Multiset.cons_swap]
        refine hS_tri hPP1 hPP2 h12 (hP_er.trans hP1_er.symm) (hP1_er.trans hP2_er.symm)
          (by rw [hKeq]; ext X; refine ⟨fun h ↦ ?_, fun ⟨h, hne⟩ ↦ ?_⟩
              · rcases h with rfl | rfl | rfl
                exacts [⟨by simp, hPP3⟩, ⟨by simp, h13⟩, ⟨by simp, h23⟩]
              · rcases h with rfl | rfl | rfl | rfl
                exacts [by simp, by simp, by simp, absurd rfl hne])
    · obtain ⟨_, _, _, _, _, _, hfus⟩ :=
        isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR h1 hP_eq
          (h3.trans (Multiset.cons_swap _ _ R)) (h2.trans (Multiset.cons_swap _ _ R))
      have hset : ({P₁, P, P₃, P₂} : Set (StablePartition G k)) = K := by
        rw [hKeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact Or.inr (Or.inr (hset ▸ hfus))
    · obtain ⟨_, _, _, _, _, _, hfus⟩ :=
        isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR h2
          (h3.trans (Multiset.cons_swap _ _ R)) hP_eq (h1.trans (Multiset.cons_swap _ _ R))
      have hset : ({P₂, P₃, P, P₁} : Set (StablePartition G k)) = K := by
        rw [hKeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact Or.inr (Or.inr (hset ▸ hfus))
    · obtain ⟨_, _, _, _, _, _, hfus⟩ :=
        isFusedTTetrahedron_of_four_parts hv12 hv13 hv23 hR h3
          (h2.trans (Multiset.cons_swap _ _ R)) (h1.trans (Multiset.cons_swap _ _ R)) hP_eq
      have hset : ({P₃, P₂, P₁, P} : Set (StablePartition G k)) = K := by
        rw [hKeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact Or.inr (Or.inr (hset ▸ hfus))

private theorem isSClique_of_forall_three_isSTriangle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K)
    (h3 : 3 ≤ K.encard) (hS : ∀ T ⊆ K, T.encard = 3 → IsSTriangle T) :
    IsSClique K := by
  obtain ⟨T₀, hT₀K, hT₀3⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨A, B, C, hAB, hAC, hBC, hT₀eq⟩ := Set.encard_eq_three.mp hT₀3
  obtain ⟨_, u, hu⟩ := isSClique_iff.mp (isSTriangle_iff.mp (hS T₀ hT₀K hT₀3)).1
  have hadj_A : ∀ X ∈ K, X ≠ A → AdjAt G k u X A := by
    intro X hXK hXA
    by_cases hXT : X ∈ T₀
    · exact hu hXT (hT₀eq ▸ by simp) hXA
    · have hXB : X ≠ B := fun h ↦ hXT (h ▸ hT₀eq ▸ by simp)
      have hXC : X ≠ C := fun h ↦ hXT (h ▸ hT₀eq ▸ by simp)
      let S : Set (StablePartition G k) := {X, A, B, C}
      have hSK : S ⊆ K := fun Z hZ ↦ by
        rcases hZ with rfl | rfl | rfl | rfl
        exacts [hXK, hT₀K (hT₀eq ▸ by simp), hT₀K (hT₀eq ▸ by simp), hT₀K (hT₀eq ▸ by simp)]
      have hsXAB := (isSTriangle_iff.mp (hS _ (fun Z hZ ↦ hSK (by
        rcases hZ with rfl | rfl | rfl <;> simp [S]))
        (Set.encard_eq_three.mpr ⟨X, A, B, hXA, hXB, hAB, rfl⟩))).1
      have hsXAC := (isSTriangle_iff.mp (hS _ (fun Z hZ ↦ hSK (by
        rcases hZ with rfl | rfl | rfl <;> simp [S]))
        (Set.encard_eq_three.mpr ⟨X, A, C, hXA, hXC, hAC, rfl⟩))).1
      have hsXBC := (isSTriangle_iff.mp (hS _ (fun Z hZ ↦ hSK (by
        rcases hZ with rfl | rfl | rfl <;> simp [S]))
        (Set.encard_eq_three.mpr ⟨X, B, C, hXB, hXC, hBC, rfl⟩))).1
      have hsABC := hT₀eq ▸ (isSTriangle_iff.mp (hS T₀ hT₀K hT₀3)).1
      obtain ⟨_, u', hu'⟩ := isSClique_iff.mp
        (isSClique_of_four_faces hXA hXB hXC hAB hAC hBC hsXAB hsXAC hsXBC hsABC)
      have hu'_T : T₀.Pairwise (AdjAt G k u') :=
        hu'.mono (by rw [hT₀eq]; intro Z hZ; rcases hZ with rfl | rfl | rfl <;> simp)
      have huu' : u = u' := anchor_uniqueness (le_of_eq hT₀3.symm) hu hu'_T
      exact huu' ▸ hu' (by simp) (by simp) hXA
  refine isSClique_iff.mpr ⟨hK, u, fun P hPK Q hQK hPQ ↦ ?_⟩
  by_cases hPA : P = A
  · exact hPA ▸ (hadj_A Q hQK (hPA ▸ hPQ.symm)).symm
  · by_cases hQA : Q = A
    · exact hQA ▸ hadj_A P hPK hPA
    · exact (hadj_A P hPK hPA).trans_of_ne (hadj_A Q hQK hQA).symm hPQ

/-- Every clique of order at least `5` in `bellGraph G k` is an `S`-clique. -/
theorem isSClique_of_five_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (h5 : 5 ≤ K.encard) :
    IsSClique K := by
  have hS : ∀ T ⊆ K, T.encard = 3 → IsSTriangle T := fun T hTK hT3 ↦ by
    rcases isSClique_xor_isTClique_of_isClique (hK.subset hTK) with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact isSTriangle_iff.mpr ⟨hs, hT3⟩
    · exfalso
      have hdiff2 : 2 ≤ (K \ T).encard := by
        have hadd := Set.encard_sdiff_add_encard_of_subset hTK
        rw [hT3] at hadd
        cases hd : (K \ T).encard with
        | top => exact le_top
        | coe m =>
          rw [hd] at hadd
          cases hk : K.encard with
          | top => rw [hk] at hadd; exact absurd hadd (by simp)
          | coe n =>
            rw [hk] at h5 hadd
            have hn5 : 5 ≤ n := by exact_mod_cast h5
            have hmn : m + 3 = n := by exact_mod_cast hadd
            exact_mod_cast (by omega : 2 ≤ m)
      obtain ⟨D, hDKT, hD2⟩ := Set.exists_subset_encard_eq hdiff2
      obtain ⟨P, Q, hPQ, rfl⟩ := Set.encard_eq_two.mp hD2
      have hPK : P ∈ K := (hDKT (by simp)).1
      have hQK : Q ∈ K := (hDKT (by simp)).1
      have hPT : P ∉ T := (hDKT (by simp)).2
      have hQT : Q ∉ T := (hDKT (by simp)).2
      obtain ⟨P₁, P₂, P₃, h12, h13, h23, hTeq⟩ := Set.encard_eq_three.mp hT3
      have hT' : IsTClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := hTeq ▸ ht
      have hc12 : (bellGraph G k).Adj P₁ P₂ := hT'.isClique (by simp) (by simp) h12
      have hc23 : (bellGraph G k).Adj P₂ P₃ := hT'.isClique (by simp) (by simp) h23
      have hc31 : (bellGraph G k).Adj P₃ P₁ := hT'.isClique (by simp) (by simp) h13.symm
      obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, he12, he23, he31⟩ :=
        (isTClique_triangle_iff_singletons hc12 hc23 hc31).mp hT'
      have hv₃ : AdjAt G k v₃ P₁ P₂ := (Set.ext_iff.mp he12 v₃).mpr rfl
      have hv₁ : AdjAt G k v₁ P₂ P₃ := (Set.ext_iff.mp he23 v₁).mpr rfl
      have hv₂ : AdjAt G k v₂ P₃ P₁ := (Set.ext_iff.mp he31 v₂).mpr rfl
      exact tTriangle_common_neighbors_not_adj hT' hv12 hv13 hv23 hv₃ hv₁ hv₂
        (hK hPK (hTK (hTeq ▸ by simp)) (fun h ↦ hPT (hTeq ▸ h ▸ by simp)))
        (hK hPK (hTK (hTeq ▸ by simp)) (fun h ↦ hPT (hTeq ▸ h ▸ by simp)))
        (hK hPK (hTK (hTeq ▸ by simp)) (fun h ↦ hPT (hTeq ▸ h ▸ by simp)))
        (hK hQK (hTK (hTeq ▸ by simp)) (fun h ↦ hQT (hTeq ▸ h ▸ by simp)))
        (hK hQK (hTK (hTeq ▸ by simp)) (fun h ↦ hQT (hTeq ▸ h ▸ by simp)))
        (hK hQK (hTK (hTeq ▸ by simp)) (fun h ↦ hQT (hTeq ▸ h ▸ by simp)))
        hPQ (hK hPK hQK hPQ)
  exact isSClique_of_forall_three_isSTriangle hK (le_trans (by decide) h5) hS

/-! ### Bounds and Main Classification Theorem (`thm:clique_classification`) -/

/-- Every `2`-element clique in `bellGraph G k` is an `S`-clique. -/
theorem isSClique_of_encard_eq_two {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (h2 : K.encard = 2) :
    IsSClique K := by
  obtain ⟨P, Q, hPQ, rfl⟩ := Set.encard_eq_two.mp h2
  exact isSClique_pair (hK (by simp) (by simp) hPQ)

/-- Over a nonempty base graph, every clique of order at most `2` in `bellGraph G k` is an
`S`-clique. -/
theorem isSClique_of_encard_le_two {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (h2 : K.encard ≤ 2) :
    IsSClique K := by
  cases h : K.encard with
  | top => rw [h] at h2; exact absurd h2 (by decide)
  | coe n =>
    rw [h] at h2
    have hn : n ≤ 2 := by exact_mod_cast h2
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · have h0 : K = ∅ := Set.encard_eq_zero.mp h
      subst h0; exact isSClique_iff.mpr ⟨hK, Classical.arbitrary V, Set.pairwise_empty _⟩
    · obtain ⟨P, rfl⟩ := Set.encard_eq_one.mp h
      exact isSClique_singleton P
    · exact isSClique_of_encard_eq_two hK h

/-- Every `T`-clique in `bellGraph G k` has order at most `4`. -/
theorem encard_le_four_of_isTClique {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : IsTClique K) : K.encard ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ K.encard := by
    cases h : K.encard with
    | top => exact le_top
    | coe n =>
      rw [h] at hlt
      have hn : ¬ n ≤ 4 := fun hn ↦ hlt (by exact_mod_cast hn)
      exact_mod_cast (by omega : 5 ≤ n)
  exact hK.not_isSClique (isSClique_of_five_le hK.isClique h5)

/-- Every `T`-clique in `bellGraph G k` over a nonempty base graph has order at least `3`. -/
theorem three_le_encard_of_isTClique {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : IsTClique K) : 3 ≤ K.encard := by
  by_contra hlt
  have h2 : K.encard ≤ 2 := by
    cases h : K.encard with
    | top => rw [h] at hlt; exact absurd le_top hlt
    | coe n =>
      rw [h] at hlt
      have hn : ¬ 3 ≤ n := fun hn ↦ hlt (by exact_mod_cast hn)
      exact_mod_cast (by omega : n ≤ 2)
  exact hK.not_isSClique (isSClique_of_encard_le_two hK.isClique h2)

/-- Pairwise mutual exclusivity of the five clique types in `thm:clique_classification`. -/
theorem clique_classification_exclusive {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (K : Set (StablePartition G k)) :
    ¬ (IsCyclicTTriangle K ∧ IsRadialTTriangle K) ∧
    ¬ (IsCyclicTTriangle K ∧ IsSplitTTetrahedron K) ∧
    ¬ (IsCyclicTTriangle K ∧ IsFusedTTetrahedron K) ∧
    ¬ (IsCyclicTTriangle K ∧ IsSClique K) ∧
    ¬ (IsRadialTTriangle K ∧ IsSplitTTetrahedron K) ∧
    ¬ (IsRadialTTriangle K ∧ IsFusedTTetrahedron K) ∧
    ¬ (IsRadialTTriangle K ∧ IsSClique K) ∧
    ¬ (IsSplitTTetrahedron K ∧ IsFusedTTetrahedron K) ∧
    ¬ (IsSplitTTetrahedron K ∧ IsSClique K) ∧
    ¬ (IsFusedTTetrahedron K ∧ IsSClique K) :=
  ⟨not_isCyclicTTriangle_and_isRadialTTriangle K,
   fun ⟨hc, hs⟩ ↦ absurd
     ((isTTriangle_iff.mp hc.isTTriangle).2.symm.trans (isSplitTTetrahedron_iff.mp hs).2.1)
     (by decide),
   fun ⟨hc, hf⟩ ↦ absurd
     ((isTTriangle_iff.mp hc.isTTriangle).2.symm.trans (isFusedTTetrahedron_iff.mp hf).2.1)
     (by decide),
   fun ⟨hc, hs⟩ ↦ (isTTriangle_iff.mp hc.isTTriangle).1.not_isSClique hs,
   fun ⟨hr, hs⟩ ↦ absurd
     ((isTTriangle_iff.mp hr.isTTriangle).2.symm.trans (isSplitTTetrahedron_iff.mp hs).2.1)
     (by decide),
   fun ⟨hr, hf⟩ ↦ absurd
     ((isTTriangle_iff.mp hr.isTTriangle).2.symm.trans (isFusedTTetrahedron_iff.mp hf).2.1)
     (by decide),
   fun ⟨hr, hs⟩ ↦ (isTTriangle_iff.mp hr.isTTriangle).1.not_isSClique hs,
   not_isSplitTTetrahedron_and_isFusedTTetrahedron K,
   fun ⟨hs, hsc⟩ ↦ hs.isTClique.not_isSClique hsc,
   fun ⟨hf, hsc⟩ ↦ hf.isTClique.not_isSClique hsc⟩

private theorem clique_classification_of_cases {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)}
    (hcases : IsCyclicTTriangle K ∨ IsRadialTTriangle K ∨ IsSplitTTetrahedron K ∨
      IsFusedTTetrahedron K ∨ IsSClique K) :
    (IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ IsSClique K) := by
  obtain ⟨e12, e13, e14, e15, e23, e24, e25, e34, e35, e45⟩ :=
    clique_classification_exclusive K
  rcases hcases with h1 | h2 | h3 | h4 | h5
  · exact Or.inl ⟨h1, fun h ↦ e12 ⟨h1, h⟩, fun h ↦ e13 ⟨h1, h⟩,
      fun h ↦ e14 ⟨h1, h⟩, fun h ↦ e15 ⟨h1, h⟩⟩
  · exact Or.inr (Or.inl ⟨fun h ↦ e12 ⟨h, h2⟩, h2, fun h ↦ e23 ⟨h2, h⟩,
      fun h ↦ e24 ⟨h2, h⟩, fun h ↦ e25 ⟨h2, h⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fun h ↦ e13 ⟨h, h3⟩, fun h ↦ e23 ⟨h, h3⟩, h3,
      fun h ↦ e34 ⟨h3, h⟩, fun h ↦ e35 ⟨h3, h⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun h ↦ e14 ⟨h, h4⟩, fun h ↦ e24 ⟨h, h4⟩,
      fun h ↦ e34 ⟨h, h4⟩, h4, fun h ↦ e45 ⟨h4, h⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h ↦ e15 ⟨h, h5⟩, fun h ↦ e25 ⟨h, h5⟩,
      fun h ↦ e35 ⟨h, h5⟩, fun h ↦ e45 ⟨h, h5⟩, h5⟩)))

private theorem clique_classification_cases_of_two_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (h2 : 2 ≤ K.encard) :
    IsCyclicTTriangle K ∨ IsRadialTTriangle K ∨ IsSplitTTetrahedron K ∨
      IsFusedTTetrahedron K ∨ IsSClique K := by
  rcases encard_cases_two_le h2 with h2' | h3 | h4 | h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isSClique_of_encard_eq_two hK h2'))))
  · rcases isSClique_xor_isTClique_of_isClique hK with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
    · rcases triple_vertex (isTTriangle_iff.mpr ⟨ht, h3⟩) with hc | hr
      · exact Or.inl hc
      · exact Or.inr (Or.inl hr)
  · rcases four_clique_dichotomy hK h4 with hs | hsp | hfu
    · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
    · exact Or.inr (Or.inr (Or.inl hsp))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hfu)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isSClique_of_five_le hK h5))))

/-- Theorem `thm:clique_classification` (exhaustive form): every nonempty clique in
`bellGraph G k` over a nonempty base graph is a cyclic `T`-triangle, a radial `T`-triangle,
a split `T`-tetrahedron, a fused `T`-tetrahedron, or an `S`-clique. -/
theorem clique_classification_cases {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (hne : K.Nonempty) :
    IsCyclicTTriangle K ∨ IsRadialTTriangle K ∨ IsSplitTTetrahedron K ∨
      IsFusedTTetrahedron K ∨ IsSClique K := by
  by_cases h1 : K.encard ≤ 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isSClique_of_encard_le_two hK (h1.trans (by decide))))))
  · have h2 : 2 ≤ K.encard := by
      cases h : K.encard with
      | top => exact le_top
      | coe n =>
        rw [h] at h1
        have hn : ¬ n ≤ 1 := fun hn ↦ h1 (by exact_mod_cast hn)
        have hn0 : n ≠ 0 := fun h0 ↦
          hne.ne_empty (Set.encard_eq_zero.mp (by rw [h, h0, Nat.cast_zero]))
        exact_mod_cast (by omega : 2 ≤ n)
    exact clique_classification_cases_of_two_le hK h2

/-- Theorem `thm:clique_classification` (exclusive form): for any nonempty clique `K` in
`bellGraph G k` over a nonempty base graph, exactly one of the five clique types holds. -/
theorem clique_classification {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (hne : K.Nonempty) :
    (IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ IsSClique K) :=
  clique_classification_of_cases (clique_classification_cases hK hne)

/-- Exclusive 5-way classification for cliques of order at least `2` in `bellGraph G k` without
requiring `[Nonempty V]`. -/
theorem clique_classification_of_two_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {K : Set (StablePartition G k)} (hK : (bellGraph G k).IsClique K) (h2 : 2 ≤ K.encard) :
    (IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        IsFusedTTetrahedron K ∧ ¬ IsSClique K) ∨
      (¬ IsCyclicTTriangle K ∧ ¬ IsRadialTTriangle K ∧ ¬ IsSplitTTetrahedron K ∧
        ¬ IsFusedTTetrahedron K ∧ IsSClique K) :=
  clique_classification_of_cases (clique_classification_cases_of_two_le hK h2)

/-- Finite-set version of `thm:clique_classification` matching `K = {P₁, ..., P_m}` with
`1 ≤ K.card`. -/
theorem clique_classification_finset {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    {K : Finset (StablePartition G k)} (hK : (bellGraph G k).IsClique (K : Set _))
    (hpos : 1 ≤ K.card) :
    (IsCyclicTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsRadialTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsSplitTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsFusedTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsSClique (K : Set (StablePartition G k))) ∨
      (¬ IsCyclicTTriangle (K : Set (StablePartition G k)) ∧
        IsRadialTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsSplitTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsFusedTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsSClique (K : Set (StablePartition G k))) ∨
      (¬ IsCyclicTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsRadialTTriangle (K : Set (StablePartition G k)) ∧
        IsSplitTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsFusedTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsSClique (K : Set (StablePartition G k))) ∨
      (¬ IsCyclicTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsRadialTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsSplitTTetrahedron (K : Set (StablePartition G k)) ∧
        IsFusedTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsSClique (K : Set (StablePartition G k))) ∨
      (¬ IsCyclicTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsRadialTTriangle (K : Set (StablePartition G k)) ∧
        ¬ IsSplitTTetrahedron (K : Set (StablePartition G k)) ∧
        ¬ IsFusedTTetrahedron (K : Set (StablePartition G k)) ∧
        IsSClique (K : Set (StablePartition G k))) :=
  clique_classification (K := (K : Set (StablePartition G k))) hK
    (Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos))

end Papers.arxiv_2512_10177
