module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalTreeDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Option-Valued DP Combinators, Degree Lemmas, and Path DP Definitions

This module defines the option-valued arithmetic utilities, `OptSpec` combinators, elimination-tree
degree-counting lemmas, executable Path DP definitions, and the prefix invariant `PathDPInv` for
Corollary 2.18 (`main.tex:910-912`).
-/

public section

namespace Papers.arxiv_2512_08554

open Finset SimpleGraph Cslib.Complexity

/-! ### Option-Valued Integer Arithmetic, Tables, and `OptSpec` Combinators -/

/-- Maximum of two `Option ℤ` values (`none` acts as `-∞`). -/
@[expose] def optMax (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (if x ≤ y then y else x)

theorem optMax_none_left (b : Option ℤ) : optMax none b = b := rfl

theorem optMax_none_right (a : Option ℤ) : optMax a none = a := by cases a <;> rfl

theorem optMax_some (a b : ℤ) : optMax (some a) (some b) = some (if a ≤ b then b else a) := rfl

/-- Addition of two `Option ℤ` values (`none` acts as `-∞`). -/
@[expose] def optAdd (a b : Option ℤ) : Option ℤ :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

/-- Shift an `Option ℤ` by an integer constant `c`. -/
@[expose] def optAddInt (c : ℤ) (a : Option ℤ) : Option ℤ :=
  match a with
  | some x => some (c + x)
  | none => none

theorem optAddInt_none (c : ℤ) : optAddInt c none = none := rfl

theorem optAddInt_some (c x : ℤ) : optAddInt c (some x) = some (c + x) := rfl

/-- Entry lookup in a 2D `Option ℤ` table. -/
@[expose] def optRowEntry (rows : List (List (Option ℤ))) (i j : ℕ) : Option ℤ :=
  (rows.getD i []).getD j none

theorem optRowEntry_apply (rows : List (List (Option ℤ))) (i j : ℕ) :
    optRowEntry rows i j = (rows.getD i []).getD j none := rfl

theorem optRowEntry_nil (i j : ℕ) : optRowEntry [] i j = none := by
  simp [optRowEntry]

/-- Tabulate an `r × c` table of `Option ℤ` values. -/
@[expose] def optTabulate (r c : ℕ) (g : ℕ → ℕ → Option ℤ) : List (List (Option ℤ)) :=
  (List.range r).map fun i ↦ (List.range c).map fun j ↦ g i j

theorem optTabulate_formula (r c : ℕ) (g : ℕ → ℕ → Option ℤ) :
    optTabulate r c g = (List.range r).map fun i ↦ (List.range c).map fun j ↦ g i j := rfl

theorem length_optTabulate (r c : ℕ) (g : ℕ → ℕ → Option ℤ) :
    (optTabulate r c g).length = r := by
  simp [optTabulate]

theorem length_of_mem_optTabulate {r c : ℕ} {g : ℕ → ℕ → Option ℤ} {row : List (Option ℤ)}
    (hrow : row ∈ optTabulate r c g) : row.length = c := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
  simp

theorem optRowEntry_optTabulate_of_lt {r c : ℕ} (g : ℕ → ℕ → Option ℤ) {i j : ℕ}
    (hi : i < r) (hj : j < c) :
    optRowEntry (optTabulate r c g) i j = g i j := by
  simp [optRowEntry, optTabulate, hi, hj]

/-- Specification predicate: `o : Option ℤ` equals the exact maximum of `f` over `{a | P a}`
(and `none` iff `{a | P a}` is empty). -/
@[expose] def OptSpec {α : Type*} (P : α → Prop) (f : α → ℤ) (o : Option ℤ) : Prop :=
  match o with
  | none => ∀ a, ¬ P a
  | some M => (∃ a, P a ∧ f a = M) ∧ ∀ a, P a → f a ≤ M

theorem optSpec_none {α : Type*} (f : α → ℤ) : OptSpec (fun _ ↦ False) f none :=
  fun _ h ↦ h

theorem optSpec_optMax {α : Type*} {P Q : α → Prop} {f : α → ℤ} {o₁ o₂ : Option ℤ}
    (h1 : OptSpec P f o₁) (h2 : OptSpec Q f o₂) :
    OptSpec (fun a ↦ P a ∨ Q a) f (optMax o₁ o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      intro a h; exact h.elim (h1 a) (h2 a)
    | some M =>
      refine ⟨let ⟨a, ha, hf⟩ := h2.1; ⟨a, Or.inr ha, hf⟩, fun a ha ↦ ?_⟩
      rcases ha with hP | hQ
      · exact absurd hP (h1 a)
      · exact h2.2 a hQ
  | some M₁ =>
    cases o₂ with
    | none =>
      refine ⟨let ⟨a, ha, hf⟩ := h1.1; ⟨a, Or.inl ha, hf⟩, fun a ha ↦ ?_⟩
      rcases ha with hP | hQ
      · exact h1.2 a hP
      · exact absurd hQ (h2 a)
    | some M₂ =>
      dsimp only [optMax]
      by_cases hle : M₁ ≤ M₂
      · rw [ite_eq_left hle]
        refine ⟨let ⟨a, ha, hf⟩ := h2.1; ⟨a, Or.inr ha, hf⟩, fun a ha ↦ ?_⟩
        rcases ha with hP | hQ
        · exact le_trans (h1.2 a hP) hle
        · exact h2.2 a hQ
      · rw [ite_eq_right hle]
        refine ⟨let ⟨a, ha, hf⟩ := h1.1; ⟨a, Or.inl ha, hf⟩, fun a ha ↦ ?_⟩
        rcases ha with hP | hQ
        · exact h1.2 a hP
        · exact le_trans (h2.2 a hQ) (le_of_not_ge hle)

theorem optSpec_optAdd {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {f : α → ℤ} {g : β → ℤ} {o₁ o₂ : Option ℤ} (h1 : OptSpec P f o₁) (h2 : OptSpec Q g o₂) :
    OptSpec (fun p : α × β ↦ P p.1 ∧ Q p.2) (fun p ↦ f p.1 + g p.2) (optAdd o₁ o₂) := by
  cases o₁ with
  | none =>
    intro p hp; exact h1 p.1 hp.1
  | some M₁ =>
    cases o₂ with
    | none =>
      intro p hp; exact h2 p.2 hp.2
    | some M₂ =>
      refine ⟨?_, fun p hp ↦ add_le_add (h1.2 p.1 hp.1) (h2.2 p.2 hp.2)⟩
      obtain ⟨a, ha, hfa⟩ := h1.1
      obtain ⟨b, hb, hgb⟩ := h2.1
      exact ⟨(a, b), ⟨ha, hb⟩, by dsimp only; rw [hfa, hgb]⟩

theorem optSpec_optAddInt {α : Type*} {P : α → Prop} {f : α → ℤ} {o : Option ℤ}
    (c : ℤ) (h : OptSpec P f o) :
    OptSpec P (fun a ↦ c + f a) (optAddInt c o) := by
  cases o with
  | none => exact h
  | some M =>
    refine ⟨let ⟨a, ha, hfa⟩ := h.1; ⟨a, ha, by dsimp only; rw [hfa]⟩,
      fun a ha ↦ add_le_add le_rfl (h.2 a ha)⟩

theorem optSpec_image {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {f : α → ℤ} {g : β → ℤ} {o : Option ℤ} (φ : α → β)
    (hPQ : ∀ b, Q b ↔ ∃ a, P a ∧ φ a = b) (hfg : ∀ a, P a → g (φ a) = f a)
    (h : OptSpec P f o) : OptSpec Q g o := by
  cases o with
  | none =>
    intro b hb
    obtain ⟨a, ha, _⟩ := (hPQ b).mp hb
    exact h a ha
  | some M =>
    refine ⟨?_, fun b hb ↦ ?_⟩
    · obtain ⟨a, ha, hfa⟩ := h.1
      exact ⟨φ a, (hPQ (φ a)).mpr ⟨a, ha, rfl⟩, (hfg a ha).trans hfa⟩
    · obtain ⟨a, ha, rfl⟩ := (hPQ b).mp hb
      rw [hfg a ha]; exact h.2 a ha

theorem optSpec_congr {α : Type*} {P Q : α → Prop} {f g : α → ℤ} {o : Option ℤ}
    (hPQ : ∀ a, P a ↔ Q a) (hfg : ∀ a, P a → f a = g a) (h : OptSpec P f o) :
    OptSpec Q g o :=
  optSpec_image id (fun b ↦ ⟨fun hb ↦ ⟨b, (hPQ b).mpr hb, rfl⟩,
    fun ⟨a, ha, heq⟩ ↦ heq ▸ (hPQ a).mp ha⟩) (fun a ha ↦ (hfg a ha).symm) h

/-! ### Degree-Counting Lemmas on Elimination-Forest Bags -/

section DegreeLemmas

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Number of neighbors of `x` in `S`. -/
noncomputable def degIn (S : Finset (Fin n)) (x : Fin n) : ℕ := by
  classical
  exact (S.filter (G.Adj x)).card

theorem degIn_empty (x : Fin n) : degIn G ∅ x = 0 := by
  classical
  simp [degIn]

theorem degIn_eq_card_filter [DecidableRel G.Adj] (S : Finset (Fin n)) (x : Fin n) :
    degIn G S x = (S.filter (G.Adj x)).card := by
  classical
  unfold degIn
  congr 1; ext y; simp

theorem degIn_singleton_of_adj {u x : Fin n} (h : G.Adj x u) : degIn G {u} x = 1 := by
  classical
  unfold degIn; simp [Finset.filter_singleton, h]

theorem degIn_singleton_of_not_adj {u x : Fin n} (h : ¬ G.Adj x u) : degIn G {u} x = 0 := by
  classical
  unfold degIn; simp [Finset.filter_singleton, h]

theorem degIn_union_disjoint {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) (x : Fin n) :
    degIn G (S₁ ∪ S₂) x = degIn G S₁ x + degIn G S₂ x := by
  classical
  unfold degIn
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ S₁) (Finset.filter_subset _ S₂) hdisj)]

theorem degIn_biUnion_disjoint {ι : Type*} (t : Finset ι) (f : ι → Finset (Fin n))
    (hdisj : Set.PairwiseDisjoint (t : Set ι) f) (x : Fin n) :
    degIn G (t.biUnion f) x = ∑ i ∈ t, degIn G (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [degIn]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, degIn_union_disjoint]
    · rw [ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]
    · rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun h ↦ ha (h ▸ hb))

/-- If `I ∪ S` is an induced tree with `I.Nonempty` and `Disjoint I S`, and every vertex of `I` has
zero neighbors in `S`, then `S = ∅`. -/
theorem eq_empty_of_isInducedTree_of_degIn_zero {I S : Finset (Fin n)}
    (htree : IsInducedTree G (I ∪ S)) (hIne : I.Nonempty) (hdisj : Disjoint I S)
    (hzero : ∀ x ∈ I, degIn G S x = 0) : S = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u huS
  obtain ⟨r, hrI⟩ := hIne
  obtain ⟨p⟩ := (isInducedTree_iff.mp htree).connected
    ⟨u, Finset.mem_union_right _ huS⟩ ⟨r, Finset.mem_union_left _ hrI⟩
  have hex : ∀ {a b : ((I ∪ S : Finset (Fin n)) : Set (Fin n))},
      a.1 ∈ S → b.1 ∈ I → (G.induce ((I ∪ S : Finset (Fin n)) : Set (Fin n))).Walk a b →
      ∃ x ∈ I, ∃ v ∈ S, G.Adj x v := by
    intro a b haS hbI q
    induction q with
    | nil => exact absurd haS (Finset.disjoint_left.mp hdisj hbI)
    | @cons x y z hxy _ ih =>
      by_cases hyS : y.1 ∈ S
      · exact ih hyS hbI
      · have hyI : y.1 ∈ I := (Finset.mem_union.mp y.2).resolve_right hyS
        exact ⟨y.1, hyI, x.1, haS, hxy.symm⟩
  obtain ⟨x, hxI, v, hvS, hxv⟩ := hex huS hrI p
  have hpos : 0 < degIn G S x := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, hxv⟩⟩
  have h0 := hzero x hxI
  omega

/-- For `u ∈ elimSub G c`, the neighbors of `u` inside `J ∪ S` coincide with its neighbors inside
`(J ∩ rightN G c) ∪ (S ∩ elimSub G c)`. -/
theorem degIn_child_eq (hpeo : IsIdentityPEO G) (j : Fin n) {J S : Finset (Fin n)}
    (hJsub : J ⊆ insert j (rightN G j))
    (hSsub : S ⊆ (elimChildren G j).biUnion (elimSub G))
    {c : Fin n} (hc : c ∈ elimChildren G j) {u : Fin n} (hu : u ∈ S ∩ elimSub G c) :
    degIn G (J ∪ S) u = degIn G ((J ∩ rightN G c) ∪ (S ∩ elimSub G c)) u := by
  classical
  unfold degIn
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro ⟨hvJ | hvS, huv⟩
    · have hv_notc : v ∉ elimSub G c := by
        intro hvc
        have hlt : v < j := lt_of_le_of_lt (mem_elimSub_le G hvc) (mem_elimChildren_lt G hc)
        rcases Finset.mem_insert.mp (hJsub hvJ) with rfl | hvR
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt ((mem_rightN_iff G).mp hvR).1
      exact ⟨Or.inl ⟨hvJ, adj_mem_rightN_of_mem_elimSub G hpeo (Finset.mem_inter.mp hu).2
        hv_notc huv⟩, huv⟩
    · obtain ⟨c', hc', hvc'⟩ := Finset.mem_biUnion.mp (hSsub hvS)
      have hcc' : c = c' := by
        by_contra hne
        exact not_adj_of_mem_elimSub_children G hpeo hc hc' hne
          (Finset.mem_inter.mp hu).2 hvc' huv
      subst hcc'
      exact ⟨Or.inr ⟨hvS, hvc'⟩, huv⟩
  · rintro ⟨⟨hvJ, _⟩ | ⟨hvS, _⟩, huv⟩
    · exact ⟨Or.inl hvJ, huv⟩
    · exact ⟨Or.inr hvS, huv⟩

/-- If `x ∈ insert j (rightN G j)` and `x ∉ rightN G c`, then `x` has no neighbors in
`S ∩ elimSub G c`. -/
theorem degIn_eq_zero_of_notMem_rightN (hpeo : IsIdentityPEO G) {j c x : Fin n}
    (hc : c ∈ elimChildren G j) (hx : x ∈ insert j (rightN G j)) (hxR : x ∉ rightN G c)
    (S : Finset (Fin n)) : degIn G (S ∩ elimSub G c) x = 0 := by
  classical
  unfold degIn
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨huI, hxu⟩ := Finset.mem_filter.mp hu
  have hx_notc : x ∉ elimSub G c := by
    intro hxc
    have hlt : x < j := lt_of_le_of_lt (mem_elimSub_le G hxc) (mem_elimChildren_lt G hc)
    rcases Finset.mem_insert.mp hx with rfl | hR
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt ((mem_rightN_iff G).mp hR).1
  exact hxR (adj_mem_rightN_of_mem_elimSub G hpeo (Finset.mem_inter.mp huI).2 hx_notc hxu.symm)

/-- **Elimination-tree decomposition of induced paths across a subset `L ⊆ elimChildren G j`**
with 1-vertex interface `J = {x}` (`x ∈ insert j (rightN G j)`). -/
theorem isInducedPath_single_children_iff (hpeo : IsIdentityPEO G) (j : Fin n)
    {x : Fin n} (hx : x ∈ insert j (rightN G j))
    {L : Finset (Fin n)} (hL : L ⊆ elimChildren G j) {S : Finset (Fin n)}
    (hSsub : S ⊆ L.biUnion (elimSub G)) :
    IsInducedPath G (insert x S) ↔
      degIn G S x ≤ 2 ∧
      ∀ c ∈ L,
        if x ∈ rightN G c then
          IsInducedPath G (insert x (S ∩ elimSub G c))
        else S ∩ elimSub G c = ∅ := by
  classical
  have hSsub_all : S ⊆ (elimChildren G j).biUnion (elimSub G) :=
    Subset.trans hSsub (Finset.biUnion_subset_biUnion_of_subset_left _ hL)
  have hJsub : ({x} : Finset (Fin n)) ⊆ insert j (rightN G j) :=
    Finset.singleton_subset_iff.mpr hx
  have hdisjJS : Disjoint ({x} : Finset (Fin n)) S := by
    rw [Finset.disjoint_singleton_left]
    intro hxS
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hSsub_all hxS)
    have hlt : x < j := lt_of_le_of_lt (mem_elimSub_le G hxc) (mem_elimChildren_lt G hc)
    rcases Finset.mem_insert.mp hx with rfl | hR
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt ((mem_rightN_iff G).mp hR).1
  have hSc_empty : ∀ c ∈ elimChildren G j, c ∉ L → S ∩ elimSub G c = ∅ := by
    intro c hc hcL
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨huS, huc⟩ := Finset.mem_inter.mp hu
    obtain ⟨c', hc'L, huc'⟩ := Finset.mem_biUnion.mp (hSsub huS)
    have hne : c ≠ c' := fun h ↦ hcL (h ▸ hc'L)
    exact Finset.disjoint_left.mp (elimSub_disjoint_children G hc (hL hc'L) hne) huc huc'
  have hdeg_x_eq : degIn G (insert x S) x = degIn G S x := by
    rw [← Finset.singleton_union, degIn_union_disjoint G hdisjJS]
    have h0 : degIn G {x} x = 0 := by
      unfold degIn; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv; obtain ⟨hvx, hadj⟩ := Finset.mem_filter.mp hv
      rw [Finset.mem_singleton.mp hvx] at hadj; exact G.loopless.irrefl x hadj
    omega
  rw [isInducedPath_iff_isInducedTree_and_deg_le_two, ← Finset.singleton_union,
    isInducedTree_union_children_iff G hpeo j hJsub (by simp) (by simp) hSsub_all]
  constructor
  · rintro ⟨htree, hdeg⟩
    refine ⟨?_, fun c hcL ↦ ?_⟩
    · have hdx := hdeg x (Finset.mem_union_left _ (Finset.mem_singleton_self x))
      change degIn G ({x} ∪ S) x ≤ 2 at hdx
      rw [Finset.singleton_union, hdeg_x_eq] at hdx
      exact hdx
    · have hc := hL hcL
      have htc := htree c hc
      by_cases hxc : x ∈ rightN G c
      · have hinter : ({x} : Finset (Fin n)) ∩ rightN G c = {x} := by ext y; simp [hxc]
        rw [hinter, ite_eq_left ⟨x, Finset.mem_singleton_self x⟩, Finset.singleton_union] at htc
        rw [ite_eq_left hxc, isInducedPath_iff_isInducedTree_and_deg_le_two]
        refine ⟨htc, fun v hv ↦ ?_⟩
        have hvU : v ∈ ({x} : Finset (Fin n)) ∪ S := by
          rcases Finset.mem_insert.mp hv with rfl | hvSc
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hvSc).1
        have hsub : insert x (S ∩ elimSub G c) ⊆ {x} ∪ S := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hySc
          · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mp hySc).1
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v hvU)
      · have hinter : ({x} : Finset (Fin n)) ∩ rightN G c = ∅ := by
          ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl; exact hxc
        rw [hinter, ite_eq_right Finset.not_nonempty_empty] at htc
        rw [ite_eq_right hxc]; exact htc
  · rintro ⟨hdx, hall⟩
    refine ⟨fun c hc ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hcL : c ∈ L
      · have hSpec := hall c hcL
        by_cases hxc : x ∈ rightN G c
        · have hinter : ({x} : Finset (Fin n)) ∩ rightN G c = {x} := by ext y; simp [hxc]
          rw [ite_eq_left hxc] at hSpec
          rw [hinter, ite_eq_left ⟨x, Finset.mem_singleton_self x⟩, Finset.singleton_union]
          exact hSpec.isInducedTree
        · have hinter : ({x} : Finset (Fin n)) ∩ rightN G c = ∅ := by
            ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; exact hxc
          rw [ite_eq_right hxc] at hSpec
          rw [hinter, ite_eq_right Finset.not_nonempty_empty]
          exact hSpec
      · have hempty := hSc_empty c hc hcL
        split_ifs with hne
        · rw [hempty, Finset.union_empty]
          have hsub : ({x} : Finset (Fin n)) ∩ rightN G c = {x} := by
            obtain ⟨y, hy⟩ := hne
            have hyx : y = x := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
            ext z; simp [hyx ▸ (Finset.mem_inter.mp hy).2]
          rw [hsub]; exact isInducedTree_singleton G x
        · exact hempty
    · rcases Finset.mem_union.mp hv with hvx | hvS
      · rw [Finset.mem_singleton.mp hvx]
        change degIn G ({x} ∪ S) x ≤ 2
        rw [Finset.singleton_union, hdeg_x_eq]; exact hdx
      · obtain ⟨c, hcL, hvc⟩ := Finset.mem_biUnion.mp (hSsub hvS)
        have hc := hL hcL
        have hSpec := hall c hcL
        by_cases hxc : x ∈ rightN G c
        · rw [ite_eq_left hxc, isInducedPath_iff_isInducedTree_and_deg_le_two] at hSpec
          have hinter : ({x} : Finset (Fin n)) ∩ rightN G c = {x} := by ext y; simp [hxc]
          change degIn G ({x} ∪ S) v ≤ 2
          rw [degIn_child_eq G hpeo j hJsub hSsub_all hc (Finset.mem_inter.mpr ⟨hvS, hvc⟩),
            hinter, Finset.singleton_union]
          exact hSpec.2 v (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvS, hvc⟩))
        · rw [ite_eq_right hxc] at hSpec
          have : v ∈ S ∩ elimSub G c := Finset.mem_inter.mpr ⟨hvS, hvc⟩
          rw [hSpec] at this; exact absurd this (Finset.notMem_empty _)

/-- **Elimination-tree decomposition of induced paths across a subset `L ⊆ elimChildren G j`**
with 2-vertex clique interface `J = {x, y}` (`x ≠ y ∈ insert j (rightN G j)`). -/
theorem isInducedPath_pair_children_iff (hpeo : IsIdentityPEO G) (j : Fin n)
    {x y : Fin n} (hx : x ∈ insert j (rightN G j)) (hy : y ∈ insert j (rightN G j)) (hxy : x ≠ y)
    {L : Finset (Fin n)} (hL : L ⊆ elimChildren G j) {S : Finset (Fin n)}
    (hSsub : S ⊆ L.biUnion (elimSub G)) :
    IsInducedPath G ({x, y} ∪ S) ↔
      degIn G S x ≤ 1 ∧ degIn G S y ≤ 1 ∧
      ∀ c ∈ L,
        if x ∈ rightN G c ∧ y ∈ rightN G c then
          IsInducedPath G ({x, y} ∪ (S ∩ elimSub G c))
        else if x ∈ rightN G c then
          IsInducedPath G (insert x (S ∩ elimSub G c)) ∧ degIn G (S ∩ elimSub G c) x ≤ 1
        else if y ∈ rightN G c then
          IsInducedPath G (insert y (S ∩ elimSub G c)) ∧ degIn G (S ∩ elimSub G c) y ≤ 1
        else S ∩ elimSub G c = ∅ := by
  classical
  have hadj_xy : G.Adj x y := by
    rcases Finset.mem_insert.mp hx with rfl | hxR <;>
    rcases Finset.mem_insert.mp hy with rfl | hyR
    · exact absurd rfl hxy
    · exact ((mem_rightN_iff G).mp hyR).2
    · exact ((mem_rightN_iff G).mp hxR).2.symm
    · exact rightN_isClique G hpeo j hxR hyR hxy
  have hSsub_all : S ⊆ (elimChildren G j).biUnion (elimSub G) :=
    Subset.trans hSsub (Finset.biUnion_subset_biUnion_of_subset_left _ hL)
  have hJsub : ({x, y} : Finset (Fin n)) ⊆ insert j (rightN G j) := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']; exact hy
  have hJcard : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
  have hdisjJS : Disjoint ({x, y} : Finset (Fin n)) S := by
    rw [Finset.disjoint_left]
    intro z hzJ hzS
    obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp (hSsub_all hzS)
    have hlt : z < j := lt_of_le_of_lt (mem_elimSub_le G hzc) (mem_elimChildren_lt G hc)
    rcases Finset.mem_insert.mp (hJsub hzJ) with rfl | hR
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt ((mem_rightN_iff G).mp hR).1
  have hdeg_Jx : degIn G ({x, y} : Finset (Fin n)) x = 1 := by
    unfold degIn
    have hfilt : ({x, y} : Finset (Fin n)).filter (G.Adj x) = {y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hadj⟩ ↦ hz.resolve_left (fun h ↦ G.loopless.irrefl x (h ▸ hadj)),
        fun h ↦ ⟨Or.inr h, h ▸ hadj_xy⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hdeg_Jy : degIn G ({x, y} : Finset (Fin n)) y = 1 := by
    unfold degIn
    have hfilt : ({x, y} : Finset (Fin n)).filter (G.Adj y) = {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hadj⟩ ↦ hz.resolve_right (fun h ↦ G.loopless.irrefl y (h ▸ hadj)),
        fun h ↦ ⟨Or.inl h, h ▸ hadj_xy.symm⟩⟩
    rw [hfilt, Finset.card_singleton]
  have hSc_empty : ∀ c ∈ elimChildren G j, c ∉ L → S ∩ elimSub G c = ∅ := by
    intro c hc hcL
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨huS, huc⟩ := Finset.mem_inter.mp hu
    obtain ⟨c', hc'L, huc'⟩ := Finset.mem_biUnion.mp (hSsub huS)
    have hne : c ≠ c' := fun h ↦ hcL (h ▸ hc'L)
    exact Finset.disjoint_left.mp (elimSub_disjoint_children G hc (hL hc'L) hne) huc huc'
  rw [isInducedPath_iff_isInducedTree_and_deg_le_two,
    isInducedTree_union_children_iff G hpeo j hJsub (by omega) (by omega) hSsub_all]
  constructor
  · rintro ⟨htree, hdeg⟩
    have hdx_all : degIn G S x ≤ 1 := by
      have h := hdeg x (Finset.mem_union_left _ (by simp))
      change degIn G ({x, y} ∪ S) x ≤ 2 at h
      rw [degIn_union_disjoint G hdisjJS, hdeg_Jx] at h; omega
    have hdy_all : degIn G S y ≤ 1 := by
      have h := hdeg y (Finset.mem_union_left _ (by simp))
      change degIn G ({x, y} ∪ S) y ≤ 2 at h
      rw [degIn_union_disjoint G hdisjJS, hdeg_Jy] at h; omega
    refine ⟨hdx_all, hdy_all, fun c hcL ↦ ?_⟩
    have hc := hL hcL
    have htc := htree c hc
    have hsub_Sc : S ∩ elimSub G c ⊆ S := Finset.inter_subset_left
    have hdx_c : degIn G (S ∩ elimSub G c) x ≤ 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub_Sc)) hdx_all
    have hdy_c : degIn G (S ∩ elimSub G c) y ≤ 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub_Sc)) hdy_all
    by_cases hxc : x ∈ rightN G c <;> by_cases hyc : y ∈ rightN G c
    · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x, y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hxc) (· ▸ hyc)⟩⟩
      rw [hinter, ite_eq_left ⟨x, by simp⟩] at htc
      rw [ite_eq_left ⟨hxc, hyc⟩, isInducedPath_iff_isInducedTree_and_deg_le_two]
      refine ⟨htc, fun v hv ↦ ?_⟩
      have hsub : {x, y} ∪ (S ∩ elimSub G c) ⊆ {x, y} ∪ S :=
        Finset.union_subset_union_right hsub_Sc
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v (hsub hv))
    · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hz, hzR⟩ ↦ hz.resolve_right (fun h ↦ hyc (h ▸ hzR)),
          fun h ↦ ⟨Or.inl h, h ▸ hxc⟩⟩
      rw [hinter, ite_eq_left ⟨x, by simp⟩, Finset.singleton_union] at htc
      rw [ite_eq_right (by tauto), ite_eq_left hxc]
      refine ⟨(isInducedPath_iff_isInducedTree_and_deg_le_two).mpr ⟨htc, fun v hv ↦ ?_⟩, hdx_c⟩
      have hsub : insert x (S ∩ elimSub G c) ⊆ {x, y} ∪ S := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzSc
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (hsub_Sc hzSc)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v (hsub hv))
    · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {y} := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hz, hzR⟩ ↦ hz.resolve_left (fun h ↦ hxc (h ▸ hzR)), fun h ↦ ⟨Or.inr h, h ▸ hyc⟩⟩
      rw [hinter, ite_eq_left ⟨y, by simp⟩, Finset.singleton_union] at htc
      rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc]
      refine ⟨(isInducedPath_iff_isInducedTree_and_deg_le_two).mpr ⟨htc, fun v hv ↦ ?_⟩, hdy_c⟩
      have hsub : insert y (S ∩ elimSub G c) ⊆ {x, y} ∪ S := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzSc
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (hsub_Sc hzSc)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v (hsub hv))
    · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      rw [hinter, ite_eq_right Finset.not_nonempty_empty] at htc
      rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_right hyc]; exact htc
  · rintro ⟨hdx_all, hdy_all, hall⟩
    refine ⟨fun c hc ↦ ?_, fun v hv ↦ ?_⟩
    · by_cases hcL : c ∈ L
      · have hSpec := hall c hcL
        by_cases hxc : x ∈ rightN G c <;> by_cases hyc : y ∈ rightN G c
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x, y} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hxc) (· ▸ hyc)⟩⟩
          rw [ite_eq_left ⟨hxc, hyc⟩] at hSpec
          rw [hinter, ite_eq_left ⟨x, by simp⟩]; exact hSpec.isInducedTree
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hz, hzR⟩ ↦ hz.resolve_right (fun h ↦ hyc (h ▸ hzR)),
              fun h ↦ ⟨Or.inl h, h ▸ hxc⟩⟩
          rw [ite_eq_right (by tauto), ite_eq_left hxc] at hSpec
          rw [hinter, ite_eq_left ⟨x, by simp⟩, Finset.singleton_union]; exact hSpec.1.isInducedTree
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {y} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hz, hzR⟩ ↦ hz.resolve_left (fun h ↦ hxc (h ▸ hzR)),
              fun h ↦ ⟨Or.inr h, h ▸ hyc⟩⟩
          rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc] at hSpec
          rw [hinter, ite_eq_left ⟨y, by simp⟩, Finset.singleton_union]; exact hSpec.1.isInducedTree
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) <;> assumption
          rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_right hyc] at hSpec
          rw [hinter, ite_eq_right Finset.not_nonempty_empty]; exact hSpec
      · have hempty := hSc_empty c hc hcL
        split_ifs with hne
        · rw [hempty, Finset.union_empty]
          have hI2 : (({x, y} : Finset (Fin n)) ∩ rightN G c).card ≤ 2 :=
            le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
          have hI1 : 1 ≤ (({x, y} : Finset (Fin n)) ∩ rightN G c).card := Finset.card_pos.mpr hne
          have h12 : (({x, y} : Finset (Fin n)) ∩ rightN G c).card = 1 ∨
              (({x, y} : Finset (Fin n)) ∩ rightN G c).card = 2 := by omega
          rcases h12 with h1 | h2
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
            rw [ha]; exact isInducedTree_singleton G a
          · have heq : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x, y} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            rw [heq]; exact isInducedTree_pair hadj_xy
        · exact hempty
    · rcases Finset.mem_union.mp hv with hvJ | hvS
      · rcases Finset.mem_insert.mp hvJ with rfl | hvy
        · change degIn G ({v, y} ∪ S) v ≤ 2
          rw [degIn_union_disjoint G hdisjJS, hdeg_Jx]; omega
        · rw [Finset.mem_singleton.mp hvy]
          change degIn G ({x, y} ∪ S) y ≤ 2
          rw [degIn_union_disjoint G hdisjJS, hdeg_Jy]; omega
      · obtain ⟨c, hcL, hvc⟩ := Finset.mem_biUnion.mp (hSsub hvS)
        have hc := hL hcL
        have hSpec := hall c hcL
        change degIn G ({x, y} ∪ S) v ≤ 2
        rw [degIn_child_eq G hpeo j hJsub hSsub_all hc (Finset.mem_inter.mpr ⟨hvS, hvc⟩)]
        by_cases hxc : x ∈ rightN G c <;> by_cases hyc : y ∈ rightN G c
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x, y} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hxc) (· ▸ hyc)⟩⟩
          rw [ite_eq_left ⟨hxc, hyc⟩, isInducedPath_iff_isInducedTree_and_deg_le_two] at hSpec
          rw [hinter]
          exact hSpec.2 v (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvS, hvc⟩))
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {x} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hz, hzR⟩ ↦ hz.resolve_right (fun h ↦ hyc (h ▸ hzR)),
              fun h ↦ ⟨Or.inl h, h ▸ hxc⟩⟩
          rw [ite_eq_right (by tauto), ite_eq_left hxc] at hSpec
          rw [hinter, Finset.singleton_union]
          exact ((isInducedPath_iff_isInducedTree_and_deg_le_two).mp hSpec.1).2 v
            (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvS, hvc⟩))
        · have hinter : ({x, y} : Finset (Fin n)) ∩ rightN G c = {y} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hz, hzR⟩ ↦ hz.resolve_left (fun h ↦ hxc (h ▸ hzR)),
              fun h ↦ ⟨Or.inr h, h ▸ hyc⟩⟩
          rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_left hyc] at hSpec
          rw [hinter, Finset.singleton_union]
          exact ((isInducedPath_iff_isInducedTree_and_deg_le_two).mp hSpec.1).2 v
            (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvS, hvc⟩))
        · rw [ite_eq_right (by tauto), ite_eq_right hxc, ite_eq_right hyc] at hSpec
          have : v ∈ S ∩ elimSub G c := Finset.mem_inter.mpr ⟨hvS, hvc⟩
          rw [hSpec] at this; exact absurd this (Finset.notMem_empty _)

end DegreeLemmas

/-! ### Executable Bottom-Up Path DP -/

/-- State type of the bottom-up Path DP: `(((p0, p1_1), p1_2), (p2_10, p2_11))`. -/
abbrev PathDPState :=
  ((List ℤ × List (List (Option ℤ))) × List (List (Option ℤ))) ×
    (List (List (List (Option ℤ))) × List (List (List (Option ℤ))))

/-- Single-vertex child fold for interface `{x}` (`x ≥ j`): tracks `(best_deg1, best_deg2)` across
children of `j`. -/
@[expose] def pathFoldSingle (adjBits : List Bool) (n : ℕ)
    (p1_1 p1_2 : List (List (Option ℤ))) (j x : ℕ) : Option ℤ × Option ℤ :=
  (childrenList adjBits n j).foldl
    (fun acc c ↦
      if adjAt adjBits n c x then
        let c1 := optRowEntry p1_1 c x
        let c2 := optRowEntry p1_2 c x
        (optMax acc.1 c1, optMax acc.2 (optMax (optAdd acc.1 c1) c2))
      else acc)
    (none, none)

theorem pathFoldSingle_formula (adjBits : List Bool) (n : ℕ)
    (p1_1 p1_2 : List (List (Option ℤ))) (j x : ℕ) :
    pathFoldSingle adjBits n p1_1 p1_2 j x =
      (childrenList adjBits n j).foldl
        (fun acc c ↦
          if adjAt adjBits n c x then
            let c1 := optRowEntry p1_1 c x
            let c2 := optRowEntry p1_2 c x
            (optMax acc.1 c1, optMax acc.2 (optMax (optAdd acc.1 c1) c2))
          else acc)
        (none, none) := rfl

/-- Pair-vertex child fold for interface `{x, y}` (`x, y ≥ j`): tracks
`((best_10, best_01), best_11)` across children of `j`. -/
@[expose] def pathFoldPair (adjBits : List Bool) (n : ℕ)
    (p1_1 : List (List (Option ℤ))) (p2_10 p2_11 : List (List (List (Option ℤ))))
    (j x y : ℕ) : (Option ℤ × Option ℤ) × Option ℤ :=
  (childrenList adjBits n j).foldl
    (fun acc c ↦
      let hx := adjAt adjBits n c x
      let hy := adjAt adjBits n c y
      let c10 := if hx && hy then optRowEntry (p2_10.getD c []) x y
                 else if hx then optRowEntry p1_1 c x else none
      let c01 := if hx && hy then optRowEntry (p2_10.getD c []) y x
                 else if hy then optRowEntry p1_1 c y else none
      let c11 := if hx && hy then optRowEntry (p2_11.getD c []) x y else none
      ((optMax acc.1.1 c10, optMax acc.1.2 c01),
       optMax acc.2 (optMax c11 (optMax (optAdd acc.1.1 c01) (optAdd acc.1.2 c10)))))
    ((none, none), none)

theorem pathFoldPair_formula (adjBits : List Bool) (n : ℕ)
    (p1_1 : List (List (Option ℤ))) (p2_10 p2_11 : List (List (List (Option ℤ))))
    (j x y : ℕ) :
    pathFoldPair adjBits n p1_1 p2_10 p2_11 j x y =
      (childrenList adjBits n j).foldl
        (fun acc c ↦
          let hx := adjAt adjBits n c x
          let hy := adjAt adjBits n c y
          let c10 := if hx && hy then optRowEntry (p2_10.getD c []) x y
                     else if hx then optRowEntry p1_1 c x else none
          let c01 := if hx && hy then optRowEntry (p2_10.getD c []) y x
                     else if hy then optRowEntry p1_1 c y else none
          let c11 := if hx && hy then optRowEntry (p2_11.getD c []) x y else none
          ((optMax acc.1.1 c10, optMax acc.1.2 c01),
           optMax acc.2 (optMax c11 (optMax (optAdd acc.1.1 c01) (optAdd acc.1.2 c10)))))
        ((none, none), none) := rfl

/-- One bottom-up vertex step `j` of the Path DP. -/
@[expose] def pathDPStep (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ))
    (st : PathDPState) (j : ℕ) : PathDPState :=
  let p0 := st.1.1.1
  let p1_1 := st.1.1.2
  let p1_2 := st.1.2
  let p2_10 := st.2.1
  let p2_11 := st.2.2
  let d2_10Row := optTabulate n n fun a b ↦
    if decide (j < a ∧ j < b ∧ a ≠ b) && adjAt adjBits n j a && adjAt adjBits n j b then
      (pathFoldPair adjBits n p1_1 p2_10 p2_11 j a b).1.1
    else none
  let d2_11Row := optTabulate n n fun a b ↦
    if decide (j < a ∧ j < b ∧ a ≠ b) && adjAt adjBits n j a && adjAt adjBits n j b then
      (pathFoldPair adjBits n p1_1 p2_10 p2_11 j a b).2
    else none
  let d1_1Row := (List.range n).map fun a ↦
    if decide (j < a) && adjAt adjBits n j a then
      let fs := pathFoldSingle adjBits n p1_1 p1_2 j a
      let fp := pathFoldPair adjBits n p1_1 p2_10 p2_11 j j a
      let optJ := optAddInt (vw.getD j 0 + Cslib.rowEntry ew j a) (optMax (some 0) fp.1.1)
      optMax fs.1 optJ
    else none
  let d1_2Row := (List.range n).map fun a ↦
    if decide (j < a) && adjAt adjBits n j a then
      let fs := pathFoldSingle adjBits n p1_1 p1_2 j a
      let fp := pathFoldPair adjBits n p1_1 p2_10 p2_11 j j a
      let optJ := optAddInt (vw.getD j 0 + Cslib.rowEntry ew j a) (optMax fp.1.2 fp.2)
      optMax fs.2 optJ
    else none
  let fsj := pathFoldSingle adjBits n p1_1 p1_2 j j
  let bestWithJ := vw.getD j 0 + (optMax (some 0) (optMax fsj.1 fsj.2)).getD 0
  let d0Val := (childrenList adjBits n j).foldl
    (fun acc c ↦ max acc (p0.getD c 0)) bestWithJ
  (((p0 ++ [d0Val], p1_1 ++ [d1_1Row]), p1_2 ++ [d1_2Row]),
   (p2_10 ++ [d2_10Row], p2_11 ++ [d2_11Row]))

theorem pathDPStep_formula (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ))
    (st : PathDPState) (j : ℕ) :
    pathDPStep adjBits n vw ew st j =
      let p0 := st.1.1.1
      let p1_1 := st.1.1.2
      let p1_2 := st.1.2
      let p2_10 := st.2.1
      let p2_11 := st.2.2
      let d2_10Row := optTabulate n n fun a b ↦
        if decide (j < a ∧ j < b ∧ a ≠ b) && adjAt adjBits n j a && adjAt adjBits n j b then
          (pathFoldPair adjBits n p1_1 p2_10 p2_11 j a b).1.1
        else none
      let d2_11Row := optTabulate n n fun a b ↦
        if decide (j < a ∧ j < b ∧ a ≠ b) && adjAt adjBits n j a && adjAt adjBits n j b then
          (pathFoldPair adjBits n p1_1 p2_10 p2_11 j a b).2
        else none
      let d1_1Row := (List.range n).map fun a ↦
        if decide (j < a) && adjAt adjBits n j a then
          let fs := pathFoldSingle adjBits n p1_1 p1_2 j a
          let fp := pathFoldPair adjBits n p1_1 p2_10 p2_11 j j a
          let optJ := optAddInt (vw.getD j 0 + Cslib.rowEntry ew j a) (optMax (some 0) fp.1.1)
          optMax fs.1 optJ
        else none
      let d1_2Row := (List.range n).map fun a ↦
        if decide (j < a) && adjAt adjBits n j a then
          let fs := pathFoldSingle adjBits n p1_1 p1_2 j a
          let fp := pathFoldPair adjBits n p1_1 p2_10 p2_11 j j a
          let optJ := optAddInt (vw.getD j 0 + Cslib.rowEntry ew j a) (optMax fp.1.2 fp.2)
          optMax fs.2 optJ
        else none
      let fsj := pathFoldSingle adjBits n p1_1 p1_2 j j
      let bestWithJ := vw.getD j 0 + (optMax (some 0) (optMax fsj.1 fsj.2)).getD 0
      let d0Val := (childrenList adjBits n j).foldl
        (fun acc c ↦ max acc (p0.getD c 0)) bestWithJ
      (((p0 ++ [d0Val], p1_1 ++ [d1_1Row]), p1_2 ++ [d1_2Row]),
       (p2_10 ++ [d2_10Row], p2_11 ++ [d2_11Row])) := rfl

/-- Full Path DP table built bottom-up over `j = 0, ..., n - 1`. -/
@[expose] def pathDP (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    PathDPState :=
  (List.range n).foldl (pathDPStep adjBits n vw ew) ((([], []), []), ([], []))

theorem pathDP_formula (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    pathDP adjBits n vw ew =
      (List.range n).foldl (pathDPStep adjBits n vw ew) ((([], []), []), ([], [])) := rfl

/-- Maximum induced-path weight extracted from the Path DP tables on an identity-PEO graph. -/
@[expose] def pathDPMax (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    Option ℤ :=
  if n = 0 then none
  else
    let p0 := (pathDP adjBits n vw ew).1.1.1
    some ((rootsList adjBits n).foldl (fun acc r ↦ max acc (p0.getD r 0)) (p0.getD (n - 1) 0))

theorem pathDPMax_formula (adjBits : List Bool) (n : ℕ) (vw : List ℤ) (ew : List (List ℤ)) :
    pathDPMax adjBits n vw ew =
      if n = 0 then none
      else
        let p0 := (pathDP adjBits n vw ew).1.1.1
        some ((rootsList adjBits n).foldl
          (fun acc r ↦ max acc (p0.getD r 0)) (p0.getD (n - 1) 0)) := rfl

/-- Full polynomial-time optimization solver for Corollary 2.18 (`main.tex:910-912`):
returns `none` if the graph is non-chordal or empty, and `some M` where `M` is the exact maximum
vertex-plus-edge weight of an induced path otherwise. -/
@[expose] def maxWeightInducedPathOpt (inst : WeightedGraphInstance) : Option ℤ :=
  let n := inst.g.n
  let bits := inst.adjBits
  let ord := findPEO bits n
  if ord.length = n then
    pathDPMax (reindexAdjBits bits n ord) n (reindexVWeight inst.vWeightList n ord)
      (reindexEWeight inst.eWeightTable n ord)
  else none

theorem maxWeightInducedPathOpt_formula (inst : WeightedGraphInstance) :
    maxWeightInducedPathOpt inst =
      let n := inst.g.n
      let bits := inst.adjBits
      let ord := findPEO bits n
      if ord.length = n then
        pathDPMax (reindexAdjBits bits n ord) n (reindexVWeight inst.vWeightList n ord)
          (reindexEWeight inst.eWeightTable n ord)
      else none := rfl

/-- Prefix invariant of `pathDP` after processing vertices `0, ..., k - 1` (`k ≤ inst.g.n`). -/
@[expose] def PathDPInv (inst : WeightedGraphInstance) (k : ℕ) (st : PathDPState) : Prop :=
  st.1.1.1.length = k ∧
  st.1.1.2.length = k ∧
  st.1.2.length = k ∧
  st.2.1.length = k ∧
  st.2.2.length = k ∧
  (∀ row ∈ st.1.1.2, row.length = inst.g.n) ∧
  (∀ row ∈ st.1.2, row.length = inst.g.n) ∧
  (∀ mat ∈ st.2.1, mat.length = inst.g.n ∧ ∀ row ∈ mat, row.length = inst.g.n) ∧
  (∀ mat ∈ st.2.2, mat.length = inst.g.n ∧ ∀ row ∈ mat, row.length = inst.g.n) ∧
  (∀ z ∈ st.1.1.1, z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ row ∈ st.1.1.2, ∀ o ∈ row, ∀ z, o = some z → z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ row ∈ st.1.2, ∀ o ∈ row, ∀ z, o = some z → z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ mat ∈ st.2.1, ∀ row ∈ mat, ∀ o ∈ row, ∀ z, o = some z → z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ mat ∈ st.2.2, ∀ row ∈ mat, ∀ o ∈ row, ∀ z, o = some z → z.natAbs ≤ totalAbsWeight inst) ∧
  (∀ j : Fin inst.g.n, j.val < k →
    (∃ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j ∧ IsInducedPath inst.g.graph S ∧
      inducedSubgraphWeight inst S = st.1.1.1.getD j.val 0) ∧
    (∀ S : Finset (Fin inst.g.n), S ⊆ elimSub inst.g.graph j → IsInducedPath inst.g.graph S →
      inducedSubgraphWeight inst S ≤ st.1.1.1.getD j.val 0) ∧
    (∀ a ∈ rightN inst.g.graph j,
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph (insert a S) ∧ degIn inst.g.graph S a = 1)
        (fun S ↦ netWeight inst S {a}) (optRowEntry st.1.1.2 j.val a.val) ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph (insert a S) ∧ degIn inst.g.graph S a = 2)
        (fun S ↦ netWeight inst S {a}) (optRowEntry st.1.2 j.val a.val)) ∧
    (∀ a ∈ rightN inst.g.graph j, ∀ b ∈ rightN inst.g.graph j, a ≠ b →
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph ({a, b} ∪ S) ∧
          degIn inst.g.graph S a = 1 ∧ degIn inst.g.graph S b = 0)
        (fun S ↦ netWeight inst S {a, b}) (optRowEntry (st.2.1.getD j.val []) a.val b.val) ∧
      OptSpec (fun S : Finset (Fin inst.g.n) ↦ S ⊆ elimSub inst.g.graph j ∧
          IsInducedPath inst.g.graph ({a, b} ∪ S) ∧
          degIn inst.g.graph S a = 1 ∧ degIn inst.g.graph S b = 1)
        (fun S ↦ netWeight inst S {a, b}) (optRowEntry (st.2.2.getD j.val []) a.val b.val)))


end Papers.arxiv_2512_08554
