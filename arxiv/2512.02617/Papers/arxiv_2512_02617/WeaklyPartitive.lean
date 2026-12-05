module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.MainTransduction
public import TauCeti.Data.Finset.Laminar
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Weakly-Partitive Set Systems and the Chein–Habib–Maurer Classification

This module formalizes weakly-partitive set systems (`main.tex:214-218`), their strong laminar
sub-systems, and a self-contained proof of the Chein–Habib–Maurer (1981) classification theorem
for primitive weakly-partitive set systems (Complete, Linear, or Prime) together with the
pair-graph criteria distinguishing the three classes.

## Main definitions

- `Overlaps`: two finsets overlap when their intersection and both relative differences are
  nonempty (`¬ Finset.NestedOrDisjoint`).
- `WeaklyPartitiveSystem`: finite nonempty set system containing `univ` and all singletons, closed
  under intersection, union, and set difference of overlapping pairs.
- `WeaklyPartitiveSystem.strongLaminar`: the laminar sub-system of strong sets.
- `WeaklyPartitiveSystem.{IsPrimitive,IsComplete,IsLinearOrder,IsLinear,IsPrime}`: primitive
  classification predicates.

## Main results

- `overlaps_iff_not_nestedOrDisjoint`: equivalence between `Overlaps` and `¬ NestedOrDisjoint`.
- `WeaklyPartitiveSystem.thm_chein_habib_maurer`: every primitive weakly-partitive system on
  `≥ 2` elements is Complete, Linear, or Prime.
- `WeaklyPartitiveSystem.{isComplete_iff_forall_pair,isPrime_iff_no_pair}` and
  `WeaklyPartitiveSystem.isLinear_iff_some_and_not_all_pair`: pair-graph criteria used in the
  MSO-transduction for `cor_partitive`.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Overlapping Finsets and Weakly-Partitive Set Systems -/

/-- Two finsets overlap when `A ∩ B`, `A \ B`, and `B \ A` are all nonempty. -/
def Overlaps {α : Type*} [DecidableEq α] (A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

theorem overlaps_iff {α : Type*} [DecidableEq α] {A B : Finset α} :
    Overlaps A B ↔ (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty := by rfl

theorem Overlaps.symm {α : Type*} [DecidableEq α] {A B : Finset α} (h : Overlaps A B) :
    Overlaps B A := by
  exact ⟨Finset.inter_comm A B ▸ h.1, h.2.2, h.2.1⟩

theorem overlaps_comm {α : Type*} [DecidableEq α] {A B : Finset α} :
    Overlaps A B ↔ Overlaps B A :=
  ⟨Overlaps.symm, Overlaps.symm⟩

theorem overlaps_iff_not_nestedOrDisjoint {α : Type*} [DecidableEq α] {A B : Finset α} :
    Overlaps A B ↔ ¬ Finset.NestedOrDisjoint A B := by
  rw [overlaps_iff, Finset.nestedOrDisjoint_def]
  push Not
  simp only [Finset.not_subset, Finset.not_disjoint_iff, Finset.Nonempty, Finset.mem_inter,
    Finset.mem_sdiff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem not_overlaps_univ_left {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) :
    ¬ Overlaps Finset.univ B := by
  rw [overlaps_iff_not_nestedOrDisjoint, not_not]
  exact Finset.NestedOrDisjoint.of_superset (Finset.subset_univ B)

theorem not_overlaps_singleton_left {α : Type*} [DecidableEq α] (u : α) (B : Finset α) :
    ¬ Overlaps {u} B := by
  rw [overlaps_iff_not_nestedOrDisjoint, not_not, Finset.nestedOrDisjoint_def]
  by_cases hu : u ∈ B
  · exact Or.inl (Finset.singleton_subset_iff.2 hu)
  · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.2 hu))

/-- A finite weakly-partitive set system `(U, 𝒮)` (`main.tex:214-218`): a family of nonempty
subsets of `U` containing `U` and all singletons, closed under `∩`, `∪`, and `\` on overlapping
pairs. -/
structure WeaklyPartitiveSystem (U : Type u) [Fintype U] [DecidableEq U] where
  /-- The finite family `𝒮` of subsets of `U`. -/
  family : Finset (Finset U)
  /-- The full universe `U` belongs to `𝒮`. -/
  univ_mem : Finset.univ ∈ family
  /-- Every set in `𝒮` is nonempty. -/
  nonempty_of_mem : ∀ F ∈ family, F.Nonempty
  /-- Every singleton `{u}` belongs to `𝒮`. -/
  singleton_mem : ∀ u : U, {u} ∈ family
  /-- Closed under intersection of overlapping sets. -/
  inter_mem : ∀ ⦃A B : Finset U⦄, A ∈ family → B ∈ family → Overlaps A B → A ∩ B ∈ family
  /-- Closed under union of overlapping sets. -/
  union_mem : ∀ ⦃A B : Finset U⦄, A ∈ family → B ∈ family → Overlaps A B → A ∪ B ∈ family
  /-- Closed under difference of overlapping sets. -/
  sdiff_mem : ∀ ⦃A B : Finset U⦄, A ∈ family → B ∈ family → Overlaps A B → A \ B ∈ family

namespace WeaklyPartitiveSystem

variable {U : Type u} [Fintype U] [DecidableEq U] (S : WeaklyPartitiveSystem U)

/-- Model `S` as a `{SET}`-structure. -/
@[expose] def toExtStructure : ExtStructure.{u} setVocab where
  Univ := U
  fintypeUniv := inferInstance
  relMap R := nomatch R
  setPredMap
    | .set, Xs => ∃ F ∈ S.family, (F : Set U) = Xs 0

/-- `F` is a strong member of `S` if `F ∈ S.family` and `F` overlaps no member of `S.family`. -/
def IsStrong (F : Finset U) : Prop :=
  F ∈ S.family ∧ ∀ G ∈ S.family, ¬ Overlaps F G

theorem isStrong_iff {F : Finset U} :
    S.IsStrong F ↔ F ∈ S.family ∧ ∀ G ∈ S.family, ¬ Overlaps F G := by rfl

theorem isStrong_univ : S.IsStrong Finset.univ :=
  ⟨S.univ_mem, fun G _ ↦ not_overlaps_univ_left G⟩

theorem isStrong_singleton (u : U) : S.IsStrong {u} :=
  ⟨S.singleton_mem u, fun G _ ↦ not_overlaps_singleton_left u G⟩

/-- The laminar sub-system of all strong members of `S` (`main.tex:214-215`). -/
noncomputable def strongLaminar : LaminarSystem U where
  family := by
    classical
    exact S.family.filter fun F ↦ ∀ G ∈ S.family, ¬ Overlaps F G
  univ_mem := by
    classical
    exact Finset.mem_filter.2 ⟨S.univ_mem, fun G _ ↦ not_overlaps_univ_left G⟩
  nonempty_of_mem F hF := by
    classical
    exact S.nonempty_of_mem F (Finset.mem_filter.1 hF).1
  singleton_mem u := by
    classical
    exact Finset.mem_filter.2 ⟨S.singleton_mem u, fun G _ ↦ not_overlaps_singleton_left u G⟩
  laminar F₁ hF₁ F₂ hF₂ := by
    classical
    have h1 := Finset.mem_filter.1 hF₁
    have h2 := Finset.mem_filter.1 hF₂
    exact overlaps_iff_not_nestedOrDisjoint.not_left.1 (h1.2 F₂ h2.1)

theorem mem_strongLaminar_iff {F : Finset U} :
    F ∈ S.strongLaminar.family ↔ S.IsStrong F := by
  classical
  simp [strongLaminar, isStrong_iff]

/-- `S` is primitive if its only strong sets are `univ` and the singletons. -/
def IsPrimitive : Prop :=
  ∀ F : Finset U, S.IsStrong F → F.card = 1 ∨ F = Finset.univ

theorem isPrimitive_iff :
    S.IsPrimitive ↔ ∀ F : Finset U, S.IsStrong F → F.card = 1 ∨ F = Finset.univ := by rfl

/-- `S` is complete (degenerate) if every nonempty subset of `U` belongs to `S.family`. -/
def IsComplete : Prop :=
  ∀ F : Finset U, F.Nonempty → F ∈ S.family

theorem isComplete_iff : S.IsComplete ↔ ∀ F : Finset U, F.Nonempty → F ∈ S.family := by rfl

/-- `S` is prime if `S.family` contains only singletons and `univ` and `S` is not complete
(equivalently `3 ≤ |U|` and `S` has no nontrivial members). -/
def IsPrime : Prop :=
  ¬ S.IsComplete ∧ ∀ F ∈ S.family, F.card = 1 ∨ F = Finset.univ

theorem isPrime_iff :
    S.IsPrime ↔ ¬ S.IsComplete ∧ ∀ F ∈ S.family, F.card = 1 ∨ F = Finset.univ := by rfl

/-- `e : Fin (Fintype.card U) ≃ U` witnesses that `S` is a linear interval family. -/
def IsLinearOrder (e : Fin (Fintype.card U) ≃ U) : Prop :=
  ∀ F : Finset U, F ∈ S.family ↔
    ∃ a b : Fin (Fintype.card U), a ≤ b ∧
      F = Finset.univ.filter fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b

theorem isLinearOrder_iff (e : Fin (Fintype.card U) ≃ U) :
    S.IsLinearOrder e ↔
      ∀ F : Finset U, F ∈ S.family ↔
        ∃ a b : Fin (Fintype.card U), a ≤ b ∧
          F = Finset.univ.filter fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b := by rfl

/-- `S` is linear if it is not complete and equals the nonempty intervals of some linear order. -/
def IsLinear : Prop :=
  ¬ S.IsComplete ∧ ∃ e : Fin (Fintype.card U) ≃ U, S.IsLinearOrder e

theorem isLinear_iff :
    S.IsLinear ↔ ¬ S.IsComplete ∧ ∃ e : Fin (Fintype.card U) ≃ U, S.IsLinearOrder e := by rfl

/-! ### Self-Contained Proof of the Chein–Habib–Maurer (1981) Classification Theorem -/

/-- The pair graph `G(S)` on `U`: `x ~ y` iff `x ≠ y` and `{x, y} ∈ S.family`. -/
private def pairGraph : SimpleGraph U where
  Adj x y := x ≠ y ∧ ({x, y} : Finset U) ∈ S.family
  symm := ⟨fun x y h ↦ ⟨h.1.symm, Finset.pair_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem walk_length_pos_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) : 0 < w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

/-- Any finite connected simple graph on `≥ 2` vertices has a vertex whose removal leaves a
connected induced subgraph (take a vertex of maximum distance from any fixed root). -/
private theorem exists_noncut_of_connected {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (Sset : Finset V) (hcard : 2 ≤ Sset.card)
    (hconn : (G.induce (Sset : Set V)).Connected) :
    ∃ y ∈ Sset, (G.induce ((Sset.erase y : Finset V) : Set V)).Connected := by
  classical
  let G' := G.induce (Sset : Set V)
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < Sset.card)
  let r' : ↥(Sset : Set V) := ⟨r, hr⟩
  have hex : ∀ u : ↥(Sset : Set V), ∃ n : ℕ, ∃ p : G'.Walk r' u, p.length = n := fun u ↦ by
    obtain ⟨p⟩ := hconn.preconnected r' u
    exact ⟨p.length, p, rfl⟩
  let d : ↥(Sset : Set V) → ℕ := fun u ↦ Nat.find (hex u)
  have hd_spec : ∀ u : ↥(Sset : Set V), ∃ p : G'.Walk r' u, p.length = d u :=
    fun u ↦ Nat.find_spec (hex u)
  have hd_le : ∀ (u : ↥(Sset : Set V)) (p : G'.Walk r' u), d u ≤ p.length :=
    fun u p ↦ Nat.find_min' (hex u) ⟨p, rfl⟩
  have hd_zero : d r' = 0 := Nat.eq_zero_of_le_zero (hd_le r' .nil)
  have huniv_ne : (Finset.univ : Finset ↥(Sset : Set V)).Nonempty := ⟨r', Finset.mem_univ _⟩
  obtain ⟨y', _, hy'_max⟩ := Finset.exists_max_image Finset.univ d huniv_ne
  have hy_ne_r : y'.1 ≠ r := by
    intro hyr
    obtain ⟨z, hzS, hzr⟩ := Finset.exists_mem_ne (show 1 < Sset.card by omega) r
    have hdz_pos : 0 < d ⟨z, hzS⟩ := by
      rcases hd_spec ⟨z, hzS⟩ with ⟨p, hp⟩
      rw [← hp]
      exact walk_length_pos_of_ne p (fun h ↦ hzr (congrArg Subtype.val h).symm)
    have hle := hy'_max ⟨z, hzS⟩ (Finset.mem_univ _)
    have hy'eq : y' = r' := Subtype.ext hyr
    rw [hy'eq, hd_zero] at hle
    omega
  refine ⟨y'.1, y'.2, ?_⟩
  let S' := Sset.erase y'.1
  have hrS' : r ∈ S' := Finset.mem_erase.2 ⟨Ne.symm hy_ne_r, hr⟩
  have hreach_r : ∀ u : ↥(S' : Set V),
      (G.induce (S' : Set V)).Reachable ⟨r, hrS'⟩ u := by
    intro u
    have huS : u.1 ∈ Sset := Finset.mem_of_mem_erase u.2
    have huy : u.1 ≠ y'.1 := (Finset.mem_erase.1 u.2).1
    obtain ⟨p, hp⟩ := hd_spec ⟨u.1, huS⟩
    have hnot_in : y' ∉ p.support := by
      intro hyin
      let q := p.takeUntil y' hyin
      have hq_lt : q.length < p.length := by
        have hdrop := congrArg SimpleGraph.Walk.length (p.take_spec hyin)
        rw [SimpleGraph.Walk.length_append] at hdrop
        have hdrop_pos : 0 < (p.dropUntil y' hyin).length :=
          walk_length_pos_of_ne (p.dropUntil y' hyin) (fun h ↦ huy (congrArg Subtype.val h).symm)
        dsimp only [q]; omega
      have hdy : d y' ≤ q.length := hd_le y' q
      have hdu : d ⟨u.1, huS⟩ ≤ d y' := hy'_max ⟨u.1, huS⟩ (Finset.mem_univ _)
      omega
    -- Transfer the walk `p` in `G.induce Sset` (avoiding `y'`) to `G.induce S'`.
    have hlift : ∀ {a b : ↥(Sset : Set V)} (w : G'.Walk a b),
        y' ∉ w.support →
        ∀ (ha : a.1 ∈ S') (hb : b.1 ∈ S'),
          (G.induce (S' : Set V)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b w
      induction w with
      | nil =>
        intro _ ha hb
        exact SimpleGraph.Reachable.refl _
      | @cons a c b hadj rest ih =>
        intro hny ha hb
        have hcy : c ≠ y' := fun h ↦
          hny (List.mem_cons_of_mem a (h ▸ SimpleGraph.Walk.start_mem_support rest))
        have hcS' : c.1 ∈ S' := Finset.mem_erase.2 ⟨fun h ↦ hcy (Subtype.ext h), c.2⟩
        have hny' : y' ∉ rest.support := fun hm ↦ hny (by simp [hm])
        have hstep : (G.induce (S' : Set V)).Adj ⟨a.1, ha⟩ ⟨c.1, hcS'⟩ := hadj
        exact hstep.reachable.trans (ih hny' hcS' hb)
    exact hlift p hnot_in hrS' u.2
  exact { preconnected := fun u v ↦ (hreach_r u).symm.trans (hreach_r v)
          nonempty := ⟨⟨r, hrS'⟩⟩ }

/-- **CHM1**: If a primitive weakly-partitive system is not prime (has a nontrivial member), its
pair graph has at least one edge. -/
private theorem chm1_exists_edge (hprim : S.IsPrimitive)
    (hnt : ∃ I ∈ S.family, 2 ≤ I.card ∧ I ≠ Finset.univ) :
    ∃ x y : U, S.pairGraph.Adj x y := by
  classical
  let nontriv := S.family.filter fun I ↦ 2 ≤ I.card ∧ I ≠ Finset.univ
  have hne : nontriv.Nonempty := by
    rcases hnt with ⟨I, hI, h2, hne⟩
    exact ⟨I, Finset.mem_filter.2 ⟨hI, h2, hne⟩⟩
  obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image nontriv Finset.card hne
  rcases Finset.mem_filter.1 hI_mem with ⟨hIF, hI2, hInu⟩
  have hnot_strong : ¬ S.IsStrong I := by
    intro hs
    rcases hprim I hs with h1 | hu
    · omega
    · exact hInu hu
  rw [S.isStrong_iff] at hnot_strong
  push Not at hnot_strong
  obtain ⟨J, hJF, hov⟩ := hnot_strong hIF
  have hint_mem : I ∩ J ∈ S.family := S.inter_mem hIF hJF hov
  have hsdiff_mem : I \ J ∈ S.family := S.sdiff_mem hIF hJF hov
  have hsum : (I ∩ J).card + (I \ J).card = I.card := Finset.card_inter_add_card_sdiff I J
  have hint_pos : 1 ≤ (I ∩ J).card := Finset.card_pos.2 hov.1
  have hsdiff_pos : 1 ≤ (I \ J).card := Finset.card_pos.2 hov.2.1
  have hint_lt : (I ∩ J).card < I.card := by omega
  have hsdiff_lt : (I \ J).card < I.card := by omega
  have hint_nu : I ∩ J ≠ Finset.univ := fun hu ↦ by
    have : I.card ≤ (I ∩ J).card := by rw [hu]; exact Finset.card_le_univ I
    omega
  have hsdiff_nu : I \ J ≠ Finset.univ := fun hu ↦ by
    have : I.card ≤ (I \ J).card := by rw [hu]; exact Finset.card_le_univ I
    omega
  have hint_eq1 : (I ∩ J).card = 1 := by
    by_contra hne1
    have h2 : 2 ≤ (I ∩ J).card := by omega
    have hle := hI_min (I ∩ J) (Finset.mem_filter.2 ⟨hint_mem, h2, hint_nu⟩)
    omega
  have hsdiff_eq1 : (I \ J).card = 1 := by
    by_contra hne1
    have h2 : 2 ≤ (I \ J).card := by omega
    have hle := hI_min (I \ J) (Finset.mem_filter.2 ⟨hsdiff_mem, h2, hsdiff_nu⟩)
    omega
  have hIcard2 : I.card = 2 := by omega
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hIcard2
  exact ⟨x, y, hxy, hIF⟩

/-- **CHM2a**: Every nonempty set inducing a connected subgraph of `S.pairGraph` belongs to
`S.family`. -/
private theorem chm2a_mem_of_connected (A : Finset U) (hne : A.Nonempty)
    (hconn : (S.pairGraph.induce (A : Set U)).Connected) : A ∈ S.family := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases h1 : n ≤ 1
    · have hA1 : A.card = 1 := by
        have := Finset.card_pos.2 hne
        omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hA1
      exact S.singleton_mem x
    · by_cases h2 : n = 2
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (hcard.trans h2)
        have hreach := hconn.preconnected ⟨x, by simp⟩ ⟨y, by simp⟩
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact (hxy rfl).elim
        | @cons _ z _ hadj _ =>
          have hzx : z.1 ≠ x := hadj.1.symm
          have hzy : z.1 = y := by
            rcases Finset.mem_insert.1 z.2 with hzx' | hzy'
            · exact (hzx hzx').elim
            · exact Finset.mem_singleton.1 hzy'
          rw [← hzy]
          exact hadj.2
      · have hge2 : 2 ≤ A.card := by omega
        obtain ⟨y, hyA, hconn'⟩ := exists_noncut_of_connected S.pairGraph A hge2 hconn
        let A' := A.erase y
        have hA'card : A'.card = n - 1 := by
          rw [Finset.card_erase_of_mem hyA, hcard]
        have hA'ne : A'.Nonempty := Finset.card_pos.1 (by omega)
        have hA'mem : A' ∈ S.family := ih (n - 1) (by omega) A' hA'ne hconn' hA'card
        -- Find a neighbor `z ∈ A'` of `y` in `S.pairGraph`.
        obtain ⟨x₀, hx₀⟩ := hA'ne
        obtain ⟨p⟩ := hconn.preconnected ⟨y, hyA⟩ ⟨x₀, Finset.mem_of_mem_erase hx₀⟩
        have hex_nb : ∃ z ∈ A', S.pairGraph.Adj z y := by
          cases p with
          | nil => exact ((Finset.mem_erase.1 hx₀).1 rfl).elim
          | @cons _ z _ hadj _ =>
            have hzy : z.1 ≠ y := hadj.1.symm
            exact ⟨z.1, Finset.mem_erase.2 ⟨hzy, z.2⟩, hadj.symm⟩
        obtain ⟨z, hzA', hzy⟩ := hex_nb
        have hzy_mem : ({z, y} : Finset U) ∈ S.family := hzy.2
        have hov : Overlaps A' {z, y} := by
          refine ⟨⟨z, Finset.mem_inter.2 ⟨hzA', by simp⟩⟩, ?_, ?_⟩
          · obtain ⟨w, hwA', hwz⟩ := Finset.exists_mem_ne (show 1 < A'.card by omega) z
            have hwy : w ≠ y := (Finset.mem_erase.1 hwA').1
            refine ⟨w, Finset.mem_sdiff.2 ⟨hwA', ?_⟩⟩
            simp [hwz, hwy]
          · refine ⟨y, Finset.mem_sdiff.2 ⟨by simp, Finset.notMem_erase y A⟩⟩
        have hunion : A' ∪ {z, y} = A := by
          ext u
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton, A']
          constructor
          · rintro (⟨_, huA⟩ | rfl | rfl)
            · exact huA
            · exact Finset.mem_of_mem_erase hzA'
            · exact hyA
          · intro huA
            by_cases huy : u = y
            · exact Or.inr (Or.inr huy)
            · exact Or.inl ⟨huy, huA⟩
        rw [← hunion]
        exact S.union_mem hA'mem hzy_mem hov

/-- Helper: along any walk in `G` from a set `P` to its complement, there is a crossing edge. -/
private theorem exists_crossing_edge_of_walk {V : Type*} {G : SimpleGraph V}
    (P : V → Prop) {a b : V} (p : G.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ u v : V, P u ∧ ¬ P v ∧ G.Adj u v := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons a c b hadj rest ih =>
    by_cases hc : P c
    · exact ih hc hb
    · exact ⟨a, c, ha, hc, hadj⟩

/-- **CHM2b**: If a primitive weakly-partitive system's pair graph has an edge, then its pair
graph is connected. -/
private theorem chm2b_connected_of_exists_edge (hprim : S.IsPrimitive)
    (hedge : ∃ x y : U, S.pairGraph.Adj x y) : S.pairGraph.Connected := by
  classical
  rcases hedge with ⟨x₀, y₀, hxy₀⟩
  let K : Finset U := Finset.univ.filter fun u ↦ S.pairGraph.Reachable x₀ u
  have hx₀K : x₀ ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩
  have hy₀K : y₀ ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy₀.reachable⟩
  have hKcard : 2 ≤ K.card := Finset.one_lt_card.2 ⟨x₀, hx₀K, y₀, hy₀K, hxy₀.1⟩
  have hKconn : (S.pairGraph.induce (K : Set U)).Connected := by
    have hreach : ∀ u : (K : Set U),
        (S.pairGraph.induce (K : Set U)).Reachable ⟨x₀, hx₀K⟩ u := by
      intro u
      obtain ⟨p⟩ := (Finset.mem_filter.1 u.2).2
      have hlift : ∀ {a b : U} (w : S.pairGraph.Walk a b),
          S.pairGraph.Reachable x₀ a →
          ∀ (ha : a ∈ K) (hb : b ∈ K),
            (S.pairGraph.induce (K : Set U)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b w
        induction w with
        | nil => intro _ _ _; exact .refl _
        | @cons a c b hadj rest ih =>
          intro hra ha hb
          have hrc : S.pairGraph.Reachable x₀ c := hra.trans hadj.reachable
          have hcK : c ∈ K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hrc⟩
          have hstep : (S.pairGraph.induce (K : Set U)).Adj ⟨a, ha⟩ ⟨c, hcK⟩ := hadj
          exact hstep.reachable.trans (ih hrc hcK hb)
      exact hlift p (.refl _) hx₀K u.2
    exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v)
            nonempty := ⟨⟨x₀, hx₀K⟩⟩ }
  have hKmem : K ∈ S.family := S.chm2a_mem_of_connected K ⟨x₀, hx₀K⟩ hKconn
  suffices hKuniv : K = Finset.univ by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨x₀⟩ }
    have ha : S.pairGraph.Reachable x₀ a :=
      (Finset.mem_filter.1 (hKuniv.symm ▸ Finset.mem_univ a)).2
    have hb : S.pairGraph.Reachable x₀ b :=
      (Finset.mem_filter.1 (hKuniv.symm ▸ Finset.mem_univ b)).2
    exact ha.symm.trans hb
  by_contra hKnu
  have hKnot_strong : ¬ S.IsStrong K := by
    intro hs
    rcases hprim K hs with h1 | hu
    · omega
    · exact hKnu hu
  rw [S.isStrong_iff] at hKnot_strong
  push Not at hKnot_strong
  let ovK := S.family.filter fun J ↦ Overlaps J K
  have hovK_ne : ovK.Nonempty := by
    obtain ⟨J, hJF, hov⟩ := hKnot_strong hKmem
    exact ⟨J, Finset.mem_filter.2 ⟨hJF, hov.symm⟩⟩
  obtain ⟨J, hJ_mem, hJ_min⟩ := Finset.exists_min_image ovK Finset.card hovK_ne
  rcases Finset.mem_filter.1 hJ_mem with ⟨hJF, hJK⟩
  -- Find a crossing edge `u ~ v` in `K` with `u ∈ J ∩ K`, `v ∈ K \ J`.
  obtain ⟨a, ha⟩ := hJK.1
  obtain ⟨b, hb⟩ := hJK.2.2
  have haK : a ∈ K := (Finset.mem_inter.1 ha).2
  have hbK : b ∈ K := (Finset.mem_sdiff.1 hb).1
  obtain ⟨p⟩ := hKconn.preconnected ⟨a, haK⟩ ⟨b, hbK⟩
  obtain ⟨u', v', huJ, hvJ, huv⟩ :=
    exists_crossing_edge_of_walk (fun w : (K : Set U) ↦ w.1 ∈ J) p
      (Finset.mem_inter.1 ha).1 (Finset.mem_sdiff.1 hb).2
  let u := u'.1; let v := v'.1
  have huJ' : u ∈ J := huJ
  have hvJ' : v ∉ J := hvJ
  have huK : u ∈ K := u'.2
  have hvK : v ∈ K := v'.2
  have huv_adj : S.pairGraph.Adj u v := huv
  have huv_mem : ({u, v} : Finset U) ∈ S.family := huv_adj.2
  -- Step 1: `(J ∩ K).card = 1`, i.e., `J ∩ K = {u}`.
  have hJK_eq : J ∩ K = {u} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hwJ, hwK⟩
      by_contra hwu
      have hwv : w ≠ v := fun h ↦ hvJ' (h ▸ hwJ)
      have hov_uv : Overlaps J {u, v} := by
        refine ⟨⟨u, Finset.mem_inter.2 ⟨huJ', by simp⟩⟩,
          ⟨w, Finset.mem_sdiff.2 ⟨hwJ, by simp [hwu, hwv]⟩⟩,
          ⟨v, Finset.mem_sdiff.2 ⟨by simp, hvJ'⟩⟩⟩
      let J' := J \ {u, v}
      have hJ'F : J' ∈ S.family := S.sdiff_mem hJF huv_mem hov_uv
      obtain ⟨z, hz⟩ := hJK.2.1
      have hzJ : z ∈ J := (Finset.mem_sdiff.1 hz).1
      have hzK : z ∉ K := (Finset.mem_sdiff.1 hz).2
      have hzu : z ≠ u := fun h ↦ hzK (h ▸ huK)
      have hzv : z ≠ v := fun h ↦ hzK (h ▸ hvK)
      have hJ'K : Overlaps J' K :=
        ⟨⟨w, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hwJ, by simp [hwu, hwv]⟩, hwK⟩⟩,
         ⟨z, Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hzJ, by simp [hzu, hzv]⟩, hzK⟩⟩,
         ⟨u, Finset.mem_sdiff.2 ⟨huK, by simp [J']⟩⟩⟩
      have hlt : J'.card < J.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩)
        intro heq
        have : u ∈ J' := heq.symm ▸ huJ
        simp [J'] at this
      have hle := hJ_min J' (Finset.mem_filter.2 ⟨hJ'F, hJ'K⟩)
      omega
    · rintro rfl; exact ⟨huJ, huK⟩
  -- Step 2: `(J \ K).card = 1`.
  have hJsK_card1 : (J \ K).card = 1 := by
    by_contra hne1
    have hpos : 1 ≤ (J \ K).card := Finset.card_pos.2 hJK.2.1
    have hge2 : 2 ≤ (J \ K).card := by omega
    have hnu : J \ K ≠ Finset.univ := fun hu ↦ by
      have : u ∈ J \ K := hu.symm ▸ Finset.mem_univ u
      exact (Finset.mem_sdiff.1 this).2 huK
    have hJsK_F : J \ K ∈ S.family := S.sdiff_mem hJF hKmem hJK
    have hnot_strong : ¬ S.IsStrong (J \ K) := by
      intro hs
      rcases hprim (J \ K) hs with h1 | hu
      · omega
      · exact hnu hu
    rw [S.isStrong_iff] at hnot_strong
    push Not at hnot_strong
    obtain ⟨M, hMF, hovM⟩ := hnot_strong hJsK_F
    obtain ⟨a', ha'⟩ := hovM.1
    obtain ⟨b', hb'⟩ := hovM.2.1
    obtain ⟨w', hw'⟩ := hovM.2.2
    have ha'J : a' ∈ J := (Finset.mem_sdiff.1 (Finset.mem_inter.1 ha').1).1
    have ha'nK : a' ∉ K := (Finset.mem_sdiff.1 (Finset.mem_inter.1 ha').1).2
    have ha'M : a' ∈ M := (Finset.mem_inter.1 ha').2
    have hb'J : b' ∈ J := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hb').1).1
    have hb'nK : b' ∉ K := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hb').1).2
    have hb'nM : b' ∉ M := (Finset.mem_sdiff.1 hb').2
    have hw'M : w' ∈ M := (Finset.mem_sdiff.1 hw').1
    have hw'not : w' ∉ J \ K := (Finset.mem_sdiff.1 hw').2
    by_cases huM : u ∈ M
    · by_cases hMJ : M ⊆ J
      · have hMK : Overlaps M K :=
          ⟨⟨u, Finset.mem_inter.2 ⟨huM, huK⟩⟩,
           ⟨a', Finset.mem_sdiff.2 ⟨ha'M, ha'nK⟩⟩,
           ⟨v, Finset.mem_sdiff.2 ⟨hvK, fun hvM ↦ hvJ (hMJ hvM)⟩⟩⟩
        have hlt : M.card < J.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨hMJ, fun heq ↦ hb'nM (heq.symm ▸ hb'J)⟩)
        have hle := hJ_min M (Finset.mem_filter.2 ⟨hMF, hMK⟩)
        omega
      · obtain ⟨z, hzM, hznJ⟩ := Finset.not_subset.1 hMJ
        have hovJM : Overlaps J M :=
          ⟨⟨u, Finset.mem_inter.2 ⟨huJ, huM⟩⟩,
           ⟨b', Finset.mem_sdiff.2 ⟨hb'J, hb'nM⟩⟩,
           ⟨z, Finset.mem_sdiff.2 ⟨hzM, hznJ⟩⟩⟩
        let J' := J ∩ M
        have hJ'F : J' ∈ S.family := S.inter_mem hJF hMF hovJM
        have hJ'K : Overlaps J' K :=
          ⟨⟨u, Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨huJ, huM⟩, huK⟩⟩,
           ⟨a', Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨ha'J, ha'M⟩, ha'nK⟩⟩,
           ⟨v, Finset.mem_sdiff.2 ⟨hvK, fun hv' ↦ hvJ (Finset.mem_inter.1 hv').1⟩⟩⟩
        have hlt : J'.card < J.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.inter_subset_left, fun heq ↦ hb'nM (Finset.mem_inter.1 (heq.symm ▸ hb'J)).2⟩)
        have hle := hJ_min J' (Finset.mem_filter.2 ⟨hJ'F, hJ'K⟩)
        omega
    · have hw'nJ : w' ∉ J := by
        intro hw'J
        have hw'K : w' ∈ K := by
          by_contra h
          exact hw'not (Finset.mem_sdiff.2 ⟨hw'J, h⟩)
        have hw'u : w' = u := Finset.mem_singleton.1 (hJK_eq ▸ Finset.mem_inter.2 ⟨hw'J, hw'K⟩)
        exact huM (hw'u ▸ hw'M)
      have hovJM : Overlaps J M :=
        ⟨⟨a', Finset.mem_inter.2 ⟨ha'J, ha'M⟩⟩,
         ⟨u, Finset.mem_sdiff.2 ⟨huJ, huM⟩⟩,
         ⟨w', Finset.mem_sdiff.2 ⟨hw'M, hw'nJ⟩⟩⟩
      let J' := J \ M
      have hJ'F : J' ∈ S.family := S.sdiff_mem hJF hMF hovJM
      have hJ'K : Overlaps J' K :=
        ⟨⟨u, Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨huJ, huM⟩, huK⟩⟩,
         ⟨b', Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hb'J, hb'nM⟩, hb'nK⟩⟩,
         ⟨v, Finset.mem_sdiff.2 ⟨hvK, fun hv' ↦ hvJ (Finset.mem_sdiff.1 hv').1⟩⟩⟩
      have hlt : J'.card < J.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.sdiff_subset, fun heq ↦ (Finset.mem_sdiff.1 (heq.symm ▸ ha'J)).2 ha'M⟩)
      have hle := hJ_min J' (Finset.mem_filter.2 ⟨hJ'F, hJ'K⟩)
      omega
  -- Step 3: `J = {u, z}` with `z ∉ K`, giving an edge leaving `K` — contradiction!
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.1 hJsK_card1
  have hz_mem : z ∈ J \ K := hz_eq ▸ Finset.mem_singleton_self z
  have hzJ : z ∈ J := (Finset.mem_sdiff.1 hz_mem).1
  have hznK : z ∉ K := (Finset.mem_sdiff.1 hz_mem).2
  have huz : u ≠ z := fun h ↦ hznK (h ▸ huK)
  have hJ_pair : J = {u, z} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hwJ
      by_cases hwK : w ∈ K
      · left; exact Finset.mem_singleton.1 (hJK_eq ▸ Finset.mem_inter.2 ⟨hwJ, hwK⟩)
      · right; exact Finset.mem_singleton.1 (hz_eq ▸ Finset.mem_sdiff.2 ⟨hwJ, hwK⟩)
    · rintro (rfl | rfl)
      · exact huJ'
      · exact hzJ
  have hadj_uz : S.pairGraph.Adj u z := ⟨huz, hJ_pair ▸ hJF⟩
  have hreach_z : S.pairGraph.Reachable x₀ z :=
    (Finset.mem_filter.1 huK).2.trans hadj_uz.reachable
  exact hznK (Finset.mem_filter.2 ⟨Finset.mem_univ _, hreach_z⟩)

/-- **CHM3**: If `S.pairGraph` is connected and some vertex has 3 distinct neighbors, then
`S.pairGraph = ⊤` and `S` is complete. -/
private theorem chm3_complete_of_deg_ge_three (hconn : S.pairGraph.Connected)
    (hdeg3 : ∃ x a b c : U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      S.pairGraph.Adj x a ∧ S.pairGraph.Adj x b ∧ S.pairGraph.Adj x c) :
    S.IsComplete := by
  classical
  -- Step 1: Any vertex with 3 distinct neighbors makes all its neighbors pairwise adjacent.
  have hnb_clique : ∀ (x a b c : U), a ≠ b → a ≠ c → b ≠ c →
      S.pairGraph.Adj x a → S.pairGraph.Adj x b → S.pairGraph.Adj x c →
      S.pairGraph.Adj a b := by
    intro x a b c hab hac hbc hxa hxb hxc
    have hxab_conn : (S.pairGraph.induce (({x, a, b} : Finset U) : Set U)).Connected := by
      have hrx : ∀ w : ↥(({x, a, b} : Finset U) : Set U),
          (S.pairGraph.induce (({x, a, b} : Finset U) : Set U)).Reachable ⟨x, by simp⟩ w := by
        intro w
        rcases Finset.mem_insert.1 w.2 with hw | hw
        · have hwx : (⟨x, by simp⟩ : ↥(({x, a, b} : Finset U) : Set U)) = w := Subtype.ext hw.symm
          exact hwx ▸ .refl _
        · rcases Finset.mem_insert.1 hw with hw | hw
          · have hst : (S.pairGraph.induce (({x, a, b} : Finset U) : Set U)).Adj
                ⟨x, by simp⟩ w := by change S.pairGraph.Adj x w.1; rw [hw]; exact hxa
            exact hst.reachable
          · have hwb : w.1 = b := Finset.mem_singleton.1 hw
            have hst : (S.pairGraph.induce (({x, a, b} : Finset U) : Set U)).Adj
                ⟨x, by simp⟩ w := by change S.pairGraph.Adj x w.1; rw [hwb]; exact hxb
            exact hst.reachable
      exact { preconnected := fun u v ↦ (hrx u).symm.trans (hrx v)
              nonempty := ⟨⟨x, by simp⟩⟩ }
    have hxab_mem : ({x, a, b} : Finset U) ∈ S.family :=
      S.chm2a_mem_of_connected {x, a, b} ⟨x, by simp⟩ hxab_conn
    have hov : Overlaps {x, a, b} {x, c} := by
      refine ⟨⟨x, Finset.mem_inter.2 ⟨by simp, by simp⟩⟩,
        ⟨a, Finset.mem_sdiff.2 ⟨by simp, by simp [hxa.1.symm, hac]⟩⟩,
        ⟨c, Finset.mem_sdiff.2 ⟨by simp, by simp [hxc.1.symm, hac.symm, hbc.symm]⟩⟩⟩
    have hsdiff : ({x, a, b} : Finset U) \ {x, c} = {a, b} := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), fun h ↦ h.elim (fun h ↦ hxa.1 h.symm) (fun h ↦ hac h)⟩
        · exact ⟨Or.inr (Or.inr rfl), fun h ↦ h.elim (fun h ↦ hxb.1 h.symm) (fun h ↦ hbc h)⟩
    exact ⟨hab, hsdiff ▸ S.sdiff_mem hxab_mem hxc.2 hov⟩
  -- Step 2: Any vertex `x` of degree `≥ 3` is adjacent to every other vertex of `U`.
  have hall_adj : ∀ x : U,
      (∃ a b c : U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        S.pairGraph.Adj x a ∧ S.pairGraph.Adj x b ∧ S.pairGraph.Adj x c) →
      ∀ z : U, x ≠ z → S.pairGraph.Adj x z := by
    intro x ⟨a, b, c, hab, hac, hbc, hxa, hxb, hxc⟩ z hxz
    by_contra hnot
    let P : U → Prop := fun u ↦ u = x ∨ S.pairGraph.Adj x u
    have hPx : P x := Or.inl rfl
    have hnPz : ¬ P z := fun h ↦ h.elim (fun h ↦ hxz h.symm) hnot
    obtain ⟨p⟩ := hconn.preconnected x z
    obtain ⟨y, w, hPy, hnPw, hyw⟩ := exists_crossing_edge_of_walk P p hPx hnPz
    have hyx : y ≠ x := fun h ↦ hnPw (Or.inr (h ▸ hyw))
    have hxy : S.pairGraph.Adj x y := hPy.resolve_left hyx
    -- Pick two neighbors `u₁, u₂` of `x` distinct from `y`.
    have h2nb : ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ u₁ ≠ y ∧ u₂ ≠ y ∧
        S.pairGraph.Adj x u₁ ∧ S.pairGraph.Adj x u₂ := by
      by_cases hay : a = y
      · subst hay; exact ⟨b, c, hbc, hab.symm, hac.symm, hxb, hxc⟩
      · by_cases hby : b = y
        · subst hby; exact ⟨a, c, hac, hay, hbc.symm, hxa, hxc⟩
        · exact ⟨a, b, hab, hay, hby, hxa, hxb⟩
    obtain ⟨u₁, u₂, hu12, hu1y, hu2y, hxu1, hxu2⟩ := h2nb
    have hyu1 : S.pairGraph.Adj y u₁ :=
      hnb_clique x y u₁ u₂ hu1y.symm hu2y.symm hu12 hxy hxu1 hxu2
    have hwx : w ≠ x := fun h ↦ hnPw (Or.inl h)
    have hwu1 : w ≠ u₁ := fun h ↦ hnPw (Or.inr (h ▸ hxu1))
    have hxw : S.pairGraph.Adj x w :=
      hnb_clique y x w u₁ hwx.symm hxu1.1 hwu1 hxy.symm hyw hyu1
    exact hnPw (Or.inr hxw)
  -- Step 3: Spread to all pairs `(u, v)` (`u ≠ v`).
  rcases hdeg3 with ⟨x₀, a₀, b₀, c₀, hab₀, hac₀, hbc₀, hxa₀, hxb₀, hxc₀⟩
  have hx₀_all : ∀ z : U, x₀ ≠ z → S.pairGraph.Adj x₀ z :=
    hall_adj x₀ ⟨a₀, b₀, c₀, hab₀, hac₀, hbc₀, hxa₀, hxb₀, hxc₀⟩
  have hcomplete_graph : ∀ u v : U, u ≠ v → S.pairGraph.Adj u v := by
    intro u v huv
    by_cases hux : u = x₀
    · exact hux ▸ hx₀_all v (hux ▸ huv)
    · by_cases hvx : v = x₀
      · exact (hvx.symm ▸ hx₀_all u (Ne.symm hux)).symm
      · -- `u` and `v` are distinct neighbors of `x₀`; pick a 3rd neighbor of `x₀`.
        have h3 : ∃ w : U, w ≠ x₀ ∧ w ≠ u ∧ w ≠ v := by
          by_cases ha : a₀ ≠ u ∧ a₀ ≠ v
          · exact ⟨a₀, hxa₀.1.symm, ha.1, ha.2⟩
          · by_cases hb : b₀ ≠ u ∧ b₀ ≠ v
            · exact ⟨b₀, hxb₀.1.symm, hb.1, hb.2⟩
            · refine ⟨c₀, hxc₀.1.symm, ?_, ?_⟩
              · intro hcu; push Not at ha hb
                rcases em (a₀ = u) with hau | hau
                · exact hac₀ (hau.trans hcu.symm)
                · have hav := ha hau
                  rcases em (b₀ = u) with hbu | hbu
                  · exact hbc₀ (hbu.trans hcu.symm)
                  · exact hab₀ (hav.trans (hb hbu).symm)
              · intro hcv; push Not at ha hb
                rcases em (a₀ = v) with hav | hav
                · exact hac₀ (hav.trans hcv.symm)
                · have hau : a₀ = u := by by_contra h; exact hav (ha h)
                  rcases em (b₀ = v) with hbv | hbv
                  · exact hbc₀ (hbv.trans hcv.symm)
                  · have hbu : b₀ = u := by by_contra h; exact hbv (hb h)
                    exact hab₀ (hau.trans hbu.symm)
        obtain ⟨w, hwx, hwu, hwv⟩ := h3
        exact hnb_clique x₀ u v w huv hwu.symm hwv.symm
          (hx₀_all u (Ne.symm hux)) (hx₀_all v (Ne.symm hvx)) (hx₀_all w (Ne.symm hwx))
  -- Step 4: Every nonempty subset induces a connected graph, hence belongs to `S.family`.
  intro F hFne
  apply S.chm2a_mem_of_connected F hFne
  obtain ⟨u₀, hu₀⟩ := hFne
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨u₀, hu₀⟩⟩ }
  by_cases huv : u = v
  · exact huv ▸ .refl _
  · exact (show (S.pairGraph.induce (F : Set U)).Adj u v from
      hcomplete_graph u.1 v.1 (fun h ↦ huv (Subtype.ext h))).reachable

/-- **CHM4**: If `S.pairGraph` is connected, `3 ≤ |U|`, and every vertex has at most 2 neighbors,
then either `S` is complete (triangle `K_3`) or `S.pairGraph` is an exact Hamiltonian path
`e : Fin (Fintype.card U) ≃ U`. -/
private theorem chm4_path_or_complete (hcard : 3 ≤ Fintype.card U)
    (hconn : S.pairGraph.Connected)
    (hdeg2 : ∀ x a b c : U, a ≠ b → a ≠ c → b ≠ c →
      S.pairGraph.Adj x a → S.pairGraph.Adj x b → ¬ S.pairGraph.Adj x c) :
    S.IsComplete ∨
      ∃ e : Fin (Fintype.card U) ≃ U,
        ∀ i j : Fin (Fintype.card U),
          S.pairGraph.Adj (e i) (e j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  classical
  let IsSimplePath : ∀ k : ℕ, (Fin k → U) → Prop := fun k f ↦
    Function.Injective f ∧ ∀ (i : ℕ) (hi : i + 1 < k),
      S.pairGraph.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  -- Pick maximal `k ≤ Fintype.card U` admitting a simple path `f : Fin k → U`.
  let validK : Finset ℕ := (Finset.range (Fintype.card U + 1)).filter fun k ↦
    1 ≤ k ∧ ∃ f : Fin k → U, IsSimplePath k f
  have hvalid_ne : validK.Nonempty := by
    obtain ⟨u₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card U)
    refine ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), le_rfl,
      fun _ ↦ u₀, fun a b _ ↦ Subsingleton.elim a b, fun i hi ↦ by omega⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image validK id hvalid_ne
  rcases Finset.mem_filter.1 hk_mem with ⟨hk_lt, hk1, f, hf_inj, hf_adj⟩
  have hk_le : k ≤ Fintype.card U := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_lt)
  -- Prove `k = Fintype.card U` (surjectivity of `f`).
  have hf_surj : Function.Surjective f := by
    by_contra hnsurj
    let img : Finset U := Finset.univ.image f
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : U, w₀ ∉ img := by
      by_contra hall
      push Not at hall
      apply hnsurj
      intro u
      rcases Finset.mem_image.1 (hall u) with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    have h0img : f ⟨0, by omega⟩ ∈ img := Finset.mem_image_of_mem f (Finset.mem_univ _)
    obtain ⟨p⟩ := hconn.preconnected (f ⟨0, by omega⟩) w₀
    obtain ⟨u, w, hu_img, hwn_img, huw⟩ :=
      exists_crossing_edge_of_walk (fun z ↦ z ∈ img) p h0img hw₀
    rcases Finset.mem_image.1 hu_img with ⟨j, _, rfl⟩
    have hnot_eq : ∀ i : Fin k, f i ≠ w := fun i hi ↦
      hwn_img (hi ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    by_cases hj0 : j.1 = 0
    · -- Prepend `w` to `f`.
      let g : Fin (k + 1) → U := fun i ↦
        if hi : i.1 = 0 then w else f ⟨i.1 - 1, by omega⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        dsimp only [g] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (ha.trans hb.symm)
        · exact (hnot_eq _ hab.symm).elim
        · exact (hnot_eq _ hab).elim
        · have heq := congrArg Fin.val (hf_inj hab)
          simp only at heq
          exact Fin.ext (by omega)
      have hg_adj : ∀ (i : ℕ) (hi : i + 1 < k + 1),
          S.pairGraph.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          simpa [g, hj_eq] using huw.symm
        · have h1 : g ⟨i, by omega⟩ = f ⟨i - 1, by omega⟩ := by simp [g, hi0]
          have h2 : g ⟨i + 1, hi⟩ = f ⟨i, by omega⟩ := by simp [g]
          rw [h1, h2]
          have hstep := hf_adj (i - 1) (by omega)
          have hidx : (⟨i - 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ :=
            Fin.ext (by simp only; omega)
          rwa [hidx] at hstep
      have hk1_le : k + 1 ≤ Fintype.card U := by
        have := Fintype.card_le_of_injective g hg_inj
        simpa using this
      have hle := hk_max (k + 1) (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), by omega, g, hg_inj, hg_adj⟩)
      simp at hle
    · by_cases hjk : j.1 + 1 = k
      · -- Append `w` to `f`.
        let g : Fin (k + 1) → U := fun i ↦
          if hi : i.1 < k then f ⟨i.1, hi⟩ else w
        have hg_inj : Function.Injective g := by
          intro a b hab
          dsimp only [g] at hab
          split_ifs at hab with ha hb hb
          · have heq := congrArg Fin.val (hf_inj hab)
            simp only at heq
            exact Fin.ext heq
          · exact (hnot_eq _ hab).elim
          · exact (hnot_eq _ hab.symm).elim
          · exact Fin.ext (by omega)
        have hg_adj : ∀ (i : ℕ) (hi : i + 1 < k + 1),
            S.pairGraph.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
          intro i hi
          by_cases hik : i + 1 < k
          · simp only [g, hik, show i < k by omega, ↓reduceDIte]
            exact hf_adj i hik
          · have hik' : i + 1 = k := by omega
            have h1 : g ⟨i, by omega⟩ = f j := by
              simp only [g, show i < k by omega, ↓reduceDIte]
              congr 1; exact Fin.ext (by simp only; omega)
            have h2 : g ⟨i + 1, hi⟩ = w := by simp [g, hik']
            rw [h1, h2]
            exact huw
        have hk1_le : k + 1 ≤ Fintype.card U := by
          have := Fintype.card_le_of_injective g hg_inj
          simpa using this
        have hle := hk_max (k + 1) (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), by omega, g, hg_inj, hg_adj⟩)
        simp at hle
      · -- Interior vertex `f j` has 3 distinct neighbors `f(j-1), f(j+1), w`!
        let jp : Fin k := ⟨j.1 - 1, by omega⟩
        let jn : Fin k := ⟨j.1 + 1, by omega⟩
        have hadj_p : S.pairGraph.Adj (f j) (f jp) := by
          have h := (hf_adj (j.1 - 1) (by omega)).symm
          have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin k) = j :=
            Fin.ext (by simp only; omega)
          rwa [hidx] at h
        have hadj_n : S.pairGraph.Adj (f j) (f jn) := hf_adj j.1 (by omega)
        have hpn : f jp ≠ f jn := fun h ↦ by
          have := congrArg Fin.val (hf_inj h); dsimp [jp, jn] at this; omega
        exact hdeg2 (f j) (f jp) (f jn) w hpn (hnot_eq jp) (hnot_eq jn) hadj_p hadj_n huw
  have hk_eq : k = Fintype.card U := by
    have := Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    simpa using this
  subst hk_eq
  let e : Fin (Fintype.card U) ≃ U := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_adj : ∀ (i : ℕ) (hi : i + 1 < Fintype.card U),
      S.pairGraph.Adj (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩) := hf_adj
  -- Every interior vertex `e i` (`0 < i < m - 1`) has ONLY neighbors `e (i - 1)` and `e (i + 1)`.
  have hint_only : ∀ (i j : Fin (Fintype.card U)),
      0 < i.1 → i.1 + 1 < Fintype.card U → S.pairGraph.Adj (e i) (e j) →
      i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j hi0 hik hadj
    by_contra hnot
    let ip : Fin (Fintype.card U) := ⟨i.1 - 1, by omega⟩
    let in_ : Fin (Fintype.card U) := ⟨i.1 + 1, hik⟩
    have hadj_p : S.pairGraph.Adj (e i) (e ip) := by
      have h := (he_adj (i.1 - 1) (by omega)).symm
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin (Fintype.card U)) = i :=
        Fin.ext (by simp only; omega)
      rwa [hidx] at h
    have hadj_n : S.pairGraph.Adj (e i) (e in_) := he_adj i.1 hik
    have h1 : e ip ≠ e in_ := fun h ↦ by
      have := congrArg Fin.val (e.injective h); dsimp [ip, in_] at this; omega
    have h2 : e ip ≠ e j := fun h ↦ by
      have := congrArg Fin.val (e.injective h); dsimp [ip] at this; omega
    have h3 : e in_ ≠ e j := fun h ↦ by
      have := congrArg Fin.val (e.injective h); dsimp [in_] at this; omega
    exact hdeg2 (e i) (e ip) (e in_) (e j) h1 h2 h3 hadj_p hadj_n hadj
  -- Check whether the two endpoints `e 0` and `e (m - 1)` are adjacent.
  let i0 : Fin (Fintype.card U) := ⟨0, by omega⟩
  let ilast : Fin (Fintype.card U) := ⟨Fintype.card U - 1, by omega⟩
  by_cases hwrap : S.pairGraph.Adj (e i0) (e ilast)
  · -- Either `m = 3` (complete triangle!) or `m ≥ 4` (contradiction via chord!).
    by_cases hm3 : Fintype.card U = 3
    · left
      intro F hFne
      apply S.chm2a_mem_of_connected F hFne
      obtain ⟨u₀, hu₀⟩ := hFne
      refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨u₀, hu₀⟩⟩ }
      by_cases huv : u = v
      · exact huv ▸ .refl _
      · have hpair : S.pairGraph.Adj u.1 v.1 := by
          let iu := e.symm u.1; let iv := e.symm v.1
          have hne : iu.1 ≠ iv.1 := fun h ↦ huv (Subtype.ext (by
            have : iu = iv := Fin.ext h
            simpa [iu, iv] using congrArg e this))
          have hcases : (iu.1 = 0 ∧ iv.1 = 1) ∨ (iu.1 = 1 ∧ iv.1 = 0) ∨
              (iu.1 = 1 ∧ iv.1 = 2) ∨ (iu.1 = 2 ∧ iv.1 = 1) ∨
              (iu.1 = 0 ∧ iv.1 = 2) ∨ (iu.1 = 2 ∧ iv.1 = 0) := by omega
          have hrew : u.1 = e iu ∧ v.1 = e iv := ⟨(e.apply_symm_apply _).symm,
            (e.apply_symm_apply _).symm⟩
          rw [hrew.1, hrew.2]
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu : iu = ⟨0, by omega⟩ := Fin.ext h1
            have hv : iv = ⟨1, by omega⟩ := Fin.ext h2
            rw [hu, hv]; exact he_adj 0 (by omega)
          · have hu : iu = ⟨1, by omega⟩ := Fin.ext h1
            have hv : iv = ⟨0, by omega⟩ := Fin.ext h2
            rw [hu, hv]; exact (he_adj 0 (by omega)).symm
          · have hu : iu = ⟨1, by omega⟩ := Fin.ext h1
            have hv : iv = ⟨2, by omega⟩ := Fin.ext h2
            rw [hu, hv]; exact he_adj 1 (by omega)
          · have hu : iu = ⟨2, by omega⟩ := Fin.ext h1
            have hv : iv = ⟨1, by omega⟩ := Fin.ext h2
            rw [hu, hv]; exact (he_adj 1 (by omega)).symm
          · have hu : iu = i0 := Fin.ext h1
            have hv : iv = ilast := Fin.ext (by dsimp [ilast]; omega)
            rw [hu, hv]; exact hwrap
          · have hu : iu = ilast := Fin.ext (by dsimp [ilast]; omega)
            have hv : iv = i0 := Fin.ext h2
            rw [hu, hv]; exact hwrap.symm
        exact (show (S.pairGraph.induce (F : Set U)).Adj u v from hpair).reachable
    · exfalso
      have hm4 : 4 ≤ Fintype.card U := by omega
      let iprev : Fin (Fintype.card U) := ⟨Fintype.card U - 2, by omega⟩
      let i1 : Fin (Fintype.card U) := ⟨1, by omega⟩
      let A : Finset U := Finset.univ.filter fun u ↦ (e.symm u).1 ≤ Fintype.card U - 2
      let B : Finset U := {e iprev, e ilast, e i0}
      -- `A` is connected (path `e 0 ~ e 1 ~ ... ~ e (m - 2)`), so `A ∈ S.family`.
      have hA_conn : (S.pairGraph.induce (A : Set U)).Connected := by
        have hreach0 : ∀ (n : ℕ) (hn : n ≤ Fintype.card U - 2),
            (S.pairGraph.induce (A : Set U)).Reachable
              ⟨e i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i0]⟩⟩
              ⟨e ⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hn]⟩⟩ := by
          intro n
          induction n with
          | zero => intro _; exact .refl _
          | succ n ih =>
            intro hn
            have hstep : (S.pairGraph.induce (A : Set U)).Adj
                ⟨e ⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp; omega⟩⟩
                ⟨e ⟨n + 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hn]⟩⟩ :=
              he_adj n (by omega)
            exact (ih (by omega)).trans hstep.reachable
        refine { preconnected := fun u v ↦ ?_,
                 nonempty := ⟨⟨e i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i0]⟩⟩⟩ }
        have hu : (e.symm u.1).1 ≤ Fintype.card U - 2 := (Finset.mem_filter.1 u.2).2
        have hv : (e.symm v.1).1 ≤ Fintype.card U - 2 := (Finset.mem_filter.1 v.2).2
        have hru : (S.pairGraph.induce (A : Set U)).Reachable
            ⟨e i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i0]⟩⟩ u := by
          have heq : (⟨e ⟨(e.symm u.1).1, by omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hu]⟩⟩ : ↥(A : Set U)) = u := by
            apply Subtype.ext; exact e.apply_symm_apply u.1
          exact heq ▸ hreach0 (e.symm u.1).1 hu
        have hrv : (S.pairGraph.induce (A : Set U)).Reachable
            ⟨e i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i0]⟩⟩ v := by
          have heq : (⟨e ⟨(e.symm v.1).1, by omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hv]⟩⟩ : ↥(A : Set U)) = v := by
            apply Subtype.ext; exact e.apply_symm_apply v.1
          exact heq ▸ hreach0 (e.symm v.1).1 hv
        exact hru.symm.trans hrv
      have hA_mem : A ∈ S.family :=
        S.chm2a_mem_of_connected A ⟨e i0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i0]⟩⟩
          hA_conn
      -- `B = {e iprev, e ilast, e i0}` is connected, so `B ∈ S.family`.
      have hB_conn : (S.pairGraph.induce (B : Set U)).Connected := by
        have hr_last : ∀ w : ↥(B : Set U),
            (S.pairGraph.induce (B : Set U)).Reachable ⟨e ilast, by simp [B]⟩ w := by
          intro w
          rcases Finset.mem_insert.1 w.2 with hw | hw
          · have hadj : S.pairGraph.Adj (e ilast) (e iprev) := by
              have h := (he_adj (Fintype.card U - 2) (by omega)).symm
              have hidx : (⟨Fintype.card U - 2 + 1, by omega⟩ : Fin (Fintype.card U)) = ilast :=
                Fin.ext (by simp only [ilast]; omega)
              rwa [hidx] at h
            have hst : (S.pairGraph.induce (B : Set U)).Adj ⟨e ilast, by simp [B]⟩ w := by
              change S.pairGraph.Adj (e ilast) w.1; rw [hw]; exact hadj
            exact hst.reachable
          · rcases Finset.mem_insert.1 hw with hw | hw
            · have hwl : (⟨e ilast, by simp [B]⟩ : ↥(B : Set U)) = w := Subtype.ext hw.symm
              exact hwl ▸ .refl _
            · have hw0 : w.1 = e i0 := Finset.mem_singleton.1 hw
              have hst : (S.pairGraph.induce (B : Set U)).Adj ⟨e ilast, by simp [B]⟩ w := by
                change S.pairGraph.Adj (e ilast) w.1; rw [hw0]; exact hwrap.symm
              exact hst.reachable
        exact { preconnected := fun u v ↦ (hr_last u).symm.trans (hr_last v)
                nonempty := ⟨⟨e ilast, by simp [B]⟩⟩ }
      have hB_mem : B ∈ S.family := S.chm2a_mem_of_connected B ⟨e i0, by simp [B]⟩ hB_conn
      have hovAB : Overlaps A B := by
        refine ⟨⟨e i0, Finset.mem_inter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i0]⟩, by simp [B]⟩⟩,
          ⟨e i1, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [i1]; omega⟩,
            by simp only [B, Finset.mem_insert, Finset.mem_singleton]
               rintro (h | h | h) <;>
                 (have := congrArg Fin.val (e.injective h); dsimp [i1, iprev, ilast, i0] at this;
                   omega)⟩⟩,
          ⟨e ilast, Finset.mem_sdiff.2 ⟨by simp [B],
            by simp [A, ilast]; omega⟩⟩⟩
      have hAB_eq : A ∩ B = {e i0, e iprev} := by
        ext u
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, A, B]
        constructor
        · rintro ⟨hle, rfl | rfl | rfl⟩
          · exact Or.inr rfl
          · simp [ilast] at hle; omega
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨by simp [i0], Or.inr (Or.inr rfl)⟩
          · exact ⟨by simp [iprev], Or.inl rfl⟩
      have hchord : S.pairGraph.Adj (e i0) (e iprev) := by
        refine ⟨fun h ↦ ?_, hAB_eq ▸ S.inter_mem hA_mem hB_mem hovAB⟩
        have := congrArg Fin.val (e.injective h); dsimp [i0, iprev] at this; omega
      have hbad := hint_only iprev i0 (by dsimp [iprev]; omega) (by dsimp [iprev]; omega)
        hchord.symm
      dsimp [iprev, i0] at hbad; omega
  · -- `¬ G.Adj (e 0) (e (m - 1))`: `G` is the exact path `e`!
    right
    refine ⟨e, fun i j ↦ ?_⟩
    constructor
    · intro hadj
      by_cases hi0 : 0 < i.1 ∧ i.1 + 1 < Fintype.card U
      · exact hint_only i j hi0.1 hi0.2 hadj
      · by_cases hj0 : 0 < j.1 ∧ j.1 + 1 < Fintype.card U
        · exact (hint_only j i hj0.1 hj0.2 hadj.symm).symm
        · exfalso
          have hne : i.1 ≠ j.1 := fun h ↦ hadj.1 (congrArg e (Fin.ext h))
          have hi_end : i.1 = 0 ∨ i.1 = Fintype.card U - 1 := by omega
          have hj_end : j.1 = 0 ∨ j.1 = Fintype.card U - 1 := by omega
          rcases hi_end with hi' | hi' <;> rcases hj_end with hj' | hj'
          · exact hne (hi'.trans hj'.symm)
          · have hi'' : i = i0 := Fin.ext hi'
            have hj'' : j = ilast := Fin.ext hj'
            exact hwrap (hi'' ▸ hj'' ▸ hadj)
          · have hi'' : i = ilast := Fin.ext hi'
            have hj'' : j = i0 := Fin.ext hj'
            exact hwrap (hi'' ▸ hj'' ▸ hadj).symm
          · exact hne (hi'.trans hj'.symm)
    · rintro (h | h)
      · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [hj]; exact he_adj i.1 (by omega)
      · have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [hi]; exact (he_adj j.1 (by omega)).symm

/-- **CHM5**: If `S.pairGraph` is the exact Hamiltonian path `e`, then `S` is linear with order `e`.
-/
private theorem chm5_linear_of_path
    (e : Fin (Fintype.card U) ≃ U)
    (hpath : ∀ i j : Fin (Fintype.card U),
      S.pairGraph.Adj (e i) (e j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    S.IsLinearOrder e := by
  classical
  have hinterv_mem : ∀ a b : Fin (Fintype.card U), a ≤ b →
      (Finset.univ.filter fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b) ∈ S.family := by
    intro a b hab
    let B := Finset.univ.filter fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b
    have haB : e a ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hab]⟩
    apply S.chm2a_mem_of_connected B ⟨e a, haB⟩
    have hreach_a : ∀ (d : ℕ) (hd : a.1 + d ≤ b.1),
        (S.pairGraph.induce (B : Set U)).Reachable ⟨e a, haB⟩
          ⟨e ⟨a.1 + d, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simp only [Equiv.symm_apply_apply, Fin.le_def]; omega⟩⟩ := by
      intro d
      induction d with
      | zero => intro _; exact .refl _
      | succ d ih =>
        intro hd
        have hstep : (S.pairGraph.induce (B : Set U)).Adj
            ⟨e ⟨a.1 + d, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              simp only [Equiv.symm_apply_apply, Fin.le_def]; omega⟩⟩
            ⟨e ⟨a.1 + (d + 1), by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              simp only [Equiv.symm_apply_apply, Fin.le_def]; omega⟩⟩ := by
          change S.pairGraph.Adj (e ⟨a.1 + d, by omega⟩) (e ⟨a.1 + (d + 1), by omega⟩)
          rw [hpath]; left; simp only; omega
        exact (ih (by omega)).trans hstep.reachable
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨e a, haB⟩⟩ }
    have hru : ∀ w : ↥(B : Set U), (S.pairGraph.induce (B : Set U)).Reachable ⟨e a, haB⟩ w := by
      intro w
      have hw := (Finset.mem_filter.1 w.2).2
      have hwa : a.1 ≤ (e.symm w.1).1 := hw.1
      have hwb : (e.symm w.1).1 ≤ b.1 := hw.2
      have heq : (⟨e ⟨a.1 + ((e.symm w.1).1 - a.1), by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simp only [Equiv.symm_apply_apply, Fin.le_def]; omega⟩⟩ : ↥(B : Set U)) = w := by
        apply Subtype.ext
        have hfin : (⟨a.1 + ((e.symm w.1).1 - a.1), by omega⟩ : Fin (Fintype.card U)) =
            e.symm w.1 := Fin.ext (by simp only; omega)
        change e ⟨a.1 + ((e.symm w.1).1 - a.1), by omega⟩ = w.1
        rw [hfin, e.apply_symm_apply]
      exact heq ▸ hreach_a ((e.symm w.1).1 - a.1) (by omega)
    exact (hru u).symm.trans (hru v)
  intro F
  constructor
  · intro hFF
    let idx : Finset (Fin (Fintype.card U)) := F.image e.symm
    have hidx_ne : idx.Nonempty := (S.nonempty_of_mem F hFF).image e.symm
    let a := idx.min' hidx_ne
    let b := idx.max' hidx_ne
    have hab : a ≤ b := Finset.min'_le idx b (Finset.max'_mem idx hidx_ne)
    refine ⟨a, b, hab, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxF
      have hmem : e.symm x ∈ idx := Finset.mem_image_of_mem e.symm hxF
      exact ⟨Finset.min'_le idx _ hmem, Finset.le_max' idx _ hmem⟩
    · rintro ⟨hax, hxb⟩
      by_contra hxnF
      let j := e.symm x
      have hj_not : e j ∉ F := by rwa [e.apply_symm_apply]
      have haF : e a ∈ F := by
        rcases Finset.mem_image.1 (Finset.min'_mem idx hidx_ne) with ⟨u, huF, hua⟩
        have hua' : e.symm u = a := hua
        rwa [← hua', e.apply_symm_apply]
      have hbF : e b ∈ F := by
        rcases Finset.mem_image.1 (Finset.max'_mem idx hidx_ne) with ⟨u, huF, hub⟩
        have hub' : e.symm u = b := hub
        rwa [← hub', e.apply_symm_apply]
      let leftSet := idx.filter fun r ↦ r < j
      let rightSet := idx.filter fun r ↦ j < r
      have ha_lt : a < j := lt_of_le_of_ne hax (fun h ↦ hj_not (h ▸ haF))
      have hj_lt : j < b := lt_of_le_of_ne hxb (fun h ↦ hj_not (h.symm ▸ hbF))
      have hleft_ne : leftSet.Nonempty :=
        ⟨a, Finset.mem_filter.2 ⟨Finset.min'_mem idx hidx_ne, ha_lt⟩⟩
      have hright_ne : rightSet.Nonempty :=
        ⟨b, Finset.mem_filter.2 ⟨Finset.max'_mem idx hidx_ne, hj_lt⟩⟩
      let i := leftSet.max' hleft_ne
      let k := rightSet.min' hright_ne
      have hi_mem := Finset.mem_filter.1 (Finset.max'_mem leftSet hleft_ne)
      have hk_mem := Finset.mem_filter.1 (Finset.min'_mem rightSet hright_ne)
      have hij_lt : i < j := hi_mem.2
      have hjk_lt : j < k := hk_mem.2
      have hik_le : i ≤ k := le_of_lt (lt_trans hij_lt hjk_lt)
      have hiF : e i ∈ F := by
        rcases Finset.mem_image.1 hi_mem.1 with ⟨u, huF, hui⟩
        have hui' : e.symm u = i := hui
        rwa [← hui', e.apply_symm_apply]
      have hkF : e k ∈ F := by
        rcases Finset.mem_image.1 hk_mem.1 with ⟨u, huF, huk⟩
        have huk' : e.symm u = k := huk
        rwa [← huk', e.apply_symm_apply]
      have hgap : ∀ r : Fin (Fintype.card U), i < r → r < k → e r ∉ F := by
        intro r hir hrk hrF
        have hr_idx : r ∈ idx := Finset.mem_image.2 ⟨e r, hrF, e.symm_apply_apply r⟩
        rcases lt_trichotomy r j with hrj | rfl | hjr
        · exact not_lt.2 (Finset.le_max' leftSet r (Finset.mem_filter.2 ⟨hr_idx, hrj⟩)) hir
        · exact hj_not hrF
        · exact not_lt.2 (Finset.min'_le rightSet r (Finset.mem_filter.2 ⟨hr_idx, hjr⟩)) hrk
      let B := Finset.univ.filter fun y ↦ i ≤ e.symm y ∧ e.symm y ≤ k
      have hBF : B ∈ S.family := hinterv_mem i k hik_le
      have hFB_eq : F ∩ B = {e i, e k} := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, B]
        constructor
        · rintro ⟨hyF, hiy, hyk⟩
          by_cases h1 : e.symm y = i
          · exact Or.inl (by rw [← h1, e.apply_symm_apply])
          · by_cases h2 : e.symm y = k
            · exact Or.inr (by rw [← h2, e.apply_symm_apply])
            · exact (hgap (e.symm y) (lt_of_le_of_ne hiy (Ne.symm h1))
                (lt_of_le_of_ne hyk h2) (by rwa [e.apply_symm_apply])).elim
        · rintro (rfl | rfl)
          · exact ⟨hiF, by simp only [Equiv.symm_apply_apply]; exact ⟨le_rfl, hik_le⟩⟩
          · exact ⟨hkF, by simp only [Equiv.symm_apply_apply]; exact ⟨hik_le, le_rfl⟩⟩
      have hpair_mem : ({e i, e k} : Finset U) ∈ S.family := by
        by_cases hFB : F ⊆ B
        · have : F = F ∩ B := (Finset.inter_eq_left.2 hFB).symm
          rwa [this, hFB_eq] at hFF
        · obtain ⟨z, hzF, hznB⟩ := Finset.not_subset.1 hFB
          have hov : Overlaps F B :=
            ⟨⟨e i, Finset.mem_inter.2 ⟨hiF, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by simp only [Equiv.symm_apply_apply]; exact ⟨le_rfl, hik_le⟩⟩⟩⟩,
             ⟨z, Finset.mem_sdiff.2 ⟨hzF, hznB⟩⟩,
             ⟨e j, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
                by simp only [Equiv.symm_apply_apply]
                   exact ⟨le_of_lt hij_lt, le_of_lt hjk_lt⟩⟩, hj_not⟩⟩⟩
          exact hFB_eq ▸ S.inter_mem hFF hBF hov
      have hik_ne : e i ≠ e k := fun h ↦
        ne_of_lt (lt_trans hij_lt hjk_lt) (e.injective h)
      have hadj := (hpath i k).1 ⟨hik_ne, hpair_mem⟩
      have hi1 : i.1 < j.1 := hij_lt
      have hk1 : j.1 < k.1 := hjk_lt
      omega
  · rintro ⟨a, b, hab, rfl⟩
    exact hinterv_mem a b hab

/-- **Chein–Habib–Maurer Classification Theorem** (1981; cited `main.tex:215`):
every primitive weakly-partitive set system on at least `2` elements is either Complete, Linear,
or Prime (mutually exclusively). -/
theorem thm_chein_habib_maurer (hcard : 2 ≤ Fintype.card U) (hprim : S.IsPrimitive) :
    S.IsComplete ∨ S.IsLinear ∨ S.IsPrime := by
  classical
  by_cases hcomp : S.IsComplete
  · exact Or.inl hcomp
  · by_cases hnt : ∃ I ∈ S.family, 2 ≤ I.card ∧ I ≠ Finset.univ
    · have hedge := S.chm1_exists_edge hprim hnt
      have hconn := S.chm2b_connected_of_exists_edge hprim hedge
      by_cases hdeg3 : ∃ x a b c : U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
          S.pairGraph.Adj x a ∧ S.pairGraph.Adj x b ∧ S.pairGraph.Adj x c
      · exact Or.inl (S.chm3_complete_of_deg_ge_three hconn hdeg3)
      · have hcard3 : 3 ≤ Fintype.card U := by
          by_contra hlt
          have hcard2 : Fintype.card U = 2 := by omega
          apply hcomp
          intro F hFne
          have hFle : F.card ≤ 2 := hcard2 ▸ Finset.card_le_univ F
          have hFpos : 1 ≤ F.card := Finset.card_pos.2 hFne
          by_cases h1 : F.card = 1
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1; exact S.singleton_mem x
          · have hF2 : F.card = Fintype.card U := by omega
            have hFu : F = Finset.univ := Finset.eq_univ_of_card F hF2
            exact hFu ▸ S.univ_mem
        push Not at hdeg3
        rcases S.chm4_path_or_complete hcard3 hconn hdeg3 with hc | ⟨e, hpath⟩
        · exact Or.inl hc
        · exact Or.inr (Or.inl ⟨hcomp, e, S.chm5_linear_of_path e hpath⟩)
    · right; right
      refine ⟨hcomp, fun F hFF ↦ ?_⟩
      push Not at hnt
      have hpos : 1 ≤ F.card := Finset.card_pos.2 (S.nonempty_of_mem F hFF)
      by_cases h1 : F.card = 1
      · exact Or.inl h1
      · exact Or.inr (hnt F hFF (by omega))

/-- Pair-graph criterion for `Complete`, `Prime`, and `Linear` on primitive systems (`|U| ≥ 2`). -/
theorem isComplete_iff_forall_pair (hcard : 2 ≤ Fintype.card U) (hprim : S.IsPrimitive) :
    S.IsComplete ↔ ∀ x y : U, x ≠ y → ({x, y} : Finset U) ∈ S.family := by
  constructor
  · intro h x y _
    exact h {x, y} (Finset.insert_nonempty _ _)
  · intro hall
    rcases S.thm_chein_habib_maurer hcard hprim with hcomp | ⟨hnc, e, hlin⟩ | ⟨hnc, hpr⟩
    · exact hcomp
    · exfalso
      have hcard3 : 3 ≤ Fintype.card U := by
        by_contra hlt
        have h2 : Fintype.card U = 2 := by omega
        apply hnc; intro F hFne
        have hle : F.card ≤ 2 := h2 ▸ Finset.card_le_univ F
        have hpos : 1 ≤ F.card := Finset.card_pos.2 hFne
        by_cases h1 : F.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1; exact S.singleton_mem x
        · exact Finset.eq_univ_of_card F (by omega) ▸ S.univ_mem
      let i0 : Fin (Fintype.card U) := ⟨0, by omega⟩
      let i1 : Fin (Fintype.card U) := ⟨1, by omega⟩
      let i2 : Fin (Fintype.card U) := ⟨2, by omega⟩
      have hne : e i0 ≠ e i2 := fun h ↦ by
        have := congrArg Fin.val (e.injective h); dsimp [i0, i2] at this; omega
      obtain ⟨a, b, hab, heq⟩ := (hlin {e i0, e i2}).1 (hall (e i0) (e i2) hne)
      have h0 : a ≤ i0 ∧ i0 ≤ b := by
        have hm : e i0 ∈ Finset.univ.filter (fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b) :=
          heq ▸ Finset.mem_insert_self _ _
        simpa using (Finset.mem_filter.1 hm).2
      have h2 : a ≤ i2 ∧ i2 ≤ b := by
        have hm : e i2 ∈ Finset.univ.filter (fun x ↦ a ≤ e.symm x ∧ e.symm x ≤ b) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simpa using (Finset.mem_filter.1 hm).2
      have h1_in : e i1 ∈ ({e i0, e i2} : Finset U) := by
        rw [heq]; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simp only [Equiv.symm_apply_apply, Fin.le_def]
        have h0' : a.1 ≤ 0 := h0.1
        have h2' : 2 ≤ b.1 := h2.2
        simp only [i1]; omega
      rcases Finset.mem_insert.1 h1_in with h | h
      · have := congrArg Fin.val (e.injective h); dsimp [i0, i1] at this; omega
      · have := congrArg Fin.val (e.injective (Finset.mem_singleton.1 h))
        dsimp [i1, i2] at this; omega
    · exfalso
      have hcard3 : 3 ≤ Fintype.card U := by
        by_contra hlt
        have h2 : Fintype.card U = 2 := by omega
        apply hnc; intro F hFne
        have hle : F.card ≤ 2 := h2 ▸ Finset.card_le_univ F
        have hpos : 1 ≤ F.card := Finset.card_pos.2 hFne
        by_cases h1 : F.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1; exact S.singleton_mem x
        · exact Finset.eq_univ_of_card F (by omega) ▸ S.univ_mem
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
      rcases hpr {x, y} (hall x y hxy) with h1 | hu
      · rw [Finset.card_pair hxy] at h1; omega
      · have : ({x, y} : Finset U).card = Fintype.card U := by rw [hu]; exact Finset.card_univ
        rw [Finset.card_pair hxy] at this; omega

theorem isPrime_iff_no_pair (hcard : 2 ≤ Fintype.card U) (hprim : S.IsPrimitive) :
    S.IsPrime ↔ ∀ x y : U, x ≠ y → ({x, y} : Finset U) ∉ S.family := by
  constructor
  · intro ⟨hnc, hpr⟩ x y hxy hmem
    rcases hpr {x, y} hmem with h1 | hu
    · rw [Finset.card_pair hxy] at h1; omega
    · apply hnc; intro F hFne
      have h2 : Fintype.card U = 2 := by
        rw [← Finset.card_univ, ← hu, Finset.card_pair hxy]
      have hle : F.card ≤ 2 := h2 ▸ Finset.card_le_univ F
      have hpos : 1 ≤ F.card := Finset.card_pos.2 hFne
      by_cases h1 : F.card = 1
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1; exact S.singleton_mem z
      · exact Finset.eq_univ_of_card F (by omega) ▸ S.univ_mem
  · intro hno
    rcases S.thm_chein_habib_maurer hcard hprim with hcomp | ⟨hnc, e, hlin⟩ | hpr
    · exfalso
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card U)
      exact hno x y hxy (hcomp {x, y} (Finset.insert_nonempty _ _))
    · exfalso
      let i0 : Fin (Fintype.card U) := ⟨0, by omega⟩
      let i1 : Fin (Fintype.card U) := ⟨1, by omega⟩
      have hne : e i0 ≠ e i1 := fun h ↦ by
        have := congrArg Fin.val (e.injective h); dsimp [i0, i1] at this; omega
      have hmem : ({e i0, e i1} : Finset U) ∈ S.family := by
        rw [hlin]
        refine ⟨i0, i1, by simp [Fin.le_def, i0, i1], ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.le_def]
        constructor
        · rintro (rfl | rfl) <;> simp [i0, i1]
        · intro ⟨h1, h2⟩
          dsimp [i0, i1] at h1 h2
          have : (e.symm x).1 = 0 ∨ (e.symm x).1 = 1 := by omega
          rcases this with h | h
          · left; exact e.symm_apply_eq.1 (show e.symm x = i0 from Fin.ext h)
          · right; exact e.symm_apply_eq.1 (show e.symm x = i1 from Fin.ext h)
      exact hno (e i0) (e i1) hne hmem
    · exact hpr

theorem isLinear_iff_some_and_not_all_pair (hcard : 2 ≤ Fintype.card U) (hprim : S.IsPrimitive) :
    S.IsLinear ↔
      (∃ x y : U, x ≠ y ∧ ({x, y} : Finset U) ∈ S.family) ∧
      (∃ x y : U, x ≠ y ∧ ({x, y} : Finset U) ∉ S.family) := by
  constructor
  · intro hlin
    have hnc : ¬ S.IsComplete := hlin.1
    have hnp : ¬ S.IsPrime := by
      intro hp
      have hno := (S.isPrime_iff_no_pair hcard hprim).1 hp
      rcases hlin.2 with ⟨e, he⟩
      let i0 : Fin (Fintype.card U) := ⟨0, by omega⟩
      let i1 : Fin (Fintype.card U) := ⟨1, by omega⟩
      have hne : e i0 ≠ e i1 := fun h ↦ by
        have := congrArg Fin.val (e.injective h); dsimp [i0, i1] at this; omega
      have hmem : ({e i0, e i1} : Finset U) ∈ S.family := by
        rw [he]; refine ⟨i0, i1, by simp [Fin.le_def, i0, i1], ?_⟩
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.le_def]
        constructor
        · rintro (rfl | rfl) <;> simp [i0, i1]
        · intro ⟨h1, h2⟩
          dsimp [i0, i1] at h1 h2
          rcases (by omega : (e.symm x).1 = 0 ∨ (e.symm x).1 = 1) with h | h
          · left; exact e.symm_apply_eq.1 (show e.symm x = i0 from Fin.ext h)
          · right; exact e.symm_apply_eq.1 (show e.symm x = i1 from Fin.ext h)
      exact hno (e i0) (e i1) hne hmem
    rw [S.isComplete_iff_forall_pair hcard hprim] at hnc
    rw [S.isPrime_iff_no_pair hcard hprim] at hnp
    push Not at hnc hnp
    exact ⟨hnp, hnc⟩
  · rintro ⟨hsome, hnot⟩
    rcases S.thm_chein_habib_maurer hcard hprim with hcomp | hlin | hpr
    · rcases hnot with ⟨x, y, hxy, hnm⟩
      exact (hnm ((S.isComplete_iff_forall_pair hcard hprim).1 hcomp x y hxy)).elim
    · exact hlin
    · rcases hsome with ⟨x, y, hxy, hm⟩
      exact ((S.isPrime_iff_no_pair hcard hprim).1 hpr x y hxy hm).elim

end WeaklyPartitiveSystem

end Papers.arxiv_2512_02617
