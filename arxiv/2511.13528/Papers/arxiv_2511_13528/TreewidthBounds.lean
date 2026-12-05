module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, "Rankwidth of Graphs with
   Balanced Separations: Expansion for Dense Graphs", arXiv:2511.13528,
   https://arxiv.org/abs/2511.13528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13528.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Balanced Vertex Separations, Treewidth, and Cutrank (`arXiv:2511.13528`, §2)

Formalizes Lemma 2.1, Lemma 2.2, and Corollary 2.3 from Section 2 (`main.tex:193–205`) of
Emile Anand, *Rankwidth of Graphs with Balanced Separations: Expansion for Dense Graphs*
(`arXiv:2511.13528`):

* **Lemma 2.1 (`main.tex:193–195`, Dvořák–Norin [DN19])**: if every subgraph (in fact, every
  induced subgraph on at least two vertices) of a finite simple graph `G` has a `(2/3)`-balanced
  vertex separation of order at most `a`, then `graphTreewidth G ≤ 15 * a`, proved under standard
  Lean axioms via Seymour–Thomas bramble duality and Dvořák–Norin's vertex-capacitated Menger
  `w`-cloud argument (`TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger`).
* **Lemma 2.2 (`\label{lemma: dvorak-norin rankwidth treewidth}`, `main.tex:197–198`)**: there
  exists `f : ℕ → ℕ → ℕ` with `∀ k t, 0 < f k t` (`f k t = 3 * max t 1 * 2 ^ k`) such that
  whenever `graphRankwidth G ≤ k` and `G` has no `K_{t,t}` subgraph, `graphTreewidth G ≤ f k t`.
* **Corollary 2.3 (`main.tex:203–204`)**: there exists `g : ℕ → ℕ` (`g a = a`) such that if
  every subgraph of `G` has a `(2/3)`-balanced vertex separation of order at most `a`, then
  `minBalCutRank G ≤ g a`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2511_13528

open PaperLib
open PaperLib.SimpleGraph (IsSeparationTriple isSeparationTriple_iff_of_finite
  IsBramble IsBrambleCover brambleOrder)
open _root_.SimpleGraph
open scoped Finset

section BalancedVertexSeparations

universe u

variable {V W : Type u}

/-- A finite simple graph `H : SimpleGraph W` admits a `(2/3)`-balanced vertex separation of
order at most `a` if `W` decomposes into a separation triple `(V₁, S, V₂)` of order `S.ncard ≤ a`
with `3 * V₁.ncard ≤ 2 * Nat.card W` and `3 * V₂.ncard ≤ 2 * Nat.card W`. -/
@[expose] def HasBalancedVertexSeparation (H : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ V₁ S V₂ : Set W, IsSeparationTriple H a V₁ S V₂ ∧
    3 * V₁.ncard ≤ 2 * Nat.card W ∧ 3 * V₂.ncard ≤ 2 * Nat.card W

/-! ### Helper machinery for Lemma 2.1 (Dvořák–Norin `tw(G) ≤ 15 * a`) -/

private lemma lift_separation_triple [Finite V] {G : SimpleGraph V} {Hset : Set V} {a : ℕ}
    {U₁ M U₂ : Set Hset} (hsep : IsSeparationTriple (G.induce Hset) a U₁ M U₂) :
    let U₁V : Set V := Subtype.val '' U₁
    let MV : Set V := Subtype.val '' M
    let U₂V : Set V := Subtype.val '' U₂
    MV.ncard ≤ a ∧ Disjoint U₁V MV ∧ Disjoint U₁V U₂V ∧ Disjoint MV U₂V ∧
      U₁V ∪ MV ∪ U₂V = Hset ∧
      (∀ ⦃x y : Hset⦄, x ∈ U₁ → y ∈ U₂ → ¬ (G.induce Hset).Adj x y) := by
  obtain ⟨hM_le, hd1M, hd12, hdM2, hU_univ, hU_nocross⟩ :=
    isSeparationTriple_iff_of_finite.mp hsep
  refine ⟨by rwa [Set.ncard_image_of_injective _ Subtype.val_injective],
    Set.disjoint_image_of_injective Subtype.val_injective hd1M,
    Set.disjoint_image_of_injective Subtype.val_injective hd12,
    Set.disjoint_image_of_injective Subtype.val_injective hdM2, ?_, hU_nocross⟩
  ext v
  simp only [Set.mem_union, Set.mem_image, Subtype.exists]
  refine ⟨?_, fun hvH ↦ ?_⟩
  · rintro ((⟨x, hxH, _, rfl⟩ | ⟨x, hxH, _, rfl⟩) | ⟨x, hxH, _, rfl⟩) <;> exact hxH
  · rcases (hU_univ ▸ Set.mem_univ (⟨v, hvH⟩ : Hset)) with (h1 | hM) | h2
    · exact Or.inl (Or.inl ⟨v, hvH, h1, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hvH, hM, rfl⟩)
    · exact Or.inr ⟨v, hvH, h2, rfl⟩

private structure BrambleSep (G : SimpleGraph V) (ℬ : Set (Set V)) (bound : ℕ) : Type u where
  X : Set V
  Y : Set V
  union_eq : X ∪ Y = Set.univ
  no_cross : ∀ ⦃u v : V⦄, u ∈ X \ Y → v ∈ Y \ X → ¬ G.Adj u v
  cover : IsBrambleCover ℬ Y
  sep_le : (X ∩ Y).ncard ≤ bound

private def brambleSep_empty (G : SimpleGraph V) {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) (bound : ℕ) : BrambleSep G ℬ bound where
  X := ∅
  Y := Set.univ
  union_eq := Set.empty_union _
  no_cross := fun _ _ hu ↦ hu.1.elim
  cover := fun B hB ↦ by
    obtain ⟨v, hv⟩ := hℬ.nonempty_of_mem hB
    exact ⟨v, trivial, hv⟩
  sep_le := by simp

private lemma brambleCover_of_subset_interior {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {X' Y' : Set V}
    (huniv : X' ∪ Y' = Set.univ)
    (hno : ∀ ⦃u v : V⦄, u ∈ X' \ Y' → v ∈ Y' \ X' → ¬ G.Adj u v)
    {M₀ : Set V} (hM₀ : M₀ ∈ ℬ) (hsub : M₀ ⊆ Y' \ X') :
    IsBrambleCover ℬ Y' := by
  intro B hB
  rcases hℬ.touches hM₀ hB with ⟨x, hx₀, hxB⟩ | ⟨u, hu₀, v, hvB, huv⟩
  · exact ⟨x, (hsub hx₀).1, hxB⟩
  · refine ⟨v, ?_, hvB⟩
    by_contra hv_not
    have hv_X' : v ∈ X' \ Y' := by
      have hall : v ∈ X' ∪ Y' := huniv ▸ Set.mem_univ v
      exact ⟨hall.resolve_right hv_not, hv_not⟩
    exact hno hv_X' (hsub hu₀) huv.symm

/-- One `(2/3)`-balanced step on `G[Y \ X]` when `(X ∩ Y).ncard + a < brambleOrder ℬ`: produces a
new separation whose separator increases by at most `a` and whose strict interior `Y' \ X'` has
`3 * (Y' \ X').ncard ≤ 2 * (Y \ X).ncard`. -/
private lemma step_shrink_interior [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {a : ℕ} (ha : 1 ≤ a)
    (hbal_ind : ∀ U : Set V, 2 ≤ U.ncard → HasBalancedVertexSeparation (G.induce U) a)
    {X Y : Set V} (huniv : X ∪ Y = Set.univ)
    (hno : ∀ ⦃u v : V⦄, u ∈ X \ Y → v ∈ Y \ X → ¬ G.Adj u v)
    (hcov : IsBrambleCover ℬ Y)
    (hord_gt : (X ∩ Y).ncard + a < brambleOrder ℬ) :
    ∃ X' Y' : Set V, X' ∪ Y' = Set.univ ∧
      (∀ ⦃u v : V⦄, u ∈ X' \ Y' → v ∈ Y' \ X' → ¬ G.Adj u v) ∧
      IsBrambleCover ℬ Y' ∧
      (X' ∩ Y').ncard ≤ (X ∩ Y).ncard + a ∧
      3 * (Y' \ X').ncard ≤ 2 * (Y \ X).ncard := by
  classical
  let Rset : Set V := Y \ X
  have hY_eq : Y = (X ∩ Y) ∪ Rset := by
    ext v
    simp only [Rset, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hY_card : brambleOrder ℬ ≤ Y.ncard := hcov.brambleOrder_le_ncard
  have hR_ge2 : 2 ≤ Rset.ncard := by
    have hu := Set.ncard_union_le (X ∩ Y) Rset
    rw [← hY_eq] at hu
    omega
  obtain ⟨U₁, M, U₂, hsep, hU₁_bal, hU₂_bal⟩ := hbal_ind Rset hR_ge2
  obtain ⟨hMV_le, hd1M_V, hd12_V, hdM2_V, hpart_R, hU_nocross⟩ := lift_separation_triple hsep
  let U₁V : Set V := Subtype.val '' U₁
  let MV : Set V := Subtype.val '' M
  let U₂V : Set V := Subtype.val '' U₂
  have hSM_lt : ((X ∩ Y) ∪ MV).ncard < brambleOrder ℬ :=
    (Set.ncard_union_le _ _).trans_lt (by dsimp only [MV]; omega)
  have hnot_cov : ¬ ∀ B ∈ ℬ, (((X ∩ Y) ∪ MV) ∩ B).Nonempty := fun hc ↦
    hSM_lt.not_ge (IsBrambleCover.brambleOrder_le_ncard hc)
  push Not at hnot_cov
  obtain ⟨B₀, hB₀, hB₀_empty⟩ := hnot_cov
  have hB₀_disj : Disjoint B₀ ((X ∩ Y) ∪ MV) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm _ _ ▸ hB₀_empty)
  obtain ⟨y₀, hy₀Y, hy₀B₀⟩ := hcov B₀ hB₀
  have hB₀_sub_R : B₀ ⊆ Rset := by
    intro z hz
    have hconn := hℬ.connected_of_mem hB₀
    obtain ⟨p⟩ := hconn.preconnected ⟨y₀, hy₀B₀⟩ ⟨z, hz⟩
    have hy₀R : y₀ ∈ Rset := by
      rw [hY_eq] at hy₀Y
      exact hy₀Y.resolve_left fun hS ↦ Set.disjoint_left.mp hB₀_disj hy₀B₀ (Or.inl hS)
    have hwalk : ∀ {a' b' : B₀}, (G.induce B₀).Walk a' b' → a'.1 ∈ Rset → b'.1 ∈ Rset := by
      intro a' b' q
      induction q with
      | nil => exact id
      | @cons a' w b' haw q ih =>
        intro haR
        refine ih ?_
        have hw_not_S : w.1 ∉ X ∩ Y := fun hS ↦
          Set.disjoint_left.mp hB₀_disj w.2 (Or.inl hS)
        by_contra hw_not_R
        have hw_XY : w.1 ∈ X \ Y := by
          have hall : w.1 ∈ X ∪ Y := huniv ▸ Set.mem_univ w.1
          rcases hall with hwX | hwY
          · exact ⟨hwX, fun hwY ↦ hw_not_S ⟨hwX, hwY⟩⟩
          · exact (hw_not_R ⟨hwY, fun hwX ↦ hw_not_S ⟨hwX, hwY⟩⟩).elim
        exact hno hw_XY haR haw.symm
    exact hwalk p hy₀R
  have hB₀_U1_or_U2 : B₀ ⊆ U₁V ∨ B₀ ⊆ U₂V := by
    have hy₀_in : y₀ ∈ U₁V ∪ U₂V := by
      have hy₀_all : y₀ ∈ U₁V ∪ MV ∪ U₂V := hpart_R.symm ▸ hB₀_sub_R hy₀B₀
      rcases hy₀_all with (h1 | hM) | h2
      · exact Or.inl h1
      · exact (Set.disjoint_left.mp hB₀_disj hy₀B₀ (Or.inr hM)).elim
      · exact Or.inr h2
    have hwalk_side : ∀ {Side Other : Set V},
        (Side = U₁V ∧ Other = U₂V ∨ Side = U₂V ∧ Other = U₁V) →
        y₀ ∈ Side → B₀ ⊆ Side := by
      intro Side Other hcases hyS z hz
      have hconn := hℬ.connected_of_mem hB₀
      obtain ⟨p⟩ := hconn.preconnected ⟨y₀, hy₀B₀⟩ ⟨z, hz⟩
      have hstep : ∀ {a' b' : B₀}, (G.induce B₀).Walk a' b' → a'.1 ∈ Side → b'.1 ∈ Side := by
        intro a' b' q
        induction q with
        | nil => exact id
        | @cons a' w b' haw q ih =>
          intro haS
          refine ih ?_
          have hwR : w.1 ∈ Rset := hB₀_sub_R w.2
          have hw_not_M : w.1 ∉ MV := fun hM ↦ Set.disjoint_left.mp hB₀_disj w.2 (Or.inr hM)
          have hw_all : w.1 ∈ U₁V ∪ MV ∪ U₂V := hpart_R.symm ▸ hwR
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hw_all with (h1 | hM) | h2
            · exact h1
            · exact (hw_not_M hM).elim
            · obtain ⟨u₁, hu₁, hu₁_eq⟩ := haS
              obtain ⟨u₂, hu₂, hu₂_eq⟩ := h2
              exact (hU_nocross hu₁ hu₂ (by simpa [hu₁_eq, hu₂_eq] using haw)).elim
          · rcases hw_all with (h1 | hM) | h2
            · obtain ⟨u₂, hu₂, hu₂_eq⟩ := haS
              obtain ⟨u₁, hu₁, hu₁_eq⟩ := h1
              exact (hU_nocross hu₁ hu₂ (by simpa [hu₁_eq, hu₂_eq] using haw.symm)).elim
            · exact (hw_not_M hM).elim
            · exact h2
      exact hstep p hyS
    rcases hy₀_in with hy1 | hy2
    · exact Or.inl (hwalk_side (Or.inl ⟨rfl, rfl⟩) hy1)
    · exact Or.inr (hwalk_side (Or.inr ⟨rfl, rfl⟩) hy2)
  have hbuild : ∀ (Side Keep : Set V) (SideSub KeepSub : Set Rset),
      Side = Subtype.val '' SideSub → Keep = Subtype.val '' KeepSub →
      Disjoint Side MV → Disjoint Keep MV → Disjoint Side Keep →
      Side ∪ MV ∪ Keep = Rset →
      (∀ ⦃x y : Rset⦄, x ∈ SideSub → y ∈ KeepSub → ¬ (G.induce Rset).Adj x y) →
      3 * KeepSub.ncard ≤ 2 * Nat.card Rset →
      B₀ ⊆ Keep →
      ∃ X' Y' : Set V, X' ∪ Y' = Set.univ ∧
        (∀ ⦃u v : V⦄, u ∈ X' \ Y' → v ∈ Y' \ X' → ¬ G.Adj u v) ∧
        IsBrambleCover ℬ Y' ∧
        (X' ∩ Y').ncard ≤ (X ∩ Y).ncard + a ∧
        3 * (Y' \ X').ncard ≤ 2 * Rset.ncard := by
    intro Side Keep SideSub KeepSub hSide_eq hKeep_eq hdSM hdKM hdSK hun_R hno_SK hbal_K hB₀_K
    let X' : Set V := X ∪ Side ∪ MV
    let Y' : Set V := (X ∩ Y) ∪ MV ∪ Keep
    have hun' : X' ∪ Y' = Set.univ := by
      ext v
      have hv_all : v ∈ X ∪ Y := huniv ▸ Set.mem_univ v
      simp only [X', Y', Set.mem_union, Set.mem_univ, iff_true]
      rcases hv_all with hvX | hvY
      · exact Or.inl (Or.inl (Or.inl hvX))
      · rw [hY_eq, ← hun_R] at hvY
        rcases hvY with hvS | ((hvSide | hvM) | hvKeep)
        · exact Or.inr (Or.inl (Or.inl hvS))
        · exact Or.inl (Or.inl (Or.inr hvSide))
        · exact Or.inl (Or.inr hvM)
        · exact Or.inr (Or.inr hvKeep)
    have hKeep_sub_R : Keep ⊆ Rset := fun _ hv ↦ hun_R ▸ Or.inr hv
    have hSide_sub_R : Side ⊆ Rset := fun _ hv ↦ hun_R ▸ Or.inl (Or.inl hv)
    have hMV_sub_R : MV ⊆ Rset := fun _ hv ↦ hun_R ▸ Or.inl (Or.inr hv)
    have hdiff_Y' : Y' \ X' = Keep := by
      ext v
      simp only [X', Y', Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ⟨(hvS | hvM) | hvK, hnotX'⟩
        · exact (hnotX' (Or.inl (Or.inl hvS.1))).elim
        · exact (hnotX' (Or.inr hvM)).elim
        · exact hvK
      · intro hvK
        refine ⟨Or.inr hvK, ?_⟩
        rintro ((hvX | hvSide) | hvM)
        · exact (hKeep_sub_R hvK).2 hvX
        · exact Set.disjoint_right.mp hdSK hvK hvSide
        · exact Set.disjoint_left.mp hdKM hvK hvM
    have hno' : ∀ ⦃u v : V⦄, u ∈ X' \ Y' → v ∈ Y' \ X' → ¬ G.Adj u v := by
      intro u v hu hv hadj
      rw [hdiff_Y'] at hv
      have hvR : v ∈ Rset := hKeep_sub_R hv
      rcases hu.1 with (huX | huSide) | huM
      · have hu_not_Y : u ∉ Y := fun huY ↦ hu.2 (Or.inl (Or.inl ⟨huX, huY⟩))
        exact hno ⟨huX, hu_not_Y⟩ hvR hadj
      · rw [hSide_eq] at huSide
        rw [hKeep_eq] at hv
        obtain ⟨x, hx, rfl⟩ := huSide
        obtain ⟨y, hy, rfl⟩ := hv
        exact hno_SK hx hy hadj
      · exact hu.2 (Or.inl (Or.inr huM))
    have hinter' : X' ∩ Y' = (X ∩ Y) ∪ MV := by
      ext v
      simp only [X', Y', Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨(hvX | hvSide) | hvM, (hvS | hvM') | hvK⟩
        · exact Or.inl hvS
        · exact Or.inr hvM'
        · exact ((hKeep_sub_R hvK).2 hvX).elim
        · exact ((hSide_sub_R hvSide).2 hvS.1).elim
        · exact Or.inr hvM'
        · exact (Set.disjoint_left.mp hdSK hvSide hvK).elim
        · exact Or.inr hvM
        · exact Or.inr hvM
        · exact Or.inr hvM
      · rintro (hvS | hvM)
        · exact ⟨Or.inl (Or.inl hvS.1), Or.inl (Or.inl hvS)⟩
        · exact ⟨Or.inr hvM, Or.inl (Or.inr hvM)⟩
    have hcov' : IsBrambleCover ℬ Y' :=
      brambleCover_of_subset_interior hℬ hun' hno' hB₀ (hdiff_Y'.symm ▸ hB₀_K)
    have hsep_le' : (X' ∩ Y').ncard ≤ (X ∩ Y).ncard + a := by
      rw [hinter']
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hMV_le _)
    have hbal_Keep : 3 * (Y' \ X').ncard ≤ 2 * Rset.ncard := by
      rw [hdiff_Y', hKeep_eq, Set.ncard_image_of_injective _ Subtype.val_injective,
        ← Nat.card_coe_set_eq Rset]
      exact hbal_K
    exact ⟨X', Y', hun', hno', hcov', hsep_le', hbal_Keep⟩
  rcases hB₀_U1_or_U2 with hB₀_1 | hB₀_2
  · refine hbuild U₂V U₁V U₂ U₁ rfl rfl hdM2_V.symm hd1M_V hd12_V.symm ?_
      (fun x y hx hy hadj ↦ hU_nocross hy hx hadj.symm) hU₁_bal hB₀_1
    rw [← hpart_R]
    ext v
    simp only [Set.mem_union]
    tauto
  · exact hbuild U₁V U₂V U₁ U₂ rfl rfl hd1M_V hdM2_V.symm hd12_V hpart_R hU_nocross hU₂_bal hB₀_2

/-- Iterating `step_shrink_interior` `m` times from separator size `≤ k₀` when
`k₀ + m * a < brambleOrder ℬ` yields a separation of order `≤ k₀ + m * a` with
`3 ^ m * (Y_m \ X_m).ncard ≤ 2 ^ m * (Y_0 \ X_0).ncard`. -/
private lemma iterate_shrink_interior [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)}
    (hℬ : IsBramble G ℬ) {a : ℕ} (ha : 1 ≤ a)
    (hbal_ind : ∀ U : Set V, 2 ≤ U.ncard → HasBalancedVertexSeparation (G.induce U) a) :
    ∀ (m : ℕ) {X₀ Y₀ : Set V},
      X₀ ∪ Y₀ = Set.univ →
      (∀ ⦃u v : V⦄, u ∈ X₀ \ Y₀ → v ∈ Y₀ \ X₀ → ¬ G.Adj u v) →
      IsBrambleCover ℬ Y₀ →
      (X₀ ∩ Y₀).ncard + m * a < brambleOrder ℬ →
      ∃ Xm Ym : Set V, Xm ∪ Ym = Set.univ ∧
        (∀ ⦃u v : V⦄, u ∈ Xm \ Ym → v ∈ Ym \ Xm → ¬ G.Adj u v) ∧
        IsBrambleCover ℬ Ym ∧
        (Xm ∩ Ym).ncard ≤ (X₀ ∩ Y₀).ncard + m * a ∧
        3 ^ m * (Ym \ Xm).ncard ≤ 2 ^ m * (Y₀ \ X₀).ncard := by
  intro m
  induction m with
  | zero =>
    intro X₀ Y₀ hun hno hcov _
    exact ⟨X₀, Y₀, hun, hno, hcov, by simp, by simp⟩
  | succ m ih =>
    intro X₀ Y₀ hun hno hcov hlt
    have hlt1 : (X₀ ∩ Y₀).ncard + a < brambleOrder ℬ := by
      have hm : a ≤ (m + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos m)
      omega
    obtain ⟨X₁, Y₁, hun₁, hno₁, hcov₁, hsep₁, hbal₁⟩ :=
      step_shrink_interior hℬ ha hbal_ind hun hno hcov hlt1
    have hlt_m : (X₁ ∩ Y₁).ncard + m * a < brambleOrder ℬ := by
      have hmul : (m + 1) * a = a + m * a := by ring
      omega
    obtain ⟨Xm, Ym, hunm, hnom, hcovm, hsepm, hbalm⟩ :=
      ih hun₁ hno₁ hcov₁ hlt_m
    refine ⟨Xm, Ym, hunm, hnom, hcovm, ?_, ?_⟩
    · have hmul : (m + 1) * a = a + m * a := by ring
      omega
    · calc 3 ^ (m + 1) * (Ym \ Xm).ncard
          = 3 * (3 ^ m * (Ym \ Xm).ncard) := by ring
        _ ≤ 3 * (2 ^ m * (Y₁ \ X₁).ncard) := Nat.mul_le_mul_left 3 hbalm
        _ = 2 ^ m * (3 * (Y₁ \ X₁).ncard) := by ring
        _ ≤ 2 ^ m * (2 * (Y₀ \ X₀).ncard) := Nat.mul_le_mul_left _ hbal₁
        _ = 2 ^ (m + 1) * (Y₀ \ X₀).ncard := by ring

/-- Pendant-leaf augmentation `pendantGraph H : SimpleGraph (W ⊕ W)` used for Dvořák–Norin's
vertex-capacitated Menger `w`-cloud argument. -/
private def pendantGraph (H : SimpleGraph W) : SimpleGraph (W ⊕ W) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr v | .inr v, .inl u => u = v
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by rcases x with u | u <;> rcases y with v | v <;> simp_all [adj_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with u | u <;> simp at h⟩

/-- **Dvořák–Norin `w`-Cloud Dichotomy**: for any finite simple graph `H : SimpleGraph W`,
`S : Set W`, `k₀ : ℕ`, `w ≥ 1`, and `N ≤ (k₀ + 1) * w`, either:
1. *(Cloud)* there exist `s, t : Fin N → W` and walks `Q : ∀ i, H.Walk (s i) (t i)` with
   `s i ∈ S`, `Function.Injective t`, every `x : W` lying on at most `w` walks `Q i`, and every
   walk vertex already contained in `Set.range t` (`(Set.range t).ncard = N`); or
2. *(Small Cut)* there exists `Z : Set W` with `Z.ncard ≤ k₀` such that the set of vertices in
   `W \ Z` reachable from `S \ Z` in `H.induce Zᶜ` has cardinality strictly less than `N`. -/
private lemma cloud_or_cut_dichotomy [Finite W] (H : SimpleGraph W) (S : Set W)
    {k₀ w N : ℕ} (hN : N ≤ (k₀ + 1) * w) :
    (∃ (s t : Fin N → W) (Q : ∀ i : Fin N, H.Walk (s i) (t i)),
      (∀ i, s i ∈ S) ∧ Function.Injective t ∧
      (∀ x : W, (Set.ncard {i : Fin N | x ∈ (Q i).support}) ≤ w) ∧
      (∀ i, ∀ x ∈ (Q i).support, x ∈ Set.range t)) ∨
    (∃ Z : Set W, Z.ncard ≤ k₀ ∧
      {x : W | ∃ (hx : x ∉ Z) (s₀ : W) (_ : s₀ ∈ S) (hsZ : s₀ ∉ Z),
        (H.induce Zᶜ).Reachable ⟨s₀, hsZ⟩ ⟨x, hx⟩}.ncard < N) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let Hstar := pendantGraph H
  let hSfin := Set.toFinite S
  let A : Finset (W ⊕ W) := hSfin.toFinset.image Sum.inl
  let B : Finset (W ⊕ W) := Finset.univ.image Sum.inr
  let cap : W ⊕ W → ℕ := Sum.elim (fun _ ↦ w) (fun _ ↦ 1)
  obtain ⟨k, a_end, b_end, P, Xsep, haA, hbB, _, hint, hcap, hsep, hsum⟩ :=
    SimpleGraph.exists_paths_setSeparator_sum_eq (G := Hstar) cap A B
  by_cases hkN : N ≤ k
  · left
    let idx : Fin N → Fin k := Fin.castLE hkN
    have hs_ex : ∀ i : Fin N, ∃ x : W, x ∈ S ∧ a_end (idx i) = Sum.inl x := by
      intro i
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (haA (idx i))
      exact ⟨x, hSfin.mem_toFinset.mp hx, heq.symm⟩
    have ht_ex : ∀ i : Fin N, ∃ y : W, b_end (idx i) = Sum.inr y := by
      intro i
      obtain ⟨y, _, heq⟩ := Finset.mem_image.mp (hbB (idx i))
      exact ⟨y, heq.symm⟩
    let s₀ : Fin N → W := fun i ↦ (hs_ex i).choose
    let t₀ : Fin N → W := fun i ↦ (ht_ex i).choose
    have hs₀_mem : ∀ i : Fin N, s₀ i ∈ S := fun i ↦ (hs_ex i).choose_spec.1
    have ha_eq : ∀ i : Fin N, a_end (idx i) = Sum.inl (s₀ i) :=
      fun i ↦ (hs_ex i).choose_spec.2
    have hb_eq : ∀ i : Fin N, b_end (idx i) = Sum.inr (t₀ i) :=
      fun i ↦ (ht_ex i).choose_spec
    have ht₀_inj : Function.Injective t₀ := by
      intro i₁ i₂ heq
      by_contra hne
      have h1 := hcap (Sum.inr (t₀ i₁))
      dsimp only [cap, Sum.elim_inr] at h1
      rw [Finset.filter_congr_decidable] at h1
      have h2 : ({idx i₁, idx i₂} : Finset (Fin k)).card ≤ 1 :=
        (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
          rcases Finset.mem_insert.mp hj with rfl | hj2
          · rw [← hb_eq i₁]; exact (P (idx i₁)).end_mem_support
          · rw [Finset.mem_singleton.mp hj2, heq, ← hb_eq i₂]
            exact (P (idx i₂)).end_mem_support⟩).trans h1
      rw [Finset.card_pair (Fin.castLE_injective hkN |>.ne hne)] at h2
      omega
    have hex_walk : ∀ i : Fin N,
        ∃ q : H.Walk (s₀ i) (t₀ i),
          ∀ x ∈ q.support, Sum.inl x ∈ (P (idx i)).support := by
      intro i
      have hno_inr_mid : ∀ u ∈ (P (idx i)).support, u ≠ b_end (idx i) →
          ∃ x : W, u = Sum.inl x := by
        intro u hu hne_b
        rcases u with x | y
        · exact ⟨x, rfl⟩
        · exfalso
          have hne_a : (Sum.inr y : W ⊕ W) ≠ a_end (idx i) := by rw [ha_eq i]; simp
          exact (hint (idx i) (Sum.inr y) hu hne_a hne_b).2
            (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)
      have extract_walk : ∀ {u v : W ⊕ W} (wlk : Hstar.Walk u v),
          (∀ z ∈ wlk.support, z ≠ v → ∃ x : W, z = Sum.inl x) →
          ∀ (x₀ y₀ : W), u = Sum.inl x₀ → v = Sum.inr y₀ →
          ∃ q : H.Walk x₀ y₀, ∀ x ∈ q.support, Sum.inl x ∈ wlk.support := by
        intro u v wlk
        induction wlk with
        | nil => intro _ _ _ hu hv; cases hu.symm.trans hv
        | @cons u w v huv rest ih =>
          intro hmid x₀ y₀ hu hv
          subst hu hv
          rcases w with x₁ | y₁
          · obtain ⟨q_rest, hq_rest⟩ := ih
              (fun z hz hne ↦ hmid z (List.mem_cons_of_mem _ hz) hne) x₁ y₀ rfl rfl
            refine ⟨Walk.cons huv q_rest, fun x hx ↦ ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hq_rest x hx')
          · have hxy : x₀ = y₁ := huv
            have hy10 : y₁ = y₀ := by
              by_contra hne
              obtain ⟨_, hbad⟩ := hmid (Sum.inr y₁)
                (List.mem_cons_of_mem _ rest.start_mem_support) (by simp [hne])
              cases hbad
            refine ⟨(Walk.nil : H.Walk x₀ x₀).copy rfl (hxy.trans hy10), fun x hx ↦ ?_⟩
            rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
            exact hx ▸ List.mem_cons_self
      exact extract_walk (P (idx i)) hno_inr_mid (s₀ i) (t₀ i) (ha_eq i) (hb_eq i)
    let Q₀ : ∀ i : Fin N, H.Walk (s₀ i) (t₀ i) := fun i ↦ (hex_walk i).choose
    have hQ₀_cap : ∀ x : W, (Set.ncard {i : Fin N | x ∈ (Q₀ i).support}) ≤ w := by
      intro x
      have hfin_eq : ({i : Fin N | x ∈ (Q₀ i).support}).ncard =
          (Finset.univ.filter fun i : Fin N ↦ x ∈ (Q₀ i).support).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
      have h1 := hcap (Sum.inl x)
      dsimp only [cap, Sum.elim_inl] at h1
      rw [Finset.filter_congr_decidable] at h1
      rw [hfin_eq, ← Finset.card_image_of_injective _ (Fin.castLE_injective hkN)]
      refine (Finset.card_le_card fun j hj ↦ ?_).trans h1
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hex_walk i).choose_spec x (Finset.mem_filter.mp hi).2⟩
    let CloudPred : ℕ → Prop := fun L ↦
      ∃ (s t : Fin N → W) (Q : ∀ i : Fin N, H.Walk (s i) (t i)),
        (∀ i, s i ∈ S) ∧ Function.Injective t ∧
        (∀ x : W, (Set.ncard {i : Fin N | x ∈ (Q i).support}) ≤ w) ∧
        (∑ i : Fin N, (Q i).length) = L
    obtain ⟨s, t, Q, hs_mem, ht_inj, hQ_cap, hQ_len⟩ :=
      Nat.sInf_mem (s := {L : ℕ | CloudPred L})
        ⟨∑ i : Fin N, (Q₀ i).length, s₀, t₀, Q₀, hs₀_mem, ht₀_inj, hQ₀_cap, rfl⟩
    refine ⟨s, t, Q, hs_mem, ht_inj, hQ_cap, ?_⟩
    intro i₀ x₀ hx₀
    by_contra hx₀_not
    have hne_end : x₀ ≠ t i₀ := fun heq ↦ hx₀_not ⟨i₀, heq.symm⟩
    let q_trunc : H.Walk (s i₀) x₀ := (Q i₀).takeUntil x₀ hx₀
    have hlen_lt : q_trunc.length < (Q i₀).length :=
      Walk.length_takeUntil_lt_length hx₀ hne_end
    let t' : Fin N → W := fun j ↦ if j = i₀ then x₀ else t j
    let Q' : ∀ j : Fin N, H.Walk (s j) (t' j) := fun j ↦
      if hj : j = i₀ then
        q_trunc.copy (congrArg s hj.symm) (by simp [t', hj])
      else
        (Q j).copy rfl (by simp [t', hj])
    have ht'_inj : Function.Injective t' := by
      intro j₁ j₂ h
      by_cases h1 : j₁ = i₀ <;> by_cases h2 : j₂ = i₀
      · exact h1.trans h2.symm
      · simp only [t', h1, h2, ↓reduceIte] at h; exact (hx₀_not ⟨j₂, h.symm⟩).elim
      · simp only [t', h1, h2, ↓reduceIte] at h; exact (hx₀_not ⟨j₁, h⟩).elim
      · simp only [t', h1, h2, ↓reduceIte] at h; exact ht_inj h
    have hQ'_supp : ∀ j : Fin N, ∀ z ∈ (Q' j).support, z ∈ (Q j).support := by
      intro j z hz
      dsimp only [Q'] at hz
      split_ifs at hz with hj
      · subst hj; rw [Walk.support_copy] at hz
        exact Walk.support_takeUntil_subset_support (Q j) hx₀ hz
      · rwa [Walk.support_copy] at hz
    have hQ'_cap : ∀ z : W, (Set.ncard {j : Fin N | z ∈ (Q' j).support}) ≤ w := fun z ↦
      (Set.ncard_le_ncard (fun j hj ↦ hQ'_supp j z hj) (Set.toFinite _)).trans (hQ_cap z)
    have hsum_lt : (∑ j : Fin N, (Q' j).length) < ∑ j : Fin N, (Q j).length := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · dsimp only [Q']
        split_ifs with hj
        · subst hj; rw [Walk.length_copy]; exact hlen_lt.le
        · rw [Walk.length_copy]
      · simp only [Q', ↓reduceDIte, Walk.length_copy]; exact hlen_lt
    have hmin := Nat.sInf_le (s := {L : ℕ | CloudPred L})
      ⟨s, t', Q', hs_mem, ht'_inj, hQ'_cap, rfl⟩
    omega
  · right
    push Not at hkN
    let Zfin : Finset W := Finset.univ.filter fun x : W ↦ Sum.inl x ∈ Xsep
    let Rfin : Finset W := Finset.univ.filter fun x : W ↦ Sum.inr x ∈ Xsep
    have hsum_split : w * Zfin.card + Rfin.card = k := by
      have hpart : Xsep = Zfin.image Sum.inl ∪ Rfin.image Sum.inr := by
        ext u
        rcases u with x | y <;> simp [Zfin, Rfin]
      have hdisj : Disjoint (Zfin.image Sum.inl) (Rfin.image Sum.inr) := by
        rw [Finset.disjoint_left]
        rintro _ hx hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hy
        cases heq
      rw [← hsum, hpart, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      simp [cap, smul_eq_mul, mul_comm]
    let Z : Set W := (Zfin : Set W)
    have hZ_le : Z.ncard ≤ k₀ := by
      rw [Set.ncard_coe_finset]
      by_contra hgt
      have hge : k₀ + 1 ≤ Zfin.card := by omega
      have hmul : w * (k₀ + 1) ≤ w * Zfin.card := Nat.mul_le_mul_left w hge
      have hN' : N ≤ w * (k₀ + 1) := by rw [mul_comm]; exact hN
      omega
    let ReachSet : Set W := {x : W | ∃ (hx : x ∉ Z) (s₀ : W) (_ : s₀ ∈ S) (hsZ : s₀ ∉ Z),
      (H.induce Zᶜ).Reachable ⟨s₀, hsZ⟩ ⟨x, hx⟩}
    have hReach_sub : ReachSet ⊆ (Rfin : Set W) := by
      rintro x ⟨hxZ, s₀, hsS, hsZ, hreach⟩
      obtain ⟨p⟩ := hreach
      let ι_inl : H.induce Zᶜ →g Hstar :=
        { toFun := fun u ↦ Sum.inl u.1
          map_rel' := fun hadj ↦ hadj }
      let p_inl : Hstar.Walk (Sum.inl s₀) (Sum.inl x) := p.map ι_inl
      have hadj_end : Hstar.Adj (Sum.inl x) (Sum.inr x) := rfl
      let p_full : Hstar.Walk (Sum.inl s₀) (Sum.inr x) :=
        p_inl.append (Walk.cons hadj_end Walk.nil)
      have ha_mem : Sum.inl s₀ ∈ A :=
        Finset.mem_image.mpr ⟨s₀, hSfin.mem_toFinset.mpr hsS, rfl⟩
      have hb_mem : Sum.inr x ∈ B :=
        Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      obtain ⟨v, hv_supp, hv_Xsep⟩ := hsep _ ha_mem _ hb_mem p_full
      rw [Walk.support_append] at hv_supp
      rcases List.mem_append.mp hv_supp with hv_p | hv_tail
      · exfalso
        rw [Walk.support_map] at hv_p
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv_p
        have huZ : u.1 ∈ Z := by
          simp only [Z, Zfin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hv_Xsep
        exact u.2 huZ
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton]
          at hv_tail
        subst hv_tail
        simp [Rfin, hv_Xsep]
    have hR_lt : ReachSet.ncard < N := by
      have hle := Set.ncard_le_ncard hReach_sub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hle
      omega
    exact ⟨Z, hZ_le, hR_lt⟩

/-- **Lemma 2.1 (`main.tex:193–195`, Dvořák–Norin [DN19], induced-subgraph form)**: if every
induced subgraph on at least two vertices of a finite simple graph `G` has a `(2/3)`-balanced
vertex separation of order at most `a`, then `graphTreewidth G ≤ 15 * a`. -/
theorem lemma_2_1_dvorak_norin_of_induce [Finite V] (G : SimpleGraph V) (a : ℕ)
    (hbal : ∀ U : Set V, 2 ≤ U.ncard → HasBalancedVertexSeparation (G.induce U) a) :
    graphTreewidth G ≤ 15 * a := by
  classical
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro hadj
      have h2 : (({u, v} : Set V)).ncard = 2 := Set.ncard_pair hadj.ne
      obtain ⟨V₁, S, V₂, hsep, hV₁, hV₂⟩ := hbal {u, v} (by omega)
      rw [isSeparationTriple_iff_of_finite] at hsep
      obtain ⟨hS0, hd1S, hd12, hdS2, huniv, hnocross⟩ := hsep
      have hS_emp : S = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (Nat.le_zero.mp hS0)
      subst hS_emp
      rw [Nat.card_coe_set_eq, h2] at hV₁ hV₂
      have hsum : V₁.ncard + V₂.ncard = 2 := by
        rw [← Set.ncard_union_eq hd12 (Set.toFinite V₁) (Set.toFinite V₂)]
        have hun : V₁ ∪ V₂ = Set.univ := by simpa using huniv
        rw [hun, Set.ncard_univ, Nat.card_coe_set_eq, h2]
      have h1 : V₁.ncard = 1 ∧ V₂.ncard = 1 := by omega
      have hu_mem : (⟨u, by simp⟩ : ({u, v} : Set V)) ∈ V₁ ∪ V₂ := by
        have hun : V₁ ∪ V₂ = Set.univ := by simpa using huniv
        rw [hun]; trivial
      have hv_mem : (⟨v, by simp⟩ : ({u, v} : Set V)) ∈ V₁ ∪ V₂ := by
        have hun : V₁ ∪ V₂ = Set.univ := by simpa using huniv
        rw [hun]; trivial
      rcases hu_mem with hu1 | hu2 <;> rcases hv_mem with hv1 | hv2
      · have hpair_sub : ({⟨u, by simp⟩, ⟨v, by simp⟩} : Set ({u, v} : Set V)) ⊆ V₁ := by
          rintro x (rfl | rfl) <;> assumption
        have hpair_card := Set.ncard_le_ncard hpair_sub (Set.toFinite V₁)
        rw [Set.ncard_pair (Subtype.coe_ne_coe.mp hadj.ne), h1.1] at hpair_card
        omega
      · exact hnocross hu1 hv2 hadj
      · exact hnocross hv1 hu2 hadj.symm
      · have hpair_sub : ({⟨u, by simp⟩, ⟨v, by simp⟩} : Set ({u, v} : Set V)) ⊆ V₂ := by
          rintro x (rfl | rfl) <;> assumption
        have hpair_card := Set.ncard_le_ncard hpair_sub (Set.toFinite V₂)
        rw [Set.ncard_pair (Subtype.coe_ne_coe.mp hadj.ne), h1.2] at hpair_card
        omega
    change G.treewidth ≤ 15 * 0
    rw [hbot, SimpleGraph.treewidth_bot]
  · change G.treewidth ≤ 15 * a
    rw [PaperLib.SimpleGraph.treewidth_le_iff_forall_brambleOrder_le]
    intro ℬ hℬ
    by_contra hgt
    push Not at hgt
    let P_R : ℕ → Prop := fun R ↦
      ∃ b : BrambleSep G ℬ (14 * a), (b.Y \ b.X).ncard = R
    obtain ⟨b₀, hb₀_R⟩ :=
      Nat.sInf_mem (s := {R : ℕ | P_R R})
        ⟨_, brambleSep_empty G hℬ (14 * a), rfl⟩
    let Rmin : ℕ := sInf {R : ℕ | P_R R}
    let P_S : ℕ → Prop := fun s_sz ↦
      ∃ b : BrambleSep G ℬ (14 * a), (b.Y \ b.X).ncard = Rmin ∧ (b.X ∩ b.Y).ncard = s_sz
    obtain ⟨b, hb_R, hb_S⟩ :=
      Nat.sInf_mem (s := {s_sz : ℕ | P_S s_sz}) ⟨(b₀.X ∩ b₀.Y).ncard, b₀, hb₀_R, rfl⟩
    let Smin : ℕ := sInf {s_sz : ℕ | P_S s_sz}
    let X := b.X
    let Y := b.Y
    let S := X ∩ Y
    let Rset := Y \ X
    have hR_eq : Rset.ncard = Rmin := hb_R
    have hS_eq : S.ncard = Smin := hb_S
    have hY_card : 15 * a + 2 ≤ Y.ncard :=
      hgt.trans_le b.cover.brambleOrder_le_ncard
    have hY_split : Y = S ∪ Rset := by
      ext v; simp only [S, Rset, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hS_le14 : S.ncard ≤ 14 * a := b.sep_le
    have hR_ge : a + 2 ≤ Rmin := by
      have hu := Set.ncard_union_le S Rset
      rw [← hY_split, hR_eq] at hu
      omega
    have hS_gt13 : 13 * a + 1 ≤ S.ncard := by
      by_contra hle13
      have hlt_ord : S.ncard + a < brambleOrder ℬ := by omega
      obtain ⟨X', Y', hun', hno', hcov', hsep', hbal'⟩ :=
        step_shrink_interior hℬ ha_pos hbal b.union_eq b.no_cross b.cover hlt_ord
      let b' : BrambleSep G ℬ (14 * a) := ⟨X', Y', hun', hno', hcov', by omega⟩
      have hR'_lt : (b'.Y \ b'.X).ncard < Rmin := by
        dsimp only [b']
        omega
      have hmin := Nat.sInf_le (s := {R : ℕ | P_R R}) ⟨b', rfl⟩
      exact hR'_lt.not_ge hmin
    have hcontra_split_S : ∀ (Hset : Set V), Rset ⊆ Hset → Hset ⊆ Rset ∪ X →
        ∀ (U₁ M U₂ : Set Hset),
          IsSeparationTriple (G.induce Hset) a U₁ M U₂ →
          a + 1 ≤ (S ∩ (Subtype.val '' U₁)).ncard →
          a + 1 ≤ (S ∩ (Subtype.val '' U₂)).ncard → False := by
      intro Hset hR_sub hH_sub U₁ M U₂ hsep hSU₁ hSU₂
      obtain ⟨hMV_le, hd1M_V, hd12_V, hdM2_V, hpart_H, hU_nocross⟩ := lift_separation_triple hsep
      let U₁V : Set V := Subtype.val '' U₁
      let MV : Set V := Subtype.val '' M
      let U₂V : Set V := Subtype.val '' U₂
      have hSM_lt : (S ∪ MV).ncard < brambleOrder ℬ :=
        (Set.ncard_union_le _ _).trans_lt (by dsimp only [MV]; omega)
      have hnot_cov : ¬ ∀ B ∈ ℬ, ((S ∪ MV) ∩ B).Nonempty := fun hc ↦
        hSM_lt.not_ge (IsBrambleCover.brambleOrder_le_ncard hc)
      push Not at hnot_cov
      obtain ⟨B₀, hB₀, hB₀_empty⟩ := hnot_cov
      have hB₀_disj : Disjoint B₀ (S ∪ MV) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm _ _ ▸ hB₀_empty)
      obtain ⟨y₀, hy₀Y, hy₀B₀⟩ := b.cover B₀ hB₀
      have hB₀_sub_R : B₀ ⊆ Rset := by
        intro z hz
        have hconn := hℬ.connected_of_mem hB₀
        obtain ⟨p⟩ := hconn.preconnected ⟨y₀, hy₀B₀⟩ ⟨z, hz⟩
        have hy₀R : y₀ ∈ Rset := by
          change y₀ ∈ Y at hy₀Y
          rw [hY_split] at hy₀Y
          exact hy₀Y.resolve_left fun hS ↦ Set.disjoint_left.mp hB₀_disj hy₀B₀ (Or.inl hS)
        have hwalk : ∀ {a' b' : B₀}, (G.induce B₀).Walk a' b' → a'.1 ∈ Rset → b'.1 ∈ Rset := by
          intro a' b' q
          induction q with
          | nil => exact id
          | @cons a' w b' haw q ih =>
            intro haR
            refine ih ?_
            have hw_not_S : w.1 ∉ S := fun hS ↦
              Set.disjoint_left.mp hB₀_disj w.2 (Or.inl hS)
            by_contra hw_not_R
            have hw_XY : w.1 ∈ X \ Y := by
              have hall : w.1 ∈ X ∪ Y := b.union_eq ▸ Set.mem_univ w.1
              rcases hall with hwX | hwY
              · exact ⟨hwX, fun hwY ↦ hw_not_S ⟨hwX, hwY⟩⟩
              · exact (hw_not_R ⟨hwY, fun hwX ↦ hw_not_S ⟨hwX, hwY⟩⟩).elim
            exact b.no_cross hw_XY haR haw.symm
        exact hwalk p hy₀R
      have hB₀_U1_or_U2 : B₀ ⊆ U₁V \ X ∨ B₀ ⊆ U₂V \ X := by
        have hy₀_in : y₀ ∈ U₁V ∪ U₂V := by
          have hy₀_all : y₀ ∈ U₁V ∪ MV ∪ U₂V := hpart_H.symm ▸ hR_sub (hB₀_sub_R hy₀B₀)
          rcases hy₀_all with (h1 | hM) | h2
          · exact Or.inl h1
          · exact (Set.disjoint_left.mp hB₀_disj hy₀B₀ (Or.inr hM)).elim
          · exact Or.inr h2
        have hwalk_side : ∀ {Side : Set V},
            (Side = U₁V ∨ Side = U₂V) → y₀ ∈ Side → B₀ ⊆ Side \ X := by
          intro Side hcases hyS z hz
          refine ⟨?_, (hB₀_sub_R hz).2⟩
          have hconn := hℬ.connected_of_mem hB₀
          obtain ⟨p⟩ := hconn.preconnected ⟨y₀, hy₀B₀⟩ ⟨z, hz⟩
          have hstep : ∀ {a' b' : B₀}, (G.induce B₀).Walk a' b' → a'.1 ∈ Side → b'.1 ∈ Side := by
            intro a' b' q
            induction q with
            | nil => exact id
            | @cons a' w b' haw q ih =>
              intro haS
              refine ih ?_
              have hwH : w.1 ∈ Hset := hR_sub (hB₀_sub_R w.2)
              have hw_not_M : w.1 ∉ MV := fun hM ↦
                Set.disjoint_left.mp hB₀_disj w.2 (Or.inr hM)
              have hw_all : w.1 ∈ U₁V ∪ MV ∪ U₂V := hpart_H.symm ▸ hwH
              rcases hcases with rfl | rfl
              · rcases hw_all with (h1 | hM) | h2
                · exact h1
                · exact (hw_not_M hM).elim
                · obtain ⟨u₁, hu₁, hu₁_eq⟩ := haS
                  obtain ⟨u₂, hu₂, hu₂_eq⟩ := h2
                  exact (hU_nocross hu₁ hu₂ (by simpa [hu₁_eq, hu₂_eq] using haw)).elim
              · rcases hw_all with (h1 | hM) | h2
                · obtain ⟨u₂, hu₂, hu₂_eq⟩ := haS
                  obtain ⟨u₁, hu₁, hu₁_eq⟩ := h1
                  exact (hU_nocross hu₁ hu₂ (by simpa [hu₁_eq, hu₂_eq] using haw.symm)).elim
                · exact (hw_not_M hM).elim
                · exact h2
          exact hstep p hyS
        rcases hy₀_in with hy1 | hy2
        · exact Or.inl (hwalk_side (Or.inl rfl) hy1)
        · exact Or.inr (hwalk_side (Or.inr rfl) hy2)
      have hfinish_side : ∀ (Drop Keep : Set V) (DropSub KeepSub : Set Hset),
          Drop = Subtype.val '' DropSub → Keep = Subtype.val '' KeepSub →
          Disjoint Drop MV → Disjoint Keep MV → Disjoint Drop Keep →
          Drop ∪ MV ∪ Keep = Hset →
          (∀ ⦃x y : Hset⦄, x ∈ DropSub → y ∈ KeepSub → ¬ (G.induce Hset).Adj x y) →
          a + 1 ≤ (S ∩ Drop).ncard →
          B₀ ⊆ Keep \ X → False := by
        intro Drop Keep DropSub KeepSub hD_eq hK_eq hdDM hdKM hdDK hun_H hno_DK hSD hB₀_K
        let X' : Set V := X ∪ Drop ∪ MV
        let Y' : Set V := (S \ Drop) ∪ MV ∪ (Keep \ X)
        have hun' : X' ∪ Y' = Set.univ := by
          ext v
          have hv_all : v ∈ X ∪ Y := b.union_eq ▸ Set.mem_univ v
          simp only [X', Y', Set.mem_union, Set.mem_univ, iff_true]
          rcases hv_all with hvX | hvY
          · exact Or.inl (Or.inl (Or.inl hvX))
          · rw [hY_split] at hvY
            rcases hvY with hvS | hvR
            · exact Or.inl (Or.inl (Or.inl hvS.1))
            · have hvH : v ∈ Drop ∪ MV ∪ Keep := hun_H.symm ▸ hR_sub hvR
              rcases hvH with (hvD | hvM) | hvK
              · exact Or.inl (Or.inl (Or.inr hvD))
              · exact Or.inl (Or.inr hvM)
              · exact Or.inr (Or.inr ⟨hvK, hvR.2⟩)
        have hKeep_diff_sub : Keep \ X ⊆ Rset := by
          intro v ⟨hvK, hvnotX⟩
          have hvH : v ∈ Hset := hun_H ▸ Or.inr hvK
          exact (hH_sub hvH).resolve_right hvnotX
        have hdiff_Y' : Y' \ X' = Keep \ X := by
          ext v
          simp only [X', Y', Set.mem_sdiff, Set.mem_union]
          constructor
          · rintro ⟨(hvS | hvM) | ⟨hvK, hvnotX⟩, hnotX'⟩
            · exact (hnotX' (Or.inl (Or.inl hvS.1.1))).elim
            · exact (hnotX' (Or.inr hvM)).elim
            · exact ⟨hvK, hvnotX⟩
          · rintro ⟨hvK, hvnotX⟩
            refine ⟨Or.inr ⟨hvK, hvnotX⟩, ?_⟩
            rintro ((hvX | hvD) | hvM)
            · exact hvnotX hvX
            · exact Set.disjoint_right.mp hdDK hvK hvD
            · exact Set.disjoint_left.mp hdKM hvK hvM
        have hno' : ∀ ⦃u v : V⦄, u ∈ X' \ Y' → v ∈ Y' \ X' → ¬ G.Adj u v := by
          intro u v hu hv hadj
          rw [hdiff_Y'] at hv
          have hvR : v ∈ Rset := hKeep_diff_sub hv
          rcases hu.1 with (huX | huD) | huM
          · by_cases huY : u ∈ Y
            · have huS : u ∈ S := ⟨huX, huY⟩
              have huD : u ∈ Drop := by
                by_contra hnotD
                exact hu.2 (Or.inl (Or.inl ⟨huS, hnotD⟩))
              rw [hD_eq] at huD
              obtain ⟨x, hx, rfl⟩ := huD
              have hvK : v ∈ Keep := hv.1
              rw [hK_eq] at hvK
              obtain ⟨y, hy, rfl⟩ := hvK
              exact hno_DK hx hy hadj
            · exact b.no_cross ⟨huX, huY⟩ hvR hadj
          · rw [hD_eq] at huD
            obtain ⟨x, hx, rfl⟩ := huD
            have hvK : v ∈ Keep := hv.1
            rw [hK_eq] at hvK
            obtain ⟨y, hy, rfl⟩ := hvK
            exact hno_DK hx hy hadj
          · exact hu.2 (Or.inl (Or.inr huM))
        have hinter_sub' : X' ∩ Y' ⊆ (S \ Drop) ∪ MV := by
          intro v hv
          rcases hv.2 with (hvSD | hvM) | ⟨hvK, hvnotX⟩
          · exact Or.inl hvSD
          · exact Or.inr hvM
          · rcases hv.1 with (hvX | hvD) | hvM
            · exact (hvnotX hvX).elim
            · exact (Set.disjoint_left.mp hdDK hvD hvK).elim
            · exact Or.inr hvM
        have hSD_card : (S \ Drop).ncard + (S ∩ Drop).ncard = S.ncard := by
          have hd : Disjoint (S \ Drop) (S ∩ Drop) :=
            disjoint_sdiff_self_left.mono_right Set.inter_subset_right
          rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _),
            Set.sdiff_union_inter]
        have hsep'_lt : (X' ∩ Y').ncard < Smin := by
          have h1 := (Set.ncard_le_ncard hinter_sub' (Set.toFinite _)).trans
            (Set.ncard_union_le (S \ Drop) MV)
          dsimp only [MV] at h1
          omega
        have hcov' : IsBrambleCover ℬ Y' :=
          brambleCover_of_subset_interior hℬ hun' hno' hB₀ (hdiff_Y'.symm ▸ hB₀_K)
        let b' : BrambleSep G ℬ (14 * a) := ⟨X', Y', hun', hno', hcov', by omega⟩
        have hR'_le : (b'.Y \ b'.X).ncard ≤ Rmin := by
          dsimp only [b']
          rw [hdiff_Y', ← hR_eq]
          exact Set.ncard_le_ncard hKeep_diff_sub (Set.toFinite Rset)
        rcases lt_or_eq_of_le hR'_le with hR'_lt | hR'_eq
        · exact hR'_lt.not_ge (Nat.sInf_le (s := {R : ℕ | P_R R}) ⟨b', rfl⟩)
        · exact hsep'_lt.not_ge (Nat.sInf_le (s := {s_sz : ℕ | P_S s_sz}) ⟨b', hR'_eq, rfl⟩)
      rcases hB₀_U1_or_U2 with hB₀_1 | hB₀_2
      · refine hfinish_side U₂V U₁V U₂ U₁ rfl rfl hdM2_V.symm hd1M_V hd12_V.symm ?_
          (fun x y hx hy hadj ↦ hU_nocross hy hx hadj.symm) hSU₂ hB₀_1
        rw [← hpart_H]; ext v; simp only [Set.mem_union]; tauto
      · exact hfinish_side U₁V U₂V U₁ U₂ rfl rfl hd1M_V hdM2_V.symm hd12_V hpart_H
          hU_nocross hSU₁ hB₀_2
    by_cases hR_small : Rmin ≤ 3 * a
    · obtain ⟨U₁, M, U₂, hsepY, hU₁_bal, hU₂_bal⟩ := hbal Y (by omega)
      obtain ⟨hMV_le, _, _, _, hpart_Y, _⟩ := lift_separation_triple hsepY
      rw [Nat.card_coe_set_eq] at hU₁_bal hU₂_bal
      have hY_le : Y.ncard ≤ S.ncard + Rmin := by
        rw [hY_split, ← hR_eq]
        exact Set.ncard_union_le S Rset
      let U₁V : Set V := Subtype.val '' U₁
      let MV : Set V := Subtype.val '' M
      let U₂V : Set V := Subtype.val '' U₂
      have hS_sum : S.ncard ≤ (S ∩ U₁V).ncard + MV.ncard + (S ∩ U₂V).ncard := by
        have hsub : S ⊆ (S ∩ U₁V) ∪ MV ∪ (S ∩ U₂V) := fun v hv ↦ by
          rcases (hpart_Y.symm ▸ hv.2) with (h1 | hM) | h2
          · exact Or.inl (Or.inl ⟨hv, h1⟩)
          · exact Or.inl (Or.inr hM)
          · exact Or.inr ⟨hv, h2⟩
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
      have hSU₁_le : (S ∩ U₁V).ncard ≤ U₁.ncard := by
        rw [← Set.ncard_image_of_injective U₁ Subtype.val_injective]
        exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      have hSU₂_le : (S ∩ U₂V).ncard ≤ U₂.ncard := by
        rw [← Set.ncard_image_of_injective U₂ Subtype.val_injective]
        exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
      exact hcontra_split_S Y (fun _ hv ↦ hv.1)
        (fun _ hvY ↦ (hY_split ▸ hvY).elim (fun hS ↦ Or.inr hS.1) Or.inl)
        U₁ M U₂ hsepY (by dsimp only [U₁V, MV, U₂V] at *; omega)
        (by dsimp only [U₁V, MV, U₂V] at *; omega)
    · push Not at hR_small
      let w : ℕ := (2 * Rmin) / (a + 1) + 1
      let N : ℕ := 6 * a * w + 2 * Rmin + 1
      have hw_pos : 1 ≤ w := Nat.succ_pos _
      have hw_div_gt : 2 * Rmin < (a + 1) * w := by
        dsimp only [w]
        have hmod := Nat.div_add_mod (2 * Rmin) (a + 1)
        have hlt_mod : (2 * Rmin) % (a + 1) < a + 1 := Nat.mod_lt _ (by omega)
        nlinarith
      have hw_div_le : (a + 1) * (w - 1) ≤ 2 * Rmin := by
        dsimp only [w]
        simpa [mul_comm] using Nat.div_mul_le_self (2 * Rmin) (a + 1)
      have hN_le : N ≤ (7 * a + 1) * w := by
        dsimp only [N]
        nlinarith
      let SX : Set X := {x : X | x.1 ∈ S}
      rcases cloud_or_cut_dichotomy (G.induce X) SX hN_le with
        ⟨s, t, Q, hs_mem, ht_inj, hQ_cap, hQ_supp⟩ | ⟨ZX, hZX_le, hReach_lt⟩
      · let Tends : Set V := Subtype.val '' Set.range t
        have hT_sub_X : Tends ⊆ X := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hT_disj_R : Disjoint Rset Tends :=
          Set.disjoint_left.mpr fun _ hvR hvT ↦ hvR.2 (hT_sub_X hvT)
        have hT_card : Tends.ncard = N := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective,
            Set.ncard_range_of_injective ht_inj, Nat.card_fin]
        let Hset : Set V := Rset ∪ Tends
        have hH_card : Hset.ncard = Rmin + N := by
          rw [Set.ncard_union_eq hT_disj_R (Set.toFinite _) (Set.toFinite _), hR_eq, hT_card]
        obtain ⟨U₁, M, U₂, hsepH, hU₁_bal, hU₂_bal⟩ := hbal Hset (by omega)
        obtain ⟨hMV_le, hd1M_V, hd12_V, hdM2_V, hpart_H, hU_nocross⟩ :=
          lift_separation_triple hsepH
        rw [Nat.card_coe_set_eq, hH_card] at hU₁_bal hU₂_bal
        let U₁V : Set V := Subtype.val '' U₁
        let MV : Set V := Subtype.val '' M
        let U₂V : Set V := Subtype.val '' U₂
        -- Double-counting lemma bounding how many walks hit any subset `Aset : Set V`.
        let _ : Fintype X := Fintype.ofFinite X
        let hitSet : Set V → Finset (Fin N) := fun Aset ↦
          Finset.univ.filter fun i : Fin N ↦ ∃ x ∈ (Q i).support, x.1 ∈ Aset
        have hhit_bound : ∀ Aset : Set V, (hitSet Aset).card ≤ Aset.ncard * w := by
          intro Aset
          let AX : Finset X := (Finset.univ : Finset X).filter fun x : X ↦ x.1 ∈ Aset
          have hAX_le : AX.card ≤ Aset.ncard := by
            have hinj_sub : (Subtype.val '' (AX : Set X)) ⊆ Aset := by
              rintro _ ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
            rw [← Set.ncard_coe_finset,
              ← Set.ncard_image_of_injective (AX : Set X) Subtype.val_injective]
            exact Set.ncard_le_ncard hinj_sub (Set.toFinite Aset)
          have hsub_bi : hitSet Aset ⊆
              AX.biUnion fun x : X ↦ Finset.univ.filter fun i : Fin N ↦ x ∈ (Q i).support := by
            intro i hi
            obtain ⟨x, hxQ, hxA⟩ := (Finset.mem_filter.mp hi).2
            exact Finset.mem_biUnion.mpr
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxQ⟩⟩
          have hcard1 := (Finset.card_le_card hsub_bi).trans Finset.card_biUnion_le
          have hcard2 : (∑ x ∈ AX, (Finset.univ.filter fun i : Fin N ↦ x ∈ (Q i).support).card) ≤
              ∑ _x ∈ AX, w := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hnc := hQ_cap x
            rwa [← Set.ncard_coe_finset, show ((Finset.univ.filter fun i : Fin N ↦
              x ∈ (Q i).support : Finset (Fin N)) : Set (Fin N)) =
              {i : Fin N | x ∈ (Q i).support} by ext i; simp]
          rw [Finset.sum_const, smul_eq_mul] at hcard2
          exact (hcard1.trans hcard2).trans (Nat.mul_le_mul_right w hAX_le)
        -- Show `a + 1 ≤ (S ∩ Side).ncard` for both `U₁V` and `U₂V`.
        have hside_ge : ∀ (Drop Keep : Set V) (DropSub KeepSub : Set Hset),
            Drop = Subtype.val '' DropSub → Keep = Subtype.val '' KeepSub →
            Drop ∪ MV ∪ Keep = Hset →
            Disjoint Drop MV → Disjoint Keep MV → Disjoint Drop Keep →
            (∀ ⦃x y : Hset⦄, x ∈ DropSub → y ∈ KeepSub → ¬ (G.induce Hset).Adj x y) →
            3 * KeepSub.ncard ≤ 2 * (Rmin + N) →
            a + 1 ≤ (S ∩ Drop).ncard := by
          intro Drop Keep DropSub KeepSub hD_eq hK_eq hpart hdDM hdKM hdDK hno_DK hK_bal
          by_contra hle_a
          push Not at hle_a
          let HitM := hitSet MV
          let HitSD := hitSet (S ∩ Drop)
          have hHitM_le : HitM.card ≤ a * w :=
            (hhit_bound MV).trans (Nat.mul_le_mul_right w hMV_le)
          have hHitSD_le : HitSD.card ≤ a * w :=
            (hhit_bound (S ∩ Drop)).trans (Nat.mul_le_mul_right w (Nat.lt_succ_iff.mp hle_a))
          let Good : Finset (Fin N) := Finset.univ \ (HitM ∪ HitSD)
          have hGood_ge : N - 2 * (a * w) ≤ Good.card := by
            have hu_le : (HitM ∪ HitSD).card ≤ HitM.card + HitSD.card := Finset.card_union_le _ _
            have hdiff := Finset.card_sdiff_add_card_inter Finset.univ (HitM ∪ HitSD)
            rw [Finset.card_univ, Fintype.card_fin] at hdiff
            have hint_le : (Finset.univ ∩ (HitM ∪ HitSD)).card ≤ (HitM ∪ HitSD).card :=
              Finset.card_le_card Finset.inter_subset_right
            dsimp only [Good]
            omega
          have hGood_in_Keep : ∀ i ∈ Good, (t i).1 ∈ Keep := by
            intro i hi
            have hi_not : i ∉ HitM ∪ HitSD := (Finset.mem_sdiff.mp hi).2
            have hi_notM : ¬ ∃ x ∈ (Q i).support, x.1 ∈ MV :=
              fun hm ↦ hi_not (Finset.mem_union_left _
                (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hm⟩))
            have hi_notSD : ¬ ∃ x ∈ (Q i).support, x.1 ∈ S ∩ Drop := by
              intro hm
              have hmem : i ∈ HitSD := by
                dsimp only [HitSD, hitSet]
                rw [Finset.filter_congr_decidable]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩
              exact hi_not (Finset.mem_union_right _ hmem)
            have hstart_supp : s i ∈ (Q i).support := (Q i).start_mem_support
            have hstart_H : (s i).1 ∈ Hset :=
              Or.inr ⟨s i, hQ_supp i (s i) hstart_supp, rfl⟩
            have hstart_Keep : (s i).1 ∈ Keep := by
              have hall : (s i).1 ∈ Drop ∪ MV ∪ Keep := hpart.symm ▸ hstart_H
              rcases hall with (hD | hM) | hK
              · exact (hi_notSD ⟨s i, hstart_supp, hs_mem i, hD⟩).elim
              · exact (hi_notM ⟨s i, hstart_supp, hM⟩).elim
              · exact hK
            have hwalk_K : ∀ {u v : X} (wlk : (G.induce X).Walk u v),
                (∀ x ∈ wlk.support, x ∈ Set.range t ∧ x.1 ∉ MV) →
                u.1 ∈ Keep → v.1 ∈ Keep := by
              intro u v wlk
              induction wlk with
              | nil => exact fun _ hu ↦ hu
              | @cons u z v huz rest ih =>
                intro hsupp huK
                refine ih (fun x hx ↦ hsupp x (List.mem_cons_of_mem _ hx)) ?_
                obtain ⟨hz_rng, hz_notM⟩ :=
                  hsupp z (List.mem_cons_of_mem _ rest.start_mem_support)
                have hzH : z.1 ∈ Hset := Or.inr ⟨z, hz_rng, rfl⟩
                have hz_all : z.1 ∈ Drop ∪ MV ∪ Keep := hpart.symm ▸ hzH
                rcases hz_all with (hzD | hzM) | hzK
                · exfalso
                  rw [hD_eq] at hzD
                  rw [hK_eq] at huK
                  obtain ⟨z', hz', hzeq⟩ := hzD
                  obtain ⟨u', hu', hueq⟩ := huK
                  have hadj_G : G.Adj z'.1 u'.1 := by
                    rw [hzeq, hueq]
                    exact huz.symm
                  exact hno_DK hz' hu' hadj_G
                · exact (hz_notM hzM).elim
                · exact hzK
            exact hwalk_K (Q i)
              (fun x hx ↦ ⟨hQ_supp i x hx, fun hxM ↦ hi_notM ⟨x, hx, hxM⟩⟩)
              hstart_Keep
          have hinj_tV : Function.Injective (fun i : Fin N ↦ (t i).1) :=
            Subtype.val_injective.comp ht_inj
          have hGood_le_Keep : Good.card ≤ KeepSub.ncard := by
            rw [← Set.ncard_image_of_injective KeepSub Subtype.val_injective, ← hK_eq,
              ← Set.ncard_coe_finset,
              ← Set.ncard_image_of_injective (Good : Set (Fin N)) hinj_tV]
            refine Set.ncard_le_ncard ?_ (Set.toFinite Keep)
            rintro _ ⟨i, hi, rfl⟩
            exact hGood_in_Keep i hi
          have hN_eq : N = 6 * (a * w) + 2 * Rmin + 1 := by dsimp only [N]; ring
          omega
        have hSU₁_ge : a + 1 ≤ (S ∩ U₁V).ncard :=
          hside_ge U₁V U₂V U₁ U₂ rfl rfl hpart_H hd1M_V hdM2_V.symm hd12_V hU_nocross hU₂_bal
        have hSU₂_ge : a + 1 ≤ (S ∩ U₂V).ncard :=
          hside_ge U₂V U₁V U₂ U₁ rfl rfl
            (by rw [← hpart_H]; ext v; simp only [Set.mem_union]; tauto)
            hdM2_V.symm hd1M_V hd12_V.symm (fun x y hx hy hadj ↦ hU_nocross hy hx hadj.symm)
            hU₁_bal
        exact hcontra_split_S Hset Set.subset_union_left
          (Set.union_subset_union_right Rset hT_sub_X) U₁ M U₂ hsepH hSU₁_ge hSU₂_ge
      · -- Branch 1 (Small Cut): `ZV ⊆ X` of size `≤ 7 * a` and `7` shrinking steps!
        let ZV : Set V := Subtype.val '' ZX
        let ReachX : Set X := {x : X | ∃ (hx : x ∉ ZX) (s₀ : X) (_ : s₀ ∈ SX) (hsZ : s₀ ∉ ZX),
          ((G.induce X).induce ZXᶜ).Reachable ⟨s₀, hsZ⟩ ⟨x, hx⟩}
        let ReachV : Set V := Subtype.val '' ReachX
        have hZV_le : ZV.ncard ≤ 7 * a := by
          rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
        have hReachV_lt : ReachV.ncard < N := by
          rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
        have hZV_sub_X : ZV ⊆ X := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hReachV_sub_X : ReachV ⊆ X \ ZV := by
          rintro _ ⟨x, ⟨hxZ, _⟩, rfl⟩
          exact ⟨x.2, fun ⟨x', hx'Z, hxeq⟩ ↦ hxZ (Subtype.ext hxeq ▸ hx'Z)⟩
        have hS_sub : S \ ZV ⊆ ReachV := by
          intro v ⟨hvS, hvnotZ⟩
          have hvX : v ∈ X := hvS.1
          have hxZ : (⟨v, hvX⟩ : X) ∉ ZX := fun h ↦ hvnotZ ⟨⟨v, hvX⟩, h, rfl⟩
          exact ⟨⟨v, hvX⟩, ⟨hxZ, ⟨v, hvX⟩, hvS, hxZ, Reachable.refl _⟩, rfl⟩
        let X₀ : Set V := X \ ReachV
        let Y₀ : Set V := Y ∪ ZV ∪ ReachV
        have hun₀ : X₀ ∪ Y₀ = Set.univ := by
          ext v
          have hall : v ∈ X ∪ Y := b.union_eq ▸ Set.mem_univ v
          simp only [X₀, Y₀, Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true]
          rcases hall with hvX | hvY
          · by_cases hvR : v ∈ ReachV
            · exact Or.inr (Or.inr hvR)
            · exact Or.inl ⟨hvX, hvR⟩
          · exact Or.inr (Or.inl (Or.inl hvY))
        have hinter₀ : X₀ ∩ Y₀ = ZV := by
          ext v
          simp only [X₀, Y₀, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union]
          constructor
          · rintro ⟨⟨hvX, hvnotR⟩, (hvY | hvZ) | hvR⟩
            · by_contra hnotZ
              exact hvnotR (hS_sub ⟨⟨hvX, hvY⟩, hnotZ⟩)
            · exact hvZ
            · exact (hvnotR hvR).elim
          · intro hvZ
            exact ⟨⟨hZV_sub_X hvZ, fun hvR ↦ (hReachV_sub_X hvR).2 hvZ⟩,
              Or.inl (Or.inr hvZ)⟩
        have hdiff₀ : Y₀ \ X₀ = Rset ∪ ReachV := by
          ext v
          simp only [X₀, Y₀, Rset, Set.mem_sdiff, Set.mem_union]
          constructor
          · rintro ⟨(hvY | hvZ) | hvR, hnotX₀⟩
            · by_cases hvX : v ∈ X
              · right
                by_contra hvnotR
                exact hnotX₀ ⟨hvX, hvnotR⟩
              · exact Or.inl ⟨hvY, hvX⟩
            · exact (hnotX₀ ⟨hZV_sub_X hvZ, fun hvR ↦ (hReachV_sub_X hvR).2 hvZ⟩).elim
            · exact Or.inr hvR
          · rintro (⟨hvY, hvnotX⟩ | hvR)
            · exact ⟨Or.inl (Or.inl hvY), fun ⟨hvX, _⟩ ↦ hvnotX hvX⟩
            · exact ⟨Or.inr hvR, fun ⟨_, hnotR⟩ ↦ hnotR hvR⟩
        have hno₀ : ∀ ⦃u v : V⦄, u ∈ X₀ \ Y₀ → v ∈ Y₀ \ X₀ → ¬ G.Adj u v := by
          intro u v hu hv hadj
          rw [hdiff₀] at hv
          have huX : u ∈ X := hu.1.1
          have hu_notY : u ∉ Y := fun hvY ↦ hu.2 (Or.inl (Or.inl hvY))
          have hu_notZ : u ∉ ZV := fun hvZ ↦ hu.2 (Or.inl (Or.inr hvZ))
          have hu_notR : u ∉ ReachV := hu.1.2
          rcases hv with hvRset | hvReach
          · exact b.no_cross ⟨huX, hu_notY⟩ hvRset hadj
          · obtain ⟨x, ⟨hxZ, s₀, hsS, hsZ, hreach⟩, rfl⟩ := hvReach
            have huZX : (⟨u, huX⟩ : X) ∉ ZX := fun h ↦ hu_notZ ⟨⟨u, huX⟩, h, rfl⟩
            have hadj_ind : ((G.induce X).induce ZXᶜ).Adj ⟨x, hxZ⟩ ⟨⟨u, huX⟩, huZX⟩ :=
              hadj.symm
            exact hu_notR ⟨⟨u, huX⟩, ⟨huZX, s₀, hsS, hsZ, hreach.trans hadj_ind.reachable⟩, rfl⟩
        have hcov₀ : IsBrambleCover ℬ Y₀ := fun B hB ↦ by
          obtain ⟨y, hyY, hyB⟩ := b.cover B hB
          exact ⟨y, Or.inl (Or.inl hyY), hyB⟩
        have hsep₀_lt : (X₀ ∩ Y₀).ncard + 7 * a < brambleOrder ℬ := by
          rw [hinter₀]
          omega
        obtain ⟨X₇, Y₇, hun₇, hno₇, hcov₇, hsep₇, hbal₇⟩ :=
          iterate_shrink_interior hℬ ha_pos hbal 7 hun₀ hno₀ hcov₀ hsep₀_lt
        rw [hinter₀] at hsep₇
        let b₇ : BrambleSep G ℬ (14 * a) := ⟨X₇, Y₇, hun₇, hno₇, hcov₇, by omega⟩
        have hR₀_le : (Y₀ \ X₀).ncard ≤ Rmin + N - 1 := by
          rw [hdiff₀]
          have hu := Set.ncard_union_le Rset ReachV
          rw [hR_eq] at hu
          omega
        have hpow_lt : 2 ^ 7 * (Y₀ \ X₀).ncard < 3 ^ 7 * Rmin := by
          have h128 : (2 ^ 7 : ℕ) = 128 := by norm_num
          have h2187 : (3 ^ 7 : ℕ) = 2187 := by norm_num
          rw [h128, h2187]
          have hRN : (Y₀ \ X₀).ncard ≤ 3 * Rmin + 6 * a * w := by
            dsimp only [N] at hR₀_le
            omega
          have h_aw : (a + 1) * w ≤ 2 * Rmin + a + 1 := by
            have h1 : (a + 1) * (w - 1 + 1) = (a + 1) * (w - 1) + (a + 1) := by ring
            rw [Nat.sub_add_cancel hw_pos] at h1
            omega
          have haR : 3 * (a * a) + a ≤ a * Rmin := by
            have hm := Nat.mul_le_mul_left a (show 3 * a + 1 ≤ Rmin by omega)
            have hr : a * (3 * a + 1) = 3 * (a * a) + a := by ring
            rwa [hr] at hm
          refine Nat.lt_of_mul_lt_mul_left (a := a + 1) ?_
          calc (a + 1) * (128 * (Y₀ \ X₀).ncard)
              = 128 * ((a + 1) * (Y₀ \ X₀).ncard) := by ring
            _ ≤ 128 * ((a + 1) * (3 * Rmin + 6 * a * w)) :=
                Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left (a + 1) hRN)
            _ = 384 * ((a + 1) * Rmin) + 768 * (a * ((a + 1) * w)) := by ring
            _ ≤ 384 * ((a + 1) * Rmin) + 768 * (a * (2 * Rmin + a + 1)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left 768 (Nat.mul_le_mul_left a h_aw)) _
            _ = 1920 * (a * Rmin) + 384 * Rmin + 768 * (a * a) + 768 * a := by ring
            _ < 2187 * (a * Rmin) + 2187 * Rmin := by omega
            _ = (a + 1) * (2187 * Rmin) := by ring
        have hR₇_lt : (b₇.Y \ b₇.X).ncard < Rmin := by
          dsimp only [b₇]
          have h128 : (2 ^ 7 : ℕ) = 128 := by norm_num
          have h2187 : (3 ^ 7 : ℕ) = 2187 := by norm_num
          rw [h128, h2187] at hbal₇ hpow_lt
          omega
        exact hR₇_lt.not_ge (Nat.sInf_le (s := {R : ℕ | P_R R}) ⟨b₇, rfl⟩)

/-- **Lemma 2.1 (`main.tex:193–195`, Dvořák–Norin [DN19])**: If every subgraph of a finite simple
graph `G` has a `(2/3)`-balanced vertex separation of order at most `a`, then `G` has treewidth at
most `15 * a`. -/
theorem lemma_2_1_dvorak_norin [Finite V] (G : SimpleGraph V) (a : ℕ)
    (hbal : ∀ (U : Set V) (H : SimpleGraph U), H ≤ G.induce U → HasBalancedVertexSeparation H a) :
    graphTreewidth G ≤ 15 * a :=
  lemma_2_1_dvorak_norin_of_induce G a fun U _ ↦ hbal U (G.induce U) le_rfl

/-- **Lemma 2.2 (`\label{lemma: dvorak-norin rankwidth treewidth}`, `main.tex:197–198`)**:
There exists a positive-valued function `f : ℕ → ℕ → ℕ` (`f(k, t) = 3 * max t 1 * 2 ^ k`) such
that whenever `graphRankwidth G ≤ k` and `G` contains no `K_{t,t}` subgraph,
`graphTreewidth G ≤ f k t`. -/
theorem lemma_2_2_dvorak_norin_rankwidth_treewidth :
    ∃ f : ℕ → ℕ → ℕ, (∀ k t : ℕ, 0 < f k t) ∧
      ∀ {V₀ : Type u} [Finite V₀] (G : SimpleGraph V₀) (k t : ℕ),
        graphRankwidth G ≤ k →
        IsEmpty (Copy (completeBipartiteGraph (Fin t) (Fin t)) G) →
        graphTreewidth G ≤ f k t := by
  refine ⟨fun k t ↦ 3 * max t 1 * 2 ^ k, fun k t ↦ by positivity, ?_⟩
  intro V₀ _ G k t hrw hKtt
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exfalso
    let c0 : Copy (completeBipartiteGraph (Fin 0) (Fin 0)) G :=
      { toHom :=
          { toFun := fun x ↦ x.elim Fin.elim0 Fin.elim0
            map_rel' := fun {x} ↦ x.elim Fin.elim0 Fin.elim0 }
        injective' := fun x ↦ x.elim Fin.elim0 Fin.elim0 }
    exact hKtt.false c0
  · have hgw :=
      PaperLib.SimpleGraph.treewidth_le_of_rankwidth_le_of_isEmpty_copy_completeBipartiteGraph
        ht_pos hrw hKtt
    have hle : t - 1 ≤ max t 1 := by omega
    exact hgw.trans (Nat.mul_le_mul_right (2 ^ k) (Nat.mul_le_mul_left 3 hle))

/-- Any `(2/3)`-balanced vertex separation of `G` of order at most `a` yields
`minBalCutRank G ≤ a`. -/
theorem minBalCutRank_le_of_hasBalancedVertexSeparation [Finite V] (G : SimpleGraph V) {a : ℕ}
    (hsep : HasBalancedVertexSeparation G a) :
    minBalCutRank G ≤ a := by
  classical
  rcases le_or_gt (Nat.card V) 1 with hle1 | hgt1
  · have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hle1
    have hrw0 : G.rankwidth = 0 :=
      Nat.le_zero.mp (SimpleGraph.rankwidth_le_iff.mpr (Or.inl hsub))
    exact (PaperLib.SimpleGraph.minBalancedCutRank_le_rankwidth G).trans (by omega)
  · obtain ⟨V₁, S, V₂, htr, hV₁, hV₂⟩ := hsep
    rw [isSeparationTriple_iff_of_finite] at htr
    obtain ⟨hS_le, hd1S, hd12, hdS2, huniv, hnocross⟩ := htr
    let n := Nat.card V
    have hsum : V₁.ncard + S.ncard + V₂.ncard = n := by
      have hd_left : Disjoint (V₁ ∪ S) V₂ := hd12.union_left hdS2
      rw [← Set.ncard_union_eq hd1S (Set.toFinite _) (Set.toFinite _),
        ← Set.ncard_union_eq hd_left (Set.toFinite _) (Set.toFinite _),
        huniv, Set.ncard_univ]
    let target : ℕ := max V₁.ncard ((n + 2) / 3)
    let d : ℕ := target - V₁.ncard
    let hSfin := Set.toFinite S
    have hd_le : d ≤ hSfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, hSfin.coe_toFinset]
      dsimp only [d, target]
      omega
    obtain ⟨S₁fin, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hd_le
    let S₁ : Set V := (S₁fin : Set V)
    have hS₁_sub_S : S₁ ⊆ S := fun v hv ↦ hSfin.mem_toFinset.mp (hS₁_sub hv)
    have hS₁_ncard : S₁.ncard = d := by
      rw [Set.ncard_coe_finset, hS₁_card]
    let X : Set V := V₁ ∪ S₁
    let Y : Set V := V₂ ∪ (S \ S₁)
    have hdisj_XY : Disjoint X Y := by
      refine (hd12.union_right (hd1S.mono_right Set.sdiff_subset)).union_left ?_
      exact (hdS2.mono_left hS₁_sub_S).union_right disjoint_sdiff_self_right
    have huniv_XY : X ∪ Y = Set.univ := by
      rw [← huniv]
      ext v
      simp only [X, Y, Set.mem_union, Set.mem_sdiff]
      by_cases hv : v ∈ S₁
      · constructor
        · rintro ((h1 | _) | (h2 | _))
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (hS₁_sub_S hv))
          · exact Or.inr h2
          · exact Or.inl (Or.inr (hS₁_sub_S hv))
        · intro _
          exact Or.inl (Or.inr hv)
      · tauto
    have hX_ncard : X.ncard = target := by
      rw [Set.ncard_union_eq (hd1S.mono_right hS₁_sub_S) (Set.toFinite _) (Set.toFinite _),
        hS₁_ncard]
      dsimp only [d, target]
      have := le_max_left V₁.ncard ((n + 2) / 3)
      omega
    have hY_ncard : Y.ncard = n - target := by
      have hXY_sum : X.ncard + Y.ncard = n := by
        rw [← Set.ncard_union_eq hdisj_XY (Set.toFinite _) (Set.toFinite _), huniv_XY,
          Set.ncard_univ]
      omega
    have hbal_XY : IsBalancedPartition X Y := by
      refine ⟨hdisj_XY, huniv_XY, ?_, ?_⟩
      · rw [hX_ncard]
        dsimp only [target, n] at *
        omega
      · rw [hY_ncard]
        dsimp only [target, n] at *
        omega
    have hrk_V₁V₂ : cutrank G V₁ V₂ = 0 := by
      let _ : Fintype V₂ := Fintype.ofFinite V₂
      change PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) G V₁ V₂ = 0
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank]
      have hzero : PaperLib.SimpleGraph.cutMatrixPair (ZMod 2) G V₁ V₂ = 0 := by
        classical
        ext u v
        simp [hnocross u.2 v.2]
      rw [hzero, Matrix.rank_zero]
    have hrk_S₁ : cutrank G S₁ Y ≤ S₁.ncard := by
      let _ : Fintype S₁ := Fintype.ofFinite S₁
      let _ : Fintype Y := Fintype.ofFinite Y
      change PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) G S₁ Y ≤ S₁.ncard
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank, ← S₁.fintypeCard_eq_ncard]
      exact Matrix.rank_le_card_height _
    have hrk_S₂ : cutrank G V₁ (S \ S₁) ≤ (S \ S₁).ncard := by
      let _ : Fintype (S \ S₁ : Set V) := Fintype.ofFinite _
      change PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) G V₁ (S \ S₁) ≤ (S \ S₁).ncard
      rw [PaperLib.SimpleGraph.cutRankPairOver_eq_rank, ← (S \ S₁).fintypeCard_eq_ncard]
      exact Matrix.rank_le_card_width _
    have hrk_XY : cutrank G X Y ≤ a := by
      have h1 := PaperLib.SimpleGraph.cutRankPair_union_left_le G V₁ S₁ Y
      have h2 := PaperLib.SimpleGraph.cutRankPair_union_right_le G V₁ V₂ (S \ S₁)
      have hS_split : S₁.ncard + (S \ S₁).ncard = S.ncard := by
        rw [← Set.ncard_union_eq disjoint_sdiff_self_right (Set.toFinite _) (Set.toFinite _),
          Set.union_sdiff_cancel hS₁_sub_S]
      change cutrank G X Y ≤ cutrank G V₁ Y + cutrank G S₁ Y at h1
      change cutrank G V₁ Y ≤ cutrank G V₁ V₂ + cutrank G V₁ (S \ S₁) at h2
      omega
    exact (PaperLib.SimpleGraph.minBalancedCutRank_le_of_isBalancedBipartition G hbal_XY).trans
      hrk_XY

/-- **Corollary 2.3 (`main.tex:203–204`)**: There exists a function `g : ℕ → ℕ` (`g(a) = a`)
such that if every subgraph of `G` has a `(2/3)`-balanced vertex separation of order at most `a`,
then `minBalCutRank G ≤ g a`. -/
theorem corollary_2_3_balanced_separation_minBalCutRank :
    ∃ g : ℕ → ℕ,
      ∀ {V₀ : Type u} [Finite V₀] (G : SimpleGraph V₀) (a : ℕ),
        (∀ (U : Set V₀) (H : SimpleGraph U), H ≤ G.induce U →
          HasBalancedVertexSeparation H a) →
        minBalCutRank G ≤ g a := by
  refine ⟨id, fun {V₀} _ G a hall ↦ ?_⟩
  have h_univ := hall Set.univ (G.induce Set.univ) le_rfl
  obtain ⟨V₁, S, V₂, htr, h1, h2⟩ := h_univ
  obtain ⟨hMV_le, hd1S_V, hd12_V, hdS2_V, huniv_V, hnocross⟩ := lift_separation_triple htr
  let V₁' : Set V₀ := Subtype.val '' V₁
  let S' : Set V₀ := Subtype.val '' S
  let V₂' : Set V₀ := Subtype.val '' V₂
  have hsep_G : HasBalancedVertexSeparation G a := by
    refine ⟨V₁', S', V₂', isSeparationTriple_iff_of_finite.mpr ⟨hMV_le, hd1S_V, hd12_V, hdS2_V,
      huniv_V, ?_⟩, ?_, ?_⟩
    · intro u v hu hv hadj
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact hnocross hx hy hadj
    · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      simpa [Nat.card_coe_set_eq] using h1
    · rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      simpa [Nat.card_coe_set_eq] using h2
  exact minBalCutRank_le_of_hasBalancedVertexSeparation G hsep_G

/-- Non-degenerate joint non-vacuity witness on `pathGraph 3` (`3` vertices, `2` edges, `a = 1`,
`k = 1`, `t = 2`) for Lemma 2.1, Lemma 2.2, and Corollary 2.3. -/
theorem exists_nontrivial_section2_treewidth_witness :
    let G := pathGraph 3
    (∀ (U : Set (Fin 3)) (H : SimpleGraph U), H ≤ G.induce U →
      HasBalancedVertexSeparation H 1) ∧
    graphRankwidth G = 1 ∧
    IsEmpty (Copy (completeBipartiteGraph (Fin 2) (Fin 2)) G) ∧
    1 ≤ minBalCutRank G ∧
    minBalCutRank G ≤ 1 ∧
    graphTreewidth G ≤ 15 := by
  let G := pathGraph 3
  have hall : ∀ (U : Set (Fin 3)) (H : SimpleGraph U), H ≤ G.induce U →
      HasBalancedVertexSeparation H 1 := by
    intro U H hle
    have hU_le : U.ncard ≤ 3 := (Set.ncard_le_card U).trans (by simp)
    rcases (show U.ncard = 0 ∨ U.ncard = 1 ∨ U.ncard = 2 ∨ U.ncard = 3 by omega) with
      h0 | h1 | h2 | h3
    · have hemp : U = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp h0
      subst hemp
      refine ⟨∅, ∅, ∅, isSeparationTriple_iff_of_finite.mpr
        ⟨by simp, Set.disjoint_empty _, Set.disjoint_empty _, Set.disjoint_empty _,
          by ext x; exact x.2.elim, fun _ _ hu _ ↦ hu.elim⟩, by simp, by simp⟩
    · refine ⟨∅, Set.univ, ∅, isSeparationTriple_iff_of_finite.mpr
        ⟨by rw [Set.ncard_univ, Nat.card_coe_set_eq, h1], Set.empty_disjoint _,
          Set.disjoint_empty _, Set.disjoint_empty _, by simp, fun _ _ hu _ ↦ hu.elim⟩,
        by simp, by simp⟩
    · obtain ⟨u, v, huv, hU_eq⟩ := Set.ncard_eq_two.mp h2
      let u' : U := ⟨u, hU_eq ▸ Set.mem_insert u {v}⟩
      let v' : U := ⟨v, hU_eq ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)⟩
      have hne' : u' ≠ v' := Subtype.coe_ne_coe.mp huv
      have hun_uv : ({u'} : Set U) ∪ {v'} ∪ ∅ = Set.univ := by
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false,
          Set.mem_univ, iff_true]
        have hx : x.1 ∈ ({u, v} : Set (Fin 3)) := hU_eq ▸ x.2
        rcases hx with hx_u | hx_v
        · exact Or.inl (Subtype.ext hx_u)
        · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hx_v))
      refine ⟨{u'}, {v'}, ∅, isSeparationTriple_iff_of_finite.mpr
        ⟨by simp, Set.disjoint_singleton.mpr hne', Set.disjoint_empty _, Set.disjoint_empty _,
          hun_uv, fun _ _ _ hv ↦ hv.elim⟩, ?_, by simp⟩
      rw [Set.ncard_singleton, Nat.card_coe_set_eq, h2]
      omega
    · have hU_univ : U = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ U) (by simp [h3])
      let u0 : U := ⟨0, hU_univ ▸ trivial⟩
      let u1 : U := ⟨1, hU_univ ▸ trivial⟩
      let u2 : U := ⟨2, hU_univ ▸ trivial⟩
      refine ⟨{u0}, {u1}, {u2}, isSeparationTriple_iff_of_finite.mpr
        ⟨by simp, Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mp (by decide : (0 : Fin 3) ≠ 1)),
          Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mp (by decide : (0 : Fin 3) ≠ 2)),
          Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mp (by decide : (1 : Fin 3) ≠ 2)),
          ?_, ?_⟩, ?_, ?_⟩
      · ext ⟨x, _⟩
        fin_cases x
        · exact iff_of_true (Or.inl (Or.inl rfl)) trivial
        · exact iff_of_true (Or.inl (Or.inr rfl)) trivial
        · exact iff_of_true (Or.inr rfl) trivial
      · intro u v hu hv hadj
        rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at hadj
        have hadjG : G.Adj 0 2 := hle hadj
        revert hadjG; decide
      · rw [Set.ncard_singleton, Nat.card_coe_set_eq, h3]; omega
      · rw [Set.ncard_singleton, Nat.card_coe_set_eq, h3]; omega
  have hrw1 : graphRankwidth G = 1 := by
    apply le_antisymm
    · change G.rankwidth ≤ 1
      rw [SimpleGraph.rankwidth_le_iff]
      refine SimpleGraph.HasRankwidthLe.of_forall_cutRank_le fun S ↦ ?_
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_fin] at hsum
      have hmin : min S.ncard Sᶜ.ncard ≤ 1 := by omega
      exact (G.cutRank_le_min_ncard S).trans hmin
    · by_contra h0
      change ¬ 1 ≤ G.rankwidth at h0
      have hr0 : G.rankwidth = 0 := by omega
      have hbot := SimpleGraph.rankwidth_eq_zero_iff.mp hr0
      have hadj01 : G.Adj 0 1 := by decide
      rw [hbot] at hadj01
      exact hadj01
  have hK22 : IsEmpty (Copy (completeBipartiteGraph (Fin 2) (Fin 2)) G) := by
    refine ⟨fun c ↦ ?_⟩
    have hcard_le := Fintype.card_le_of_injective c c.injective
    have hc4 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
    have hc3 : Fintype.card (Fin 3) = 3 := by decide
    omega
  have hmbc_ge1 : 1 ≤ minBalCutRank G := by
    obtain ⟨X, Y, hbal, heq⟩ :=
      PaperLib.SimpleGraph.exists_isBalancedBipartition_cutRankPair_eq G
        (by rw [Nat.card_fin]; omega)
    change 1 ≤ PaperLib.SimpleGraph.minBalancedCutRank G
    rw [← heq,
      PaperLib.SimpleGraph.cutRankPair_eq_cutRank_of_isCompl G hbal.1 hbal.2.1]
    by_contra h0
    have hr0 : G.cutRank X = 0 := by omega
    obtain ⟨hX_lo, hX_hi, _, _⟩ :=
      (PaperLib.SimpleGraph.isBalancedBipartition_iff_lower_and_upper.mp hbal).2.2
    rw [Nat.card_fin] at hX_lo hX_hi
    have hconn := connected_pathGraph_add_one 2
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : X.ncard ≠ 0)
    obtain ⟨y, hy⟩ : Xᶜ.Nonempty := by
      have hs := Set.ncard_add_ncard_compl X
      rw [Nat.card_fin] at hs
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨p⟩ := hconn.preconnected x y
    have hwalk : ∀ {a b : Fin 3}, G.Walk a b → a ∈ X → b ∈ X := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a w b haw q ih =>
        intro ha
        refine ih ?_
        by_contra hw
        exact SimpleGraph.cutRank_eq_zero_iff.mp hr0 a ha w hw haw
    exact hy (hwalk p hx)
  have hmbc_le1 : minBalCutRank G ≤ 1 := by
    refine minBalCutRank_le_of_hasBalancedVertexSeparation G
      ⟨{0}, {1}, {2}, isSeparationTriple_iff_of_finite.mpr
        ⟨by simp, Set.disjoint_singleton.mpr (by decide),
          Set.disjoint_singleton.mpr (by decide),
          Set.disjoint_singleton.mpr (by decide), ?_, ?_⟩, by simp, by simp⟩
    · ext x; fin_cases x <;> simp
    · intro u v hu hv hadj
      rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv] at hadj
      revert hadj; decide
  exact ⟨hall, hrw1, hK22, hmbc_ge1, hmbc_le1, lemma_2_1_dvorak_norin G 1 hall⟩

end BalancedVertexSeparations

end Papers.arxiv_2511_13528
