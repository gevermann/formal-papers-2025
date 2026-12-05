module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richter Jordaan, "Ideally connected
   cographs and chordal graphs", arXiv:2509.14393, https://arxiv.org/abs/2509.14393, DOI:
   https://doi.org/10.1016/j.disc.2025.114819. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14393.Cographs
public import Papers.arxiv_2509_14393.KappaCliqueCuts

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Ideally Connected Chordal Graphs and Threshold Equivalence

This module formalizes Section 4 (`chordal.tex`) and Theorem 1.2 (`intro.tex`) of Richter
Jordaan, *Ideally connected cographs and
chordal graphs* (`arXiv:2509.14393`), proved under standard Lean axioms on canonical
`SimpleGraph` carriers:

1. **Dirac's theorem (`chordal.tex` Theorem 4.1), discrepancy witness, and
   sharp characterization**: `IsMinCardVertexCut`,
   `IsChordal.isKappaCliqueCut_of_isMinCardVertexCut`, `IsChordal.exists_isKappaCliqueCut`,
   `IsChordal.isChordal_sSubgraph`, `diracConverseCounterexampleGraph` (`Fin 5`), and
   `isChordal_iff_forall_induce_minCardVertexCut_isKappaCliqueCut`.
2. **Principal $S$-subgraph decomposition (`chordal.tex` Lemma 4.1),
   converse counterexample, and sharp repair**: `IsSimplicialSingletonComponent`,
   `IsChordal.exists_principal_component_of_isKappaCliqueCut`,
   `chordalLemmaConverseCounterexample` (`pathGraph 4`), and
   `isIdeallyConnected_iff_exists_principal_component_of_isChordal`.
3. **Threshold characterization (`intro.tex` Theorem 1.2)**:
   `isIdeallyConnected_iff_isThresholdGraph_of_isChordal`.
4. **Neighborhood domination and length-$\le 2$ path realization (`chordal.tex` closing
   properties)**: `neighborSet_subset_insert_of_ncard_lt`,
   `neighborSet_eq_or_insert_eq_of_ncard_eq`, and
   `exists_paths_length_le_two_of_isChordal_isIdeallyConnected`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2509_14393

/-! ### 1. Dirac's theorem, converse counterexample, and sharp repair -/

/-- A subset `S ⊆ V` is a minimum-cardinality vertex cutset of `G` if `G` is connected and
non-complete, `G - S` is not preconnected (has at least two vertices in distinct components), and
`(S.ncard : ℕ∞) = G.vertexConnectivity`. -/
def IsMinCardVertexCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.Connected ∧ G ≠ ⊤ ∧ ¬ (G.induce Sᶜ).Preconnected ∧ (S.ncard : ℕ∞) = G.vertexConnectivity

/-- Definitional expansion of `IsMinCardVertexCut`. -/
theorem isMinCardVertexCut_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsMinCardVertexCut G S =
      (G.Connected ∧ G ≠ ⊤ ∧ ¬ (G.induce Sᶜ).Preconnected ∧
        (S.ncard : ℕ∞) = G.vertexConnectivity) := by rfl

/-- Logical characterization of `IsMinCardVertexCut`. -/
@[simp, grind =]
theorem isMinCardVertexCut_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsMinCardVertexCut G S ↔
      G.Connected ∧ G ≠ ⊤ ∧ ¬ (G.induce Sᶜ).Preconnected ∧
        (S.ncard : ℕ∞) = G.vertexConnectivity := by rfl

/-- A subset `S` is a `κ`-clique cut of `G` if and only if it is a minimum-cardinality vertex
cutset that forms a clique in `G`. -/
theorem isKappaCliqueCut_iff_isMinCardVertexCut_and_isClique {V : Type*} {G : SimpleGraph V}
    {S : Set V} :
    IsKappaCliqueCut G S ↔ IsMinCardVertexCut G S ∧ G.IsClique S := by
  rw [isKappaCliqueCut_iff, isCliqueCut_iff, isMinCardVertexCut_iff]; tauto

private theorem not_reachable_induce_of_forall_not_adj {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u v : ↑Sᶜ} (hne : u ≠ v) (hno : ∀ w : ↑Sᶜ, ¬ G.Adj u.1 w.1) :
    ¬ (G.induce Sᶜ).Reachable u v := fun ⟨p⟩ ↦ by
  cases p with | nil => exact hne rfl | @cons _ w _ h _ => exact hno w (induce_adj.mp h)

private theorem vertexConnectivity_eq_of_isVertexConnected_not_reachable {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.IsVertexConnected k) {S : Set V} (hSk : S.ncard = k)
    {a b : ↑Sᶜ} (hnr : ¬ (G.induce Sᶜ).Reachable a b) : G.vertexConnectivity = k := by
  have _ := hk.nonempty
  refine le_antisymm ?_ ((isVertexConnected_iff_le_vertexConnectivity k).mp hk)
  by_contra! hgt
  have hk1 := (isVertexConnected_iff_le_vertexConnectivity (k + 1)).mpr
    (Order.add_one_le_of_lt hgt)
  exact hnr ((isVertexConnected_iff.mp hk1).2
    (by rw [← (Set.toFinite S).cast_ncard_eq, hSk]; exact_mod_cast Nat.lt_succ_self k) a b)

/-- Every minimum-cardinality vertex cutset in a finite chordal graph is a `κ`-clique cut. -/
theorem IsChordal.isKappaCliqueCut_of_isMinCardVertexCut {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {S : Set V} (hS : IsMinCardVertexCut G S) :
    IsKappaCliqueCut G S := by
  rcases isMinCardVertexCut_iff.mp hS with ⟨hconn, _, hnpre, hcard⟩
  have _ := hconn.nonempty
  obtain ⟨u, v, hnreach⟩ : ∃ u v : ↑Sᶜ, ¬ (G.induce Sᶜ).Reachable u v := by
    by_contra! hall; exact hnpre hall
  have hvc := (isVertexConnected_iff_le_vertexConnectivity S.ncard).mpr hcard.le
  have hmin : G.IsMinVertexSep u.1 v.1 S := by
    refine isMinVertexSep_iff.mpr
      ⟨isVertexSep_iff_not_reachable_induce_compl.mpr ⟨u.2, v.2, hnreach⟩, fun T hTS hTsep ↦ ?_⟩
    by_contra hne
    have hT_lt : T.encard < (S.ncard : ℕ∞) := by
      rw [← (Set.toFinite T).cast_ncard_eq]
      exact_mod_cast Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩) (Set.toFinite S)
    rcases isVertexSep_iff_not_reachable_induce_compl.mp hTsep with ⟨huT, hvT, hnreachT⟩
    exact hnreachT ((isVertexConnected_iff.mp hvc).2 hT_lt ⟨u.1, huT⟩ ⟨v.1, hvT⟩)
  exact isKappaCliqueCut_iff_isMinCardVertexCut_and_isClique.mpr
    ⟨hS, hG.isClique_of_isMinVertexSep hmin⟩

/-- Every finite connected non-complete chordal graph admits a `κ`-clique cut. -/
theorem IsChordal.exists_isKappaCliqueCut {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hconn : G.Connected) (hne : G ≠ ⊤) :
    ∃ S : Set V, IsKappaCliqueCut G S := by
  have _ := hconn.nonempty
  obtain ⟨u, v, huv_ne, huv_nadj⟩ := ne_top_iff_exists_not_adj.mp hne
  have hnpre_uv : ¬ (G.induce ({u, v}ᶜ : Set V)ᶜ).Preconnected := fun hpre ↦ by
    rcases isVertexSep_iff_not_reachable_induce_compl.mp
      (G.isVertexSep_compl_pair huv_ne huv_nadj) with ⟨hu, hv, hnreach⟩
    exact hnreach (hpre ⟨u, hu⟩ ⟨v, hv⟩)
  set k := G.vertexConnectivity.toNat
  have hk_eq : (k : ℕ∞) = G.vertexConnectivity := ENat.natCast_toNat G.vertexConnectivity_ne_top
  have hvc_k := (isVertexConnected_iff_le_vertexConnectivity k).mpr hk_eq.le
  have hk_le_compl : k ≤ ({u, v}ᶜ : Set V).ncard := by
    by_contra! hlt
    exact hnpre_uv ((isVertexConnected_iff.mp hvc_k).2
      (by rw [← (Set.toFinite ({u, v}ᶜ : Set V)).cast_ncard_eq]; exact_mod_cast hlt))
  have hadd_uv := Set.ncard_add_ncard_compl ({u, v} : Set V)
  rw [Set.ncard_pair huv_ne] at hadd_uv
  have hnot_succ : ¬ G.IsVertexConnected (k + 1) := fun hsucc ↦ by
    have hle := (isVertexConnected_iff_le_vertexConnectivity (k + 1)).mp hsucc
    rw [← hk_eq] at hle; exact absurd (by exact_mod_cast hle : k + 1 ≤ k) (by omega)
  rw [isVertexConnected_iff] at hnot_succ; push Not at hnot_succ
  obtain ⟨S, hS_lt, hnpre_S⟩ := hnot_succ
    (by rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : k + 2 ≤ Nat.card V))
  have hS_eq : S.ncard = k := by
    rw [← (Set.toFinite S).cast_ncard_eq] at hS_lt
    have hlt' : S.ncard < k + 1 := by exact_mod_cast hS_lt
    have hk_le : k ≤ S.ncard := by
      by_contra! hlt
      exact hnpre_S ((isVertexConnected_iff.mp hvc_k).2
        (by rw [← (Set.toFinite S).cast_ncard_eq]; exact_mod_cast hlt))
    omega
  exact ⟨S, IsChordal.isKappaCliqueCut_of_isMinCardVertexCut hG (isMinCardVertexCut_iff.mpr
    ⟨hconn, hne, hnpre_S, by rw [← hk_eq, hS_eq]⟩)⟩

/-- Every `S`-subgraph of a chordal graph `G` is chordal. -/
theorem IsChordal.isChordal_sSubgraph {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal)
    (S : Set V) (C : (G.induce Sᶜ).ConnectedComponent) :
    (sSubgraph G S C).IsChordal :=
  hG.induce (sSubgraphSet S C)

/-- Five-vertex graph consisting of a `4`-cycle `0 - 1 - 2 - 3 - 0` plus a pendant leaf `4`
adjacent only to `0`. Every minimum vertex cutset (namely `{0}`) is a `κ`-clique cut, yet the
graph is not chordal. -/
def diracConverseCounterexampleGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 2 ∧ (v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2)) ∨ (u = 4 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelDiracConverseCounterexampleGraph :
    DecidableRel diracConverseCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
     (u = 2 ∧ (v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2)) ∨ (u = 4 ∧ v = 0)))

/-- Explicit adjacency characterization of `diracConverseCounterexampleGraph`. -/
theorem diracConverseCounterexampleGraph_adj {u v : Fin 5} :
    diracConverseCounterexampleGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨
      (u = 2 ∧ (v = 1 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 2)) ∨ (u = 4 ∧ v = 0) :=
  Iff.rfl

/-- Counterexample to the global minimum-cutset converse of Dirac's theorem:
`diracConverseCounterexampleGraph` is connected and non-complete, `{0}` is its unique minimum
vertex cutset (hence every minimum vertex cutset is a `κ`-clique cut), yet it contains an induced
`4`-cycle and is not chordal. -/
theorem diracConverseCounterexampleGraph_refutes_dirac_converse :
    diracConverseCounterexampleGraph.Connected ∧
      diracConverseCounterexampleGraph ≠ ⊤ ∧
      IsMinCardVertexCut diracConverseCounterexampleGraph ({0} : Set (Fin 5)) ∧
      (∀ S : Set (Fin 5), IsMinCardVertexCut diracConverseCounterexampleGraph S →
        IsKappaCliqueCut diracConverseCounterexampleGraph S) ∧
      ¬ diracConverseCounterexampleGraph.IsChordal := by
  set G := diracConverseCounterexampleGraph
  have hreach0 : ∀ x : Fin 5, G.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.rfl
    · exact ⟨Walk.cons (by decide) .nil⟩
    · exact ⟨Walk.cons (G := G) (v := 1) (by decide) (Walk.cons (by decide) .nil)⟩
    · exact ⟨Walk.cons (by decide) .nil⟩
    · exact ⟨Walk.cons (by decide) .nil⟩
  have hconn : G.Connected := ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩
  have hne_top : G ≠ ⊤ := fun h ↦
    absurd (h ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 2)) (by decide)
  have hnreach : ¬ (G.induce ({0} : Set (Fin 5))ᶜ).Reachable ⟨4, by decide⟩ ⟨1, by decide⟩ :=
    not_reachable_induce_of_forall_not_adj (by decide) fun w hadj ↦ by
      have hw0 := w.2; fin_cases w <;> simp_all [G, diracConverseCounterexampleGraph_adj]
  have hvc := vertexConnectivity_eq_of_isVertexConnected_not_reachable
    (isVertexConnected_one.mpr ⟨hconn, inferInstance⟩) (Set.ncard_singleton 0) hnreach
  refine ⟨hconn, hne_top,
    isMinCardVertexCut_iff.mpr ⟨hconn, hne_top, fun hpre ↦ hnreach (hpre _ _),
      by simp [hvc]⟩, fun S hS ↦ ?_, fun hchord ↦ ?_⟩
  · have heq : (S.ncard : ℕ∞) = 1 := (isMinCardVertexCut_iff.mp hS).2.2.2.trans hvc
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp (by exact_mod_cast heq : S.ncard = 1)
    exact isKappaCliqueCut_iff_isMinCardVertexCut_and_isClique.mpr ⟨hS, isClique_singleton v⟩
  · exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hchord 4 (by norm_num)).false
      { toFun := fun i ↦ ⟨i.1, by omega⟩
        inj' := fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)
        map_rel_iff' := @fun i j ↦ by fin_cases i <;> fin_cases j <;> decide }

private def isoInduceCompl {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (S : Set V₁) : H₁.induce Sᶜ ≃g H₂.induce (e '' S)ᶜ where
  toFun x := ⟨e x.1, fun ⟨_, hy, hyx⟩ ↦ x.2 (e.injective hyx ▸ hy)⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 ⟨e.symm y.1, h, e.apply_symm_apply y.1⟩⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := @fun _ _ ↦ e.map_rel_iff

private theorem iso_isKappaCliqueCut_and_min_iff {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) {S : Set V₁} :
    (IsMinCardVertexCut H₁ S ↔ IsMinCardVertexCut H₂ (e '' S)) ∧
      (IsKappaCliqueCut H₁ S ↔ IsKappaCliqueCut H₂ (e '' S)) := by
  have htop : H₁ ≠ ⊤ ↔ H₂ ≠ ⊤ := by
    simp only [ne_top_iff_exists_not_adj]
    exact ⟨fun ⟨u, v, hne, h⟩ ↦ ⟨e u, e v, e.injective.ne hne, fun ha ↦ h (e.map_adj_iff.mp ha)⟩,
      fun ⟨u, v, hne, h⟩ ↦ ⟨e.symm u, e.symm v, e.symm.injective.ne hne,
        fun ha ↦ h (e.symm.map_adj_iff.mp ha)⟩⟩
  have hpre : (H₁.induce Sᶜ).Preconnected ↔ (H₂.induce (e '' S)ᶜ).Preconnected := by
    let e' := isoInduceCompl e S
    exact ⟨fun h x y ↦ by
        obtain ⟨p⟩ := h (e'.symm x) (e'.symm y)
        exact ⟨(p.map e'.toHom).copy (e'.apply_symm_apply x) (e'.apply_symm_apply y)⟩,
      fun h x y ↦ by
        obtain ⟨p⟩ := h (e' x) (e' y)
        exact ⟨(p.map e'.symm.toHom).copy (e'.symm_apply_apply x) (e'.symm_apply_apply y)⟩⟩
  have hmin : IsMinCardVertexCut H₁ S ↔ IsMinCardVertexCut H₂ (e '' S) := by
    rw [isMinCardVertexCut_iff, isMinCardVertexCut_iff, e.connected_iff, htop,
      hpre, Set.ncard_image_of_injective _ e.injective, e.vertexConnectivity_eq]
  have hcliq : H₁.IsClique S ↔ H₂.IsClique (e '' S) :=
    ⟨fun h _ ⟨x, hx, hxa⟩ _ ⟨y, hy, hyb⟩ hne ↦ hxa ▸ hyb ▸
        e.map_adj_iff.mpr (h hx hy (e.injective.ne_iff.mp (hxa.symm ▸ hyb.symm ▸ hne))),
      fun h x hx y hy hne ↦ e.map_adj_iff.mp (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (e.injective.ne hne))⟩
  rw [isKappaCliqueCut_iff_isMinCardVertexCut_and_isClique,
    isKappaCliqueCut_iff_isMinCardVertexCut_and_isClique, hmin, hcliq]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem cycleGraph_isVertexConnected_two {m : ℕ} (hm : 4 ≤ m) :
    (cycleGraph m).IsVertexConnected 2 := by
  have _ : NeZero m := ⟨by omega⟩
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
             exact_mod_cast (by omega : 3 ≤ m), fun T hT ↦ ?_⟩
  have hT_le : T.ncard ≤ 1 := by
    rw [← (Set.toFinite T).cast_ncard_eq] at hT
    exact Nat.le_of_lt_succ (by exact_mod_cast hT : T.ncard < 2)
  have hconn : (cycleGraph m).Connected :=
    (by omega : m = m - 1 + 1) ▸ connected_cycleGraph_add_one
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_le with h0 | h1
  · rw [Set.ncard_eq_zero (Set.toFinite T)] at h0; subst h0
    exact fun a b ↦ let ⟨p⟩ := hconn.preconnected a.1 b.1
      reachable_induce_iff.mpr ⟨p, fun _ _ ↦ Set.notMem_empty _⟩
  · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
    have hne : ∀ k (hk0 : 0 < k) (hkm : k < m), v + ⟨k, hkm⟩ ≠ v := fun k hk0 hkm h ↦ by
      have hv := congrArg Fin.val (add_left_cancel (h.trans (add_zero v).symm))
      change k = 0 at hv; omega
    have hstep : ∀ k (hk0 : 0 < k) (hkm : k < m),
        ((cycleGraph m).induce ({v} : Set (Fin m))ᶜ).Reachable
          ⟨v + ⟨1, by omega⟩, hne 1 Nat.zero_lt_one (by omega)⟩
          ⟨v + ⟨k, hkm⟩, hne k hk0 hkm⟩ := by
      intro k hk0; induction k, Nat.succ_le_of_lt hk0 using Nat.le_induction with
      | base => exact fun _ ↦ Reachable.rfl
      | succ k hk ih =>
        intro hkm
        have heq : v + ⟨k + 1, hkm⟩ = v + ⟨k, by omega⟩ + 1 := by
          rw [add_assoc]; congr 1
          exact Fin.ext (by
            change k + 1 = (k + (1 : Fin m).1) % m
            rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hkm])
        have hadj : (cycleGraph m).Adj (v + ⟨k, by omega⟩) (v + ⟨k + 1, hkm⟩) :=
          heq ▸ TauCeti.cycleGraph_adj_add_one (by omega) (v + ⟨k, by omega⟩)
        exact (ih hk (by omega)).trans ⟨Walk.cons (induce_adj.mpr hadj) .nil⟩
    have hreach_all : ∀ x : ↑({v} : Set (Fin m))ᶜ,
        ((cycleGraph m).induce ({v} : Set (Fin m))ᶜ).Reachable
          ⟨v + ⟨1, by omega⟩, hne 1 Nat.zero_lt_one (by omega)⟩ x := fun x ↦ by
      have hpos : 0 < (x.1 - v).val := Nat.pos_of_ne_zero fun h0 ↦
        x.2 (sub_eq_zero.mp (Fin.ext (h0.trans (Fin.val_zero m).symm)))
      have hxeq : (⟨v + ⟨(x.1 - v).val, (x.1 - v).isLt⟩, hne _ hpos (x.1 - v).isLt⟩ :
          ↑({v} : Set (Fin m))ᶜ) = x := Subtype.ext (add_sub_cancel v x.1)
      exact hxeq ▸ hstep (x.1 - v).val hpos (x.1 - v).isLt
    exact fun x y ↦ (hreach_all x).symm.trans (hreach_all y)

private theorem cycleGraph_not_clique_isMinCardVertexCut {m : ℕ} (hm : 4 ≤ m) :
    ∃ S : Set (Fin m), IsMinCardVertexCut (cycleGraph m) S ∧ ¬ (cycleGraph m).IsClique S := by
  have _ : NeZero m := ⟨by omega⟩
  have hconn : (cycleGraph m).Connected :=
    (by omega : m = m - 1 + 1) ▸ connected_cycleGraph_add_one
  have hne_top : cycleGraph m ≠ ⊤ := fun h ↦ absurd (cycleGraph_eq_top_iff.mp h) (by omega)
  let v0 : Fin m := ⟨0, by omega⟩; let v1 : Fin m := ⟨1, by omega⟩
  let v2 : Fin m := ⟨2, by omega⟩; let v3 : Fin m := ⟨3, by omega⟩
  have h01 : v0 + 1 = v1 := Fin.ext (by
    change (0 + (1 : Fin m).1) % m = 1
    rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)])
  have h12 : v1 + 1 = v2 := Fin.ext (by
    change (1 + (1 : Fin m).1) % m = 2
    rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)])
  have h02 : v0 ≠ v2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
  let S : Set (Fin m) := {v0, v2}
  have h10 : v1 ∉ S := fun h ↦ by
    rcases h with h | h <;> have := congrArg Fin.val h <;> dsimp [v0, v1, v2] at this <;> omega
  have h30 : v3 ∉ S := fun h ↦ by
    rcases h with h | h <;> have := congrArg Fin.val h <;> dsimp [v0, v2, v3] at this <;> omega
  have hnreach : ¬ ((cycleGraph m).induce Sᶜ).Reachable ⟨v1, h10⟩ ⟨v3, h30⟩ :=
    not_reachable_induce_of_forall_not_adj
      (fun h ↦ by have := congrArg (fun x : ↑Sᶜ ↦ x.1.1) h; dsimp [v1, v3] at this; omega)
      fun w hadj' ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj').elim
        (fun hw ↦ w.2 (Or.inr (hw.trans h12)))
        (fun hw ↦ w.2 (Or.inl (add_right_cancel (hw.symm.trans h01.symm))))
  have hvc := vertexConnectivity_eq_of_isVertexConnected_not_reachable
    (cycleGraph_isVertexConnected_two hm) (Set.ncard_pair h02) hnreach
  have hnadj02 : ¬ (cycleGraph m).Adj v0 v2 := fun hadj ↦ by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h <;>
    · have hv := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)] at hv
      dsimp [v0, v2] at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  exact ⟨S, isMinCardVertexCut_iff.mpr ⟨hconn, hne_top, fun hpre ↦ hnreach (hpre _ _),
      by rw [Set.ncard_pair h02, hvc]⟩, fun hcliq ↦ hnadj02 (hcliq (Or.inl rfl) (Or.inr rfl) h02)⟩

/-- Repaired characterization of finite chordal graphs: `G` is chordal if and only if every
minimum-cardinality vertex cutset in every induced subgraph `G.induce U` is a `κ`-clique cut. -/
theorem isChordal_iff_forall_induce_minCardVertexCut_isKappaCliqueCut {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsChordal ↔
      ∀ (U : Set V) (S : Set U),
        IsMinCardVertexCut (G.induce U) S → IsKappaCliqueCut (G.induce U) S := by
  refine ⟨fun hG U S hS ↦
    IsChordal.isKappaCliqueCut_of_isMinCardVertexCut (hG.induce U) hS, fun h ↦ ?_⟩
  by_contra hnchord
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hnchord; push Not at hnchord
  obtain ⟨m, hm, ⟨f⟩⟩ := hnchord
  obtain ⟨S₀, hS₀_min, hS₀_ncliq⟩ := cycleGraph_not_clique_isMinCardVertexCut hm
  let e : cycleGraph m ≃g G.induce (Set.range f) := f.isoInduceRange
  exact hS₀_ncliq ((iso_isKappaCliqueCut_and_min_iff e).2.mpr
    (h (Set.range f) (e '' S₀) ((iso_isKappaCliqueCut_and_min_iff e).1.mp hS₀_min))).isClique

/-! ### 2. Principal $S$-subgraph decomposition, counterexample, and sharp repair -/

/-- A connected component `C` of `G - S` is a simplicial singleton component if `C` consists of
a single vertex `v ∈ Sᶜ` whose neighborhood in `G` is precisely `S`. -/
def IsSimplicialSingletonComponent {V : Type*} (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : Prop :=
  ∃ v : ↑Sᶜ, C.supp = {v} ∧ G.neighborSet v.1 = S

/-- Definitional expansion of `IsSimplicialSingletonComponent`. -/
theorem isSimplicialSingletonComponent_def {V : Type*} (G : SimpleGraph V) (S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    IsSimplicialSingletonComponent G S C =
      (∃ v : ↑Sᶜ, C.supp = {v} ∧ G.neighborSet v.1 = S) := by rfl

/-- Logical characterization of `IsSimplicialSingletonComponent`. -/
@[simp, grind =]
theorem isSimplicialSingletonComponent_iff {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} :
    IsSimplicialSingletonComponent G S C ↔
      ∃ v : ↑Sᶜ, C.supp = {v} ∧ G.neighborSet v.1 = S := by rfl

private theorem sSubgraph_eq_top_of_isSimplicialSingletonComponent {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S)
    {C : (G.induce Sᶜ).ConnectedComponent} (hC : IsSimplicialSingletonComponent G S C) :
    sSubgraph G S C = ⊤ ∧ Nat.card (sSubgraphSet S C) = S.ncard + 1 := by
  rcases hC with ⟨v, hsupp, hnbr⟩
  have hset : sSubgraphSet S C = insert v.1 S := by
    rw [sSubgraphSet_def, hsupp, Set.image_singleton, Set.singleton_union]
  refine ⟨?_, by rw [Nat.card_coe_set_eq, hset, Set.ncard_insert_of_notMem v.2 (Set.toFinite S)]⟩
  ext ⟨x, hx⟩ ⟨y, hy⟩; simp only [induce_adj, top_adj]
  refine ⟨fun h heq ↦ h.ne (congrArg Subtype.val heq), fun hxy ↦ ?_⟩
  have hxy_val : x ≠ y := fun h ↦ hxy (Subtype.ext h)
  rcases Set.mem_insert_iff.mp (hset ▸ hx : x ∈ insert v.1 S) with rfl | hxS <;>
    rcases Set.mem_insert_iff.mp (hset ▸ hy : y ∈ insert v.1 S) with rfl | hyS
  · exact (hxy_val rfl).elim
  · exact (hnbr.symm ▸ hyS : y ∈ G.neighborSet v.1)
  · exact (hnbr.symm ▸ hxS : x ∈ G.neighborSet v.1).symm
  · exact hS.isClique hxS hyS hxy_val

private theorem ncard_neighborSet_top {W : Type*} (u : W) :
    ((⊤ : SimpleGraph W).neighborSet u).ncard = Nat.card W - 1 := by
  rw [neighborSet_top, Set.compl_eq_univ_sdiff,
    Set.ncard_sdiff_singleton_of_mem (Set.mem_univ u), Set.ncard_univ]

private theorem isSimplicialSingletonComponent_of_forall_deg_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {S : Set V} (hS : IsKappaCliqueCut G S)
    (hIC : IsIdeallyConnected G) (C : (G.induce Sᶜ).ConnectedComponent)
    (hdeg : ∀ v : ↑Sᶜ, v ∈ C.supp → (G.neighborSet v.1).ncard = S.ncard) :
    IsSimplicialSingletonComponent G S C := by
  classical
  let H := sSubgraph G S C
  have hH_chord := IsChordal.isChordal_sSubgraph hG S C
  have hH_conn_pair := isVertexConnected_sSubgraph hS hIC C
  have hH_conn := hH_conn_pair.1.connected (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.ncard_pos))
  by_cases htop : H = ⊤
  · obtain ⟨z, hzC⟩ := C.nonempty_supp
    have hS_sub : S ⊆ G.neighborSet z.1 := fun s hs ↦ induce_adj.mp (by
      rw [htop, top_adj]; exact fun h ↦ z.2 (congrArg Subtype.val h ▸ hs) :
      H.Adj ⟨z.1, Or.inl ⟨z, hzC, rfl⟩⟩ ⟨s, Or.inr hs⟩)
    have hnbr_z : G.neighborSet z.1 = S :=
      (Set.eq_of_subset_of_ncard_le hS_sub (hdeg z hzC).le (Set.toFinite _)).symm
    refine ⟨z, Set.eq_singleton_iff_unique_mem.mpr ⟨hzC, fun w hwC ↦ ?_⟩, hnbr_z⟩
    by_contra hwz
    exact w.2 (hnbr_z.subset (induce_adj.mp (by
      rw [htop, top_adj]; exact fun h ↦ hwz (Subtype.ext (congrArg Subtype.val h).symm) :
      H.Adj ⟨z.1, Or.inl ⟨z, hzC, rfl⟩⟩ ⟨w.1, Or.inl ⟨w, hwC, rfl⟩⟩)))
  · exfalso
    obtain ⟨U, hU⟩ := IsChordal.exists_isKappaCliqueCut hH_chord hH_conn htop
    have hcard_le : S.ncard ≤ U.ncard := by
      exact_mod_cast hH_conn_pair.2.trans hU.ncard_eq_vertexConnectivity.symm.le
    have hU_sub_S : ∀ z ∈ U, z.1 ∈ S := fun z hzU ↦ by
      by_contra hz_notS
      have _ := hU.nontrivial_connectedComponent
      obtain ⟨D₁, D₂, hD_ne⟩ := exists_pair_ne (H.induce Uᶜ).ConnectedComponent
      obtain ⟨w₁, hw₁, hadj₁⟩ := hU.exists_adj_mem_component hzU D₁
      obtain ⟨w₂, hw₂, hadj₂⟩ := hU.exists_adj_mem_component hzU D₂
      have hw12 : w₁.1 ≠ w₂.1 := fun heq ↦ by
        obtain rfl : w₁ = w₂ := Subtype.ext heq
        rw [ConnectedComponent.mem_supp_iff] at hw₁ hw₂; exact hD_ne (hw₁.symm.trans hw₂)
      have hsub_nbr : insert w₁.1 (insert w₂.1 (U \ {z})) ⊆ H.neighborSet z := by
        rintro x (rfl | rfl | ⟨hxU, hxz⟩)
        exacts [hadj₁, hadj₂, hU.isClique hzU hxU (Ne.symm hxz)]
      have hw2_not : w₂.1 ∉ U \ {z} := fun h ↦ w₂.2 h.1
      have hw1_not : w₁.1 ∉ insert w₂.1 (U \ {z}) := fun h ↦
        (Set.mem_insert_iff.mp h).elim hw12 (fun h2 ↦ w₁.2 h2.1)
      have hdeg_ge : U.ncard + 1 ≤ (H.neighborSet z).ncard := by
        have h1 := Set.ncard_le_ncard hsub_nbr (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem hw1_not (Set.toFinite _),
          Set.ncard_insert_of_notMem hw2_not (Set.toFinite _),
          Set.ncard_sdiff_singleton_of_mem hzU] at h1
        have := hU.ncard_pos; omega
      rcases z.2.resolve_right hz_notS with ⟨z', hz'C, hz'_eq⟩
      have hdeg_z : (H.neighborSet z).ncard = S.ncard := by
        rw [ncard_neighborSet_sSubgraph_of_notMem C hz_notS, ← hz'_eq]; exact hdeg z' hz'C
      omega
    have hval_eq : Subtype.val '' U = S := Set.eq_of_subset_of_ncard_le
      (by rintro _ ⟨z, hzU, rfl⟩; exact hU_sub_S z hzU)
      (by rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hcard_le)
      (Set.toFinite _)
    have hU_eq : ∀ z : sSubgraphSet S C, z ∈ U ↔ z.1 ∈ S := fun z ↦
      ⟨hU_sub_S z, fun hzS ↦ by
        rcases (hval_eq.symm ▸ hzS : z.1 ∈ Subtype.val '' U) with ⟨y, hyU, hyz⟩
        exact (Subtype.ext hyz) ▸ hyU⟩
    refine hU.not_connected_induce_compl ?_
    obtain ⟨z₀, hz₀C⟩ := C.nonempty_supp
    have _ : Nonempty ↑Uᶜ := ⟨⟨⟨z₀.1, Or.inl ⟨z₀, hz₀C, rfl⟩⟩, fun h ↦ z₀.2 ((hU_eq _).mp h)⟩⟩
    have hmemC : ∀ a : ↑Uᶜ, (⟨a.1.1, fun h ↦ a.2 ((hU_eq a.1).mpr h)⟩ : ↑Sᶜ) ∈ C.supp := fun a ↦
      a.1.2.elim (fun ⟨x, hxC, hxa⟩ ↦
          ((Subtype.ext hxa : x = ⟨a.1.1, fun h ↦ a.2 ((hU_eq a.1).mpr h)⟩)) ▸ hxC)
        (fun haS' ↦ absurd haS' (fun h ↦ a.2 ((hU_eq a.1).mpr h)))
    have lift : ∀ {x y : ↑Sᶜ} (q : (G.induce Sᶜ).Walk x y) (hx : x ∈ C.supp),
        (H.induce Uᶜ).Reachable
          ⟨⟨x.1, Or.inl ⟨x, hx, rfl⟩⟩, fun h ↦ x.2 ((hU_eq _).mp h)⟩
          ⟨⟨y.1, Or.inl ⟨y, (ConnectedComponent.mem_supp_iff _ _).mpr
            ((ConnectedComponent.sound ⟨q⟩).symm.trans
              ((ConnectedComponent.mem_supp_iff _ _).mp hx)), rfl⟩⟩,
            fun h ↦ y.2 ((hU_eq _).mp h)⟩ := by
      intro x y q; induction q with
      | nil => exact fun _ ↦ Reachable.rfl
      | @cons u v w hadj _ ih =>
        intro hu
        have hadj' : (G.induce Sᶜ).Adj u v := hadj
        have hv : v ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.sound ⟨hadj'.toWalk⟩).symm.trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hu))
        have hadjH : (H.induce Uᶜ).Adj
            ⟨⟨u.1, Or.inl ⟨u, hu, rfl⟩⟩, fun h ↦ u.2 ((hU_eq _).mp h)⟩
            ⟨⟨v.1, Or.inl ⟨v, hv, rfl⟩⟩, fun h ↦ v.2 ((hU_eq _).mp h)⟩ :=
          induce_adj.mpr (induce_adj.mpr (induce_adj.mp hadj'))
        exact Reachable.trans ⟨Walk.cons hadjH .nil⟩ (ih hv)
    refine ⟨fun a b ↦ ?_⟩
    have haC := hmemC a; have hbC := hmemC b
    rw [ConnectedComponent.mem_supp_iff] at haC hbC
    obtain ⟨p⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
    obtain ⟨w⟩ := lift p (hmemC a)
    exact ⟨w.copy (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (Subtype.ext rfl))⟩

/-- Principal-component decomposition for ideally connected chordal graphs: in a finite ideally
connected chordal graph `G` with a `κ`-clique cut `S`, there is a distinguished component `C₁` of
`G - S` whose `S`-subgraph `H₁ = sSubgraph G S C₁` is ideally connected, `S.ncard`-connected, and
chordal, with `deg_{H₁}(u) ≤ deg_{H₁}(s)` for all `u ∉ S, s ∈ S`, while every other component
`C ≠ C₁` is a simplicial singleton component adjacent precisely to `S`. -/
theorem IsChordal.exists_principal_component_of_isKappaCliqueCut {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {S : Set V} (hS : IsKappaCliqueCut G S)
    (hIC : IsIdeallyConnected G) :
    ∃ C₁ : (G.induce Sᶜ).ConnectedComponent,
      (IsIdeallyConnected (sSubgraph G S C₁) ∧
        (sSubgraph G S C₁).IsVertexConnected S.ncard ∧
        (sSubgraph G S C₁).IsChordal) ∧
      (∀ C ≠ C₁, IsSimplicialSingletonComponent G S C) ∧
      (∀ (u : sSubgraphSet S C₁), u.1 ∉ S → ∀ s (hs : s ∈ S),
        ((sSubgraph G S C₁).neighborSet u).ncard ≤
          ((sSubgraph G S C₁).neighborSet ⟨s, Or.inr hs⟩).ncard) := by
  have _ := hS.nontrivial_connectedComponent
  have hsub := subsingleton_components_degree_gt (G := G) (S := S) hIC
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : (G.induce Sᶜ).ConnectedComponent,
      ∀ C ≠ C₁, ∀ v : ↑Sᶜ, v ∈ C.supp → (G.neighborSet v.1).ncard = S.ncard := by
    by_cases hex : ∃ C₀ : (G.induce Sᶜ).ConnectedComponent,
        ∃ v : ↑Sᶜ, v ∈ C₀.supp ∧ S.ncard < (G.neighborSet v.1).ncard
    · rcases hex with ⟨C₀, hC₀⟩
      refine ⟨C₀, fun C hne v hv ↦ le_antisymm ?_ (hS.ncard_le_ncard_neighborSet v.1)⟩
      by_contra! hgt; exact hne (hsub ⟨v, hv, hgt⟩ hC₀)
    · push Not at hex
      exact ⟨Classical.arbitrary _, fun C _ v hv ↦
        le_antisymm (hex C v hv) (hS.ncard_le_ncard_neighborSet v.1)⟩
  refine ⟨C₁, ⟨isIdeallyConnected_sSubgraph hS hIC C₁, (isVertexConnected_sSubgraph hS hIC C₁).1,
    IsChordal.isChordal_sSubgraph hG S C₁⟩, fun C hne ↦
      isSimplicialSingletonComponent_of_forall_deg_eq hG hS hIC C (hC₁ C hne), fun u hu s hs ↦
    (sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C₁ hu hs).1.trans_le
      (sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C₁ hu hs).2.1⟩

/-- Counterexample showing the omitted degree-domination condition is necessary in the converse of
the chordal `S`-subgraph decomposition: on `pathGraph 4` with `κ`-clique cut `S = {1}`, the
component `C₁ = {2, 3}` gives an ideally connected, `1`-connected chordal `S`-subgraph
(`≃g pathGraph 3`), and the unique other component `C₂ = {0}` is a simplicial singleton adjacent to
`S`, yet `pathGraph 4` is not ideally connected. -/
theorem chordalLemmaConverseCounterexample :
    (pathGraph 4).IsChordal ∧
      pathGraph 4 ≠ ⊤ ∧
      IsKappaCliqueCut (pathGraph 4) ({1} : Set (Fin 4)) ∧
      (∃ C₁ : ((pathGraph 4).induce ({1} : Set (Fin 4))ᶜ).ConnectedComponent,
        (IsIdeallyConnected (sSubgraph (pathGraph 4) ({1} : Set (Fin 4)) C₁) ∧
          (sSubgraph (pathGraph 4) ({1} : Set (Fin 4)) C₁).IsVertexConnected
            ({1} : Set (Fin 4)).ncard ∧
          (sSubgraph (pathGraph 4) ({1} : Set (Fin 4)) C₁).IsChordal) ∧
        (∀ C ≠ C₁, IsSimplicialSingletonComponent (pathGraph 4) ({1} : Set (Fin 4)) C)) ∧
      ¬ IsIdeallyConnected (pathGraph 4) := by
  let S : Set (Fin 4) := {1}
  have hchord : (pathGraph 4).IsChordal := isSplit_pathGraph_four.isChordal
  have hne_top : pathGraph 4 ≠ ⊤ := fun h ↦
    absurd (h ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)) (by decide)
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hnreach : ¬ ((pathGraph 4).induce Sᶜ).Reachable ⟨0, by simp [S]⟩ ⟨2, by simp [S]⟩ :=
    not_reachable_induce_of_forall_not_adj (by decide) fun w hadj ↦
      (by decide : ∀ y : Fin 4, y ≠ 1 → ¬ (pathGraph 4).Adj 0 y) w.1 w.2 hadj
  have hvc := vertexConnectivity_eq_of_isVertexConnected_not_reachable
    (isVertexConnected_one.mpr ⟨hconn, inferInstance⟩) (Set.ncard_singleton 1) hnreach
  have hS : IsKappaCliqueCut (pathGraph 4) S := isKappaCliqueCut_iff.mpr
    ⟨isCliqueCut_iff.mpr ⟨hconn, fun hpre ↦ hnreach (hpre _ _), isClique_singleton 1⟩,
      hne_top, by simp [S, hvc]⟩
  let C₁ : ((pathGraph 4).induce Sᶜ).ConnectedComponent :=
    ((pathGraph 4).induce Sᶜ).connectedComponentMk ⟨2, by simp [S]⟩
  have h23 : ((pathGraph 4).induce Sᶜ).Reachable ⟨2, by simp [S]⟩ ⟨3, by simp [S]⟩ :=
    ⟨Walk.cons (induce_adj.mpr (by decide)) .nil⟩
  have hsupp_C₁ : sSubgraphSet S C₁ = ({1, 2, 3} : Set (Fin 4)) := by
    ext x; rw [mem_sSubgraphSet_iff]; fin_cases x
    · refine iff_of_false ?_ (by decide)
      rintro (⟨_, hcomp⟩ | hx)
      · exact hnreach (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff C₁ _).mp hcomp))
      · exact absurd hx (by decide)
    · exact iff_of_true (Or.inr rfl) (by decide)
    · exact iff_of_true (Or.inl ⟨by simp [S], (ConnectedComponent.mem_supp_iff C₁ _).mpr rfl⟩)
        (by decide)
    · exact iff_of_true (Or.inl ⟨by simp [S],
        (ConnectedComponent.mem_supp_iff C₁ _).mpr (ConnectedComponent.sound h23).symm⟩)
        (by decide)
  let e₃ : pathGraph 3 ≃g sSubgraph (pathGraph 4) S C₁ :=
    { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by rw [hsupp_C₁]; fin_cases i <;> decide⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.1 - 1, by
        have hx' : x ∈ ({1, 2, 3} : Set (Fin 4)) := hsupp_C₁ ▸ hx
        rcases hx' with rfl | rfl | rfl <;> decide⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
        have hx' : x ∈ ({1, 2, 3} : Set (Fin 4)) := hsupp_C₁ ▸ hx
        rcases hx' with rfl | rfl | rfl <;> rfl))
      map_rel_iff' := @fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] }
  have hp3_thresh : (pathGraph 3).IsThresholdGraph := by
    refine isThresholdGraph_iff.mpr ⟨![(0 : ℝ), 2, 0], 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [weightedThresholdGraph_adj, pathGraph_adj]
  have hIC₁ :=
    (Iso.isIdeallyConnected_iff e₃.symm).mp (isIdeallyConnected_of_isThresholdGraph hp3_thresh)
  have hconn₁ : (sSubgraph (pathGraph 4) S C₁).IsVertexConnected S.ncard := by
    rw [Set.ncard_singleton]
    exact (Iso.isVertexConnected_iff e₃.symm).mp
      (isVertexConnected_one.mpr ⟨connected_pathGraph_add_one 2, inferInstance⟩)
  refine ⟨hchord, hne_top, hS,
    ⟨C₁, ⟨hIC₁, hconn₁, IsChordal.isChordal_sSubgraph hchord S C₁⟩, fun C hne ↦ ?_⟩,
    twoK2_free_and_not_isIdeallyConnected_pathGraph_four.2.2⟩
  obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
  have hall0 : ∀ w ∈ C.supp, w = ⟨0, by decide⟩ := fun w hw ↦ by
    rw [ConnectedComponent.mem_supp_iff] at hw
    rcases w with ⟨w, hwS⟩; fin_cases w
    · rfl
    · exact absurd hwS (by decide)
    · exact (hne hw.symm).elim
    · exact (hne (hw.symm.trans (ConnectedComponent.sound h23).symm)).elim
  refine ⟨⟨0, by decide⟩, Set.eq_singleton_iff_unique_mem.mpr ⟨hall0 w₀ hw₀ ▸ hw₀, hall0⟩, ?_⟩
  ext x; fin_cases x <;> decide

/-- Sharp characterization of ideal connectedness for a finite chordal graph `G` with a `κ`-clique
cut `S`: `G` is ideally connected if and only if there exists a principal component `C₁` whose
`S`-subgraph `H₁` is ideally connected, `S.ncard`-connected, and chordal, every other component
`C ≠ C₁` is a simplicial singleton adjacent precisely to `S`, and `deg_{H₁}(u) ≤ deg_{H₁}(s)` for
all `u ∈ V(H₁) \ S` and `s ∈ S`. -/
theorem isIdeallyConnected_iff_exists_principal_component_of_isChordal {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) {S : Set V} (hS : IsKappaCliqueCut G S) :
    IsIdeallyConnected G ↔
      ∃ C₁ : (G.induce Sᶜ).ConnectedComponent,
        (IsIdeallyConnected (sSubgraph G S C₁) ∧
          (sSubgraph G S C₁).IsVertexConnected S.ncard ∧
          (sSubgraph G S C₁).IsChordal) ∧
        (∀ C ≠ C₁, IsSimplicialSingletonComponent G S C) ∧
        (∀ (u : sSubgraphSet S C₁), u.1 ∉ S → ∀ s (hs : s ∈ S),
          ((sSubgraph G S C₁).neighborSet u).ncard ≤
            ((sSubgraph G S C₁).neighborSet ⟨s, Or.inr hs⟩).ncard) := by
  refine ⟨fun hIC ↦ IsChordal.exists_principal_component_of_isKappaCliqueCut hG hS hIC, ?_⟩
  rintro ⟨C₁, ⟨hIC₁, hconn₁, _⟩, hsim, hdeg₁⟩
  classical
  let _ := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
  rw [isIdeallyConnected_iff_sSubgraph_conditions hS]
  have hdeg_sim : ∀ C ≠ C₁, ∀ (s : V) (hs : s ∈ S),
      ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard = S.ncard := fun C hne s hs ↦ by
    rcases sSubgraph_eq_top_of_isSimplicialSingletonComponent hS (hsim C hne) with ⟨htop, hcard⟩
    rw [htop, ncard_neighborSet_top, hcard]; omega
  have hcomp_eq : ∀ C, (∃ v : ↑Sᶜ, v ∈ C.supp ∧ S.ncard < (G.neighborSet v.1).ncard) →
      C = C₁ := fun C ⟨w, hw, hgt⟩ ↦ by
    by_contra hne
    rcases hsim C hne with ⟨v, hsupp, hnbr⟩
    rw [hsupp, Set.mem_singleton_iff] at hw; rw [hw, hnbr] at hgt; exact lt_irrefl _ hgt
  refine ⟨fun C ↦ ?_, ⟨fun C hC C' hC' ↦ (hcomp_eq C hC).trans (hcomp_eq C' hC').symm,
      fun C hex u hu s hs ↦ ?_⟩, fun s₁ s₂ hs₁ hs₂ _ hle C ↦ ?_⟩
  · by_cases hC : C = C₁
    · exact hC ▸ ⟨hIC₁, hconn₁⟩
    · rcases sSubgraph_eq_top_of_isSimplicialSingletonComponent hS (hsim C hC) with ⟨htop, hcard⟩
      refine ⟨htop ▸ isIdeallyConnected_top, ?_⟩
      rw [htop, isVertexConnected_top_iff, ENat.card_eq_coe_natCard, hcard]
      exact_mod_cast (le_refl (S.ncard + 1))
  · obtain rfl := hcomp_eq C hex
    exact ⟨hdeg₁ u hu s hs, hS.ncard_neighborSet_sSubgraph_lt_of_mem C hs⟩
  · by_cases hC : C = C₁
    · subst hC
      have hsum₁ := hS.ncard_neighborSet_eq_sum_sSubgraph hs₁
      have hsum₂ := hS.ncard_neighborSet_eq_sum_sSubgraph hs₂
      have hsplit : ∀ (s : V) (hs : s ∈ S),
          ∑ C' : (G.induce Sᶜ).ConnectedComponent,
            (((sSubgraph G S C').neighborSet ⟨s, Or.inr hs⟩).ncard - (S.ncard - 1)) =
            (((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard - (S.ncard - 1)) +
              (Finset.univ.erase C).card := fun s hs ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C)]
        congr 1; rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun C' hC' ↦ ?_
        rw [hdeg_sim C' (Finset.mem_erase.mp hC').1 s hs]; have := hS.ncard_pos; omega
      rw [hsplit s₁ hs₁] at hsum₁; rw [hsplit s₂ hs₂] at hsum₂
      have hge₁ := hS.ncard_neighborSet_sSubgraph_ge_of_mem C hs₁
      have hge₂ := hS.ncard_neighborSet_sSubgraph_ge_of_mem C hs₂
      omega
    · rw [hdeg_sim C hC s₁ hs₁, hdeg_sim C hC s₂ hs₂]

/-! ### 3. Theorem 1.2: Ideally connected chordal graphs are threshold graphs -/

private theorem card_subtype_lt_of_notMem {W : Type*} [Finite W] {S : Set W} {w : W}
    (hw : w ∉ S) : Nat.card S < Nat.card W := by
  let _ := Fintype.ofFinite W; let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
    (by rwa [Subtype.range_coe])

private theorem exists_isolated_of_not_connected_isIdeallyConnected {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hnc : ¬ G.Connected) (hIC : IsIdeallyConnected G) :
    ∃ v : V, G.neighborSet v = ∅ := by
  by_contra! hall
  obtain ⟨u, v, hnreach⟩ : ∃ u v : V, ¬ G.Reachable u v := by by_contra! h; exact hnc ⟨h⟩
  have hne : u ≠ v := fun h ↦ hnreach (h ▸ Reachable.rfl)
  have hloc : 1 ≤ localConnectivity G u v := by
    rw [isIdeallyConnected_iff.mp hIC hne]
    exact le_min ((Set.ncard_pos (hs := Set.toFinite _)).mpr (hall u))
      ((Set.ncard_pos (hs := Set.toFinite _)).mpr (hall v))
  rcases hasInternallyDisjointPaths_iff.mp ((le_localConnectivity_iff hne).mp hloc) with ⟨P, _⟩
  exact hnreach ⟨P 0⟩

private noncomputable def isoInduceComplSingletonSumBot {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (hv₀ : G.neighborSet v₀ = ∅) :
    G ≃g (G.induce ({v₀}ᶜ : Set V)) ⊕g (⊥ : SimpleGraph Unit) := by
  classical
  have hno : ∀ w : V, ¬ G.Adj v₀ w := Set.eq_empty_iff_forall_notMem.mp hv₀
  exact
    { toFun := fun x ↦ if hx : x = v₀ then .inr () else .inl ⟨x, hx⟩
      invFun := Sum.elim Subtype.val (fun _ ↦ v₀)
      left_inv := fun x ↦ by by_cases hx : x = v₀ <;> simp [hx]
      right_inv := fun z ↦ match z with
        | .inl ⟨x, hx⟩ => by have hx' : x ≠ v₀ := hx; simp [hx']
        | .inr () => by simp
      map_rel_iff' := @fun x y ↦ by
        by_cases hx : x = v₀ <;> by_cases hy : y = v₀
        · subst hx hy; simp
        · subst hx; simp [hy, hno y]
        · subst hy
          simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte, sum_adj, false_iff]
          exact fun h ↦ hno x h.symm
        · simp [hx, hy] }

universe u

private theorem isThresholdGraph_of_isChordal_of_isIdeallyConnected_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Finite W], Nat.card W = n →
      ∀ {H : SimpleGraph W}, H.IsChordal → IsIdeallyConnected H → H.IsThresholdGraph := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ hn H hchord hIC
    by_cases htop : H = ⊤; · exact htop ▸ isThresholdGraph_top
    by_cases hbot : H = ⊥; · exact hbot ▸ isThresholdGraph_bot
    have _ : Nonempty W := not_isEmpty_iff.mp fun _ ↦ htop (by ext x; exact isEmptyElim x)
    by_cases hconn : H.Connected
    · obtain ⟨S, hS⟩ := IsChordal.exists_isKappaCliqueCut hchord hconn htop
      obtain ⟨C₁, ⟨hIC₁, hconn₁, hchord₁⟩, hsim, hdeg₁⟩ :=
        IsChordal.exists_principal_component_of_isKappaCliqueCut hchord hS hIC
      let H₁ := sSubgraph H S C₁
      have hsim_nbr : ∀ z ∉ sSubgraphSet S C₁, H.neighborSet z = S := fun z hz ↦ by
        have hzS : z ∉ S := fun h ↦ hz (Or.inr h)
        let Cz := (H.induce Sᶜ).connectedComponentMk ⟨z, hzS⟩
        have hCz : Cz ≠ C₁ := fun h ↦ hz (Or.inl ⟨⟨z, hzS⟩, h ▸ rfl, rfl⟩)
        rcases hsim Cz hCz with ⟨v, hsupp, hnbr⟩
        have hmem : (⟨z, hzS⟩ : ↑Sᶜ) ∈ Cz.supp := rfl
        rw [hsupp, Set.mem_singleton_iff] at hmem; rw [← hnbr, ← congrArg Subtype.val hmem]
      by_cases hH₁_top : H₁ = ⊤
      · refine isThresholdGraph_iff_exists_isSplitPartition_hasNestedNeighborhoods.mpr
          ⟨sSubgraphSet S C₁, (sSubgraphSet S C₁)ᶜ, isSplitPartition_compl_right_iff.mpr
            ⟨fun x hx y hy hxy ↦ induce_adj.mp (by
              rw [hH₁_top, top_adj]; exact fun h ↦ hxy (congrArg Subtype.val h) :
              H₁.Adj ⟨x, hx⟩ ⟨y, hy⟩),
            fun x hx y hy _ hadj ↦ hy (Or.inr ((hsim_nbr x hx).symm ▸ hadj))⟩, ?_⟩
        rw [hasNestedNeighborhoods_iff_pairwise_subset]
        intro x y hx hy; rw [hsim_nbr x hx, hsim_nbr y hy]; exact Or.inl Set.Subset.rfl
      · have hH₁_conn := hconn₁.connected (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.ncard_pos))
        have _ := hH₁_conn.nonempty
        obtain ⟨S', hS'⟩ := IsChordal.exists_isKappaCliqueCut hchord₁ hH₁_conn hH₁_top
        have hS_sub_S' : ∀ s (hs : s ∈ S), (⟨s, Or.inr hs⟩ : sSubgraphSet S C₁) ∈ S' := by
          intro s₀ hs₀; by_contra hs₀_not
          let T : Set (sSubgraphSet S C₁) := {x | x.1 ∈ S}
          have hT_card : T.ncard = S.ncard := by
            rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
            congr 1; ext x
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Or.inr hx⟩, hx, rfl⟩⟩
          have hS_le_S' : S.ncard ≤ S'.ncard := by
            exact_mod_cast ((isVertexConnected_iff_le_vertexConnectivity S.ncard).mp hconn₁).trans
              hS'.ncard_eq_vertexConnectivity.symm.le
          have hnsub : ¬ S' ⊆ T := fun hsub ↦ hs₀_not
            ((Set.eq_of_subset_of_ncard_le hsub (hT_card ▸ hS_le_S') (Set.toFinite _)) ▸ hs₀)
          obtain ⟨s₁', hs₁'S', hs₁'T⟩ := Set.not_subset.mp hnsub
          let C' := (H₁.induce S'ᶜ).connectedComponentMk ⟨⟨s₀, Or.inr hs₀⟩, hs₀_not⟩
          have hlem := sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS' hIC₁ C'
            (u := ⟨⟨s₀, Or.inr hs₀⟩, Or.inl ⟨⟨_, hs₀_not⟩, rfl, rfl⟩⟩) hs₀_not hs₁'S'
          exact absurd (hdeg₁ s₁' hs₁'T s₀ hs₀) (hlem.2.1.trans_lt hlem.2.2.1).not_ge
        have hcard_lt : Nat.card (sSubgraphSet S C₁) < n := by
          have _ := hS.nontrivial_connectedComponent
          obtain ⟨C₂, hC₂⟩ := exists_ne C₁; obtain ⟨z₂, hz₂⟩ := C₂.nonempty_supp
          refine hn ▸ card_subtype_lt_of_notMem (w := z₂.1) ?_
          rintro (⟨w, hwC₁, hw_eq⟩ | hwS)
          · rw [ConnectedComponent.mem_supp_iff] at hwC₁ hz₂
            exact hC₂ (hz₂.symm.trans ((Subtype.ext hw_eq : w = z₂) ▸ hwC₁))
          · exact z₂.2 hwS
        have hH₁_thresh := ih (Nat.card (sSubgraphSet S C₁)) hcard_lt rfl hchord₁ hIC₁
        obtain ⟨K', I', hKI', _, hnest', hssub'⟩ :=
          exists_maxClique_isSplitPartition_hasNestedNeighborhoods hH₁_thresh
        have hno_cross : ∀ {D₁ D₂ : (H₁.induce S'ᶜ).ConnectedComponent}, D₁ ≠ D₂ →
            ∀ {y₁ y₂ : ↑S'ᶜ}, y₁ ∈ D₁.supp → y₂ ∈ D₂.supp → y₁.1 ∈ K' → y₂.1 ∈ K' → False := by
          intro D₁ D₂ hD y₁ y₂ hy₁ hy₂ hK₁ hK₂
          have hne : y₁ ≠ y₂ := fun h ↦ hD (by
            subst h; rw [ConnectedComponent.mem_supp_iff] at hy₁ hy₂; exact hy₁.symm.trans hy₂)
          have hadj : (H₁.induce S'ᶜ).Adj y₁ y₂ :=
            induce_adj.mpr (hKI'.isClique hK₁ hK₂ fun h ↦ hne (Subtype.ext h))
          rw [ConnectedComponent.mem_supp_iff] at hy₁ hy₂
          exact hD (hy₁.symm.trans ((ConnectedComponent.sound ⟨hadj.toWalk⟩).trans hy₂))
        have _ := hS'.nontrivial_connectedComponent
        obtain ⟨D₁, D₂, hD_ne⟩ := exists_pair_ne (H₁.induce S'ᶜ).ConnectedComponent
        have hS'_sub_K' : S' ⊆ K' := fun w hwS' ↦ by
          by_contra hw_notK'
          have hwI' := (hKI'.mem_or_mem w).resolve_left hw_notK'
          obtain ⟨y₁, hy₁, hadj₁⟩ := hS'.exists_adj_mem_component hwS' D₁
          obtain ⟨y₂, hy₂, hadj₂⟩ := hS'.exists_adj_mem_component hwS' D₂
          exact hno_cross hD_ne hy₁ hy₂ ((hssub' w hwI').1 hadj₁) ((hssub' w hwI').1 hadj₂)
        have hS'_sub_nbr : ∀ w ∈ I', S' ⊆ H₁.neighborSet w := by
          obtain ⟨D, hD_disj⟩ : ∃ D : (H₁.induce S'ᶜ).ConnectedComponent,
              ∀ y ∈ D.supp, y.1 ∉ K' := by
            by_contra! hall
            obtain ⟨y₁, hy₁, hy₁K⟩ := hall D₁; obtain ⟨y₂, hy₂, hy₂K⟩ := hall D₂
            exact hno_cross hD_ne hy₁ hy₂ hy₁K hy₂K
          obtain ⟨w₀, hw₀⟩ := D.nonempty_supp
          have hw₀I' := (hKI'.mem_or_mem w₀.1).resolve_left (hD_disj w₀ hw₀)
          have hnbr_eq_w₀ : H₁.neighborSet w₀.1 = S' := Set.eq_of_subset_of_ncard_le
            (fun z hz ↦ by
              by_contra hzS'
              have hzD : (⟨z, hzS'⟩ : ↑S'ᶜ) ∈ D.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
                ((ConnectedComponent.sound ⟨(induce_adj.mpr hz :
                  (H₁.induce S'ᶜ).Adj w₀ ⟨z, hzS'⟩).toWalk⟩).symm.trans
                  ((ConnectedComponent.mem_supp_iff _ _).mp hw₀))
              exact hD_disj ⟨z, hzS'⟩ hzD ((hssub' w₀.1 hw₀I').1 hz))
            (hS'.ncard_le_ncard_neighborSet w₀.1) (Set.toFinite _)
          intro w hwI'
          rcases (hasNestedNeighborhoods_iff_pairwise_subset.mp hnest') hw₀I' hwI' with h | h
          · exact hnbr_eq_w₀ ▸ h
          · exact (Set.eq_of_subset_of_ncard_le (h.trans hnbr_eq_w₀.subset)
              (hS'.ncard_le_ncard_neighborSet w) (Set.toFinite _)).symm.subset
        let K : Set W := Subtype.val '' K'; let I : Set W := Kᶜ
        have hS_sub_K : S ⊆ K := fun s hs ↦ ⟨⟨s, Or.inr hs⟩, hS'_sub_K' (hS_sub_S' s hs), rfl⟩
        have hI_in : ∀ (v : W) (hv : v ∈ sSubgraphSet S C₁), v ∈ I →
            ⟨v, hv⟩ ∈ I' ∧ H.neighborSet v = Subtype.val '' (H₁.neighborSet ⟨v, hv⟩) ∧
              S ⊆ H.neighborSet v := fun v hv hvI ↦ by
          have hv'I' := (hKI'.mem_or_mem ⟨v, hv⟩).resolve_left fun h ↦ hvI ⟨⟨v, hv⟩, h, rfl⟩
          have hv_notS : v ∉ S := fun h ↦
            hvI ⟨⟨v, Or.inr h⟩, hS'_sub_K' (hS_sub_S' v h), rfl⟩
          have hnbr_eq : H.neighborSet v = Subtype.val '' (H₁.neighborSet ⟨v, hv⟩) := by
            ext w; refine ⟨fun hadj ↦ ?_, fun ⟨⟨w', _⟩, hadj, hw'⟩ ↦ hw' ▸ induce_adj.mp hadj⟩
            have hw_sub : w ∈ sSubgraphSet S C₁ := by
              by_cases hwS : w ∈ S
              · exact Or.inr hwS
              · refine mem_sSubgraphSet_iff.mpr (Or.inl ⟨hwS, ?_⟩)
                rcases mem_sSubgraphSet_iff.mp hv with ⟨_, hvC₁⟩ | hvS
                · rw [ConnectedComponent.mem_supp_iff] at hvC₁ ⊢
                  exact (ConnectedComponent.sound ⟨(induce_adj.mpr hadj :
                    (H.induce Sᶜ).Adj ⟨v, hv_notS⟩ ⟨w, hwS⟩).toWalk⟩).symm.trans hvC₁
                · exact (hv_notS hvS).elim
            exact ⟨⟨w, hw_sub⟩, induce_adj.mpr hadj, rfl⟩
          exact ⟨hv'I', hnbr_eq, fun s hs ↦ induce_adj.mp (hS'_sub_nbr _ hv'I' (hS_sub_S' s hs))⟩
        refine isThresholdGraph_iff_exists_isSplitPartition_hasNestedNeighborhoods.mpr
          ⟨K, I, isSplitPartition_compl_right_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ hxy
          exact induce_adj.mp (hKI'.isClique hx' hy' fun h ↦ hxy (congrArg Subtype.val h))
        · intro x hx y hy _ hadj; refine hy ?_
          by_cases hx₁ : x ∈ sSubgraphSet S C₁
          · obtain ⟨hxI', hnx, _⟩ := hI_in x hx₁ hx
            exact (hnx ▸ Set.image_mono (hssub' _ hxI').1) hadj
          · exact hS_sub_K ((hsim_nbr x hx₁).subset hadj)
        · rw [hasNestedNeighborhoods_iff_pairwise_subset]; intro x y hx hy
          by_cases hx₁ : x ∈ sSubgraphSet S C₁ <;> by_cases hy₁ : y ∈ sSubgraphSet S C₁
          · obtain ⟨hxI', hnx, _⟩ := hI_in x hx₁ hx
            obtain ⟨hyI', hny, _⟩ := hI_in y hy₁ hy
            exact ((hasNestedNeighborhoods_iff_pairwise_subset.mp hnest') hxI' hyI').imp
              (fun h ↦ hnx ▸ hny ▸ Set.image_mono h) (fun h ↦ hnx ▸ hny ▸ Set.image_mono h)
          · exact Or.inr ((hsim_nbr y hy₁).symm ▸ (hI_in x hx₁ hx).2.2)
          · exact Or.inl ((hsim_nbr x hx₁).symm ▸ (hI_in y hy₁ hy).2.2)
          · rw [hsim_nbr x hx₁, hsim_nbr y hy₁]; exact Or.inl Set.Subset.rfl
    · obtain ⟨v₀, hv₀⟩ := exists_isolated_of_not_connected_isIdeallyConnected hconn hIC
      let e := isoInduceComplSingletonSumBot hv₀
      have hind_ic :=
        (isIdeallyConnected_sum_iff.mp ((Iso.isIdeallyConnected_iff e.symm).mp hIC)).1
      have hcard_lt : Nat.card ↥({v₀}ᶜ : Set W) < n :=
        hn ▸ card_subtype_lt_of_notMem (S := ({v₀}ᶜ : Set W)) (w := v₀) (by simp)
      exact (Iso.isThresholdGraph_iff e).mpr
        ((ih _ hcard_lt rfl (hchord.induce _) hind_ic).sum_bot Unit)

/-- A finite chordal graph `G` is ideally connected if and only if `G` is a threshold graph. -/
theorem isIdeallyConnected_iff_isThresholdGraph_of_isChordal {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    IsIdeallyConnected G ↔ G.IsThresholdGraph :=
  ⟨fun hIC ↦ isThresholdGraph_of_isChordal_of_isIdeallyConnected_aux (Nat.card V) rfl hG hIC,
    isIdeallyConnected_of_isThresholdGraph⟩

/-! ### 4. Neighborhood domination and length-$\le 2$ path realization -/

private theorem neighborSet_subset_insert_of_weight_le {V : Type*} {w : V → ℝ} {t : ℝ}
    {u v : V} (hw : w u ≤ w v) :
    (weightedThresholdGraph w t).neighborSet u ⊆
      insert v ((weightedThresholdGraph w t).neighborSet v) := fun z hz ↦ by
  by_cases hzv : z = v
  · exact hzv ▸ Set.mem_insert _ _
  · exact Set.mem_insert_of_mem v (weightedThresholdGraph_neighbor_mono hz hw (Ne.symm hzv))

private theorem ncard_le_of_neighborSet_subset_insert {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hsub : G.neighborSet u ⊆ insert v (G.neighborSet v)) :
    (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard := by
  by_cases hadj : G.Adj u v
  · have hcard := Set.ncard_le_ncard
      (Set.insert_subset_iff.mpr ⟨Set.mem_insert_of_mem v hadj.symm, hsub⟩) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (G.loopless.irrefl u) (Set.toFinite _),
      Set.ncard_insert_of_notMem (G.loopless.irrefl v) (Set.toFinite _)] at hcard
    omega
  · exact Set.ncard_le_ncard (fun z hz ↦
      (Set.mem_insert_iff.mp (hsub hz)).resolve_left fun hzv ↦ hadj (hzv ▸ hz)) (Set.toFinite _)

/-- In a finite ideally connected chordal graph `G`, if `deg(u) < deg(v)`, then
`N_G(u) ⊆ N_G[v]`. -/
theorem neighborSet_subset_insert_of_ncard_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hIC : IsIdeallyConnected G) {u v : V}
    (hlt : (G.neighborSet u).ncard < (G.neighborSet v).ncard) :
    G.neighborSet u ⊆ insert v (G.neighborSet v) := by
  obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp
    ((isIdeallyConnected_iff_isThresholdGraph_of_isChordal hG).mp hIC)
  have hwu : w u ≤ w v := by
    by_contra! hwv
    have := ncard_le_of_neighborSet_subset_insert
      (neighborSet_subset_insert_of_weight_le (t := t) hwv.le)
    omega
  exact neighborSet_subset_insert_of_weight_le hwu

/-- In a finite ideally connected chordal graph `G`, if `deg(u) = deg(v)`, then either
`N_G(u) = N_G(v)` or `N_G[u] = N_G[v]`. -/
theorem neighborSet_eq_or_insert_eq_of_ncard_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsChordal) (hIC : IsIdeallyConnected G) {u v : V}
    (heq : (G.neighborSet u).ncard = (G.neighborSet v).ncard) :
    G.neighborSet u = G.neighborSet v ∨
      insert u (G.neighborSet u) = insert v (G.neighborSet v) := by
  obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp
    ((isIdeallyConnected_iff_isThresholdGraph_of_isChordal hG).mp hIC)
  let G₀ := weightedThresholdGraph w t
  have aux : ∀ a b : V, w a ≤ w b → (G₀.neighborSet a).ncard = (G₀.neighborSet b).ncard →
      G₀.neighborSet a = G₀.neighborSet b ∨
        insert a (G₀.neighborSet a) = insert b (G₀.neighborSet b) := fun a b hw hab ↦ by
    have hsub := neighborSet_subset_insert_of_weight_le (t := t) hw
    by_cases hadj : G₀.Adj a b
    · refine Or.inr (Set.eq_of_subset_of_ncard_le
        (Set.insert_subset_iff.mpr ⟨Set.mem_insert_of_mem b hadj.symm, hsub⟩) ?_ (Set.toFinite _))
      have ha_not : a ∉ G₀.neighborSet a := G₀.loopless.irrefl a
      have hb_not : b ∉ G₀.neighborSet b := G₀.loopless.irrefl b
      rw [Set.ncard_insert_of_notMem ha_not (Set.toFinite _),
        Set.ncard_insert_of_notMem hb_not (Set.toFinite _), hab]
    · exact Or.inl (Set.eq_of_subset_of_ncard_le
        (fun z hz ↦ (Set.mem_insert_iff.mp (hsub hz)).resolve_left fun hzb ↦ hadj (hzb ▸ hz))
        hab.symm.le (Set.toFinite _))
  exact (le_total (w u) (w v)).elim (fun hw ↦ aux u v hw heq)
    fun hw ↦ (aux v u hw heq.symm).imp Eq.symm Eq.symm

/-- In a finite ideally connected chordal graph `G`, for any distinct vertices `u ≠ v`, there
exist `min (G.neighborSet u).ncard (G.neighborSet v).ncard` internally disjoint `u`–`v` paths each
of length at most `2`. -/
theorem exists_paths_length_le_two_of_isChordal_isIdeallyConnected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsChordal) (hIC : IsIdeallyConnected G) {u v : V} (hne : u ≠ v) :
    ∃ P : Fin (min (G.neighborSet u).ncard (G.neighborSet v).ncard) → G.Walk u v,
      Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        ∀ i, (P i).length ≤ 2 := by
  classical
  wlog hle : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard generalizing u v
  · obtain ⟨P, hinj, hpath, hdisj, hlen⟩ := this hne.symm (le_of_not_ge hle)
    rw [min_comm]
    refine ⟨fun i ↦ (P i).reverse, fun i j h ↦ hinj (by simpa using congrArg Walk.reverse h),
      fun i ↦ (hpath i).reverse, fun i j hij ↦ ?_, fun i ↦ by simpa using hlen i⟩
    change (P i).reverse.InternallyDisjoint (P j).reverse
    rw [Walk.internallyDisjoint_def]; intro w hw₁ hw₂
    simp only [Walk.support_reverse, List.mem_reverse] at hw₁ hw₂
    exact (Walk.internallyDisjoint_def.mp (hdisj hij) w hw₁ hw₂).symm
  rw [min_eq_left hle]
  have hsub : G.neighborSet u ⊆ insert v (G.neighborSet v) := (lt_or_eq_of_le hle).elim
    (neighborSet_subset_insert_of_ncard_lt hG hIC) fun heq ↦
      (neighborSet_eq_or_insert_eq_of_ncard_eq hG hIC heq).elim
        (fun h ↦ h ▸ Set.subset_insert v _) fun h ↦ (Set.subset_insert u _).trans h.subset
  let _ := Fintype.ofFinite (G.neighborSet u)
  let e : Fin (G.neighborSet u).ncard ≃ G.neighborSet u :=
    (finCongr (by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card])).trans
      (Fintype.equivFin (G.neighborSet u)).symm
  let Q : G.neighborSet u → G.Walk u v := fun z ↦
    if hzv : z.1 = v then (hzv ▸ (z.2 : G.Adj u z.1)).toWalk
    else Walk.cons (z.2 : G.Adj u z.1) (Walk.cons
      (((Set.mem_insert_iff.mp (hsub z.2)).resolve_left hzv : G.Adj v z.1).symm) .nil)
  have hQ_get1 : ∀ z : G.neighborSet u, (Q z).getVert 1 = z.1 := fun z ↦ by
    dsimp only [Q]; split_ifs with hzv <;> [exact hzv.symm; rfl]
  have hQ_inj : Function.Injective Q := fun z₁ z₂ h ↦ Subtype.ext <| by
    have h1 := congrArg (fun p ↦ p.getVert 1) h; rwa [hQ_get1, hQ_get1] at h1
  have hQ_path : ∀ z : G.neighborSet u, (Q z).IsPath := fun z ↦ by
    dsimp only [Q]; split_ifs with hzv
    · exact Walk.IsPath.cons (by simp) (by simp [hne])
    · rw [Walk.isPath_def]; change [u, z.1, v].Nodup
      simp [hne, (z.2 : G.Adj u z.1).ne, hzv]
  have hQ_disj : Pairwise fun z₁ z₂ ↦ (Q z₁).InternallyDisjoint (Q z₂) :=
    fun z₁ z₂ hne_z ↦ by
    change (Q z₁).InternallyDisjoint (Q z₂); rw [Walk.internallyDisjoint_def]; intro w hw₁ hw₂
    have hmem : ∀ z : G.neighborSet u, w ∈ (Q z).support → w = u ∨ w = v ∨ w = z.1 :=
      fun z hw ↦ by
      dsimp only [Q] at hw; split_ifs at hw
      · exact (List.mem_cons.mp hw).imp id (fun h ↦ Or.inl (List.mem_singleton.mp h))
      · change w ∈ [u, z.1, v] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> tauto
    rcases hmem z₁ hw₁ with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr rfl,
      (hmem z₂ hw₂).elim Or.inl fun h ↦ h.elim Or.inr fun h ↦ (hne_z (Subtype.ext h)).elim]
  exact ⟨Q ∘ e, hQ_inj.comp e.injective, fun i ↦ hQ_path (e i),
    fun i j hij ↦ hQ_disj (e.injective.ne hij), fun i ↦ by
      dsimp only [Function.comp_apply, Q]; split_ifs <;> [change 1 ≤ 2; change 2 ≤ 2] <;> omega⟩

end Papers.arxiv_2509_14393
