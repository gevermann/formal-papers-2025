module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Hoyrup, "Local generation of
   languages", arXiv:2511.21226 (v1), https://arxiv.org/abs/2511.21226v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Irreducible
public import Papers.arxiv_2511_21226.Structural
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Identical Consecutive Letters: Spanning Trees and Small-Length Classification

Formalization of Sections 4.2.1–4.2.4 of `arXiv:2511.21226v1`: `Eq_n(A)`, its binary-alphabet
spanning-tree theorem (`prop_two_letters`), length-`3` and alphabet-monotonicity results, the two
`4`-vertex counterexamples (`prop_tree1`, `prop_tree2`), the rooted-tree descendant condition
(`prop_sufficient`), the extra `4`-vertex generating tree (`fig_graph2`), and the `Fin 4` tree
classification.

## Main declarations

- `eqLang`, `mem_eqLang_iff`, `isIrreducibleLang_eqLang`, `mem_eqLang_bool_iff`,
  `generates_eqLang_bool_iff`, `minimalGen_eqLang_bool_iff`, `generates_eqLang_mono_card`,
  `generates_eqLang_of_card_le`, `generates_eqLang_three_iff`, `minimalGen_eqLang_three_iff`,
  `generates_eqLang_of_rootedTree_descendant`
- `treeEx1`, `isTree_treeEx1`, `prop_tree1`, `treeEx2`, `isTree_treeEx2`, `prop_tree2`,
  `treeGraph2`, `isTree_treeGraph2`, `generates_treeGraph2`, `revFin4`,
  `eqLang_four_tree_classification`, `generates_eqLang_four_tree_iff`,
  `path4_root_v1_counterexample`

## Source correspondence

- `consecutive.tex:6, 14-23`: `eqLang`, `mem_eqLang_iff`,
  `mem_eqLang_bool_iff`, `isIrreducibleLang_eqLang`, `generates_eqLang_bool_iff`,
  `minimalGen_eqLang_bool_iff`.
- `consecutive.tex:30-32`: `generates_eqLang_three_iff`, `minimalGen_eqLang_three_iff`,
  `generates_eqLang_mono_card`, `generates_eqLang_of_card_le`.
- `consecutive.tex:38-97`:
  `treeEx1`, `prop_tree1`, `treeEx2`, `prop_tree2`, `generates_eqLang_of_rootedTree_descendant`.
- `consecutive.tex:101-174` (`fig_graph2`): `treeGraph2`, `generates_treeGraph2`, `revFin4`,
  `eqLang_four_tree_classification`, `generates_eqLang_four_tree_iff`,
  `path4_root_v1_counterexample`.

## Formalization Notes

- `consecutive.tex:172` states that for a `4`-vertex path `(v_0, v_1, v_2, v_3)` with
  consecutive `(v_0, v_1)`, rooting at `v_1` satisfies Proposition `\ref{prop_sufficient}`;
  for the path `1 - 2 - 0 - 3` this fails at non-leaf `0` (whose only descendant is `3`),
  while rooting at `v_2 = 0` satisfies `\ref{prop_sufficient}` (`path4_root_v1_counterexample`
  and `generates_of_path4_iso_consec`).
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set SimpleGraph

section DefinitionsAndTreeEngine

/-- The language `Eq_n(A)` of words `w : Fin n → A` having at least two identical consecutive
letters (`consecutive.tex:6`). -/
def eqLang (n : ℕ) (A : Type*) : Set (Fin n → A) :=
  {w : Fin n → A | ∃ i : Fin n, ∃ h : i.1 + 1 < n, w i = w ⟨i.1 + 1, h⟩}

@[simp]
theorem mem_eqLang_iff (n : ℕ) (A : Type*) (w : Fin n → A) :
    w ∈ eqLang n A ↔ ∃ i : Fin n, ∃ h : i.1 + 1 < n, w i = w ⟨i.1 + 1, h⟩ := Iff.rfl

private theorem eqLang4_iff {A : Type*} (w : Fin 4 → A) :
    w ∈ eqLang 4 A ↔ w 0 = w 1 ∨ w 1 = w 2 ∨ w 2 = w 3 :=
  ⟨fun ⟨i, hi, h⟩ => by
    fin_cases i <;> [exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); simp at hi],
   fun h => h.elim (fun h => ⟨0, by omega, h⟩) fun h =>
    h.elim (fun h => ⟨1, by omega, h⟩) (fun h => ⟨2, by omega, h⟩)⟩

private theorem generates_empty {I A : Type*} (K : PreAbstractSimplicialComplex I) :
    Generates K (∅ : Set (I → A)) := by
  refine Generates.of_finite (B := Empty) (J := Fin 1) (fun x => Empty.elim (x 0)) ?_ ?_
  · rw [generatesFun_iff]; ext y
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun x => Empty.elim (x 0)
  · intro _ S hS; exfalso
    rcases (mem_commComplex_iff _ S).mp hS with ⟨⟨i, hi⟩, j, hj⟩
    rcases (mem_inputWindow_iff_exists_diff _ i j).mp
      ((mem_jointInputWindow_iff _ _ _).mp hj i hi) with ⟨x, _, _⟩
    exact Empty.elim (x j)

private theorem mem_graphComplex_iff {ι : Type*} (G : SimpleGraph ι) (σ : Finset ι) :
    σ ∈ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex ↔
      σ.Nonempty ∧ G.IsClique (σ : Set ι) ∧ σ.card ≤ 2 := by
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_skeleton, SimpleGraph.mem_cliqueComplex_iff, and_assoc]

private theorem pair_mem_graphComplex_of_adj {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} {u v : ι} (hadj : G.Adj u v) :
    ({u, v} : Finset ι) ∈ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex := by
  rw [mem_graphComplex_iff]
  refine ⟨Finset.insert_nonempty u {v}, ?_, by rw [Finset.card_pair hadj.ne]⟩
  rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ => hadj

private theorem oneSkeleton_graphComplex {ι : Type*} (G : SimpleGraph ι) :
    (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex.oneSkeleton = G := by
  change (G.cliqueComplex.skeleton 1).oneSkeleton = G
  rw [AbstractSimplicialComplex.oneSkeleton_skeleton _ (by omega),
    SimpleGraph.oneSkeleton_cliqueComplex]

private theorem graphComplex_le_of_le_oneSkeleton {ι : Type*} [Nontrivial ι]
    {G : SimpleGraph ι} (hG : G.Connected) {K : PreAbstractSimplicialComplex ι}
    (hle : G ≤ K.oneSkeleton) :
    (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex ≤ K := by
  classical
  intro σ hσ
  change σ ∈ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex at hσ; change σ ∈ K
  rcases (mem_graphComplex_iff G σ).mp hσ with ⟨hσne, hcl, hcard⟩
  have := Finset.card_pos.mpr hσne
  rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩; rcases exists_ne u with ⟨v, hvu⟩
    let p : G.Walk u v := (hG u v).some
    exact (K.isRelLowerSet_faces (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
      (hle (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hvu.symm)))).2).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u _)) (Finset.singleton_nonempty u)
  · rcases Finset.card_eq_two.mp h2 with ⟨u, v, huv, rfl⟩
    exact (PreAbstractSimplicialComplex.oneSkeleton_adj.mp (hle (hcl (Finset.mem_insert_self u {v})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv))).2

private theorem isConnectedComplex_iff_connected_oneSkeleton {I : Type*} [Nonempty I]
    (K : PreAbstractSimplicialComplex I) :
    IsConnectedComplex K ↔ K.oneSkeleton.Connected := by
  classical
  rw [isConnectedComplex_iff]; constructor
  · intro hconn; by_contra hnc; obtain ⟨u₀⟩ := ‹Nonempty I›
    let I₀ : Set I := {v | K.oneSkeleton.Reachable u₀ v}
    have hI₁ne : I₀ᶜ.Nonempty := by
      by_contra hno; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hno
      exact hnc ⟨fun x y => (by change x ∈ I₀; rw [hno]; trivial :
        K.oneSkeleton.Reachable u₀ x).symm.trans (by change y ∈ I₀; rw [hno]; trivial)⟩
    refine hconn ⟨I₀, I₀ᶜ, (isPartition_iff I₀ I₀ᶜ).mpr
      ⟨disjoint_compl_right, Set.union_compl_self I₀, ⟨u₀, .refl u₀⟩, hI₁ne⟩, fun S hSK => ?_⟩
    rcases (K.isRelLowerSet_faces hSK).1 with ⟨a, haS⟩
    have hreq : ∀ b ∈ S, K.oneSkeleton.Reachable u₀ a ↔ K.oneSkeleton.Reachable u₀ b := fun b hbS =>
      by by_cases hab : a = b
         · subst hab; rfl
         · have hadj := PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab,
             (K.isRelLowerSet_faces hSK).2 (Finset.insert_subset_iff.mpr
               ⟨haS, Finset.singleton_subset_iff.mpr hbS⟩) (Finset.insert_nonempty a {b})⟩
           exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    exact if ha : a ∈ I₀ then Or.inl fun b hb => (hreq b hb).mp ha
      else Or.inr fun b hb h => ha ((hreq b hb).mpr h)
  · intro hconn ⟨I₀, I₁, hpart, hsplit⟩
    rcases (isPartition_iff I₀ I₁).mp hpart with ⟨hdisj, _, ⟨u, hu⟩, ⟨v, hv⟩⟩
    rcases hconn u v with ⟨p⟩
    have hstep : ∀ {x y : I} (q : K.oneSkeleton.Walk x y),
        x ∈ I₀ → y ∉ I₀ → ∃ a b, a ∈ I₀ ∧ b ∉ I₀ ∧ K.oneSkeleton.Adj a b := by
      intro x y q; induction q with
      | nil => exact fun hx hnx => absurd hx hnx
      | @cons x z y hadj _ ih =>
        exact fun hx hny => if hz : z ∈ I₀ then ih hz hny else ⟨x, z, hx, hz, hadj⟩
    rcases hstep p hu (fun h => hdisj.le_bot ⟨h, hv⟩) with ⟨a, b, ha, hnb, hadj⟩
    rcases hsplit {a, b} (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2 with h0 | h1
    · exact hnb (h0 (by simp))
    · exact hdisj.le_bot ⟨ha, h1 (by simp)⟩

private theorem minimalGen_iff_isTree_of_generates_iff_connected {I A : Type*} [Nontrivial I]
    {L : Set (I → A)}
    (hgen : ∀ K : PreAbstractSimplicialComplex I, Generates K L ↔ IsConnectedComplex K)
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K L ↔
      ∃ T : SimpleGraph I, T.IsTree ∧
        K = (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex := by
  have htc : ∀ {T : SimpleGraph I}, T.IsTree →
      IsConnectedComplex (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex :=
    fun hT => (isConnectedComplex_iff_connected_oneSkeleton _).mpr
      (by rw [oneSkeleton_graphComplex]; exact hT.connected)
  rw [minimalGen_iff]; constructor
  · rintro ⟨hKL, hmin⟩
    rcases ((isConnectedComplex_iff_connected_oneSkeleton K).mp ((hgen K).mp hKL)).exists_isTree_le
      with ⟨T, hTle, hT⟩
    exact ⟨T, hT, (hmin _ ((hgen _).mpr (htc hT))
      (graphComplex_le_of_le_oneSkeleton hT.connected hTle)).symm⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨(hgen _).mpr (htc hT), fun K' hK'gen hK'le => ?_⟩
    have hK'c := (isConnectedComplex_iff_connected_oneSkeleton K').mp ((hgen K').mp hK'gen)
    have hle : K'.oneSkeleton ≤ T := by
      have h := PreAbstractSimplicialComplex.oneSkeleton_mono hK'le
      rwa [oneSkeleton_graphComplex] at h
    exact le_antisymm hK'le (graphComplex_le_of_le_oneSkeleton hT.connected
      ((SimpleGraph.isTree_iff_minimal_connected.mp hT).le_of_le hK'c hle))

private theorem commComplex_le_graphComplex_of_local {V A B : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (f : (G.edgeSet → B) → (V → A))
    (hloc : ∀ i : V, ∀ x y : G.edgeSet → B,
      (∀ e : G.edgeSet, i ∈ (e : Sym2 V) → x e = y e) → f x i = f y i) :
    commComplex f ≤ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [commComplex_le_iff]; intro ⟨eVal, heMem⟩ hne
  induction eVal using Sym2.ind with
  | _ u v =>
    refine ((G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex.isRelLowerSet_faces
      (pair_mem_graphComplex_of_adj (G.mem_edgeSet.mp heMem))).2 (fun i hi => ?_) hne
    rcases (mem_inputWindow_iff_exists_diff f i _).mp ((mem_dualWindow_iff f _ i).mp hi) with
      ⟨x, y, hxy, hne_out⟩
    by_contra hiuv
    refine hne_out (hloc i x y fun e' hi' => hxy e' fun heq => ?_)
    subst heq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiuv
    exact (Sym2.mem_iff.mp hi').elim (fun h => hiuv.1 h) (fun h => hiuv.2 h)

private def AllIncidentAgree {V B : Type*} (T : SimpleGraph V) (x : T.edgeSet → B) (i : V) :
    Prop :=
  ∀ e₁ e₂ : T.edgeSet, i ∈ (e₁ : Sym2 V) → i ∈ (e₂ : Sym2 V) → x e₁ = x e₂

private theorem exists_incident_edge {V : Type*} [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) (i : V) : ∃ e : T.edgeSet, i ∈ (e : Sym2 V) := by
  rcases exists_ne i with ⟨v, hvi⟩; let p := hT.uniquePath i v
  exact ⟨⟨s(i, p.snd), T.mem_edgeSet.mpr (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hvi.symm))⟩,
    Sym2.mem_mk_left i p.snd⟩

private theorem exists_child_of_not_allIncidentAgree {V B : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) {x : T.edgeSet → B} {i : V} (h : ¬AllIncidentAgree T x i) :
    ∃ c : V, hT.IsChild o i c := by
  by_contra hno; push Not at hno; apply h; intro ⟨e₁Val, he₁⟩ ⟨e₂Val, he₂⟩ hi₁ hi₂
  have hother : ∀ {eVal : Sym2 V} (he : eVal ∈ T.edgeSet), i ∈ eVal →
      ∃ p : V, hT.IsChild o p i ∧ eVal = s(p, i) := fun {eVal} he hi => by
    induction eVal using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hi with rfl | rfl
      · exact ((hT.adj_iff_isChild_or_isChild (o := o)).mp (T.mem_edgeSet.mp he)).elim
          (fun hc => absurd hc (hno b)) (fun hp => ⟨b, hp, Sym2.eq_swap⟩)
      · exact ((hT.adj_iff_isChild_or_isChild (o := o)).mp (T.mem_edgeSet.mp he).symm).elim
          (fun hc => absurd hc (hno a)) (fun hp => ⟨a, hp, rfl⟩)
  rcases hother he₁ hi₁ with ⟨p₁, hp₁, hs₁⟩; rcases hother he₂ hi₂ with ⟨p₂, hp₂, hs₂⟩
  exact congrArg x (Subtype.ext (hs₁.trans (by rw [hp₁.unique_parent hp₂, ← hs₂])))

private theorem exists_deepest_disagreeing_vertex {V B : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) {x : T.edgeSet → B} (hnc : ∃ e₁ e₂ : T.edgeSet, x e₁ ≠ x e₂) :
    ∃ i : V, ¬AllIncidentAgree T x i ∧
      ∀ c : V, ∀ hc : hT.IsChild o i c, ∀ v ∈ hT.sector o c,
        AllIncidentAgree T x v ∧
        ∀ e : T.edgeSet, v ∈ (e : Sym2 V) → x e = x ⟨s(i, c), T.mem_edgeSet.mpr hc.adj⟩ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hex_bad : ∃ i : V, ¬AllIncidentAgree T x i := by
    by_contra hall; push Not at hall; rcases hnc with ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩, hne⟩
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ => induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hwalk : ∀ {a b : V} (p : T.Walk a b) (ea eb : T.edgeSet),
            a ∈ (ea : Sym2 V) → b ∈ (eb : Sym2 V) → x ea = x eb := fun p => by
          induction p with
          | nil => exact fun ea eb ha hb => hall _ ea eb ha hb
          | @cons a c b hadj _ ih =>
            intro ea eb ha hb; let eac : T.edgeSet := ⟨s(a, c), T.mem_edgeSet.mpr hadj⟩
            exact (hall a ea eac ha (Sym2.mem_mk_left a c)).trans
              (ih eac eb (Sym2.mem_mk_right a c) hb)
        exact hne (hwalk (hT.uniquePath u₁ u₂) ⟨s(u₁, v₁), he₁⟩ ⟨s(u₂, v₂), he₂⟩
          (Sym2.mem_mk_left u₁ v₁) (Sym2.mem_mk_left u₂ v₂))
  rcases hex_bad with ⟨v₀, hv₀⟩
  rcases Finset.exists_max_image (Finset.univ.filter fun v => ¬AllIncidentAgree T x v)
    (T.vertexLength o) ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩ with
    ⟨i, hi_mem, hi_max⟩
  refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun c hc => ?_⟩
  have hagree : ∀ v ∈ hT.sector o c, AllIncidentAgree T x v := fun v hv => by
    by_contra hv_bad; have := hi_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_bad⟩)
    have := hc.vertexLength_eq; have := hT.vertexLength_le_of_isAncestor hv; omega
  let eic : T.edgeSet := ⟨s(i, c), T.mem_edgeSet.mpr hc.adj⟩
  have hval : ∀ d : ℕ, ∀ v ∈ hT.sector o c, T.vertexLength o v = T.vertexLength o c + d →
      ∀ e : T.edgeSet, v ∈ (e : Sym2 V) → x e = x eic := by
    intro d; induction d with
    | zero =>
      intro v hv hlen e hev
      have hvc : v = c := by
        by_contra hne; have := hT.vertexLength_lt_of_isAncestor_ne hv (Ne.symm hne); omega
      subst hvc; exact hagree v hv e eic hev (Sym2.mem_mk_right i v)
    | succ d ih =>
      intro v hv hlen e hev
      have hvc : v ≠ c := by rintro rfl; omega
      have hvo : v ≠ o := by
        rintro rfl; have := hc.vertexLength_eq; have hle := hT.vertexLength_le_of_isAncestor hv
        rw [SimpleGraph.vertexLength_self] at hle; omega
      have hp_anc := ((hT.isAncestor_iff_eq_or_isAncestor_treeParent hvo).mp hv).resolve_left
        hvc.symm
      have := hT.vertexLength_treeParent_add_one hvo
      let epv : T.edgeSet := ⟨s(hT.treeParent o v, v), T.mem_edgeSet.mpr (hT.adj_treeParent hvo)⟩
      exact (hagree v hv e epv hev (Sym2.mem_mk_right _ v)).trans
        (ih (hT.treeParent o v) hp_anc (by omega) epv (Sym2.mem_mk_left _ v))
  intro v hv; have := hT.vertexLength_le_of_isAncestor hv
  exact ⟨hagree v hv, hval (T.vertexLength o v - T.vertexLength o c) v hv (by omega)⟩

private theorem generates_of_rootedTree_edgeRule {n : ℕ} {A : Type*} [Finite A]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (o : Fin n) (hn : 2 ≤ n) {L : Set (Fin n → A)}
    (cOf : ∀ i : Fin n, (∃ c, hT.IsChild o i c) → {c : Fin n // hT.IsChild o i c})
    (valOf : ∀ i : Fin n, (∃ c, hT.IsChild o i c) → {w : Fin n → A // w ∈ L} → A)
    (hclosed : ∀ (i : Fin n) (hch : ∃ c, hT.IsChild o i c) (w : {w : Fin n → A // w ∈ L})
      (y : Fin n → A),
      (∀ v ∈ hT.sector o (cOf i hch).1, y v = w.1 v) → y i = valOf i hch w → y ∈ L) :
    Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex L := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp at h⟩⟩
  let B := {w : Fin n → A // w ∈ L}
  have : Finite B := Subtype.finite; have : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let pickInc (i : Fin n) : T.edgeSet := Classical.choose (exists_incident_edge hT i)
  have hpickInc (i : Fin n) : i ∈ ((pickInc i) : Sym2 (Fin n)) :=
    Classical.choose_spec (exists_incident_edge hT i)
  let f : (T.edgeSet → B) → (Fin n → A) := fun x i =>
    if h : AllIncidentAgree T x i then (x (pickInc i)).1 i
    else let hch := exists_child_of_not_allIncidentAgree hT o h
         valOf i hch (x ⟨s(i, (cOf i hch).1), T.mem_edgeSet.mpr (cOf i hch).2.adj⟩)
  refine Generates.of_finite f ?_ ?_
  · rw [generatesFun_iff]; ext y; constructor
    · rintro ⟨x, rfl⟩
      by_cases hconst : ∀ e₁ e₂ : T.edgeSet, x e₁ = x e₂
      · rcases exists_incident_edge hT o with ⟨e₀, _⟩
        have hfx : f x = (x e₀).1 := funext fun i => by
          have hi : AllIncidentAgree T x i := fun e₁ e₂ _ _ => hconst e₁ e₂
          simp only [f, hi, ↓reduceDIte]; rw [hconst (pickInc i) e₀]
        rw [hfx]; exact (x e₀).2
      · push Not at hconst
        rcases exists_deepest_disagreeing_vertex hT o hconst with ⟨i, hi_bad, hdeep⟩
        let hch := exists_child_of_not_allIncidentAgree hT o hi_bad; let c := cOf i hch
        let eic : T.edgeSet := ⟨s(i, c.1), T.mem_edgeSet.mpr c.2.adj⟩
        refine hclosed i hch (x eic) (f x) (fun v hv => ?_)
          (by simp only [f, hi_bad, ↓reduceDIte, eic, c])
        have hdv := hdeep c.1 c.2 v hv
        simp only [f, hdv.1, ↓reduceDIte]; rw [hdv.2 (pickInc v) (hpickInc v)]
    · intro hy; refine ⟨fun _ => ⟨y, hy⟩, funext fun i => ?_⟩
      have hi : AllIncidentAgree T (fun _ => (⟨y, hy⟩ : B)) i := fun _ _ _ _ => rfl
      simp [f, hi]
  · intro _; refine commComplex_le_graphComplex_of_local f fun i x y hxy => ?_
    have hiff : AllIncidentAgree T x i ↔ AllIncidentAgree T y i :=
      ⟨fun hx e₁ e₂ h₁ h₂ => by rw [← hxy e₁ h₁, ← hxy e₂ h₂]; exact hx e₁ e₂ h₁ h₂,
       fun hy e₁ e₂ h₁ h₂ => by rw [hxy e₁ h₁, hxy e₂ h₂]; exact hy e₁ e₂ h₁ h₂⟩
    by_cases hx : AllIncidentAgree T x i
    · simp only [f, hx, hiff.mp hx, ↓reduceDIte]; rw [hxy (pickInc i) (hpickInc i)]
    · have hy : ¬AllIncidentAgree T y i := fun h => hx (hiff.mpr h)
      simp only [f, hx, hy, ↓reduceDIte]
      let c := cOf i (exists_child_of_not_allIncidentAgree hT o hx)
      rw [hxy ⟨s(i, c.1), T.mem_edgeSet.mpr c.2.adj⟩ (Sym2.mem_mk_left i c.1)]

private theorem exists_consec_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, i ≠ j ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) :=
  if h : i.1 + 1 < n then
    ⟨⟨i.1 + 1, h⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, Or.inr rfl⟩
  else ⟨⟨i.1 - 1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega,
    Or.inl (by dsimp; omega)⟩

end DefinitionsAndTreeEngine

section SufficientConditionAndIrreducibility

/-- Irreducibility of `Eq_n(A)` for `n ≥ 3` and `|A| ≥ 2` (`consecutive.tex:18, 30`). -/
theorem isIrreducibleLang_eqLang {n : ℕ} {A : Type*} (hn : 3 ≤ n) [Nontrivial A] :
    IsIrreducibleLang (eqLang n A) := by
  classical
  rw [isIrreducibleLang_iff]; rintro ⟨I₀, I₁, hpart, hprod⟩
  rcases (isPartition_iff I₀ I₁).mp hpart with ⟨hdisj, huniv, ⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  let alt : Fin n → A := fun i => if Even i.1 then a else b
  have halt_not : alt ∉ eqLang n A := by
    rintro ⟨i, hi, heq⟩; dsimp [alt] at heq
    by_cases he : Even i.1
    · have hne : ¬Even (i.1 + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      simp only [he, hne, ↓reduceIte] at heq; exact hab heq
    · have he1 : Even (i.1 + 1) := Nat.even_add_one.mpr he
      simp only [he, he1, ↓reduceIte] at heq; exact hab heq.symm
  have hproj : ∀ S : Set (Fin n), (∃ k : Fin n, k ∉ S) →
      alt ∘ Subtype.val ∈ projLang S (eqLang n A) := fun S ⟨k, hkS⟩ => by
    rw [mem_projLang_iff]; rcases exists_consec_ne (by omega) k with ⟨k', hkk', hk'c⟩
    refine ⟨Function.update alt k (alt k'), ?_, funext fun ⟨i, hi⟩ =>
      Function.update_of_ne (fun h => hkS (by rwa [← h])) _ _⟩
    have := k.isLt; have := k'.isLt
    rcases hk'c with h1 | h2
    · exact ⟨k', by omega, by rw [show (⟨k'.1 + 1, by omega⟩ : Fin n) = k from Fin.ext h1]
                              simp [Function.update_of_ne hkk'.symm]⟩
    · exact ⟨k, by omega, by rw [show (⟨k.1 + 1, by omega⟩ : Fin n) = k' from Fin.ext h2]
                             simp [Function.update_of_ne hkk'.symm]⟩
  rcases hprod _ (hproj I₀ ⟨k₁, fun h => hdisj.le_bot ⟨h, hk₁⟩⟩)
    _ (hproj I₁ ⟨k₀, fun h => hdisj.le_bot ⟨hk₀, h⟩⟩) with ⟨x, hxL, hx0, hx1⟩
  have hxalt : x = alt := funext fun i => (Set.eq_univ_iff_forall.mp huniv i).elim
    (fun hi0 => congrFun hx0 ⟨i, hi0⟩) (fun hi1 => congrFun hx1 ⟨i, hi1⟩)
  exact halt_not (hxalt ▸ hxL)

/-- Monotonicity of `Eq_n` generation along surjective alphabet maps (`consecutive.tex:32`). -/
theorem generates_eqLang_mono_card {n : ℕ} {A A' : Type*}
    {K : PreAbstractSimplicialComplex (Fin n)} {φ : A' → A} (hφ : Function.Surjective φ)
    (hgen : Generates K (eqLang n A')) :
    Generates K (eqLang n A) := by
  rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, hJ, f, hf, hK⟩; rw [generatesFun_iff] at hf
  let g : (J → B) → (Fin n → A) := fun x i => φ (f x i)
  refine Generates.of_finite g ?_ ?_
  · rw [generatesFun_iff]; ext w; constructor
    · rintro ⟨x, rfl⟩
      rcases (hf ▸ Set.mem_range_self x : f x ∈ eqLang n A') with ⟨i, hi, heq⟩
      exact ⟨i, hi, congrArg φ heq⟩
    · rintro ⟨i, hi, heq⟩; choose s hs using hφ
      rcases (hf.symm ▸ ⟨i, hi, congrArg s heq⟩ : (fun k => s (w k)) ∈ Set.range f) with ⟨x, hx⟩
      exact ⟨x, funext fun k => by change φ (f x k) = w k; rw [hx]; exact hs (w k)⟩
  · intro instJ S hS; obtain rfl := Subsingleton.elim instJ hJ; apply hK
    rcases (mem_commComplex_iff g S).mp hS with ⟨hSne, j, hj⟩
    refine (mem_commComplex_iff f S).mpr ⟨hSne, j, (mem_jointInputWindow_iff f S j).mpr fun i hi =>
      ?_⟩
    exact inputWindow_subset_of_determines ((determines_iff g i _).mpr fun x y hxy =>
      congrArg φ ((determines_iff f i _).mp (determines_inputWindow f i) x y hxy))
      ((mem_jointInputWindow_iff g S j).mp hj i hi)

/-- Cardinality form of alphabet monotonicity (`consecutive.tex:32`): if `|A| ≤ |A'|` and `K`
generates `Eq_n(A')`, then `K` generates `Eq_n(A)`. -/
theorem generates_eqLang_of_card_le {n : ℕ} {A A' : Type*} [Fintype A] [Fintype A']
    {K : PreAbstractSimplicialComplex (Fin n)} (hcard : Fintype.card A ≤ Fintype.card A')
    (hgen : Generates K (eqLang n A')) :
    Generates K (eqLang n A) := by
  by_cases hA : Nonempty A
  · rcases hA with ⟨a₀⟩
    let eA := (Fintype.equivFin A).symm; let eA' := Fintype.equivFin A'
    let φ : A' → A := fun x =>
      if hx : (eA' x).1 < Fintype.card A then eA ⟨(eA' x).1, hx⟩ else a₀
    refine generates_eqLang_mono_card (φ := φ) (fun a => ?_) hgen
    let m : Fin (Fintype.card A') := ⟨(eA.symm a).1, lt_of_lt_of_le (eA.symm a).isLt hcard⟩
    exact ⟨eA'.symm m, by simp [φ, m]⟩
  · rw [not_nonempty_iff] at hA
    have hem : eqLang n A = ∅ := Set.ext fun w =>
      ⟨fun ⟨i, _, _⟩ => isEmptyElim (w i), False.elim⟩
    rw [hem]; exact generates_empty K

/-- Proposition (`consecutive.tex:92-97`, ): if `T` is a rooted spanning
tree on `Fin n` in which every non-leaf `i` has a strict descendant consecutive with `i`, then
`T` generates `Eq_n(A)` for every finite alphabet `A`. -/
theorem generates_eqLang_of_rootedTree_descendant {n : ℕ} {A : Type*} [Finite A]
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (o : Fin n)
    (hdesc : ∀ i : Fin n, (∃ c, hT.IsChild o i c) →
      ∃ j : Fin n, hT.IsAncestor o i j ∧ i ≠ j ∧ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) :
    Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang n A) := by
  classical
  rcases (eqLang n A).eq_empty_or_nonempty with hem | hLne
  · rw [hem]; exact generates_empty _
  have hn2 : 2 ≤ n := by rcases hLne with ⟨_, i, hi, _⟩; omega
  let cOf (i : Fin n) (hch : ∃ c, hT.IsChild o i c) : {c : Fin n // hT.IsChild o i c} :=
    let j := Classical.choose (hdesc i hch); let hj := Classical.choose_spec (hdesc i hch)
    let huc := (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := i) (v := j)).mp
      ⟨hj.1, hj.2.1.symm⟩
    ⟨Classical.choose huc, (Classical.choose_spec huc).1.1⟩
  refine generates_of_rootedTree_edgeRule hT o hn2 cOf
    (fun i hch w => w.1 (Classical.choose (hdesc i hch))) ?_
  intro i hch w y hsec hyi
  set j := Classical.choose (hdesc i hch); have hj := Classical.choose_spec (hdesc i hch)
  have hj_mem : j ∈ hT.sector o (cOf i hch).1 := (Classical.choose_spec
    ((hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := i) (v := j)).mp
      ⟨hj.1, hj.2.1.symm⟩)).1.2
  have heq : y i = y j := hyi.trans (hsec j hj_mem).symm
  have := i.isLt; have := j.isLt
  rcases hj.2.2 with hji | hij
  · exact ⟨j, by omega, by rw [show (⟨j.1 + 1, by omega⟩ : Fin n) = i from Fin.ext hji, heq]⟩
  · exact ⟨i, by omega, by rw [show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext hij, heq]⟩

private theorem generates_of_star {n : ℕ} {A : Type*} [Finite A] (hn : 2 ≤ n)
    {T : SimpleGraph (Fin n)} (hT : T.IsTree) (o : Fin n) (ho : ∀ v, v ≠ o → T.Adj o v) :
    Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang n A) := by
  refine generates_eqLang_of_rootedTree_descendant hT o fun i ⟨c, hc⟩ => ?_
  have hio : i = o := by
    by_contra hne
    have h1 : hT.IsChild o o i := ⟨ho i hne, hT.isAncestor_root o i⟩
    have h2 : hT.IsChild o o c := ⟨ho c hc.ne_root, hT.isAncestor_root o c⟩
    have := hc.vertexLength_eq; have := h1.vertexLength_eq; have := h2.vertexLength_eq; omega
  subst hio; rcases exists_consec_ne hn i with ⟨j, hne, hcon⟩
  exact ⟨j, hT.isAncestor_root i j, hne, hcon⟩

end SufficientConditionAndIrreducibility

section BinaryAndLengthThree

/-- Parity characterization of `Eq_n(Bool)` (`consecutive.tex:18`): `w ∈ Eq_n(Bool)` iff there
exist `i, j : Fin n` with `(w i == w j) = decide (Odd (i.1 + j.1))`. -/
theorem mem_eqLang_bool_iff {n : ℕ} (w : Fin n → Bool) :
    w ∈ eqLang n Bool ↔ ∃ i j : Fin n, (w i == w j) = decide (Odd (i.1 + j.1)) := by
  constructor
  · rintro ⟨i, hi, heq⟩; exact ⟨i, ⟨i.1 + 1, hi⟩, by simp [heq]⟩
  · rintro ⟨i, j, hij⟩; by_contra hnot
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have halt : ∀ k : ℕ, (hk : k < n) → w ⟨k, hk⟩ = Bool.xor (w ⟨0, h0⟩) (decide (Odd k)) := by
      intro k; induction k with
      | zero => intro hk; simp [Nat.not_odd_zero]
      | succ k ih =>
        intro hk
        have hkne : w ⟨k, by omega⟩ ≠ w ⟨k + 1, hk⟩ := fun h => hnot ⟨⟨k, by omega⟩, hk, h⟩
        have hih := ih (by omega)
        cases h0v : w ⟨0, h0⟩ <;> cases hkv : w ⟨k + 1, hk⟩ <;> by_cases ho : Odd k <;>
          simp_all [Nat.odd_add_one]
    have hsum : Odd (i.1 + j.1) ↔ (Odd i.1 ↔ ¬Odd j.1) := by
      rw [Nat.odd_add, Nat.not_odd_iff_even]
    change (w ⟨i.1, i.isLt⟩ == w ⟨j.1, j.isLt⟩) = decide (Odd (i.1 + j.1)) at hij
    rw [halt i.1 i.isLt, halt j.1 j.isLt] at hij
    cases h0v : w ⟨0, h0⟩ <;> by_cases hoi : Odd i.1 <;> by_cases hoj : Odd j.1 <;>
      simp [h0v, hoi, hoj, hsum] at hij

/-- Proposition (`consecutive.tex:14-23`, ): for `|A| = 2` and `n ≥ 3`,
a complex `K` generates `Eq_n(A)` iff `K` is connected. -/
theorem generates_eqLang_bool_iff {n : ℕ} {A : Type*} [Fintype A] (hA : Fintype.card A = 2)
    (hn : 3 ≤ n) (K : PreAbstractSimplicialComplex (Fin n)) :
    Generates K (eqLang n A) ↔ IsConnectedComplex K := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp at h⟩⟩
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨(isIrreducibleLang_iff_forall_generates_isConnected (eqLang n A)).mp
      (isIrreducibleLang_eqLang hn) K, fun hconn => ?_⟩
  rcases ((isConnectedComplex_iff_connected_oneSkeleton K).mp hconn).exists_isTree_le with
    ⟨T, hTle, hT⟩
  let o : Fin n := ⟨0, by omega⟩
  let cOf (i : Fin n) (hch : ∃ c, hT.IsChild o i c) : {c : Fin n // hT.IsChild o i c} :=
    ⟨Classical.choose hch, Classical.choose_spec hch⟩
  have hTbool : Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex
      (eqLang n Bool) := by
    refine generates_of_rootedTree_edgeRule hT o (by omega) cOf
      (fun i hch w => if Odd (i.1 + (cOf i hch).1.1) then w.1 (cOf i hch).1
        else !(w.1 (cOf i hch).1)) fun i hch w y hsec hyi => (mem_eqLang_bool_iff y).mpr
          ⟨i, (cOf i hch).1, ?_⟩
    rw [hyi, hsec (cOf i hch).1 (hT.self_mem_sector o _)]
    by_cases ho : Odd (i.1 + (cOf i hch).1.1)
    · simp [ho]
    · cases w.1 (cOf i hch).1 <;> simp [ho]
  exact (generates_eqLang_of_card_le (A' := Bool) (by simp [hA]) hTbool).mono
    (graphComplex_le_of_le_oneSkeleton hT.connected hTle)

/-- Proposition (`consecutive.tex:14-23`, ): for `|A| = 2` and `n ≥ 3`,
the minimal complexes generating `Eq_n(A)` are precisely the spanning trees. -/
theorem minimalGen_eqLang_bool_iff {n : ℕ} {A : Type*} [Fintype A] (hA : Fintype.card A = 2)
    (hn : 3 ≤ n) (K : PreAbstractSimplicialComplex (Fin n)) :
    MinimalGen K (eqLang n A) ↔
      ∃ T : SimpleGraph (Fin n), T.IsTree ∧
        K = (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; simp at h⟩⟩
  exact minimalGen_iff_isTree_of_generates_iff_connected
    (fun K' => generates_eqLang_bool_iff hA hn K') K

/-- Length-`3` characterization (`consecutive.tex:30`): for `n = 3` and `|A| ≥ 2`, a complex `K`
generates `Eq_3(A)` iff `K` is connected. -/
theorem generates_eqLang_three_iff {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A)
    (K : PreAbstractSimplicialComplex (Fin 3)) :
    Generates K (eqLang 3 A) ↔ IsConnectedComplex K := by
  classical
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨(isIrreducibleLang_iff_forall_generates_isConnected (eqLang 3 A)).mp
      (isIrreducibleLang_eqLang (by omega)) K, fun hconn => ?_⟩
  rcases ((isConnectedComplex_iff_connected_oneSkeleton K).mp hconn).exists_isTree_le with
    ⟨T, hTle, hT⟩
  have hdeg2 : ∀ v : Fin 3, T.degree v ≤ 2 := fun v => by
    have hle := Finset.card_le_card (s := T.neighborFinset v) (t := Finset.univ.erase v)
      fun u hu => Finset.mem_erase.mpr
        ⟨((SimpleGraph.mem_neighborFinset T v u).mp hu).ne', Finset.mem_univ u⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle; simpa using hle
  rcases hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2 with ⟨e⟩
  let one : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
  refine (generates_of_star (by omega) hT (e.symm one) fun v hv => ?_).mono
    (graphComplex_le_of_le_oneSkeleton hT.connected hTle)
  have hne : (e v).1 ≠ 1 := fun h =>
    hv (by rw [← e.symm_apply_apply v]; exact congrArg e.symm (Fin.ext h))
  have hlt : (e v).1 < 3 := by simpa using (e v).isLt
  simpa using (e.symm.map_rel_iff.mpr (show (pathGraph (Fintype.card (Fin 3))).Adj one (e v) by
    rw [SimpleGraph.pathGraph_adj]; dsimp [one]; omega))

/-- Length-`3` minimal generating complexes (`consecutive.tex:30`): for `n = 3` and `|A| ≥ 2`, the
minimal complexes generating `Eq_3(A)` are precisely the spanning trees on `Fin 3`. -/
theorem minimalGen_eqLang_three_iff {A : Type*} [Fintype A] (hA : 2 ≤ Fintype.card A)
    (K : PreAbstractSimplicialComplex (Fin 3)) :
    MinimalGen K (eqLang 3 A) ↔
      ∃ T : SimpleGraph (Fin 3), T.IsTree ∧
        K = (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex :=
  minimalGen_iff_isTree_of_generates_iff_connected
    (fun K' => generates_eqLang_three_iff hA K') K

end BinaryAndLengthThree

section CounterexamplesAndGraph2

private theorem exists_three_distinct {A : Type*} [Fintype A] (hA : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  let e := (Fintype.equivFin A).symm
  refine ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
    (intro h; have := e.injective h; simp at this)

private theorem disjoint_inputWindow_of_not_adj {ι J A B : Type*} [Fintype J]
    {G : SimpleGraph ι} {f : (J → B) → (ι → A)}
    (hK : commComplex f ≤ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex)
    {u v : ι} (huv : u ≠ v) (hnadj : ¬G.Adj u v) :
    Disjoint (inputWindow f u) (inputWindow f v) := by
  classical
  rw [Finset.disjoint_left]; intro j hju hjv
  have hface : ({u, v} : Finset ι) ∈ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex :=
    hK ((mem_commComplex_iff f _).mpr ⟨Finset.insert_nonempty u {v}, j,
      (mem_jointInputWindow_iff f _ j).mpr fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption⟩)
  exact hnadj (((mem_graphComplex_iff G _).mp hface).2.1 (Finset.mem_insert_self u {v})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv)

private theorem eval_splice_in {ι J A B : Type*} [Fintype J] [DecidableEq J]
    (f : (J → B) → (ι → A)) (i : ι) (x y : J → B) :
    f (fun j => if j ∈ inputWindow f i then x j else y j) i = f x i :=
  (determines_iff f i _).mp (determines_inputWindow f i) _ _ fun _ hj => by
    simp [Finset.mem_coe.mp hj]

private theorem eval_splice_disj {ι J A B : Type*} [Fintype J] [DecidableEq J]
    (f : (J → B) → (ι → A)) {W : Finset J} {i : ι} (hdisj : Disjoint W (inputWindow f i))
    (x y : J → B) :
    f (fun j => if j ∈ W then x j else y j) i = f y i :=
  (determines_iff f i _).mp (determines_inputWindow f i) _ _ fun _ hj => by
    simp [Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp hj)]

private def mkFin4Graph (e₁ e₂ e₃ : Fin 4 × Fin 4) : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u = e₁.1 ∧ v = e₁.2) ∨ (u = e₁.2 ∧ v = e₁.1) ∨
    (u = e₂.1 ∧ v = e₂.2) ∨ (u = e₂.2 ∧ v = e₂.1) ∨ (u = e₃.1 ∧ v = e₃.2) ∨ (u = e₃.2 ∧ v = e₃.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem isTree_of_path4_iso {G : SimpleGraph (Fin 4)} (e : Fin 4 ≃ Fin 4)
    (he : ∀ u v : Fin 4, G.Adj (e u) (e v) ↔ (pathGraph 4).Adj u v) : G.IsTree :=
  (SimpleGraph.Iso.isTree_iff { toEquiv := e, map_rel_iff' := he _ _ }).mp
    (SimpleGraph.isTree_pathGraph_add_one 3)

/-- First counterexample tree on `Fin 4` (`consecutive.tex:41-55`, `fig_ex1`): edges
`{0, 2}, {0, 3}, {1, 3}` (path `2 - 0 - 3 - 1`). -/
def treeEx1 : SimpleGraph (Fin 4) := mkFin4Graph (0, 2) (0, 3) (1, 3)

theorem isTree_treeEx1 : treeEx1.IsTree :=
  isTree_of_path4_iso ⟨![2, 0, 3, 1], ![1, 3, 0, 2], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩ fun u v => by
    dsimp [treeEx1, mkFin4Graph]; rw [SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Proposition (`consecutive.tex:38-60`, ): `treeEx1` does not generate
`Eq_4(A)` when `|A| ≥ 3`. -/
theorem prop_tree1 {A : Type*} [Fintype A] (hA : 3 ≤ Fintype.card A) :
    ¬Generates (treeEx1.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang 4 A) := by
  classical
  intro hgen; rcases exists_three_distinct hA with ⟨a, b, c, hab, hbc, hac⟩
  rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, _, f, hf, hK⟩; rw [generatesFun_iff] at hf
  rcases (hf.symm ▸ (eqLang4_iff _).mpr (Or.inr (Or.inl rfl)) : ![b, a, a, c] ∈ Set.range f) with
    ⟨u, hu⟩
  rcases (hf.symm ▸ (eqLang4_iff _).mpr (Or.inl rfl) : ![b, b, b, b] ∈ Set.range f) with ⟨ux, hux⟩
  rcases (hf.symm ▸ (eqLang4_iff _).mpr (Or.inl rfl) : ![c, c, c, c] ∈ Set.range f) with ⟨uz, huz⟩
  have hW21 := disjoint_inputWindow_of_not_adj hK (u := 2) (v := 1) (by decide)
    (by dsimp [treeEx1, mkFin4Graph]; decide)
  have hW23 := disjoint_inputWindow_of_not_adj hK (u := 2) (v := 3) (by decide)
    (by dsimp [treeEx1, mkFin4Graph]; decide)
  have hW10 := disjoint_inputWindow_of_not_adj hK (u := 1) (v := 0) (by decide)
    (by dsimp [treeEx1, mkFin4Graph]; decide)
  let u' : J → B := fun j => if j ∈ inputWindow f 2 then ux j else u j
  let u'' : J → B := fun j => if j ∈ inputWindow f 1 then uz j else u j
  let u''' : J → B := fun j => if j ∈ inputWindow f 2 then ux j else u'' j
  have hu'2 : f u' 2 = b := (eval_splice_in f 2 ux u).trans (congrFun hux 2)
  have hu'1 : f u' 1 = a := (eval_splice_disj f hW21 ux u).trans (congrFun hu 1)
  have hu'3 : f u' 3 = c := (eval_splice_disj f hW23 ux u).trans (congrFun hu 3)
  have hu'0 : f u' 0 = a := by
    rcases (eqLang4_iff (f u')).mp (hf ▸ Set.mem_range_self u') with h | h | h <;> simp_all
  have hu''1 : f u'' 1 = c := (eval_splice_in f 1 uz u).trans (congrFun huz 1)
  have hu''0 : f u'' 0 = b := (eval_splice_disj f hW10 uz u).trans (congrFun hu 0)
  have hu''2 : f u'' 2 = a := (eval_splice_disj f hW21.symm uz u).trans (congrFun hu 2)
  have hu''3 : f u'' 3 = a := by
    rcases (eqLang4_iff (f u'')).mp (hf ▸ Set.mem_range_self u'') with h | h | h <;> simp_all
  have hu'''0 : f u''' 0 = a := ((determines_iff f 0 _).mp (determines_inputWindow f 0) u''' u'
    fun j hj => by
      have hj1 := Finset.disjoint_right.mp hW10 (Finset.mem_coe.mp hj)
      by_cases hj2 : j ∈ inputWindow f 2 <;> simp [u''', u'', u', hj2, hj1]).trans hu'0
  have hu'''1 : f u''' 1 = c := (eval_splice_disj f hW21 ux u'').trans hu''1
  have hu'''2 : f u''' 2 = b := (eval_splice_in f 2 ux u'').trans (congrFun hux 2)
  have hu'''3 : f u''' 3 = a := (eval_splice_disj f hW23 ux u'').trans hu''3
  rcases (eqLang4_iff (f u''')).mp (hf ▸ Set.mem_range_self u''') with h | h | h <;>
    simp_all [hab.symm]

/-- Second counterexample tree on `Fin 4` (`consecutive.tex:66-80`, `fig_ex2`): edges
`{0, 1}, {0, 2}, {1, 3}` (path `2 - 0 - 1 - 3`). -/
def treeEx2 : SimpleGraph (Fin 4) := mkFin4Graph (0, 1) (0, 2) (1, 3)

theorem isTree_treeEx2 : treeEx2.IsTree :=
  isTree_of_path4_iso ⟨![2, 0, 1, 3], ![1, 2, 0, 3], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩ fun u v => by
    dsimp [treeEx2, mkFin4Graph]; rw [SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Proposition (`consecutive.tex:63-85`, ): `treeEx2` does not generate
`Eq_4(A)` when `|A| ≥ 3`. -/
theorem prop_tree2 {A : Type*} [Fintype A] (hA : 3 ≤ Fintype.card A) :
    ¬Generates (treeEx2.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang 4 A) := by
  classical
  intro hgen; rcases exists_three_distinct hA with ⟨a, b, c, hab, hbc, hac⟩
  rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, _, f, hf, hK⟩; rw [generatesFun_iff] at hf
  rcases (hf.symm ▸ (eqLang4_iff _).mpr (Or.inr (Or.inr rfl)) : ![a, b, a, a] ∈ Set.range f) with
    ⟨u, hu⟩
  rcases (hf.symm ▸ (eqLang4_iff _).mpr (Or.inl rfl) : ![c, c, c, c] ∈ Set.range f) with ⟨ux, hux⟩
  rcases (hf.symm ▸ (eqLang4_iff _).mpr (Or.inl rfl) : ![b, b, b, b] ∈ Set.range f) with ⟨uz, huz⟩
  have hW21 := disjoint_inputWindow_of_not_adj hK (u := 2) (v := 1) (by decide)
    (by dsimp [treeEx2, mkFin4Graph]; decide)
  have hW23 := disjoint_inputWindow_of_not_adj hK (u := 2) (v := 3) (by decide)
    (by dsimp [treeEx2, mkFin4Graph]; decide)
  have hW30 := disjoint_inputWindow_of_not_adj hK (u := 3) (v := 0) (by decide)
    (by dsimp [treeEx2, mkFin4Graph]; decide)
  let u' : J → B := fun j => if j ∈ inputWindow f 2 then ux j else u j
  let u'' : J → B := fun j => if j ∈ inputWindow f 3 then uz j else u j
  let u''' : J → B := fun j => if j ∈ inputWindow f 2 then ux j else u'' j
  have hu'2 : f u' 2 = c := (eval_splice_in f 2 ux u).trans (congrFun hux 2)
  have hu'1 : f u' 1 = b := (eval_splice_disj f hW21 ux u).trans (congrFun hu 1)
  have hu'3 : f u' 3 = a := (eval_splice_disj f hW23 ux u).trans (congrFun hu 3)
  have hu'0 : f u' 0 = b := by
    rcases (eqLang4_iff (f u')).mp (hf ▸ Set.mem_range_self u') with h | h | h <;> simp_all
  have hu''3 : f u'' 3 = b := (eval_splice_in f 3 uz u).trans (congrFun huz 3)
  have hu''0 : f u'' 0 = a := (eval_splice_disj f hW30 uz u).trans (congrFun hu 0)
  have hu''2 : f u'' 2 = a := (eval_splice_disj f hW23.symm uz u).trans (congrFun hu 2)
  have hu''1 : f u'' 1 = a := by
    rcases (eqLang4_iff (f u'')).mp (hf ▸ Set.mem_range_self u'') with h | h | h <;> simp_all
  have hu'''0 : f u''' 0 = b := ((determines_iff f 0 _).mp (determines_inputWindow f 0) u''' u'
    fun j hj => by
      have hj3 := Finset.disjoint_right.mp hW30 (Finset.mem_coe.mp hj)
      by_cases hj2 : j ∈ inputWindow f 2 <;> simp [u''', u'', u', hj2, hj3]).trans hu'0
  have hu'''1 : f u''' 1 = a := (eval_splice_disj f hW21 ux u'').trans hu''1
  have hu'''2 : f u''' 2 = c := (eval_splice_in f 2 ux u'').trans (congrFun hux 2)
  have hu'''3 : f u''' 3 = b := (eval_splice_disj f hW23 ux u'').trans hu''3
  rcases (eqLang4_iff (f u''')).mp (hf ▸ Set.mem_range_self u''') with h | h | h <;>
    simp_all [hab.symm]

/-- The `4`-vertex tree from Figure `fig_graph2` (`consecutive.tex:104-119`): edges
`{0, 2}, {1, 2}, {1, 3}` (path `0 - 2 - 1 - 3`). -/
def treeGraph2 : SimpleGraph (Fin 4) := mkFin4Graph (0, 2) (1, 2) (1, 3)

theorem isTree_treeGraph2 : treeGraph2.IsTree :=
  isTree_of_path4_iso ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩ fun u v => by
    dsimp [treeGraph2, mkFin4Graph]; rw [SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Proposition (`consecutive.tex:101-167`, `fig_graph2`): `treeGraph2` generates `Eq_4(A)` for
every finite alphabet `A`. -/
theorem generates_treeGraph2 {A : Type*} [Finite A] :
    Generates (treeGraph2.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex
      (eqLang 4 A) := by
  classical
  let f : (Fin 3 → A × A × Bool) → (Fin 4 → A) := fun inp i =>
    match i with
    | 0 => (inp 0).1
    | 1 => if !(inp 1).2.2 then (if (inp 1).2.1 = (inp 2).1 then (inp 1).1 else (inp 1).2.1)
           else (inp 1).1
    | 2 => if (inp 1).2.2 then (if (inp 1).1 = (inp 0).1 then (inp 1).2.1 else (inp 1).1)
           else (inp 1).2.1
    | 3 => (inp 2).1
  refine Generates.of_finite f ?_ ?_
  · rw [generatesFun_iff]; ext s; rw [eqLang4_iff]; constructor
    · rintro ⟨inp, rfl⟩
      cases hw : (inp 1).2.2
      · by_cases hvz : (inp 1).2.1 = (inp 2).1 <;> simp [f, hw, hvz]
      · by_cases hux : (inp 1).1 = (inp 0).1 <;> simp [f, hw, hux]
    · rintro (heq | heq | heq)
      · exact ⟨![(s 0, s 0, false), (s 1, s 2, true), (s 3, s 3, false)],
          funext fun k => by fin_cases k <;> simp [f, heq.symm]⟩
      · exact ⟨![(s 0, s 0, false), (s 1, s 2, false), (s 3, s 3, false)],
          funext fun k => by fin_cases k <;> by_cases h : s 2 = s 3 <;> simp [f, heq, h]⟩
      · exact ⟨![(s 0, s 0, false), (s 1, s 2, false), (s 3, s 3, false)],
          funext fun k => by fin_cases k <;> simp [f, heq]⟩
  · intro _; rw [commComplex_le_iff]; intro j hjne
    have hsub : ∀ {u v : Fin 4}, treeGraph2.Adj u v →
        (∀ i : Fin 4, i ≠ u → i ≠ v →
          ∀ x y : Fin 3 → A × A × Bool, (∀ k ≠ j, x k = y k) → f x i = f y i) →
        dualWindow f j ∈ (treeGraph2.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex :=
      fun {u v} hadj hind =>
        ((treeGraph2.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex.isRelLowerSet_faces
          (pair_mem_graphComplex_of_adj hadj)).2 (fun i hi => by
            by_contra hiu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiu
            rcases (mem_inputWindow_iff_exists_diff f i j).mp ((mem_dualWindow_iff f j i).mp hi)
              with ⟨x, y, hxy, hne⟩
            exact hne (hind i hiu.1 hiu.2 x y hxy)) hjne
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by
      rcases j with ⟨_ | _ | _ | _, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    rcases hj3 with rfl | rfl | rfl
    · refine hsub (u := 0) (v := 2) (by dsimp [treeGraph2, mkFin4Graph]; decide)
        fun i h0 h2 x y h => ?_
      have h1 : x 1 = y 1 := h 1 (by decide)
      have h2' : x 2 = y 2 := h 2 (by decide)
      fin_cases i
      · exact absurd rfl h0
      · dsimp [f]; rw [h1, h2']
      · exact absurd rfl h2
      · dsimp [f]; rw [h2']
    · refine hsub (u := 1) (v := 2) (by dsimp [treeGraph2, mkFin4Graph]; decide)
        fun i h1 h2 x y h => ?_
      have h0 : x 0 = y 0 := h 0 (by decide)
      have h2' : x 2 = y 2 := h 2 (by decide)
      fin_cases i
      · dsimp [f]; rw [h0]
      · exact absurd rfl h1
      · exact absurd rfl h2
      · dsimp [f]; rw [h2']
    · refine hsub (u := 1) (v := 3) (by dsimp [treeGraph2, mkFin4Graph]; decide)
        fun i h1 h3 x y h => ?_
      have h0 : x 0 = y 0 := h 0 (by decide)
      have h1' : x 1 = y 1 := h 1 (by decide)
      fin_cases i
      · dsimp [f]; rw [h0]
      · exact absurd rfl h1
      · dsimp [f]; rw [h0, h1']
      · exact absurd rfl h3

end CounterexamplesAndGraph2

section Fin4Classification

/-- Order-reversing involution `i ↦ 3 - i` on `Fin 4` (`consecutive.tex:36`). -/
def revFin4 : Equiv.Perm (Fin 4) where
  toFun i := ⟨3 - i.1, by omega⟩
  invFun i := ⟨3 - i.1, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem generates_of_comap_revFin4 {A : Type*} (H : SimpleGraph (Fin 4))
    (hgen : Generates ((H.comap revFin4).cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex
      (eqLang 4 A)) :
    Generates (H.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang 4 A) := by
  have hinv : ∀ i : Fin 4, revFin4 (revFin4 i) = i := fun i => by fin_cases i <;> rfl
  have hlang : ∀ w : Fin 4 → A, w ∈ eqLang 4 A → (fun i => w (revFin4 i)) ∈ eqLang 4 A :=
    fun w hw => (eqLang4_iff _).mpr <| ((eqLang4_iff w).mp hw).elim
      (fun h => Or.inr (Or.inr h.symm)) fun h => h.elim (fun h => Or.inr (Or.inl h.symm))
        (fun h => Or.inl h.symm)
  rw [generates_iff] at hgen
  rcases hgen with ⟨B, J, _, hJ, f, hf, hK⟩; rw [generatesFun_iff] at hf
  let g : (J → B) → (Fin 4 → A) := fun x i => f x (revFin4 i)
  refine Generates.of_finite g ?_ ?_
  · rw [generatesFun_iff]; ext w; constructor
    · rintro ⟨x, rfl⟩; exact hlang (f x) (hf ▸ Set.mem_range_self x)
    · intro hw
      rcases (hf.symm ▸ hlang w hw : (fun i => w (revFin4 i)) ∈ Set.range f) with ⟨x, hx⟩
      exact ⟨x, funext fun i => by change f x (revFin4 i) = w i; rw [hx]; dsimp; rw [hinv]⟩
  · intro instJ S hS; obtain rfl := Subsingleton.elim instJ hJ
    change S ∈ (H.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex
    rw [mem_graphComplex_iff]; rcases (mem_commComplex_iff g S).mp hS with ⟨hSne, j, hj⟩
    let S' : Finset (Fin 4) := S.map revFin4.toEmbedding
    have hS'face : S' ∈
        ((H.comap revFin4).cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex :=
      hK ((mem_commComplex_iff f S').mpr ⟨hSne.map, j, (mem_jointInputWindow_iff f S' j).mpr
        fun i hi => by
          rcases Finset.mem_map.mp hi with ⟨k, hkS, rfl⟩
          exact inputWindow_subset_of_determines ((determines_iff g k _).mpr fun x y hxy =>
            (determines_iff f (revFin4 k) _).mp (determines_inputWindow f (revFin4 k)) x y hxy)
            ((mem_jointInputWindow_iff g S j).mp hj k hkS)⟩)
    rw [mem_graphComplex_iff] at hS'face
    refine ⟨hSne, fun u hu v hv huv => ?_, by simpa [S'] using hS'face.2.2⟩
    have hadj := hS'face.2.1 (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      (Finset.mem_map.mpr ⟨v, hv, rfl⟩) (fun h => huv (revFin4.injective h))
    simpa [SimpleGraph.comap_adj, hinv] using hadj

private theorem generates_of_path4_iso_consec {A : Type*} [Finite A]
    {T : SimpleGraph (Fin 4)} (hT : T.IsTree) (e : T ≃g pathGraph 4)
    (hconsec : (e.symm 0).1 + 1 = (e.symm 1).1 ∨ (e.symm 1).1 + 1 = (e.symm 0).1) :
    Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang 4 A) := by
  let v₀ := e.symm 0; let v₁ := e.symm 1; let v₂ := e.symm 2
  have ha01 : T.Adj v₀ v₁ := e.symm.map_rel_iff.mpr (by rw [SimpleGraph.pathGraph_adj]; decide)
  have ha12 : T.Adj v₁ v₂ := e.symm.map_rel_iff.mpr (by rw [SimpleGraph.pathGraph_adj]; decide)
  have hpar0 : hT.IsChild v₂ v₁ v₀ := ⟨ha01.symm, by
    let p : T.Walk v₂ v₀ := SimpleGraph.Walk.cons ha12.symm (SimpleGraph.Walk.cons ha01.symm .nil)
    have hp : p.IsPath := SimpleGraph.Walk.IsPath.cons
      (SimpleGraph.Walk.IsPath.cons .nil (by simp [v₀, v₁])) (by simp [v₀, v₁, v₂])
    rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp]; simp [p]⟩
  refine generates_eqLang_of_rootedTree_descendant hT v₂ fun i ⟨c, hc⟩ => ?_
  have hadj_e : (pathGraph 4).Adj (e i) (e c) := e.map_rel_iff.mpr hc.adj
  rw [SimpleGraph.pathGraph_adj] at hadj_e; have := (e c).isLt
  generalize hei : e i = k at hadj_e
  fin_cases k <;> dsimp at hei hadj_e
  · exfalso
    have hi0 : i = v₀ := by rw [← e.symm_apply_apply i, hei]
    have hc1 : c = v₁ := by rw [← e.symm_apply_apply c]; exact congrArg e.symm (Fin.ext (by omega))
    rw [hi0, hc1] at hc; have := hc.vertexLength_eq; have := hpar0.vertexLength_eq; omega
  · rw [show i = v₁ by rw [← e.symm_apply_apply i, hei]]
    exact ⟨v₀, hpar0.isAncestor, ha01.ne.symm, hconsec⟩
  · rw [show i = v₂ by rw [← e.symm_apply_apply i, hei]]
    rcases exists_consec_ne (by omega) v₂ with ⟨j, hjne, hjc⟩
    exact ⟨j, hT.isAncestor_root v₂ j, hjne, hjc⟩
  · exact absurd (by rw [← e.symm_apply_apply c]; exact congrArg e.symm (Fin.ext (by omega)))
      hc.ne_root

/-- Classification of trees on `Fin 4` (`consecutive.tex:169-174`): every tree `T` on `Fin 4`
either generates `Eq_4(A)` for all finite alphabets `A`, or is isomorphic to `treeEx1` or
`treeEx2` via the identity or the reflection `revFin4`. -/
theorem eqLang_four_tree_classification {A : Type*} [Finite A]
    {T : SimpleGraph (Fin 4)} (hT : T.IsTree) :
    Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang 4 A) ∨
      (∃ e : T ≃g treeEx1, (e : Fin 4 → Fin 4) = id ∨ (e : Fin 4 → Fin 4) = revFin4) ∨
      (∃ e : T ≃g treeEx2, (e : Fin 4 → Fin 4) = id ∨ (e : Fin 4 → Fin 4) = revFin4) := by
  classical
  by_cases hstar : ∃ o : Fin 4, ∀ v : Fin 4, v ≠ o → T.Adj o v
  · rcases hstar with ⟨o, ho⟩; exact Or.inl (generates_of_star (by omega) hT o ho)
  · have hdeg2 : ∀ v : Fin 4, T.degree v ≤ 2 := fun v => by
      by_contra hgt
      have hsub : T.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
        Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset T v u).mp hu).ne', Finset.mem_univ u⟩
      have hcard3 : (Finset.univ.erase v : Finset (Fin 4)).card = 3 := by simp
      have hge : 3 ≤ (T.neighborFinset v).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      refine hstar ⟨v, fun u huv => (SimpleGraph.mem_neighborFinset T v u).mp ?_⟩
      rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
      exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
    rcases hT.nonempty_iso_pathGraph_of_degree_le_two hdeg2 with ⟨e0⟩
    let e : T ≃g pathGraph 4 :=
      { toEquiv := e0.toEquiv.trans (Fin.castOrderIso (Fintype.card_fin 4)).toEquiv
        map_rel_iff' := fun {u v} => by
          simpa [SimpleGraph.pathGraph_adj] using (e0.map_rel_iff (a := u) (b := v)) }
    let revP : pathGraph 4 ≃g pathGraph 4 :=
      { toEquiv := revFin4
        map_rel_iff' := fun {u v} => by
          rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
          dsimp [revFin4]; fin_cases u <;> fin_cases v <;> decide }
    by_cases hc01 : (e.symm 0).1 + 1 = (e.symm 1).1 ∨ (e.symm 1).1 + 1 = (e.symm 0).1
    · exact Or.inl (generates_of_path4_iso_consec hT e hc01)
    · by_cases hc23 : (e.symm 2).1 + 1 = (e.symm 3).1 ∨ (e.symm 3).1 + 1 = (e.symm 2).1
      · refine Or.inl (generates_of_path4_iso_consec hT (e.trans revP) ?_)
        change (e.symm 3).1 + 1 = (e.symm 2).1 ∨ (e.symm 2).1 + 1 = (e.symm 3).1; omega
      · have hinj : ∀ (f : T ≃g pathGraph 4) (a b : Fin 4), a ≠ b → (f.symm a).1 ≠ (f.symm b).1 :=
          fun f a b hab h => hab (f.symm.injective (Fin.ext h))
        have hpair : ((e.symm 0).1 = 0 ∧ (e.symm 1).1 = 2) ∨ ((e.symm 0).1 = 2 ∧ (e.symm 1).1 = 0) ∨
            ((e.symm 3).1 = 0 ∧ (e.symm 2).1 = 2) ∨ ((e.symm 3).1 = 2 ∧ (e.symm 2).1 = 0) := by
          have := (e.symm 0).isLt; have := (e.symm 1).isLt
          have := (e.symm 2).isLt; have := (e.symm 3).isLt
          have := hinj e 0 1 (by decide); have := hinj e 0 2 (by decide)
          have := hinj e 0 3 (by decide); have := hinj e 1 2 (by decide)
          have := hinj e 1 3 (by decide); have := hinj e 2 3 (by decide); omega
        have hfour : ∀ (f : T ≃g pathGraph 4),
            (((f.symm 0).1 = 0 ∧ (f.symm 1).1 = 2) ∨ ((f.symm 0).1 = 2 ∧ (f.symm 1).1 = 0)) →
            T = treeGraph2 ∨ T = treeEx1 ∨ T = treeEx2 ∨ T = treeEx2.comap revFin4 := by
          intro f h01
          have := (f.symm 2).isLt; have := (f.symm 3).isLt
          have := hinj f 0 2 (by decide); have := hinj f 0 3 (by decide)
          have := hinj f 1 2 (by decide); have := hinj f 1 3 (by decide)
          have := hinj f 2 3 (by decide)
          have h23 : ((f.symm 2).1 = 1 ∧ (f.symm 3).1 = 3) ∨
              ((f.symm 2).1 = 3 ∧ (f.symm 3).1 = 1) := by omega
          have heqG : ∀ (H : SimpleGraph (Fin 4)) (g : Fin 4 → Fin 4), (∀ i, f.symm i = g i) →
              (∀ a b : Fin 4, (pathGraph 4).Adj a b ↔ H.Adj (g a) (g b)) → T = H :=
            fun H g hg hH => by ext u v; rw [f.map_rel_iff.symm, hH, ← hg, ← hg,
              f.symm_apply_apply, f.symm_apply_apply]
          rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h23 with ⟨hc, hd⟩ | ⟨hc, hd⟩
          · exact Or.inl (heqG treeGraph2 ![0, 2, 1, 3]
              (fun i => by fin_cases i <;> exact Fin.ext (by assumption)) fun a b => by
                rw [SimpleGraph.pathGraph_adj]; dsimp [treeGraph2, mkFin4Graph]
                fin_cases a <;> fin_cases b <;> decide)
          · exact Or.inr (Or.inr (Or.inr (heqG (treeEx2.comap revFin4) ![0, 2, 3, 1]
              (fun i => by fin_cases i <;> exact Fin.ext (by assumption)) fun a b => by
                rw [SimpleGraph.pathGraph_adj]; dsimp [SimpleGraph.comap, treeEx2, mkFin4Graph,
                  revFin4]; fin_cases a <;> fin_cases b <;> decide)))
          · exact Or.inr (Or.inr (Or.inl (heqG treeEx2 ![2, 0, 1, 3]
              (fun i => by fin_cases i <;> exact Fin.ext (by assumption)) fun a b => by
                rw [SimpleGraph.pathGraph_adj]; dsimp [treeEx2, mkFin4Graph]
                fin_cases a <;> fin_cases b <;> decide)))
          · exact Or.inr (Or.inl (heqG treeEx1 ![2, 0, 3, 1]
              (fun i => by fin_cases i <;> exact Fin.ext (by assumption)) fun a b => by
                rw [SimpleGraph.pathGraph_adj]; dsimp [treeEx1, mkFin4Graph]
                fin_cases a <;> fin_cases b <;> decide))
        have hcases : T = treeGraph2 ∨ T = treeEx1 ∨ T = treeEx2 ∨ T = treeEx2.comap revFin4 :=
          hpair.elim (fun h => hfour e (Or.inl h)) fun h => h.elim (fun h => hfour e (Or.inr h))
            fun h => h.elim (fun h => hfour (e.trans revP) (Or.inl h))
              (fun h => hfour (e.trans revP) (Or.inr h))
        rcases hcases with rfl | rfl | rfl | rfl
        · exact Or.inl generates_treeGraph2
        · exact Or.inr (Or.inl ⟨SimpleGraph.Iso.refl, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨SimpleGraph.Iso.refl, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨{ toEquiv := revFin4, map_rel_iff' := Iff.rfl }, Or.inr rfl⟩)

/-- Sharp `n = 4` tree characterization (`consecutive.tex:36, 100, 169-174`): for `|A| ≥ 3`,
a tree `T` on `Fin 4` generates `Eq_4(A)` iff it is none of `treeEx1`, `treeEx2`, or
`treeEx2.comap revFin4`. -/
theorem generates_eqLang_four_tree_iff {A : Type*} [Fintype A] (hA : 3 ≤ Fintype.card A)
    {T : SimpleGraph (Fin 4)} (hT : T.IsTree) :
    Generates (T.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex (eqLang 4 A) ↔
      T ≠ treeEx1 ∧ T ≠ treeEx2 ∧ T ≠ treeEx2.comap revFin4 := by
  refine ⟨fun hgen => ⟨fun h => prop_tree1 hA (h ▸ hgen), fun h => prop_tree2 hA (h ▸ hgen),
      fun h => prop_tree2 hA (generates_of_comap_revFin4 treeEx2 (h ▸ hgen))⟩,
    fun ⟨hne1, hne2, hne2r⟩ => ?_⟩
  rcases eqLang_four_tree_classification (A := A) hT with hgen | ⟨e, he⟩ | ⟨e, he⟩
  · exact hgen
  · exfalso; apply hne1; ext u v; have h := e.map_rel_iff (a := u) (b := v)
    rcases he with hid | hrev
    · simpa [hid] using h.symm
    · have hsym : treeEx1.Adj (revFin4 u) (revFin4 v) ↔ treeEx1.Adj u v := by
        dsimp [treeEx1, mkFin4Graph, revFin4]; fin_cases u <;> fin_cases v <;> decide
      simpa [hrev, hsym] using h.symm
  · exfalso
    rcases he with hid | hrev
    · apply hne2; ext u v; simpa [hid] using (e.map_rel_iff (a := u) (b := v)).symm
    · apply hne2r; ext u v
      simpa [hrev, SimpleGraph.comap_adj] using (e.map_rel_iff (a := u) (b := v)).symm

/-- Counterexample to the root-choice remark (`consecutive.tex:172`): on the path `1 - 2 - 0 - 3`
where `(v₀, v₁) = (1, 2)` are consecutive, rooting at `v₁ = 2` violates the descendant
hypothesis of `generates_eqLang_of_rootedTree_descendant` (at non-leaf `0`), whereas rooting at
`v₂ = 0` satisfies it. -/
theorem path4_root_v1_counterexample :
    ∃ (T : SimpleGraph (Fin 4)) (hT : T.IsTree) (e : T ≃g pathGraph 4),
      (e.symm 0).1 + 1 = (e.symm 1).1 ∧
      ¬(∀ i : Fin 4, (∃ c, hT.IsChild (e.symm 1) i c) →
        ∃ j : Fin 4, hT.IsAncestor (e.symm 1) i j ∧ i ≠ j ∧
          (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) ∧
      (∀ i : Fin 4, (∃ c, hT.IsChild (e.symm 2) i c) →
        ∃ j : Fin 4, hT.IsAncestor (e.symm 2) i j ∧ i ≠ j ∧
          (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1)) := by
  let T : SimpleGraph (Fin 4) := mkFin4Graph (1, 2) (2, 0) (0, 3)
  let eqv : Fin 4 ≃ Fin 4 :=
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩
  have he : ∀ u v : Fin 4, T.Adj (eqv.symm u) (eqv.symm v) ↔ (pathGraph 4).Adj u v :=
    fun u v => by
      dsimp [T, mkFin4Graph, eqv]; rw [SimpleGraph.pathGraph_adj]
      fin_cases u <;> fin_cases v <;> decide
  have hT : T.IsTree := isTree_of_path4_iso eqv.symm he
  let e : T ≃g pathGraph 4 :=
    { toEquiv := eqv
      map_rel_iff' := fun {u v} => by
        simpa using (he (eqv u) (eqv v)).symm }
  have ha02 : T.Adj 0 2 := by dsimp [T, mkFin4Graph]; decide
  have ha03 : T.Adj 0 3 := by dsimp [T, mkFin4Graph]; decide
  have ha21 : T.Adj 2 1 := by dsimp [T, mkFin4Graph]; decide
  have hp23 : (SimpleGraph.Walk.cons ha02.symm (SimpleGraph.Walk.cons ha03 .nil)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil (by simp)) (by simp)
  have hp21 : (SimpleGraph.Walk.cons ha21 .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons .nil (by simp)
  have hp01 : (SimpleGraph.Walk.cons ha02 (SimpleGraph.Walk.cons ha21 .nil)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil (by simp)) (by simp)
  have hp02 : (SimpleGraph.Walk.cons ha02 .nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons .nil (by simp)
  refine ⟨T, hT, e, rfl, fun h => ?_, fun i ⟨c, hc⟩ => ?_⟩
  · have hch03 : hT.IsChild (e.symm 1) 0 3 := by
      refine ⟨ha03, ?_⟩
      change hT.IsAncestor 2 0 3
      rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp23]
      simp
    rcases h 0 ⟨3, hch03⟩ with ⟨j, hj, hij, hcon⟩
    change hT.IsAncestor 2 0 j at hj
    fin_cases j
    · exact hij rfl
    · change hT.IsAncestor 2 0 1 at hj
      rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp21] at hj
      simp at hj
    · change hT.IsAncestor 2 0 2 at hj
      rw [SimpleGraph.IsTree.isAncestor_def, hT.uniquePath_self] at hj
      simp at hj
    · change (3 : Fin 4).1 + 1 = (0 : Fin 4).1 ∨ (0 : Fin 4).1 + 1 = (3 : Fin 4).1 at hcon
      omega
  · change hT.IsChild 0 i c at hc
    fin_cases i
    · exact ⟨1, hT.isAncestor_root 0 1, by decide, Or.inr rfl⟩
    · have hadj : T.Adj 1 c := hc.adj
      have hc2 : c = 2 := by revert hadj; dsimp [T, mkFin4Graph]; fin_cases c <;> decide
      subst hc2
      have hv01 : T.vertexLength 0 1 = 2 := by
        rw [SimpleGraph.vertexLength_def, ← hT.uniquePath_length_eq_dist,
          ← hT.uniquePath_eq_of_isPath hp01]; rfl
      have hv02 : T.vertexLength 0 2 = 1 := by
        rw [SimpleGraph.vertexLength_def, ← hT.uniquePath_length_eq_dist,
          ← hT.uniquePath_eq_of_isPath hp02]; rfl
      have hlen := hc.vertexLength_eq
      change T.vertexLength 0 2 = T.vertexLength 0 1 + 1 at hlen
      omega
    · refine ⟨1, ?_, by decide, Or.inl rfl⟩
      change hT.IsAncestor 0 2 1
      rw [SimpleGraph.IsTree.isAncestor_def, ← hT.uniquePath_eq_of_isPath hp01]
      simp
    · have hadj : T.Adj 3 c := hc.adj
      have hc0 : c = 0 := by revert hadj; dsimp [T, mkFin4Graph]; fin_cases c <;> decide
      exact absurd hc0 hc.ne_root

end Fin4Classification

end Papers.arxiv_2511_21226
end
