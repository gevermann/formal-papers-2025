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
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_21226.Defs
public import Papers.arxiv_2511_21226.Irreducible
public import Papers.arxiv_2511_21226.Join
public import Papers.arxiv_2511_21226.Structural
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Simple Languages and Their Minimal Generating Complexes

Formalization of Sections 3.1–3.3 of `arXiv:2511.21226v1` (`finite.tex:630-786`):

- `finite.tex:643-656`: `evLang`, `odLang`, `generates_evLang_iff`, `minimalGen_evLang_iff`,
  `generates_odLang_iff_evLang`, `generates_odLang_iff`, `minimalGen_odLang_iff`.
- `finite.tex:712-752`: `ndLang`, `generates_ndLang_iff`,
  `generates_monotone_sub_eq_top`.
- `finite.tex:756-785`: `ncLang`, `generates_ncLang_iff`, `minimalGen_ncLang_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21226

open Finset Set SimpleGraph

section GraphComplexAndConnectivity

variable {I : Type*}

/-- Canonical 1-dimensional simplicial complex of a simple graph `G`: singletons and edges. -/
def graphComplex (G : SimpleGraph I) : PreAbstractSimplicialComplex I :=
  (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex

theorem mem_graphComplex_iff (G : SimpleGraph I) (S : Finset I) :
    S ∈ graphComplex G ↔ S.Nonempty ∧ G.IsClique (S : Set I) ∧ S.card ≤ 2 := by
  change S ∈ (G.cliqueComplex.skeleton 1).toPreAbstractSimplicialComplex ↔ _
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_skeleton, SimpleGraph.mem_cliqueComplex_iff, and_assoc]

@[simp]
theorem oneSkeleton_graphComplex (G : SimpleGraph I) : (graphComplex G).oneSkeleton = G := by
  change (G.cliqueComplex.skeleton 1).oneSkeleton = G
  rw [AbstractSimplicialComplex.oneSkeleton_skeleton _ le_rfl,
    SimpleGraph.oneSkeleton_cliqueComplex]

theorem singleton_mem_graphComplex (G : SimpleGraph I) (v : I) :
    ({v} : Finset I) ∈ graphComplex G :=
  (mem_graphComplex_iff G _).mpr ⟨Finset.singleton_nonempty v, by simp, by simp⟩

theorem pair_mem_graphComplex_of_adj [DecidableEq I] {G : SimpleGraph I} {u v : I}
    (hadj : G.Adj u v) : ({u, v} : Finset I) ∈ graphComplex G := by
  rw [mem_graphComplex_iff]
  refine ⟨Finset.insert_nonempty u {v}, ?_, by rw [Finset.card_pair hadj.ne]⟩
  rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun _ => hadj

theorem graphComplex_le_iff {G : SimpleGraph I} {K : PreAbstractSimplicialComplex I} :
    graphComplex G ≤ K ↔ (∀ v : I, ({v} : Finset I) ∈ K) ∧ G ≤ K.oneSkeleton := by
  classical
  refine ⟨fun hle => ⟨fun v => hle (singleton_mem_graphComplex G v), fun u v hadj =>
    PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
      ⟨hadj.ne, hle (pair_mem_graphComplex_of_adj hadj)⟩⟩, fun ⟨hsing, hG⟩ S hS => ?_⟩
  rcases (mem_graphComplex_iff G S).mp hS with ⟨hSne, hcl, hcard⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  rcases (by omega : S.card = 1 ∨ S.card = 2) with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩; exact hsing v
  · rcases Finset.card_eq_two.mp h2 with ⟨u, v, hne, rfl⟩
    exact (PreAbstractSimplicialComplex.oneSkeleton_adj.mp (hG (hcl (by simp) (by simp) hne))).2

theorem graphComplex_le_iff_oneSkeleton {G : SimpleGraph I} {K : AbstractSimplicialComplex I} :
    graphComplex G ≤ K.toPreAbstractSimplicialComplex ↔ G ≤ K.oneSkeleton := by
  rw [graphComplex_le_iff]; exact and_iff_right fun v => K.singleton_mem v

theorem singleton_mem_of_connected_le [Nontrivial I] {G : SimpleGraph I}
    {K : PreAbstractSimplicialComplex I} (hconn : G.Connected) (hle : G ≤ K.oneSkeleton) (v : I) :
    ({v} : Finset I) ∈ K := by
  classical
  rcases exists_ne v with ⟨w, hwv⟩; rcases hconn v w with ⟨p⟩
  have hadj := hle (p.adj_snd (Walk.not_nil_of_ne hwv.symm))
  exact (K.isRelLowerSet_faces (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2).2
    (by simp) (Finset.singleton_nonempty v)

theorem graphComplex_le_of_connected [Nontrivial I] {G : SimpleGraph I}
    {K : PreAbstractSimplicialComplex I} (hconn : G.Connected) (hle : G ≤ K.oneSkeleton) :
    graphComplex G ≤ K :=
  graphComplex_le_iff.mpr ⟨singleton_mem_of_connected_le hconn hle, hle⟩

/-- On a nonempty vertex set, a precomplex `K` is connected iff its `1`-skeleton is connected. -/
theorem isConnectedComplex_iff_oneSkeleton_connected [Nonempty I]
    (K : PreAbstractSimplicialComplex I) :
    IsConnectedComplex K ↔ K.oneSkeleton.Connected := by
  classical
  constructor
  · intro hconn; rw [isConnectedComplex_iff] at hconn
    refine ⟨fun u v => ?_⟩; by_contra hnr
    let I₀ : Set I := {w | K.oneSkeleton.Reachable u w}
    apply hconn
    refine ⟨I₀, I₀ᶜ, (isPartition_iff _ _).mpr
      ⟨disjoint_compl_right, Set.union_compl_self I₀, ⟨u, .refl u⟩, ⟨v, hnr⟩⟩, fun S hS => ?_⟩
    rcases (K.isRelLowerSet_faces hS).1 with ⟨a, ha⟩
    have hadj : ∀ {x y : I}, x ∈ S → y ∈ S → x ≠ y → K.oneSkeleton.Adj x y :=
      fun {x y} hx hy hne => PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hne,
        (K.isRelLowerSet_faces hS).2 (Finset.insert_subset_iff.mpr ⟨hx, by simpa using hy⟩)
          (Finset.insert_nonempty x {y})⟩
    by_cases ha0 : a ∈ I₀
    · refine Or.inl fun b hb =>
        if h : b = a then h ▸ ha0 else ha0.trans (hadj ha hb (Ne.symm h)).reachable
    · refine Or.inr fun b hb hb0 =>
        ha0 (if h : b = a then h ▸ hb0 else hb0.trans (hadj hb ha h).reachable)
  · intro hG; rw [isConnectedComplex_iff]
    rintro ⟨I₀, I₁, hpart, hdisc⟩; rw [isPartition_iff] at hpart
    rcases hpart with ⟨hdisj, _, ⟨u, hu⟩, ⟨v, hv⟩⟩; rcases hG u v with ⟨p⟩
    have hwalk : ∀ {a b : I} (q : K.oneSkeleton.Walk a b), a ∈ I₀ → b ∈ I₀ := fun q => by
      induction q with
      | nil => exact id
      | @cons x y _ hadj _ ih =>
        intro hx
        rcases hdisc _ (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2 with h0 | h1
        · exact ih (h0 (by simp))
        · exact absurd (h1 (by simp)) fun h => hdisj.le_bot ⟨hx, h⟩
    exact hdisj.le_bot ⟨hwalk p hu, hv⟩

private def boolNotEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private theorem bool_eq_true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) : b = true := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion ha | exact absurd h (by decide)

private theorem bool_eq_false_of_le {a b : Bool} (h : a ≤ b) (hb : b = false) : a = false := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion hb | exact absurd h (by decide)

private theorem bool_le_or_left (a b : Bool) : a ≤ (a || b) := by cases a <;> cases b <;> decide

private theorem generates_of_coordEquiv {I A : Type*} {K : PreAbstractSimplicialComplex I}
    {L : Set (I → A)} (e : I → (A ≃ A)) (hgen : Generates K L) :
    Generates K ((fun x i => e i (x i)) '' L) := by
  rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, hJ, f, hf, hK⟩
  rw [generatesFun_iff] at hf
  refine Generates.of_finite ((fun x i => e i (x i)) ∘ f)
    (by rw [generatesFun_iff, Set.range_comp, hf]) ?_
  intro instJ S hS
  obtain rfl := Subsingleton.elim instJ hJ; apply hK
  rcases (mem_commComplex_iff _ S).mp hS with ⟨hSne, j, hj⟩
  refine (mem_commComplex_iff f S).mpr
    ⟨hSne, j, (mem_jointInputWindow_iff f S j).mpr fun i hi => ?_⟩
  rcases (mem_inputWindow_iff_exists_diff _ i j).mp
    ((mem_jointInputWindow_iff _ S j).mp hj i hi) with ⟨x, y, hxy, hne⟩
  exact (mem_inputWindow_iff_exists_diff f i j).mpr ⟨x, y, hxy, fun h => hne (congrArg (e i) h)⟩

private theorem generates_coordEquiv_iff {I A : Type*} (K : PreAbstractSimplicialComplex I)
    (L : Set (I → A)) (e : I → (A ≃ A)) :
    Generates K ((fun x i => e i (x i)) '' L) ↔ Generates K L := by
  refine ⟨fun h => ?_, generates_of_coordEquiv e⟩
  have h' := generates_of_coordEquiv (fun i => (e i).symm) h
  have heq : ((fun x i => (e i).symm (x i)) '' ((fun x i => e i (x i)) '' L)) = L := by
    ext y; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
      fun hy => ⟨fun i => e i (y i), ⟨y, hy, rfl⟩, by funext i; simp⟩⟩
  rwa [heq] at h'

private theorem isTree_le_minimal {I : Type*} [Nontrivial I] {T : SimpleGraph I} (hT : T.IsTree)
    {K' : PreAbstractSimplicialComplex I} (hconn : K'.oneSkeleton.Connected)
    (hle : K' ≤ graphComplex T) : K' = graphComplex T := by
  classical
  have hGle : K'.oneSkeleton ≤ T := by
    have h := PreAbstractSimplicialComplex.oneSkeleton_mono hle; rwa [oneSkeleton_graphComplex] at h
  have hGeq : K'.oneSkeleton = T := le_antisymm hGle fun u v hadj => by
    by_contra hnot
    have hHle : K'.oneSkeleton ≤ T.deleteEdges {s(u, v)} := fun a b hab => ⟨hGle hab, fun heq => by
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at heq
      rcases heq.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot hab
      · exact hnot hab.symm⟩
    rcases (hconn u v).mono hHle with ⟨p⟩; have hp := p.toPath
    have hlen : hp.1.length = 1 := by
      have h1 : (hp.1.mapLe (SimpleGraph.deleteEdges_le _)).length = 1 := by
        rw [hT.uniquePath_eq_of_isPath (hp.2.mapLe _),
          ← hT.uniquePath_eq_of_isPath (p := Walk.cons hadj .nil) (by simp [hadj.ne])]; rfl
      simpa using h1
    cases hpw : hp.1 with
    | nil => simp [hpw] at hlen
    | @cons _ _ _ hadjH q =>
      simp only [hpw, Walk.length_cons, Nat.add_eq_right] at hlen
      cases q with
      | nil => exact hadjH.2 ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _, hadj.ne⟩)
      | cons _ _ => simp at hlen
  exact le_antisymm hle (graphComplex_le_of_connected hT.connected hGeq.ge)

private theorem minimalGen_tree_iff {I A : Type*} [Nontrivial I] {L : Set (I → A)}
    (hgen_iff : ∀ K : PreAbstractSimplicialComplex I, Generates K L ↔ IsConnectedComplex K)
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K L ↔ ∃ T : SimpleGraph I, T.IsTree ∧ K = graphComplex T := by
  have hTgen : ∀ {T : SimpleGraph I}, T.IsTree → Generates (graphComplex T) L := fun hT =>
    (hgen_iff _).mpr ((isConnectedComplex_iff_oneSkeleton_connected _).mpr
      (by simpa [oneSkeleton_graphComplex] using hT.connected))
  constructor
  · intro hmin; rw [minimalGen_iff] at hmin
    rcases ((isConnectedComplex_iff_oneSkeleton_connected K).mp
      ((hgen_iff K).mp hmin.1)).exists_isTree_le with ⟨T, hTle, hT⟩
    exact ⟨T, hT, (hmin.2 _ (hTgen hT) (graphComplex_le_of_connected hT.connected hTle)).symm⟩
  · rintro ⟨T, hT, rfl⟩; rw [minimalGen_iff]
    exact ⟨hTgen hT, fun K' hgen' hle => isTree_le_minimal hT
      ((isConnectedComplex_iff_oneSkeleton_connected K').mp ((hgen_iff K').mp hgen')) hle⟩

private theorem isConnectedComplex_of_subsingleton {I : Type*} [Subsingleton I]
    (K : PreAbstractSimplicialComplex I) : IsConnectedComplex K := by
  rw [isConnectedComplex_iff]; rintro ⟨_, _, hpart, _⟩; rw [isPartition_iff] at hpart
  rcases hpart with ⟨hdisj, _, ⟨a, ha⟩, ⟨b, hb⟩⟩
  exact hdisj.le_bot ⟨ha, Subsingleton.elim b a ▸ hb⟩

end GraphComplexAndConnectivity

section EvenAndOdd

/-- Language `Ev_I` (`finite.tex:644`): binary assignments on `I` with an even number of `true`s. -/
def evLang (I : Type*) [Fintype I] : Set (I → Bool) :=
  {x | Even (Finset.univ.filter fun i => x i = true).card}

@[simp]
theorem mem_evLang_iff {I : Type*} [Fintype I] (x : I → Bool) :
    x ∈ evLang I ↔ Even (Finset.univ.filter fun i => x i = true).card := Iff.rfl

/-- Language `Od_I` (`finite.tex:655`): binary assignments on `I` with an odd number of `true`s. -/
def odLang (I : Type*) [Fintype I] : Set (I → Bool) :=
  {x | Odd (Finset.univ.filter fun i => x i = true).card}

@[simp]
theorem mem_odLang_iff {I : Type*} [Fintype I] (x : I → Bool) :
    x ∈ odLang I ↔ Odd (Finset.univ.filter fun i => x i = true).card := Iff.rfl

private theorem generates_evLang_tree {I : Type*} [Fintype I] [Nonempty I]
    {T : SimpleGraph I} (hT : T.IsTree) : Generates (graphComplex T) (evLang I) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty I›
  let J := {v : I // v ≠ o}
  let g : (J → ZMod 2) → (I → ZMod 2) := fun w u =>
    ∑ v : J, if v.1 = u ∨ hT.treeParent o v.1 = u then w v else 0
  let f : (J → ZMod 2) → (I → Bool) := fun w u => decide (g w u = 1)
  have hgf : ∀ w u, (if f w u = true then (1 : ZMod 2) else 0) = g w u := fun w u => by
    dsimp only [f]
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h01 (g w u) with h0 | h1
    · simp [h0]
    · simp [h1]
  refine Generates.of_finite f ?_ ?_
  · rw [generatesFun_iff]; ext x; constructor
    · rintro ⟨w, rfl⟩
      rw [mem_evLang_iff, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
      have hcard : ((Finset.univ.filter fun u => f w u = true).card : ZMod 2) =
          ∑ u : I, if f w u = true then (1 : ZMod 2) else 0 := by simp [Finset.sum_boole]
      rw [hcard, Finset.sum_congr rfl fun u _ => hgf w u, Finset.sum_comm]
      exact Finset.sum_eq_zero fun v _ => by
        have hne : v.1 ≠ hT.treeParent o v.1 := (hT.isChild_treeParent v.2).ne.symm
        have hfilt : (Finset.univ.filter fun u => v.1 = u ∨ hT.treeParent o v.1 = u) =
            {v.1, hT.treeParent o v.1} := by ext u; simp [eq_comm]
        rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne, CharTwo.add_self_eq_zero]
    · intro hx
      rw [mem_evLang_iff, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff] at hx
      let y : I → ZMod 2 := fun u => if x u = true then 1 else 0
      have hy0 : (∑ u : I, y u) = 0 := by simpa [y, Finset.sum_boole] using hx
      let sec : I → Finset I := fun v => (hT.sector o v).toFinset
      let w : J → ZMod 2 := fun v => ∑ z ∈ sec v.1, y z
      have hgw : ∀ u : I, g w u = y u := fun u => by
        let ch : Finset I := hT.childrenFinset o u
        have hsec : sec u = insert u (ch.biUnion sec) := by
          ext z; simpa [sec, ch] using congrArg (z ∈ ·) (hT.sector_eq_insert_biUnion_children o u)
        have hu_not : u ∉ ch.biUnion sec := by
          rw [Finset.mem_biUnion]; rintro ⟨c, hc, huc⟩
          exact hT.notMem_sector_of_isChild (hT.mem_childrenFinset_iff.mp hc)
            (Set.mem_toFinset.mp huc)
        have hdisj : (ch : Set I).PairwiseDisjoint sec := fun c₁ hc₁ c₂ hc₂ hne => by
          rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂
          exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
            (hT.mem_childrenFinset_iff.mp hc₁) (hT.mem_childrenFinset_iff.mp hc₂) hne)
            (Set.mem_toFinset.mp hz₁) (Set.mem_toFinset.mp hz₂)
        have hsum_sec : (∑ z ∈ sec u, y z) = y u + ∑ c ∈ ch, ∑ z ∈ sec c, y z := by
          rw [hsec, Finset.sum_insert hu_not, Finset.sum_biUnion hdisj]
        let S_ch : Finset J := Finset.univ.filter fun v : J => hT.treeParent o v.1 = u
        have hsum_ch : ∑ v ∈ S_ch, w v = ∑ c ∈ ch, ∑ z ∈ sec c, y z :=
          Finset.sum_bij (fun v _ => v.1)
            (fun v hv => hT.mem_childrenFinset_iff.mpr
              ((hT.treeParent_eq_iff v.2).mp (Finset.mem_filter.mp hv).2))
            (fun _ _ _ _ h => Subtype.ext h)
            (fun c hc => have hch := hT.mem_childrenFinset_iff.mp hc;
              ⟨⟨c, hch.ne_root⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hT.isAncestor_treeParent_of_isChild hch⟩, rfl⟩)
            (fun _ _ => rfl)
        by_cases huo : u = o
        · subst huo
          have hfilt : (Finset.univ.filter fun v : J => v.1 = u ∨ hT.treeParent u v.1 = u) =
              S_ch := by ext v; simp [S_ch, v.2]
          have hsec_o : sec u = Finset.univ := by ext z; simp [sec]
          rw [hsec_o, hy0] at hsum_sec
          have hg_eq : g w u = ∑ c ∈ ch, ∑ z ∈ sec c, y z := by
            dsimp only [g]; rw [← Finset.sum_filter, hfilt, hsum_ch]
          rw [hg_eq]; have hadd := congrArg (· + y u) hsum_sec
          rw [zero_add, add_comm (y u), add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
          exact hadd.symm
        · let uJ : J := ⟨u, huo⟩
          have hu_not_ch : uJ ∉ S_ch := fun h =>
            (hT.isChild_treeParent huo).ne (Finset.mem_filter.mp h).2
          have hfilt : (Finset.univ.filter fun v : J => v.1 = u ∨ hT.treeParent o v.1 = u) =
              insert uJ S_ch := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              S_ch, uJ]; rw [Subtype.ext_iff]
          have hg_eq : g w u = (∑ z ∈ sec u, y z) + ∑ c ∈ ch, ∑ z ∈ sec c, y z := by
            dsimp only [g]; rw [← Finset.sum_filter, hfilt, Finset.sum_insert hu_not_ch, hsum_ch]
          rw [hg_eq, hsum_sec, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact ⟨w, funext fun u => by dsimp only [f]; rw [hgw u]; cases hxu : x u <;> simp [y, hxu]⟩
  · intro _; rw [commComplex_le_iff]; intro v hne
    have hsub : dualWindow f v ⊆ {hT.treeParent o v.1, v.1} := fun u hu => by
      rcases (mem_inputWindow_iff_exists_diff f u v).mp ((mem_dualWindow_iff f v u).mp hu) with
        ⟨w₁, w₂, hw, hne_f⟩
      by_contra hunot; apply hne_f
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
      have hgeq : g w₁ u = g w₂ u := Finset.sum_congr rfl fun v' _ => by
        by_cases heq : v' = v
        · subst heq; simp [show v'.1 ≠ u from fun h => hunot.2 h.symm,
            show hT.treeParent o v'.1 ≠ u from fun h => hunot.1 h.symm]
        · rw [hw v' heq]
      simp [f, hgeq]
    exact ((graphComplex T).isRelLowerSet_faces
      (pair_mem_graphComplex_of_adj (hT.adj_treeParent v.2))).2 hsub hne

/-- Proposition (`finite.tex:646-648`): a complex generates `Ev_I` iff it is connected. -/
theorem generates_evLang_iff {I : Type*} [Fintype I] [Nonempty I]
    (K : PreAbstractSimplicialComplex I) : Generates K (evLang I) ↔ IsConnectedComplex K := by
  classical
  by_cases hnt : Nontrivial I
  · constructor
    · intro hgen
      have hirred : IsIrreducibleLang (evLang I) := by
        rw [isIrreducibleLang_iff]; rintro ⟨I₀, I₁, hpart, hprod⟩; rw [isPartition_iff] at hpart
        rcases hpart with ⟨hdisj, huniv, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩
        let x₀ : I → Bool := fun i => decide (i = i₀ ∨ i = i₁)
        have hx₀ : x₀ ∈ evLang I := by
          rw [mem_evLang_iff, show (Finset.univ.filter fun i => x₀ i = true) = {i₀, i₁} from
            by ext i; simp [x₀], Finset.card_pair (fun h : i₀ = i₁ => hdisj.le_bot ⟨hi₀, h ▸ hi₁⟩)]
          exact ⟨1, rfl⟩
        rcases hprod (x₀ ∘ Subtype.val) ((mem_projLang_iff _ _ _).mpr ⟨x₀, hx₀, rfl⟩)
            ((fun _ : I => false) ∘ Subtype.val)
            ((mem_projLang_iff _ _ _).mpr ⟨fun _ => false, by simp, rfl⟩) with ⟨x, hxL, hx0, hx1⟩
        have hfilt : (Finset.univ.filter fun i => x i = true) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rcases Set.eq_univ_iff_forall.mp huniv i with hi0 | hi1
          · have hxi : x i = x₀ i := congrFun hx0 ⟨i, hi0⟩
            rw [hxi]; simp [x₀, show i ≠ i₁ from fun h => hdisj.le_bot ⟨hi0, h ▸ hi₁⟩]
          · have hxi : x i = false := congrFun hx1 ⟨i, hi1⟩
            rw [hxi]; simp [show i ≠ i₀ from fun h => hdisj.le_bot ⟨hi₀, h ▸ hi1⟩]
        rw [mem_evLang_iff, hfilt, Finset.card_singleton] at hxL; exact Nat.not_even_one hxL
      exact (isIrreducibleLang_iff_forall_generates_isConnected (evLang I)).mp hirred K hgen
    · intro hconn
      rcases ((isConnectedComplex_iff_oneSkeleton_connected K).mp hconn).exists_isTree_le with
        ⟨T, hTle, hT⟩
      exact (generates_evLang_tree hT).mono (graphComplex_le_of_connected hT.connected hTle)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hev : evLang I = {fun _ => false} := by
      ext x; simp only [mem_evLang_iff, Set.mem_singleton_iff]
      refine ⟨fun hev => funext fun i => ?_, by rintro rfl; simp⟩
      by_contra hxi; have htrue : x i = true := by cases h : x i <;> simp_all
      have hfilt : (Finset.univ.filter fun j => x j = true) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ => Subsingleton.elim j i, fun h => h ▸ htrue⟩
      rw [hfilt, Finset.card_singleton] at hev; exact Nat.not_even_one hev
    rw [hev]; exact ⟨fun _ => isConnectedComplex_of_subsingleton K,
      fun _ => (generates_singleton _).mono bot_le⟩

/-- Proposition (`finite.tex:647-648`): minimal complexes generating `Ev_I` are spanning trees. -/
theorem minimalGen_evLang_iff {I : Type*} [Fintype I] [Nontrivial I]
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (evLang I) ↔ ∃ T : SimpleGraph I, T.IsTree ∧ K = graphComplex T :=
  minimalGen_tree_iff generates_evLang_iff K

/-- Bit-flip equivalence (`finite.tex:655`): `K` generates `Od_I` iff `K` generates `Ev_I`. -/
theorem generates_odLang_iff_evLang {I : Type*} [Fintype I] [Nonempty I]
    (K : PreAbstractSimplicialComplex I) : Generates K (odLang I) ↔ Generates K (evLang I) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let e : I → (Bool ≃ Bool) := fun i => if i = i₀ then boolNotEquiv else Equiv.refl Bool
  have hcard : ∀ x : I → Bool,
      Even (Finset.univ.filter fun i => x i = true).card ↔
        Odd (Finset.univ.filter fun i => e i (x i) = true).card := fun x => by
    cases hx : x i₀
    · have hT : (Finset.univ.filter fun i => e i (x i) = true) =
          insert i₀ (Finset.univ.filter fun i => x i = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, e]
        by_cases hi : i = i₀ <;> simp [hi, hx, boolNotEquiv]
      rw [hT, Finset.card_insert_of_notMem (by simp [hx]), Nat.odd_add_one, Nat.not_odd_iff_even]
    · have hS : (Finset.univ.filter fun i => x i = true) =
          insert i₀ (Finset.univ.filter fun i => e i (x i) = true) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, e]
        by_cases hi : i = i₀ <;> simp [hi, hx, boolNotEquiv]
      have hnot : i₀ ∉ Finset.univ.filter (fun i => e i (x i) = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, ↓reduceIte]
        change ¬(!(x i₀) = true); simp [hx]
      rw [hS, Finset.card_insert_of_notMem hnot, Nat.even_add_one, Nat.not_even_iff_odd]
  have himg : ((fun x : I → Bool => fun i => e i (x i)) '' evLang I) = odLang I := by
    ext y; simp only [Set.mem_image, mem_evLang_iff, mem_odLang_iff]
    refine ⟨by rintro ⟨x, hx, rfl⟩; exact (hcard x).mp hx, fun hy => ?_⟩
    let x : I → Bool := fun i => e i (y i)
    have hxe : ∀ i, e i (x i) = y i := fun i => by dsimp [x, e]; split_ifs <;> simp [boolNotEquiv]
    exact ⟨x, (hcard x).mpr (by simpa [hxe] using hy), funext hxe⟩
  rw [← himg]; exact generates_coordEquiv_iff K (evLang I) e

/-- Corollary (`finite.tex:655`): a complex generates `Od_I` iff it is connected. -/
theorem generates_odLang_iff {I : Type*} [Fintype I] [Nonempty I]
    (K : PreAbstractSimplicialComplex I) : Generates K (odLang I) ↔ IsConnectedComplex K :=
  (generates_odLang_iff_evLang K).trans (generates_evLang_iff K)

/-- Corollary (`finite.tex:655`): minimal complexes generating `Od_I` are spanning trees. -/
theorem minimalGen_odLang_iff {I : Type*} [Fintype I] [Nontrivial I]
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (odLang I) ↔ ∃ T : SimpleGraph I, T.IsTree ∧ K = graphComplex T :=
  minimalGen_tree_iff generates_odLang_iff K

end EvenAndOdd

section NonDecreasing

/-- Language `ND_n` (`finite.tex:713`): non-decreasing binary sequences on `Fin n`.
Note: `finite.tex:713` prints `0^k 1^{n-1-k}` as a typographical slip for `0^k 1^{n-k}`, matching
`1^n` and `0^n` in `finite.tex:736,745`. -/
def ndLang (n : ℕ) : Set (Fin n → Bool) := {x | Monotone x}

@[simp]
theorem mem_ndLang_iff {n : ℕ} (x : Fin n → Bool) : x ∈ ndLang n ↔ Monotone x := Iff.rfl

private theorem restrictPartial_inter {J B : Type*} (α : J → Option B) (E₁ E₂ : Set J) :
    restrictPartial (restrictPartial α E₁) E₂ = restrictPartial α (E₁ ∩ E₂) := by
  classical
  funext j; simp only [restrictPartial_apply, Set.mem_inter_iff]
  by_cases h2 : j ∈ E₂ <;> by_cases h1 : j ∈ E₁ <;> simp [h1, h2]

private theorem generates_monotone_top_general {n : ℕ} {A : Type*} [LinearOrder A] [OrderTop A]
    {a₀ : A} (hne : a₀ ≠ ⊤) {L : Set (Fin n → A)} (hsub : L ⊆ {x | Monotone x})
    (h0 : Function.const (Fin n) a₀ ∈ L) (h1 : Function.const (Fin n) (⊤ : A) ∈ L)
    {K : PreAbstractSimplicialComplex (Fin n)} (hgen : Generates K L) : K = ⊤ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine SetLike.ext fun S => ?_
    have hbot : ¬S.Nonempty := by rintro ⟨i, _⟩; exact Fin.elim0 i
    exact ⟨fun h => absurd (K.isRelLowerSet_faces h).1 hbot,
      fun h => absurd ((⊤ : PreAbstractSimplicialComplex (Fin 0)).isRelLowerSet_faces h).1 hbot⟩
  · rw [generates_iff] at hgen; rcases hgen with ⟨B, J, _, _, f, hf, hK⟩
    rw [generatesFun_iff] at hf
    rcases (show Function.const (Fin n) (⊤ : A) ∈ Set.range f from hf.symm ▸ h1) with ⟨x, hx⟩
    let pOf : Set J → J → Option B := restrictPartial (fun j => some (x j))
    let Aset : ℕ → Set J := fun m => {j : J | ∀ i : Fin n, i.val < m → j ∈ inputWindow f i}
    have hforce : ∀ m (hm : m < n), Forces f (pOf (Aset (m + 1))) ⟨m, hm⟩ (⊤ : A) := fun m => by
      induction m with
      | zero =>
        intro h0lt
        have hstep : Forces f (pOf Set.univ) ⟨0, h0lt⟩ (⊤ : A) := (forces_iff _ _ _ _).mpr
          fun z hz => by
            have hzx : z = x := funext fun j => (extends_iff z _).mp hz j (x j) (by simp [pOf])
            rw [hzx, hx]; rfl
        have hA1 : Set.univ ∩ (inputWindow f ⟨0, h0lt⟩ : Set J) = Aset 1 := by
          ext j; simp only [Set.univ_inter, Finset.mem_coe, Aset, Set.mem_ofPred_eq]
          exact ⟨fun hj i hi => by have hi0 : i = ⟨0, h0lt⟩ := Fin.ext (by dsimp; omega); rwa [hi0],
            fun h => h ⟨0, h0lt⟩ (by simp)⟩
        simpa only [pOf, restrictPartial_inter, hA1] using hstep.of_restrict_inputWindow
      | succ m ih =>
        intro hm1
        have hnext : Forces f (pOf (Aset (m + 1))) ⟨m + 1, hm1⟩ (⊤ : A) :=
          (forces_iff _ _ _ _).mpr fun z hz =>
            top_unique (((forces_iff _ _ _ _).mp (ih (Nat.lt_of_succ_lt hm1)) z hz) ▸
              hsub (hf ▸ Set.mem_range_self z) (Fin.mk_le_mk.mpr (Nat.le_succ m)))
        have hA : Aset (m + 1) ∩ (inputWindow f ⟨m + 1, hm1⟩ : Set J) = Aset (m + 2) := by
          ext j; simp only [Set.mem_inter_iff, Aset, Set.mem_ofPred_eq, Finset.mem_coe]
          refine ⟨fun ⟨h1, h2⟩ i hi => if hilt : i.val < m + 1 then h1 i hilt else ?_,
            fun h => ⟨fun i hi => h i (by omega), h _ (by simp)⟩⟩
          have heq : i = ⟨m + 1, hm1⟩ := Fin.ext (by dsimp; omega); rwa [heq]
        simpa only [pOf, restrictPartial_inter, hA] using hnext.of_restrict_inputWindow
    have hAn : Forces f (pOf (Aset n)) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (⊤ : A) := by
      have h := hforce (n - 1) (Nat.sub_lt hn Nat.one_pos); rwa [Nat.sub_add_cancel hn] at h
    have hAn_ne : (Aset n).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      rcases (show Function.const (Fin n) a₀ ∈ Set.range f from hf.symm ▸ h0) with ⟨y, hy⟩
      have hfy := (forces_iff _ _ _ _).mp hAn y
        ((extends_iff _ _).mpr fun j b hjb => by simp [pOf, hem] at hjb)
      rw [hy] at hfy; exact hne hfy
    rcases hAn_ne with ⟨j₀, hj₀⟩
    have hunivK : (Finset.univ : Finset (Fin n)) ∈ K := hK <| (mem_commComplex_iff f _).mpr
      ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, j₀,
        (mem_jointInputWindow_iff _ _ _).mpr fun i _ => hj₀ i i.isLt⟩
    exact eq_top_iff.mpr fun S hS => (K.isRelLowerSet_faces hunivK).2 (Finset.subset_univ S)
      ((⊤ : PreAbstractSimplicialComplex (Fin n)).isRelLowerSet_faces hS).1

/-- Proposition (`finite.tex:714-716`, ): only `⊤` generates `ND_n`. -/
theorem generates_ndLang_iff {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Generates K (ndLang n) ↔ K = ⊤ :=
  ⟨generates_monotone_top_general (a₀ := false) Bool.noConfusion
    (fun _ hx => hx) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl),
    by rintro rfl; exact generates_top _⟩

/-- Generalization (`finite.tex:752`): any `L ⊆ {x : Fin n → Fin (k + 1) | Monotone x}` with
`1 ≤ k` containing `0^n` and `k^n` is generated only by `⊤`. -/
theorem generates_monotone_sub_eq_top {n k : ℕ} (hk : 1 ≤ k)
    {L : Set (Fin n → Fin (k + 1))} (hsub : L ⊆ {x | Monotone x})
    (h0 : Function.const (Fin n) (0 : Fin (k + 1)) ∈ L)
    (hkmem : Function.const (Fin n) (Fin.last k) ∈ L)
    (K : PreAbstractSimplicialComplex (Fin n)) : Generates K L ↔ K = ⊤ :=
  ⟨generates_monotone_top_general (fun h => by have : (0 : ℕ) = k := congrArg Fin.val h; omega)
    hsub h0 hkmem, by rintro rfl; exact generates_top _⟩

end NonDecreasing

section NonConstant

/-- Language `NC_I` (`finite.tex:757`): non-constant assignments `I → A`. -/
def ncLang (I A : Type*) : Set (I → A) := {x | ¬∃ a : A, ∀ i : I, x i = a}

@[simp]
theorem mem_ncLang_iff {I A : Type*} (x : I → A) :
    x ∈ ncLang I A ↔ ¬∃ a : A, ∀ i : I, x i = a := Iff.rfl

private theorem generates_ncLang_tree {I A : Type*} [Finite I] [Finite A] [Nontrivial I]
    [Nontrivial A] {T : SimpleGraph I} (hT : T.IsTree) :
    Generates (graphComplex T) (ncLang I A) := by
  classical
  have : Fintype I := Fintype.ofFinite I; have : Fintype A := Fintype.ofFinite A
  rcases exists_pair_ne A with ⟨a₀, a₁, ha01⟩
  let h : A → A := fun a => if a = a₀ then a₁ else a₀
  have hh_ne : ∀ a : A, h a ≠ a := fun a => by
    dsimp [h]; split_ifs with ha
    · exact ha ▸ ha01.symm
    · exact Ne.symm ha
  obtain ⟨o⟩ := (inferInstance : Nonempty I)
  let dc : I → I := fun i => if hc : (hT.children o i).Nonempty then Classical.choose hc else i
  have hdc : ∀ i : I, (hT.children o i).Nonempty → hT.IsChild o i (dc i) := fun i hc => by
    simp only [dc, hc, ↓reduceDIte]; exact Classical.choose_spec hc
  let J := {v : I // v ≠ o}
  let inc (i : I) (v : J) : Prop := v.1 = i ∨ hT.treeParent o v.1 = i
  let NC := {x : I → A // x ∈ ncLang I A}
  have hinc_ne : ∀ i : I, ∃ v : J, inc i v := fun i => by
    by_cases hio : i = o
    · subst hio; rcases exists_ne i with ⟨w, hwi⟩; rcases hT.connected i w with ⟨p⟩
      have hch : hT.IsChild i i p.snd :=
        ⟨p.adj_snd (Walk.not_nil_of_ne hwi.symm), hT.isAncestor_root i p.snd⟩
      exact ⟨⟨p.snd, hch.ne_root⟩, Or.inr (hT.isAncestor_treeParent_of_isChild hch)⟩
    · exact ⟨⟨i, hio⟩, Or.inl rfl⟩
  let f : (J → NC) → (I → A) := fun inp i =>
    if hunif : ∃ x : NC, ∀ v : J, inc i v → inp v = x then (Classical.choose hunif).1 i
    else if hc : (hT.children o i).Nonempty then h ((inp ⟨dc i, (hdc i hc).ne_root⟩).1 (dc i))
    else a₀
  have hf_unif : ∀ (inp : J → NC) (i : I) (x : NC),
      (∀ v : J, inc i v → inp v = x) → f inp i = x.1 i := fun inp i x hx => by
    have hunif : ∃ y : NC, ∀ v : J, inc i v → inp v = y := ⟨x, hx⟩
    simp only [f, hunif, ↓reduceDIte]; rcases hinc_ne i with ⟨v₀, hv₀⟩
    rw [(Classical.choose_spec hunif v₀ hv₀).symm.trans (hx v₀ hv₀)]
  have hnot_unif_ch : ∀ (inp : J → NC) (i : I),
      (¬∃ x : NC, ∀ v : J, inc i v → inp v = x) → (hT.children o i).Nonempty := fun inp i hnu => by
    by_contra hno; rw [Set.not_nonempty_iff_eq_empty] at hno; apply hnu
    by_cases hio : i = o
    · subst hio; rcases hinc_ne i with ⟨v, hv | hv⟩
      · exact absurd hv v.2
      · have hm : v.1 ∈ hT.children i i := (hT.treeParent_eq_iff v.2).mp hv
        rw [hno] at hm; exact False.elim hm
    · refine ⟨inp ⟨i, hio⟩, fun v hv => ?_⟩
      rcases hv with rfl | hp
      · rfl
      · have hm : v.1 ∈ hT.children o i := (hT.treeParent_eq_iff v.2).mp hp
        rw [hno] at hm; exact False.elim hm
  refine Generates.of_finite f ?_ ?_
  · rw [generatesFun_iff]; ext y
    refine ⟨?_, fun hy => ⟨fun _ => ⟨y, hy⟩, funext fun i => hf_unif _ i ⟨y, hy⟩ fun _ _ => rfl⟩⟩
    rintro ⟨inp, rfl⟩
    by_cases hall : ∃ x : NC, ∀ v : J, inp v = x
    · rcases hall with ⟨x, hx⟩
      exact (funext fun i => hf_unif inp i x fun v _ => hx v) ▸ x.2
    · let bad : Finset I := Finset.univ.filter fun i => ¬∃ x : NC, ∀ v : J, inc i v → inp v = x
      have hbad_ne : bad.Nonempty := by
        by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; apply hall
        rcases hinc_ne o with ⟨v₀, hv₀⟩
        have hwalk : ∀ {a b : I} (p : T.Walk a b) (v₁ v₂ : J),
            inc a v₁ → inc b v₂ → inp v₁ = inp v₂ := fun p => by
          induction p with
          | @nil a =>
            intro v₁ v₂ h1 h2; have ha : a ∉ bad := by simp [hem]
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
            rcases ha with ⟨x, hx⟩; rw [hx v₁ h1, hx v₂ h2]
          | @cons a b _ hadj _ ih =>
            intro v₁ v₂ h1 h2; have ha : a ∉ bad := by simp [hem]
            simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
            rcases ha with ⟨x, hx⟩
            rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hch | hpar
            · let e : J := ⟨b, hch.ne_root⟩
              exact (hx v₁ h1).trans
                ((hx e (Or.inr (hT.isAncestor_treeParent_of_isChild hch))).symm.trans
                  (ih e v₂ (Or.inl rfl) h2))
            · let e : J := ⟨a, hpar.ne_root⟩
              exact (hx v₁ h1).trans ((hx e (Or.inl rfl)).symm.trans
                (ih e v₂ (Or.inr (hT.isAncestor_treeParent_of_isChild hpar)) h2))
        exact ⟨inp v₀, fun v => by
          rcases hT.connected v.1 o with ⟨p⟩; exact hwalk p v v₀ (Or.inl rfl) hv₀⟩
      rcases Finset.exists_max_image bad (T.vertexLength o) hbad_ne with ⟨i, hi_bad, himax⟩
      have hi_nu : ¬∃ x : NC, ∀ v : J, inc i v → inp v = x := (Finset.mem_filter.mp hi_bad).2
      have hci := hnot_unif_ch inp i hi_nu; have hij := hdc i hci
      have hj_not : dc i ∉ bad := fun hj => by
        have h1 := himax (dc i) hj; have h2 := hij.vertexLength_eq; omega
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj_not
      rcases hj_not with ⟨x, hx⟩
      have hfi : f inp i = h (x.1 (dc i)) := by
        simp only [f, hi_nu, hci, ↓reduceDIte]
        exact congrArg (fun z : NC => h (z.1 (dc i))) (hx ⟨dc i, hij.ne_root⟩ (Or.inl rfl))
      rw [mem_ncLang_iff]; rintro ⟨a, ha⟩
      exact hh_ne (x.1 (dc i)) ((hfi.symm.trans (ha i)).trans
        ((ha (dc i)).symm.trans (hf_unif inp (dc i) x hx)))
  · intro _; rw [commComplex_le_iff]; intro v hne
    have hsub : dualWindow f v ⊆ {hT.treeParent o v.1, v.1} := fun i hi => by
      rcases (mem_inputWindow_iff_exists_diff f i v).mp ((mem_dualWindow_iff f v i).mp hi) with
        ⟨w₁, w₂, hw, hne_f⟩
      by_contra hinot; apply hne_f
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hinot
      have hagree : ∀ v' : J, inc i v' → w₁ v' = w₂ v' := fun v' hv' =>
        hw v' fun heq => by
          subst heq; rcases hv' with h1 | h2
          · exact hinot.2 h1.symm
          · exact hinot.1 h2.symm
      by_cases hu1 : ∃ x : NC, ∀ v' : J, inc i v' → w₁ v' = x
      · rcases hu1 with ⟨x, hx⟩
        rw [hf_unif w₁ i x hx, hf_unif w₂ i x fun v' hv' => (hagree v' hv').symm.trans (hx v' hv')]
      · have hu2 : ¬∃ x : NC, ∀ v' : J, inc i v' → w₂ v' = x := by
          rintro ⟨x, hx⟩; exact hu1 ⟨x, fun v' hv' => (hagree v' hv').trans (hx v' hv')⟩
        simp only [f, hu1, hu2, ↓reduceDIte]; split_ifs with hc
        · exact congrArg (fun z : NC => h (z.1 (dc i)))
            (hagree ⟨dc i, (hdc i hc).ne_root⟩
              (Or.inr (hT.isAncestor_treeParent_of_isChild (hdc i hc))))
        · rfl
    exact ((graphComplex T).isRelLowerSet_faces
      (pair_mem_graphComplex_of_adj (hT.adj_treeParent v.2))).2 hsub hne

/-- Proposition (`finite.tex:758-760`): assuming `|A| ≥ 2`, `K` generates `NC_I` iff connected. -/
theorem generates_ncLang_iff {I A : Type*} [Finite I] [Finite A] [Nonempty I] [Nontrivial A]
    (K : PreAbstractSimplicialComplex I) : Generates K (ncLang I A) ↔ IsConnectedComplex K := by
  classical
  have : Fintype I := Fintype.ofFinite I; have : Fintype A := Fintype.ofFinite A
  by_cases hnt : Nontrivial I
  · constructor
    · intro hgen
      have hirred : IsIrreducibleLang (ncLang I A) := by
        rw [isIrreducibleLang_iff]; rintro ⟨I₀, I₁, hpart, hprod⟩; rw [isPartition_iff] at hpart
        rcases hpart with ⟨hdisj, huniv, ⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩
        rcases exists_pair_ne A with ⟨a, b, hab⟩
        let x₀ : I → A := fun i => if i ∈ I₀ then a else b
        let x₁ : I → A := fun i => if i ∈ I₁ then a else b
        have hi1_n0 : i₁ ∉ I₀ := fun h => hdisj.le_bot ⟨h, hi₁⟩
        have hi0_n1 : i₀ ∉ I₁ := fun h => hdisj.le_bot ⟨hi₀, h⟩
        have hx₀ : x₀ ∈ ncLang I A := fun ⟨c, hc⟩ => by
          have h1 : a = c := by simpa [x₀, hi₀] using hc i₀
          have h2 : b = c := by simpa [x₀, hi1_n0] using hc i₁
          exact hab (h1.trans h2.symm)
        have hx₁ : x₁ ∈ ncLang I A := fun ⟨c, hc⟩ => by
          have h1 : a = c := by simpa [x₁, hi₁] using hc i₁
          have h2 : b = c := by simpa [x₁, hi0_n1] using hc i₀
          exact hab (h1.trans h2.symm)
        rcases hprod (x₀ ∘ Subtype.val) ((mem_projLang_iff _ _ _).mpr ⟨x₀, hx₀, rfl⟩)
            (x₁ ∘ Subtype.val) ((mem_projLang_iff _ _ _).mpr ⟨x₁, hx₁, rfl⟩) with ⟨x, hxL, hx0, hx1⟩
        exact hxL ⟨a, fun i => by
          rcases Set.eq_univ_iff_forall.mp huniv i with hi0 | hi1
          · simpa [x₀, hi0] using congrFun hx0 ⟨i, hi0⟩
          · simpa [x₁, hi1] using congrFun hx1 ⟨i, hi1⟩⟩
      exact (isIrreducibleLang_iff_forall_generates_isConnected (ncLang I A)).mp hirred K hgen
    · intro hconn
      rcases ((isConnectedComplex_iff_oneSkeleton_connected K).mp hconn).exists_isTree_le with
        ⟨T, hTle, hT⟩
      exact (generates_ncLang_tree hT).mono (graphComplex_le_of_connected hT.connected hTle)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hnc : ncLang I A = ∅ := by
      ext x; simp only [mem_ncLang_iff, Set.mem_empty_iff_false, iff_false, not_not]
      obtain ⟨i₀⟩ := ‹Nonempty I›; exact ⟨x i₀, fun i => congrArg x (Subsingleton.elim i i₀)⟩
    have hgen_empty : Generates K (∅ : Set (I → A)) := by
      refine Generates.of_finite (B := Empty) (J := Fin 1) (fun x => Empty.elim (x 0)) ?_ ?_
      · rw [generatesFun_iff]; ext y
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun x => Empty.elim (x 0)
      · intro _ S hS; exfalso
        rcases (mem_commComplex_iff _ S).mp hS with ⟨⟨i, hi⟩, j, hj⟩
        rcases (mem_inputWindow_iff_exists_diff _ i j).mp
          ((mem_jointInputWindow_iff _ _ _).mp hj i hi) with ⟨x, _, _⟩
        exact Empty.elim (x j)
    rw [hnc]; exact ⟨fun _ => isConnectedComplex_of_subsingleton K, fun _ => hgen_empty⟩

/-- Proposition (`finite.tex:759-760`): minimal complexes generating `NC_I` are spanning trees. -/
theorem minimalGen_ncLang_iff {I A : Type*} [Finite I] [Finite A] [Nontrivial I] [Nontrivial A]
    (K : PreAbstractSimplicialComplex I) :
    MinimalGen K (ncLang I A) ↔ ∃ T : SimpleGraph I, T.IsTree ∧ K = graphComplex T :=
  minimalGen_tree_iff generates_ncLang_iff K

end NonConstant

end Papers.arxiv_2511_21226
end
