module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Ceragioli, Giuseppe Primiero, "A
   Proof System with Causal Labels (Part I): checking Individual Fairness and
   Intersectionality", arXiv:2507.14650, https://arxiv.org/abs/2507.14650. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2507_14650.CausalGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Finset.Card

/-!
# Global Markov Property and d-Separation Soundness for Causal Models

Proves Pearl's d-separation soundness theorem (Global Markov property) for finite Bayesian
networks (`CausalModel`) over a `CausalGraph`, bridging the graphical d-separation criterion of
Section 3 (`main.tex:366-441`) to Conditional Independence (Definition 3.1, `main.tex:350-355`)
under standard Lean axioms.

## Main definitions

* `CausalGraph.ancestralSet` and `CausalGraph.moralAvoiding`: the ancestral closure of a vertex
  set and the moralized undirected graph restricted to `A \ Z`.
* `CausalModel`: a finite directed graphical model (Bayesian network) over a `CausalGraph V`,
  consisting of local conditional probability distributions `cpt v` depending only on the
  immediate parents of `v`.
* `CausalModel.jointPMF`: the factorized joint distribution `P(x) = ∏ v, cpt v x (x v)`.
* `CausalModel.CondIndepGiven`: conditional independence `P(t = δ | a = α, Z = z) =
  P(t = δ | Z = z)` for a context `Z` and variables `a, t` (Definition 3.1, `main.tex:350-355`).

## Main results

* `CausalGraph.moralAvoiding_not_reachable_of_dSeparated`: Lauritzen–Dawid–Larsen–Leimer
  moral-graph separation theorem from d-separation.
* `CausalModel.sum_prod_cpt_eq_one`: sink-peeling normalization for arbitrary vertex subsets.
* `CausalModel.marginal_ancestral`: ancestral marginalization
  `P(x_A) = ∏ v ∈ A, cpt v x (x v)`.
* `CausalModel.dSeparated_implies_condIndep`: **Pearl's Global Markov / d-Separation Soundness** —
  if `a` and `t` are d-separated by `Z` in `M.dag`, then `a` and `t` are conditionally independent
  given `Z` under `M.jointPMF`.
-/

public section

namespace Papers.arxiv_2507_14650

open scoped ENNReal

section MoralGraphSeparation

variable {V : Type*} (G : CausalGraph V)

/-- Ancestral closure of a set `S ⊆ V`: vertices having a descendant in `S`. -/
def CausalGraph.ancestralSet (S : Set V) : Set V :=
  {u | G.IsAncestorOfSet S u}

lemma CausalGraph.mem_ancestralSet_iff {S : Set V} {u : V} :
    u ∈ G.ancestralSet S ↔ G.IsAncestorOfSet S u := Iff.rfl

/-- The moralized undirected graph on `A \ Z`: distinct vertices `u, w ∈ A \ Z` are adjacent iff
they share a directed edge in `G` or have a common child `c ∈ A`. -/
def CausalGraph.moralAvoiding (A Z : Set V) : SimpleGraph {u : V // u ∈ A ∧ u ∉ Z} where
  Adj u w := u ≠ w ∧
    (G.ImmediateCause u.1 w.1 ∨ G.ImmediateCause w.1 u.1 ∨
      ∃ c ∈ A, G.ImmediateCause u.1 c ∧ G.ImmediateCause w.1 c)
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | ⟨c, hc, h1, h2⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨c, hc, h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `u` has a directed path to `s` in `G` whose vertices strictly before `s` lie outside `Z`. -/
private inductive DirPathAvoiding (Z : Set V) : V → V → Prop where
  | refl (s : V) : DirPathAvoiding Z s s
  | step {u v s : V} : u ∉ Z → G.ImmediateCause u v → DirPathAvoiding Z v s →
      DirPathAvoiding Z u s

/-- Every vertex in `Anc({a, t} ∪ Z) \ Z` either lies in `Anc(Z)` or has a `Z`-avoiding directed
path to `a` or `t`. -/
private lemma mem_anc_split {Z : Set V} {a t v : V}
    (hv : v ∈ G.ancestralSet ({a, t} ∪ Z)) (hvZ : v ∉ Z) :
    G.IsAncestorOfSet Z v ∨ DirPathAvoiding G Z v a ∨ DirPathAvoiding G Z v t := by
  rw [G.mem_ancestralSet_iff, G.isAncestorOfSet_iff] at hv
  obtain ⟨y, hy, hvy⟩ := hv
  rw [G.isDescendant_iff] at hvy
  induction hvy using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases hy with (rfl | rfl) | hyZ
    · exact Or.inr (Or.inl (.refl _))
    · exact Or.inr (Or.inr (.refl _))
    · exact absurd hyZ hvZ
  | @head u w huv _ ih =>
    by_cases hwZ : w ∈ Z
    · exact Or.inl (G.isAncestorOfSet_iff.mpr ⟨w, hwZ, G.isDescendant_of_immediateCause huv⟩)
    · rcases ih hwZ with hanc | hpa | hpt
      · exact Or.inl (G.isAncestorOfSet_of_descendant (G.isDescendant_of_immediateCause huv) hanc)
      · exact Or.inr (Or.inl (.step hvZ huv hpa))
      · exact Or.inr (Or.inr (.step hvZ huv hpt))

/-- A `Z`-avoiding directed path `u →* s` lifts to an unblocked undirected walk `w : Walk u s`
that remains unblocked when prepended with any incoming or outgoing edge at `u` (when `u ∉ Z`).
-/
private lemma exists_forward_unblocked_walk {Z : Set V} {u s : V}
    (h : DirPathAvoiding G Z u s) :
    ∃ w : G.underlying.Walk u s,
      ¬ G.WalkBlocked Z w ∧
      (∀ (x : V) (hxu : G.underlying.Adj x u), ¬ G.WalkBlocked Z (.cons hxu w)) := by
  induction h with
  | refl s =>
    exact ⟨.nil, by simp, fun _ _ ↦ by simp⟩
  | @step u v s huZ huv hrest ih =>
    obtain ⟨w, _, hw_pre⟩ := ih
    have hadj : G.underlying.Adj u v := G.underlying_adj_iff.mpr (Or.inl huv)
    have hcons_unb : ¬ G.WalkBlocked Z (.cons hadj w) := hw_pre u hadj
    refine ⟨.cons hadj w, hcons_unb, ?_⟩
    intro x hxu
    rw [CausalGraph.walkBlocked_cons_cons]
    push Not
    refine ⟨?_, hcons_unb⟩
    intro htrip
    have hnoncol : G.IsNonCollider x u v := G.isNonCollider_of_immediateCause_right hxu huv
    exact huZ ((G.tripleBlocked_of_nonCollider_iff hnoncol).mp htrip)

/-- Recursive lifting predicate on a moral walk: every step is either an edge of `G.underlying` or
a moral edge with common child in `Anc(Z)`, and every strict interior vertex lies in `Anc(Z)`. -/
private def GoodMoralWalk {A Z : Set V} :
    ∀ {u v : {x : V // x ∈ A ∧ x ∉ Z}}, (G.moralAvoiding A Z).Walk u v → Prop
  | _, _, .nil => True
  | _, _, .cons (u := x) (v := y) _ .nil =>
    G.underlying.Adj x.1 y.1 ∨
      ∃ c ∈ A, G.ImmediateCause x.1 c ∧ G.ImmediateCause y.1 c ∧ G.IsAncestorOfSet Z c
  | _, _, .cons (u := x) (v := y) _ (.cons h rest) =>
    (G.underlying.Adj x.1 y.1 ∨
      ∃ c ∈ A, G.ImmediateCause x.1 c ∧ G.ImmediateCause y.1 c ∧ G.IsAncestorOfSet Z c) ∧
    G.IsAncestorOfSet Z y.1 ∧
    GoodMoralWalk (.cons h rest)

/-- Helper: appending two nonempty unblocked walks through a vertex in `Anc(Z) \ Z` stays
unblocked. -/
private lemma not_walkBlocked_append_of_ancestor {Z : Set V} {u v w : V}
    {p : G.underlying.Walk u v} {q : G.underlying.Walk v w}
    (hp_ne : ¬ p.Nil) (hq_ne : ¬ q.Nil)
    (hp : ¬ G.WalkBlocked Z p) (hq : ¬ G.WalkBlocked Z q)
    (hv_anc : G.IsAncestorOfSet Z v) (hvZ : v ∉ Z) :
    ¬ G.WalkBlocked Z (p.append q) ∧ ¬ (p.append q).Nil := by
  cases q with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hq_ne
  | cons h1 tail =>
    refine ⟨?_, ?_⟩
    · rw [G.walkBlocked_append_cons_iff Z p hp_ne h1 tail]
      push Not
      refine ⟨hp, ?_, hq⟩
      exact G.not_tripleBlocked_of_ancestor_not_mem
        (SimpleGraph.Walk.adj_penultimate hp_ne) h1 hv_anc hvZ
    · cases p with
      | nil => exact absurd SimpleGraph.Walk.Nil.nil hp_ne
      | cons _ _ => simp

/-- Lifting a `GoodMoralWalk` to an unblocked walk in `G.underlying`. -/
private lemma exists_unblocked_of_goodMoralWalk {A Z : Set V}
    {u v : {x : V // x ∈ A ∧ x ∉ Z}} (q : (G.moralAvoiding A Z).Walk u v)
    (hq : GoodMoralWalk G q) :
    ∃ w : G.underlying.Walk u.1 v.1, ¬ G.WalkBlocked Z w ∧
      (q.Nil → w.Nil) ∧ (¬ q.Nil → ¬ w.Nil) := by
  induction q with
  | nil =>
    exact ⟨.nil, by simp, fun _ ↦ SimpleGraph.Walk.Nil.nil,
      fun h ↦ absurd SimpleGraph.Walk.Nil.nil h⟩
  | @cons x y z hxy rest ih =>
    have hstep : G.underlying.Adj x.1 y.1 ∨
        ∃ c ∈ A, G.ImmediateCause x.1 c ∧ G.ImmediateCause y.1 c ∧ G.IsAncestorOfSet Z c := by
      cases rest with
      | nil => exact hq
      | cons _ _ => exact hq.1
    have hseg : ∃ e : G.underlying.Walk x.1 y.1, ¬ G.WalkBlocked Z e ∧ ¬ e.Nil := by
      rcases hstep with hadj | ⟨c, _, hxc, hyc, hanc⟩
      · exact ⟨.cons hadj .nil, by simp, by simp⟩
      · have h1 : G.underlying.Adj x.1 c := G.underlying_adj_iff.mpr (Or.inl hxc)
        have h2 : G.underlying.Adj c y.1 := G.underlying_adj_iff.mpr (Or.inr hyc)
        refine ⟨.cons h1 (.cons h2 .nil), ?_, by simp⟩
        rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_nil, or_false]
        intro hb
        have hcol : G.IsCollider x.1 c y.1 := G.isCollider_iff.mpr ⟨hxc, hyc⟩
        exact ((G.tripleBlocked_of_collider_iff hcol).mp hb) hanc
    obtain ⟨e, he_unb, he_ne⟩ := hseg
    cases rest with
    | nil =>
      exact ⟨e, he_unb, fun h ↦ absurd h (by simp), fun _ ↦ he_ne⟩
    | cons hyw rest' =>
      have hy_anc : G.IsAncestorOfSet Z y.1 := hq.2.1
      have hrest_good : GoodMoralWalk G (.cons hyw rest') := hq.2.2
      obtain ⟨w', hw'_unb, _, hw'_ne⟩ := ih hrest_good
      have ⟨hcomb_unb, hcomb_ne⟩ := not_walkBlocked_append_of_ancestor G he_ne (hw'_ne (by simp))
        he_unb hw'_unb hy_anc y.2.2
      exact ⟨e.append w', hcomb_unb, fun h ↦ absurd h (by simp), fun _ ↦ hcomb_ne⟩

/-- Helper: splitting a walk `q` at a vertex `m` produces strictly shorter prefix/suffix walks. -/
private lemma goodMoralWalk_of_minimal {Z : Set V} {a t : V}
    (hA : ∀ x : V, x ∈ G.ancestralSet ({a, t} ∪ Z) → x ∉ Z →
      G.IsAncestorOfSet Z x ∨ DirPathAvoiding G Z x a ∨ DirPathAvoiding G Z x t)
    {u v : {x : V // x ∈ G.ancestralSet ({a, t} ∪ Z) ∧ x ∉ Z}}
    (q : (G.moralAvoiding (G.ancestralSet ({a, t} ∪ Z)) Z).Walk u v)
    (hu : DirPathAvoiding G Z u.1 a) (hv : DirPathAvoiding G Z v.1 t)
    (hmin : ∀ (u' v' : {x : V // x ∈ G.ancestralSet ({a, t} ∪ Z) ∧ x ∉ Z})
      (q' : (G.moralAvoiding (G.ancestralSet ({a, t} ∪ Z)) Z).Walk u' v'),
      DirPathAvoiding G Z u'.1 a → DirPathAvoiding G Z v'.1 t → q.length ≤ q'.length) :
    GoodMoralWalk G q := by
  let A := G.ancestralSet ({a, t} ∪ Z)
  have hedge : ∀ {x y : {w : V // w ∈ A ∧ w ∉ Z}}
      (hxy : (G.moralAvoiding A Z).Adj x y)
      (p₁ : (G.moralAvoiding A Z).Walk u x) (p₂ : (G.moralAvoiding A Z).Walk y v),
      p₁.length + 1 + p₂.length = q.length →
      G.underlying.Adj x.1 y.1 ∨
        ∃ c ∈ A, G.ImmediateCause x.1 c ∧ G.ImmediateCause y.1 c ∧ G.IsAncestorOfSet Z c := by
    intro x y hxy p₁ p₂ hlen
    rcases hxy.2 with h1 | h2 | ⟨c, hcA, hxc, hyc⟩
    · exact Or.inl (G.underlying_adj_iff.mpr (Or.inl h1))
    · exact Or.inl (G.underlying_adj_iff.mpr (Or.inr h2))
    · by_cases hanc : G.IsAncestorOfSet Z c
      · exact Or.inr ⟨c, hcA, hxc, hyc, hanc⟩
      · exfalso
        have hcZ : c ∉ Z := fun hc ↦ hanc (G.isAncestorOfSet_of_mem hc)
        rcases hA c hcA hcZ with hanc' | hca | hct
        · exact hanc hanc'
        · have hy_a : DirPathAvoiding G Z y.1 a := .step y.2.2 hyc hca
          have hle := hmin y v p₂ hy_a hv
          omega
        · have hx_t : DirPathAvoiding G Z x.1 t := .step x.2.2 hxc hct
          have hle := hmin u x p₁ hu hx_t
          omega
  suffices hsuf : ∀ {x y : {w : V // w ∈ A ∧ w ∉ Z}}
      (s : (G.moralAvoiding A Z).Walk x y)
      (pref : (G.moralAvoiding A Z).Walk u x),
      y = v → pref.length + s.length = q.length → GoodMoralWalk G s by
    exact hsuf q .nil rfl (by simp)
  intro x y s
  induction s with
  | nil => intro _ _ _; trivial
  | cons hxy rest ih =>
    rename_i x₀ z w
    intro pref hwy hlen
    subst hwy
    have hstep := hedge hxy pref rest (by simp at hlen; omega)
    cases rest with
    | nil => exact hstep
    | cons hyw rest' =>
      refine ⟨hstep, ?_, ?_⟩
      · have hy_not_a : ¬ DirPathAvoiding G Z z.1 a := by
          intro hya
          have hle := hmin z w (.cons hyw rest') hya hv
          simp at hlen hle
          omega
        have hy_not_t : ¬ DirPathAvoiding G Z z.1 t := by
          intro hyt
          have hle := hmin u z (pref.concat hxy) hu hyt
          simp at hlen hle
          omega
        rcases hA z.1 z.2.1 z.2.2 with hanc | hya | hyt
        · exact hanc
        · exact absurd hya hy_not_a
        · exact absurd hyt hy_not_t
      · exact ih (pref.concat hxy) rfl (by simp at hlen ⊢; omega)

/-- Helper: appending a right walk that tolerates any prepended edge preserves unblockedness. -/
private lemma not_walkBlocked_append_right_open {Z : Set V} {a' b' c' : V}
    (p : G.underlying.Walk a' b') (q : G.underlying.Walk b' c')
    (hp : ¬ G.WalkBlocked Z p) (hq : ¬ G.WalkBlocked Z q)
    (hq_pre : ∀ (x : V) (hxb : G.underlying.Adj x b'), ¬ G.WalkBlocked Z (.cons hxb q)) :
    ¬ G.WalkBlocked Z (p.append q) := by
  cases p with
  | nil => simpa using hq
  | cons h1 tail =>
    cases q with
    | nil => simpa using hp
    | cons h2 rest2 =>
      have hne : ¬ (SimpleGraph.Walk.cons h1 tail).Nil := by simp
      rw [G.walkBlocked_append_cons_iff Z _ hne h2 rest2]
      push Not
      refine ⟨hp, ?_, hq⟩
      have hpre := hq_pre (SimpleGraph.Walk.cons h1 tail).penultimate
        (SimpleGraph.Walk.adj_penultimate hne)
      rw [CausalGraph.walkBlocked_cons_cons] at hpre
      exact fun ht ↦ hpre (Or.inl ht)

/-- Helper: prepending the reverse of a walk that tolerates any prepended edge preserves
unblockedness. -/
private lemma not_walkBlocked_append_left_rev_open {Z : Set V} {a' b' c' : V}
    (p : G.underlying.Walk b' a') (q : G.underlying.Walk b' c')
    (hp : ¬ G.WalkBlocked Z p) (hq : ¬ G.WalkBlocked Z q)
    (hp_pre : ∀ (x : V) (hxb : G.underlying.Adj x b'), ¬ G.WalkBlocked Z (.cons hxb p)) :
    ¬ G.WalkBlocked Z (p.reverse.append q) := by
  cases q with
  | nil =>
    rw [SimpleGraph.Walk.append_nil, G.walkBlocked_reverse_iff]
    exact hp
  | cons h2 rest2 =>
    rename_i v2
    cases p with
    | nil => simpa using hq
    | cons h1 rest1 =>
      rename_i v1
      have hrev_ne : ¬ (SimpleGraph.Walk.cons h1 rest1).reverse.Nil := by
        intro hnil
        have := SimpleGraph.Walk.Nil.length_eq_zero hnil
        simp at this
      rw [G.walkBlocked_append_cons_iff Z _ hrev_ne h2 rest2]
      push Not
      refine ⟨?_, ?_, hq⟩
      · rw [G.walkBlocked_reverse_iff]
        exact hp
      · have hpen : (SimpleGraph.Walk.cons h1 rest1).reverse.penultimate = v1 := by
          rw [SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append]
          exact SimpleGraph.Walk.penultimate_concat _ _
        rw [hpen]
        have hpre := hp_pre v2 h2.symm
        rw [CausalGraph.walkBlocked_cons_cons] at hpre
        intro htrip
        exact hpre (Or.inl (G.tripleBlocked_symm.mp htrip))

/-- Lauritzen–Dawid–Larsen–Leimer moral-graph separation theorem: if `a` and `t` are d-separated
by `Z` in `G` (with `a, t ∉ Z`), then `a` and `t` are not reachable from each other in the
moral graph `moralAvoiding G (Anc({a, t} ∪ Z)) Z`. -/
theorem CausalGraph.moralAvoiding_not_reachable_of_dSeparated {Z : Set V} {a t : V}
    (haZ : a ∉ Z) (htZ : t ∉ Z) (hd : G.DSeparated Z a t) :
    let A := G.ancestralSet ({a, t} ∪ Z)
    have haA : a ∈ A :=
      G.mem_ancestralSet_iff.mpr (G.isAncestorOfSet_of_mem (Or.inl (Or.inl rfl)))
    have htA : t ∈ A :=
      G.mem_ancestralSet_iff.mpr (G.isAncestorOfSet_of_mem (Or.inl (Or.inr rfl)))
    ¬ (G.moralAvoiding A Z).Reachable ⟨a, haA, haZ⟩ ⟨t, htA, htZ⟩ := by
  classical
  intro A haA htA hreach
  obtain ⟨p₀⟩ := hreach
  let P : ℕ → Prop := fun n ↦
    ∃ (u v : {x : V // x ∈ A ∧ x ∉ Z}) (q : (G.moralAvoiding A Z).Walk u v),
      DirPathAvoiding G Z u.1 a ∧ DirPathAvoiding G Z v.1 t ∧ q.length = n
  have hex : ∃ n, P n := ⟨p₀.length, ⟨a, haA, haZ⟩, ⟨t, htA, htZ⟩, p₀, .refl a, .refl t, rfl⟩
  obtain ⟨u, v, q, hu, hv, hqlen⟩ := Nat.find_spec hex
  have hmin : ∀ (u' v' : {x : V // x ∈ A ∧ x ∉ Z}) (q' : (G.moralAvoiding A Z).Walk u' v'),
      DirPathAvoiding G Z u'.1 a → DirPathAvoiding G Z v'.1 t → q.length ≤ q'.length := by
    intro u' v' q' hu' hv'
    rw [hqlen]
    exact Nat.find_min' hex ⟨u', v', q', hu', hv', rfl⟩
  have hgood : GoodMoralWalk G q :=
    goodMoralWalk_of_minimal G (fun x hxA hxZ ↦ mem_anc_split G hxA hxZ) q hu hv hmin
  obtain ⟨w_mid, hw_mid_unb, _, _⟩ := exists_unblocked_of_goodMoralWalk G q hgood
  obtain ⟨w_a, hw_a_unb, hw_a_pre⟩ := exists_forward_unblocked_walk G hu
  obtain ⟨w_t, hw_t_unb, hw_t_pre⟩ := exists_forward_unblocked_walk G hv
  have hmt : ¬ G.WalkBlocked Z (w_mid.append w_t) :=
    not_walkBlocked_append_right_open G w_mid w_t hw_mid_unb hw_t_unb hw_t_pre
  have htotal : ¬ G.WalkBlocked Z (w_a.reverse.append (w_mid.append w_t)) :=
    not_walkBlocked_append_left_rev_open G w_a (w_mid.append w_t) hw_a_unb hmt hw_a_pre
  exact htotal ((G.dSeparated_iff_all_walks_blocked.mp hd).2 _)

end MoralGraphSeparation

section CausalModels

/-- Every nonempty finite subset of vertices in a `CausalGraph` has a sink (a vertex with no
outgoing immediate causal edge inside the subset). -/
lemma CausalGraph.exists_sink_of_nonempty {V : Type*} (G : CausalGraph V) {S : Finset V}
    (hS : S.Nonempty) :
    ∃ s ∈ S, ∀ w ∈ S, ¬ G.ImmediateCause s w := by
  classical
  let descCard : V → ℕ := fun u ↦ (S.filter (fun w ↦ G.IsDescendant u w)).card
  obtain ⟨s, hsS, hmin⟩ := Finset.exists_min_image S descCard hS
  refine ⟨s, hsS, fun w hwS hsw ↦ ?_⟩
  have hsub : S.filter (fun z ↦ G.IsDescendant w z) ⊂ S.filter (fun z ↦ G.IsDescendant s z) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, G.isDescendant_trans (G.isDescendant_of_immediateCause hsw) hz.2⟩
    · intro heq
      have hs_mem : s ∈ S.filter (fun z ↦ G.IsDescendant s z) := by
        simp [hsS, G.isDescendant_refl]
      rw [← heq, Finset.mem_filter] at hs_mem
      exact G.ne_of_immediateCause hsw (G.isDescendant_antisymm
        (G.isDescendant_of_immediateCause hsw) hs_mem.2)
  have hlt : descCard w < descCard s := Finset.card_lt_card hsub
  exact absurd (hmin w hwS) (not_le_of_gt hlt)

/-- A finite causal Bayesian network (`CausalModel`) over a `CausalGraph V`: each variable `v`
carries a local conditional probability distribution `cpt v` depending only on the immediate
causal parents of `v` in `dag`. -/
structure CausalModel (V : Type*) [Fintype V] (Val : V → Type*) [∀ v, Fintype (Val v)] where
  /-- The underlying acyclic causal graph. -/
  dag : CausalGraph V
  /-- Local conditional probability table for each variable `v`, written as a function of a full
  assignment constrained by `cpt_depends_on_parents`. -/
  cpt : (v : V) → ((u : V) → Val u) → PMF (Val v)
  /-- Local Markov parent-dependence condition: `cpt v x` depends only on `x u` for parents
  `u ▷ v`. -/
  cpt_depends_on_parents : ∀ (v : V) (x y : (u : V) → Val u),
    (∀ u, dag.ImmediateCause u v → x u = y u) → cpt v x = cpt v y

namespace CausalModel

variable {V : Type*} [Fintype V] {Val : V → Type*} [∀ v, Fintype (Val v)]

/-- Sink-peeling normalization lemma: for ANY subset `S : Finset V` and reference assignment `x₀`,
summing `∏ v ∈ S, M.cpt v x (x v)` over all full assignments `x` agreeing with `x₀` outside `S`
equals `1`. -/
theorem sum_prod_cpt_eq_one [DecidableEq V] [∀ v, DecidableEq (Val v)] (M : CausalModel V Val)
    (S : Finset V) (x₀ : (v : V) → Val v) :
    (∑ x : (v : V) → Val v with ∀ v ∉ S, x v = x₀ v, ∏ v ∈ S, M.cpt v x (x v)) = 1 := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S x₀ with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_eq_single x₀]
      · simp
      · intro x hx hne'
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, not_false_eq_true,
          forall_true_left, true_and] at hx
        exact absurd (funext hx) hne'
      · intro hnot
        exact absurd (by simp) hnot
    · obtain ⟨s, hsS, hsink⟩ := M.dag.exists_sink_of_nonempty hne
      let S' := S.erase s
      have hcard' : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hsS
      let T := Finset.univ.filter (fun x : (v : V) → Val v ↦ ∀ v ∉ S, x v = x₀ v)
      let T' := Finset.univ.filter (fun x' : (v : V) → Val v ↦ ∀ v ∉ S', x' v = x₀ v)
      have hbij : (∑ x ∈ T, ∏ v ∈ S, M.cpt v x (x v)) =
          ∑ p ∈ T' ×ˢ (Finset.univ : Finset (Val s)),
            ∏ v ∈ S, M.cpt v (Function.update p.1 s p.2) (Function.update p.1 s p.2 v) := by
        symm
        refine Finset.sum_bij (fun p _ ↦ Function.update p.1 s p.2) ?_ ?_ ?_ ?_
        · intro ⟨x', val⟩ hp
          simp only [Finset.mem_product, Finset.mem_univ, and_true, T', Finset.mem_filter,
            true_and] at hp
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hvS
          have hvs : v ≠ s := fun h ↦ hvS (h ▸ hsS)
          rw [Function.update_of_ne hvs]
          exact hp v (by simp [S', hvS])
        · intro ⟨x₁, v₁⟩ h1 ⟨x₂, v₂⟩ h2 heq
          simp only [Finset.mem_product, Finset.mem_univ, and_true, T', Finset.mem_filter,
            true_and] at h1 h2
          have hv : v₁ = v₂ := by
            have := congrFun heq s
            simpa using this
          subst hv
          refine Prod.ext ?_ rfl
          funext v
          by_cases hvs : v = s
          · dsimp only
            rw [hvs, h1 s (by simp [S']), h2 s (by simp [S'])]
          · have := congrFun heq v
            simpa [Function.update_of_ne hvs] using this
        · intro x hx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨(Function.update x s (x₀ s), x s), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, and_true, T', Finset.mem_filter,
              true_and]
            intro v hvS'
            by_cases hvs : v = s
            · subst hvs; simp
            · rw [Function.update_of_ne hvs]
              have hvS : v ∉ S := fun h ↦ hvS' (Finset.mem_erase.mpr ⟨hvs, h⟩)
              exact hx v hvS
          · funext v
            by_cases hvs : v = s
            · subst hvs; simp
            · simp [Function.update_of_ne hvs]
        · intro _ _; rfl
      have hT_eq : (∑ x : (v : V) → Val v with ∀ v ∉ S, x v = x₀ v, ∏ v ∈ S, M.cpt v x (x v)) =
          ∑ x ∈ T, ∏ v ∈ S, M.cpt v x (x v) := by
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext x; simp [T]
      rw [hT_eq, hbij, Finset.sum_product]
      have hinner : ∀ x' ∈ T',
          (∑ val : Val s, ∏ v ∈ S,
            M.cpt v (Function.update x' s val) (Function.update x' s val v)) =
          ∏ v ∈ S', M.cpt v x' (x' v) := by
        intro x' _
        have hterm : ∀ val : Val s,
            (∏ v ∈ S, M.cpt v (Function.update x' s val) (Function.update x' s val v)) =
            (∏ v ∈ S', M.cpt v x' (x' v)) * M.cpt s x' val := by
          intro val
          rw [← Finset.mul_prod_erase S _ hsS, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun v hv ↦ ?_
            have hvs : v ≠ s := (Finset.mem_erase.mp hv).1
            have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
            rw [Function.update_of_ne hvs]
            have hcpt : M.cpt v (Function.update x' s val) = M.cpt v x' := by
              apply M.cpt_depends_on_parents
              intro u huv
              have hus : u ≠ s := fun h ↦ hsink v hvS (h ▸ huv)
              exact Function.update_of_ne hus _ _
            rw [hcpt]
          · rw [Function.update_self]
            have hcpt : M.cpt s (Function.update x' s val) = M.cpt s x' := by
              apply M.cpt_depends_on_parents
              intro u hus
              have hne' : u ≠ s := M.dag.ne_of_immediateCause hus
              exact Function.update_of_ne hne' _ _
            rw [hcpt]
        simp_rw [hterm, ← Finset.mul_sum]
        have hpmf : (∑ val : Val s, M.cpt s x' val) = 1 := by
          have h := (M.cpt s x').tsum_coe
          rw [tsum_fintype] at h
          exact h
        rw [hpmf, mul_one]
      rw [Finset.sum_congr rfl hinner]
      have hT'_eq : (∑ x' ∈ T', ∏ v ∈ S', M.cpt v x' (x' v)) =
          ∑ x : (v : V) → Val v with ∀ v ∉ S', x v = x₀ v, ∏ v ∈ S', M.cpt v x (x v) := by
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext x; simp [T']
      rw [hT'_eq]
      exact ih S'.card hcard' S' x₀ rfl

/-- The factorized joint probability mass function of a finite `CausalModel`:
`P(x) = ∏ v, M.cpt v x (x v)`. -/
noncomputable def jointPMF [∀ v, Nonempty (Val v)] (M : CausalModel V Val) :
    PMF ((v : V) → Val v) := by
  classical
  refine PMF.ofFintype (fun x ↦ ∏ v : V, M.cpt v x (x v)) ?_
  let x₀ : (v : V) → Val v := fun v ↦ Classical.arbitrary (Val v)
  have h := M.sum_prod_cpt_eq_one Finset.univ x₀
  simpa using h

lemma jointPMF_apply [∀ v, Nonempty (Val v)] (M : CausalModel V Val) (x : (v : V) → Val v) :
    M.jointPMF x = ∏ v : V, M.cpt v x (x v) := by
  classical
  unfold jointPMF
  exact PMF.ofFintype_apply _ _

/-- Ancestral marginalization: for any ancestral subset `A : Finset V` (closed under immediate
parents), summing `M.jointPMF` over all assignments agreeing with `x₀` on `A` equals the product
of local conditional probabilities over `A`. -/
theorem marginal_ancestral [DecidableEq V] [∀ v, DecidableEq (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val)
    (A : Finset V) (hA : ∀ u v, M.dag.ImmediateCause u v → v ∈ A → u ∈ A)
    (x₀ : (v : V) → Val v) :
    (∑ x : (v : V) → Val v with ∀ v ∈ A, x v = x₀ v, M.jointPMF x) =
      ∏ v ∈ A, M.cpt v x₀ (x₀ v) := by
  classical
  have hrew : ∀ x : (v : V) → Val v, (∀ v ∈ A, x v = x₀ v) →
      M.jointPMF x = (∏ v ∈ A, M.cpt v x₀ (x₀ v)) * ∏ v ∈ Aᶜ, M.cpt v x (x v) := by
    intro x hx
    rw [M.jointPMF_apply, ← Finset.prod_mul_prod_compl A (fun v ↦ M.cpt v x (x v))]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [hx v hv]
    congr 1
    apply M.cpt_depends_on_parents
    intro u huv
    exact hx u (hA u v huv hv)
  have hsum : (∑ x : (v : V) → Val v with ∀ v ∈ A, x v = x₀ v, M.jointPMF x) =
      (∏ v ∈ A, M.cpt v x₀ (x₀ v)) *
        ∑ x : (v : V) → Val v with ∀ v ∉ Aᶜ, x v = x₀ v, ∏ v ∈ Aᶜ, M.cpt v x (x v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext x
      simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hrew x (fun v hv ↦ hx v (by simp [hv]))
  rw [hsum, M.sum_prod_cpt_eq_one Aᶜ x₀, mul_one]

/-- Conditional probability `P(t = δ | P)` under `M.jointPMF`: `P(P ∧ t = δ) / P(P)`. -/
noncomputable def condProb [DecidableEq V] [∀ v, Nonempty (Val v)] (M : CausalModel V Val)
    (P : ((v : V) → Val v) → Prop) [DecidablePred P] (t : V) (δ : Val t)
    [DecidableEq (Val t)] : ℝ≥0∞ :=
  (∑ x : (v : V) → Val v with P x ∧ x t = δ, M.jointPMF x) /
    (∑ x : (v : V) → Val v with P x, M.jointPMF x)

lemma condProb_eq_div [DecidableEq V] [∀ v, Nonempty (Val v)] (M : CausalModel V Val)
    (P : ((v : V) → Val v) → Prop) [DecidablePred P] (t : V) (δ : Val t)
    [DecidableEq (Val t)] :
    M.condProb P t δ =
      (∑ x : (v : V) → Val v with P x ∧ x t = δ, M.jointPMF x) /
        (∑ x : (v : V) → Val v with P x, M.jointPMF x) := by
  rw [condProb]

/-- Conditional independence of `t` and `a` given `Z = z` (Definition 3.1, `main.tex:350-355`):
`P(t = δ | a = α, Z = z) = P(t = δ | Z = z)` for every `α : Val a` with `P(a = α, Z = z) > 0`
and every `δ : Val t`. -/
def CondIndepGiven [∀ v, Nonempty (Val v)] (M : CausalModel V Val)
    (Z : Finset V) (a t : V) (z : (v : V) → Val v) : Prop := by
  classical
  exact ∀ (α : Val a) (δ : Val t),
    (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧ x a = α, M.jointPMF x) ≠ 0 →
    M.condProb (fun x ↦ (∀ u ∈ Z, x u = z u) ∧ x a = α) t δ =
      M.condProb (fun x ↦ ∀ u ∈ Z, x u = z u) t δ

lemma condIndepGiven_iff [DecidableEq V] [∀ v, DecidableEq (Val v)] [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val) (Z : Finset V) (a t : V) (z : (v : V) → Val v) :
    M.CondIndepGiven Z a t z ↔
      ∀ (α : Val a) (δ : Val t),
        (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧ x a = α, M.jointPMF x) ≠ 0 →
        M.condProb (fun x ↦ (∀ u ∈ Z, x u = z u) ∧ x a = α) t δ =
          M.condProb (fun x ↦ ∀ u ∈ Z, x u = z u) t δ := by
  have hEq : ∀ {P Q : ((v : V) → Val v) → Prop} {d1 : DecidablePred P} {d2 : DecidablePred Q}
      {inst1 inst2 : Fintype ((v : V) → Val v)},
      (∀ x, P x ↔ Q x) →
      ∑ x ∈ @Finset.filter _ P d1 (@Finset.univ _ inst1), M.jointPMF x =
        ∑ x ∈ @Finset.filter _ Q d2 (@Finset.univ _ inst2), M.jointPMF x := by
    intro P Q d1 d2 inst1 inst2 hPQ
    have : inst1 = inst2 := Subsingleton.elim _ _
    subst this
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp [hPQ]
  unfold CondIndepGiven
  constructor <;> intro h α δ hpos
  · have heq := h α δ (fun hz ↦ hpos ((hEq (fun _ ↦ Iff.rfl)).trans hz))
    simp only [condProb_eq_div] at heq ⊢
    convert heq using 2 <;> exact hEq (fun _ ↦ Iff.rfl)
  · have heq := h α δ (fun hz ↦ hpos ((hEq (fun _ ↦ Iff.rfl)).trans hz))
    simp only [condProb_eq_div] at heq ⊢
    convert heq using 2 <;> exact hEq (fun _ ↦ Iff.rfl)

/-- **Pearl's Global Markov / d-Separation Soundness Theorem** (`main.tex:350-441`):
for any finite causal Bayesian network `M` over a `CausalGraph V`, if `a` and `t` are d-separated
by `Z` in `M.dag` (with `a, t ∉ Z`), then `t` and `a` are conditionally independent given any
value assignment `z` to `Z` under `M.jointPMF`. -/
theorem dSeparated_implies_condIndep [∀ v, Nonempty (Val v)]
    (M : CausalModel V Val) {Z : Finset V} {a t : V}
    (haZ : a ∉ Z) (htZ : t ∉ Z) (hd : M.dag.DSeparated (Z : Set V) a t)
    (z : (v : V) → Val v) :
    M.CondIndepGiven Z a t z := by
  classical
  -- Step 1: Ancestral closure `A = Anc({a, t} ∪ Z)`.
  let S₀ : Set V := {a, t} ∪ (Z : Set V)
  let A : Finset V := Finset.univ.filter (fun u ↦ M.dag.IsAncestorOfSet S₀ u)
  have hA_mem : ∀ u, u ∈ A ↔ u ∈ M.dag.ancestralSet S₀ := by
    intro u; simp [A, CausalGraph.ancestralSet]
  have hA_anc : ∀ u v, M.dag.ImmediateCause u v → v ∈ A → u ∈ A := by
    intro u v huv hv
    rw [hA_mem] at hv ⊢
    exact M.dag.isAncestorOfSet_of_descendant (M.dag.isDescendant_of_immediateCause huv) hv
  have haA : a ∈ A :=
    (hA_mem a).mpr (M.dag.isAncestorOfSet_of_mem (Or.inl (Or.inl rfl)))
  have htA : t ∈ A :=
    (hA_mem t).mpr (M.dag.isAncestorOfSet_of_mem (Or.inl (Or.inr rfl)))
  have hZA : Z ⊆ A := fun u hu ↦
    (hA_mem u).mpr (M.dag.isAncestorOfSet_of_mem (Or.inr (Finset.mem_coe.mpr hu)))
  -- Step 2: Partition `A \ Z` into `U` (component of `a` in `moralAvoiding`) and `W = (A \ Z) \ U`.
  let G_m := M.dag.moralAvoiding (M.dag.ancestralSet S₀) (Z : Set V)
  let aSub : {u : V // u ∈ M.dag.ancestralSet S₀ ∧ u ∉ (Z : Set V)} :=
    ⟨a, (hA_mem a).mp haA, haZ⟩
  let tSub : {u : V // u ∈ M.dag.ancestralSet S₀ ∧ u ∉ (Z : Set V)} :=
    ⟨t, (hA_mem t).mp htA, htZ⟩
  have ht_not_reach : ¬ G_m.Reachable aSub tSub :=
    M.dag.moralAvoiding_not_reachable_of_dSeparated haZ htZ hd
  let U : Finset V := A.filter (fun u ↦
    ∃ hu : u ∈ M.dag.ancestralSet S₀ ∧ u ∉ (Z : Set V), G_m.Reachable aSub ⟨u, hu⟩)
  let W : Finset V := (A \ Z) \ U
  have haU : a ∈ U := by
    simp only [U, Finset.mem_filter]
    exact ⟨haA, ⟨(hA_mem a).mp haA, haZ⟩, SimpleGraph.Reachable.refl aSub⟩
  have htW : t ∈ W := by
    simp only [W, Finset.mem_sdiff, htA, htZ, not_false_eq_true, and_self, true_and, U,
      Finset.mem_filter]
    rintro ⟨_, hr⟩
    exact ht_not_reach hr
  have hU_sub_A : U ⊆ A := Finset.filter_subset _ _
  have hU_disj_Z : Disjoint U Z := by
    rw [Finset.disjoint_left]
    intro u hu huZ
    simp only [U, Finset.mem_filter] at hu
    exact hu.2.choose.2 huZ
  have hW_sub_A : W ⊆ A := fun u hu ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
  have hW_disj_Z : Disjoint W Z := by
    rw [Finset.disjoint_left]
    intro u hu huZ
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2 huZ
  have hU_disj_W : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro u hu huW
    exact (Finset.mem_sdiff.mp huW).2 hu
  have hA_part : ∀ v ∈ A, v ∈ U ∨ v ∈ W ∨ v ∈ Z := by
    intro v hv
    by_cases hvZ : v ∈ Z
    · exact Or.inr (Or.inr hvZ)
    · by_cases hvU : v ∈ U
      · exact Or.inl hvU
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvZ⟩, hvU⟩))
  -- Step 3: Partition `A` into `AU` (touching `U`) and `AW = A \ AU` (supported in `W ∪ Z`).
  let AU : Finset V := A.filter (fun v ↦ v ∈ U ∨ ∃ u ∈ U, M.dag.ImmediateCause u v)
  let AW : Finset V := A \ AU
  have hAU_no_W : ∀ v ∈ AU, v ∉ W ∧ ∀ u, M.dag.ImmediateCause u v → u ∉ W := by
    intro v hvAU
    have hvA : v ∈ A := (Finset.mem_filter.mp hvAU).1
    have hv_touch : v ∈ U ∨ ∃ u ∈ U, M.dag.ImmediateCause u v := (Finset.mem_filter.mp hvAU).2
    have htouch_not_W : ∀ w ∈ W, ¬ (w = v ∨ M.dag.ImmediateCause w v) := by
      intro w hwW hrel
      have hwA : w ∈ A := hW_sub_A hwW
      have hwZ : w ∉ Z := Finset.disjoint_left.mp hW_disj_Z hwW
      let wSub : {x : V // x ∈ M.dag.ancestralSet S₀ ∧ x ∉ (Z : Set V)} :=
        ⟨w, (hA_mem w).mp hwA, hwZ⟩
      have hwU : w ∈ U := by
        rcases hv_touch with hvU | ⟨u, huU, huv⟩
        · have hu_reach := (Finset.mem_filter.mp hvU).2.choose_spec
          have hvZ : v ∉ Z := Finset.disjoint_left.mp hU_disj_Z hvU
          let vSub : {x : V // x ∈ M.dag.ancestralSet S₀ ∧ x ∉ (Z : Set V)} :=
            ⟨v, (hA_mem v).mp hvA, hvZ⟩
          rcases hrel with rfl | hwv
          · exact hvU
          · have hadj : G_m.Adj vSub wSub :=
              ⟨fun heq ↦ M.dag.ne_of_immediateCause hwv (congrArg Subtype.val heq).symm,
                Or.inr (Or.inl hwv)⟩
            simp only [U, Finset.mem_filter]
            exact ⟨hwA, ⟨(hA_mem w).mp hwA, hwZ⟩, hu_reach.trans hadj.reachable⟩
        · have hu_reach := (Finset.mem_filter.mp huU).2.choose_spec
          have huA : u ∈ A := hU_sub_A huU
          have huZ : u ∉ Z := Finset.disjoint_left.mp hU_disj_Z huU
          let uSub : {x : V // x ∈ M.dag.ancestralSet S₀ ∧ x ∉ (Z : Set V)} :=
            ⟨u, (hA_mem u).mp huA, huZ⟩
          have huw_ne : u ≠ w := fun h ↦ Finset.disjoint_left.mp hU_disj_W huU (h ▸ hwW)
          have hadj : G_m.Adj uSub wSub := by
            refine ⟨fun heq ↦ huw_ne (congrArg Subtype.val heq), ?_⟩
            rcases hrel with rfl | hwv
            · exact Or.inl huv
            · exact Or.inr (Or.inr ⟨v, (hA_mem v).mp hvA, huv, hwv⟩)
          simp only [U, Finset.mem_filter]
          exact ⟨hwA, ⟨(hA_mem w).mp hwA, hwZ⟩, hu_reach.trans hadj.reachable⟩
      exact Finset.disjoint_left.mp hU_disj_W hwU hwW
    exact ⟨fun hw ↦ htouch_not_W v hw (Or.inl rfl),
      fun u huv huW ↦ htouch_not_W u huW (Or.inr huv)⟩
  have hAW_no_U : ∀ v ∈ AW, v ∉ U ∧ ∀ u, M.dag.ImmediateCause u v → u ∉ U := by
    intro v hvAW
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hvAW).1
    have hvNotAU : v ∉ AU := (Finset.mem_sdiff.mp hvAW).2
    simp only [AU, Finset.mem_filter, hvA, true_and, not_or, not_exists, not_and] at hvNotAU
    exact ⟨hvNotAU.1, fun u huv huU ↦ hvNotAU.2 u huU huv⟩
  -- Step 4: Combine partial assignments on `U` and `W` (with `z` on `Z` and default elsewhere).
  let combine : ((u : U) → Val u.1) → ((w : W) → Val w.1) → ((v : V) → Val v) :=
    fun xU xW v ↦
      if hU : v ∈ U then xU ⟨v, hU⟩
      else if hW : v ∈ W then xW ⟨v, hW⟩
      else z v
  let FU : ((u : U) → Val u.1) → ℝ≥0∞ := fun xU ↦
    ∏ v ∈ AU, M.cpt v (combine xU (fun w ↦ z w.1)) (combine xU (fun w ↦ z w.1) v)
  let FW : ((w : W) → Val w.1) → ℝ≥0∞ := fun xW ↦
    ∏ v ∈ AW, M.cpt v (combine (fun u ↦ z u.1) xW) (combine (fun u ↦ z u.1) xW v)
  have hfactor : ∀ (xU : (u : U) → Val u.1) (xW : (w : W) → Val w.1),
      (∏ v ∈ A, M.cpt v (combine xU xW) (combine xU xW v)) = FU xU * FW xW := by
    intro xU xW
    have hAU_sub : AU ⊆ A := Finset.filter_subset _ _
    have hsplit : (∏ v ∈ A, M.cpt v (combine xU xW) (combine xU xW v)) =
        (∏ v ∈ AU, M.cpt v (combine xU xW) (combine xU xW v)) *
        (∏ v ∈ AW, M.cpt v (combine xU xW) (combine xU xW v)) :=
      (Finset.prod_sdiff hAU_sub).symm.trans (mul_comm _ _)
    rw [hsplit]
    congr 1
    · refine Finset.prod_congr rfl fun v hvAU ↦ ?_
      have ⟨hvNotW, hpaNotW⟩ := hAU_no_W v hvAU
      have hval : combine xU xW v = combine xU (fun w ↦ z w.1) v := by
        simp [combine, hvNotW]
      rw [hval]
      congr 1
      apply M.cpt_depends_on_parents
      intro u huv
      simp [combine, hpaNotW u huv]
    · refine Finset.prod_congr rfl fun v hvAW ↦ ?_
      have ⟨hvNotU, hpaNotU⟩ := hAW_no_U v hvAW
      have hval : combine xU xW v = combine (fun u ↦ z u.1) xW v := by
        simp [combine, hvNotU]
      rw [hval]
      congr 1
      apply M.cpt_depends_on_parents
      intro u huv
      simp [combine, hpaNotU u huv]
  -- Step 5: Express event probabilities as products of sums over `xU` and `xW`.
  have hsum_event : ∀ (PU : ((u : U) → Val u.1) → Prop) (PW : ((w : W) → Val w.1) → Prop),
      (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧
          PU (fun u ↦ x u.1) ∧ PW (fun w ↦ x w.1), M.jointPMF x) =
      (∑ xU with PU xU, FU xU) * (∑ xW with PW xW, FW xW) := by
    intro PU PW
    let fib : ((u : U) → Val u.1) × ((w : W) → Val w.1) → Finset ((v : V) → Val v) :=
      fun p ↦ Finset.univ.filter (fun x ↦ ∀ v ∈ A, x v = combine p.1 p.2 v)
    let idx := (Finset.univ.filter PU) ×ˢ (Finset.univ.filter PW)
    have hpart : (Finset.univ.filter (fun x : (v : V) → Val v ↦
        (∀ u ∈ Z, x u = z u) ∧ PU (fun u ↦ x u.1) ∧ PW (fun w ↦ x w.1))) =
        idx.biUnion fib := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        idx, Finset.mem_product, fib]
      constructor
      · rintro ⟨hxZ, hxU, hxW⟩
        refine ⟨(fun u ↦ x u.1, fun w ↦ x w.1), ⟨hxU, hxW⟩, fun v hvA ↦ ?_⟩
        rcases hA_part v hvA with hvU | hvW | hvZ
        · simp [combine, hvU]
        · have hvNotU : v ∉ U := fun h ↦ Finset.disjoint_left.mp hU_disj_W h hvW
          simp [combine, hvNotU, hvW]
        · have hvNotU : v ∉ U := fun h ↦ Finset.disjoint_left.mp hU_disj_Z h hvZ
          have hvNotW : v ∉ W := fun h ↦ Finset.disjoint_left.mp hW_disj_Z h hvZ
          simp [combine, hvNotU, hvNotW, hxZ v hvZ]
      · rintro ⟨⟨xU, xW⟩, ⟨hPU, hPW⟩, hxA⟩
        have hxU_eq : (fun u : U ↦ x u.1) = xU := by
          funext ⟨u, hu⟩
          have := hxA u (hU_sub_A hu)
          simpa [combine, hu] using this
        have hxW_eq : (fun w : W ↦ x w.1) = xW := by
          funext ⟨w, hw⟩
          have hwNotU : w ∉ U := fun h ↦ Finset.disjoint_left.mp hU_disj_W h hw
          have := hxA w (hW_sub_A hw)
          simpa [combine, hwNotU, hw] using this
        refine ⟨fun u huZ ↦ ?_, hxU_eq ▸ hPU, hxW_eq ▸ hPW⟩
        have huNotU : u ∉ U := fun h ↦ Finset.disjoint_left.mp hU_disj_Z h huZ
        have huNotW : u ∉ W := fun h ↦ Finset.disjoint_left.mp hW_disj_Z h huZ
        have := hxA u (hZA huZ)
        simpa [combine, huNotU, huNotW] using this
    have hdisj : Set.PairwiseDisjoint (idx : Set _) fib := by
      rintro ⟨xU₁, xW₁⟩ _ ⟨xU₂, xW₂⟩ _ hne
      change Disjoint (fib (xU₁, xW₁)) (fib (xU₂, xW₂))
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      apply hne
      apply Prod.ext
      · funext ⟨u, hu⟩
        have h1 := hx1 u (hU_sub_A hu)
        have h2 := hx2 u (hU_sub_A hu)
        have := h1.symm.trans h2
        simpa [combine, hu] using this
      · funext ⟨w, hw⟩
        have hwNotU : w ∉ U := fun h ↦ Finset.disjoint_left.mp hU_disj_W h hw
        have h1 := hx1 w (hW_sub_A hw)
        have h2 := hx2 w (hW_sub_A hw)
        have := h1.symm.trans h2
        simpa [combine, hwNotU, hw] using this
    rw [hpart, Finset.sum_biUnion hdisj]
    have hfib_eval : ∀ p ∈ idx, (∑ x ∈ fib p, M.jointPMF x) = FU p.1 * FW p.2 := by
      intro ⟨xU, xW⟩ _
      simpa [fib, hfactor xU xW] using M.marginal_ancestral A hA_anc (combine xU xW)
    rw [Finset.sum_congr rfl hfib_eval, Finset.sum_product, Finset.sum_mul_sum]
  -- Step 6: Cancel the finite nonzero `xU` factor in `condProb`!
  intro α δ hpos
  let GU_α : ℝ≥0∞ := ∑ xU with xU ⟨a, haU⟩ = α, FU xU
  let GU_all : ℝ≥0∞ := ∑ xU : (u : U) → Val u.1, FU xU
  let GW_δ : ℝ≥0∞ := ∑ xW with xW ⟨t, htW⟩ = δ, FW xW
  let GW_all : ℝ≥0∞ := ∑ xW : (w : W) → Val w.1, FW xW
  have h1 : (∑ x with ((∀ u ∈ Z, x u = z u) ∧ x a = α) ∧ x t = δ, M.jointPMF x) =
      GU_α * GW_δ := by
    have he := hsum_event (fun xU ↦ xU ⟨a, haU⟩ = α) (fun xW ↦ xW ⟨t, htW⟩ = δ)
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans he
    ext x; simp [and_assoc]
  have h2 : (∑ x with (∀ u ∈ Z, x u = z u) ∧ x a = α, M.jointPMF x) = GU_α * GW_all := by
    have he := hsum_event (fun xU ↦ xU ⟨a, haU⟩ = α) (fun _ ↦ True)
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (he.trans ?_)
    · ext x; simp
    · congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext xW; simp
  have h3 : (∑ x with (∀ u ∈ Z, x u = z u) ∧ x t = δ, M.jointPMF x) = GU_all * GW_δ := by
    have he := hsum_event (fun _ ↦ True) (fun xW ↦ xW ⟨t, htW⟩ = δ)
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (he.trans ?_)
    · ext x; simp
    · congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext xU; simp
  have h4 : (∑ x with ∀ u ∈ Z, x u = z u, M.jointPMF x) = GU_all * GW_all := by
    have he := hsum_event (fun _ ↦ True) (fun _ ↦ True)
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (he.trans ?_)
    · ext x; simp
    · congr 1
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext xU; simp
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext xW; simp
  have hFU_le_one : ∀ xU, FU xU ≤ 1 := by
    intro xU
    exact Finset.prod_le_one (fun v _ ↦ PMF.coe_le_one _ _)
  have hGU_all_ne_top : GU_all ≠ ∞ := by
    apply ne_of_lt
    calc GU_all ≤ ∑ _ : (u : U) → Val u.1, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum (fun xU _ ↦ hFU_le_one xU)
      _ = (Fintype.card ((u : U) → Val u.1) : ℝ≥0∞) := by simp
      _ < ∞ := ENNReal.natCast_lt_top _
  have hGU_α_le : GU_α ≤ GU_all :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ bot_le)
  have hGU_α_ne_top : GU_α ≠ ∞ := ne_top_of_le_ne_top hGU_all_ne_top hGU_α_le
  have hGU_α_ne_zero : GU_α ≠ 0 := by
    intro hzero
    apply hpos
    have hsum_eq : (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧ x a = α, M.jointPMF x) =
        GU_α * GW_all := by
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans h2
      ext x; simp
    rw [hsum_eq, hzero, zero_mul]
  have hGU_all_ne_zero : GU_all ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hGU_α_ne_zero) hGU_α_le)
  unfold condProb
  have h1' : (∑ x : (v : V) → Val v with ((∀ u ∈ Z, x u = z u) ∧ x a = α) ∧ x t = δ,
      M.jointPMF x) = GU_α * GW_δ := by
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans h1; ext x; simp
  have h2' : (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧ x a = α,
      M.jointPMF x) = GU_α * GW_all := by
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans h2; ext x; simp
  have h3' : (∑ x : (v : V) → Val v with (∀ u ∈ Z, x u = z u) ∧ x t = δ,
      M.jointPMF x) = GU_all * GW_δ := by
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans h3; ext x; simp
  have h4' : (∑ x : (v : V) → Val v with ∀ u ∈ Z, x u = z u,
      M.jointPMF x) = GU_all * GW_all := by
    refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans h4; ext x; simp
  rw [h1', h2', h3', h4',
    ENNReal.mul_div_mul_left GW_δ GW_all hGU_α_ne_zero hGU_α_ne_top,
    ENNReal.mul_div_mul_left GW_δ GW_all hGU_all_ne_zero hGU_all_ne_top]

end CausalModel

end CausalModels

end Papers.arxiv_2507_14650

