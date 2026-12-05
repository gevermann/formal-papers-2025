module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Andrásfai–Erdős–Sós Theorem for Transitive Tournaments

Formalization of Section 2 and `thm:1.1` of Yisai Xue, *"A directed Andrásfai–Erdős–Sós theorem
and chromatic profiles of oriented cycles"* (`arXiv:2509.07760`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `not_colorable_iff_le_card_quotient_of_isCompleteMultipartite`: `¬ Colorable (r - 1)` iff `≥ r`
  parts for complete multipartite graphs.
- `colorable_induce_outNeighborSet` (`cl:Dv`) and
  `containsCopy_transitiveTournament_of_isCompleteMultipartite` (`lmm:multipartite`, with
  `Quotient` and `completeMultipartiteGraph` equivalents).
- `containsCopy_transitiveTournament_of_minOutDegree_{lt,le}` (`lmm:T_r`),
  `minOutDegree_le_of_isFree_transitiveTournament`: Turán-style `T_r` threshold lemma.
- `colorable_of_isFree_transitiveTournament` (`thm:directed-AES`): directed Andrásfai–Erdős–Sós
  theorem for `T_r`.
- `aesExtremalGraph`, `aesExtremalDigraph`, `chromaticProfile_transitiveTournament`,
  `chromaticProfileExact_transitiveTournament` (`thm:1.1`): extremal construction `G_n^r` and
  profile `δ⁺_χ(T_r, r - 1) = (3r - 7) / (3r - 4)`.

## Source correspondence & errata

`main.tex` Section 1 and Section 2 (`G_n^r`). Errata: none for Section 2 or `thm:1.1` (`lmm:T_r`
uses its strict-inequality
strengthening in Claim 2 of `thm:directed-AES`, proved in full).
-/

public section

open Finset Function

namespace Papers.arxiv_2509_07760

universe u

/-! ### Elementary `T_r` Copy and Induced-Degree Helpers -/

section Helpers

private lemma copy_transitiveTournament_three {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {a b c : V} (hab : D.Adj a b) (hac : D.Adj a c) (hbc : D.Adj b c) :
    (transitiveTournament 3).ContainsCopy D := by
  let f : Fin 3 → V := ![a, b, c]
  have := hloop.ne_of_adj hab; have := hloop.ne_of_adj hac; have := hloop.ne_of_adj hbc
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · rw [transitiveTournament_adj] at hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  · fin_cases i <;> fin_cases j <;> simp_all [f]

private lemma containsCopy_transitiveTournament_two_of_adj {V : Type*} {D : Digraph V}
    (hloop : D.IsLoopless) {a b : V} (hab : D.Adj a b) :
    (transitiveTournament 2).ContainsCopy D := by
  let f : Fin 2 → V := ![a, b]
  have := hloop.ne_of_adj hab
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
  · rw [transitiveTournament_adj] at hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  · fin_cases i <;> fin_cases j <;> simp_all [f]

private lemma containsCopy_transitiveTournament_one {V : Type*} {D : Digraph V} (v : V) :
    (transitiveTournament 1).ContainsCopy D := by
  refine ⟨⟨⟨fun _ ↦ v, fun {i j} hij ↦ ?_⟩, fun i j _ ↦ Subsingleton.elim i j⟩⟩
  rw [transitiveTournament_adj] at hij; exact absurd hij (by omega)

private lemma toSimpleGraphInclusive_induce_adj {V : Type*} {D : Digraph V} {S : Set V}
    {a b : ↑S} (h : D.toSimpleGraphInclusive.Adj a.1 b.1) :
    (D.induce S).toSimpleGraphInclusive.Adj a b := by
  rw [toSimpleGraphInclusive_induce, SimpleGraph.induce_adj]; exact h

private lemma containsCopy_induce_image {V : Type*} [DecidableEq V] {D : Digraph V} {S : Set V}
    {k : ℕ} (f : (transitiveTournament k).Copy (D.induce S)) :
    (transitiveTournament k).ContainsCopy
      (D.induce ((Finset.univ.image (fun i ↦ (f i : V)) : Finset V) : Set V)) := by
  let T : Finset V := Finset.univ.image fun i ↦ (f i : V)
  refine ⟨⟨⟨fun i ↦ ⟨(f i : V), mem_coe.mpr (mem_image_of_mem _ (mem_univ i))⟩,
    fun {i j} hij ↦ ?_⟩, fun _ _ hij ↦
    f.injective (Subtype.ext (congrArg (fun x : ↑(T : Set V) ↦ (x : V)) hij))⟩⟩
  rw [Digraph.induce_adj]; have hadj := f.map_adj hij; rwa [Digraph.induce_adj] at hadj

private lemma isFree_induce_outNeighborSet {V : Type*} {D : Digraph V} (hloop : D.IsLoopless)
    {r : ℕ} (hr : 1 ≤ r) (hfree : (transitiveTournament r).IsFree D) (v : V) :
    (transitiveTournament (r - 1)).IsFree (D.induce (D.outNeighborSet v)) := by
  classical
  rintro ⟨f⟩
  let T : Finset V := Finset.univ.image fun i ↦ (f i : V)
  have hdom : ∀ s ∈ T, D.Adj v s := fun s hs ↦ by
    rcases mem_image.mp hs with ⟨i, _, rfl⟩; exact Digraph.mem_outNeighborSet_iff.mp (f i).2
  have hvT : v ∉ T := fun hv ↦ hloop.not_adj_self v (hdom v hv)
  have hplus := property_append_source hvT hdom (containsCopy_induce_image f)
  rw [Nat.sub_add_cancel hr] at hplus; exact hfree (hplus.trans ⟨Digraph.Copy.induce D _⟩)

private lemma outDegree_induce_finset_ge {V : Type*} [Fintype V] (D : Digraph V) (S : Finset V)
    (x : ↑(S : Set V)) :
    (D.minOutDegree : ℝ) - ((Fintype.card V : ℝ) - (S.card : ℝ)) ≤
      ((D.induce (S : Set V)).outDegree x : ℝ) := by
  have hnat := outDegree_sub_le_outDegree_induce D S (mem_coe.mp x.2)
  have hle_n : S.card ≤ Fintype.card V := card_le_univ S
  have hm : (D.minOutDegree : ℝ) ≤ (D.outDegree x.1 : ℝ) :=
    Nat.cast_le.mpr (D.minOutDegree_le x.1)
  by_cases hcmp : Fintype.card V - S.card ≤ D.outDegree x.1
  · have h' := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_sub hcmp, Nat.cast_sub hle_n] at h'; linarith
  · have : (0 : ℝ) ≤ ((D.induce (S : Set V)).outDegree x : ℝ) := Nat.cast_nonneg _
    have hlt := (Nat.cast_lt (α := ℝ)).mpr (lt_of_not_ge hcmp)
    rw [Nat.cast_sub hle_n] at hlt; linarith

private lemma minOutDegree_induce_outNeighborSet_gt {V : Type*} [Fintype V] (D : Digraph V)
    (v : V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdeg : (a / (a + b)) * (Fintype.card V : ℝ) < (D.minOutDegree : ℝ))
    (S : Finset V) (hScard : S.card = D.outDegree v) :
    Nonempty ↑(S : Set V) ∧ ((a - b) / a) * (Fintype.card ↑(S : Set V) : ℝ) <
      ((D.induce (S : Set V)).minOutDegree : ℝ) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  have hδpos : 0 < D.minOutDegree :=
    Nat.cast_pos.mp (lt_trans (mul_pos (div_pos ha (by linarith)) hVpos) hdeg)
  obtain ⟨w, hw⟩ := card_pos.mp (hScard ▸ lt_of_lt_of_le hδpos (D.minOutDegree_le v))
  have : Nonempty ↑(S : Set V) := ⟨⟨w, mem_coe.mpr hw⟩⟩
  refine ⟨this, ?_⟩
  rw [show (Fintype.card ↑(S : Set V) : ℝ) = (S.card : ℝ) by simp]
  have hmin_ge : (D.minOutDegree : ℝ) - ((Fintype.card V : ℝ) - (S.card : ℝ)) ≤
      ((D.induce (S : Set V)).minOutDegree : ℝ) :=
    Digraph.real_le_minOutDegree_iff.mpr (outDegree_induce_finset_ge D S)
  have hδm : (D.minOutDegree : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard ▸ D.minOutDegree_le v
  have hmul := mul_lt_mul_of_pos_right hdeg (by linarith : 0 < a + b)
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < a + b)),
    mul_comm (D.minOutDegree : ℝ)] at hmul
  rw [div_mul_eq_mul_div, div_lt_iff₀ ha]; nlinarith

end Helpers

/-! ### Complete Multipartite Lemma (`lmm:multipartite`, `cl:Dv`) -/

section Multipartite

/-- A complete multipartite graph on a vertex type fails to be `(r - 1)`-colorable (`1 ≤ r`)
if and only if it has at least `r` nonempty parts (`Quotient hcmp.setoid`). -/
theorem not_colorable_iff_le_card_quotient_of_isCompleteMultipartite {V : Type*}
    {G : SimpleGraph V} (hcmp : G.IsCompleteMultipartite) [Fintype (Quotient hcmp.setoid)]
    {r : ℕ} (hr : 1 ≤ r) :
    ¬ G.Colorable (r - 1) ↔ r ≤ Fintype.card (Quotient hcmp.setoid) := by
  constructor
  · intro hncol
    let C : G.Coloring (Quotient hcmp.setoid) := SimpleGraph.Coloring.mk
      (Quotient.mk hcmp.setoid) fun {u v} huv hq ↦ (Quotient.eq.mp hq) huv
    by_contra hlt; exact hncol (C.colorable.mono (by omega))
  · intro hle hcol
    have hchi_le := ((SimpleGraph.colorable_congr hcmp.iso).mp hcol).chromaticNumber_le
    rw [SimpleGraph.completeMultipartiteGraph.chromaticNumber _
      (fun c : Quotient hcmp.setoid ↦ ⟨c.out, hcmp.setoid.refl _⟩), Nat.cast_le] at hchi_le
    omega

private lemma isCompleteMultipartite_base_three {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite)
    (hncol : ¬ D.toSimpleGraphInclusive.Colorable 2)
    (hdeg : (2 / 5 : ℝ) * (Fintype.card V : ℝ) < (D.minOutDegree : ℝ)) :
    (transitiveTournament 3).ContainsCopy D := by
  classical
  have hne : Nonempty V := by
    by_contra he; rw [not_nonempty_iff] at he; exact hncol (SimpleGraph.Colorable.of_isEmpty 2)
  have hncf : ¬ D.toSimpleGraphInclusive.CliqueFree 3 :=
    fun hcf ↦ hncol (hcmp.colorable_of_cliqueFree hcf)
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hncf
  obtain ⟨s, hs⟩ := hncf
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  let A (v : V) := Finset.univ.filter (D.Adj v)
  have ha : ∀ v, D.minOutDegree ≤ (A v).card :=
    fun v ↦ (D.outDegree_eq_card_filter v) ▸ D.minOutDegree_le v
  have hsum : Fintype.card V < (A v₁).card + (A v₂).card + (A v₃).card := by
    have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hnat : Fintype.card V < 3 * D.minOutDegree := by exact_mod_cast
      (by linarith : (Fintype.card V : ℝ) < 3 * (D.minOutDegree : ℝ))
    have := ha v₁; have := ha v₂; have := ha v₃; omega
  have common_pair {x y : V} (hxy : D.toSimpleGraphInclusive.Adj x y)
      (hinter : ¬ Disjoint (A x) (A y)) : (transitiveTournament 3).ContainsCopy D := by
    obtain ⟨w, hwx, hwy⟩ := Finset.not_disjoint_iff.mp hinter
    exact hxy.2.elim
      (fun h ↦ copy_transitiveTournament_three hloop h
        (Finset.mem_filter.mp hwx).2 (Finset.mem_filter.mp hwy).2)
      (fun h ↦ copy_transitiveTournament_three hloop h
        (Finset.mem_filter.mp hwy).2 (Finset.mem_filter.mp hwx).2)
  by_cases d12 : Disjoint (A v₁) (A v₂)
  · by_cases d13 : Disjoint (A v₁) (A v₃)
    · refine common_pair (hs.isClique (by simp) (by simp) h23) fun d23 ↦ ?_
      have hcu : (A v₁ ∪ A v₂ ∪ A v₃).card = (A v₁).card + (A v₂).card + (A v₃).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
          Finset.card_union_of_disjoint d12]
      have := Finset.card_le_univ (A v₁ ∪ A v₂ ∪ A v₃); omega
    · exact common_pair (hs.isClique (by simp) (by simp) h13) d13
  · exact common_pair (hs.isClique (by simp) (by simp) h12) d12

private lemma indep_card_lt_of_minOutDegree_gt {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {r : ℕ} (hr : 3 ≤ r)
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ))
    {I : Finset V} (hI : D.toSimpleGraphInclusive.IsIndepSet (I : Set V)) :
    (I.card : ℝ) < (3 / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) := by
  classical
  have h3r4 : (0 : ℝ) < 3 * (r : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  rcases I.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero fun hz ↦ by
      rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr (Fintype.card_eq_zero_iff.mp hz),
        Nat.sInf_empty, hz] at hdeg; simp at hdeg
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hpos
    simp only [card_empty, CharP.cast_eq_zero]; positivity
  · let N := Finset.univ.filter (D.Adj u)
    have hdisj : Disjoint I N := disjoint_left.mpr fun w hwI hwN ↦ by
      have hadj : D.Adj u w := (mem_filter.mp hwN).2
      exact hI hu hwI (hloop.ne_of_adj hadj)
        (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
            exact ⟨hloop.ne_of_adj hadj, .inl hadj⟩)
    have hsum : I.card + N.card ≤ Fintype.card V := by
      rw [← card_union_of_disjoint hdisj]; exact card_le_univ _
    have hN : D.minOutDegree ≤ N.card := (D.outDegree_eq_card_filter u) ▸ D.minOutDegree_le u
    have hle : (I.card : ℝ) + (D.minOutDegree : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Nat.add_le_add_left hN I.card).trans hsum
    have hid : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) +
        (3 / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) = (Fintype.card V : ℝ) := by
      field_simp [ne_of_gt h3r4]; ring
    linarith

private lemma outNeighborSet_colorable_of_ih {V : Type u} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite)
    {k : ℕ} (hk : 3 ≤ k) (hfree : (transitiveTournament (k + 1)).IsFree D)
    (hdeg : ((3 * ((k + 1 : ℕ) : ℝ) - 7) / (3 * ((k + 1 : ℕ) : ℝ) - 4)) *
      (Fintype.card V : ℝ) < (D.minOutDegree : ℝ))
    (ih : ∀ {W : Type u} [Fintype W] {E : Digraph W}, E.IsLoopless →
      E.toSimpleGraphInclusive.IsCompleteMultipartite →
      ¬ E.toSimpleGraphInclusive.Colorable (k - 1) →
      ((3 * (k : ℝ) - 7) / (3 * (k : ℝ) - 4)) * (Fintype.card W : ℝ) < (E.minOutDegree : ℝ) →
      (transitiveTournament k).ContainsCopy E)
    (v : V) :
    (D.induce (D.outNeighborSet v)).toSimpleGraphInclusive.Colorable (k - 1) := by
  classical
  let S : Finset V := Finset.univ.filter (D.Adj v)
  have hSset : (S : Set V) = D.outNeighborSet v := by
    ext w; simp [S, Digraph.mem_outNeighborSet_iff]
  have h3k4 : (0 : ℝ) < 3 * (k : ℝ) - 4 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdeg' : ((3 * (k : ℝ) - 4) / (3 * (k : ℝ) - 4 + 3)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ) := by
    rwa [show (3 * ((k + 1 : ℕ) : ℝ) - 7) / (3 * ((k + 1 : ℕ) : ℝ) - 4) =
      (3 * (k : ℝ) - 4) / (3 * (k : ℝ) - 4 + 3) by push_cast; ring] at hdeg
  obtain ⟨_, hdegS⟩ := minOutDegree_induce_outNeighborSet_gt D v h3k4 (by norm_num) hdeg' S
    (D.outDegree_eq_card_filter v).symm
  rw [show (3 * (k : ℝ) - 4 - 3) / (3 * (k : ℝ) - 4) =
    (3 * (k : ℝ) - 7) / (3 * (k : ℝ) - 4) by ring] at hdegS
  rw [← hSset]; by_contra hncol
  exact (hSset ▸ isFree_induce_outNeighborSet hloop (by omega) hfree v) (ih (hloop.induce _)
    (by rw [toSimpleGraphInclusive_induce]; exact hcmp.induce) hncol hdegS)

private lemma containsCopy_multipartite_aux : ∀ (r : ℕ), 3 ≤ r →
    ∀ {V : Type u} [Fintype V] {D : Digraph V},
      D.IsLoopless → D.toSimpleGraphInclusive.IsCompleteMultipartite →
      ¬ D.toSimpleGraphInclusive.Colorable (r - 1) →
      ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) < (D.minOutDegree : ℝ) →
      (transitiveTournament r).ContainsCopy D := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    intro V _ D hloop hcmp hncol hdeg
    rcases lt_or_eq_of_le hr with hk_gt | hk_eq
    · have hk3 : 3 ≤ k := by omega
      classical
      have hne : Nonempty V := by
        by_contra he; rw [not_nonempty_iff] at he
        exact hncol (SimpleGraph.Colorable.of_isEmpty k)
      by_contra hfree
      have hcl_Dv : ∀ v : V,
          (D.induce (D.outNeighborSet v)).toSimpleGraphInclusive.Colorable (k - 1) :=
        fun v ↦ outNeighborSet_colorable_of_ih hloop hcmp hk3 hfree hdeg
          (fun hl hc hnc hd ↦ ih hk3 hl hc hnc hd) v
      have h3r4 : (0 : ℝ) < 3 * ((k + 1 : ℕ) : ℝ) - 4 := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        push_cast; linarith
      have hpos_indeg_part : ∀ (u : V), (∃ v : V, D.Adj v u) →
          (2 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) <
            ((Finset.univ.filter (fun x ↦ ¬ D.toSimpleGraphInclusive.Adj u x)).card : ℝ) := by
        rintro u ⟨v, hvu⟩; obtain ⟨C⟩ := hcl_Dv v
        let S : Finset V := Finset.univ.filter (D.Adj v)
        have huN : u ∈ D.outNeighborSet v := Digraph.mem_outNeighborSet_iff.mpr hvu
        let c₀ : Fin (k - 1) := C ⟨u, huN⟩
        let B : Fin (k - 1) → Finset V := fun c ↦
          S.filter (fun x ↦ ∃ hx : x ∈ D.outNeighborSet v, C ⟨x, hx⟩ = c)
        have hBindep : ∀ c, D.toSimpleGraphInclusive.IsIndepSet ((B c : Finset V) : Set V) := by
          intro c x hx y hy _ hadj
          rcases (mem_filter.mp (mem_coe.mp hx)).2 with ⟨_, hCx⟩
          rcases (mem_filter.mp (mem_coe.mp hy)).2 with ⟨_, hCy⟩
          exact C.valid (toSimpleGraphInclusive_induce_adj hadj) (hCx.trans hCy.symm)
        have hsumB : ∑ c : Fin (k - 1), (B c).card = S.card := by
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k - 1))) B :=
            fun _ _ _ _ hc ↦ disjoint_left.mpr fun _ hx1 hx2 ↦ hc <| by
              rcases (mem_filter.mp hx1).2 with ⟨_, h1⟩
              rcases (mem_filter.mp hx2).2 with ⟨_, h2⟩; exact h1.symm.trans h2
          rw [← card_biUnion hdisj]; congr 1; ext x
          simp only [mem_biUnion, mem_univ, true_and, mem_filter, B]
          exact ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ by
            have hxN := Digraph.mem_outNeighborSet_iff.mpr (mem_filter.mp hxS).2
            exact ⟨C ⟨x, hxN⟩, hxS, hxN, rfl⟩⟩
        have hsum_rest : (∑ c ∈ Finset.univ.erase c₀, ((B c).card : ℝ)) ≤ ((k - 2 : ℕ) : ℝ) *
            ((3 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ)) := by
          have h1 := sum_le_sum (s := Finset.univ.erase c₀) fun c _ ↦
            le_of_lt (indep_card_lt_of_minOutDegree_gt hloop (by omega) hdeg (hBindep c))
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ c₀),
            card_univ, Fintype.card_fin, show k - 1 - 1 = k - 2 by omega] at h1
          exact h1
        have hScard_ge : ((3 * ((k + 1 : ℕ) : ℝ) - 7) / (3 * ((k + 1 : ℕ) : ℝ) - 4)) *
            (Fintype.card V : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hdeg
          (Nat.cast_le.mpr ((D.outDegree_eq_card_filter v) ▸ D.minOutDegree_le v))
        have hBc0_gt : (2 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) <
            ((B c₀).card : ℝ) := by
          have hsum_real : ((B c₀).card : ℝ) + ∑ c ∈ Finset.univ.erase c₀, ((B c).card : ℝ) =
              (S.card : ℝ) := by
            exact_mod_cast (add_sum_erase Finset.univ (fun c ↦ (B c).card)
              (mem_univ c₀)).trans hsumB
          have hlin : ((3 * ((k + 1 : ℕ) : ℝ) - 7) / (3 * ((k + 1 : ℕ) : ℝ) - 4)) *
              (Fintype.card V : ℝ) - ((k - 2 : ℕ) : ℝ) *
                ((3 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ)) =
              (2 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          linarith
        exact lt_of_lt_of_le hBc0_gt (Nat.cast_le.mpr (card_le_card fun x hx ↦
          mem_filter.mpr ⟨mem_univ _, fun hadj ↦ hBindep c₀ (mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _, hvu⟩, huN, rfl⟩) hx hadj.ne hadj⟩))
      obtain ⟨v₀⟩ := hne; obtain ⟨C₀⟩ := hcl_Dv v₀
      let S₀ : Finset V := Finset.univ.filter (D.Adj v₀)
      let Q_all := Finset.univ.image (Quotient.mk hcmp.setoid)
      let Q_hit := S₀.image (Quotient.mk hcmp.setoid)
      have hQhit_le : Q_hit.card ≤ k - 1 := by
        let B₀ : Fin (k - 1) → Finset V := fun c ↦
          S₀.filter (fun x ↦ ∃ hx : x ∈ D.outNeighborSet v₀, C₀ ⟨x, hx⟩ = c)
        let rep : Fin (k - 1) → Quotient hcmp.setoid := fun c ↦
          if h : (B₀ c).Nonempty then Quotient.mk hcmp.setoid h.choose
          else Quotient.mk hcmp.setoid v₀
        have hsubQ : Q_hit ⊆ Finset.univ.image rep := fun q hq ↦ by
          rcases mem_image.mp hq with ⟨x, hxS, rfl⟩
          have hxN : x ∈ D.outNeighborSet v₀ :=
            Digraph.mem_outNeighborSet_iff.mpr (mem_filter.mp hxS).2
          have hneB : (B₀ (C₀ ⟨x, hxN⟩)).Nonempty := ⟨x, mem_filter.mpr ⟨hxS, hxN, rfl⟩⟩
          refine mem_image.mpr ⟨C₀ ⟨x, hxN⟩, mem_univ _, ?_⟩
          rw [show rep (C₀ ⟨x, hxN⟩) = Quotient.mk hcmp.setoid hneB.choose from by
            dsimp [rep]; split_ifs; rfl]
          apply Quotient.sound; intro hadj
          rcases (mem_filter.mp hneB.choose_spec).2 with ⟨hcN, hCc⟩
          exact C₀.valid (toSimpleGraphInclusive_induce_adj hadj) hCc
        exact (card_le_card hsubQ).trans ((card_image_le).trans (by simp))
      have hQall_ge : k + 1 ≤ Q_all.card := by
        by_contra hlt; have hle : Q_all.card ≤ k := by omega
        let e := Q_all.equivFin
        exact hncol (by rw [Nat.add_sub_cancel]; exact ⟨SimpleGraph.Coloring.mk
          (fun x ↦ Fin.castLE hle (e ⟨Quotient.mk hcmp.setoid x,
            mem_image_of_mem _ (mem_univ x)⟩))
          fun {x y} hadj hcol ↦ (Quotient.eq.mp
            (congrArg Subtype.val (e.injective (Fin.castLE_inj.mp hcol)))) hadj⟩)
      have hsubQhit : Q_hit ⊆ Q_all := image_subset_image (subset_univ S₀)
      have hQdiff : 2 ≤ (Q_all \ Q_hit).card := by rw [card_sdiff_of_subset hsubQhit]; omega
      obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := one_lt_card.mp (by omega : 1 < (Q_all \ Q_hit).card)
      let A₁ := Finset.univ.filter (fun x ↦ Quotient.mk hcmp.setoid x = q₁)
      let A₂ := Finset.univ.filter (fun x ↦ Quotient.mk hcmp.setoid x = q₂)
      have hdisjA : Disjoint A₁ A₂ := disjoint_left.mpr fun _ hx1 hx2 ↦
        hqne ((mem_filter.mp hx1).2.symm.trans (mem_filter.mp hx2).2)
      have hsubA : A₁ ∪ A₂ ⊆ Finset.univ \ S₀ := fun _ hx ↦
        mem_sdiff.mpr ⟨mem_univ _, fun hxS ↦ (mem_union.mp hx).elim
          (fun h ↦ (mem_sdiff.mp hq₁).2 ((mem_filter.mp h).2 ▸ mem_image_of_mem _ hxS))
          (fun h ↦ (mem_sdiff.mp hq₂).2 ((mem_filter.mp h).2 ▸ mem_image_of_mem _ hxS))⟩
      have hsumA : (A₁.card : ℝ) + (A₂.card : ℝ) <
          (3 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) := by
        have hS₀_le : D.minOutDegree ≤ S₀.card :=
          (D.outDegree_eq_card_filter v₀) ▸ D.minOutDegree_le v₀
        have h1 := card_le_card hsubA
        rw [card_sdiff_of_subset (subset_univ S₀), card_univ] at h1
        have hle_real := (Nat.cast_le (α := ℝ)).mpr
          (((card_union_of_disjoint hdisjA).symm ▸ h1).trans (Nat.sub_le_sub_left hS₀_le _))
        push_cast [Nat.cast_sub (hS₀_le.trans (card_le_univ S₀))] at hle_real
        linarith [show (Fintype.card V : ℝ) - ((3 * ((k + 1 : ℕ) : ℝ) - 7) /
            (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) =
            (3 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) by
          field_simp [ne_of_gt h3r4]; ring]
      have exists_small : ∃ q ∈ Q_all,
          ((Finset.univ.filter (fun x ↦ Quotient.mk hcmp.setoid x = q)).card : ℝ) <
            (2 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) := by
        by_cases h1 : (A₁.card : ℝ) < (2 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ)
        · exact ⟨q₁, (mem_sdiff.mp hq₁).1, h1⟩
        · refine ⟨q₂, (mem_sdiff.mp hq₂).1, ?_⟩
          have h34 := mul_lt_mul_of_pos_right
            (div_lt_div_of_pos_right (by norm_num : (3 : ℝ) < 4) h3r4)
            (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩))
          linarith [show (4 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ) =
            2 * ((2 / (3 * ((k + 1 : ℕ) : ℝ) - 4)) * (Fintype.card V : ℝ)) by ring]
      obtain ⟨q, hq_all, hq_small⟩ := exists_small
      rcases mem_image.mp hq_all with ⟨v_star, _, rfl⟩
      let A_star := Finset.univ.filter (fun x ↦ ¬ D.toSimpleGraphInclusive.Adj v_star x)
      have hAeq : A_star = Finset.univ.filter
          (fun x ↦ Quotient.mk hcmp.setoid x = Quotient.mk hcmp.setoid v_star) := by
        ext x; simp only [A_star, mem_filter, mem_univ, true_and, Quotient.eq]
        exact ⟨fun h ↦ hcmp.setoid.symm h, fun h ↦ hcmp.setoid.symm h⟩
      rw [← hAeq] at hq_small
      have hno_in : ∀ u : V, ¬ D.Adj u v_star := fun u hu ↦
        absurd (hpos_indeg_part v_star ⟨u, hu⟩) (not_lt.mpr (le_of_lt hq_small))
      have hNstar : ∀ x, x ∉ A_star ↔ x ∈ D.outNeighborSet v_star := fun x ↦ by
        simp only [A_star, mem_filter, mem_univ, true_and, not_not,
          Digraph.mem_outNeighborSet_iff, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        exact ⟨fun h ↦ h.2.resolve_right (hno_in x), fun h ↦ ⟨hloop.ne_of_adj h, .inl h⟩⟩
      obtain ⟨C_star⟩ := hcl_Dv v_star
      let C_all : D.toSimpleGraphInclusive.Coloring (Fin k) := SimpleGraph.Coloring.mk
        (fun x ↦ if hx : x ∈ A_star then ⟨k - 1, by omega⟩
          else ⟨(C_star ⟨x, (hNstar x).mp hx⟩).1, by omega⟩) fun {x y} hadj ↦ by
          split_ifs with hx hy hy
          · exact False.elim ((Quotient.eq.mp ((Quotient.sound (hcmp.setoid.symm
              (mem_filter.mp hx).2)).trans (Quotient.sound (hcmp.setoid.symm
              (mem_filter.mp hy).2)).symm)) hadj)
          · intro heq; have hv := congrArg Fin.val heq
            have := (C_star ⟨y, (hNstar y).mp hy⟩).isLt; dsimp only at hv; omega
          · intro heq; have hv := congrArg Fin.val heq
            have := (C_star ⟨x, (hNstar x).mp hx⟩).isLt; dsimp only at hv; omega
          · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
            exact C_star.valid (toSimpleGraphInclusive_induce_adj hadj) (Fin.ext hv)
      exact hncol (by rw [Nat.add_sub_cancel]; exact ⟨C_all⟩)
    · obtain rfl : k = 2 := by omega
      exact isCompleteMultipartite_base_three hloop hcmp hncol (by
        rwa [show (3 * ((2 + 1 : ℕ) : ℝ) - 7) / (3 * ((2 + 1 : ℕ) : ℝ) - 4) = 2 / 5 by
          push_cast; norm_num] at hdeg)

/-- Lemma `lmm:multipartite`: if `D` is loopless, `G(D)` is complete multipartite and not
`(r - 1)`-colorable (`3 ≤ r`), and `δ⁺(D) > ((3r - 7) / (3r - 4)) n`, then `D` contains `T_r`. -/
theorem containsCopy_transitiveTournament_of_isCompleteMultipartite {V : Type*} [Fintype V]
    {D : Digraph V} {r : ℕ} (hr : 3 ≤ r) (hloop : D.IsLoopless)
    (hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite)
    (hncol : ¬ D.toSimpleGraphInclusive.Colorable (r - 1))
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ)) :
    (transitiveTournament r).ContainsCopy D :=
  containsCopy_multipartite_aux r hr hloop hcmp hncol hdeg

/-- Equivalent `s`-partite form of `lmm:multipartite` stated via the number of nonempty parts
`Fintype.card (Quotient hcmp.setoid) ≥ r`. -/
theorem containsCopy_transitiveTournament_of_isCompleteMultipartite_quotient {V : Type*}
    [Fintype V] {D : Digraph V} {r : ℕ} (hr : 3 ≤ r) (hloop : D.IsLoopless)
    (hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite) [Fintype (Quotient hcmp.setoid)]
    (hparts : r ≤ Fintype.card (Quotient hcmp.setoid))
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ)) :
    (transitiveTournament r).ContainsCopy D :=
  containsCopy_transitiveTournament_of_isCompleteMultipartite hr hloop hcmp
    ((not_colorable_iff_le_card_quotient_of_isCompleteMultipartite hcmp
      (by omega : 1 ≤ r)).mpr hparts) hdeg

/-- Explicit `completeMultipartiteGraph P` form of `lmm:multipartite` (`s = Fintype.card ι ≥ r`
nonempty parts). -/
theorem containsCopy_transitiveTournament_of_iso_completeMultipartiteGraph {V ι : Type*}
    [Fintype V] [Fintype ι] {D : Digraph V} {r : ℕ} (hr : 3 ≤ r) (hloop : D.IsLoopless)
    (P : ι → Type*) (hP : ∀ i : ι, Nonempty (P i))
    (e : D.toSimpleGraphInclusive ≃g SimpleGraph.completeMultipartiteGraph P)
    (hs : r ≤ Fintype.card ι)
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ)) :
    (transitiveTournament r).ContainsCopy D := by
  have hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite := ⟨fun x y z hxy hyz ↦ by
    rw [← e.map_rel_iff] at hxy hyz ⊢
    exact (SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite P).trans _ _ _ hxy hyz⟩
  have hncol : ¬ D.toSimpleGraphInclusive.Colorable (r - 1) := fun hcol ↦ by
    have hchi := ((SimpleGraph.colorable_congr e).mp hcol).chromaticNumber_le
    rw [SimpleGraph.completeMultipartiteGraph.chromaticNumber P (fun i ↦ (hP i).some),
      Nat.cast_le] at hchi; omega
  exact containsCopy_transitiveTournament_of_isCompleteMultipartite hr hloop hcmp hncol hdeg

/-- Claim (`cl:Dv`): in a `T_r`-free loopless digraph (`4 ≤ r`) with complete multipartite
underlying graph and `δ⁺(D) > ((3r - 7) / (3r - 4)) n`, every induced subdigraph
`D[N⁺(v)]` is `(r - 2)`-colorable. -/
theorem colorable_induce_outNeighborSet {V : Type*} [Fintype V] {D : Digraph V} {r : ℕ}
    (hr : 4 ≤ r) (hloop : D.IsLoopless)
    (hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite)
    (hfree : (transitiveTournament r).IsFree D)
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ))
    (v : V) :
    (D.induce (D.outNeighborSet v)).toSimpleGraphInclusive.Colorable (r - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simpa [Nat.add_sub_cancel] using outNeighborSet_colorable_of_ih hloop hcmp (by omega) hfree hdeg
    (fun hl hc hnc hd ↦ containsCopy_transitiveTournament_of_isCompleteMultipartite
      (by omega) hl hc hnc hd) v

end Multipartite

/-! ### Turán-Style `T_r` Lemma (`lmm:T_r`) -/

section TuranLemma

private lemma containsCopy_turan_aux : ∀ (r : ℕ), 2 ≤ r →
    ∀ {V : Type u} [Fintype V] [Nonempty V] {D : Digraph V}, D.IsLoopless →
      (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (Fintype.card V : ℝ) < (D.minOutDegree : ℝ) →
      (transitiveTournament r).ContainsCopy D := by
  intro r hr
  induction r with
  | zero => omega
  | succ k ih =>
    intro V _ hne D hloop hdeg
    rcases lt_or_eq_of_le hr with hk_gt | hk_eq
    · have hk2 : 2 ≤ k := by omega
      classical
      obtain ⟨u⟩ := hne
      let S : Finset V := Finset.univ.filter (D.Adj u)
      have hk1m : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hdeg' : (((k : ℝ) - 1) / ((k : ℝ) - 1 + 1)) * (Fintype.card V : ℝ) <
          (D.minOutDegree : ℝ) := by
        rwa [show (((k + 1 : ℕ) : ℝ) - 2) / (((k + 1 : ℕ) : ℝ) - 1) =
          ((k : ℝ) - 1) / ((k : ℝ) - 1 + 1) by push_cast; ring] at hdeg
      obtain ⟨_, hdegS⟩ := minOutDegree_induce_outNeighborSet_gt D u hk1m zero_lt_one hdeg' S
        (D.outDegree_eq_card_filter u).symm
      have hdegS' : (((k : ℝ) - 2) / ((k : ℝ) - 1)) * (Fintype.card ↑(S : Set V) : ℝ) <
          ((D.induce (S : Set V)).minOutDegree : ℝ) := by
        rwa [show (((k : ℝ) - 1 - 1) / ((k : ℝ) - 1)) = ((k : ℝ) - 2) / ((k : ℝ) - 1) by ring]
          at hdegS
      exact (property_append_source (fun hu ↦ hloop.not_adj_self u (Finset.mem_filter.mp hu).2)
        (fun _ hs ↦ (Finset.mem_filter.mp hs).2) (ih hk2 (hloop.induce _) hdegS')).trans
        ⟨Digraph.Copy.induce D _⟩
    · obtain rfl : k = 1 := by omega
      obtain ⟨u⟩ := hne
      obtain ⟨w, hwu⟩ := Digraph.outDegree_pos_iff.mp (lt_of_lt_of_le
        (by simpa using hdeg : 0 < D.minOutDegree) (D.minOutDegree_le u))
      exact containsCopy_transitiveTournament_two_of_adj hloop hwu

/-- Strict-inequality strengthening of `lmm:T_r`: if `2 ≤ r`, `V` is nonempty, `D` is loopless,
and `((r - 2) / (r - 1)) * |V| < δ⁺(D)`, then `D` contains `T_r`. -/
theorem containsCopy_transitiveTournament_of_minOutDegree_lt {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} {r : ℕ} (hr : 2 ≤ r) (hloop : D.IsLoopless)
    (hdeg : (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (Fintype.card V : ℝ) < (D.minOutDegree : ℝ)) :
    (transitiveTournament r).ContainsCopy D :=
  containsCopy_turan_aux r hr hloop hdeg

/-- Lemma `lmm:T_r` (exact paper form): if `2 ≤ r`, `D` is loopless, and
`((r - 2) / (r - 1)) * |V| + 1 ≤ δ⁺(D)`, then `D` contains `T_r`. -/
theorem containsCopy_transitiveTournament_of_minOutDegree_le {V : Type*} [Fintype V]
    {D : Digraph V} {r : ℕ} (hr : 2 ≤ r) (hloop : D.IsLoopless)
    (hdeg : (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (Fintype.card V : ℝ) + 1 ≤
      (D.minOutDegree : ℝ)) :
    (transitiveTournament r).ContainsCopy D := by
  have hne : Nonempty V := by
    by_contra he; rw [not_nonempty_iff] at he
    rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr he, Nat.sInf_empty,
      Fintype.card_eq_zero] at hdeg; norm_num at hdeg
  exact containsCopy_transitiveTournament_of_minOutDegree_lt hr hloop (by linarith)

/-- Contrapositive of the strict `lmm:T_r`: a `T_r`-free loopless digraph on a nonempty finite
vertex set (`2 ≤ r`) satisfies `δ⁺(D) ≤ ((r - 2) / (r - 1)) * |V|`. -/
theorem minOutDegree_le_of_isFree_transitiveTournament {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} {r : ℕ} (hr : 2 ≤ r) (hloop : D.IsLoopless)
    (hfree : (transitiveTournament r).IsFree D) :
    (D.minOutDegree : ℝ) ≤ (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (Fintype.card V : ℝ) := by
  by_contra hgt; rw [not_le] at hgt
  exact hfree (containsCopy_transitiveTournament_of_minOutDegree_lt hr hloop hgt)

end TuranLemma

/-! ### Directed Andrásfai–Erdős–Sós Theorem (`thm:directed-AES`) -/

section DirectedAES

private lemma exists_maximal_isFree_loopless {V : Type*} [Finite V] (D : Digraph V) (r : ℕ)
    (hloop : D.IsLoopless) (hfree : (transitiveTournament r).IsFree D) :
    ∃ D_hat : Digraph V, D ≤ D_hat ∧ D_hat.IsLoopless ∧ (transitiveTournament r).IsFree D_hat ∧
      ∀ u v : V, u ≠ v → ¬ D_hat.Adj u v →
        (transitiveTournament r).ContainsCopy (D_hat.insertArc u v) := by
  have := Fintype.ofFinite V
  let S : Set ℕ := {k : ℕ | ∃ E : Digraph V, D ≤ E ∧ E.IsLoopless ∧
    (transitiveTournament r).IsFree E ∧ E.arcCount = k}
  have hSfin : S.Finite := (Set.finite_le_nat (Fintype.card V * Fintype.card V)).subset
    fun _ ⟨_, _, _, _, heq⟩ ↦ heq ▸ (Digraph.arcCount_mono le_top).trans_eq Digraph.arcCount_top
  let fS := hSfin.toFinset
  have hfS : fS.Nonempty := ⟨D.arcCount, hSfin.mem_toFinset.mpr ⟨D, le_rfl, hloop, hfree, rfl⟩⟩
  obtain ⟨D_hat, hle, hloop', hfree', hcnt⟩ := hSfin.mem_toFinset.mp (Finset.max'_mem fS hfS)
  refine ⟨D_hat, hle, hloop', hfree', fun u v huv hadj ↦ ?_⟩
  by_contra hncopy
  have hloopE : (D_hat.insertArc u v).IsLoopless := fun x hx ↦
    ((Digraph.insertArc_adj _ _ _ _ _).mp hx).elim (hloop'.not_adj_self x)
      (fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2))
  have := Finset.le_max' fS (fS.max' hfS + 1) (hSfin.mem_toFinset.mpr ⟨D_hat.insertArc u v,
    hle.trans (D_hat.le_insertArc u v), hloopE, hncopy,
    (Digraph.arcCount_insertArc_of_not_adj hadj).trans (congrArg (· + 1) hcnt)⟩)
  omega

private lemma exists_finset_tt_of_insertArc {V : Type*} {D : Digraph V} {r : ℕ}
    (hr : 2 ≤ r) (hfree : (transitiveTournament r).IsFree D) {u v : V} (_huv : u ≠ v)
    (hcopy : (transitiveTournament r).ContainsCopy (D.insertArc u v)) :
    ∃ Q : Finset V, u ∉ Q ∧ v ∉ Q ∧ Q.card = r - 2 ∧
      (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert u (Q : Set V))) ∧
      (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert v (Q : Set V))) := by
  classical
  obtain ⟨f⟩ := hcopy
  have hex : ∃ a b : Fin r, a < b ∧ f a = u ∧ f b = v := by
    by_contra hno; push Not at hno
    refine hfree ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, f.injective⟩⟩
    have hadj := f.map_adj hij; rw [Digraph.insertArc_adj] at hadj
    exact hadj.elim id fun ⟨hiu, hjv⟩ ↦
      absurd hjv (hno i j ((transitiveTournament_adj r i j).mp hij) hiu)
  obtain ⟨a, b, hab, hfa, hfb⟩ := hex
  let Q : Finset V := ((Finset.univ.erase a).erase b).image f
  have huQ : u ∉ Q := fun hm ↦ by
    rcases mem_image.mp hm with ⟨i, hi, hfi⟩
    exact (mem_erase.mp (mem_erase.mp hi).2).1 (f.injective (hfi.trans hfa.symm))
  have hvQ : v ∉ Q := fun hm ↦ by
    rcases mem_image.mp hm with ⟨i, hi, hfi⟩
    exact (mem_erase.mp hi).1 (f.injective (hfi.trans hfb.symm))
  have hQcard : Q.card = r - 2 := by
    rw [card_image_of_injective _ f.injective,
      card_erase_of_mem (mem_erase.mpr ⟨(ne_of_lt hab).symm, mem_univ b⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; omega
  have hcopy_erase : ∀ (c other : Fin r) (vtx : V),
      ((c = a ∧ other = b) ∨ (c = b ∧ other = a)) → f other = vtx →
      (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert vtx (Q : Set V))) := by
    intro c other vtx hcab hfo
    have hSc : (Finset.univ.erase c).card = r - 1 := by
      rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
    let σ := (Finset.univ.erase c).orderIsoOfFin hSc
    have hmem : ∀ i : Fin (r - 1), f (σ i).1 ∈ insert vtx (Q : Set V) := fun i ↦ by
      by_cases hio : (σ i).1 = other
      · rw [hio, hfo]; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (mem_coe.mpr (mem_image_of_mem _ ?_))
        rcases hcab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact mem_erase.mpr ⟨hio, mem_erase.mpr ⟨(mem_erase.mp (σ i).2).1, mem_univ _⟩⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp (σ i).2).1, mem_erase.mpr ⟨hio, mem_univ _⟩⟩
    refine ⟨⟨⟨fun i ↦ ⟨f (σ i).1, hmem i⟩, fun {i j} hij ↦ ?_⟩,
      fun _ _ hij ↦ σ.injective (Subtype.ext (f.injective (congrArg Subtype.val hij)))⟩⟩
    rw [Digraph.induce_adj]
    have hadj := f.map_adj ((transitiveTournament_adj r _ _).mpr
      (σ.lt_iff_lt.mpr ((transitiveTournament_adj (r - 1) _ _).mp hij)))
    rw [Digraph.insertArc_adj] at hadj
    refine hadj.elim id fun ⟨hiu, hjv⟩ ↦ False.elim ?_
    rcases hcab with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact (mem_erase.mp (σ _).2).1 (f.injective (hiu.trans hfa.symm))
    · exact (mem_erase.mp (σ _).2).1 (f.injective (hjv.trans hfb.symm))
  exact ⟨Q, huQ, hvQ, hQcard,
    hcopy_erase b a u (.inr ⟨rfl, rfl⟩) hfa, hcopy_erase a b v (.inl ⟨rfl, rfl⟩) hfb⟩

private lemma exists_isFiveWheelLike_of_not_isCompleteMultipartite {V : Type*} [DecidableEq V]
    {D : Digraph V} {r : ℕ} (hr : 3 ≤ r) (hfree : (transitiveTournament r).IsFree D)
    (hmax : ∀ u v : V, u ≠ v → ¬ D.Adj u v →
      (transitiveTournament r).ContainsCopy (D.insertArc u v))
    (hncmp : ¬ D.toSimpleGraphInclusive.IsCompleteMultipartite) :
    ∃ t v w₁ w₂ Q₁ Q₂, IsFiveWheelLike D r t v w₁ w₂ Q₁ Q₂ := by
  obtain ⟨v, w₁, w₂, hP3⟩ :=
    SimpleGraph.exists_isPathGraph3Compl_of_not_isCompleteMultipartite hncmp
  have hnv1 : ¬ D.Adj v w₁ := fun h ↦ hP3.not_adj_fst
    (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hP3.ne_fst, .inl h⟩)
  have hnv2 : ¬ D.Adj v w₂ := fun h ↦ hP3.not_adj_snd
    (by rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hP3.ne_snd, .inl h⟩)
  obtain ⟨Q₁, hv1, hw1, hc1, htv1, htw1⟩ :=
    exists_finset_tt_of_insertArc (by omega) hfree hP3.ne_fst (hmax v w₁ hP3.ne_fst hnv1)
  obtain ⟨Q₂, hv2, hw2, hc2, htv2, htw2⟩ :=
    exists_finset_tt_of_insertArc (by omega) hfree hP3.ne_snd (hmax v w₂ hP3.ne_snd hnv2)
  exact ⟨(Q₁ ∩ Q₂).card, v, w₁, w₂, Q₁, Q₂,
    ⟨hP3, hv1, hv2, hw1, hw2, hc1, hc2, rfl, htv1, htw1, htv2, htw2⟩⟩

private lemma exists_not_adj_of_tt {V : Type*} {D : Digraph V} {r : ℕ} (hr : 2 ≤ r)
    (hloop : D.IsLoopless) (hfree : (transitiveTournament r).IsFree D) {S : Finset V}
    (hT : (transitiveTournament (r - 1)).ContainsCopy (D.induce (S : Set V))) (x : V) :
    ∃ y ∈ S, ¬ D.Adj y x := by
  by_contra hno; push Not at hno
  have hplus := property_append_sink (fun hx ↦ hloop.not_adj_self x (hno x hx)) hno hT
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hplus
  exact hfree (hplus.trans ⟨Digraph.Copy.induce D _⟩)

private lemma fiveWheelLike_inter_card_le {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {r t : ℕ} (hr : 3 ≤ r) (hloop : D.IsLoopless) (hfree : (transitiveTournament r).IsFree D)
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ))
    {v w₁ w₂ : V} {Q₁ Q₂ : Finset V} (hW : IsFiveWheelLike D r t v w₁ w₂ Q₁ Q₂) :
    t ≤ r - 3 := by
  classical
  have ht_le : t ≤ r - 2 := hW.card_inter ▸ hW.card_left ▸ card_le_card inter_subset_left
  by_contra hgt; have hteq : t = r - 2 := by omega
  have hQeq : Q₁ = Q₂ := (eq_of_subset_of_card_le inter_subset_left
    (by rw [hW.card_inter, hW.card_left, hteq])).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by rw [hW.card_inter, hW.card_right, hteq]))
  subst hQeq
  let U : Finset V := insert w₁ (insert w₂ Q₁)
  have hw2L := hW.w₂_notMem_left hr
  have hUcard : U.card = r := by
    rw [card_insert_of_notMem (by simp [hW.isPathGraph3Compl.fst_ne_snd, hW.w₁_notMem_left]),
      card_insert_of_notMem hw2L, hW.card_left]; omega
  have hUadj : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → D.toSimpleGraphInclusive.Adj a b :=
    fun a ha b hb hne ↦ by
      have hLc : (insert w₁ Q₁).card = r - 1 := by
        rw [card_insert_of_notMem hW.w₁_notMem_left, hW.card_left]; omega
      have hRc : (insert w₂ Q₁).card = r - 1 := by
        rw [card_insert_of_notMem hw2L, hW.card_left]; omega
      rcases mem_insert.mp ha with ha1 | ha' <;> rcases mem_insert.mp hb with hb1 | hb'
      · exact absurd (ha1.trans hb1.symm) hne
      · exact (mem_insert.mp hb').elim (fun h ↦ ha1 ▸ h ▸ hW.isPathGraph3Compl.adj)
          fun hbQ ↦ adj_of_containsCopy_transitiveTournament hLc ((coe_insert w₁ Q₁).symm ▸
            hW.tt_left_w) (ha1 ▸ mem_insert_self w₁ Q₁) (mem_insert_of_mem hbQ) hne
      · exact (mem_insert.mp ha').elim (fun h ↦ hb1 ▸ h ▸ hW.isPathGraph3Compl.adj.symm)
          fun haQ ↦ adj_of_containsCopy_transitiveTournament hLc ((coe_insert w₁ Q₁).symm ▸
            hW.tt_left_w) (mem_insert_of_mem haQ) (hb1 ▸ mem_insert_self w₁ Q₁) hne
      · exact adj_of_containsCopy_transitiveTournament hRc
          ((coe_insert w₂ Q₁).symm ▸ hW.tt_right_w) ha' hb' hne
  let domU (x : V) : Finset V := U.filter (fun u ↦ D.Adj u x)
  have hdomU_le : ∀ x : V, (domU x).card ≤ r - 1 := fun x ↦ by_contra fun hgt_d ↦ by
    have hle_U : (domU x).card ≤ r := (card_le_card (filter_subset _ U)).trans_eq hUcard
    have hdom_all : domU x = U := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hforall : ∀ u ∈ insert w₁ Q₁, D.Adj u x := fun u hu ↦ by
      have huU : u ∈ U := (mem_insert.mp hu).elim (fun h ↦ h ▸ mem_insert_self _ _)
        (fun h ↦ mem_insert_of_mem (mem_insert_of_mem h))
      rw [← hdom_all] at huU; exact (mem_filter.mp huU).2
    have hplus := property_append_sink (fun hx ↦ hloop.not_adj_self x (hforall x hx)) hforall
      ((coe_insert w₁ Q₁).symm ▸ hW.tt_left_w)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hplus
    exact hfree (hplus.trans ⟨Digraph.Copy.induce D _⟩)
  let Y : Finset V := Finset.univ.filter (fun x ↦ (domU x).card = r - 1)
  let Z : Finset V := Finset.univ \ Y
  have hYZ : Y.card + Z.card = Fintype.card V := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ]
    exact Nat.add_sub_of_le (card_le_univ Y)
  have heq222 : (r : ℝ) * (D.minOutDegree : ℝ) ≤
      ((r : ℝ) - 1) * (Fintype.card V : ℝ) - (Z.card : ℝ) := by
    have hdouble : ∑ u ∈ U, D.outDegree u = ∑ x : V, (domU x).card := by
      simp_rw [D.outDegree_eq_card_filter, domU, card_filter]; exact sum_comm
    have hsum_deg : r * D.minOutDegree ≤ ∑ u ∈ U, D.outDegree u := by
      simpa [sum_const, smul_eq_mul, hUcard] using
        sum_le_sum (s := U) fun u _ ↦ D.minOutDegree_le u
    have hsplit := sum_sdiff (subset_univ Y) (f := fun x ↦ (domU x).card)
    change ∑ x ∈ Z, (domU x).card + ∑ x ∈ Y, (domU x).card = ∑ x : V, (domU x).card at hsplit
    have hYsum : ∑ x ∈ Y, (domU x).card = (r - 1) * Y.card := by
      rw [sum_congr rfl fun x hx ↦ (mem_filter.mp hx).2, sum_const, smul_eq_mul, mul_comm]
    have hZsum : ∑ x ∈ Z, (domU x).card ≤ (r - 2) * Z.card := by
      refine (sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
      have hne : (domU x).card ≠ r - 1 := fun heq ↦
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, heq⟩)
      have := hdomU_le x; omega
    have hreal : (r : ℝ) * (D.minOutDegree : ℝ) ≤
        ((r : ℝ) - 1) * (Y.card : ℝ) + ((r : ℝ) - 2) * (Z.card : ℝ) := by
      have h' := (Nat.cast_le (α := ℝ)).mpr (by omega :
        r * D.minOutDegree ≤ (r - 1) * Y.card + (r - 2) * Z.card)
      push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)] at h'; exact h'
    have hYZr : (Y.card : ℝ) + (Z.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hYZ
    linarith [show ((r : ℝ) - 1) * (Y.card : ℝ) + ((r : ℝ) - 2) * (Z.card : ℝ) =
      ((r : ℝ) - 1) * (Fintype.card V : ℝ) - (Z.card : ℝ) by rw [← hYZr]; ring]
  have h3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h3r4 : (0 : ℝ) < 3 * (r : ℝ) - 4 := by linarith
  have hclear : (3 * (r : ℝ) - 7) * (Fintype.card V : ℝ) <
      (3 * (r : ℝ) - 4) * (D.minOutDegree : ℝ) := by
    have := mul_lt_mul_of_pos_right hdeg h3r4
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt h3r4),
      mul_comm (D.minOutDegree : ℝ)] at this
  rcases Y.eq_empty_or_nonempty with hYempty | hYne
  · have hZeq : (Z.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast (by rw [hYempty, card_empty, zero_add] at hYZ; exact hYZ)
    rw [hZeq] at heq222
    have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
    nlinarith
  · have hYfree : (transitiveTournament (r - 2)).IsFree (D.induce (Y : Set V)) := by
      rintro ⟨f⟩
      let S_Y : Finset V := Finset.univ.image fun i ↦ (f i : V)
      have hSYcard : S_Y.card = r - 2 := by
        rw [card_image_of_injective _ (fun _ _ h ↦ f.injective (Subtype.ext h)),
          card_univ, Fintype.card_fin]
      have hSYsub : S_Y ⊆ Y := fun _ hy ↦ by
        rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact mem_coe.mp (f i).2
      let Bad : Finset V := S_Y.biUnion fun y ↦ U.filter (fun u ↦ ¬ D.Adj u y)
      have hBad_card : Bad.card ≤ r - 2 := calc
        Bad.card ≤ ∑ y ∈ S_Y, (U.filter (fun u ↦ ¬ D.Adj u y)).card := card_biUnion_le
        _ ≤ ∑ _y ∈ S_Y, 1 := sum_le_sum fun y hy ↦ by
            have hy_dom : (domU y).card = r - 1 := (mem_filter.mp (hSYsub hy)).2
            have hp := card_filter_add_card_filter_not (s := U) (p := fun u ↦ D.Adj u y)
            change (domU y).card + (U.filter (fun u ↦ ¬ D.Adj u y)).card = U.card at hp; omega
        _ = r - 2 := by rw [sum_const, smul_eq_mul, hSYcard, mul_one]
      have hBad_sub : Bad ⊆ U := biUnion_subset.mpr fun _ _ ↦ filter_subset _ _
      have hgood : 2 ≤ (U \ Bad).card := by rw [card_sdiff_of_subset hBad_sub, hUcard]; omega
      obtain ⟨a, ha, b, hb, hab_ne⟩ := one_lt_card.mp (by omega : 1 < (U \ Bad).card)
      have hdom_all : ∀ c ∈ U \ Bad, ∀ y ∈ S_Y, D.Adj c y := fun c hc y hy ↦ by_contra fun hnot ↦
        (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hnot⟩⟩)
      have hSYtt := containsCopy_induce_image f
      have append_two {p q : V} (hpq : D.Adj p q) (hp_dom : ∀ y ∈ S_Y, D.Adj p y)
          (hq_dom : ∀ y ∈ S_Y, D.Adj q y) : False := by
        have hqS : q ∉ S_Y := fun hq ↦ hloop.not_adj_self q (hq_dom q hq)
        have hpS : p ∉ insert q S_Y := fun hp ↦ (mem_insert.mp hp).elim
          (fun h ↦ hloop.not_adj_self p (h ▸ hpq)) (fun hp' ↦ hloop.not_adj_self p (hp_dom p hp'))
        have h2 := property_append_source hpS (fun s hs ↦
          (mem_insert.mp hs).elim (fun h ↦ h ▸ hpq) (hp_dom s))
          ((coe_insert q S_Y).symm ▸ property_append_source hqS hq_dom hSYtt)
        rw [show r - 2 + 1 + 1 = r by omega] at h2
        exact hfree (h2.trans ⟨Digraph.Copy.induce D _⟩)
      exact (hUadj a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab_ne).2.elim
        (fun h ↦ append_two h (hdom_all a ha) (hdom_all b hb))
        (fun h ↦ append_two h (hdom_all b hb) (hdom_all a ha))
    rcases lt_or_eq_of_le hr with hr4 | rfl
    · have hY_ne : Nonempty ↑(Y : Set V) := ⟨⟨hYne.choose, mem_coe.mpr hYne.choose_spec⟩⟩
      have hminY := minOutDegree_le_of_isFree_transitiveTournament (by omega : 2 ≤ r - 2)
        (hloop.induce _) hYfree
      rw [show (Fintype.card ↑(Y : Set V) : ℝ) = (Y.card : ℝ) by simp] at hminY
      obtain ⟨y₀, hy₀⟩ : ∃ y : ↑(Y : Set V),
          (D.induce (Y : Set V)).outDegree y = (D.induce (Y : Set V)).minOutDegree := by
        rw [Digraph.minOutDegree_def]; exact Nat.sInf_mem (Set.range_nonempty _)
      have hout_ge := outDegree_induce_finset_ge D Y y₀; rw [hy₀] at hout_ge
      have hYZr : (Y.card : ℝ) + (Z.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hYZ
      rw [show (Fintype.card V : ℝ) - (Y.card : ℝ) = (Z.card : ℝ) by linarith] at hout_ge
      have hr4r : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      have hr3_pos : (0 : ℝ) < (r : ℝ) - 3 := by linarith
      have heq111 : ((r : ℝ) - 3) * (D.minOutDegree : ℝ) ≤
          ((r : ℝ) - 4) * (Fintype.card V : ℝ) + (Z.card : ℝ) := by
        rw [show (((r - 2 : ℕ) : ℝ) - 2) / (((r - 2 : ℕ) : ℝ) - 1) =
          ((r : ℝ) - 4) / ((r : ℝ) - 3) by rw [Nat.cast_sub (by omega : 2 ≤ r)]; push_cast; ring]
          at hminY
        have := mul_le_mul_of_nonneg_right (hout_ge.trans hminY) (le_of_lt hr3_pos)
        rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hr3_pos)] at this
        linarith [show ((r : ℝ) - 3) * (D.minOutDegree : ℝ) -
          ((r : ℝ) - 4) * (Fintype.card V : ℝ) - (Z.card : ℝ) =
          ((D.minOutDegree : ℝ) - (Z.card : ℝ)) * ((r : ℝ) - 3) -
            ((r : ℝ) - 4) * (Y.card : ℝ) by rw [← hYZr]; ring]
      have : (2 * (r : ℝ) - 3) * (D.minOutDegree : ℝ) ≤
          (2 * (r : ℝ) - 5) * (Fintype.card V : ℝ) := by linarith
      have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
      have := Nat.cast_nonneg (α := ℝ) D.minOutDegree; nlinarith
    · exact hYfree (containsCopy_transitiveTournament_one ⟨hYne.choose,
        mem_coe.mpr hYne.choose_spec⟩)

private lemma append_x_to_erased_Q {V : Type*} [DecidableEq V] {D : Digraph V} {r : ℕ}
    (hr : 3 ≤ r) (hloop : D.IsLoopless) {v w x z : V} {Q : Finset V}
    (hz : z ∈ Q) (hQ : Q.card = r - 2) (hvQ : v ∉ Q) (hwQ : w ∉ Q) (hxQ : x ∉ Q)
    (hvx : D.Adj v x) (hwx : D.Adj w x) (hQx : ∀ u ∈ Q.erase z, D.Adj u x)
    (htv : (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert v (Q : Set V))))
    (htw : (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert w (Q : Set V)))) :
    (insert x (Q.erase z)).card = r - 2 ∧ v ∉ insert x (Q.erase z) ∧
      w ∉ insert x (Q.erase z) ∧
      (transitiveTournament (r - 1)).ContainsCopy
        (D.induce (insert v ((insert x (Q.erase z) : Finset V) : Set V))) ∧
      (transitiveTournament (r - 1)).ContainsCopy
        (D.induce (insert w ((insert x (Q.erase z) : Finset V) : Set V))) := by
  have hx_er : x ∉ Q.erase z := fun h ↦ hxQ (erase_subset _ _ h)
  have hcard : (insert x (Q.erase z)).card = r - 2 := by
    rw [card_insert_of_notMem hx_er, card_erase_of_mem hz, hQ]; omega
  have hnot : ∀ {a : V}, a ∉ Q → D.Adj a x → a ∉ insert x (Q.erase z) := fun haQ hax h ↦ by
    simp only [mem_insert, mem_erase] at h
    exact h.elim (hloop.ne_of_adj hax) (fun h' ↦ haQ h'.2)
  have hstep : ∀ {a : V}, a ∉ Q → D.Adj a x →
      (transitiveTournament (r - 1)).ContainsCopy (D.induce (insert a (Q : Set V))) →
      (transitiveTournament (r - 1)).ContainsCopy
        (D.induce (insert a ((insert x (Q.erase z) : Finset V) : Set V))) := by
    intro a haQ hax hta
    have hza : z ≠ a := fun h ↦ haQ (h ▸ hz)
    have hacard : (insert a Q).card = r - 1 := by rw [card_insert_of_notMem haQ, hQ]; omega
    have her := property_erase (mem_insert_of_mem hz) hacard ((coe_insert a Q).symm ▸ hta)
    rw [show (insert a Q).erase z = insert a (Q.erase z) from by
      ext y; simp only [mem_erase, mem_insert]
      by_cases hya : y = a <;> simp [hya, hza.symm]] at her
    have hx_ins : x ∉ insert a (Q.erase z) := by
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨(hloop.ne_of_adj hax).symm, fun h ↦ hxQ h.2⟩
    have hplus := property_append_sink hx_ins
      (fun s hs ↦ (mem_insert.mp hs).elim (fun h ↦ h ▸ hax) (hQx s)) her
    rwa [show r - 1 - 1 + 1 = r - 1 by omega, ← coe_insert, insert_comm, coe_insert] at hplus
  exact ⟨hcard, hnot hvQ hvx, hnot hwQ hwx, hstep hvQ hvx htv, hstep hwQ hwx htw⟩

private lemma fiveWheelLike_non_dominator_card_ge_three {V : Type*} [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {r t : ℕ} (hr : 3 ≤ r) (hloop : D.IsLoopless)
    (hfree : (transitiveTournament r).IsFree D)
    {v w₁ w₂ : V} {Q₁ Q₂ : Finset V} (hW : IsFiveWheelLike D r t v w₁ w₂ Q₁ Q₂)
    (hmax : ∀ t' ≤ r - 2,
      (∃ v' w₁' w₂' Q₁' Q₂', IsFiveWheelLike D r t' v' w₁' w₂' Q₁' Q₂') → t' ≤ t)
    {x : V} (hx : ∀ u ∈ Q₁ ∩ Q₂, D.Adj u x) :
    3 ≤ ((insert v (insert w₁ (insert w₂ (Q₁ ∪ Q₂)))).filter (fun w ↦ ¬ D.Adj w x)).card := by
  let W := insert v (insert w₁ (insert w₂ (Q₁ ∪ Q₂)))
  have hvW : v ∈ W := mem_insert_self _ _
  have hw1W : w₁ ∈ W := by simp [W]
  have hw2W : w₂ ∈ W := by simp [W]
  have hQ1W : Q₁ ⊆ W := fun _ hq ↦ by simp [W, hq]
  have hQ2W : Q₂ ⊆ W := fun _ hq ↦ by simp [W, hq]
  have h3_of {a b c : V} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hab : a ≠ b) (hac : a ≠ c)
      (hbc : b ≠ c) (hna : ¬ D.Adj a x) (hnb : ¬ D.Adj b x) (hnc : ¬ D.Adj c x) :
      3 ≤ (W.filter (fun w ↦ ¬ D.Adj w x)).card := by
    rw [← show ({a, b, c} : Finset V).card = 3 by
      rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]]
    refine card_le_card fun z hz ↦ ?_
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
  obtain ⟨y₁, hy1_mem, hy1_na⟩ := exists_not_adj_of_tt (by omega) hloop hfree
    ((coe_insert w₁ Q₁).symm ▸ hW.tt_left_w) x
  obtain ⟨y₂, hy2_mem, hy2_na⟩ := exists_not_adj_of_tt (by omega) hloop hfree
    ((coe_insert w₂ Q₂).symm ▸ hW.tt_right_w) x
  have hy1W : y₁ ∈ W := (mem_insert.mp hy1_mem).elim (fun h ↦ h ▸ hw1W) (fun h ↦ hQ1W h)
  have hy2W : y₂ ∈ W := (mem_insert.mp hy2_mem).elim (fun h ↦ h ▸ hw2W) (fun h ↦ hQ2W h)
  have hy1_ne_v : v ≠ y₁ := fun h ↦
    (mem_insert.mp (h ▸ hy1_mem)).elim hW.isPathGraph3Compl.ne_fst hW.v_notMem_left
  have hy2_ne_v : v ≠ y₂ := fun h ↦
    (mem_insert.mp (h ▸ hy2_mem)).elim hW.isPathGraph3Compl.ne_snd hW.v_notMem_right
  have hy1_ne_y2 : y₁ ≠ y₂ := fun heq ↦ by
    rw [heq] at hy1_mem
    rcases mem_insert.mp hy1_mem with h1 | h1 <;> rcases mem_insert.mp hy2_mem with h2 | h2
    · exact hW.isPathGraph3Compl.fst_ne_snd (h1.symm.trans h2)
    · exact hW.w₁_notMem_right hr (h1 ▸ h2)
    · exact hW.w₂_notMem_left hr (h2 ▸ h1)
    · exact hy2_na (hx y₂ (mem_inter.mpr ⟨h1, h2⟩))
  by_cases hvx : D.Adj v x
  · obtain ⟨z₁, hz1_mem, hz1_na⟩ := exists_not_adj_of_tt (by omega) hloop hfree
      ((coe_insert v Q₁).symm ▸ hW.tt_left_v) x
    obtain ⟨z₂, hz2_mem, hz2_na⟩ := exists_not_adj_of_tt (by omega) hloop hfree
      ((coe_insert v Q₂).symm ▸ hW.tt_right_v) x
    have hz1Q1 : z₁ ∈ Q₁ := (mem_insert.mp hz1_mem).resolve_left fun h ↦ hz1_na (h ▸ hvx)
    have hz2Q2 : z₂ ∈ Q₂ := (mem_insert.mp hz2_mem).resolve_left fun h ↦ hz2_na (h ▸ hvx)
    have hz1nQ2 : z₁ ∉ Q₂ := fun h ↦ hz1_na (hx z₁ (mem_inter.mpr ⟨hz1Q1, h⟩))
    have hz2nQ1 : z₂ ∉ Q₁ := fun h ↦ hz2_na (hx z₂ (mem_inter.mpr ⟨h, hz2Q2⟩))
    have hz1_ne_z2 : z₁ ≠ z₂ := fun h ↦ hz1nQ2 (h ▸ hz2Q2)
    by_cases hw1x : D.Adj w₁ x
    · by_cases hw2x : D.Adj w₂ x
      · by_cases hex1 : ∃ z₁' ∈ (Q₁ \ Q₂).erase z₁, ¬ D.Adj z₁' x
        · obtain ⟨z₁', hz1', hz1'_na⟩ := hex1
          exact h3_of (hQ1W hz1Q1) (hQ1W (mem_sdiff.mp (erase_subset _ _ hz1')).1)
            (hQ2W hz2Q2) (mem_erase.mp hz1').1.symm hz1_ne_z2
            (fun h ↦ (mem_sdiff.mp (erase_subset _ _ hz1')).2 (h ▸ hz2Q2))
            hz1_na hz1'_na hz2_na
        · push Not at hex1
          by_cases hex2 : ∃ z₂' ∈ (Q₂ \ Q₁).erase z₂, ¬ D.Adj z₂' x
          · obtain ⟨z₂', hz2', hz2'_na⟩ := hex2
            exact h3_of (hQ1W hz1Q1) (hQ2W hz2Q2)
              (hQ2W (mem_sdiff.mp (erase_subset _ _ hz2')).1) hz1_ne_z2
              (fun h ↦ (mem_sdiff.mp (erase_subset _ _ hz2')).2 (h ▸ hz1Q1))
              (mem_erase.mp hz2').1.symm hz1_na hz2_na hz2'_na
          · push Not at hex2; exfalso
            have hQ1x : ∀ u ∈ Q₁.erase z₁, D.Adj u x := fun u hu ↦
              if hq : u ∈ Q₂ then hx u (mem_inter.mpr ⟨erase_subset _ _ hu, hq⟩)
              else hex1 u (mem_erase.mpr ⟨(mem_erase.mp hu).1,
                mem_sdiff.mpr ⟨(mem_erase.mp hu).2, hq⟩⟩)
            have hQ2x : ∀ u ∈ Q₂.erase z₂, D.Adj u x := fun u hu ↦
              if hq : u ∈ Q₁ then hx u (mem_inter.mpr ⟨hq, erase_subset _ _ hu⟩)
              else hex2 u (mem_erase.mpr ⟨(mem_erase.mp hu).1,
                mem_sdiff.mpr ⟨(mem_erase.mp hu).2, hq⟩⟩)
            have ht1_le : t + 1 ≤ r - 2 := by
              have hlt : (Q₁ ∩ Q₂).card < Q₁.card := card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,
                  fun heq ↦ hz1nQ2 (mem_inter.mp (heq ▸ hz1Q1)).2⟩)
              rw [hW.card_inter, hW.card_left] at hlt; omega
            let TT (S : Set V) := (transitiveTournament (r - 1)).ContainsCopy (D.induce S)
            have extend_side {w z : V} {Q Qo : Finset V} (hz : z ∈ Q) (hQ : Q.card = r - 2)
                (hvQ : v ∉ Q) (hwQ : w ∉ Q) (hzno : z ∉ Qo) (hwx : D.Adj w x)
                (hQx : ∀ u ∈ Q.erase z, D.Adj u x)
                (htv : TT (insert v (Q : Set V))) (htw : TT (insert w (Q : Set V))) :
                ∃ Q' : Finset V, Q'.card = r - 2 ∧ v ∉ Q' ∧ w ∉ Q' ∧ x ∈ Q' ∧
                  (∀ u ∈ Q', u ≠ x → u ∈ Q) ∧ (Q ∩ Qo ⊆ Q') ∧
                  TT (insert v (Q' : Set V)) ∧ TT (insert w (Q' : Set V)) := by
              by_cases hxQ : x ∈ Q
              · exact ⟨Q, hQ, hvQ, hwQ, hxQ, fun _ h _ ↦ h, inter_subset_left, htv, htw⟩
              · obtain ⟨hc, hv', hw', htv', htw'⟩ :=
                  append_x_to_erased_Q hr hloop hz hQ hvQ hwQ hxQ hvx hwx hQx htv htw
                exact ⟨insert x (Q.erase z), hc, hv', hw', mem_insert_self _ _,
                  fun _ hu hux ↦ erase_subset _ _ ((mem_insert.mp hu).resolve_left hux),
                  fun _ hu ↦ mem_insert_of_mem (mem_erase.mpr
                    ⟨fun h ↦ hzno (h ▸ (mem_inter.mp hu).2), (mem_inter.mp hu).1⟩), htv', htw'⟩
            obtain ⟨Q₁', hc1, hv1, hw1, hx1', hsub1, hI1, htv1, htw1⟩ := extend_side hz1Q1
              hW.card_left hW.v_notMem_left hW.w₁_notMem_left hz1nQ2 hw1x hQ1x
              hW.tt_left_v hW.tt_left_w
            obtain ⟨Q₂', hc2, hv2, hw2, hx2', hsub2, hI2, htv2, htw2⟩ := extend_side hz2Q2
              hW.card_right hW.v_notMem_right hW.w₂_notMem_right hz2nQ1 hw2x hQ2x
              hW.tt_right_v hW.tt_right_w
            have hinter : (Q₁' ∩ Q₂').card = t + 1 := by
              have heq : Q₁' ∩ Q₂' = insert x (Q₁ ∩ Q₂) := by
                ext u; simp only [mem_inter, mem_insert]
                refine ⟨fun ⟨hu1, hu2⟩ ↦ if hux : u = x then .inl hux
                  else .inr ⟨hsub1 u hu1 hux, hsub2 u hu2 hux⟩,
                  fun h ↦ h.elim (fun hux ↦ ⟨hux ▸ hx1', hux ▸ hx2'⟩)
                    (fun hu ↦ ⟨hI1 (mem_inter.mpr hu), hI2 (mem_inter.mpr ⟨hu.2, hu.1⟩)⟩)⟩
              rw [heq, card_insert_of_notMem (fun h ↦ hloop.not_adj_self x (hx x h)),
                hW.card_inter]
            exact absurd (hmax (t + 1) ht1_le ⟨v, w₁, w₂, Q₁', Q₂',
              ⟨hW.isPathGraph3Compl, hv1, hv2, hw1, hw2, hc1, hc2, hinter,
                htv1, htw1, htv2, htw2⟩⟩) (by omega)
      · exact h3_of hw2W (hQ1W hz1Q1) (hQ2W hz2Q2)
          (fun h ↦ hW.w₂_notMem_left hr (h ▸ hz1Q1))
          (fun h ↦ hW.w₂_notMem_right (h ▸ hz2Q2)) hz1_ne_z2 hw2x hz1_na hz2_na
    · exact h3_of hw1W (hQ1W hz1Q1) (hQ2W hz2Q2)
        (fun h ↦ hW.w₁_notMem_left (h ▸ hz1Q1))
        (fun h ↦ hW.w₁_notMem_right hr (h ▸ hz2Q2)) hz1_ne_z2 hw1x hz1_na hz2_na
  · exact h3_of hvW hy1W hy2W hy1_ne_v hy2_ne_v hy1_ne_y2 hvx hy1_na hy2_na

/-- Theorem `thm:directed-AES`: every `T_r`-free loopless digraph (`3 ≤ r`) on `n` vertices with
`δ⁺(D) > ((3r - 7) / (3r - 4)) n` has `(r - 1)`-colorable underlying simple graph `G(D)`. -/
theorem colorable_of_isFree_transitiveTournament {V : Type*} [Fintype V] {D : Digraph V}
    {r : ℕ} (hr : 3 ≤ r) (hloop : D.IsLoopless) (hfree : (transitiveTournament r).IsFree D)
    (hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D.minOutDegree : ℝ)) :
    D.toSimpleGraphInclusive.Colorable (r - 1) := by
  by_cases hV : IsEmpty V; · exact SimpleGraph.Colorable.of_isEmpty (r - 1)
  have hne : Nonempty V := not_isEmpty_iff.mp hV
  classical
  obtain ⟨D_hat, hle, hloop', hfree', hmax⟩ := exists_maximal_isFree_loopless D r hloop hfree
  have hdeg' : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card V : ℝ) <
      (D_hat.minOutDegree : ℝ) := lt_of_lt_of_le hdeg (Nat.cast_le.mpr
    (Digraph.le_minOutDegree_iff.mpr fun v ↦
      (D.minOutDegree_le v).trans (D.outDegree_mono hle v)))
  suffices hcol : D_hat.toSimpleGraphInclusive.Colorable (r - 1) from
    hcol.mono_left (Digraph.toSimpleGraphInclusive_mono hle)
  by_cases hcmp : D_hat.toSimpleGraphInclusive.IsCompleteMultipartite
  · by_contra hncol
    exact hfree' (containsCopy_transitiveTournament_of_isCompleteMultipartite hr hloop' hcmp
      hncol hdeg')
  · exfalso
    obtain ⟨t₀, v₀, w₁₀, w₂₀, Q₁₀, Q₂₀, hW₀⟩ :=
      exists_isFiveWheelLike_of_not_isCompleteMultipartite hr hfree' hmax hcmp
    let Tset : Finset ℕ := (Finset.range (r - 1)).filter fun t' ↦
      ∃ v w₁ w₂ Q₁ Q₂, IsFiveWheelLike D_hat r t' v w₁ w₂ Q₁ Q₂
    have hTne : Tset.Nonempty := ⟨t₀, mem_filter.mpr ⟨mem_range.mpr (by
      have := hW₀.card_inter ▸ hW₀.card_left ▸ card_le_card (inter_subset_left :
        Q₁₀ ∩ Q₂₀ ⊆ Q₁₀); omega), v₀, w₁₀, w₂₀, Q₁₀, Q₂₀, hW₀⟩⟩
    let t := Tset.max' hTne
    obtain ⟨v, w₁, w₂, Q₁, Q₂, hW⟩ := (mem_filter.mp (max'_mem Tset hTne)).2
    have hmax_t : ∀ t' ≤ r - 2,
        (∃ v' w₁' w₂' Q₁' Q₂', IsFiveWheelLike D_hat r t' v' w₁' w₂' Q₁' Q₂') → t' ≤ t :=
      fun t' _ hex ↦ le_max' Tset t' (mem_filter.mpr ⟨mem_range.mpr (by omega), hex⟩)
    have ht_le : t ≤ r - 3 := fiveWheelLike_inter_card_le hr hloop' hfree' hdeg' hW
    let W := insert v (insert w₁ (insert w₂ (Q₁ ∪ Q₂)))
    have hWcard : W.card = 2 * r - t - 1 := hW.card_vertices hr
    let I := Q₁ ∩ Q₂; have hIcard : I.card = t := hW.card_inter
    let A : V → Finset V := fun u ↦ Finset.univ.filter (D_hat.Adj u)
    let X : Finset V := Finset.univ.filter fun x ↦ ∀ u ∈ I, D_hat.Adj u x
    have hX_lower : (t : ℝ) * (D_hat.minOutDegree : ℝ) -
        ((t : ℝ) - 1) * (Fintype.card V : ℝ) ≤ (X.card : ℝ) := by
      have hie := real_inclusion_exclusion_biInter I A
      rw [show ({x : V | ∀ u ∈ I, x ∈ A u} : Set V) = (X : Set V) from by ext x; simp [A, X],
        Set.ncard_coe_finset, hIcard] at hie
      have hsum : (t : ℝ) * (D_hat.minOutDegree : ℝ) ≤ ∑ u ∈ I, ((A u).card : ℝ) := by
        have hle1 := sum_le_sum (s := I) fun u _ ↦
          (Nat.cast_le (α := ℝ)).mpr (D_hat.outDegree_eq_card_filter u ▸ D_hat.minOutDegree_le u)
        rwa [sum_const, nsmul_eq_mul, hIcard] at hle1
      linarith
    have hX_upper : W.card * D_hat.minOutDegree ≤
        (W.card - 3) * X.card + (W.card - 1) * (Fintype.card V - X.card) := by
      have hdouble : ∑ w ∈ W, D_hat.outDegree w =
          ∑ x : V, (W.filter (fun w ↦ D_hat.Adj w x)).card := by
        simp_rw [D_hat.outDegree_eq_card_filter, card_filter]; exact sum_comm
      have hdeg_sum : W.card * D_hat.minOutDegree ≤ ∑ w ∈ W, D_hat.outDegree w := by
        simpa [sum_const, smul_eq_mul] using sum_le_sum (s := W) fun w _ ↦ D_hat.minOutDegree_le w
      have hsplit := sum_sdiff (subset_univ X)
        (f := fun x ↦ (W.filter (fun w ↦ D_hat.Adj w x)).card)
      change ∑ x ∈ Finset.univ \ X, (W.filter (fun w ↦ D_hat.Adj w x)).card +
          ∑ x ∈ X, (W.filter (fun w ↦ D_hat.Adj w x)).card =
        ∑ x : V, (W.filter (fun w ↦ D_hat.Adj w x)).card at hsplit
      have hXpart : ∑ x ∈ X, (W.filter (fun w ↦ D_hat.Adj w x)).card ≤
          (W.card - 3) * X.card := by
        refine (sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
        have h3 := fiveWheelLike_non_dominator_card_ge_three hr hloop' hfree' hW hmax_t
          (mem_filter.mp hx).2
        change 3 ≤ (W.filter (fun w ↦ ¬ D_hat.Adj w x)).card at h3
        have := card_filter_add_card_filter_not (s := W) (p := fun w ↦ D_hat.Adj w x); omega
      have hYcpart : ∑ x ∈ Finset.univ \ X, (W.filter (fun w ↦ D_hat.Adj w x)).card ≤
          (W.card - 1) * (Fintype.card V - X.card) := by
        refine (sum_le_sum fun x _ ↦ ?_).trans_eq (by
          rw [sum_const, smul_eq_mul, mul_comm, card_sdiff_of_subset (subset_univ X), card_univ])
        obtain ⟨y, hyL, hy_na⟩ := exists_not_adj_of_tt (by omega) hloop' hfree'
          ((coe_insert w₁ Q₁).symm ▸ hW.tt_left_w) x
        have hyW : y ∈ W :=
          (mem_insert.mp hyL).elim (fun h ↦ h ▸ by simp [W]) (fun h ↦ by simp [W, h])
        have := card_filter_add_card_filter_not (s := W) (p := fun w ↦ D_hat.Adj w x)
        have : 0 < (W.filter (fun w ↦ ¬ D_hat.Adj w x)).card :=
          card_pos.mpr ⟨y, mem_filter.mpr ⟨hyW, hy_na⟩⟩
        omega
      omega
    have hX_upper_real : (W.card : ℝ) * (D_hat.minOutDegree : ℝ) ≤
        ((W.card : ℝ) - 1) * (Fintype.card V : ℝ) - 2 * (X.card : ℝ) := by
      have h' := (Nat.cast_le (α := ℝ)).mpr hX_upper
      push_cast [Nat.cast_sub (card_le_univ X), Nat.cast_sub (by omega : 3 ≤ W.card),
        Nat.cast_sub (by omega : 1 ≤ W.card)] at h'; linarith
    have hWreal : (W.card : ℝ) = 2 * (r : ℝ) - (t : ℝ) - 1 := by
      rw [hWcard, Nat.cast_sub (by omega : 1 ≤ 2 * r - t), Nat.cast_sub (by omega : t ≤ 2 * r)]
      push_cast; ring
    have hcomb : (2 * (r : ℝ) + (t : ℝ) - 1) * (D_hat.minOutDegree : ℝ) ≤
        (2 * (r : ℝ) + (t : ℝ) - 4) * (Fintype.card V : ℝ) := by
      rw [hWreal] at hX_upper_real; linarith
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h3r4 : (0 : ℝ) < 3 * (r : ℝ) - 4 := by linarith
    have hclear : (3 * (r : ℝ) - 7) * (Fintype.card V : ℝ) <
        (3 * (r : ℝ) - 4) * (D_hat.minOutDegree : ℝ) := by
      have := mul_lt_mul_of_pos_right hdeg' h3r4
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (ne_of_gt h3r4),
        mul_comm (D_hat.minOutDegree : ℝ)] at this
    have htr : (t : ℝ) ≤ (r : ℝ) - 3 := by
      simpa [Nat.cast_sub hr] using (Nat.cast_le (α := ℝ)).mpr ht_le
    have := Nat.cast_nonneg (α := ℝ) t; have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    have := Nat.cast_nonneg (α := ℝ) D_hat.minOutDegree; nlinarith

end DirectedAES

/-! ### Extremal Construction `G_n^r` and Theorem `thm:1.1` -/

section ExtremalAndProfile

/-- Extremal simple graph `G_n^r = C_5[m] ∨ K_{r-3}[3m]` on `n = (3r - 4) m` vertices
(for `r = 3`, `Fin (r - 3) = Fin 0` so `G_n^3 = C_5[m]`). -/
def aesExtremalGraph (r m : ℕ) :
    SimpleGraph ((Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))) :=
  (PaperLib.SimpleGraph.uniformBlowup (SimpleGraph.cycleGraph 5) m).join
    (SimpleGraph.completeEquipartiteGraph (r - 3) (3 * m))

lemma aesExtremalGraph_def (r m : ℕ) :
    aesExtremalGraph r m = (PaperLib.SimpleGraph.uniformBlowup (SimpleGraph.cycleGraph 5) m).join
      (SimpleGraph.completeEquipartiteGraph (r - 3) (3 * m)) := by rfl

@[simp, grind =] theorem aesExtremalGraph_adj_inl_inl (r m : ℕ) (u₁ u₂ : Fin 5 × Fin m) :
    (aesExtremalGraph r m).Adj (.inl u₁) (.inl u₂) ↔
      (SimpleGraph.cycleGraph 5).Adj u₁.1 u₂.1 := by
  rw [aesExtremalGraph_def, SimpleGraph.join_adj_inl, PaperLib.SimpleGraph.uniformBlowup_adj]

@[simp, grind =]
theorem aesExtremalGraph_adj_inr_inr (r m : ℕ) (w₁ w₂ : Fin (r - 3) × Fin (3 * m)) :
    (aesExtremalGraph r m).Adj (.inr w₁) (.inr w₂) ↔ w₁.1 ≠ w₂.1 := by
  rw [aesExtremalGraph_def, SimpleGraph.join_adj_inr, SimpleGraph.completeEquipartiteGraph_adj]

@[simp] theorem aesExtremalGraph_adj_inl_inr (r m : ℕ) (u : Fin 5 × Fin m)
    (w : Fin (r - 3) × Fin (3 * m)) : (aesExtremalGraph r m).Adj (.inl u) (.inr w) := by
  rw [aesExtremalGraph_def]; exact SimpleGraph.join_adj_inl_inr _ _

@[simp] theorem aesExtremalGraph_adj_inr_inl (r m : ℕ) (w : Fin (r - 3) × Fin (3 * m))
    (u : Fin 5 × Fin m) : (aesExtremalGraph r m).Adj (.inr w) (.inl u) := by
  rw [aesExtremalGraph_def]; exact SimpleGraph.join_adj_inr_inl _ _

/-- Double orientation `\overleftrightarrow{G_n^r}` of `aesExtremalGraph r m`. -/
def aesExtremalDigraph (r m : ℕ) :
    Digraph ((Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))) :=
  (aesExtremalGraph r m).toDigraph

lemma aesExtremalDigraph_def (r m : ℕ) :
    aesExtremalDigraph r m = (aesExtremalGraph r m).toDigraph := by rfl

@[simp, grind =] theorem aesExtremalDigraph_adj (r m : ℕ)
    (x y : (Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))) :
    (aesExtremalDigraph r m).Adj x y ↔ (aesExtremalGraph r m).Adj x y := by
  rw [aesExtremalDigraph_def, SimpleGraph.toDigraph_adj]

theorem aesExtremalDigraph_isLoopless (r m : ℕ) : (aesExtremalDigraph r m).IsLoopless := by
  rw [aesExtremalDigraph_def]; exact (aesExtremalGraph r m).isLoopless_toDigraph

@[simp] theorem aesExtremalDigraph_toSimpleGraphInclusive (r m : ℕ) :
    (aesExtremalDigraph r m).toSimpleGraphInclusive = aesExtremalGraph r m := by
  rw [aesExtremalDigraph_def]; exact (aesExtremalGraph r m).toSimpleGraphInclusive_toDigraph

theorem card_aesExtremal_eq (r m : ℕ) (hr : 3 ≤ r) :
    Fintype.card ((Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))) = (3 * r - 4) * m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.add_sub_cancel]
  rw [show 3 * (k + 3) - 4 = 3 * k + 5 by omega]; ring

theorem aesExtremalDigraph_isFree_transitiveTournament {r m : ℕ} (hr : 3 ≤ r) :
    (transitiveTournament r).IsFree (aesExtremalDigraph r m) := by
  classical
  rintro ⟨f⟩
  let L := Fin 5 × Fin m; let R := Fin (r - 3) × Fin (3 * m); let img := Finset.univ.image f
  let sL : Finset L := img.preimage Sum.inl Sum.inl_injective.injOn
  let sR : Finset R := img.preimage Sum.inr Sum.inr_injective.injOn
  have hL : sL.image (@Sum.inl L R) = img.filter (fun x ↦ Sum.isLeft x = true) := by
    ext x; cases x <;> simp [sL]
  have hR : sR.image (@Sum.inr L R) = img.filter (fun x ↦ ¬ Sum.isLeft x = true) := by
    ext x; cases x <;> simp [sR]
  have hcard : sL.card + sR.card = r := by
    rw [← card_image_of_injective sL (@Sum.inl_injective L R),
      ← card_image_of_injective sR (@Sum.inr_injective L R), hL, hR,
      card_filter_add_card_filter_not, card_image_of_injective _ f.injective,
      card_univ, Fintype.card_fin]
  have hadj : ∀ {x y : L ⊕ R}, x ∈ img → y ∈ img → x ≠ y → (aesExtremalGraph r m).Adj x y := by
    rintro _ _ hx hy hne
    rcases mem_image.mp hx with ⟨i, _, rfl⟩; rcases mem_image.mp hy with ⟨j, _, rfl⟩
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg f h)) with h | h
    · exact (aesExtremalDigraph_adj r m _ _).mp
        (f.map_adj ((transitiveTournament_adj r i j).mpr h))
    · exact ((aesExtremalDigraph_adj r m _ _).mp
        (f.map_adj ((transitiveTournament_adj r j i).mpr h))).symm
  have hsR_le : sR.card ≤ r - 3 := by
    have hinj : Set.InjOn Prod.fst (sR : Set R) := fun _ h₁ _ h₂ hf ↦ by_contra fun hne ↦
      ((aesExtremalGraph_adj_inr_inr r m _ _).mp (hadj (mem_preimage.mp h₁)
        (mem_preimage.mp h₂) (fun h ↦ hne (Sum.inr.inj h)))) hf
    rw [← card_image_of_injOn hinj]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hsL_le : sL.card ≤ 2 := by_contra fun hgt ↦ by
    have hinj : Set.InjOn Prod.fst (sL : Set L) := fun _ h₁ _ h₂ hf ↦ by_contra fun hne ↦
      (SimpleGraph.cycleGraph 5).ne_of_adj ((aesExtremalGraph_adj_inl_inl r m _ _).mp
        (hadj (mem_preimage.mp h₁) (mem_preimage.mp h₂) (fun h ↦ hne (Sum.inl.inj h)))) hf
    obtain ⟨t, hsub, htc⟩ := exists_subset_card_eq
      (by rw [card_image_of_injOn hinj]; omega : 3 ≤ (sL.image Prod.fst).card)
    refine (SimpleGraph.cliqueFree_three_iff_five_le_eoddGirth.mpr
      (by rw [SimpleGraph.eoddGirth_cycleGraph_five])) t ⟨fun a ha b hb hab ↦ ?_, htc⟩
    rcases mem_image.mp (hsub ha) with ⟨_, hu₁, rfl⟩
    rcases mem_image.mp (hsub hb) with ⟨_, hu₂, rfl⟩
    exact (aesExtremalGraph_adj_inl_inl r m _ _).mp (hadj (mem_preimage.mp hu₁)
      (mem_preimage.mp hu₂) (fun h ↦ hab (congrArg Prod.fst (Sum.inl.inj h))))
  omega

theorem aesExtremalGraph_colorable {r m : ℕ} (hr : 3 ≤ r) :
    (aesExtremalGraph r m).Colorable r := by
  let c5 : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]
  have hc5 : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j → c5 i ≠ c5 j := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | decide
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ match x with
      | .inl u => ⟨(c5 u.1).1, by have := (c5 u.1).isLt; omega⟩
      | .inr w => ⟨3 + w.1.1, by have := w.1.isLt; omega⟩) fun {x y} hadj heq ↦ ?_⟩
  rcases x with u | w <;> rcases y with u' | w' <;>
    have hv := congrArg Fin.val heq <;> dsimp only at hv
  · exact hc5 _ _ ((aesExtremalGraph_adj_inl_inl _ _ _ _).mp hadj) (Fin.ext hv)
  · have := (c5 u.1).isLt; omega
  · have := (c5 u'.1).isLt; omega
  · exact (aesExtremalGraph_adj_inr_inr _ _ _ _).mp hadj (Fin.ext (by omega))

theorem aesExtremalDigraph_not_colorable {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    ¬ (aesExtremalDigraph r m).toSimpleGraphInclusive.Colorable (r - 1) := by
  classical
  rw [aesExtremalDigraph_toSimpleGraphInclusive]; rintro ⟨C⟩
  let a₀ : Fin m := ⟨0, by omega⟩; let b₀ : Fin (3 * m) := ⟨0, by omega⟩
  let fR : Fin (r - 3) → Fin (r - 1) := fun k ↦ C (.inr (k, b₀))
  have hfR : Injective fR := fun _ _ heq ↦ by_contra fun hne ↦
    C.valid ((aesExtremalGraph_adj_inr_inr r m _ _).mpr hne) heq
  let S : Finset (Fin (r - 1)) := Finset.univ.image fR
  obtain ⟨c₁, c₂, hc12, hTeq⟩ := card_eq_two.mp (by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin,
      card_image_of_injective _ hfR, card_univ, Fintype.card_fin]; omega :
      (Finset.univ \ S).card = 2)
  let g : Fin 5 → Fin (r - 1) := fun i ↦ C (.inl (i, a₀))
  have hg_mem : ∀ i : Fin 5, g i = c₁ ∨ g i = c₂ := fun i ↦ by
    have hTm : g i ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ _, fun hm ↦ by
      rcases mem_image.mp hm with ⟨k, _, hk⟩
      exact C.valid (aesExtremalGraph_adj_inl_inr r m (i, a₀) (k, b₀)) hk.symm⟩
    rw [hTeq] at hTm; simpa [mem_insert, mem_singleton] using hTm
  have hg_adj : ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j → g i ≠ g j :=
    fun i j hij ↦ C.valid ((aesExtremalGraph_adj_inl_inl r m (i, a₀) (j, a₀)).mpr hij)
  have := hg_adj 0 1 (by decide); have := hg_adj 1 2 (by decide)
  have := hg_adj 2 3 (by decide); have := hg_adj 3 4 (by decide); have := hg_adj 4 0 (by decide)
  rcases hg_mem 0 with _ | _ <;> rcases hg_mem 1 with _ | _ <;>
    rcases hg_mem 2 with _ | _ <;> rcases hg_mem 3 with _ | _ <;>
    rcases hg_mem 4 with _ | _ <;> simp_all

theorem aesExtremalDigraph_chromaticNumber {r m : ℕ} (hr : 3 ≤ r) (hm : 1 ≤ m) :
    (aesExtremalDigraph r m).toSimpleGraphInclusive.chromaticNumber = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [aesExtremalDigraph_toSimpleGraphInclusive, show k + 3 = (k + 2) + 1 by omega]
  exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨aesExtremalGraph_colorable hr, by
      simpa [aesExtremalDigraph_toSimpleGraphInclusive] using
        aesExtremalDigraph_not_colorable hr hm⟩

theorem aesExtremalDigraph_outDegree {r m : ℕ} (hr : 3 ≤ r)
    (x : (Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))) :
    (aesExtremalDigraph r m).outDegree x = (3 * r - 7) * m := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hsplit : ∀ P : (Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m)) → Prop, ∀ [DecidablePred P],
      (Finset.univ.filter P).card = (Finset.univ.filter (fun u ↦ P (.inl u))).card +
        (Finset.univ.filter (fun w ↦ P (.inr w))).card := fun P _ ↦ by
    simp_rw [card_filter]; exact Fintype.sum_sum_type _
  cases x with
  | inl u =>
    rw [hsplit]; simp_rw [aesExtremalDigraph_adj, aesExtremalGraph_adj_inl_inl,
      aesExtremalGraph_adj_inl_inr]
    have hL : (Finset.univ.filter (fun u' : Fin 5 × Fin m ↦
        (SimpleGraph.cycleGraph 5).Adj u.1 u'.1)).card = 2 * m := by
      rw [show Finset.univ.filter (fun u' : Fin 5 × Fin m ↦
          (SimpleGraph.cycleGraph 5).Adj u.1 u'.1) =
          (SimpleGraph.cycleGraph 5).neighborFinset u.1 ×ˢ Finset.univ from by
          ext ⟨j, b⟩; simp [SimpleGraph.mem_neighborFinset],
        card_product, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.cycleGraph_degree_three_le (n := 2), card_univ, Fintype.card_fin]
    rw [hL, show (Finset.univ.filter (fun _ : Fin (r - 3) × Fin (3 * m) ↦ True)).card =
      (r - 3) * (3 * m) by simp]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    rw [show 3 * (k + 3) - 7 = 3 * k + 2 by omega]; simp only [Nat.add_sub_cancel]; ring
  | inr w =>
    rw [hsplit]; simp_rw [aesExtremalDigraph_adj, aesExtremalGraph_adj_inr_inl,
      aesExtremalGraph_adj_inr_inr]
    have hr4 : 4 ≤ r := by have := w.1.isLt; omega
    have hR : (Finset.univ.filter (fun w' : Fin (r - 3) × Fin (3 * m) ↦ w.1 ≠ w'.1)).card =
        (r - 4) * (3 * m) := by
      rw [show Finset.univ.filter (fun w' : Fin (r - 3) × Fin (3 * m) ↦ w.1 ≠ w'.1) =
          (Finset.univ.erase w.1) ×ˢ Finset.univ from by ext ⟨k, c⟩; simp [ne_comm],
        card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        card_univ, Fintype.card_fin, show r - 3 - 1 = r - 4 by omega]
    rw [show (Finset.univ.filter (fun _ : Fin 5 × Fin m ↦ True)).card = 5 * m by simp, hR]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr4
    rw [show 3 * (k + 4) - 7 = 3 * k + 5 by omega]; simp only [Nat.add_sub_cancel]; ring

theorem aesExtremalDigraph_minOutDegree {r m : ℕ} (hr : 3 ≤ r) :
    (aesExtremalDigraph r m).minOutDegree = (3 * r - 7) * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Digraph.minOutDegree_def, Set.range_eq_empty_iff.mpr
      (by simp [isEmpty_sum, isEmpty_prod] : IsEmpty _), Nat.sInf_empty, mul_zero]
  · have : Nonempty ((Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))) := ⟨.inl (0, ⟨0, hm⟩)⟩
    exact le_antisymm (((aesExtremalDigraph r m).minOutDegree_le (.inl (0, ⟨0, hm⟩))).trans_eq
      (aesExtremalDigraph_outDegree hr _))
      (Digraph.le_minOutDegree_iff.mpr fun x ↦ (aesExtremalDigraph_outDegree hr x).ge)

private lemma directed_profile_lower_bound {r : ℕ} (hr : 3 ≤ r) {d : ℝ}
    (hd : IsDirChromaticAdmissible (transitiveTournament r) (r - 1) d) :
    (3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) ≤ d := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨N₀, hN₀⟩ := isDirChromaticAdmissible_iff.mp hd
  let m := max 1 N₀; let V := (Fin 5 × Fin m) ⊕ (Fin (r - 3) × Fin (3 * m))
  let e := Fintype.equivFin V; let D' := (aesExtremalDigraph r m).mapEquiv e
  let φ := (aesExtremalDigraph r m).isoMapEquiv e
  have hcard_ge : N₀ ≤ Fintype.card V := (le_max_right 1 N₀).trans
    ((Nat.le_mul_of_pos_left m (by omega : 1 ≤ 3 * r - 4)).trans_eq
      (card_aesExtremal_eq r m hr).symm)
  have hneF : Nonempty (Fin (Fintype.card V)) := ⟨e (.inl (0, ⟨0, by omega⟩))⟩
  have hmin : (aesExtremalDigraph r m).minOutDegree ≤ D'.minOutDegree :=
    Digraph.le_minOutDegree_iff.mpr fun i ↦ by
      have hde := φ.outDegree_eq (e.symm i)
      rw [show φ (e.symm i) = i from e.apply_symm_apply i] at hde
      exact hde ▸ (aesExtremalDigraph r m).minOutDegree_le _
  have hdeg : d * (Fintype.card V : ℝ) ≤ (D'.minOutDegree : ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr hmin)
    rw [card_aesExtremal_eq r m hr, aesExtremalDigraph_minOutDegree hr]
    have h3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h3r4 : (0 : ℝ) < 3 * (r : ℝ) - 4 := by linarith
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ 3 * r),
      Nat.cast_sub (by omega : 7 ≤ 3 * r)]; push_cast
    calc d * ((3 * (r : ℝ) - 4) * (m : ℝ))
        ≤ ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * ((3 * (r : ℝ) - 4) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt)
            (mul_nonneg (le_of_lt h3r4) (Nat.cast_nonneg m))
      _ = (3 * (r : ℝ) - 7) * (m : ℝ) := by rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt h3r4)]
  have hcol := hN₀ (Fintype.card V) D' hcard_ge
    (φ.isLoopless_iff.mp (aesExtremalDigraph_isLoopless r m))
    (fun h ↦ aesExtremalDigraph_isFree_transitiveTournament hr (φ.containsCopy_iff_right.mpr h))
    hdeg
  have hGiso : (aesExtremalDigraph r m).toSimpleGraphInclusive ≃g D'.toSimpleGraphInclusive :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} ↦ by
        simp [D', Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] }
  exact aesExtremalDigraph_not_colorable hr (le_max_left 1 N₀)
    ((SimpleGraph.colorable_congr hGiso).mpr hcol)

/-- Theorem `thm:1.1` (exact unguarded profile): `δ⁺_χ(T_r, r - 1) = (3r - 7) / (3r - 4)`
for all `r ≥ 3`. -/
theorem chromaticProfileExact_transitiveTournament {r : ℕ} (hr : 3 ≤ r) :
    chromaticProfileExact (transitiveTournament r) (r - 1) =
      (3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) := by
  have h3r : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h3r4 : (0 : ℝ) < 3 * (r : ℝ) - 4 := by linarith
  apply le_antisymm
  · by_contra hgt; rw [not_le] at hgt
    let d := ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) +
      chromaticProfileExact (transitiveTournament r) (r - 1)) / 2
    have hd_gt : (3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) < d := by dsimp [d]; linarith
    have hd_adm : IsDirChromaticAdmissibleExact (transitiveTournament r) (r - 1) d := by
      rw [isDirChromaticAdmissibleExact_def]; intro n D hloop hfree hdeg
      rcases n with _ | m
      · exact SimpleGraph.Colorable.of_isEmpty (r - 1)
      · have hn_pos : (0 : ℝ) < (Fintype.card (Fin (m + 1)) : ℝ) := by
          rw [Fintype.card_fin]; positivity
        exact colorable_of_isFree_transitiveTournament hr hloop hfree
          (lt_of_lt_of_le (mul_lt_mul_of_pos_right hd_gt hn_pos) (by rwa [Fintype.card_fin]))
    have hle_sInf : chromaticProfileExact (transitiveTournament r) (r - 1) ≤ d := by
      rw [chromaticProfileExact_def]
      exact csInf_le ⟨0, fun _ h ↦ h.1⟩
        ⟨le_of_lt (lt_of_le_of_lt (div_nonneg (by linarith) (le_of_lt h3r4)) hd_gt), hd_adm⟩
    dsimp [d] at hle_sInf; linarith
  · rw [chromaticProfileExact_def]
    exact le_csInf ⟨1, zero_le_one, isDirChromaticAdmissibleExact_one _ _⟩
      fun d ⟨_, hd⟩ ↦ directed_profile_lower_bound hr hd.isDirChromaticAdmissible

/-- Theorem `thm:1.1` (asymptotic profile): `δ⁺_χ(T_r, r - 1) = (3r - 7) / (3r - 4)`
for all `r ≥ 3`. -/
theorem chromaticProfile_transitiveTournament {r : ℕ} (hr : 3 ≤ r) :
    chromaticProfile (transitiveTournament r) (r - 1) =
      (3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4) := by
  refine le_antisymm ((chromaticProfile_le_chromaticProfileExact _ _).trans_eq
    (chromaticProfileExact_transitiveTournament hr)) ?_
  rw [chromaticProfile_def]
  exact le_csInf (nonempty_chromaticProfileSet _ _) fun _ ⟨_, hd⟩ ↦
    directed_profile_lower_bound hr hd

end ExtremalAndProfile

/-! ### Joint Non-Vacuity Witnesses -/

section NonVacuity

private lemma top_fin_minOutDegree (k : ℕ) (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin k)).toDigraph).minOutDegree = k - 1 := by
  classical
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have hout : ∀ v : Fin k, ((⊤ : SimpleGraph (Fin k)).toDigraph).outDegree v = k - 1 := fun v ↦ by
    rw [Digraph.outDegree_eq_card_filter, show Finset.univ.filter (fun w : Fin k ↦
      ((⊤ : SimpleGraph (Fin k)).toDigraph).Adj v w) = Finset.univ.erase v from by
        ext w; simp [SimpleGraph.toDigraph_adj, ne_comm],
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  exact le_antisymm ((((⊤ : SimpleGraph (Fin k)).toDigraph).minOutDegree_le ⟨0, hk⟩).trans_eq
    (hout _)) (Digraph.le_minOutDegree_iff.mpr fun v ↦ (hout v).ge)

/-- Joint non-vacuity of `thm:directed-AES` (`colorable_of_isFree_transitiveTournament`) on
`\overleftrightarrow{K_{r-1}}` for every `3 ≤ r`. -/
theorem directed_aes_nonvacuous {r : ℕ} (hr : 3 ≤ r) :
    ∃ D : Digraph (Fin (r - 1)), D.IsLoopless ∧ (transitiveTournament r).IsFree D ∧
      ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card (Fin (r - 1)) : ℝ) <
        (D.minOutDegree : ℝ) ∧ D.toSimpleGraphInclusive.Colorable (r - 1) := by
  let D := (⊤ : SimpleGraph (Fin (r - 1))).toDigraph
  refine ⟨D, (⊤ : SimpleGraph (Fin (r - 1))).isLoopless_toDigraph,
    fun ⟨f⟩ ↦ by have hle := f.card_le; simp only [Fintype.card_fin] at hle; omega, ?_,
    (SimpleGraph.colorable_of_fintype D.toSimpleGraphInclusive).mono (by simp)⟩
  rw [Fintype.card_fin, top_fin_minOutDegree (r - 1) (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h3r4 : (0 : ℝ) < 3 * ((k + 3 : ℕ) : ℝ) - 4 := by push_cast; linarith
  rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
    div_mul_eq_mul_div, div_lt_iff₀ h3r4]; push_cast; nlinarith

/-- Joint non-vacuity of `lmm:multipartite` on `\overleftrightarrow{K_r}` for every `3 ≤ r`. -/
theorem multipartite_nonvacuous {r : ℕ} (hr : 3 ≤ r) :
    ∃ D : Digraph (Fin r), D.IsLoopless ∧ D.toSimpleGraphInclusive.IsCompleteMultipartite ∧
      ¬ D.toSimpleGraphInclusive.Colorable (r - 1) ∧
      ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card (Fin r) : ℝ) <
        (D.minOutDegree : ℝ) ∧ (transitiveTournament r).ContainsCopy D := by
  let D := (⊤ : SimpleGraph (Fin r)).toDigraph
  have hloop := (⊤ : SimpleGraph (Fin r)).isLoopless_toDigraph
  have hcmp : D.toSimpleGraphInclusive.IsCompleteMultipartite :=
    (⊤ : SimpleGraph (Fin r)).toSimpleGraphInclusive_toDigraph ▸
      SimpleGraph.IsCompleteMultipartite.top
  have hncol : ¬ D.toSimpleGraphInclusive.Colorable (r - 1) := fun hcol ↦ by
    have hle := hcol.chromaticNumber_le
    rw [SimpleGraph.toSimpleGraphInclusive_toDigraph, SimpleGraph.chromaticNumber_top,
      Fintype.card_fin, Nat.cast_le] at hle; omega
  have hdeg : ((3 * (r : ℝ) - 7) / (3 * (r : ℝ) - 4)) * (Fintype.card (Fin r) : ℝ) <
      (D.minOutDegree : ℝ) := by
    rw [Fintype.card_fin, top_fin_minOutDegree r (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have h3r4 : (0 : ℝ) < 3 * ((k + 3 : ℕ) : ℝ) - 4 := by push_cast; linarith
    rw [show k + 3 - 1 = k + 2 by omega, div_mul_eq_mul_div, div_lt_iff₀ h3r4]
    push_cast; nlinarith
  exact ⟨D, hloop, hcmp, hncol, hdeg,
    containsCopy_transitiveTournament_of_isCompleteMultipartite hr hloop hcmp hncol hdeg⟩

/-- Joint non-vacuity of `lmm:T_r` on `\overleftrightarrow{K_r[r]}` for every `2 ≤ r`. -/
theorem turan_lemma_nonvacuous {r : ℕ} (hr : 2 ≤ r) :
    ∃ D : Digraph (Fin r × Fin r), D.IsLoopless ∧
      (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (Fintype.card (Fin r × Fin r) : ℝ) + 1 ≤
        (D.minOutDegree : ℝ) ∧ (transitiveTournament r).ContainsCopy D := by
  classical
  let D := (SimpleGraph.completeEquipartiteGraph r r).toDigraph
  have hloop := (SimpleGraph.completeEquipartiteGraph r r).isLoopless_toDigraph
  have hne : Nonempty (Fin r × Fin r) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hmin : D.minOutDegree = (r - 1) * r := by
    have hout : ∀ v : Fin r × Fin r, D.outDegree v = (r - 1) * r := fun v ↦ by
      rw [Digraph.outDegree_eq_card_filter, show Finset.univ.filter (fun w : Fin r × Fin r ↦
        D.Adj v w) = (Finset.univ.erase v.1) ×ˢ Finset.univ from by
          ext w; simp [D, SimpleGraph.toDigraph_adj, ne_comm],
        card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact le_antisymm ((D.minOutDegree_le (⟨0, by omega⟩, ⟨0, by omega⟩)).trans_eq (hout _))
      (Digraph.le_minOutDegree_iff.mpr fun v ↦ (hout v).ge)
  have hdeg : (((r : ℝ) - 2) / ((r : ℝ) - 1)) * (Fintype.card (Fin r × Fin r) : ℝ) + 1 ≤
      (D.minOutDegree : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, hmin]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have hr1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [show k + 2 - 1 = k + 1 by omega, div_mul_eq_mul_div, div_add_one (ne_of_gt hr1),
      div_le_iff₀ hr1]; push_cast; nlinarith
  exact ⟨D, hloop, hdeg, containsCopy_transitiveTournament_of_minOutDegree_le hr hloop hdeg⟩

end NonVacuity

end Papers.arxiv_2509_07760
