module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02136.Defs
public import Papers.arxiv_2501_02136.LowerBound
public import Papers.arxiv_2501_02136.UnboundedMedium
public import Papers.arxiv_2501_02136.UnboundedAlgorithms
public import Papers.arxiv_2501_02136.TreeChernoff
public import Papers.arxiv_2501_02136.BoundedAlgorithms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete intended-domain graphs and joint non-vacuity witnesses

This module constructs concrete non-degenerate forests on `Fin n` — the star graph
`starGraphInput n` (unbounded center degree `n - 1`) and the path graph `pathGraphInput n`
(bounded maximum degree `2`) — and exhibits unconditional joint non-vacuity witnesses instantiating
every main theorem of `arXiv:2501.02136` on intended-domain objects.

## Main definitions

* `Papers.arxiv_2501_02136.starSimpleGraph`, `Papers.arxiv_2501_02136.starGraphInput`:
  `n`-vertex star graph centered at vertex `0`.
* `Papers.arxiv_2501_02136.pathSimpleGraph`, `Papers.arxiv_2501_02136.pathGraphInput`:
  `n`-vertex path graph `0 - 1 - ... - (n - 1)`.

## Main results

* `Papers.arxiv_2501_02136.starGraphInput_isAcyclic`,
  `Papers.arxiv_2501_02136.starGraphInput_deg_zero`: the star graph is a forest with center
  degree `n - 1`.
* `Papers.arxiv_2501_02136.pathGraphInput_isAcyclic`,
  `Papers.arxiv_2501_02136.pathGraphInput_deg_le_two`: the path graph is a forest of maximum
  degree at most `2` (and exactly `2` at interior vertices for `n ≥ 3`).
* `Papers.arxiv_2501_02136.witness_yao_and_algLargeR`,
  `Papers.arxiv_2501_02136.witness_lower_bound_joint`,
  `Papers.arxiv_2501_02136.witness_unbounded_upper_bounds_joint`,
  `Papers.arxiv_2501_02136.witness_bounded_and_tree_chernoff_joint`: joint non-vacuity witnesses
  for all headline theorems.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph

/-! ### Concrete star graph `starGraphInput` (unbounded degree `n - 1`) -/

/-- The star graph on `Fin n` centered at vertex `0`, with edges `{0, i}` for `i ≠ 0`. -/
def starSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (v.1 = 0 ∧ u.1 ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- `starSimpleGraph n` is acyclic (a tree for `n ≥ 1`). -/
theorem starSimpleGraph_isAcyclic (n : ℕ) : (starSimpleGraph n).IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | @cons _ v _ huv rest =>
      cases rest with
      | nil => simp at hlen
      | @cons _ w _ hvw rest2 =>
          cases rest2 with
          | nil => simp at hlen
          | @cons _ z _ hwz rest3 =>
              have hnd := hc.support_nodup
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
              rcases huv with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
              · have hw0 : w.1 = 0 := by rcases hvw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
                have hwu : w = u := Fin.ext (hw0.trans hu0.symm)
                have hu_mem : u ∈ rest3.support := Walk.end_mem_support rest3
                exact hnd.2.1 (hwu ▸ hu_mem)
              · have hw0 : w.1 ≠ 0 := by rcases hvw with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
                have hz0 : z.1 = 0 := by rcases hwz with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
                have hzv : z = v := Fin.ext (hz0.trans hv0.symm)
                exact hnd.1 (Or.inr (hzv ▸ Walk.start_mem_support rest3))

/-- Concrete `GraphInput n` for the `n`-vertex star centered at vertex `0`. -/
noncomputable def starGraphInput (n : ℕ) : GraphInput n :=
  GraphInput.ofSimpleGraph (starSimpleGraph n)

/-- `starGraphInput n` is acyclic. -/
theorem starGraphInput_isAcyclic (n : ℕ) : (starGraphInput n).graph.IsAcyclic := by
  rw [starGraphInput, GraphInput.ofSimpleGraph_graph]
  exact starSimpleGraph_isAcyclic n

/-- `starGraphInput n` has arboricity at most `1`. -/
theorem starGraphInput_arboricity_one (n : ℕ) : HasArboricityLe (starGraphInput n).graph 1 :=
  hasArboricityLe_one_iff.mpr (starGraphInput_isAcyclic n)

/-- In `starGraphInput n` (`n ≥ 1`), the center vertex `0` has degree `n - 1`. -/
theorem starGraphInput_deg_zero {n : ℕ} (hn : 1 ≤ n) :
    (starGraphInput n).deg ⟨0, hn⟩ = n - 1 := by
  classical
  rw [GraphInput.deg_eq_degree, starGraphInput, GraphInput.ofSimpleGraph_graph,
    SimpleGraph.degree]
  have heq : (starSimpleGraph n).neighborFinset ⟨0, hn⟩ = Finset.univ.erase ⟨0, hn⟩ := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, starSimpleGraph]
    constructor
    · rintro (⟨_, hv⟩ | ⟨hv, h0⟩)
      · exact fun h ↦ hv (congrArg Fin.val h)
      · exact absurd rfl h0
    · intro hv
      left
      exact ⟨trivial, fun h ↦ hv (Fin.ext h)⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-! ### Concrete path graph `pathGraphInput` (bounded degree `≤ 2`) -/

/-- The path graph on `Fin n` with edges `{i, i + 1}` for `i + 1 < n`. -/
def pathSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Helper lifting a walk in `pathSimpleGraph (n + 1)` avoiding vertex `n` down to
`pathSimpleGraph n`. -/
private def liftPathWalk {n : ℕ} :
    ∀ {a b : Fin (n + 1)} (w : (pathSimpleGraph (n + 1)).Walk a b)
      (hlt : ∀ x ∈ w.support, x.1 < n),
      (pathSimpleGraph n).Walk
        ⟨a.1, hlt a (Walk.start_mem_support w)⟩
        ⟨b.1, hlt b (Walk.end_mem_support w)⟩
  | _, _, .nil, _ => .nil
  | a, _, .cons (v := v) huv rest, hlt =>
      have ha : a.1 < n := hlt a (Walk.start_mem_support (.cons huv rest))
      have hv : v.1 < n := hlt v (by simp [Walk.support_cons, Walk.start_mem_support rest])
      have huv' : (pathSimpleGraph n).Adj ⟨a.1, ha⟩ ⟨v.1, hv⟩ := huv
      .cons huv' (liftPathWalk rest fun x hx ↦ hlt x (by simp [Walk.support_cons, hx]))

/-- Graph homomorphism embedding `pathSimpleGraph n` into `pathSimpleGraph (n + 1)`. -/
private def pathCastSuccHom (n : ℕ) : pathSimpleGraph n →g pathSimpleGraph (n + 1) where
  toFun := Fin.castSucc
  map_rel' h := h

/-- Mapping `liftPathWalk w hlt` back along `Fin.castSucc` recovers `w`. -/
private theorem liftPathWalk_map {n : ℕ} :
    ∀ {a b : Fin (n + 1)} (w : (pathSimpleGraph (n + 1)).Walk a b)
      (hlt : ∀ x ∈ w.support, x.1 < n),
      (liftPathWalk w hlt).map (pathCastSuccHom n) = w
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, hlt => by
      simp only [liftPathWalk]
      exact congrArg (Walk.cons _) (liftPathWalk_map rest _)

/-- The support of `liftPathWalk w hlt` maps back to `w.support` under `Fin.castSucc`. -/
private theorem liftPathWalk_support_map {n : ℕ} :
    ∀ {a b : Fin (n + 1)} (w : (pathSimpleGraph (n + 1)).Walk a b)
      (hlt : ∀ x ∈ w.support, x.1 < n),
      (liftPathWalk w hlt).support.map Fin.castSucc = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ rest, hlt => by
      simp only [liftPathWalk, Walk.support_cons]
      exact congrArg₂ List.cons rfl (liftPathWalk_support_map rest _)

/-- `pathSimpleGraph n` is acyclic (a path tree for `n ≥ 1`). -/
theorem pathSimpleGraph_isAcyclic : ∀ n : ℕ, (pathSimpleGraph n).IsAcyclic
  | 0 => fun u _ _ ↦ Fin.elim0 u
  | n + 1 => by
      intro u c hc
      have hnot_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ∉ c.support := by
        intro hmem
        let c' := c.rotate ⟨n, Nat.lt_succ_self n⟩ hmem
        have hc' : c'.IsCycle := (Walk.isCycle_rotate hmem).mpr hc
        have hlen : 3 ≤ c'.length := hc'.three_le_length
        cases hceq : c' with
        | nil => simp [hceq] at hlen
        | @cons _ v _ h1 rest =>
            have hrest_len : 2 ≤ rest.length := by
              rw [hceq, Walk.length_cons] at hlen
              omega
            have hnd : rest.reverse.support.Nodup := by
              have h1nd : rest.support.Nodup := by
                have := hc'.support_nodup
                rw [hceq, Walk.support_cons, List.tail_cons] at this
                exact this
              rw [Walk.support_reverse]
              exact List.nodup_reverse.mpr h1nd
            have hrev_len : 2 ≤ rest.reverse.length := by
              rw [Walk.length_reverse]; exact hrest_len
            cases hrev : rest.reverse with
            | nil => simp [hrev] at hrev_len
            | @cons _ w _ hlast rest' =>
                cases hrest' : rest' with
                | nil =>
                    rw [hrev, Walk.length_cons, hrest', Walk.length_nil] at hrev_len
                    omega
                | @cons _ z _ h2 rest'' =>
                    rw [hrev, hrest', Walk.support_cons, Walk.support_cons,
                      List.nodup_cons, List.nodup_cons] at hnd
                    have hv : v.1 + 1 = n := by
                      have hvlt := v.2
                      rcases h1 with h | h <;> (dsimp at h; omega)
                    have hw : w.1 + 1 = n := by
                      have hwlt := w.2
                      rcases hlast with h | h <;> (dsimp at h; omega)
                    have hwv : w = v := Fin.ext (by omega)
                    have hv_mem : v ∈ rest''.support := Walk.end_mem_support rest''
                    exact hnd.2.1 (hwv ▸ hv_mem)
      have hlt : ∀ x ∈ c.support, x.1 < n := by
        intro x hx
        have hne : x ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h ↦ hnot_last (h ▸ hx)
        have hval : x.1 ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      let c₀ := liftPathWalk c hlt
      have hsupp : c₀.support.map Fin.castSucc = c.support := liftPathWalk_support_map c hlt
      have hc₀_len : 3 ≤ c₀.length := by
        have h1 := congrArg List.length hsupp
        simp only [List.length_map, Walk.length_support] at h1
        have h2 : 3 ≤ c.length := hc.three_le_length
        omega
      have hc₀_nd : c₀.support.tail.Nodup := by
        have htail : c₀.support.tail.map Fin.castSucc = c.support.tail := by
          rw [List.map_tail, hsupp]
        exact List.Nodup.of_map Fin.castSucc (htail ▸ hc.support_nodup)
      have hc₀_ne : c₀ ≠ .nil := by
        intro hnil
        rw [hnil, Walk.length_nil] at hc₀_len
        omega
      have hc₀_trail : c₀.IsTrail := by
        rw [Walk.isTrail_def]
        have hmap_edges : c₀.edges.map (Sym2.map Fin.castSucc) = c.edges := by
          have h1 := congrArg Walk.edges (liftPathWalk_map c hlt)
          rwa [Walk.edges_map] at h1
        exact List.Nodup.of_map (Sym2.map Fin.castSucc) (hmap_edges ▸ hc.edges_nodup)
      have hc₀_cyc : c₀.IsCycle := ⟨⟨hc₀_trail, hc₀_ne⟩, hc₀_nd⟩
      exact pathSimpleGraph_isAcyclic n c₀ hc₀_cyc

/-- Concrete `GraphInput n` for the `n`-vertex path `0 - 1 - ... - (n - 1)`. -/
noncomputable def pathGraphInput (n : ℕ) : GraphInput n :=
  GraphInput.ofSimpleGraph (pathSimpleGraph n)

/-- `pathGraphInput n` is acyclic. -/
theorem pathGraphInput_isAcyclic (n : ℕ) : (pathGraphInput n).graph.IsAcyclic := by
  rw [pathGraphInput, GraphInput.ofSimpleGraph_graph]
  exact pathSimpleGraph_isAcyclic n

/-- Every vertex of `pathGraphInput n` has degree at most `2`. -/
theorem pathGraphInput_deg_le_two (n : ℕ) (v : Fin n) : (pathGraphInput n).deg v ≤ 2 := by
  classical
  rw [GraphInput.deg_eq_degree, pathGraphInput, GraphInput.ofSimpleGraph_graph, SimpleGraph.degree]
  let S : Finset (Fin n) :=
    (if h : v.1 + 1 < n then {⟨v.1 + 1, h⟩} else ∅) ∪
    (if h : 0 < v.1 then {⟨v.1 - 1, by omega⟩} else ∅)
  have hsub : (pathSimpleGraph n).neighborFinset v ⊆ S := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [S, Finset.mem_union]
    rcases hw with h1 | h2
    · left
      have hlt : v.1 + 1 < n := h1 ▸ w.2
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext h1.symm
    · right
      have hpos : 0 < v.1 := by omega
      simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)
  have hcardS : S.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (if h : v.1 + 1 < n then ({⟨v.1 + 1, h⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if h : 0 < v.1 then ({⟨v.1 - 1, by omega⟩} : Finset (Fin n)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    omega
  exact (Finset.card_le_card hsub).trans hcardS

/-- In `pathGraphInput n` (`n ≥ 3`), interior vertex `1` has degree exactly `2`. -/
theorem pathGraphInput_deg_one {n : ℕ} (hn : 3 ≤ n) :
    (pathGraphInput n).deg ⟨1, by omega⟩ = 2 := by
  classical
  rw [GraphInput.deg_eq_degree, pathGraphInput, GraphInput.ofSimpleGraph_graph, SimpleGraph.degree]
  have heq : (pathSimpleGraph n).neighborFinset ⟨1, by omega⟩ =
      {⟨0, by omega⟩, ⟨2, by omega⟩} := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, pathSimpleGraph]
    constructor
    · rintro (h1 | h2)
      · right; exact Fin.ext (by dsimp at h1 ⊢; omega)
      · left; exact Fin.ext (by dsimp at h2 ⊢; omega)
    · rintro (rfl | rfl)
      · right; rfl
      · left; rfl
  rw [heq, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  simp at this

/-! ### Joint non-vacuity witnesses for all headline theorems -/

/-- Joint non-vacuity witness for `yao_minimax` and `prop_ub_1` (`algLargeR`) on the non-degenerate
`4`-vertex star `starGraphInput 4` (center degree `3`). -/
theorem witness_yao_and_algLargeR :
    ∃ D : DetLCA 4 (EdgeQuery 4) EdgeDir,
      D.UsesOnlyListAndDegree ∧
      (∀ G e, D.probeCount G e ≤ 2) ∧
      D.IsROrientationOn (starGraphInput 4) (Real.sqrt (2 * (1 : ℕ) * (4 : ℕ))) ∧
      (starGraphInput 4).deg ⟨0, by omega⟩ = 3 := by
  obtain ⟨A, huse, hpc, hori⟩ := prop_ub_1 4 1
  obtain ⟨D, hDsupp, hDpc, _⟩ := yao_minimax (PMF.pure A)
    (Solves := fun D G ↦ D.IsROrientationOn G (Real.sqrt (2 * (1 : ℕ) * (4 : ℕ))))
    (f := 2) (p := 1)
    (fun D hD G q ↦ by
      have hEq : D = A := by simpa using hD
      rw [hEq]; exact hpc G q)
    (PMF.pure (starGraphInput 4))
    (fun G hG ↦ by
      have hGeq : G = starGraphInput 4 := by simpa using hG
      rw [hGeq, PMF.toOuterMeasure_pure_apply]
      have hmem : A.IsROrientationOn (starGraphInput 4) (Real.sqrt (2 * (1 : ℕ) * (4 : ℕ))) :=
        hori (starGraphInput 4) (starGraphInput_arboricity_one 4)
      simp only [Set.mem_ofPred_eq, hmem, ↓reduceIte, ENNReal.toReal_one, le_refl] )
  have hDEq : D = A := by simpa using hDsupp
  refine ⟨D, hDEq ▸ huse, hDpc, ?_, starGraphInput_deg_zero (n := 4) (by omega)⟩
  exact hDEq ▸ hori (starGraphInput 4) (starGraphInput_arboricity_one 4)

/-- Joint non-vacuity witness connecting `prop_ub_3`, `prop_lower_bound`, and
`thm_lower_bound_arb`: for `n = 10^8` and `r = 2`, there exists a valid randomized LCA `A`
satisfying all hypotheses of `prop_lower_bound` and `thm_lower_bound_arb`, proving the lower bound
applies non-vacuously to genuine forest-orienting LCAs. -/
theorem witness_lower_bound_joint :
    ∃ (n f : ℕ) (r : ℝ) (A : RandLCA n (EdgeQuery n) EdgeDir),
      2 ≤ n ∧ 0 < r ∧ r ≤ Real.sqrt n / 2000 ∧
      (∀ D ∈ A.support, ∀ G q, D.probeCount G q ≤ f) ∧
      (∀ G : GraphInput n, HasArboricityLe G.graph 1 →
        (9 / 10 : ℝ) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G r}).toReal) ∧
      Real.sqrt n / (864 * r) ≤ (f : ℝ) := by
  let n : ℕ := 100000000
  have hn : 2 ≤ n := by omega
  have hr_le : (2 : ℝ) ≤ Real.sqrt (n : ℝ) / 2000 := by
    have hsq : (n : ℝ) = (10000 : ℝ) ^ 2 := by norm_num [n]
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  let c : ℝ := 1
  obtain ⟨A, _, hpc, hsucc⟩ :=
    prop_ub_3 (n := n) (r := 2) (c := c) hn (by norm_num [c]) (by norm_num)
  let f : ℕ := Nat.floor (190 * (c + 3) * ((n : ℝ) / 2 * Real.log (n : ℝ)))
  have hprobes : ∀ D ∈ A.support, ∀ G q, D.probeCount G q ≤ f := fun D hD G q ↦
    Nat.le_floor (hpc D hD G q)
  have hsucc_arb : ∀ G : GraphInput n, HasArboricityLe G.graph 1 →
      (9 / 10 : ℝ) ≤ (A.toOuterMeasure {D | D.IsROrientationOn G 2}).toReal := by
    intro G hG
    have h1 := hsucc G (hasArboricityLe_one_iff.mp hG)
    have hinv : (n : ℝ) ^ (-c) ≤ (1 / 10 : ℝ) := by
      rw [show (-c : ℝ) = -(1 : ℝ) by rfl, Real.rpow_neg (by positivity), Real.rpow_one]
      norm_num [n]
    calc (9 / 10 : ℝ)
        ≤ 1 - (n : ℝ) ^ (-c) := by linarith
      _ ≤ (A.toOuterMeasure {D | D.IsROrientationOn G 2}).toReal := h1
  have hlb := (thm_lower_bound_arb hn (by norm_num : (0 : ℝ) < 2) A hprobes hsucc_arb).1 hr_le
  exact ⟨n, f, 2, A, hn, by norm_num, hr_le, hprobes, hsucc_arb, hlb⟩

/-- Joint non-vacuity witness for `prop_ub_2`, `prop_ub_3`, and `thm_upper_bound_arb` on the
non-degenerate `1000`-vertex star `starGraphInput 1000` (center degree `999`). -/
theorem witness_unbounded_upper_bounds_joint :
    (∃ A₁ : RandLCA 1000 (EdgeQuery 1000) EdgeDir,
      (∀ D ∈ A₁.support, D.UsesOnlyListAndDegree) ∧
      (∀ D ∈ A₁.support, ∀ G e,
        (D.probeCount G e : ℝ) ≤
          (16 + 1200 * ((1 : ℝ) + 2)) *
            (max ((1 : ℕ) * (1000 : ℕ) / (100 : ℝ) ^ 2) 1 * Real.log (1000 : ℝ))) ∧
      1 - (1000 : ℝ) ^ (-(1 : ℝ)) ≤
        (A₁.toOuterMeasure {D | D.IsROrientationOn (starGraphInput 1000) 100}).toReal) ∧
    (∃ A₂ : RandLCA 1000 (EdgeQuery 1000) EdgeDir,
      (∀ D ∈ A₂.support, D.UsesOnlyListAndDegree) ∧
      (∀ D ∈ A₂.support, ∀ G e,
        (D.probeCount G e : ℝ) ≤
          190 * ((1 : ℝ) + 3) * ((1000 : ℝ) / 10 * Real.log (1000 : ℝ))) ∧
      1 - (1000 : ℝ) ^ (-(1 : ℝ)) ≤
        (A₂.toOuterMeasure {D | D.IsROrientationOn (starGraphInput 1000) 10}).toReal) := by
  have hcomb₁ := thm_upper_bound_arb (n := 1000) (α := 1) (r := 100) (c := 1)
    (by omega) (by omega) (by norm_num)
  have h100 : 10 * (((1 : ℕ) : ℝ) ^ 2 * (1000 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (100 : ℝ) := by
    have h1000 : (((1 : ℕ) : ℝ) ^ 2 * (1000 : ℕ)) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h1000, ← Real.rpow_mul (by norm_num)]
    norm_num
  obtain ⟨A₁, huse₁, hpc₁, hsucc₁⟩ := hcomb₁.1 h100
  have hcomb₂ := thm_upper_bound_arb (n := 1000) (α := 1) (r := 10) (c := 1)
    (by omega) (by omega) (by norm_num)
  obtain ⟨A₂, huse₂, hpc₂, hsucc₂⟩ := hcomb₂.2 (by norm_num)
  exact ⟨⟨A₁, huse₁, hpc₁, hsucc₁ (starGraphInput 1000) (starGraphInput_arboricity_one 1000)⟩,
    ⟨A₂, huse₂, hpc₂, hsucc₂ (starGraphInput 1000) (starGraphInput_isAcyclic 1000)⟩⟩

/-- Joint non-vacuity witness for `prop_tree_chernoff`, `thm_ub_bdd`, `thm_color`, and
`thm_four_coloring`, instantiated simultaneously on the non-degenerate path forest
`pathGraphInput n` (`n ≥ 4`, interior degree `2 ≤ 4`) with `Δ = 4`, `r = 2`, `ε = 1 / 2`,
`p = 1 / 2`, `c = 2`. -/
theorem witness_bounded_and_tree_chernoff_joint :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ (n : ℕ) (hn4 : 4 ≤ n), N ≤ n →
      (pathGraphInput n).deg ⟨1, by omega⟩ = 2 ∧
      (1 - (n : ℝ) ^ (-(2 : ℝ)) ≤
        ((edgePercolationPMF n ⟨1 / 2, by constructor <;> norm_num⟩).toOuterMeasure
          {keep | ∀ v : Fin n,
            ((compVerts (percolatedGraph (pathGraphInput n).graph keep) v).card : ℝ) ≤
              (n : ℝ) ^ (1 + Real.log (1 / 2 : ℝ) / Real.log (4 : ℝ) + (1 / 2 : ℝ))}).toReal) ∧
      (∃ A₁ : RandLCA n (EdgeQuery n) EdgeDir,
        (∀ D ∈ A₁.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A₁.support, ∀ G e,
          (D.probeCount G e : ℝ) ≤
            (4 : ℝ) * (n : ℝ) ^ (1 - Real.log (2 : ℝ) / Real.log (4 : ℝ) + (1 / 2 : ℝ))) ∧
        1 - (n : ℝ) ^ (-(2 : ℝ)) ≤
          (A₁.toOuterMeasure {D | D.IsROrientationOn (pathGraphInput n) (2 : ℕ)}).toReal) ∧
      (∃ A₂ : RandLCA n (Fin n) (Fin 4),
        (∀ D ∈ A₂.support, D.UsesOnlyListAndDegree) ∧
        (∀ D ∈ A₂.support, ∀ G v,
          (D.probeCount G v : ℝ) ≤
            (n : ℝ) ^ (1 - Real.log (2 : ℝ) / Real.log (4 : ℝ) + (1 / 2 : ℝ))) ∧
        1 - (n : ℝ) ^ (-(2 : ℝ)) ≤
          (A₂.toOuterMeasure {D | D.IsProperColoringOn (pathGraphInput n)}).toReal) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]; ring
  have hp_low : ((4 : ℕ) : ℝ) ^ ((-1 : ℝ) + 1 / 2) ≤ (1 / 2 : ℝ) := by
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have h2_le_log : ((2 : ℕ) : ℝ) ≤ Real.log ((4 : ℕ) : ℝ) / Real.log (2 : ℝ) := by
    rw [Nat.cast_ofNat, Nat.cast_ofNat, hlog4]
    have : 2 * Real.log (2 : ℝ) / Real.log (2 : ℝ) = 2 := by field_simp
    linarith
  obtain ⟨N₁, hN₁⟩ := prop_tree_chernoff (ε := 1 / 2) (c := 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := thm_ub_bdd (ε := 1 / 2) (c := 2) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := thm_color (r := 2) (Δ := 4) (ε := 1 / 2) (c := 2)
    (le_refl 2) h2_le_log (by norm_num)
  refine ⟨max 4 (max N₁ (max N₂ N₃)), le_max_left _ _, fun n hn4 hn ↦ ?_⟩
  have h1n : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h2n : N₂ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have h3n : N₃ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hacyc : (pathGraphInput n).graph.IsAcyclic := pathGraphInput_isAcyclic n
  have hdeg : ∀ v, (pathGraphInput n).deg v ≤ 4 := fun v ↦
    (pathGraphInput_deg_le_two n v).trans (by omega)
  classical
  have hdeg' : ∀ v, (pathGraphInput n).graph.degree v ≤ 4 := fun v ↦ by
    rw [← (pathGraphInput n).deg_eq_degree]; exact hdeg v
  have hch := hN₁ n h1n 4 (by omega) (pathGraphInput n).graph hacyc hdeg'
    ⟨1 / 2, by constructor <;> norm_num⟩ hp_low
  obtain ⟨A₁, huse₁, hpc₁, hsucc₁⟩ := hN₂ n h2n 4 2 (by omega) (by omega) (by omega)
  obtain ⟨A₂, huse₂, hpc₂, hsucc₂⟩ := hN₃ n h3n
  refine ⟨pathGraphInput_deg_one (by omega), ?_, ?_, ?_⟩
  · simpa using hch
  · exact ⟨A₁, huse₁, by simpa using hpc₁, hsucc₁ (pathGraphInput n) hacyc hdeg⟩
  · exact ⟨A₂, huse₂, by simpa using hpc₂, hsucc₂ (pathGraphInput n) hacyc hdeg⟩

end Papers.arxiv_2501_02136
