module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Manas, "Sorting with constraints",
   arXiv:2509.02616, https://arxiv.org/abs/2509.02616. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2509_02616.Defs
public import Papers.arxiv_2509_02616.SelectPivot

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2–4.4: Algorithms `DirectEdges` and `CliqueSolve` (Lemma 4.4 & Section 2 Item 2)

Formalization of `DirectEdges`, `CliqueSolve`, their correctness proofs (Section 4.3), Lemma 4.4
(`lem:4:4`, `O(k log |S|)` probes for `DirectEdges`), and the overall `O(n ω(H) log n)` probe
complexity of `CliqueSolve` (Section 2 Item 2 and Section 4.4) from A. Manas, "Sorting with
constraints" (`arXiv:2509.02616`).

## Main definitions

- `Papers.arxiv_2509_02616.directEdges`: Algorithm `DirectEdges(u, S)` (`main.tex:325–356`).
- `Papers.arxiv_2509_02616.cliqueSolve`: Algorithm `CliqueSolve(G, k)` (`main.tex:365–378`).
- `Papers.arxiv_2509_02616.cliqueSolveByCliqueNum`: `CliqueSolve` instantiated at
  `k = ω(H) + 1` (`main.tex:216`).

## Main results

- `Papers.arxiv_2509_02616.directEdges_onlyValidProbes` and
  `Papers.arxiv_2509_02616.cliqueSolve_onlyValidProbes`: all probes lie in `G`.
- `Papers.arxiv_2509_02616.directEdges_correct` and
  `Papers.arxiv_2509_02616.cliqueSolve_correct`: exact recovery of any acyclic orientation `D`
  of `G` (without requiring a Hamiltonian path).
- `Papers.arxiv_2509_02616.lem_4_4_exact` and `Papers.arxiv_2509_02616.lem_4_4`: Lemma 4.4
  (`O(k log |S|)` probes for `DirectEdges`).
- `Papers.arxiv_2509_02616.cliqueSolve_queries_le` and
  `Papers.arxiv_2509_02616.cliqueSolveByCliqueNum_queries_le`: `O(n k log n)` and
  `O(n ω(H) log n)` probe bounds (`main.tex:80, 418`).
-/

public section

namespace Papers.arxiv_2509_02616

open Cslib Cslib.FreeM Cslib.Query

section DirectEdges

variable {V : Type}

/-- Oriented star edges from `u` to every vertex in `S` (directed `u → x`). -/
def outStarDigraph (u : V) (S : Finset V) : Digraph V where
  Adj a b := a = u ∧ b ∈ S

/-- Oriented star edges from every vertex in `S` to `u` (directed `x → u`). -/
def inStarDigraph (u : V) (S : Finset V) : Digraph V where
  Adj a b := a ∈ S ∧ b = u

/-- Base-case brute-force loop of `DirectEdges` (`main.tex:347–354`): probes `(u, x)` for every
`x` in `xs` and orients each edge accordingly. -/
def bruteForceDirectList (u : V) : List V → FreeM (LEQuery V) (Digraph V)
  | [] => pure ⊥
  | x :: xs => do
    let c ← LEQuery.ask u x
    let rest ← bruteForceDirectList u xs
    if c then
      pure (outStarDigraph u {x} ⊔ rest)
    else
      pure (inStarDigraph u {x} ⊔ rest)

private theorem bruteForceDirectList_onlyValidProbes {G : SimpleGraph V}
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) :
    ∀ xs : List V, (∀ x ∈ xs, G.Adj u x) →
      OnlyValidProbes G oracle (bruteForceDirectList u xs)
  | [], _ => onlyValidProbes_pure G oracle ⊥
  | x :: xs, hxs => by
    simp only [bruteForceDirectList]
    refine onlyValidProbes_bind (onlyValidProbes_ask oracle (hxs x List.mem_cons_self)) ?_
    refine onlyValidProbes_bind
      (bruteForceDirectList_onlyValidProbes oracle u xs
        (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))) ?_
    split_ifs <;> exact onlyValidProbes_pure G oracle _

private theorem bruteForceDirectList_queries (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) :
    ∀ xs : List V, (bruteForceDirectList u xs).countQueries oracle = xs.length
  | [] => FreeM.countQueries_pure oracle ⊥
  | x :: xs => by
    simp only [bruteForceDirectList, FreeM.countQueries_bind, List.length_cons]
    have hq : (LEQuery.ask u x).countQueries oracle = 1 := FreeM.countQueries_lift oracle _
    have hfin : ∀ (c : Bool) (rest : Digraph V),
        (if c then pure (outStarDigraph u {x} ⊔ rest)
          else pure (inStarDigraph u {x} ⊔ rest) : FreeM (LEQuery V) (Digraph V)).countQueries
          oracle = 0 := fun c _ ↦ by
      cases c <;> exact FreeM.countQueries_pure oracle _
    rw [hq, hfin, bruteForceDirectList_queries oracle u xs]
    omega

private theorem bruteForceDirectList_eval_adj {G : SimpleGraph V} {D : Digraph V}
    (hO : IsOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) (u : V) :
    ∀ xs : List V, (∀ x ∈ xs, G.Adj u x) →
      ∀ a b : V, ((bruteForceDirectList u xs).eval oracle).Adj a b ↔
        (a = u ∧ b ∈ xs ∧ D.Adj u b) ∨ (b = u ∧ a ∈ xs ∧ D.Adj a u)
  | [], _, a, b => by
    simp only [bruteForceDirectList, FreeM.eval_pure, Digraph.bot_adj, List.not_mem_nil,
      false_and, and_false, or_self]
  | x :: xs, hxs, a, b => by
    have hGx : G.Adj u x := hxs x List.mem_cons_self
    have hih := bruteForceDirectList_eval_adj hO hP u xs
      (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)) a b
    simp only [bruteForceDirectList, FreeM.eval_bind, LEQuery.eval_ask]
    by_cases hc : oracle (.le u x) = true
    · have hDux : D.Adj u x := (hP.eq_true_iff hGx).mp hc
      have hnot_xu : ¬ D.Adj x u := hO.asymm hDux
      simp only [hc, ↓reduceIte, FreeM.eval_pure, Digraph.sup_adj, outStarDigraph,
        Finset.mem_singleton, hih, List.mem_cons]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
        · exact Or.inl ⟨rfl, Or.inl rfl, hDux⟩
        · exact Or.inl ⟨rfl, Or.inr hb, hD⟩
        · exact Or.inr ⟨rfl, Or.inr ha, hD⟩
      · rintro (⟨rfl, rfl | hb, hD⟩ | ⟨rfl, rfl | ha, hD⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hb, hD⟩)
        · exact (hnot_xu hD).elim
        · exact Or.inr (Or.inr ⟨rfl, ha, hD⟩)
    · have hcf : oracle (.le u x) = false := Bool.eq_false_iff.mpr hc
      have hDxu : D.Adj x u := (hP.eq_false_iff hO hGx).mp hcf
      have hnot_ux : ¬ D.Adj u x := fun h ↦ hO.asymm h hDxu
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, Digraph.sup_adj,
        inStarDigraph, Finset.mem_singleton, hih, List.mem_cons]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
        · exact Or.inr ⟨rfl, Or.inl rfl, hDxu⟩
        · exact Or.inl ⟨rfl, Or.inr hb, hD⟩
        · exact Or.inr ⟨rfl, Or.inr ha, hD⟩
      · rintro (⟨rfl, rfl | hb, hD⟩ | ⟨rfl, rfl | ha, hD⟩)
        · exact (hnot_ux hD).elim
        · exact Or.inr (Or.inl ⟨rfl, hb, hD⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨rfl, ha, hD⟩)

private theorem card_sdiff_erase_lt [DecidableEq V] {S T : Finset V} {p : V} (hp : p ∈ S) :
    ((S.erase p) \ T).card < S.card :=
  Nat.lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) (Finset.card_erase_lt_of_mem hp)

/-- Guard condition for taking a `Pivot` iteration in `DirectEdges`: `|S| > 10k` and the known
induced digraph `K[S]` is a DAG with no empty `k`-vertex induced subdigraph. -/
def CanPivot (K : Digraph V) (k : ℕ) (S : Finset V) : Prop :=
  10 * k < S.card ∧ IsAcyclic (inducedDigraph K S) ∧ HasNoEmptyInduced (inducedDigraph K S) k

/-- Algorithm `DirectEdges(u, S)` (`main.tex:325–356`): given the known digraph `K` on `S`,
parameter `k`, vertex `u`, and neighbor subset `S`, repeatedly pivots via `Pivot(K[S])` while
`|S| > 10k` and probes remaining `≤ 10k` neighbors directly. -/
noncomputable def directEdges (K : Digraph V) (k : ℕ) (u : V) (S : Finset V) :
    FreeM (LEQuery V) (Digraph V) :=
  have := Classical.decEq V
  have := Classical.propDecidable (CanPivot K k S)
  if h : CanPivot K k S then
    have hcard : 10 * k < Fintype.card S := by rw [Fintype.card_coe]; exact h.1
    let res := pivot h.2.1 h.2.2 hcard
    let p : V := res.vertex.1
    let Splus : Finset V := res.upper.image Subtype.val
    let Sminus : Finset V := res.lower.image Subtype.val
    do
      let c ← LEQuery.ask u p
      if c then
        let rest ← directEdges K k u ((S.erase p) \ Splus)
        pure (outStarDigraph u (insert p Splus) ⊔ rest)
      else
        let rest ← directEdges K k u ((S.erase p) \ Sminus)
        pure (inStarDigraph u (insert p Sminus) ⊔ rest)
  else
    bruteForceDirectList u S.toList
termination_by S.card
decreasing_by
  all_goals exact card_sdiff_erase_lt res.vertex.2

/-- `DirectEdges(u, S)` queries only edges `(u, x)` with `x ∈ S`, hence only allowed edges of `G`
whenever `S ⊆ N_G(u)`. -/
theorem directEdges_onlyValidProbes {G : SimpleGraph V} (K : Digraph V) (k : ℕ)
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (S : Finset V)
    (hS : ∀ x ∈ S, G.Adj u x) :
    OnlyValidProbes G oracle (directEdges K k u S) := by
  classical
  unfold directEdges
  split_ifs with h
  · have hcard : 10 * k < Fintype.card S := by rw [Fintype.card_coe]; exact h.1
    set res := pivot h.2.1 h.2.2 hcard
    refine onlyValidProbes_bind (onlyValidProbes_ask oracle (hS res.vertex.1 res.vertex.2)) ?_
    rw [LEQuery.eval_ask]
    split_ifs
    · refine onlyValidProbes_bind ?_ (onlyValidProbes_pure G oracle _)
      refine directEdges_onlyValidProbes K k oracle u _ fun x hx ↦ ?_
      exact hS x (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1)
    · refine onlyValidProbes_bind ?_ (onlyValidProbes_pure G oracle _)
      refine directEdges_onlyValidProbes K k oracle u _ fun x hx ↦ ?_
      exact hS x (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1)
  · exact bruteForceDirectList_onlyValidProbes oracle u S.toList
      (fun x hx ↦ hS x (Finset.mem_toList.mp hx))
termination_by S.card
decreasing_by
  all_goals exact @card_sdiff_erase_lt V (Classical.decEq V) _ _ _ res.vertex.2

/-- **Correctness of `DirectEdges` (Section 4.3, `main.tex:397–399`)**: Assuming `S ⊆ N_G(u)` and
the known digraph `K` agrees with the true acyclic orientation `D` on `S`, `directEdges K k u S`
correctly orients every edge between `u` and `S` according to `D`. -/
theorem directEdges_correct {G : SimpleGraph V} {D K : Digraph V} (k : ℕ)
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) (u : V) (S : Finset V)
    (hS : ∀ x ∈ S, G.Adj u x)
    (hK : ∀ x ∈ S, ∀ y ∈ S, K.Adj x y ↔ D.Adj x y) :
    ∀ a b : V, ((directEdges K k u S).eval oracle).Adj a b ↔
      (a = u ∧ b ∈ S ∧ D.Adj u b) ∨ (b = u ∧ a ∈ S ∧ D.Adj a u) := by
  classical
  have hind : inducedDigraph K S = inducedDigraph D S := by
    ext x y
    rw [inducedDigraph_adj, inducedDigraph_adj]
    exact hK x.1 x.2 y.1 y.2
  unfold directEdges
  split_ifs with h
  · have hcard : 10 * k < Fintype.card S := by rw [Fintype.card_coe]; exact h.1
    set res := pivot h.2.1 h.2.2 hcard
    have hlem := lem_4_1 h.2.1 h.2.2 hcard
    set p : V := res.vertex.1
    set Splus : Finset V := res.upper.image Subtype.val
    set Sminus : Finset V := res.lower.image Subtype.val
    have hpS : p ∈ S := res.vertex.2
    have hGp : G.Adj u p := hS p hpS
    have hSplus_sub : Splus ⊆ S := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hSminus_sub : Sminus ⊆ S := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hSplus_path : ∀ x ∈ Splus, Relation.TransGen D.Adj p x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hKpath : Relation.TransGen (inducedDigraph K S).Adj res.vertex y := hlem.2.1 y hy
      rw [hind] at hKpath
      exact transGen_inducedDigraph_to_ambient hKpath
    have hSminus_path : ∀ x ∈ Sminus, Relation.TransGen D.Adj x p := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hKpath : Relation.TransGen (inducedDigraph K S).Adj y res.vertex := hlem.1 y hy
      rw [hind] at hKpath
      exact transGen_inducedDigraph_to_ambient hKpath
    intro a b
    rw [FreeM.eval_bind, LEQuery.eval_ask]
    by_cases hc : oracle (.le u p) = true
    · have hDup : D.Adj u p := (hP.eq_true_iff hGp).mp hc
      have hSplus_D : ∀ x ∈ insert p Splus, D.Adj u x := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · exact hDup
        · have hpath : Relation.TransGen D.Adj u x :=
            Relation.TransGen.head hDup (hSplus_path x hx')
          exact hOD.adj_of_transGen (hS x (hSplus_sub hx')) hpath
      set S' := (S.erase p) \ Splus
      have hS'_sub : S' ⊆ S := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
      have hih := directEdges_correct k hOD hP u S'
        (fun x hx ↦ hS x (hS'_sub hx))
        (fun x hx y hy ↦ hK x (hS'_sub hx) y (hS'_sub hy)) a b
      have hite : (if oracle (.le u p) = true then
            directEdges K k u S' >>= fun rest ↦ pure (outStarDigraph u (insert p Splus) ⊔ rest)
          else
            directEdges K k u ((S.erase p) \ Sminus) >>= fun rest ↦
              pure (inStarDigraph u (insert p Sminus) ⊔ rest)) =
          (directEdges K k u S' >>= fun rest ↦
            pure (outStarDigraph u (insert p Splus) ⊔ rest)) := by
        simp [hc]
      rw [hite]
      simp only [FreeM.eval_bind, FreeM.eval_pure, Digraph.sup_adj, outStarDigraph, hih]
      constructor
      · rintro (⟨rfl, hb⟩ | ⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
        · have hbS : b ∈ S := by
            rw [Finset.mem_insert] at hb
            exact hb.elim (fun h ↦ h ▸ hpS) (fun h ↦ hSplus_sub h)
          exact Or.inl ⟨rfl, hbS, hSplus_D b hb⟩
        · exact Or.inl ⟨rfl, hS'_sub hb, hD⟩
        · exact Or.inr ⟨rfl, hS'_sub ha, hD⟩
      · rintro (⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
        · by_cases hb_in : b ∈ insert p Splus
          · exact Or.inl ⟨rfl, hb_in⟩
          · rw [Finset.mem_insert, not_or] at hb_in
            have hb' : b ∈ S' :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hb_in.1, hb⟩, hb_in.2⟩
            exact Or.inr (Or.inl ⟨rfl, hb', hD⟩)
        · have ha_not : a ∉ insert p Splus := fun hmem ↦ hOD.asymm (hSplus_D a hmem) hD
          have ha' : a ∈ S' := by
            rw [Finset.mem_insert, not_or] at ha_not
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha_not.1, ha⟩, ha_not.2⟩
          exact Or.inr (Or.inr ⟨rfl, ha', hD⟩)
    · have hcf : oracle (.le u p) = false := Bool.eq_false_iff.mpr hc
      have hDpu : D.Adj p u := (hP.eq_false_iff hOD.toIsOrientation hGp).mp hcf
      have hSminus_D : ∀ x ∈ insert p Sminus, D.Adj x u := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx'
        · exact hDpu
        · have hpath : Relation.TransGen D.Adj x u :=
            Relation.TransGen.tail (hSminus_path x hx') hDpu
          exact hOD.adj_of_transGen (hS x (hSminus_sub hx')).symm hpath
      set S' := (S.erase p) \ Sminus
      have hS'_sub : S' ⊆ S := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
      have hih := directEdges_correct k hOD hP u S'
        (fun x hx ↦ hS x (hS'_sub hx))
        (fun x hx y hy ↦ hK x (hS'_sub hx) y (hS'_sub hy)) a b
      have hite : (if oracle (.le u p) = true then
            directEdges K k u ((S.erase p) \ Splus) >>= fun rest ↦
              pure (outStarDigraph u (insert p Splus) ⊔ rest)
          else
            directEdges K k u S' >>= fun rest ↦
              pure (inStarDigraph u (insert p Sminus) ⊔ rest)) =
          (directEdges K k u S' >>= fun rest ↦
            pure (inStarDigraph u (insert p Sminus) ⊔ rest)) := by
        simp [hc]
      rw [hite]
      simp only [FreeM.eval_bind, FreeM.eval_pure, Digraph.sup_adj, inStarDigraph, hih]
      constructor
      · rintro (⟨ha, rfl⟩ | ⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
        · have haS : a ∈ S := by
            rw [Finset.mem_insert] at ha
            exact ha.elim (fun h ↦ h ▸ hpS) (fun h ↦ hSminus_sub h)
          exact Or.inr ⟨rfl, haS, hSminus_D a ha⟩
        · exact Or.inl ⟨rfl, hS'_sub hb, hD⟩
        · exact Or.inr ⟨rfl, hS'_sub ha, hD⟩
      · rintro (⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
        · have hb_not : b ∉ insert p Sminus := fun hmem ↦ hOD.asymm hD (hSminus_D b hmem)
          have hb' : b ∈ S' := by
            rw [Finset.mem_insert, not_or] at hb_not
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hb_not.1, hb⟩, hb_not.2⟩
          exact Or.inr (Or.inl ⟨rfl, hb', hD⟩)
        · by_cases ha_in : a ∈ insert p Sminus
          · exact Or.inl ⟨ha_in, rfl⟩
          · rw [Finset.mem_insert, not_or] at ha_in
            have ha' : a ∈ S' :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ha_in.1, ha⟩, ha_in.2⟩
            exact Or.inr (Or.inr ⟨rfl, ha', hD⟩)
  · intro a b
    have hbf := bruteForceDirectList_eval_adj hOD.toIsOrientation hP u S.toList
      (fun x hx ↦ hS x (Finset.mem_toList.mp hx)) a b
    simpa only [Finset.mem_toList] using hbf
termination_by S.card
decreasing_by
  all_goals exact @card_sdiff_erase_lt V (Classical.decEq V) _ _ _ res.vertex.2

/-! ### Probe Complexity of `DirectEdges` (Lemma 4.4) -/

/-- The paper's elementary lower bound on `log (1 / η)` (`main.tex:412`), where
`η = 1 - 1 / (3k)`: `log 2 / (3k - 1) ≤ log (3k / (3k - 1))`. -/
theorem log_inv_eta_ge {k : ℕ} (hk : 1 ≤ k) :
    Real.log 2 / (3 * (k : ℝ) - 1) ≤ Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have hratio : (3 * (k : ℝ)) / (3 * (k : ℝ) - 1) = 1 + 1 / (3 * (k : ℝ) - 1) := by
    field_simp
    ring
  rw [hratio, div_le_iff₀ hden_pos]
  have hcast : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_comm, ← hcast, ← Real.log_pow]
  refine Real.log_le_log (by norm_num) ?_
  have hpos_frac : (0 : ℝ) ≤ 1 / ((3 * k - 1 : ℕ) : ℝ) := by
    rw [hcast]; exact div_nonneg zero_le_one (le_of_lt hden_pos)
  have hbern := one_add_mul_le_pow (a := 1 / ((3 * k - 1 : ℕ) : ℝ)) (by linarith) (3 * k - 1)
  have hmul : ((3 * k - 1 : ℕ) : ℝ) * (1 / ((3 * k - 1 : ℕ) : ℝ)) = 1 := by
    rw [hcast]; field_simp
  linarith

/-- Exact strong-induction probe bound for `DirectEdges` (`main.tex:411`): under the `DAG` and
no-empty-`k`-subgraph hypotheses on `K[S]` (with `k ≥ 1`),
`probes ≤ 10k + log(max 1 |S|) / log(3k / (3k - 1))`. -/
theorem lem_4_4_exact (K : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (S : Finset V)
    (hA : IsAcyclic (inducedDigraph K S)) (hNo : HasNoEmptyInduced (inducedDigraph K S) k) :
    ((directEdges K k u S).countQueries oracle : ℝ) ≤
      10 * (k : ℝ) +
        Real.log (max 1 (S.card : ℝ)) / Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) := by
  classical
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h3k_pos : (0 : ℝ) < 3 * (k : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have hgt1 : (1 : ℝ) < (3 * (k : ℝ)) / (3 * (k : ℝ) - 1) := by
    rw [one_lt_div hden_pos]; linarith
  have hlog_inv_pos : 0 < Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) :=
    Real.log_pos hgt1
  unfold directEdges
  split_ifs with h
  · have h10k : 10 * k < S.card := h.1
    have hcard : 10 * k < Fintype.card S := by rw [Fintype.card_coe]; exact h10k
    set res := pivot h.2.1 h.2.2 hcard
    have hlem := lem_4_1 h.2.1 h.2.2 hcard
    set p : V := res.vertex.1
    set Splus : Finset V := res.upper.image Subtype.val
    set Sminus : Finset V := res.lower.image Subtype.val
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < S.card := by omega
      exact_mod_cast this
    have hmaxS : max 1 (S.card : ℝ) = (S.card : ℝ) :=
      max_eq_right (by exact_mod_cast (by omega : 1 ≤ S.card))
    -- Helper bounding one recursive pivot step for either branch `T ∈ {Splus, Sminus}`.
    have hstep_branch : ∀ (T : Finset S),
        (Fintype.card S : ℝ) / (3 * (k : ℝ)) ≤ (T.card : ℝ) →
        res.vertex ∉ T →
        let S' := (S.erase p) \ (T.image Subtype.val)
        1 + ((directEdges K k u S').countQueries oracle : ℝ) ≤
          10 * (k : ℝ) +
            Real.log (max 1 (S.card : ℝ)) / Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) := by
      intro T hT_card hp_notT S'
      have hS'_sub : S' ⊆ S := fun x hx ↦ Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
      have hA' : IsAcyclic (inducedDigraph K S') := by
        rw [isAcyclic_iff]
        intro v hv
        let emb : S' → S := fun x ↦ ⟨x.1, hS'_sub x.2⟩
        have hlift : Relation.TransGen (inducedDigraph K S).Adj (emb v) (emb v) :=
          Relation.TransGen.lift emb
            (fun x y h' ↦ (inducedDigraph_adj K S _ _).mpr ((inducedDigraph_adj K S' x y).mp h'))
            v v hv
        exact hA.not_transGen_self (emb v) hlift
      have hNo' : HasNoEmptyInduced (inducedDigraph K S') k := by
        rw [hasNoEmptyInduced_iff]
        intro U hU
        let emb : S' ↪ S := ⟨fun x ↦ ⟨x.1, hS'_sub x.2⟩,
          fun x y hxy ↦ Subtype.ext (congrArg (Subtype.val : S → V) hxy)⟩
        have hU' : (U.map emb).card = k := by rw [Finset.card_map, hU]
        obtain ⟨x, hx, y, hy, hxy⟩ := (hasNoEmptyInduced_iff _ k).mp hNo (U.map emb) hU'
        rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
        exact ⟨x', hx', y', hy',
          (inducedDigraph_adj K S' x' y').mpr ((inducedDigraph_adj K S _ _).mp hxy)⟩
      have hih := lem_4_4_exact K hk oracle u S' hA' hNo'
      -- Bound `|S'| ≤ (1 - 1/(3k)) |S|`.
      have hT_img_card : (T.image Subtype.val).card = T.card :=
        Finset.card_image_of_injective T Subtype.val_injective
      have hT_sub_erase : T.image Subtype.val ⊆ S.erase p := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        refine Finset.mem_erase.mpr ⟨?_, y.2⟩
        intro heq
        exact hp_notT (Subtype.ext heq ▸ hy)
      have hS'_card_eq : S'.card + T.card + 1 = S.card := by
        have h1 : S'.card + (T.image Subtype.val).card = (S.erase p).card :=
          Finset.card_sdiff_add_card_eq_card hT_sub_erase
        have h2 : (S.erase p).card + 1 = S.card :=
          Finset.card_erase_add_one res.vertex.2
        omega
      have hS'_le_eta : (S'.card : ℝ) ≤
          ((3 * (k : ℝ) - 1) / (3 * (k : ℝ))) * (S.card : ℝ) := by
        rw [Fintype.card_coe] at hT_card
        have hcast : (S'.card : ℝ) + (T.card : ℝ) + 1 = (S.card : ℝ) := by
          exact_mod_cast hS'_card_eq
        have h1 : (S'.card : ℝ) ≤ (S.card : ℝ) - (S.card : ℝ) / (3 * (k : ℝ)) := by linarith
        have h2 : (S.card : ℝ) - (S.card : ℝ) / (3 * (k : ℝ)) =
            ((3 * (k : ℝ) - 1) / (3 * (k : ℝ))) * (S.card : ℝ) := by
          field_simp
        linarith
      -- Bound `1 + log(max 1 |S'|) / log(1/η) ≤ log(|S|) / log(1/η)`.
      have hlog_step :
          1 + Real.log (max 1 (S'.card : ℝ)) / Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) ≤
            Real.log (S.card : ℝ) / Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) := by
        by_cases hS'0 : S'.card = 0
        · simp only [hS'0, Nat.cast_zero, max_eq_left zero_le_one, Real.log_one, zero_div,
            add_zero]
          rw [le_div_iff₀ hlog_inv_pos, one_mul]
          refine Real.log_le_log (by positivity) ?_
          have h10 : (10 : ℝ) < (S.card : ℝ) := by
            have : 10 < S.card := by omega
            exact_mod_cast this
          have hle2 : (3 * (k : ℝ)) / (3 * (k : ℝ) - 1) ≤ 2 := by
            rw [div_le_iff₀ hden_pos]; linarith
          linarith
        · have hS'_pos : (1 : ℝ) ≤ (S'.card : ℝ) := by
            have : 1 ≤ S'.card := Nat.pos_of_ne_zero hS'0
            exact_mod_cast this
          rw [max_eq_right hS'_pos]
          have hlog_le : Real.log (S'.card : ℝ) ≤
              Real.log (((3 * (k : ℝ) - 1) / (3 * (k : ℝ))) * (S.card : ℝ)) :=
            Real.log_le_log (by linarith) hS'_le_eta
          rw [Real.log_mul (by positivity) (ne_of_gt hS_pos),
            Real.log_div (ne_of_gt hden_pos) (ne_of_gt h3k_pos)] at hlog_le
          have hlog_inv_eq : Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) =
              Real.log (3 * (k : ℝ)) - Real.log (3 * (k : ℝ) - 1) :=
            Real.log_div (ne_of_gt h3k_pos) (ne_of_gt hden_pos)
          have hdiff : Real.log (S'.card : ℝ) + Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) ≤
              Real.log (S.card : ℝ) := by
            linarith
          have hdiv := div_le_div_of_nonneg_right hdiff (le_of_lt hlog_inv_pos)
          rw [add_div, div_self (ne_of_gt hlog_inv_pos)] at hdiv
          linarith
      rw [hmaxS]
      linarith
    have hq_ask : (LEQuery.ask u p).countQueries oracle = 1 := FreeM.countQueries_lift oracle _
    rw [FreeM.countQueries_bind, hq_ask, LEQuery.eval_ask]
    by_cases hc : oracle (.le u p) = true
    · rw [ite_eq_left hc]
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero, Nat.cast_add,
        Nat.cast_one]
      exact hstep_branch res.upper hlem.2.2.2.1 hlem.2.2.2.2.2
    · rw [ite_eq_right hc]
      simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero, Nat.cast_add,
        Nat.cast_one]
      exact hstep_branch res.lower hlem.2.2.1 hlem.2.2.2.2.1
  · have hle : S.card ≤ 10 * k := by
      by_contra hgt
      push Not at hgt
      exact h ⟨hgt, hA, hNo⟩
    rw [bruteForceDirectList_queries, Finset.length_toList]
    have hlog_nn : 0 ≤ Real.log (max 1 (S.card : ℝ)) /
        Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) :=
      div_nonneg (Real.log_nonneg (le_max_left _ _)) (le_of_lt hlog_inv_pos)
    have hle_r : (S.card : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hle
    linarith
termination_by S.card
decreasing_by
  exact @card_sdiff_erase_lt V (Classical.decEq V) _ _ _ res.vertex.2

/-- **Lemma 4.4 (`lem:4:4`, unified form, `main.tex:405–415`)**: For any `k ≥ 1` and any subset `S`
where `K[S]` is a DAG with no empty `k`-vertex induced subdigraph,
`DirectEdges(u, S)` makes at most `10k + 6k log(max 1 |S|)` probes. -/
theorem lem_4_4_unified (K : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (S : Finset V)
    (hA : IsAcyclic (inducedDigraph K S)) (hNo : HasNoEmptyInduced (inducedDigraph K S) k) :
    ((directEdges K k u S).countQueries oracle : ℝ) ≤
      10 * (k : ℝ) + 6 * (k : ℝ) * Real.log (max 1 (S.card : ℝ)) := by
  have hexact := lem_4_4_exact K hk oracle u S hA hNo
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 1 := by linarith
  have hlb := log_inv_eta_ge hk
  have hlb_pos : (0 : ℝ) < Real.log 2 / (3 * (k : ℝ) - 1) := div_pos (by linarith) hden_pos
  have hlogS_nn : 0 ≤ Real.log (max 1 (S.card : ℝ)) := Real.log_nonneg (le_max_left _ _)
  have hdiv_le :
      Real.log (max 1 (S.card : ℝ)) / Real.log ((3 * (k : ℝ)) / (3 * (k : ℝ) - 1)) ≤
        Real.log (max 1 (S.card : ℝ)) / (Real.log 2 / (3 * (k : ℝ) - 1)) :=
    div_le_div_of_nonneg_left hlogS_nn hlb_pos hlb
  have h6k : Real.log (max 1 (S.card : ℝ)) / (Real.log 2 / (3 * (k : ℝ) - 1)) ≤
      6 * (k : ℝ) * Real.log (max 1 (S.card : ℝ)) := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
    have h1 : (3 * (k : ℝ) - 1) ≤ 6 * (k : ℝ) * Real.log 2 := by nlinarith
    nlinarith
  linarith

/-- **Lemma 4.4 (`lem:4:4`, `main.tex:405–408`)**: For `k ≥ 1` and `|S| ≥ 2`, `DirectEdges(u, S)`
makes at most `26 * k * log |S|` probes (`O(k log |S|)`). -/
theorem lem_4_4 (K : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (oracle : {ι : Type} → LEQuery V ι → ι) (u : V) (S : Finset V)
    (hS2 : 2 ≤ S.card)
    (hA : IsAcyclic (inducedDigraph K S)) (hNo : HasNoEmptyInduced (inducedDigraph K S) k) :
    ((directEdges K k u S).countQueries oracle : ℝ) ≤
      26 * (k : ℝ) * Real.log (S.card : ℝ) := by
  have hunif := lem_4_4_unified K hk oracle u S hA hNo
  have hmax : max 1 (S.card : ℝ) = (S.card : ℝ) :=
    max_eq_right (by exact_mod_cast (by omega : 1 ≤ S.card))
  rw [hmax] at hunif
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlogS : (1 / 2 : ℝ) ≤ Real.log (S.card : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

end DirectEdges

/-! ### Algorithm `CliqueSolve` -/

section CliqueSolve

variable {V : Type}

/-- Main vertex-processing loop of `CliqueSolve` (`main.tex:372–376`): inserts vertices from `vs`
one by one into the processed set `P`, calling `DirectEdges(u, S)` on processed neighbors `S`. -/
noncomputable def cliqueSolveLoop (G : SimpleGraph V) (k : ℕ) :
    List V → Finset V → Digraph V → FreeM (LEQuery V) (Digraph V)
  | [], _, K => pure K
  | u :: rest, P, K =>
    have := Classical.decEq V
    have := Classical.decRel G.Adj
    let S : Finset V := P.filter fun v ↦ G.Adj u v
    do
      let K' ← directEdges K k u S
      cliqueSolveLoop G k rest (insert u P) (K ⊔ K')

/-- Algorithm `CliqueSolve(G, k)` (`main.tex:365–378`). -/
noncomputable def cliqueSolve [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    FreeM (LEQuery V) (Digraph V) :=
  cliqueSolveLoop G k (Finset.univ : Finset V).toList ∅ ⊥

/-- Algorithm `CliqueSolve` instantiated at `k = ω(H) + 1` (`main.tex:216`). -/
noncomputable def cliqueSolveByCliqueNum [Fintype V] (G : SimpleGraph V) :
    FreeM (LEQuery V) (Digraph V) :=
  cliqueSolve G (Gᶜ.cliqueNum + 1)

/-- Loop invariant of `CliqueSolve`: `K` records exactly the directed edges of `D` with both
endpoints in `P`. -/
def AgreesOn (K D : Digraph V) (P : Finset V) : Prop :=
  ∀ a b : V, K.Adj a b ↔ a ∈ P ∧ b ∈ P ∧ D.Adj a b

private theorem cliqueSolveLoop_step_invariant [DecidableEq V] {G : SimpleGraph V}
    {D K : Digraph V} (k : ℕ) (hOD : IsAcyclicOrientation G D)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle)
    (P S : Finset V) (u : V) (hS_iff : ∀ v, v ∈ S ↔ v ∈ P ∧ G.Adj u v)
    (hK : AgreesOn K D P) :
    AgreesOn (K ⊔ (directEdges K k u S).eval oracle) D (insert u P) := by
  intro a b
  have hS_adj : ∀ x ∈ S, G.Adj u x := fun x hx ↦ ((hS_iff x).mp hx).2
  have hS_sub : ∀ x ∈ S, x ∈ P := fun x hx ↦ ((hS_iff x).mp hx).1
  have hK_S : ∀ x ∈ S, ∀ y ∈ S, K.Adj x y ↔ D.Adj x y := fun x hx y hy ↦ by
    rw [hK x y]
    simp only [hS_sub x hx, hS_sub y hy, true_and]
  have hdir := directEdges_correct k hOD hP u S hS_adj hK_S a b
  rw [Digraph.sup_adj, hK a b, hdir]
  constructor
  · rintro (⟨ha, hb, hD⟩ | ⟨rfl, hb, hD⟩ | ⟨rfl, ha, hD⟩)
    · exact ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hD⟩
    · exact ⟨Finset.mem_insert_self _ P, Finset.mem_insert_of_mem (hS_sub b hb), hD⟩
    · exact ⟨Finset.mem_insert_of_mem (hS_sub a ha), Finset.mem_insert_self _ P, hD⟩
  · rintro ⟨ha, hb, hD⟩
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haP <;> rcases hb with rfl | hbP
    · exact (hOD.acyclic.not_adj_self _ hD).elim
    · refine Or.inr (Or.inl ⟨rfl, ?_, hD⟩)
      exact (hS_iff b).mpr ⟨hbP, hOD.adj_of_dir hD⟩
    · refine Or.inr (Or.inr ⟨rfl, ?_, hD⟩)
      exact (hS_iff a).mpr ⟨haP, (hOD.adj_of_dir hD).symm⟩
    · exact Or.inl ⟨haP, hbP, hD⟩

private theorem cliqueSolveLoop_spec {G : SimpleGraph V} {D : Digraph V} (k : ℕ)
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    ∀ (vs : List V) (P : Finset V) (K : Digraph V),
      vs.Nodup → (∀ v ∈ vs, v ∉ P) → AgreesOn K D P →
      OnlyValidProbes G oracle (cliqueSolveLoop G k vs P K) ∧
      ∀ a b : V, ((cliqueSolveLoop G k vs P K).eval oracle).Adj a b ↔
        (a ∈ P ∨ a ∈ vs) ∧ (b ∈ P ∨ b ∈ vs) ∧ D.Adj a b
  | [], P, K, _, _, hK => by
    refine ⟨onlyValidProbes_pure G oracle K, ?_⟩
    intro a b
    simp only [cliqueSolveLoop, FreeM.eval_pure, List.not_mem_nil, or_false]
    exact hK a b
  | u :: rest, P, K, hnd, hdisj, hK => by
    classical
    rw [List.nodup_cons] at hnd
    set S : Finset V := @Finset.filter V (fun v ↦ G.Adj u v) (Classical.decRel G.Adj u) P
    have hS_iff : ∀ v, v ∈ S ↔ v ∈ P ∧ G.Adj u v := fun v ↦ by
      simp only [S, Finset.mem_filter]
    have hS_adj : ∀ x ∈ S, G.Adj u x := fun x hx ↦ ((hS_iff x).mp hx).2
    have hvalid_dir : OnlyValidProbes G oracle (directEdges K k u S) :=
      directEdges_onlyValidProbes K k oracle u S hS_adj
    have hK' : AgreesOn (K ⊔ (directEdges K k u S).eval oracle) D
        (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P) :=
      @cliqueSolveLoop_step_invariant V (Classical.decEq V) G D K k hOD oracle hP P S u hS_iff hK
    have hdisj' : ∀ v ∈ rest,
        v ∉ @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P := by
      intro v hv hvmem
      rw [Finset.mem_insert] at hvmem
      rcases hvmem with rfl | hvP
      · exact hnd.1 hv
      · exact hdisj v (List.mem_cons_of_mem u hv) hvP
    obtain ⟨hvalid_rest, hagrees_rest⟩ :=
      cliqueSolveLoop_spec k hOD hP rest
        (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P)
        (K ⊔ (directEdges K k u S).eval oracle) hnd.2 hdisj' hK'
    refine ⟨?_, ?_⟩
    · change OnlyValidProbes G oracle
        (directEdges K k u S >>= fun K' ↦
          cliqueSolveLoop G k rest
            (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P) (K ⊔ K'))
      exact onlyValidProbes_bind hvalid_dir hvalid_rest
    · intro a b
      change ((directEdges K k u S >>= fun K' ↦
          cliqueSolveLoop G k rest
            (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P) (K ⊔ K')).eval
            oracle).Adj a b ↔ _
      rw [FreeM.eval_bind, hagrees_rest a b]
      simp only [Finset.mem_insert, List.mem_cons]
      tauto

/-- `CliqueSolve` queries only allowed edges of `G` (never a forbidden pair). -/
theorem cliqueSolve_onlyValidProbes [Fintype V] {G : SimpleGraph V} {D : Digraph V} (k : ℕ)
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    OnlyValidProbes G oracle (cliqueSolve G k) := by
  have hbot : AgreesOn (⊥ : Digraph V) D ∅ := by
    intro a b
    simp only [Digraph.bot_adj, Finset.notMem_empty, false_and]
  exact (cliqueSolveLoop_spec k hOD hP (Finset.univ : Finset V).toList ∅ ⊥
    (Finset.nodup_toList _) (fun _ _ ↦ Finset.notMem_empty _) hbot).1

/-- `cliqueSolveByCliqueNum` queries only allowed edges of `G`. -/
theorem cliqueSolveByCliqueNum_onlyValidProbes [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    OnlyValidProbes G oracle (cliqueSolveByCliqueNum G) :=
  cliqueSolve_onlyValidProbes (Gᶜ.cliqueNum + 1) hOD hP

/-- **Correctness of `CliqueSolve` (Section 4.3, `main.tex:380–400`)**: For every acyclic
orientation `D` of `G` (without requiring a Hamiltonian path) and any `k : ℕ`, `CliqueSolve`
recovers `D` identically. -/
theorem cliqueSolve_correct [Fintype V] {G : SimpleGraph V} {D : Digraph V} (k : ℕ)
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    (cliqueSolve G k).eval oracle = D := by
  have hbot : AgreesOn (⊥ : Digraph V) D ∅ := by
    intro a b
    simp only [Digraph.bot_adj, Finset.notMem_empty, false_and]
  have hag := (cliqueSolveLoop_spec k hOD hP (Finset.univ : Finset V).toList ∅ ⊥
    (Finset.nodup_toList _) (fun _ _ ↦ Finset.notMem_empty _) hbot).2
  ext u v
  have hu : u ∈ (Finset.univ : Finset V).toList := Finset.mem_toList.mpr (Finset.mem_univ u)
  have hv : v ∈ (Finset.univ : Finset V).toList := Finset.mem_toList.mpr (Finset.mem_univ v)
  have h := hag u v
  simp only [hu, hv, or_true, true_and] at h
  exact h

/-- Correctness of `cliqueSolveByCliqueNum`: recovers `D` identically. -/
theorem cliqueSolveByCliqueNum_correct [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hOD : IsAcyclicOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    (cliqueSolveByCliqueNum G).eval oracle = D :=
  cliqueSolve_correct (Gᶜ.cliqueNum + 1) hOD hP

private theorem cliqueSolveLoop_queries_le [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    {k : ℕ} (hk : 1 ≤ k) (hOD : IsAcyclicOrientation G D) (hCF : Gᶜ.CliqueFree k)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle) :
    ∀ (vs : List V) (P : Finset V) (K : Digraph V),
      vs.Nodup → (∀ v ∈ vs, v ∉ P) → AgreesOn K D P →
      ((cliqueSolveLoop G k vs P K).countQueries oracle : ℝ) ≤
        (vs.length : ℝ) *
          (10 * (k : ℝ) + 6 * (k : ℝ) * Real.log (max 1 (Fintype.card V : ℝ)))
  | [], P, K, _, _, _ => by
    simp only [cliqueSolveLoop, FreeM.countQueries_pure, List.length_nil, Nat.cast_zero, zero_mul,
      le_refl]
  | u :: rest, P, K, hnd, hdisj, hK => by
    classical
    rw [List.nodup_cons] at hnd
    set S : Finset V := @Finset.filter V (fun v ↦ G.Adj u v) (Classical.decRel G.Adj u) P
    have hS_iff : ∀ v, v ∈ S ↔ v ∈ P ∧ G.Adj u v := fun v ↦ by
      simp only [S, Finset.mem_filter]
    have hS_sub : ∀ x ∈ S, x ∈ P := fun x hx ↦ ((hS_iff x).mp hx).1
    have hind : inducedDigraph K S = inducedDigraph D S := by
      ext x y
      rw [inducedDigraph_adj, inducedDigraph_adj]
      have hxy := hK x.1 y.1
      simp only [hS_sub x.1 x.2, hS_sub y.1 y.2, true_and] at hxy
      exact hxy
    have hA_S : IsAcyclic (inducedDigraph K S) := by
      rw [hind]; exact hOD.acyclic.induced S
    have hNo_D : HasNoEmptyInduced D k :=
      (hasNoEmptyInduced_iff_compl_cliqueFree hOD.toIsOrientation k).mpr hCF
    have hNo_S : HasNoEmptyInduced (inducedDigraph K S) k := by
      rw [hind]; exact hNo_D.induced S
    have hdir_q := lem_4_4_unified K hk oracle u S hA_S hNo_S
    have hS_le_n : max 1 (S.card : ℝ) ≤ max 1 (Fintype.card V : ℝ) := by
      refine max_le_max_left 1 ?_
      exact_mod_cast Finset.card_le_univ S
    have hlog_le : Real.log (max 1 (S.card : ℝ)) ≤ Real.log (max 1 (Fintype.card V : ℝ)) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hS_le_n
    have hdir_n : ((directEdges K k u S).countQueries oracle : ℝ) ≤
        10 * (k : ℝ) + 6 * (k : ℝ) * Real.log (max 1 (Fintype.card V : ℝ)) := by
      have hk0 : (0 : ℝ) ≤ 6 * (k : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hlog_le hk0
      linarith
    have hK' : AgreesOn (K ⊔ (directEdges K k u S).eval oracle) D
        (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P) :=
      @cliqueSolveLoop_step_invariant V (Classical.decEq V) G D K k hOD oracle hP P S u hS_iff hK
    have hdisj' : ∀ v ∈ rest,
        v ∉ @insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P := by
      intro v hv hvmem
      rw [Finset.mem_insert] at hvmem
      rcases hvmem with rfl | hvP
      · exact hnd.1 hv
      · exact hdisj v (List.mem_cons_of_mem u hv) hvP
    have hih := cliqueSolveLoop_queries_le hk hOD hCF hP rest
      (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P)
      (K ⊔ (directEdges K k u S).eval oracle) hnd.2 hdisj' hK'
    have hbind : (cliqueSolveLoop G k (u :: rest) P K).countQueries oracle =
        (directEdges K k u S).countQueries oracle +
          (cliqueSolveLoop G k rest
            (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P)
            (K ⊔ (directEdges K k u S).eval oracle)).countQueries oracle := by
      change (directEdges K k u S >>= fun K' ↦
          cliqueSolveLoop G k rest
            (@insert V (Finset V) (@Finset.instInsert V (Classical.decEq V)) u P)
            (K ⊔ K')).countQueries oracle = _
      exact FreeM.countQueries_bind oracle _ _
    rw [hbind, Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Probe complexity of `CliqueSolve(G, k)` (Section 4.4, `main.tex:418`)**: For `n ≥ 2`,
`k ≥ 1`, and `Gᶜ.CliqueFree k`, `CliqueSolve(G, k)` makes at most `26 * n * k * log n` probes
(`O(n k log n)`). -/
theorem cliqueSolve_queries_le [Fintype V] {G : SimpleGraph V} {D : Digraph V} {k : ℕ}
    (hn : 2 ≤ Fintype.card V) (hk : 1 ≤ k) (hOD : IsAcyclicOrientation G D)
    (hCF : Gᶜ.CliqueFree k) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    ((cliqueSolve G k).countQueries oracle : ℝ) ≤
      26 * (Fintype.card V : ℝ) * (k : ℝ) * Real.log (Fintype.card V : ℝ) := by
  have hbot : AgreesOn (⊥ : Digraph V) D ∅ := by
    intro a b
    simp only [Digraph.bot_adj, Finset.notMem_empty, false_and]
  have hloop := cliqueSolveLoop_queries_le hk hOD hCF hP (Finset.univ : Finset V).toList ∅ ⊥
    (Finset.nodup_toList _) (fun _ _ ↦ Finset.notMem_empty _) hbot
  rw [Finset.length_toList] at hloop
  have hmax : max 1 (Fintype.card V : ℝ) = (Fintype.card V : ℝ) :=
    max_eq_right (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  rw [hmax] at hloop
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hnk_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) * (k : ℝ) := by positivity
  have hstep : (Fintype.card V : ℝ) *
      (10 * (k : ℝ) + 6 * (k : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
      26 * (Fintype.card V : ℝ) * (k : ℝ) * Real.log (Fintype.card V : ℝ) := by
    nlinarith
  exact hloop.trans hstep

/-- **Section 2 Item 2 (`main.tex:80, 216, 418`)**: For `n ≥ 2`, `CliqueSolve` with `k = ω(H) + 1`
recovers any acyclic orientation `D` of `G` using at most `52 * n * ω(H) * log n` probes
(`O(n ω(H) log n)`). -/
theorem cliqueSolveByCliqueNum_queries_le [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hn : 2 ≤ Fintype.card V) (hOD : IsAcyclicOrientation G D)
    {oracle : {ι : Type} → LEQuery V ι → ι} (hP : IsProbeOracle G D oracle) :
    ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ) ≤
      52 * (Fintype.card V : ℝ) * (Gᶜ.cliqueNum : ℝ) * Real.log (Fintype.card V : ℝ) := by
  have hCF : Gᶜ.CliqueFree (Gᶜ.cliqueNum + 1) :=
    (hasNoEmptyInduced_iff_compl_cliqueFree hOD.toIsOrientation _).mp
      (hasNoEmptyInduced_cliqueNum_succ hOD.toIsOrientation)
  have hq : ((cliqueSolve G (Gᶜ.cliqueNum + 1)).countQueries oracle : ℝ) ≤
      26 * (Fintype.card V : ℝ) * ((Gᶜ.cliqueNum + 1 : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ) :=
    cliqueSolve_queries_le hn (Nat.succ_pos _) hOD hCF hP
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  have hcl_ge1 : 1 ≤ Gᶜ.cliqueNum := by
    have hsing : Gᶜ.IsClique (({v} : Finset V) : Set V) := by
      rw [Finset.coe_singleton]
      exact SimpleGraph.isClique_singleton v
    simpa only [Finset.card_singleton] using hsing.card_le_cliqueNum
  have hcl_le : ((Gᶜ.cliqueNum + 1 : ℕ) : ℝ) ≤ 2 * (Gᶜ.cliqueNum : ℝ) := by
    have : Gᶜ.cliqueNum + 1 ≤ 2 * Gᶜ.cliqueNum := by omega
    exact_mod_cast this
  have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  change ((cliqueSolve G (Gᶜ.cliqueNum + 1)).countQueries oracle : ℝ) ≤ _
  calc ((cliqueSolve G (Gᶜ.cliqueNum + 1)).countQueries oracle : ℝ)
      ≤ 26 * (Fintype.card V : ℝ) * ((Gᶜ.cliqueNum + 1 : ℕ) : ℝ) *
          Real.log (Fintype.card V : ℝ) := hq
    _ ≤ 26 * (Fintype.card V : ℝ) * (2 * (Gᶜ.cliqueNum : ℝ)) *
          Real.log (Fintype.card V : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        exact mul_le_mul_of_nonneg_left hcl_le (by positivity)
    _ = 52 * (Fintype.card V : ℝ) * (Gᶜ.cliqueNum : ℝ) *
          Real.log (Fintype.card V : ℝ) := by ring

end CliqueSolve

end Papers.arxiv_2509_02616
