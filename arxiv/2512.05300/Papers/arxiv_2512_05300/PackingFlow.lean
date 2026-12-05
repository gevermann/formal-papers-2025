module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_05300.ExpanderHierarchy

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing Max-Flow Decomposition and Directed Expander Routing (Section 5.1 & Lemma 5.3)

Formalizes the integral flow path decomposition, Lemma 5.3 (`lemma:PackingFlow`), integral demands
and routings, the paper's directed expander routing hypothesis (`conj:ExpanderRouting`,
`DirectedExpanderRoutingProp`), and an unconditional Raghavan–Thompson randomized rounding proof
via `Cslib.Probability.PMF.pi_sum_ge_le_exp` showing that `DirectedExpanderRoutingProp` holds
universally with `κ_route(n) = 2 + 2 · ln(n² + 1)` under standard Lean axioms.

## Main definitions

* `packingNetwork`: auxiliary super-source/super-sink unit-internal-capacity flow network on
  `Option (Option U)`.
* `criticalInEdges` (`K_i(v)`) and `criticalInDeg` (`Δ_i(v)`): level-`i` critical incoming edges
  (Section 5.2, `main.tex:497–503`).
* `IntegralDemand`, `IntegralRouting`, and `DirectedExpanderRoutingProp` (`conj:ExpanderRouting`,
  `main.tex:451–462`).

## Main results

* `exists_pathDecomposition_of_unitFlow`: decomposes any integral feasible flow on
  `packingNetwork` into `f.value.toNat` edge-disjoint simple paths respecting source/sink bounds.
* `packingFlow_dichotomy`: full proof of Lemma 5.3 (`lemma:PackingFlow`, `main.tex:567–574`) via
  Ford–Fulkerson max-flow/min-cut (`Network.exists_maxFlow_eq_minCut`) and path decomposition.
* `directedExpanderRouting_holds_log`: unconditional proof of `DirectedExpanderRoutingProp` with
  `κ(n) = 2 + 2 · ln(n² + 1)` by randomized rounding + Chernoff + union bound.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF
open scoped ENNReal

/-! ### Unit-Capacity Packing Flow Network and Integral Path Decomposition -/

section UnitFlowDecomposition

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Auxiliary super-source (`none`) / super-sink (`some none`) flow network over a digraph `H`
with unit internal capacities `1`, source supplies `srcCap`, and sink capacities `snkCap`. -/
def packingNetwork (H : Digraph U) [DecidableRel H.Adj] (srcCap snkCap : U → ℕ) :
    Network (Option (Option U)) where
  cap
    | none, some (some u) => srcCap u
    | some (some u), some (some v) => if H.Adj u v then 1 else 0
    | some (some v), some none => snkCap v
    | _, _ => 0
  s := none
  t := some none

omit [DecidableEq U] in
/-- Flow value on `packingNetwork` equals the total outflow from `none` to internal vertices. -/
theorem packingNetwork_flow_value {H : Digraph U} [DecidableRel H.Adj] {srcCap snkCap : U → ℕ}
    (f : (packingNetwork H srcCap snkCap).Flow) :
    f.value = (∑ u : U, f none (some (some u)) : ℕ) := by
  have hin0 : ∀ x : Option (Option U), f x none = 0 := fun x ↦ by
    have h := f.le_cap x none
    cases x with
    | none => simpa [packingNetwork] using h
    | some y => cases y <;> simpa [packingNetwork] using h
  have hst0 : f none (some none) = 0 := by
    simpa [packingNetwork] using f.le_cap none (some none)
  have hss0 : f none none = 0 := hin0 none
  have hsum : (∑ w : Option (Option U), (f none w : ℤ)) =
      ∑ u : U, (f none (some (some u)) : ℤ) := by
    rw [Fintype.sum_option, Fintype.sum_option, hss0, hst0]
    simp
  unfold Network.Flow.value Network.Flow.netOut
  change (∑ w, (f none w : ℤ)) - (∑ x, (f x none : ℤ)) = _
  simp only [hin0, Nat.cast_zero, Finset.sum_const_zero, sub_zero, hsum, Nat.cast_sum]

omit [DecidableEq U] in
/-- Helper: extract a simple path in `H` from a `Nodup` positive-flow `none ↝ some none` walk
in `packingNetwork`. -/
private theorem extract_inner_path {H : Digraph U} [DecidableRel H.Adj] {srcCap snkCap : U → ℕ}
    (f : (packingNetwork H srcCap snkCap).Flow) {p : List (Option (Option U))}
    (hnodup : p.Nodup) (hhead : p.head? = some none) (hlast : p.getLast? = some (some none))
    (hpos : ∀ e ∈ pathArcs p, 0 < f e.1 e.2) :
    ∃ (q : SimplePath H),
      (none, some (some q.start)) ∈ pathArcs p ∧
      (some (some q.finish), some none) ∈ pathArcs p ∧
      (∀ u : U, (none, some (some u)) ∈ pathArcs p ↔ u = q.start) ∧
      (∀ v : U, (some (some v), some none) ∈ pathArcs p ↔ v = q.finish) ∧
      (∀ a b : U, (some (some a), some (some b)) ∈ pathArcs p ↔ (a, b) ∈ pathArcs q.vertices) := by
  cases p with
  | nil => simp at hhead
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hrest_ne : rest ≠ [] := by
      intro hnil
      subst hnil
      simp at hlast
    have hrest_last : rest.getLast hrest_ne = some none := by
      have h1 : (none :: rest).getLast? = rest.getLast? := by
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons _ _ => simp
      rw [h1, List.getLast?_eq_some_getLast hrest_ne] at hlast
      exact Option.some.inj hlast
    let mid : List (Option (Option U)) := rest.dropLast
    have hrest_eq : rest = mid ++ [some none] := by
      simpa [mid, hrest_last] using (List.dropLast_append_getLast hrest_ne).symm
    obtain ⟨hnone_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hmid_ne : mid ≠ [] := by
      intro hnil
      have hp_eq : (none :: rest) = [none, some none] := by rw [hrest_eq, hnil]; rfl
      have h1 : (none, some none) ∈ pathArcs (none :: rest) := by rw [hp_eq]; simp [pathArcs]
      have hlt := hpos _ h1
      dsimp only at hlt
      have hle := f.le_cap none (some none)
      simp [packingNetwork] at hle
      omega
    have hmid_nodup : mid.Nodup := by
      rw [hrest_eq, List.nodup_append] at hrest_nodup
      exact hrest_nodup.1
    have hmid_mem : ∀ z ∈ mid, z ≠ none ∧ z ≠ some none := by
      intro z hz
      constructor
      · intro h; subst h; exact hnone_not_rest (hrest_eq ▸ List.mem_append_left _ hz)
      · intro h; subst h
        rw [hrest_eq, List.nodup_append] at hrest_nodup
        exact hrest_nodup.2.2 _ hz _ List.mem_cons_self rfl
    have hinner_ex : ∀ z ∈ mid, ∃ u : U, z = some (some u) := fun z hz ↦ by
      rcases hmid_mem z hz with ⟨h1, h2⟩
      cases z with
      | none => exact absurd rfl h1
      | some w =>
        cases w with
        | none => exact absurd rfl h2
        | some u => exact ⟨u, rfl⟩
    let inner : List U := mid.pmap (fun z hz ↦ (hinner_ex z hz).choose) (fun _ h ↦ h)
    have hmap : inner.map (fun u : U ↦ (some (some u) : Option (Option U))) = mid := by
      simp only [inner, List.map_pmap]
      have hch : ∀ z (hz : z ∈ mid), some (some (hinner_ex z hz).choose) = z := fun z hz ↦
        (hinner_ex z hz).choose_spec.symm
      rw [List.pmap_eq_map_attach]
      calc mid.attach.map (fun x ↦ some (some (hinner_ex x.1 x.2).choose))
          = mid.attach.map (fun x ↦ id x.1) := List.map_congr_left fun x _ ↦ hch x.1 x.2
        _ = mid.map id := List.attach_map_val
        _ = mid := List.map_id mid
    have hinner_ne : inner ≠ [] := fun h ↦ hmid_ne (by rw [← hmap, h, List.map_nil])
    have hinner_nodup : inner.Nodup := by
      exact List.Nodup.of_map _ (hmap ▸ hmid_nodup)
    -- Characterize pathArcs (none :: mid ++ [some none])
    have hp_arcs : pathArcs (none :: rest) =
        (none, some (some (inner.head hinner_ne))) ::
          ((pathArcs inner).map fun e ↦ (some (some e.1), some (some e.2))) ++
          [(some (some (inner.getLast hinner_ne)), some none)] := by
      have harcs_map : ∀ l : List U,
          pathArcs (l.map fun u : U ↦ (some (some u) : Option (Option U))) =
            (pathArcs l).map fun e ↦ (some (some e.1), some (some e.2)) := by
        intro l
        induction l with
        | nil => rfl
        | cons a ls ih =>
          cases ls with
          | nil => rfl
          | cons b bs =>
            simp only [List.map_cons, pathArcs_cons_cons] at ih ⊢
            exact congrArg _ ih
      have harcs_snoc : ∀ (l : List (Option (Option U))) (hl : l ≠ []) (t : Option (Option U)),
          pathArcs (l ++ [t]) = pathArcs l ++ [(l.getLast hl, t)] := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons a ls ih =>
          intro _ t
          cases ls with
          | nil => simp [pathArcs]
          | cons b bs =>
            simp only [List.cons_append, pathArcs_cons_cons, List.getLast_cons_cons]
            exact congrArg _ (ih (List.cons_ne_nil b bs) t)
      have hmid_head : mid.head hmid_ne = some (some (inner.head hinner_ne)) := by
        apply Option.some.inj
        rw [← List.head?_eq_some_head hmid_ne, ← hmap, List.head?_map,
          List.head?_eq_some_head hinner_ne, Option.map_some]
      have hmid_last : mid.getLast hmid_ne = some (some (inner.getLast hinner_ne)) := by
        have h1 : (inner.map (fun u : U ↦ (some (some u) : Option (Option U)))).getLast
            (hmap ▸ hmid_ne) = some (some (inner.getLast hinner_ne)) := List.getLast_map _
        simpa [hmap] using h1
      rw [hrest_eq]
      cases hm : mid with
      | nil => exact absurd hm hmid_ne
      | cons m ms =>
        have hm_head : m = some (some (inner.head hinner_ne)) := by
          simpa [hm] using hmid_head
        have h1 : pathArcs (none :: ((m :: ms) ++ [some none])) =
            (none, m) :: pathArcs ((m :: ms) ++ [some none]) := by
          simp
        rw [h1, harcs_snoc (m :: ms) (List.cons_ne_nil m ms) (some none)]
        have hlast_m : (m :: ms).getLast (List.cons_ne_nil m ms) =
            some (some (inner.getLast hinner_ne)) := by
          simpa [hm] using hmid_last
        rw [hlast_m, ← hm, ← hmap, harcs_map, hm_head]
        simp
    have hinner_adj : ∀ e ∈ pathArcs inner, H.Adj e.1 e.2 := by
      intro e he
      have hm : (some (some e.1), some (some e.2)) ∈ pathArcs (none :: rest) := by
        rw [hp_arcs]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he))
      have hlt := hpos _ hm
      dsimp only at hlt
      have hle := f.le_cap (some (some e.1)) (some (some e.2))
      simp only [packingNetwork] at hle
      by_contra hna
      simp [hna] at hle
      omega
    let q : SimplePath H := ⟨inner, hinner_nodup, hinner_ne, hinner_adj⟩
    refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hp_arcs, q.start_eq_head]; exact List.mem_cons_self
    · rw [hp_arcs, q.finish_eq_getLast]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    · intro u
      rw [hp_arcs, q.start_eq_head]
      simp [q]
    · intro v
      rw [hp_arcs, q.finish_eq_getLast]
      simp [q]
    · intro a b
      rw [hp_arcs]
      simp [q]

/-- **Integral Unit-Capacity Flow Path Decomposition**: any feasible integral flow `f` on
`packingNetwork H srcCap snkCap` decomposes into `m = ∑ u, f s u = f.value` pairwise edge-disjoint
simple paths in `H`, with at most `srcCap u` paths starting at `u` and at most `snkCap v` paths
ending at `v`. -/
theorem exists_pathDecomposition_of_unitFlow {H : Digraph U} [DecidableRel H.Adj]
    {srcCap snkCap : U → ℕ} (f : (packingNetwork H srcCap snkCap).Flow) :
    ∃ paths : Fin (∑ u : U, f none (some (some u))) → SimplePath H,
      (∀ i j, i ≠ j → ∀ e, e ∈ pathArcs (paths i).vertices → e ∉ pathArcs (paths j).vertices) ∧
      (∀ u : U, (Finset.univ.filter fun i ↦ (paths i).start = u).card ≤ srcCap u) ∧
      (∀ v : U, (Finset.univ.filter fun i ↦ (paths i).finish = v).card ≤ snkCap v) := by
  -- Prove by induction on m = ∑ u, f none (some (some u)), generalizing H, srcCap, snkCap, f
  have hmain : ∀ (m : ℕ) (H : Digraph U) [DecidableRel H.Adj] (srcCap snkCap : U → ℕ)
      (f : (packingNetwork H srcCap snkCap).Flow),
      (∑ u : U, f none (some (some u))) = m →
      ∃ paths : Fin m → SimplePath H,
        (∀ i j, i ≠ j → ∀ e, e ∈ pathArcs (paths i).vertices → e ∉ pathArcs (paths j).vertices) ∧
        (∀ u : U, (Finset.univ.filter fun i ↦ (paths i).start = u).card ≤ srcCap u) ∧
        (∀ v : U, (Finset.univ.filter fun i ↦ (paths i).finish = v).card ≤ snkCap v) := by
    intro m
    induction m with
    | zero =>
      intro H _ srcCap snkCap f _
      refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun u ↦ by simp, fun v ↦ by simp⟩
    | succ m ih =>
      intro H _ srcCap snkCap f hm
      classical
      -- Step 1: positive flow implies a positive-flow walk from none to some none
      let Rf : Option (Option U) → Option (Option U) → Prop := fun x y ↦ 0 < f x y
      have hreach : Relation.ReflTransGen Rf none (some none) := by
        by_contra hnot
        let A : Finset (Option (Option U)) :=
          Finset.univ.filter fun x ↦ Relation.ReflTransGen Rf none x
        have hcut : (packingNetwork H srcCap snkCap).IsCut A :=
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩,
           fun hmem ↦ hnot (Finset.mem_filter.mp (show some none ∈ A from hmem)).2⟩
        have hval_cut := f.value_eq_netFlow_across_cut hcut
        have hout0 : ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, (f x y : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
          have hxR : Relation.ReflTransGen Rf none x := (Finset.mem_filter.mp hx).2
          have hyNR : ¬ Relation.ReflTransGen Rf none y := fun h ↦
            (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hf0 : f x y = 0 := by
            by_contra hne
            exact hyNR (hxR.tail (Nat.pos_of_ne_zero hne))
          simp [hf0]
        have hin_nn : 0 ≤ ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, (f y x : ℤ) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
        have hval_eq := packingNetwork_flow_value f
        rw [hm] at hval_eq
        omega
      obtain ⟨p, hnodup, hhead, hlast, hpos⟩ := exists_nodup_list_of_reflTransGen hreach
      obtain ⟨q, hq_start, hq_finish, hiff_start, hiff_finish, hiff_inner⟩ :=
        extract_inner_path f hnodup hhead hlast hpos
      -- Step 2: decrement flow by 1 along p, deleting arcs of q from H and decrementing caps
      let H' : Digraph U := deleteEdges H (pathArcs q.vertices).toFinset
      let srcCap' : U → ℕ := fun u ↦ if u = q.start then srcCap u - 1 else srcCap u
      let snkCap' : U → ℕ := fun v ↦ if v = q.finish then snkCap v - 1 else snkCap v
      have hsrc_pos : 1 ≤ srcCap q.start :=
        le_trans (hpos _ hq_start)
          (by simpa [packingNetwork] using f.le_cap none (some (some q.start)))
      have hsnk_pos : 1 ≤ snkCap q.finish :=
        le_trans (hpos _ hq_finish)
          (by simpa [packingNetwork] using f.le_cap (some (some q.finish)) (some none))
      let f' : (packingNetwork H' srcCap' snkCap').Flow :=
        { toFun := fun x y ↦ f x y - if (x, y) ∈ pathArcs p then 1 else 0
          le_cap := fun x y ↦ by
            cases x with
            | none =>
              cases y with
              | none =>
                have h := f.le_cap none none; simp [packingNetwork] at h ⊢; omega
              | some y' =>
                cases y' with
                | none =>
                  have h := f.le_cap none (some none); simp [packingNetwork] at h ⊢; omega
                | some u =>
                  have h : f none (some (some u)) ≤ srcCap u := by
                    simpa [packingNetwork] using f.le_cap none (some (some u))
                  simp only [packingNetwork, srcCap']
                  by_cases hu : u = q.start
                  · subst hu; simp [hq_start]; omega
                  · simp [hu]; omega
            | some x' =>
              cases x' with
              | none =>
                have h := f.le_cap (some none) y
                cases y with
                | none => simp [packingNetwork] at h ⊢; omega
                | some y' => cases y' <;> (simp [packingNetwork] at h ⊢; omega)
              | some u =>
                cases y with
                | none =>
                  have h := f.le_cap (some (some u)) none; simp [packingNetwork] at h ⊢; omega
                | some y' =>
                  cases y' with
                  | none =>
                    have h : f (some (some u)) (some none) ≤ snkCap u := by
                      simpa [packingNetwork] using f.le_cap (some (some u)) (some none)
                    simp only [packingNetwork, snkCap']
                    by_cases hu : u = q.finish
                    · subst hu; simp [hq_finish]; omega
                    · simp [hu]; omega
                  | some v =>
                    have h : f (some (some u)) (some (some v)) ≤ if H.Adj u v then 1 else 0 := by
                      simpa [packingNetwork] using f.le_cap (some (some u)) (some (some v))
                    simp only [packingNetwork, H', deleteEdges_adj, List.mem_toFinset]
                    by_cases huv : (u, v) ∈ pathArcs q.vertices
                    · have hm' : (some (some u), some (some v)) ∈ pathArcs p :=
                        (hiff_inner u v).mpr huv
                      simp [huv, hm']; split_ifs at h <;> omega
                    · have hm' : (some (some u), some (some v)) ∉ pathArcs p :=
                        fun hm ↦ huv ((hiff_inner u v).mp hm)
                      simp [huv, hm']; split_ifs at h ⊢ <;> omega
          conserve := fun v hvs hvt ↦ by
            have hcons := f.conserve v hvs hvt
            have hsign := sum_pathArcs_sign hnodup hhead hlast v
            have hvs' : (none : Option (Option U)) ≠ v := Ne.symm hvs
            have hvt' : (some none : Option (Option U)) ≠ v := Ne.symm hvt
            simp only [hvs', hvt', ↓reduceIte, sub_self] at hsign
            rw [Finset.sum_sub_distrib] at hsign
            have hbal : (∑ u, (if (u, v) ∈ pathArcs p then (1 : ℤ) else 0)) =
                ∑ w, (if (v, w) ∈ pathArcs p then (1 : ℤ) else 0) := by
              have hsub := sub_eq_zero.mp hsign
              convert hsub.symm
            have hcast_in : (∑ u, ((f u v - if (u, v) ∈ pathArcs p then 1 else 0 : ℕ) : ℤ)) =
                (∑ u, (f u v : ℤ)) - ∑ u, (if (u, v) ∈ pathArcs p then (1 : ℤ) else 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases hm' : (u, v) ∈ pathArcs p
              · have h1 := hpos (u, v) hm'
                dsimp only [Rf] at h1
                simp [hm']; omega
              · simp [hm']
            have hcast_out : (∑ w, ((f v w - if (v, w) ∈ pathArcs p then 1 else 0 : ℕ) : ℤ)) =
                (∑ w, (f v w : ℤ)) - ∑ w, (if (v, w) ∈ pathArcs p then (1 : ℤ) else 0) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              by_cases hm' : (v, w) ∈ pathArcs p
              · have h1 := hpos (v, w) hm'
                dsimp only [Rf] at h1
                simp [hm']; omega
              · simp [hm']
            have hconsZ : (∑ u, (f u v : ℤ)) = ∑ w, (f v w : ℤ) := by
              exact_mod_cast hcons
            have hEqZ : (∑ u, ((f u v - if (u, v) ∈ pathArcs p then 1 else 0 : ℕ) : ℤ)) =
                ∑ w, ((f v w - if (v, w) ∈ pathArcs p then 1 else 0 : ℕ) : ℤ) := by
              rw [hcast_in, hcast_out, hconsZ, hbal]
            exact_mod_cast hEqZ }
      have hm' : (∑ u : U, f' none (some (some u))) = m := by
        have hstep : ∀ u : U,
            f' none (some (some u)) = f none (some (some u)) - if u = q.start then 1 else 0 := by
          intro u
          dsimp only [f']
          by_cases hu : u = q.start
          · subst hu; simp [hq_start]
          · have hnot : (none, some (some u)) ∉ pathArcs p := fun h ↦ hu ((hiff_start u).mp h)
            simp [hu, hnot]
        simp_rw [hstep]
        have hsplit : (∑ u : U, (f none (some (some u)) - if u = q.start then 1 else 0)) + 1 =
            ∑ u : U, f none (some (some u)) := by
          have h1 : (1 : ℕ) = ∑ u : U, if u = q.start then 1 else 0 := by simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u = q.start
          · subst hu
            have h1' := hpos _ hq_start
            dsimp only [Rf] at h1'
            simp; omega
          · simp [hu]
        omega
      obtain ⟨rest, hrest_disj, hrest_src, hrest_snk⟩ := ih H' srcCap' snkCap' f' hm'
      have hH'_le : H' ≤ H := fun _ _ h ↦ ((deleteEdges_adj _ _ _ _).mp h).1
      let paths : Fin (m + 1) → SimplePath H := Fin.cons q (fun i ↦ (rest i).lift hH'_le)
      refine ⟨paths, ?_, ?_, ?_⟩
      · intro i j hij e hei hej
        refine Fin.cases (motive := fun i ↦ ∀ j, i ≠ j → e ∈ pathArcs (paths i).vertices →
            e ∉ pathArcs (paths j).vertices) ?_ ?_ i j hij hei hej
        · intro j hj he0 hej'
          refine Fin.cases (motive := fun j ↦ 0 ≠ j → e ∈ pathArcs (paths j).vertices → False)
            (fun h ↦ absurd rfl h) (fun j' _ hej'' ↦ ?_) j hj hej'
          have heq : e ∈ pathArcs q.vertices := by simpa [paths] using he0
          have he_rest : e ∈ pathArcs (rest j').vertices := by simpa [paths] using hej''
          have hadj' := (rest j').adj e he_rest
          exact ((deleteEdges_adj _ _ _ _).mp hadj').2 (List.mem_toFinset.mpr heq)
        · intro i' j hj hei' hej'
          refine Fin.cases (motive := fun j ↦ i'.succ ≠ j → e ∈ pathArcs (paths j).vertices → False)
            (fun _ he0 ↦ ?_) (fun j' hj' hej'' ↦ ?_) j hj hej'
          · have heq : e ∈ pathArcs q.vertices := by simpa [paths] using he0
            have he_rest : e ∈ pathArcs (rest i').vertices := by simpa [paths] using hei'
            exact ((deleteEdges_adj _ _ _ _).mp ((rest i').adj e he_rest)).2
              (List.mem_toFinset.mpr heq)
          · have hne : i' ≠ j' := fun h ↦ hj' (congrArg Fin.succ h)
            exact hrest_disj i' j' hne e
              (by simpa [paths] using hei') (by simpa [paths] using hej'')
      · intro u
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) ↦ (paths i).start = u).card =
            (if q.start = u then 1 else 0) +
            (Finset.univ.filter fun i : Fin m ↦ (rest i).start = u).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          simp [paths]
        rw [hcard]
        have hle := hrest_snk
        have hs := hrest_src u
        dsimp only [srcCap'] at hs
        by_cases hu : u = q.start
        · subst hu; simp only [↓reduceIte] at hs ⊢; omega
        · have hu' : q.start ≠ u := Ne.symm hu
          simp only [hu, hu', ↓reduceIte] at hs ⊢; omega
      · intro v
        have hcard : (Finset.univ.filter fun i : Fin (m + 1) ↦ (paths i).finish = v).card =
            (if q.finish = v then 1 else 0) +
            (Finset.univ.filter fun i : Fin m ↦ (rest i).finish = v).card := by
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          simp [paths]
        rw [hcard]
        have hs := hrest_snk v
        dsimp only [snkCap'] at hs
        by_cases hv : v = q.finish
        · subst hv; simp only [↓reduceIte] at hs ⊢; omega
        · have hv' : q.finish ≠ v := Ne.symm hv
          simp only [hv, hv', ↓reduceIte] at hs ⊢; omega
  exact hmain (∑ u : U, f none (some (some u))) H srcCap snkCap f rfl

end UnitFlowDecomposition

/-! ### Critical Incoming Edges and Lemma 5.3 (`lemma:PackingFlow`, `main.tex:497–575`) -/

section PackingFlowLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Level-`i` critical incoming edges of `v` (`main.tex:498`):
`K_i(v) = { (u, v) ∈ E(G) | C_{i, u} ≠ C_{i, v} } ∪ E_{>i}^-(v)`. -/
noncomputable def criticalInEdges (G : WeightedDigraph V) {L : ℕ} (H : ExpanderHierarchy G L)
    (i : ℕ) (v : V) : Finset (V × V) :=
  G.edgeFinset.filter fun e ↦ e.2 = v ∧ (e.1 ∉ H.levelSCC i v ∨ e ∈ H.aboveEdges i)

@[simp]
theorem mem_criticalInEdges (G : WeightedDigraph V) {L : ℕ} (H : ExpanderHierarchy G L)
    (i : ℕ) (v : V) (e : V × V) :
    e ∈ criticalInEdges G H i v ↔
      G.digraph.Adj e.1 e.2 ∧ e.2 = v ∧ (e.1 ∉ H.levelSCC i v ∨ e ∈ H.aboveEdges i) := by
  simp [criticalInEdges]

/-- Number of level-`i` critical incoming edges `Δ_i(v) = |K_i(v)|` (`main.tex:502`). -/
noncomputable def criticalInDeg (G : WeightedDigraph V) {L : ℕ} (H : ExpanderHierarchy G L)
    (i : ℕ) (v : V) : ℕ :=
  (criticalInEdges G H i v).card

/-- Formula for `criticalInDeg`. -/
theorem criticalInDeg_eq (G : WeightedDigraph V) {L : ℕ} (H : ExpanderHierarchy G L)
    (i : ℕ) (v : V) : criticalInDeg G H i v = (criticalInEdges G H i v).card := by
  unfold criticalInDeg; rfl

/-- At level `0`, `K_0(v) = E^-_G(v)` (every incoming edge of `v`). -/
theorem criticalInEdges_zero (G : WeightedDigraph V) {L : ℕ} (H : ExpanderHierarchy G L) (v : V) :
    criticalInEdges G H 0 v = WeightedDigraph.inEdgesAt G.edgeFinset v := by
  ext e
  simp only [mem_criticalInEdges, WeightedDigraph.mem_inEdgesAt, WeightedDigraph.mem_edgeFinset,
    H.aboveEdges_zero]
  constructor
  · rintro ⟨hadj, h2, _⟩; exact ⟨hadj, h2⟩
  · rintro ⟨hadj, h2⟩; exact ⟨hadj, h2, Or.inr hadj⟩

/-- At level `L`, `K_L(v)` consists precisely of the inter-SCC incoming edges of `v` in `G`. -/
theorem criticalInEdges_top (G : WeightedDigraph V) {L : ℕ} (H : ExpanderHierarchy G L) (v : V) :
    criticalInEdges G H L v =
      G.edgeFinset.filter fun e ↦ e.2 = v ∧ e.1 ∉ sccOf G.digraph v := by
  ext e
  simp [criticalInEdges, H.levelSCC_top, H.aboveEdges_top]

/-- **Lemma 5.3 (`lemma:PackingFlow`, `main.tex:567–574`)**: on any level `i = k + 1` (`k : Fin L`)
and any SCC `C ∈ [G \ E_{>i}]` of an unweighted digraph `G`, given `Z_size ≤ k_param` and
`Z_size ≤ ∑ v ∈ C, i · |E_i^-(v)|`, solving the single-commodity max-flow instance on `G[C]`
with source capacities `Δ_i|_C` and sink capacities `(i · deg^-_{E_i})|_C` yields either:
* **(Cut Case)** a nonempty subset `C⋆ ⊆ C` with `|E^-(C⋆)| < k_param`, or
* **(Flow Case)** `Z_size` pairwise edge-disjoint simple paths in `G[C]` such that at most
  `Δ_i(u)` paths start at each `u ∈ C` and at most `i · |E_i^-(v)|` paths end at each `v ∈ C`. -/
theorem packingFlow_dichotomy (G : Digraph V) [DecidableRel G.Adj] (hloop : ∀ v, ¬ G.Adj v v)
    {L : ℕ} (H : ExpanderHierarchy (WeightedDigraph.unweighted G hloop) L)
    (k : Fin L) {C : Finset V}
    (hC : C ∈ sccs (deleteEdges G (H.aboveEdges (k.1 + 1))))
    {k_param Z_size : ℕ} (hZk : Z_size ≤ k_param)
    (hZsnk : Z_size ≤ ∑ v ∈ C, (k.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k) v).card) :
    (∃ Cstar ⊆ C, Cstar.Nonempty ∧
        (WeightedDigraph.unweighted G hloop).inCutSize Cstar < k_param) ∨
    (∃ paths : Fin Z_size → SimplePath ((WeightedDigraph.unweighted G hloop).induced C).digraph,
        (∀ a b, a ≠ b → ∀ e,
          e ∈ pathArcs (paths a).vertices → e ∉ pathArcs (paths b).vertices) ∧
        (∀ u : { x : V // x ∈ C },
          (Finset.univ.filter fun a ↦ (paths a).start = u).card ≤
            criticalInDeg (WeightedDigraph.unweighted G hloop) H (k.1 + 1) u.1) ∧
        (∀ v : { x : V // x ∈ C },
          (Finset.univ.filter fun a ↦ (paths a).finish = v).card ≤
            (k.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k) v.1).card)) := by
  classical
  let Gw := WeightedDigraph.unweighted G hloop
  let HC := (Gw.induced C).digraph
  let srcCap : { x : V // x ∈ C } → ℕ := fun u ↦ criticalInDeg Gw H (k.1 + 1) u.1
  let snkCap : { x : V // x ∈ C } → ℕ := fun v ↦
    (k.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k) v.1).card
  let N := packingNetwork HC srcCap snkCap
  have hst : N.s ≠ N.t := by simp [N, packingNetwork]
  obtain ⟨f, A, _, hA_min, hval⟩ := N.exists_maxFlow_eq_minCut hst
  by_cases hbig : Z_size ≤ N.cutCapacity A
  · -- Flow Case: decompose f into f.value = cutCapacity A ≥ Z_size edge-disjoint paths
    right
    have hfm : Z_size ≤ ∑ u : { x : V // x ∈ C }, f none (some (some u)) := by
      have hfval := packingNetwork_flow_value f
      omega
    obtain ⟨allPaths, hdisj, hsrc, hsnk⟩ := exists_pathDecomposition_of_unitFlow f
    let paths : Fin Z_size → SimplePath HC := fun a ↦ allPaths ⟨a.1, lt_of_lt_of_le a.2 hfm⟩
    refine ⟨paths, ?_, ?_, ?_⟩
    · intro a b hab e ha hb
      exact hdisj ⟨a.1, lt_of_lt_of_le a.2 hfm⟩ ⟨b.1, lt_of_lt_of_le b.2 hfm⟩
        (fun h ↦ hab (Fin.ext (Fin.mk.inj h))) e ha hb
    · intro u
      have hinj : Function.Injective (fun a : Fin Z_size ↦
          (⟨a.1, lt_of_lt_of_le a.2 hfm⟩ : Fin (∑ x, f none (some (some x))))) :=
        fun a b h ↦ Fin.ext (Fin.mk.inj h)
      have hcard : (Finset.univ.filter fun a : Fin Z_size ↦ (paths a).start = u).card ≤
          (Finset.univ.filter fun a ↦ (allPaths a).start = u).card := by
        calc (Finset.univ.filter fun a : Fin Z_size ↦ (paths a).start = u).card
            = ((Finset.univ.filter fun a : Fin Z_size ↦ (paths a).start = u).image
                (fun a ↦ (⟨a.1, lt_of_lt_of_le a.2 hfm⟩ :
                  Fin (∑ x, f none (some (some x)))))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun a ↦ (allPaths a).start = u).card := by
              refine Finset.card_le_card fun idx hidx ↦ ?_
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      exact hcard.trans (hsrc u)
    · intro v
      have hinj : Function.Injective (fun a : Fin Z_size ↦
          (⟨a.1, lt_of_lt_of_le a.2 hfm⟩ : Fin (∑ x, f none (some (some x))))) :=
        fun a b h ↦ Fin.ext (Fin.mk.inj h)
      have hcard : (Finset.univ.filter fun a : Fin Z_size ↦ (paths a).finish = v).card ≤
          (Finset.univ.filter fun a ↦ (allPaths a).finish = v).card := by
        calc (Finset.univ.filter fun a : Fin Z_size ↦ (paths a).finish = v).card
            = ((Finset.univ.filter fun a : Fin Z_size ↦ (paths a).finish = v).image
                (fun a ↦ (⟨a.1, lt_of_lt_of_le a.2 hfm⟩ :
                  Fin (∑ x, f none (some (some x)))))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun a ↦ (allPaths a).finish = v).card := by
              refine Finset.card_le_card fun idx hidx ↦ ?_
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
      exact hcard.trans (hsnk v)
  · -- Cut Case: sink-side Cstar ⊆ C is nonempty and satisfies |E^-(Cstar)| ≤ cutCapacity A < k
    left
    have hlt : N.cutCapacity A < Z_size := Nat.lt_of_not_ge hbig
    let Cstar : Finset V := C.filter fun x ↦ ∀ hx : x ∈ C, some (some ⟨x, hx⟩) ∉ A
    have hCstar_sub : Cstar ⊆ C := Finset.filter_subset _ _
    have hmemCstar : ∀ x (hx : x ∈ C), x ∈ Cstar ↔ some (some ⟨x, hx⟩) ∉ A := fun x hx ↦ by
      simp [Cstar, hx]
    have hA_none : none ∈ A := hA_min.1.1
    have hA_snk : some none ∉ A := hA_min.1.2
    -- Lower bound cutCapacity A by the 3 disjoint arc families
    have hcap_ge_snk : ∑ x ∈ C \ Cstar, (k.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k) x).card ≤
        N.cutCapacity A := by
      -- Compute directly via injection into A × (univ \ A)
      let f_emb : { x : V // x ∈ C \ Cstar } → Option (Option { y : V // y ∈ C }) :=
        fun x ↦ some (some ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩)
      have hf_inj : Function.Injective f_emb := fun a b h ↦ by
        simp only [f_emb, Option.some.injEq, Subtype.mk.injEq] at h
        exact Subtype.ext h
      have hf_mem : ∀ x : { y : V // y ∈ C \ Cstar }, f_emb x ∈ A := by
        intro x
        have hxC : x.1 ∈ C := (Finset.mem_sdiff.mp x.2).1
        have hxNS : x.1 ∉ Cstar := (Finset.mem_sdiff.mp x.2).2
        by_contra hnot
        exact hxNS ((hmemCstar x.1 hxC).mpr hnot)
      have hsnk_mem : (some none : Option (Option { y : V // y ∈ C })) ∈ Finset.univ \ A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hA_snk⟩
      calc ∑ x ∈ C \ Cstar, (k.1 + 1) * (WeightedDigraph.inEdgesAt (H.level k) x).card
          = ∑ x : { y : V // y ∈ C \ Cstar }, N.cap (f_emb x) (some none) := by
            rw [← Finset.sum_coe_sort (C \ Cstar)]
            rfl
        _ = ∑ u ∈ Finset.univ.image f_emb, N.cap u (some none) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
        _ ≤ ∑ u ∈ A, N.cap u (some none) := by
            refine Finset.sum_le_sum_of_subset fun u hu ↦ ?_
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
            exact hf_mem x
        _ ≤ ∑ u ∈ A, ∑ w ∈ Finset.univ \ A, N.cap u w :=
            Finset.sum_le_sum fun u _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hsnk_mem
    have hCstar_ne : Cstar.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sdiff_empty] at hcap_ge_snk
      omega
    -- Bound Gw.inCutSize Cstar ≤ N.cutCapacity A by partitioning inEdges Cstar
    have hcut_le : Gw.inCutSize Cstar ≤ N.cutCapacity A := by
      have hcard_eq : Gw.inCutSize Cstar = (Gw.inEdges Cstar).card := by
        rw [Gw.inCutSize_eq]
        exact WeightedDigraph.unweighted_edgeWeight_eq_card G hloop
          (fun e he ↦ (Gw.mem_edgeFinset e).mpr ((Gw.mem_inEdges Cstar e).mp he).1)
      rw [hcard_eq]
      let E_out : Finset (V × V) := (Gw.inEdges Cstar).filter fun e ↦ e.1 ∉ C
      let E_in : Finset (V × V) := (Gw.inEdges Cstar).filter fun e ↦ e.1 ∈ C
      have hpart : (Gw.inEdges Cstar).card = E_out.card + E_in.card := by
        have hunion : E_out ∪ E_in = Gw.inEdges Cstar := by
          ext e; simp only [E_out, E_in, Finset.mem_union, Finset.mem_filter]; tauto
        have hdisj : Disjoint E_out E_in :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      -- Bound E_out.card ≤ ∑ w ∈ univ \ A, N.cap none w
      have hEout_le : E_out.card ≤ ∑ w ∈ Finset.univ \ A, N.cap none w := by
        have hcov : E_out ⊆ Cstar.biUnion fun v ↦ criticalInEdges Gw H (k.1 + 1) v := by
          intro e he
          simp only [E_out, Finset.mem_filter, WeightedDigraph.mem_inEdges] at he
          refine Finset.mem_biUnion.mpr ⟨e.2, he.1.2.2, ?_⟩
          rw [mem_criticalInEdges]
          refine ⟨he.1.1, rfl, Or.inl ?_⟩
          rw [H.levelSCC_eq, WeightedDigraph.unweighted_digraph,
            sccOf_eq_of_mem_sccs (G := deleteEdges G (H.aboveEdges (k.1 + 1))) hC
              (hCstar_sub he.1.2.2)]
          exact he.2
        have h1 : E_out.card ≤ ∑ v ∈ Cstar, criticalInDeg Gw H (k.1 + 1) v := by
          calc E_out.card
              ≤ (Cstar.biUnion fun v ↦ criticalInEdges Gw H (k.1 + 1) v).card :=
                Finset.card_le_card hcov
            _ ≤ ∑ v ∈ Cstar, (criticalInEdges Gw H (k.1 + 1) v).card := Finset.card_biUnion_le
            _ = ∑ v ∈ Cstar, criticalInDeg Gw H (k.1 + 1) v := by
                refine Finset.sum_congr rfl fun v _ ↦ (criticalInDeg_eq Gw H (k.1 + 1) v).symm
        let g_emb : { v : V // v ∈ Cstar } → Option (Option { y : V // y ∈ C }) :=
          fun v ↦ some (some ⟨v.1, hCstar_sub v.2⟩)
        have hg_inj : Function.Injective g_emb := fun a b h ↦ by
          simp only [g_emb, Option.some.injEq, Subtype.mk.injEq] at h
          exact Subtype.ext h
        have hg_mem : ∀ v : { y : V // y ∈ Cstar }, g_emb v ∈ Finset.univ \ A := fun v ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hmemCstar v.1 (hCstar_sub v.2)).mp v.2⟩
        calc E_out.card
            ≤ ∑ v ∈ Cstar, criticalInDeg Gw H (k.1 + 1) v := h1
          _ = ∑ v : { y : V // y ∈ Cstar }, N.cap none (g_emb v) := by
              rw [← Finset.sum_coe_sort Cstar]
              rfl
          _ = ∑ w ∈ Finset.univ.image g_emb, N.cap none w := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
          _ ≤ ∑ w ∈ Finset.univ \ A, N.cap none w := by
              refine Finset.sum_le_sum_of_subset fun w hw ↦ ?_
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
              exact hg_mem v
      -- Bound E_in.card ≤ ∑ u ∈ A.erase none, ∑ w ∈ univ \ A, N.cap u w
      have hEin_le : E_in.card ≤ ∑ u ∈ A.erase none, ∑ w ∈ Finset.univ \ A, N.cap u w := by
        let pair_emb : E_in → (Option (Option { y : V // y ∈ C })) ×
            (Option (Option { y : V // y ∈ C })) := fun e ↦
          let he := Finset.mem_filter.mp e.2
          (some (some ⟨e.1.1, he.2⟩),
           some (some ⟨e.1.2, hCstar_sub ((Gw.mem_inEdges Cstar e.1).mp he.1).2.2⟩))
        have hp_inj : Function.Injective pair_emb := fun a b h ↦ by
          simp only [pair_emb, Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq] at h
          exact Subtype.ext (Prod.ext h.1 h.2)
        have hp_mem : ∀ e : E_in, pair_emb e ∈ (A.erase none) ×ˢ (Finset.univ \ A) := fun e ↦ by
          have he := Finset.mem_filter.mp e.2
          have hin := (Gw.mem_inEdges Cstar e.1).mp he.1
          refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨Option.some_ne_none _, ?_⟩,
            Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, (hmemCstar e.1.2 (hCstar_sub hin.2.2)).mp hin.2.2⟩⟩
          by_contra hnot
          exact hin.2.1 ((hmemCstar e.1.1 he.2).mpr hnot)
        have hp_cap : ∀ e : E_in, N.cap (pair_emb e).1 (pair_emb e).2 = 1 := fun e ↦ by
          have he := Finset.mem_filter.mp e.2
          have hadj : G.Adj e.1.1 e.1.2 := by
            simpa [Gw] using ((Gw.mem_inEdges Cstar e.1).mp he.1).1
          have hadjC : HC.Adj ⟨e.1.1, he.2⟩
              ⟨e.1.2, hCstar_sub ((Gw.mem_inEdges Cstar e.1).mp he.1).2.2⟩ := by
            simpa [HC, Gw] using hadj
          simp [pair_emb, N, packingNetwork, hadjC]
        calc E_in.card
            = ∑ _e : E_in, 1 := by simp
          _ = ∑ e : E_in, N.cap (pair_emb e).1 (pair_emb e).2 :=
              Finset.sum_congr rfl fun e _ ↦ (hp_cap e).symm
          _ = ∑ p ∈ Finset.univ.image pair_emb, N.cap p.1 p.2 := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ hp_inj h)]
          _ ≤ ∑ p ∈ (A.erase none) ×ˢ (Finset.univ \ A), N.cap p.1 p.2 := by
              refine Finset.sum_le_sum_of_subset fun p hp ↦ ?_
              obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
              exact hp_mem e
          _ = ∑ u ∈ A.erase none, ∑ w ∈ Finset.univ \ A, N.cap u w :=
              Finset.sum_product _ _ (fun p ↦ N.cap p.1 p.2)
      have hcut_split : N.cutCapacity A =
          (∑ w ∈ Finset.univ \ A, N.cap none w) +
          ∑ u ∈ A.erase none, ∑ w ∈ Finset.univ \ A, N.cap u w := by
        unfold Network.cutCapacity
        exact (Finset.add_sum_erase _ _ hA_none).symm
      omega
    exact ⟨Cstar, hCstar_sub, hCstar_ne, lt_of_lt_of_le (lt_of_le_of_lt hcut_le hlt) hZk⟩

end PackingFlowLemma

/-! ### Integral Demands, Integral Routings, and Expander Routing (`conj:ExpanderRouting`) -/

section ExpanderRouting

variable {V : Type*}

/-- An integral demand on `V` (`main.tex:451`): a finite multiset of ordered vertex pairs
represented by its multiplicity function `mult : V → V → ℕ`. -/
@[ext]
structure IntegralDemand (V : Type*) where
  /-- Multiplicity `D(u, v) ∈ ℕ` of ordered pair `(u, v)`. -/
  mult : V → V → ℕ

namespace IntegralDemand

/-- View an integral demand as a real-valued `Demand V`. -/
def toDemand (D : IntegralDemand V) : Demand V where
  val u v := (D.mult u v : ℝ)
  nonneg _ _ := Nat.cast_nonneg _

@[simp]
theorem toDemand_val (D : IntegralDemand V) (u v : V) : D.toDemand.val u v = (D.mult u v : ℝ) := by
  unfold toDemand; rfl

/-- Total number of demand pairs `|D| = ∑_{u, v} D(u, v)`. -/
def size [Fintype V] (D : IntegralDemand V) : ℕ :=
  ∑ u : V, ∑ v : V, D.mult u v

/-- Formula for `IntegralDemand.size`. -/
theorem size_eq [Fintype V] (D : IntegralDemand V) : D.size = ∑ u : V, ∑ v : V, D.mult u v := by
  unfold size; rfl

/-- An integral demand is `[G \ B]`-component-constrained if `D(u, v) = 0` whenever `u` and `v`
belong to different SCCs of `G \ B` (`main.tex:451`). -/
def IsComponentConstrained (G : Digraph V) (B : Finset (V × V)) (D : IntegralDemand V) : Prop :=
  D.toDemand.IsComponentConstrained G B

/-- Characterization of component-constrained integral demands. -/
theorem isComponentConstrained_iff (G : Digraph V) (B : Finset (V × V)) (D : IntegralDemand V) :
    D.IsComponentConstrained G B ↔ ∀ u v, ¬ SameSCC (deleteEdges G B) u v → D.mult u v = 0 := by
  unfold IsComponentConstrained
  rw [Demand.isComponentConstrained_iff]
  simp [Nat.cast_eq_zero]

/-- An integral demand is `d`-respecting if `∑_u (D(u, v) + D(v, u)) ≤ d(v)` for all `v`
(`main.tex:451`). -/
def IsRespecting [Fintype V] (d : V → ℝ) (D : IntegralDemand V) : Prop :=
  D.toDemand.IsRespecting d

/-- Characterization of `d`-respecting integral demands. -/
theorem isRespecting_iff [Fintype V] (d : V → ℝ) (D : IntegralDemand V) :
    D.IsRespecting d ↔ ∀ v : V, ∑ u : V, ((D.mult u v : ℝ) + (D.mult v u : ℝ)) ≤ d v := by
  unfold IsRespecting
  rw [Demand.isRespecting_iff]
  rfl

end IntegralDemand

/-- An integral routing `R` of an integral demand `D` in `G` (`main.tex:453`): assigns to every
demand copy `(u, v, idx)` (`idx : Fin (D.mult u v)`) a simple path from `u` to `v` in `G`. -/
@[ext]
structure IntegralRouting (G : Digraph V) (D : IntegralDemand V) where
  /-- Routing path for each copy of demand pair `(u, v)`. -/
  path : ∀ u v : V, Fin (D.mult u v) → SimplePath G
  /-- Each routing path starts at `u`. -/
  start_eq : ∀ u v idx, (path u v idx).start = u
  /-- Each routing path ends at `v`. -/
  finish_eq : ∀ u v idx, (path u v idx).finish = v

namespace IntegralRouting

/-- Number of routing paths in `R` traversing directed edge `(a, b)`. -/
def edgeLoad [Fintype V] [DecidableEq V] {G : Digraph V} {D : IntegralDemand V}
    (R : IntegralRouting G D) (a b : V) : ℕ :=
  ∑ u : V, ∑ v : V,
    (Finset.univ.filter fun idx : Fin (D.mult u v) ↦
      (a, b) ∈ pathArcs (R.path u v idx).vertices).card

/-- Formula for `IntegralRouting.edgeLoad`. -/
theorem edgeLoad_eq [Fintype V] [DecidableEq V] {G : Digraph V} {D : IntegralDemand V}
    (R : IntegralRouting G D) (a b : V) :
    R.edgeLoad a b = ∑ u : V, ∑ v : V,
      (Finset.univ.filter fun idx : Fin (D.mult u v) ↦
        (a, b) ∈ pathArcs (R.path u v idx).vertices).card := by
  unfold edgeLoad; rfl

/-- An integral routing has congestion at most `γ` if every edge of `G` carries at most `γ`
routing paths (`main.tex:453`). -/
def HasCongestion [Fintype V] [DecidableEq V] {G : Digraph V} {D : IntegralDemand V}
    (R : IntegralRouting G D) (γ : ℝ) : Prop :=
  ∀ a b : V, G.Adj a b → (R.edgeLoad a b : ℝ) ≤ γ

/-- Characterization of `IntegralRouting.HasCongestion`. -/
theorem hasCongestion_iff [Fintype V] [DecidableEq V] {G : Digraph V} {D : IntegralDemand V}
    (R : IntegralRouting G D) (γ : ℝ) :
    R.HasCongestion γ ↔ ∀ a b : V, G.Adj a b → (R.edgeLoad a b : ℝ) ≤ γ := by
  unfold HasCongestion; rfl

end IntegralRouting

/-- **Directed Expander Routing (`conj:ExpanderRouting`, `main.tex:455–462`)** parameterized by
the overhead function `κ : ℕ → ℝ`: if `E*` is `[G \ X]`-component-constrained `φ`-expanding
(`0 < φ ≤ 1`) in unweighted `G`, then any `[G \ X]`-component-constrained
`(α · deg^-_{E*})`-respecting integral demand (`α ≥ 1`) admits an integral routing in `G` with
congestion at most `κ(n) · α / φ`. -/
def DirectedExpanderRoutingProp.{u} (κ : ℕ → ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (E_star X : Finset (V × V)) (φ α : ℝ),
    0 < φ → φ ≤ 1 → 1 ≤ α →
    IsFlowExpanding (WeightedDigraph.unweighted G hloop) E_star X φ →
    ∀ D : IntegralDemand V,
      D.IsComponentConstrained G X →
      D.IsRespecting (fun v ↦ α * ((WeightedDigraph.unweighted G hloop).inDeg E_star v : ℝ)) →
      ∃ R : IntegralRouting G D, R.HasCongestion (κ (Fintype.card V) * α / φ)

/-- Apply `DirectedExpanderRoutingProp` to obtain an integral routing with congestion
`κ(n) · α / φ`. -/
theorem DirectedExpanderRoutingProp.route.{u} {κ : ℕ → ℝ}
    (hrout : DirectedExpanderRoutingProp.{u} κ)
    {V : Type u} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (E_star X : Finset (V × V)) (φ α : ℝ)
    (hφ_pos : 0 < φ) (hφ_le : φ ≤ 1) (hα_ge : 1 ≤ α)
    (hexp : IsFlowExpanding (WeightedDigraph.unweighted G hloop) E_star X φ)
    (D : IntegralDemand V) (hcc : D.IsComponentConstrained G X)
    (hresp : D.IsRespecting
      (fun v ↦ α * ((WeightedDigraph.unweighted G hloop).inDeg E_star v : ℝ))) :
    ∃ R : IntegralRouting G D, R.HasCongestion (κ (Fintype.card V) * α / φ) :=
  hrout G hloop E_star X φ α hφ_pos hφ_le hα_ge hexp D hcc hresp

/-- **Unconditional Raghavan–Thompson Randomized Rounding**: `DirectedExpanderRoutingProp` is
universally satisfied (under standard Lean axioms) with `κ(n) = 2 + 2 · ln(n² + 1)`, proved via
`Cslib.Probability.PMF.pi_sum_ge_le_exp` and a union bound over all edges of `G`. -/
theorem directedExpanderRouting_holds_log.{u} :
    DirectedExpanderRoutingProp.{u} (fun n ↦ 2 + 2 * Real.log ((n : ℝ) ^ 2 + 1)) := by
  intro V _ _ G _ hloop E_star X φ α hφ_pos hφ_le hα_ge hexp D hcc hresp
  classical
  let Gw := WeightedDigraph.unweighted G hloop
  have hGeq : Gw.digraph = G := WeightedDigraph.unweighted_digraph G hloop
  have hα_pos : 0 < α := by linarith
  -- Scale D by 1 / α to get a deg_{E*}-respecting demand and route fractionally with cong. 1/φ
  let D_scaled : Demand V :=
    ⟨fun u v ↦ (D.mult u v : ℝ) / α, fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (le_of_lt hα_pos)⟩
  have hDs_cc : D_scaled.IsComponentConstrained Gw.digraph X := by
    rw [hGeq, Demand.isComponentConstrained_iff]
    rw [IntegralDemand.isComponentConstrained_iff] at hcc
    intro u v hnot
    simp [D_scaled, hcc u v hnot]
  have hDs_resp : D_scaled.IsRespecting (fun v ↦ (Gw.deg E_star v : ℝ)) := by
    rw [Demand.isRespecting_iff]
    rw [IntegralDemand.isRespecting_iff] at hresp
    intro v
    have h1 := hresp v
    have hdeg_le : (Gw.inDeg E_star v : ℝ) ≤ (Gw.deg E_star v : ℝ) := by
      rw [Gw.deg_eq]; exact_mod_cast Nat.le_add_left _ _
    have hsum : (∑ u : V, (D_scaled.val u v + D_scaled.val v u)) =
        (∑ u : V, ((D.mult u v : ℝ) + (D.mult v u : ℝ))) / α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [D_scaled]; ring
    rw [hsum, div_le_iff₀ hα_pos]
    calc ∑ u : V, ((D.mult u v : ℝ) + (D.mult v u : ℝ))
        ≤ α * (Gw.inDeg E_star v : ℝ) := h1
      _ ≤ α * (Gw.deg E_star v : ℝ) := mul_le_mul_of_nonneg_left hdeg_le (le_of_lt hα_pos)
      _ = (Gw.deg E_star v : ℝ) * α := mul_comm _ _
  obtain ⟨R₀, hR₀_routes, hR₀_cong⟩ := (canRoute_iff _ _ _).mp (hexp.canRoute hDs_cc hDs_resp)
  -- Scale R₀ up by α to route D fractionally with congestion γ_frac = α / φ
  let γ_frac : ℝ := α / φ
  have hγ_ge1 : 1 ≤ γ_frac := by
    dsimp only [γ_frac]; rw [le_div_iff₀ hφ_pos]; linarith
  have : Fintype (SimplePath G) := Fintype.ofFinite _
  have : Fintype (SimplePath Gw.digraph) := Fintype.ofFinite _
  let toGw : SimplePath G ≃ SimplePath Gw.digraph :=
    { toFun := fun p ↦ p.lift (le_of_eq hGeq.symm)
      invFun := fun p ↦ p.lift (le_of_eq hGeq)
      left_inv := fun p ↦ by ext; simp
      right_inv := fun p ↦ by ext; simp }
  let R_frac : SimplePath G → ℝ := fun p ↦ α * R₀.val (toGw p)
  have hRf_nn : ∀ p, 0 ≤ R_frac p := fun p ↦ mul_nonneg (le_of_lt hα_pos) (R₀.nonneg (toGw p))
  have hRf_sum : ∀ u v : V,
      (∑ p : SimplePath G, if p.start = u ∧ p.finish = v then R_frac p else 0) =
        (D.mult u v : ℝ) := by
    intro u v
    have h := (Routing.routes_iff R₀ D_scaled).mp hR₀_routes u v
    rw [finsum_eq_sum_of_fintype] at h
    have h1 : (∑ p : SimplePath G, if p.start = u ∧ p.finish = v then R_frac p else 0) =
        α * ∑ q : SimplePath Gw.digraph,
          @ite ℝ (q.start = u ∧ q.finish = v) (Classical.propDecidable _) (R₀.val q) 0 := by
      rw [← Fintype.sum_equiv toGw
          (fun p : SimplePath G ↦
            @ite ℝ ((toGw p).start = u ∧ (toGw p).finish = v)
              (Classical.propDecidable _) (R₀.val (toGw p)) 0)
          (fun q : SimplePath Gw.digraph ↦
            @ite ℝ (q.start = u ∧ q.finish = v) (Classical.propDecidable _) (R₀.val q) 0)
          (fun _ ↦ rfl)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hst : (toGw p).start = p.start := by simp [toGw]
      have hfn : (toGw p).finish = p.finish := by simp [toGw]
      rw [hst, hfn]
      by_cases hp : p.start = u ∧ p.finish = v <;> simp [hp, R_frac]
    rw [h1, h]
    dsimp only [D_scaled]
    exact mul_div_cancel₀ _ (ne_of_gt hα_pos)
  have hRf_edge : ∀ a b : V, G.Adj a b →
      (∑ p : SimplePath G, if (a, b) ∈ pathArcs p.vertices then R_frac p else 0) ≤ γ_frac := by
    intro a b hab
    have hab' : Gw.digraph.Adj a b := by simpa [hGeq] using hab
    have h := (Routing.hasCongestion_iff Gw (1 / φ) R₀).mp hR₀_cong a b hab'
    rw [finsum_eq_sum_of_fintype] at h
    have hcap1 : (Gw.cap a b : ℝ) = 1 := by simp [Gw, hab]
    rw [hcap1, mul_one] at h
    have h1 : (∑ p : SimplePath G, if (a, b) ∈ pathArcs p.vertices then R_frac p else 0) =
        α * ∑ q : SimplePath Gw.digraph,
          @ite ℝ ((a, b) ∈ pathArcs q.vertices) (Classical.propDecidable _) (R₀.val q) 0 := by
      rw [← Fintype.sum_equiv toGw
          (fun p : SimplePath G ↦
            @ite ℝ ((a, b) ∈ pathArcs (toGw p).vertices)
              (Classical.propDecidable _) (R₀.val (toGw p)) 0)
          (fun q : SimplePath Gw.digraph ↦
            @ite ℝ ((a, b) ∈ pathArcs q.vertices) (Classical.propDecidable _) (R₀.val q) 0)
          (fun _ ↦ rfl)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hv : (toGw p).vertices = p.vertices := by simp [toGw]
      rw [hv]
      by_cases hp : (a, b) ∈ pathArcs p.vertices <;> simp [hp, R_frac]
    rw [h1]
    calc α * ∑ q : SimplePath Gw.digraph,
            @ite ℝ ((a, b) ∈ pathArcs q.vertices) (Classical.propDecidable _) (R₀.val q) 0
        ≤ α * (1 / φ) := mul_le_mul_of_nonneg_left h (le_of_lt hα_pos)
      _ = γ_frac := by dsimp only [γ_frac]; ring
  -- Index type of all individual demand copies: ι = Σ (uv : V × V), Fin (D.mult uv.1 uv.2)
  let ι := Σ uv : V × V, Fin (D.mult uv.1 uv.2)
  -- For each copy ⟨(u, v), idx⟩, draw a path p from u to v with probability R_frac p / D.mult u v
  let pathPMF (i : ι) : PMF (SimplePath G) :=
    PMF.ofFintype
      (fun p : SimplePath G ↦
        if p.start = i.1.1 ∧ p.finish = i.1.2 then
          ENNReal.ofReal (R_frac p / (D.mult i.1.1 i.1.2 : ℝ))
        else 0)
      (by
        have hpos : 0 < (D.mult i.1.1 i.1.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2.2)
        have hnn : ∀ p : SimplePath G,
            0 ≤ if p.start = i.1.1 ∧ p.finish = i.1.2 then
              R_frac p / (D.mult i.1.1 i.1.2 : ℝ) else 0 := fun p ↦ by
          split_ifs <;> [exact div_nonneg (hRf_nn p) (le_of_lt hpos); exact le_rfl]
        have hrew : (∑ p : SimplePath G,
              if p.start = i.1.1 ∧ p.finish = i.1.2 then
                ENNReal.ofReal (R_frac p / (D.mult i.1.1 i.1.2 : ℝ)) else 0) =
            ∑ p : SimplePath G, ENNReal.ofReal
              (if p.start = i.1.1 ∧ p.finish = i.1.2 then
                R_frac p / (D.mult i.1.1 i.1.2 : ℝ) else 0) :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [hrew, ← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hnn p]
        have hsum1 : (∑ p : SimplePath G,
              if p.start = i.1.1 ∧ p.finish = i.1.2 then
                R_frac p / (D.mult i.1.1 i.1.2 : ℝ) else 0) = 1 := by
          have h2 : (∑ p : SimplePath G,
                if p.start = i.1.1 ∧ p.finish = i.1.2 then
                  R_frac p / (D.mult i.1.1 i.1.2 : ℝ) else 0) =
              (∑ p : SimplePath G, if p.start = i.1.1 ∧ p.finish = i.1.2 then R_frac p else 0) /
                (D.mult i.1.1 i.1.2 : ℝ) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
          rw [h2, hRf_sum i.1.1 i.1.2, div_self (ne_of_gt hpos)]
        rw [hsum1, ENNReal.ofReal_one])
  have hsupp_ends : ∀ (i : ι) (p : SimplePath G),
      p ∈ (pathPMF i).support → p.start = i.1.1 ∧ p.finish = i.1.2 := by
    intro i p hp
    rw [PMF.mem_support_iff] at hp
    by_contra hnot
    exact hp (by simp [pathPMF, hnot])
  let jointP : PMF (ι → SimplePath G) := Cslib.Probability.PMF.pi pathPMF
  let thresh : ℝ := (2 + 2 * Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * α / φ
  -- Prove 1 / 2 ≤ Real.log 2 from add_one_le_exp (-(1 / 2))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at h3
      linarith
    have h3 := Real.log_le_log hexp_pos h2
    rwa [Real.log_exp] at h3
  have hlog2_pos : 0 < Real.log 2 := by linarith
  -- For each edge e ∈ Gw.edgeFinset, Pr[load(e) ≥ thresh] ≤ 1 / (n² + 1) via Chernoff
  let badEdge (e : V × V) : Set (ι → SimplePath G) :=
    { ω | thresh ≤ ∑ i : ι, if e ∈ pathArcs (ω i).vertices then (1 : ℝ) else 0 }
  have hbad_prob : ∀ e ∈ Gw.edgeFinset,
      (jointP.toOuterMeasure (badEdge e)).toReal ≤ ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ := by
    intro e he
    have hadj : G.Adj e.1 e.2 := by simpa [Gw] using (Gw.mem_edgeFinset e).mp he
    let score : ι → SimplePath G → ℝ := fun _ p ↦ if e ∈ pathArcs p.vertices then 1 else 0
    have hscore : ∀ i p, p ∈ (pathPMF i).support → score i p ∈ Set.Icc (0 : ℝ) 1 := fun _ p _ ↦ by
      dsimp only [score]; split_ifs <;> simp
    have hchern := pi_sum_ge_le_exp pathPMF score hscore (le_of_lt hlog2_pos) thresh
    -- Bound expected edge load μ ≤ γ_frac
    have hmean_le : (∑ i : ι, ∑ p : SimplePath G, (pathPMF i p).toReal * score i p) ≤ γ_frac := by
      have hcoord : ∀ i : ι,
          (∑ p : SimplePath G, (pathPMF i p).toReal * score i p) =
            (∑ p : SimplePath G,
              if p.start = i.1.1 ∧ p.finish = i.1.2 ∧ e ∈ pathArcs p.vertices then
                R_frac p else 0) / (D.mult i.1.1 i.1.2 : ℝ) := by
        intro i
        have hpos : 0 < (D.mult i.1.1 i.1.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2.2)
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [pathPMF, score, PMF.ofFintype_apply]
        by_cases h1 : p.start = i.1.1 ∧ p.finish = i.1.2
        · by_cases h2 : e ∈ pathArcs p.vertices
          · have hnn : 0 ≤ R_frac p / (D.mult i.1.1 i.1.2 : ℝ) :=
              div_nonneg (hRf_nn p) (le_of_lt hpos)
            simp [h1.1, h1.2, h2, ENNReal.toReal_ofReal hnn]
          · simp [h1.1, h1.2, h2]
        · have h12 : ¬ (p.start = i.1.1 ∧ p.finish = i.1.2 ∧ e ∈ pathArcs p.vertices) :=
            fun h ↦ h1 ⟨h.1, h.2.1⟩
          simp [h1, h12]
      simp_rw [hcoord]
      have hsig : (∑ i : ι,
            (∑ p : SimplePath G,
              if p.start = i.1.1 ∧ p.finish = i.1.2 ∧ e ∈ pathArcs p.vertices then
                R_frac p else 0) / (D.mult i.1.1 i.1.2 : ℝ)) =
          ∑ uv : V × V, ∑ _idx : Fin (D.mult uv.1 uv.2),
            (∑ p : SimplePath G,
              if p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices then
                R_frac p else 0) / (D.mult uv.1 uv.2 : ℝ) :=
        Fintype.sum_sigma _
      rw [hsig]
      have hcancel : ∀ uv : V × V,
          (∑ _idx : Fin (D.mult uv.1 uv.2),
            (∑ p : SimplePath G,
              if p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices then
                R_frac p else 0) / (D.mult uv.1 uv.2 : ℝ)) ≤
          ∑ p : SimplePath G,
            if p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices then
              R_frac p else 0 := by
        intro uv
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        by_cases h0 : D.mult uv.1 uv.2 = 0
        · simp only [h0, Nat.cast_zero, zero_mul]
          exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hRf_nn p; exact le_rfl]
        · have hne : (D.mult uv.1 uv.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          rw [mul_div_cancel₀ _ hne]
      calc ∑ uv : V × V, ∑ _idx : Fin (D.mult uv.1 uv.2),
              (∑ p : SimplePath G,
                if p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices then
                  R_frac p else 0) / (D.mult uv.1 uv.2 : ℝ)
          ≤ ∑ uv : V × V, ∑ p : SimplePath G,
              if p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices then
                R_frac p else 0 := Finset.sum_le_sum fun uv _ ↦ hcancel uv
        _ = ∑ p : SimplePath G, ∑ uv : V × V,
              if p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices then
                R_frac p else 0 := Finset.sum_comm
        _ = ∑ p : SimplePath G, if e ∈ pathArcs p.vertices then R_frac p else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_eq_single (p.start, p.finish)]
            · simp
            · intro uv _ hne
              have hc : ¬ (p.start = uv.1 ∧ p.finish = uv.2 ∧ e ∈ pathArcs p.vertices) :=
                fun h ↦ hne (Prod.ext h.1.symm h.2.1.symm)
              simp [hc]
            · intro habs; exact absurd (Finset.mem_univ _) habs
        _ ≤ γ_frac := hRf_edge e.1 e.2 hadj
    have hexp_le : Real.exp (-Real.log 2 * thresh +
          (∑ i : ι, ∑ p : SimplePath G, (pathPMF i p).toReal * score i p) *
            (Real.exp (Real.log 2) - 1)) ≤ ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ := by
      have harg_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 + 1 := by positivity
      have hlog_nn : 0 ≤ Real.log ((Fintype.card V : ℝ) ^ 2 + 1) :=
        Real.log_nonneg (by nlinarith [sq_nonneg (Fintype.card V : ℝ)])
      have h21 : Real.exp (Real.log 2) - 1 = 1 := by rw [Real.exp_log (by norm_num)]; ring
      rw [h21, mul_one]
      have hthresh_eq : thresh = (2 + 2 * Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * γ_frac := by
        dsimp only [thresh, γ_frac]; ring
      have hle_neg : -Real.log 2 * thresh +
            (∑ i : ι, ∑ p : SimplePath G, (pathPMF i p).toReal * score i p) ≤
          -Real.log ((Fintype.card V : ℝ) ^ 2 + 1) := by
        rw [hthresh_eq]
        have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
        have h1a : 1 + Real.log ((Fintype.card V : ℝ) ^ 2 + 1) ≤
            (2 * Real.log 2) * (1 + Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) := by nlinarith
        have h2 : γ_frac + Real.log ((Fintype.card V : ℝ) ^ 2 + 1) ≤
            (1 + Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * γ_frac := by nlinarith
        have h3 : (1 + Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * γ_frac ≤
            (2 * Real.log 2) * (1 + Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * γ_frac := by
          nlinarith
        have hring : Real.log 2 * ((2 + 2 * Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * γ_frac) =
            (2 * Real.log 2) * (1 + Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) * γ_frac := by ring
        linarith
      calc Real.exp (-Real.log 2 * thresh +
              ∑ i : ι, ∑ p : SimplePath G, (pathPMF i p).toReal * score i p)
          ≤ Real.exp (-Real.log ((Fintype.card V : ℝ) ^ 2 + 1)) := Real.exp_le_exp.mpr hle_neg
        _ = ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log harg_pos]
    exact hchern.trans hexp_le
  -- Union bound over all edges e ∈ Gw.edgeFinset
  let badAll : Set (ι → SimplePath G) := ⋃ e ∈ Gw.edgeFinset, badEdge e
  have hbadAll_lt1 : (jointP.toOuterMeasure badAll).toReal < 1 := by
    have hunion_enn : jointP.toOuterMeasure badAll ≤
        ∑ e ∈ Gw.edgeFinset, jointP.toOuterMeasure (badEdge e) := by
      have haux : ∀ S : Finset (V × V),
          jointP.toOuterMeasure (⋃ e ∈ S, badEdge e) ≤
            ∑ e ∈ S, jointP.toOuterMeasure (badEdge e) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)
      exact haux Gw.edgeFinset
    have hunion_real : (jointP.toOuterMeasure badAll).toReal ≤
        ∑ e ∈ Gw.edgeFinset, (jointP.toOuterMeasure (badEdge e)).toReal := by
      have hne : (∑ e ∈ Gw.edgeFinset, jointP.toOuterMeasure (badEdge e)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun e _ ↦ toOuterMeasure_ne_top _ _
      calc (jointP.toOuterMeasure badAll).toReal
          ≤ (∑ e ∈ Gw.edgeFinset, jointP.toOuterMeasure (badEdge e)).toReal :=
            ENNReal.toReal_mono hne hunion_enn
        _ = ∑ e ∈ Gw.edgeFinset, (jointP.toOuterMeasure (badEdge e)).toReal :=
            ENNReal.toReal_sum fun e _ ↦ toOuterMeasure_ne_top _ _
    have hcard_le : (Gw.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      have h1 : Gw.edgeFinset.card ≤ (Finset.univ : Finset (V × V)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_prod] at h1
      have h2 : (Gw.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
        exact_mod_cast h1
      linarith [sq (Fintype.card V : ℝ)]
    have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 + 1 := by positivity
    calc (jointP.toOuterMeasure badAll).toReal
        ≤ ∑ e ∈ Gw.edgeFinset, (jointP.toOuterMeasure (badEdge e)).toReal := hunion_real
      _ ≤ ∑ _e ∈ Gw.edgeFinset, ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ :=
          Finset.sum_le_sum hbad_prob
      _ = (Gw.edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ := by simp
      _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ < ((Fintype.card V : ℝ) ^ 2 + 1) * ((Fintype.card V : ℝ) ^ 2 + 1)⁻¹ :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hden_pos)
  -- Therefore badAllᶜ has positive probability, yielding an outcome ω ∈ jointP.support
  have hgood_pos : 0 < (jointP.toOuterMeasure badAllᶜ).toReal := by
    have := toOuterMeasure_toReal_add_compl jointP badAll
    linarith
  obtain ⟨ω, hω_good, hω_supp⟩ := (toOuterMeasure_toReal_pos_iff jointP badAllᶜ).mp hgood_pos
  have hω_coord : ∀ i : ι, ω i ∈ (pathPMF i).support :=
    (mem_support_pi_iff pathPMF ω).mp hω_supp
  let R : IntegralRouting G D :=
    { path := fun u v idx ↦ ω ⟨(u, v), idx⟩
      start_eq := fun u v idx ↦ (hsupp_ends ⟨(u, v), idx⟩ _ (hω_coord ⟨(u, v), idx⟩)).1
      finish_eq := fun u v idx ↦ (hsupp_ends ⟨(u, v), idx⟩ _ (hω_coord ⟨(u, v), idx⟩)).2 }
  refine ⟨R, ?_⟩
  rw [IntegralRouting.hasCongestion_iff]
  intro a b hab
  have he : (a, b) ∈ Gw.edgeFinset := (Gw.mem_edgeFinset (a, b)).mpr (by simpa [hGeq] using hab)
  have hnot_bad : ω ∉ badEdge (a, b) := fun hm ↦
    hω_good (Set.mem_biUnion he hm)
  have hlt : (∑ i : ι, if (a, b) ∈ pathArcs (ω i).vertices then (1 : ℝ) else 0) < thresh :=
    lt_of_not_ge hnot_bad
  have hload_eq : (R.edgeLoad a b : ℝ) =
      ∑ i : ι, if (a, b) ∈ pathArcs (ω i).vertices then (1 : ℝ) else 0 := by
    rw [R.edgeLoad_eq, Fintype.sum_sigma, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ by split_ifs <;> simp
  rw [hload_eq]
  exact le_of_lt hlt

end ExpanderRouting

end Papers.arxiv_2512_05300
