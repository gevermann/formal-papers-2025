module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiu Yuan, Youhuan Li, Lei Zou, Linglin
   Yang, "ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs", arXiv:2502.16506,
   https://arxiv.org/abs/2502.16506. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
public import Papers.arxiv_2502_16506.SplitGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup

/-!
# Edge-Cancellation Augmentation, Path Extraction, and Completeness

This module establishes the augmentation, path-extraction, and single-query completeness theorems
for Section 4 (`sec:splitgraph`, `main.tex:321-330`) and Appendix A (`main.tex:643-646`) of
*ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs* (`arXiv:2502.16506`):

* Soundness of sequential edge-cancellation augmentation `augmentEdges F π` (`main.tex:643`),
  preserving `IsUnitVertexFlow` and incrementing `flowValue` by `1`.
* Constructive path extraction `extractPathsOfList` / `extractPaths` (`main.tex:646`) returning
  `flowValue s F` distinct, pairwise internally vertex-disjoint simple `s`–`t` paths.
* Augmenting-path characterizations `exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ`
  and `exists_collapsedSplitDigraph_dipath_iff_hasKDisjointPaths_succ`, plus the Menger
  vertex-cut bridge `hasKDisjointPaths_iff_forall_isVertexCut`.
-/

public section

namespace Papers.arxiv_2502_16506

open Cslib.Algorithms.Lean.MaxFlow

section Augmentation

variable {V : Type*} [DecidableEq V]

/-- Skew-symmetric integer indicator of an edge set `F`: `+1` if `(u, v) ∈ F`, `-1` if
`(v, u) ∈ F`, and `0` if neither (assuming no antiparallel pairs). -/
private def skew (F : Finset (V × V)) (u v : V) : ℤ :=
  (if (u, v) ∈ F then (1 : ℤ) else 0) - (if (v, u) ∈ F then (1 : ℤ) else 0)

private def NoAntiparallel (F : Finset (V × V)) : Prop :=
  ∀ ⦃u v : V⦄, (u, v) ∈ F → (v, u) ∉ F

private def NoSelfLoop (F : Finset (V × V)) : Prop :=
  ∀ u : V, (u, u) ∉ F

private def ToggleBudget (F : Finset (V × V)) (l : List (V × V)) : Prop :=
  ∀ u v : V,
    (skew F u v = 1 → l.count (u, v) = 0 ∧ l.count (v, u) ≤ 2) ∧
    (skew F u v = 0 → l.count (u, v) ≤ 1)

private theorem skew_symm (F : Finset (V × V)) (u v : V) :
    skew F v u = -skew F u v := by
  simp only [skew]
  omega

private theorem skew_eq_one_iff {F : Finset (V × V)} (hno : NoAntiparallel F) (u v : V) :
    skew F u v = 1 ↔ (u, v) ∈ F := by
  simp only [skew]
  by_cases huv : (u, v) ∈ F
  · have hvu : (v, u) ∉ F := hno huv
    simp [huv, hvu]
  · by_cases hvu : (v, u) ∈ F <;> simp [huv, hvu]

private theorem skew_eq_neg_one_iff {F : Finset (V × V)} (hno : NoAntiparallel F) (u v : V) :
    skew F u v = -1 ↔ (v, u) ∈ F := by
  rw [← skew_eq_one_iff hno v u, skew_symm]
  omega

private theorem skew_eq_zero_iff {F : Finset (V × V)} (hno : NoAntiparallel F) (u v : V) :
    skew F u v = 0 ↔ (u, v) ∉ F ∧ (v, u) ∉ F := by
  simp only [skew]
  by_cases huv : (u, v) ∈ F
  · have hvu : (v, u) ∉ F := hno huv
    simp [huv, hvu]
  · by_cases hvu : (v, u) ∈ F <;> simp [huv, hvu]

private theorem toggleEdge_step {F : Finset (V × V)} (hno : NoAntiparallel F)
    (hnl : NoSelfLoop F) {a b : V} (hab : a ≠ b) (hnot : (a, b) ∉ F) :
    NoAntiparallel (toggleEdge F a b) ∧ NoSelfLoop (toggleEdge F a b) ∧
    ∀ u v : V, skew (toggleEdge F a b) u v =
      skew F u v + (if u = a ∧ v = b then 1 else 0) - (if u = b ∧ v = a then 1 else 0) := by
  by_cases hba : (b, a) ∈ F
  · rw [toggleEdge_of_mem hba]
    refine ⟨fun u v h1 h2 => hno (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2),
      fun u hu => hnl u (Finset.mem_of_mem_erase hu), fun u v => ?_⟩
    simp only [skew, Finset.mem_erase]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hab, hab.symm, hnot, hba]
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hab, hab.symm, hnot, hba]
      · have hne1 : ¬ (u = b ∧ v = a) := h2
        have hne2 : ¬ (v = b ∧ u = a) := fun ⟨hv, hu⟩ => h1 ⟨hu, hv⟩
        simp [hne1, hne2, h1]
  · rw [toggleEdge_of_not_mem hba]
    refine ⟨fun u v h1 h2 => ?_, fun u hu => ?_, fun u v => ?_⟩
    · simp only [Finset.mem_insert, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · rcases h2 with ⟨hEq, _⟩ | h2'
        · exact hab hEq.symm
        · exact hba h2'
      · rcases h2 with ⟨rfl, rfl⟩ | h2'
        · exact hba h1'
        · exact hno h1' h2'
    · simp only [Finset.mem_insert, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, hEq⟩ | hu'
      · exact hab hEq
      · exact hnl u hu'
    · simp only [skew, Finset.mem_insert, Prod.mk.injEq]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hab, hab.symm, hnot, hba]
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          simp [hab, hab.symm, hnot, hba]
        · have hne2 : ¬ (v = a ∧ u = b) := fun ⟨hv, hu⟩ => h2 ⟨hu, hv⟩
          simp [h1, h2, hne2]

private theorem foldl_toggleEdge_spec :
    ∀ (l : List (V × V)) (F : Finset (V × V)),
      NoAntiparallel F → NoSelfLoop F → (∀ e ∈ l, e.1 ≠ e.2) → ToggleBudget F l →
      let F' := l.foldl (fun acc e => toggleEdge acc e.1 e.2) F
      NoAntiparallel F' ∧ NoSelfLoop F' ∧
      ∀ u v : V, skew F' u v = skew F u v + (l.count (u, v) : ℤ) - (l.count (v, u) : ℤ)
  | [], F, hno, hnl, _, _ => by
    refine ⟨hno, hnl, fun u v => by simp⟩
  | (a, b) :: rest, F, hno, hnl, hne, hbud => by
    have hab : a ≠ b := hne (a, b) List.mem_cons_self
    have hnot : (a, b) ∉ F := by
      intro habF
      have hc := (hbud a b).1 ((skew_eq_one_iff hno a b).mpr habF)
      simp at hc
    obtain ⟨hno1, hnl1, hskew1⟩ := toggleEdge_step hno hnl hab hnot
    have hbud1 : ToggleBudget (toggleEdge F a b) rest := by
      intro u v
      have hcu : ((a, b) :: rest).count (u, v) =
          (if (a, b) == (u, v) then 1 else 0) + rest.count (u, v) := by
        rw [List.count_cons, add_comm]
      have hcv : ((a, b) :: rest).count (v, u) =
          (if (a, b) == (v, u) then 1 else 0) + rest.count (v, u) := by
        rw [List.count_cons, add_comm]
      by_cases h1 : u = a ∧ v = b
      · rcases h1 with ⟨rfl, rfl⟩
        have hba_cnt : ((u, v) :: rest).count (u, v) = 1 + rest.count (u, v) := by
          rw [List.count_cons_self, add_comm]
        have hab_cnt : ((u, v) :: rest).count (v, u) = rest.count (v, u) :=
          List.count_cons_of_ne (fun h => hab (Prod.mk.inj h).1)
        have hs1 := hskew1 u v
        simp only [true_and, ↓reduceIte, hab, false_and, sub_zero] at hs1
        by_cases hba : (v, u) ∈ F
        · have hsF : skew F v u = 1 := (skew_eq_one_iff hno v u).mpr hba
          have hsF' : skew F u v = -1 := by rw [skew_symm, hsF]
          have hb := (hbud v u).1 hsF
          rw [hs1, hsF']
          simp only [neg_add_cancel]
          refine ⟨fun h => by omega, fun _ => by omega⟩
        · have hsF : skew F u v = 0 := (skew_eq_zero_iff hno u v).mpr ⟨hnot, hba⟩
          have hsF' : skew F v u = 0 := by rw [skew_symm, hsF]; rfl
          have hb1 := (hbud u v).2 hsF
          have hb2 := (hbud v u).2 hsF'
          rw [hs1, hsF]
          simp only [zero_add]
          refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by omega⟩
      · by_cases h2 : u = b ∧ v = a
        · rcases h2 with ⟨rfl, rfl⟩
          have hba_cnt : ((v, u) :: rest).count (v, u) = 1 + rest.count (v, u) := by
            rw [List.count_cons_self, add_comm]
          have hab_cnt : ((v, u) :: rest).count (u, v) = rest.count (u, v) :=
            List.count_cons_of_ne (fun h => hab (Prod.mk.inj h).1)
          have hs1 := hskew1 u v
          simp only [hab.symm, false_and, ↓reduceIte, add_zero, true_and] at hs1
          by_cases hba : (u, v) ∈ F
          · have hsF : skew F u v = 1 := (skew_eq_one_iff hno u v).mpr hba
            have hb := (hbud u v).1 hsF
            rw [hs1, hsF]
            simp only [sub_self]
            refine ⟨fun h => by omega, fun _ => by omega⟩
          · have hsF : skew F u v = 0 := (skew_eq_zero_iff hno u v).mpr ⟨hba, hnot⟩
            rw [hs1, hsF]
            simp only [zero_sub]
            refine ⟨fun h => by omega, fun h => by omega⟩
        · have hs1 := hskew1 u v
          simp only [h1, ↓reduceIte, add_zero, h2, sub_zero] at hs1
          have hne_uv : (a, b) ≠ (u, v) := fun h =>
            h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
          have hne_vu : (a, b) ≠ (v, u) := fun h =>
            h2 ⟨(Prod.mk.inj h).2.symm, (Prod.mk.inj h).1.symm⟩
          have hcu' : ((a, b) :: rest).count (u, v) = rest.count (u, v) :=
            List.count_cons_of_ne hne_uv
          have hcv' : ((a, b) :: rest).count (v, u) = rest.count (v, u) :=
            List.count_cons_of_ne hne_vu
          rw [hs1, ← hcu', ← hcv']
          exact hbud u v
    have hne' : ∀ e ∈ rest, e.1 ≠ e.2 := fun e he => hne e (List.mem_cons_of_mem _ he)
    obtain ⟨hno', hnl', hskew'⟩ :=
      foldl_toggleEdge_spec rest (toggleEdge F a b) hno1 hnl1 hne' hbud1
    refine ⟨hno', hnl', fun u v => ?_⟩
    simp only [List.foldl_cons]
    rw [hskew' u v, hskew1 u v]
    by_cases h1 : u = a ∧ v = b
    · rcases h1 with ⟨rfl, rfl⟩
      rw [List.count_cons_self, List.count_cons_of_ne (fun h => hab (Prod.mk.inj h).1)]
      simp [hab]
      omega
    · by_cases h2 : u = b ∧ v = a
      · rcases h2 with ⟨rfl, rfl⟩
        rw [List.count_cons_of_ne (fun h => hab (Prod.mk.inj h).1), List.count_cons_self]
        simp [hab.symm]
        omega
      · have hne_uv : (a, b) ≠ (u, v) := fun h =>
          h1 ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        have hne_vu : (a, b) ≠ (v, u) := fun h =>
          h2 ⟨(Prod.mk.inj h).2.symm, (Prod.mk.inj h).1.symm⟩
        rw [List.count_cons_of_ne hne_uv, List.count_cons_of_ne hne_vu]
        simp [h1, h2]

private def crossFilter (e : SplitVertex V × SplitVertex V) : Option (V × V) :=
  match crossStep e with
  | some (a, b) => if a ≠ b then some (a, b) else none
  | none => none

private theorem count_crossArcs_list :
    ∀ (l : List (SplitVertex V × SplitVertex V)), l.Nodup → ∀ (u v : V), u ≠ v →
      (l.filterMap crossFilter).count (u, v) =
      (if (.outV u, .inV v) ∈ l then 1 else 0) + (if (.inV u, .outV v) ∈ l then 1 else 0)
  | [], _, _, _, _ => by simp
  | e :: rest, hnd, u, v, huv => by
    obtain ⟨he, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := count_crossArcs_list rest hnd' u v huv
    rcases e with ⟨x, y⟩
    cases x <;> cases y
    · rename_i a b
      have hcf : crossFilter (.inV a, .inV b) = none := rfl
      rw [List.filterMap_cons, hcf]
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_and, false_or]
      exact ih
    · rename_i a b
      rw [List.filterMap_cons]
      by_cases hab : a = b
      · subst hab
        have hcf : crossFilter (.inV a, .outV a) = none := by simp [crossFilter]
        rw [hcf]
        simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
          SplitVertex.inV.injEq, SplitVertex.outV.injEq]
        have hne : ¬ (u = a ∧ v = a) := fun ⟨h1, h2⟩ => huv (h1.trans h2.symm)
        simp only [hne, false_or]
        exact ih
      · have hcf : crossFilter (.inV a, .outV b) = some (a, b) := by
          simp [crossFilter, hab]
        rw [hcf]
        simp only [List.count_cons, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and,
          false_or, SplitVertex.inV.injEq, SplitVertex.outV.injEq]
        rw [ih]
        by_cases h1 : u = a ∧ v = b
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [beq_self_eq_true, ↓reduceIte, true_and, true_or]
          have hnot : (SplitVertex.inV u, SplitVertex.outV v) ∉ rest := he
          simp [hnot]
        · have hbeq : ((a, b) == (u, v)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
            intro ⟨h1', h2'⟩
            exact h1 ⟨h1'.symm, h2'.symm⟩
          have h1' : ¬ (u = a ∧ v = b) := h1
          simp [hbeq, h1']
    · rename_i a b
      rw [List.filterMap_cons]
      by_cases hab : a = b
      · subst hab
        have hcf : crossFilter (.outV a, .inV a) = none := by simp [crossFilter]
        rw [hcf]
        simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
          SplitVertex.inV.injEq, SplitVertex.outV.injEq]
        have hne : ¬ (u = a ∧ v = a) := fun ⟨h1, h2⟩ => huv (h1.trans h2.symm)
        simp only [hne, false_or]
        exact ih
      · have hcf : crossFilter (.outV a, .inV b) = some (a, b) := by
          simp [crossFilter, hab]
        rw [hcf]
        simp only [List.count_cons, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and,
          false_or, SplitVertex.inV.injEq, SplitVertex.outV.injEq]
        rw [ih]
        by_cases h1 : u = a ∧ v = b
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [beq_self_eq_true, ↓reduceIte, true_and, true_or]
          have hnot : (SplitVertex.outV u, SplitVertex.inV v) ∉ rest := he
          simp [hnot]
          omega
        · have hbeq : ((a, b) == (u, v)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
            intro ⟨h1', h2'⟩
            exact h1 ⟨h1'.symm, h2'.symm⟩
          have h1' : ¬ (u = a ∧ v = b) := h1
          simp [hbeq, h1']
    · rename_i a b
      have hcf : crossFilter (.outV a, .outV b) = none := rfl
      rw [List.filterMap_cons, hcf]
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_and, false_or]
      exact ih

private theorem count_crossArcs_diag (π : List (SplitVertex V)) (u : V) :
    (crossArcs π).count (u, u) = 0 :=
  List.count_eq_zero.mpr fun h => crossArcs_ne h rfl

private theorem toggleBudget_crossArcs {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {π : List (SplitVertex V)}
    (hnd : π.Nodup) (hch : π.IsChain (fullSplitDigraph G s t F).Adj) :
    ToggleBudget F (crossArcs π) := by
  have hndA : (pathArcs π).Nodup := nodup_pathArcs hnd
  have hall := forall_mem_pathArcs_iff_isChain.mpr hch
  intro u v
  by_cases huv : u = v
  · subst huv
    have hnl : (u, u) ∉ F := fun h => (hF.mem_adj h).1 rfl
    have hs0 : skew F u u = 0 := by simp [skew]
    rw [hs0, count_crossArcs_diag]
    exact ⟨fun h => by omega, fun _ => Nat.zero_le _⟩
  · have hcu := count_crossArcs_list (pathArcs π) hndA u v huv
    have hcv := count_crossArcs_list (pathArcs π) hndA v u (Ne.symm huv)
    change (crossArcs π).count (u, v) = _ at hcu
    change (crossArcs π).count (v, u) = _ at hcv
    constructor
    · intro hs1
      have huvF : (u, v) ∈ F := (skew_eq_one_iff hF.no_antiparallel u v).mp hs1
      have hvuF : (v, u) ∉ F := hF.no_antiparallel huvF
      have h1 : (SplitVertex.outV u, SplitVertex.inV v) ∉ pathArcs π := fun h => by
        have hadj := hall _ h
        simp [fullSplitDigraph_adj_outV_inV, huv, huvF] at hadj
      have h2 : (SplitVertex.inV u, SplitVertex.outV v) ∉ pathArcs π := fun h => by
        have hadj := hall _ h
        simp [fullSplitDigraph_adj_inV_outV, huv, hvuF] at hadj
      rw [hcu, hcv]
      simp only [h1, h2, ↓reduceIte, add_zero]
      exact ⟨trivial, by split_ifs <;> omega⟩
    · intro hs0
      obtain ⟨huvF, hvuF⟩ := (skew_eq_zero_iff hF.no_antiparallel u v).mp hs0
      have h2 : (SplitVertex.inV u, SplitVertex.outV v) ∉ pathArcs π := fun h => by
        have hadj := hall _ h
        simp [fullSplitDigraph_adj_inV_outV, huv, hvuF] at hadj
      rw [hcu]
      simp only [h2, ↓reduceIte, add_zero]
      split_ifs <;> omega

section FiniteAugment

variable [Fintype V]

/-- Projected antiparallel-cancelled edge set of a flow on `unitSplitNetwork G s t`. -/
private def cancelEdges {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) : Finset (V × V) :=
  Finset.univ.filter fun e => f (.outV e.1) (.inV e.2) = 1 ∧ f (.outV e.2) (.inV e.1) = 0

private theorem flow_le_one {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) (x y : SplitVertex V) : f x y ≤ 1 := by
  have hc := f.le_cap x y
  cases x <;> cases y
  · rw [unitSplitNetwork_cap_inV_inV] at hc; exact le_trans hc (Nat.zero_le 1)
  · rw [unitSplitNetwork_cap_inV_outV] at hc; split_ifs at hc <;> omega
  · rw [unitSplitNetwork_cap_outV_inV] at hc; split_ifs at hc <;> omega
  · rw [unitSplitNetwork_cap_outV_outV] at hc; exact le_trans hc (Nat.zero_le 1)

private theorem flow_same_port {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) (u v : V) :
    f (.inV u) (.inV v) = 0 ∧ f (.outV u) (.outV v) = 0 := by
  exact ⟨Nat.eq_zero_of_le_zero (f.le_cap (.inV u) (.inV v)),
    Nat.eq_zero_of_le_zero (f.le_cap (.outV u) (.outV v))⟩

private theorem flow_inV_outV_ne {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) {u v : V} (h : ¬ (u = v ∧ u ≠ s ∧ u ≠ t)) :
    f (.inV u) (.outV v) = 0 := by
  have hc := f.le_cap (.inV u) (.outV v)
  simp only [unitSplitNetwork_cap_inV_outV, h, ↓reduceIte] at hc
  exact Nat.eq_zero_of_le_zero hc

private theorem flow_inflow_eq {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) {v : V} (hvt : v ≠ t) :
    (∑ u : V, f (.outV u) (.inV v)) = f (.inV v) (.outV v) := by
  have hc := f.conserve (.inV v) (by simp) (by simp [hvt])
  change ∑ x : SplitVertex V, f x (.inV v) = ∑ y : SplitVertex V, f (.inV v) y at hc
  rw [sum_splitVertex, sum_splitVertex] at hc
  have h1 : (∑ u : V, f (.inV u) (.inV v)) = 0 :=
    Finset.sum_eq_zero fun u _ => (flow_same_port f u v).1
  have h2 : (∑ u : V, f (.inV v) (.inV u)) = 0 :=
    Finset.sum_eq_zero fun u _ => (flow_same_port f v u).1
  rw [h1, h2, zero_add, zero_add] at hc
  rw [hc]
  refine Finset.sum_eq_single v (fun w _ hw => flow_inV_outV_ne f fun h => hw h.1.symm)
    (fun hv => absurd (Finset.mem_univ v) hv)

private theorem flow_outflow_eq {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) {v : V} (hvs : v ≠ s) :
    (∑ w : V, f (.outV v) (.inV w)) = f (.inV v) (.outV v) := by
  have hc := f.conserve (.outV v) (by simp [hvs]) (by simp)
  change ∑ x : SplitVertex V, f x (.outV v) = ∑ y : SplitVertex V, f (.outV v) y at hc
  rw [sum_splitVertex, sum_splitVertex] at hc
  have h1 : (∑ u : V, f (.outV u) (.outV v)) = 0 :=
    Finset.sum_eq_zero fun u _ => (flow_same_port f u v).2
  have h2 : (∑ u : V, f (.outV v) (.outV u)) = 0 :=
    Finset.sum_eq_zero fun u _ => (flow_same_port f v u).2
  rw [h1, h2, add_zero, add_zero] at hc
  rw [← hc]
  refine Finset.sum_eq_single v (fun w _ hw => flow_inV_outV_ne f fun h => hw h.1)
    (fun hv => absurd (Finset.mem_univ v) hv)

private theorem cancelEdges_isUnitVertexFlow {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) :
    IsUnitVertexFlow G s t (cancelEdges f) := by
  have hcap_out : ∀ u v, f (.outV u) (.inV v) = 1 → u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v := by
    intro u v hf
    have hc := f.le_cap (.outV u) (.inV v)
    rw [hf, unitSplitNetwork_cap_outV_inV] at hc
    split_ifs at hc with h
    · exact h
    · omega
  refine
    { mem_adj := fun u v h => by
        simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
        have hc := hcap_out u v h.1
        exact ⟨hc.1, hc.2.2.2⟩
      no_antiparallel := fun u v h1 h2 => by
        simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      no_in_src := fun u h => by
        simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact (hcap_out u s h.1).2.2.1 rfl
      no_out_tgt := fun v h => by
        simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
        exact (hcap_out t v h.1).2.1 rfl
      conserve := fun v hvs hvt => ?_
      unit_cap := fun v hvs hvt => ?_ }
  · have hin_sum : (∑ u : V, f (.outV u) (.inV v)) = f (.inV v) (.outV v) := flow_inflow_eq f hvt
    have hout_sum : (∑ w : V, f (.outV v) (.inV w)) = f (.inV v) (.outV v) := flow_outflow_eq f hvs
    have hle1 : f (.inV v) (.outV v) ≤ 1 := flow_le_one f (.inV v) (.outV v)
    have hcard_in_le : (inVerts (cancelEdges f) v).card ≤ f (.inV v) (.outV v) := by
      rw [← sum_ite_mem_eq_card_inVerts, ← hin_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with h
      · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      · exact Nat.zero_le _
    have hcard_out_le : (outVerts (cancelEdges f) v).card ≤ f (.inV v) (.outV v) := by
      rw [← sum_ite_mem_eq_card_outVerts, ← hout_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with h
      · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      · exact Nat.zero_le _
    by_cases hanti : ∃ u, f (.outV u) (.inV v) = 1 ∧ f (.outV v) (.inV u) = 1
    · obtain ⟨u, hu1, hu2⟩ := hanti
      have hin0 : inVerts (cancelEdges f) v = ∅ := by
        ext x
        simp only [mem_inVerts, cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hx1 hx2
        have hux : x = u := by
          by_contra hne
          have h2 : f (.outV x) (.inV v) + f (.outV u) (.inV v) ≤ ∑ y, f (.outV y) (.inV v) :=
            Finset.add_le_sum (f := fun y => f (.outV y) (.inV v))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x) (Finset.mem_univ u) hne
          omega
        subst hux
        omega
      have hout0 : outVerts (cancelEdges f) v = ∅ := by
        ext x
        simp only [mem_outVerts, cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro hx1 hx2
        have hux : x = u := by
          by_contra hne
          have h2 : f (.outV v) (.inV x) + f (.outV v) (.inV u) ≤ ∑ y, f (.outV v) (.inV y) :=
            Finset.add_le_sum (f := fun y => f (.outV v) (.inV y))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ x) (Finset.mem_univ u) hne
          omega
        subst hux
        omega
      simp [hin0, hout0]
    · push Not at hanti
      have hin_eq : (inVerts (cancelEdges f) v).card = f (.inV v) (.outV v) := by
        rw [← sum_ite_mem_eq_card_inVerts, ← hin_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hle := flow_le_one f (.outV u) (.inV v)
        have hle' := flow_le_one f (.outV v) (.inV u)
        split_ifs with h
        · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h.1.symm
        · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at h
          by_cases h1 : f (.outV u) (.inV v) = 1
          · have hne1 := hanti u h1
            have h0 : f (.outV v) (.inV u) = 0 := by omega
            exact absurd h0 (h h1)
          · omega
      have hout_eq : (outVerts (cancelEdges f) v).card = f (.inV v) (.outV v) := by
        rw [← sum_ite_mem_eq_card_outVerts, ← hout_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hle := flow_le_one f (.outV v) (.inV w)
        have hle' := flow_le_one f (.outV w) (.inV v)
        split_ifs with h
        · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h.1.symm
        · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at h
          by_cases h1 : f (.outV v) (.inV w) = 1
          · have h0 : f (.outV w) (.inV v) = 0 := by
              by_contra hne0
              have hw1 : f (.outV w) (.inV v) = 1 := by omega
              exact hanti w hw1 h1
            exact absurd h0 (h h1)
          · omega
      rw [hin_eq, hout_eq]
  · have hout_sum : (∑ w : V, f (.outV v) (.inV w)) = f (.inV v) (.outV v) := flow_outflow_eq f hvs
    have hle1 : f (.inV v) (.outV v) ≤ 1 := flow_le_one f (.inV v) (.outV v)
    have hcard_out_le : (outVerts (cancelEdges f) v).card ≤ f (.inV v) (.outV v) := by
      rw [← sum_ite_mem_eq_card_outVerts, ← hout_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with h
      · simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h
        omega
      · exact Nat.zero_le _
    omega

private theorem flowValue_cancelEdges {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (f : (unitSplitNetwork G s t).Flow) :
    (flowValue s (cancelEdges f) : ℤ) = f.value := by
  have hval : f.value = ((∑ v : V, f (.outV s) (.inV v) : ℕ) : ℤ) := by
    rw [Network.Flow.value, Network.Flow.netOut, ← Nat.cast_sum, ← Nat.cast_sum]
    change ((∑ y : SplitVertex V, f (.outV s) y : ℕ) : ℤ) -
      ((∑ x : SplitVertex V, f x (.outV s) : ℕ) : ℤ) = _
    rw [sum_splitVertex, sum_splitVertex]
    have h1 : (∑ v : V, f (.outV s) (.outV v)) = 0 :=
      Finset.sum_eq_zero fun v _ => (flow_same_port f s v).2
    have h2 : (∑ v : V, f (.inV v) (.outV s)) = 0 :=
      Finset.sum_eq_zero fun v _ => flow_inV_outV_ne f fun h => h.2.1 (h.1.symm ▸ rfl)
    have h3 : (∑ v : V, f (.outV v) (.outV s)) = 0 :=
      Finset.sum_eq_zero fun v _ => (flow_same_port f v s).2
    rw [h1, h2, h3, add_zero, zero_add]
    simp
  rw [hval]
  congr 1
  rw [← card_outVerts_eq_flowValue, ← sum_ite_mem_eq_card_outVerts]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hle := flow_le_one f (.outV s) (.inV v)
  have hin0 : f (.outV v) (.inV s) = 0 := by
    have hc := f.le_cap (.outV v) (.inV s)
    simp only [unitSplitNetwork_cap_outV_inV, ne_eq, not_true_eq_false, false_and, and_false,
      ↓reduceIte] at hc
    exact Nat.eq_zero_of_le_zero hc
  simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and, hin0, and_true]
  split_ifs with h
  · exact h.symm
  · omega

private theorem augmentEdges_eq_cancelEdges {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π) :
    let haug := (isDipath_fullSplitDigraph_iff_isAugmentingPath hF π).mp hπ
    augmentEdges F π =
      cancelEdges ((toSplitFlow hF).augment π haug.nodup haug.head? haug.getLast? 1
        fun _ he => haug.pos_resCap he) := by
  intro haug
  set f := toSplitFlow hF
  set f' := f.augment π haug.nodup haug.head? haug.getLast? 1 fun _ he => haug.pos_resCap he
  have hnl : NoSelfLoop F := fun u hu => (hF.mem_adj hu).1 rfl
  have hbud := toggleBudget_crossArcs hF hπ.1 hπ.2.2.2
  obtain ⟨hno', _, hskew'⟩ :
      NoAntiparallel (augmentEdges F π) ∧ NoSelfLoop (augmentEdges F π) ∧
        ∀ u v : V, skew (augmentEdges F π) u v =
          skew F u v + ((crossArcs π).count (u, v) : ℤ) - ((crossArcs π).count (v, u) : ℤ) :=
    foldl_toggleEdge_spec (crossArcs π) F hF.no_antiparallel hnl (fun _ he => crossArcs_ne he) hbud
  have hndA : (pathArcs π).Nodup := nodup_pathArcs hπ.1
  have hf'_eq : ∀ u v : V, u ≠ v →
      (f' (.outV u) (.inV v) : ℤ) = (if (u, v) ∈ F then 1 else 0) +
        (if (.outV u, .inV v) ∈ pathArcs π then 1 else 0) -
        (if (.inV v, .outV u) ∈ pathArcs π then 1 else 0) := by
    intro u v huv
    change (f.augmentFun π 1 (.outV u) (.inV v) : ℤ) = _
    unfold Network.Flow.augmentFun
    have hrev : f (.inV v) (.outV u) = 0 := by
      simp [f, Ne.symm huv]
    have hfwd : f (.outV u) (.inV v) = if (u, v) ∈ F then 1 else 0 :=
      toSplitFlow_outV_inV hF u v
    by_cases h1 : (SplitVertex.outV u, SplitVertex.inV v) ∈ pathArcs π
    · have h2 : (SplitVertex.inV v, SplitVertex.outV u) ∉ pathArcs π :=
        not_swap_mem_pathArcs hπ.1 h1
      simp only [h1, h2, ↓reduceIte, hrev, hfwd, Nat.min_zero, Nat.sub_zero]
      split_ifs <;> omega
    · by_cases h2 : (SplitVertex.inV v, SplitVertex.outV u) ∈ pathArcs π
      · have huvF : (u, v) ∈ F := by
          have hadj := (forall_mem_pathArcs_iff_isChain.mpr hπ.2.2.2) _ h2
          simp only [fullSplitDigraph_adj_inV_outV, Ne.symm huv, false_and, false_or] at hadj
          exact hadj
        simp only [h1, h2, ↓reduceIte, hfwd, huvF]
        omega
      · simp only [h1, h2, ↓reduceIte, hfwd]
        split_ifs <;> omega
  ext ⟨u, v⟩
  by_cases huv : u = v
  · subst huv
    have hnot1 : (u, u) ∉ augmentEdges F π := by
      intro hm
      have h0 : skew (augmentEdges F π) u u = 0 := by simp [skew]
      have h1 : skew (augmentEdges F π) u u = 1 := (skew_eq_one_iff hno' u u).mpr hm
      omega
    have hnot2 : (u, u) ∉ cancelEdges f' := by
      intro hm
      have hadj := (cancelEdges_isUnitVertexFlow f').mem_adj hm
      exact hadj.1 rfl
    simp [hnot1, hnot2]
  · rw [← skew_eq_one_iff hno' u v]
    rw [hskew' u v]
    have hcu := count_crossArcs_list (pathArcs π) hndA u v huv
    have hcv := count_crossArcs_list (pathArcs π) hndA v u (Ne.symm huv)
    change (crossArcs π).count (u, v) = _ at hcu
    change (crossArcs π).count (v, u) = _ at hcv
    have h1 := hf'_eq u v huv
    have h2 := hf'_eq v u (Ne.symm huv)
    have hle1 := flow_le_one f' (.outV u) (.inV v)
    have hle2 := flow_le_one f' (.outV v) (.inV u)
    simp only [cancelEdges, Finset.mem_filter, Finset.mem_univ, true_and, skew]
    rw [hcu, hcv]
    have hdiff : (f' (.outV u) (.inV v) : ℤ) - (f' (.outV v) (.inV u) : ℤ) =
        ((if (u, v) ∈ F then (1 : ℤ) else 0) - (if (v, u) ∈ F then 1 else 0)) +
          (((if (SplitVertex.outV u, SplitVertex.inV v) ∈ pathArcs π then 1 else 0) +
            (if (SplitVertex.inV u, SplitVertex.outV v) ∈ pathArcs π then 1 else 0) : ℕ) : ℤ) -
          (((if (SplitVertex.outV v, SplitVertex.inV u) ∈ pathArcs π then 1 else 0) +
            (if (SplitVertex.inV v, SplitVertex.outV u) ∈ pathArcs π then 1 else 0) : ℕ) : ℤ) := by
      push_cast
      omega
    omega

end FiniteAugment

/-- **Augmentation soundness** (Section 4 & Appendix A, `main.tex:327, 643`): augmenting a valid
unit-vertex-capacity edge set `F` along any simple `outV s`–`inV t` path `π` in
`fullSplitDigraph G s t F` via sequential edge cancellation `augmentEdges F π` preserves
`IsUnitVertexFlow` and increases `flowValue` by `1`. -/
theorem augmentEdges_isUnitVertexFlow_and_value [Finite V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π) :
    IsUnitVertexFlow G s t (augmentEdges F π) ∧
      flowValue s (augmentEdges F π) = flowValue s F + 1 := by
  classical
  have := Fintype.ofFinite V
  have haug := (isDipath_fullSplitDigraph_iff_isAugmentingPath hF π).mp hπ
  have heq := augmentEdges_eq_cancelEdges hF hπ
  set f' := (toSplitFlow hF).augment π haug.nodup haug.head? haug.getLast? 1
    fun _ he => haug.pos_resCap he
  refine ⟨heq ▸ cancelEdges_isUnitVertexFlow f', ?_⟩
  have hst' : (unitSplitNetwork G s t).s ≠ (unitSplitNetwork G s t).t := by simp
  have hv1 : (flowValue s (augmentEdges F π) : ℤ) = f'.value := by
    rw [heq]
    exact flowValue_cancelEdges f'
  have hv2 : f'.value = (toSplitFlow hF).value + 1 :=
    (toSplitFlow hF).value_augment hst' haug.nodup haug.head? haug.getLast? 1
      (fun e he => haug.pos_resCap he)
  rw [toSplitFlow_value] at hv2
  omega

/-- Any permutation `l` of `crossArcs π` produces the exact same edge set as `augmentEdges F π`
under sequential `toggleEdge` updates, and every directed pair occurs in `crossArcs π` at most
twice. -/
theorem foldl_toggleEdge_eq_augmentEdges_of_perm {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π)
    {l : List (V × V)} (hperm : l.Perm (crossArcs π)) :
    l.foldl (fun acc e => toggleEdge acc e.1 e.2) F = augmentEdges F π := by
  have hnl : NoSelfLoop F := fun u hu => (hF.mem_adj hu).1 rfl
  have hbud := toggleBudget_crossArcs hF hπ.1 hπ.2.2.2
  have hbud_l : ToggleBudget F l := fun u v => by
    have h1 := hperm.count_eq (a := (u, v))
    have h2 := hperm.count_eq (a := (v, u))
    simpa [h1, h2] using hbud u v
  have hne_c : ∀ e ∈ crossArcs π, e.1 ≠ e.2 := fun _ he => crossArcs_ne he
  have hne_l : ∀ e ∈ l, e.1 ≠ e.2 := fun e he => hne_c e (hperm.mem_iff.mp he)
  obtain ⟨hno1, _, hsk1⟩ := foldl_toggleEdge_spec l F hF.no_antiparallel hnl hne_l hbud_l
  obtain ⟨hno2, _, hsk2⟩ :
      NoAntiparallel (augmentEdges F π) ∧ NoSelfLoop (augmentEdges F π) ∧
        ∀ u v : V, skew (augmentEdges F π) u v =
          skew F u v + ((crossArcs π).count (u, v) : ℤ) - ((crossArcs π).count (v, u) : ℤ) :=
    foldl_toggleEdge_spec (crossArcs π) F hF.no_antiparallel hnl hne_c hbud
  ext ⟨u, v⟩
  rw [← skew_eq_one_iff hno1 u v, ← skew_eq_one_iff hno2 u v, hsk1 u v, hsk2 u v,
    hperm.count_eq, hperm.count_eq]

/-- Every directed pair `(u, v)` occurs at most twice in `crossArcs π` for a `Nodup` list `π`,
and self-loops `(u, u)` occur zero times. -/
theorem count_crossArcs_le_two {π : List (SplitVertex V)} (hnd : π.Nodup) (e : V × V) :
    (crossArcs π).count e ≤ 2 ∧ (e.1 = e.2 → (crossArcs π).count e = 0) := by
  rcases e with ⟨u, v⟩
  by_cases huv : u = v
  · subst huv
    have h0 := count_crossArcs_diag π u
    exact ⟨by omega, fun _ => h0⟩
  · have hc := count_crossArcs_list (pathArcs π) (nodup_pathArcs hnd) u v huv
    change (crossArcs π).count (u, v) = _ at hc
    exact ⟨by rw [hc]; split_ifs <;> omega, fun h => absurd h huv⟩

end Augmentation

section PathExtraction

variable {V : Type*} [DecidableEq V]

/-- Pick the first out-neighbor of `v` in `F` along vertex enumeration `verts`. Under
`IsUnitVertexFlow`, intermediate vertices have at most one out-neighbor, so this choice is
unique. -/
@[expose] def findNextOfList (verts : List V) (F : Finset (V × V)) (v : V) : Option V :=
  verts.find? fun w => (v, w) ∈ F

/-- Deterministically follow `nexthops` from `v` toward `t` using at most `fuel` steps
(Appendix A, `main.tex:646`). -/
@[expose] def tracePathOfList (verts : List V) (F : Finset (V × V)) (t : V) :
    ℕ → V → List V
  | 0, v => [v]
  | fuel + 1, v =>
    if v = t then [t]
    else match findNextOfList verts F v with
      | some w => v :: tracePathOfList verts F t fuel w
      | none => [v]

/-- Extract `flowValue s F` simple directed `s`–`t` paths from `F` starting at each out-neighbor
of `s` in `verts.dedup` (Appendix A, `main.tex:646`). -/
@[expose] def extractPathsOfList (verts : List V) (F : Finset (V × V)) (s t : V) :
    List (List V) :=
  (verts.dedup.filter fun w => (s, w) ∈ F).map fun w =>
    s :: tracePathOfList verts F t verts.length w

/-- Noncomputable `Fintype` wrapper for path extraction over arbitrary finite vertex types. -/
noncomputable def extractPaths [Fintype V] (F : Finset (V × V)) (s t : V) : List (List V) :=
  extractPathsOfList Finset.univ.toList F s t

private theorem head?_tracePathOfList (verts : List V) (F : Finset (V × V)) (t : V) :
    ∀ (fuel : ℕ) (v : V), (tracePathOfList verts F t fuel v).head? = some v
  | 0, _ => rfl
  | fuel + 1, v => by
    simp only [tracePathOfList]
    split_ifs with h
    · subst h; rfl
    · cases findNextOfList verts F v <;> rfl

private theorem tracePathOfList_ne_nil (verts : List V) (F : Finset (V × V)) (t : V)
    (fuel : ℕ) (v : V) : tracePathOfList verts F t fuel v ≠ [] := by
  intro h
  have := head?_tracePathOfList verts F t fuel v
  rw [h] at this
  simp at this

private theorem mem_of_findNextOfList_eq_some {verts : List V} {F : Finset (V × V)} {v w : V}
    (h : findNextOfList verts F v = some w) : (v, w) ∈ F := by
  unfold findNextOfList at h
  have hb := List.find?_some h
  exact of_decide_eq_true hb

private theorem tracePathOfList_arc {verts : List V} {F : Finset (V × V)} {t : V} :
    ∀ {fuel : ℕ} {v : V} {e : V × V},
      e ∈ pathArcs (tracePathOfList verts F t fuel v) → e ∈ F
  | 0, _, _, h => by simp [tracePathOfList] at h
  | fuel + 1, v, e, h => by
    simp only [tracePathOfList] at h
    split_ifs at h with hvt
    · simp at h
    · cases hfind : findNextOfList verts F v with
      | none => rw [hfind] at h; simp at h
      | some w =>
        rw [hfind] at h
        dsimp only at h
        have hvw : (v, w) ∈ F := mem_of_findNextOfList_eq_some hfind
        rcases htail : tracePathOfList verts F t fuel w with _ | ⟨x, xs⟩
        · exact absurd htail (tracePathOfList_ne_nil verts F t fuel w)
        · have hx : x = w := by
            have hh := head?_tracePathOfList verts F t fuel w
            rw [htail] at hh
            exact Option.some.inj hh
          subst hx
          rw [htail, pathArcs_cons_cons, List.mem_cons] at h
          rcases h with rfl | h'
          · exact hvw
          · exact tracePathOfList_arc (htail ▸ h')

private theorem tracePathOfList_mem_or_eq {verts : List V} {F : Finset (V × V)} {t : V} :
    ∀ {fuel : ℕ} {v x : V}, x ∈ tracePathOfList verts F t fuel v →
      x = v ∨ ∃ u, (u, x) ∈ F ∧ u ∈ tracePathOfList verts F t fuel v
  | 0, v, x, hx => by
    simp only [tracePathOfList, List.mem_singleton] at hx
    exact Or.inl hx
  | fuel + 1, v, x, hx => by
    simp only [tracePathOfList] at hx
    split_ifs at hx with hvt
    · subst hvt
      simp only [List.mem_singleton] at hx
      exact Or.inl hx
    · cases hfind : findNextOfList verts F v with
      | none =>
        rw [hfind] at hx
        simp only [List.mem_singleton] at hx
        exact Or.inl hx
      | some w =>
        rw [hfind] at hx
        dsimp only at hx
        have hvw : (v, w) ∈ F := mem_of_findNextOfList_eq_some hfind
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl rfl
        · rcases tracePathOfList_mem_or_eq hx' with rfl | ⟨u, hux, hum⟩
          · exact Or.inr ⟨v, hvw, by simp [tracePathOfList, hvt, hfind]⟩
          · exact Or.inr ⟨u, hux, by simp [tracePathOfList, hvt, hfind, hum]⟩

private theorem not_mem_src_tracePathOfList {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {verts : List V} {fuel : ℕ} {v : V} (hvs : v ≠ s) :
    s ∉ tracePathOfList verts F t fuel v := by
  intro hm
  rcases tracePathOfList_mem_or_eq hm with hEq | ⟨u, hus, _⟩
  · exact hvs hEq.symm
  · exact hF.no_in_src u hus

private theorem tracePathOfList_nodup_of_in {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {verts : List V} (hverts : ∀ v, v ∈ verts) :
    ∀ (fuel : ℕ) (v : V), (s, v) ∈ F →
      (s :: tracePathOfList verts F t fuel v).Nodup ∧
      ((tracePathOfList verts F t fuel v).getLast? = some t ∨
        (tracePathOfList verts F t fuel v).length = fuel + 1) := by
  have hgen : ∀ (fuel : ℕ) (pref : List V) (v : V),
      pref.Nodup → (∃ u ∈ pref, (u, v) ∈ F) →
      (∀ x ∈ pref, ∀ w, (w, x) ∈ F → w ∈ pref) →
      v ∉ pref →
      (tracePathOfList verts F t fuel v).Nodup ∧
      (∀ x ∈ tracePathOfList verts F t fuel v, x ∉ pref) ∧
      ((tracePathOfList verts F t fuel v).getLast? = some t ∨
        (tracePathOfList verts F t fuel v).length = fuel + 1) := by
    intro fuel
    induction fuel with
    | zero =>
      intro pref v _ _ _ hv_not
      refine ⟨List.nodup_singleton v, fun x hx => ?_, Or.inr rfl⟩
      simp only [tracePathOfList, List.mem_singleton] at hx
      exact hx ▸ hv_not
    | succ fuel ih =>
      intro pref v hpref ⟨u, hupref, huv⟩ hclosed hv_not
      have hvs : v ≠ s := (hF.ne_tgt_and_ne_src huv).2
      by_cases hvt : v = t
      · subst hvt
        simp only [tracePathOfList, ↓reduceIte]
        refine ⟨List.nodup_singleton v, fun x hx => ?_, Or.inl rfl⟩
        simp only [List.mem_singleton] at hx
        exact hx ▸ hv_not
      · have hinner : v ∈ innerVerts s t F :=
          (hF.mem_innerVerts_iff_exists_in).mpr ⟨hvs, hvt, u, huv⟩
        obtain ⟨_, _, w₀, hw₀⟩ := mem_innerVerts_iff.mp hinner
        have hex : ∃ w, findNextOfList verts F v = some w := by
          cases hfind : findNextOfList verts F v with
          | some w => exact ⟨w, rfl⟩
          | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hfind w₀ (hverts w₀)
            simp [hw₀] at hfalse
        obtain ⟨w, hfind⟩ := hex
        have hvw : (v, w) ∈ F := mem_of_findNextOfList_eq_some hfind
        have hw_not_pref : w ∉ pref := fun hw => hv_not (hclosed w hw v hvw)
        have hw_not : w ∉ v :: pref := fun hw => by
          rcases List.mem_cons.mp hw with rfl | hwp
          · exact (hF.mem_adj hvw).1 rfl
          · exact hw_not_pref hwp
        have hclosed' : ∀ x ∈ v :: pref, ∀ a, (a, x) ∈ F → a ∈ v :: pref := by
          intro x hx a hax
          rcases List.mem_cons.mp hx with rfl | hxp
          · have hau : a = u := hF.in_unique hvs hvt hax huv
            exact List.mem_cons_of_mem _ (hau ▸ hupref)
          · exact List.mem_cons_of_mem _ (hclosed x hxp a hax)
        obtain ⟨ih_nd, ih_disj, ih_last⟩ :=
          ih (v :: pref) w (List.nodup_cons.mpr ⟨hv_not, hpref⟩)
            ⟨v, List.mem_cons_self, hvw⟩ hclosed' hw_not
        simp only [tracePathOfList, hvt, ↓reduceIte, hfind]
        refine ⟨List.nodup_cons.mpr ⟨fun hvm => ih_disj v hvm List.mem_cons_self, ih_nd⟩,
          fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv_not
          · exact fun hxp => ih_disj x hx' (List.mem_cons_of_mem _ hxp)
        · rcases ih_last with hl | hlen
          · exact Or.inl (by
              rw [List.getLast?_cons_of_ne_nil (tracePathOfList_ne_nil verts F t fuel w)]
              exact hl)
          · exact Or.inr (by simp [hlen])
  intro fuel v hsv
  have hvs : v ≠ s := (hF.ne_tgt_and_ne_src hsv).2
  obtain ⟨hnd, hdisj, hlast⟩ := hgen fuel [s] v (List.nodup_singleton s)
    ⟨s, List.mem_singleton.mpr rfl, hsv⟩
    (fun x hx w hwx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact absurd hwx (hF.no_in_src w))
    (by simp [hvs])
  exact ⟨List.nodup_cons.mpr ⟨fun hs => hdisj s hs (List.mem_singleton.mpr rfl), hnd⟩, hlast⟩

private theorem tracePathOfList_getLast?_eq_tgt {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {verts : List V} (hverts : ∀ v, v ∈ verts)
    {w : V} (hsw : (s, w) ∈ F) :
    (tracePathOfList verts F t verts.length w).getLast? = some t := by
  obtain ⟨hnd, hlast⟩ := tracePathOfList_nodup_of_in hF hverts verts.length w hsw
  rcases hlast with hl | hlen
  · exact hl
  · exfalso
    have hle : (s :: tracePathOfList verts F t verts.length w).length ≤ verts.length := by
      have h1 : (s :: tracePathOfList verts F t verts.length w).toFinset ⊆ verts.toFinset := by
        intro x _
        exact List.mem_toFinset.mpr (hverts x)
      have h2 := Finset.card_le_card h1
      rw [List.toFinset_card_of_nodup hnd] at h2
      exact h2.trans (List.toFinset_card_le verts)
    simp only [List.length_cons, hlen] at hle
    omega

private theorem head_mem_of_mem_both {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {l₂ : List V} {w₂ : V}
    (hl2_head : l₂.head? = some w₂) (hw2 : (s, w₂) ∈ F) (hl2_arcs : ∀ e ∈ pathArcs l₂, e ∈ F) :
    ∀ {l₁ : List V}, s ∉ l₁ → (∀ e ∈ pathArcs l₁, e ∈ F) →
      (∃ v ∈ l₁, v ∈ l₂ ∧ v ≠ t) →
      ∀ x, l₁.head? = some x → x ∈ l₂ ∧ x ≠ t
  | [], _, _, ⟨_, hv, _⟩, _, _ => by simp at hv
  | [a], _, _, ⟨v, hv, hv2, hvt⟩, x, hx => by
    simp only [List.mem_singleton] at hv
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hv; subst hx
    exact ⟨hv2, hvt⟩
  | a :: b :: rest, hs1, ha1, ⟨v, hv, hv2, hvt⟩, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨hv2, hvt⟩
    · have hs1' : s ∉ b :: rest := fun h => hs1 (List.mem_cons_of_mem _ h)
      have ha1' : ∀ e ∈ pathArcs (b :: rest), e ∈ F :=
        fun e he => ha1 e (List.mem_cons_of_mem _ he)
      obtain ⟨hb2, hbt⟩ := head_mem_of_mem_both hF hl2_head hw2 hl2_arcs hs1' ha1'
        ⟨v, hv', hv2, hvt⟩ b rfl
      have hab : (a, b) ∈ F := ha1 (a, b) List.mem_cons_self
      have hbs : b ≠ s := (hF.ne_tgt_and_ne_src hab).2
      have hat : a ≠ t := (hF.ne_tgt_and_ne_src hab).1
      by_cases hbw : b = w₂
      · subst hbw
        have has : a = s := hF.in_unique hbs hbt hab hw2
        exact absurd (has ▸ List.mem_cons_self) hs1
      · obtain ⟨a', ha'⟩ := exists_mem_pathArcs_snd_eq hb2 (by rw [hl2_head]; simp [Ne.symm hbw])
        have ha'F : (a', b) ∈ F := hl2_arcs (a', b) ha'
        have ha_eq : a = a' := hF.in_unique hbs hbt hab ha'F
        exact ⟨ha_eq ▸ fst_mem_of_mem_pathArcs ha', hat⟩

private theorem tracePathOfList_disjoint_of_ne {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {verts : List V} {fuel : ℕ} {w₁ w₂ : V}
    (hw1 : (s, w₁) ∈ F) (hw2 : (s, w₂) ∈ F) (hne : w₁ ≠ w₂) :
    ∀ v ∈ tracePathOfList verts F t fuel w₁, v ∈ tracePathOfList verts F t fuel w₂ →
      v = s ∨ v = t := by
  intro v hv1 hv2
  by_cases hvt : v = t
  · exact Or.inr hvt
  · exfalso
    have hs1 := not_mem_src_tracePathOfList hF (verts := verts) (fuel := fuel)
      (hF.ne_tgt_and_ne_src hw1).2
    have hs2 := not_mem_src_tracePathOfList hF (verts := verts) (fuel := fuel)
      (hF.ne_tgt_and_ne_src hw2).2
    obtain ⟨hw1_mem, hw1_ne_t⟩ := head_mem_of_mem_both hF
      (head?_tracePathOfList verts F t fuel w₂) hw2
      (fun _ he => tracePathOfList_arc he) hs1 (fun _ he => tracePathOfList_arc he)
      ⟨v, hv1, hv2, hvt⟩ w₁ (head?_tracePathOfList verts F t fuel w₁)
    obtain ⟨u, hu⟩ := exists_mem_pathArcs_snd_eq hw1_mem
      (by rw [head?_tracePathOfList]; simp [Ne.symm hne])
    have huF : (u, w₁) ∈ F := tracePathOfList_arc hu
    have hus : u = s := hF.in_unique (hF.ne_tgt_and_ne_src hw1).2 hw1_ne_t huF hw1
    exact hs2 (hus ▸ fst_mem_of_mem_pathArcs hu)

/-- Number of paths extracted by `extractPathsOfList` equals `flowValue s F`. -/
theorem extractPathsOfList_length {verts : List V} (hverts : ∀ v, v ∈ verts)
    (F : Finset (V × V)) (s t : V) :
    (extractPathsOfList verts F s t).length = flowValue s F := by
  unfold extractPathsOfList
  rw [← card_outVerts_eq_flowValue, List.length_map]
  have hnd : (verts.dedup.filter fun w => (s, w) ∈ F).Nodup :=
    (List.nodup_dedup verts).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext w
  simp [hverts w]

/-- **Path-extraction soundness** (Appendix A, `main.tex:646`): given `IsUnitVertexFlow G s t F`,
`extractPathsOfList verts F s t` returns `flowValue s F` distinct, pairwise internally
vertex-disjoint simple directed `s`–`t` paths in `G`. -/
theorem extractPathsOfList_isKDisjointPaths {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {verts : List V} (hverts : ∀ v, v ∈ verts) :
    IsKDisjointPaths G s t (extractPathsOfList verts F s t).length
      (fun i => (extractPathsOfList verts F s t)[i.1]) := by
  set outL := verts.dedup.filter fun w => (s, w) ∈ F
  have hout_nd : outL.Nodup := (List.nodup_dedup verts).filter _
  have hout_mem : ∀ w ∈ outL, (s, w) ∈ F := fun w hw => by
    simp only [outL, List.mem_filter, decide_eq_true_eq] at hw
    exact hw.2
  have hget : ∀ i : Fin (extractPathsOfList verts F s t).length,
      (extractPathsOfList verts F s t)[i.1] =
        s :: tracePathOfList verts F t verts.length (outL[i.1]'(by
          simpa [extractPathsOfList, outL] using i.2)) := fun i => by
    simp [extractPathsOfList, outL]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hEq
    dsimp only at hEq
    rw [hget i, hget j] at hEq
    have htail : tracePathOfList verts F t verts.length
        (outL[i.1]'(by simpa [extractPathsOfList, outL] using i.2)) =
        tracePathOfList verts F t verts.length
        (outL[j.1]'(by simpa [extractPathsOfList, outL] using j.2)) :=
      List.cons.inj hEq |>.2
    have hhead := congrArg List.head? htail
    rw [head?_tracePathOfList, head?_tracePathOfList] at hhead
    have hwEq := Option.some.inj hhead
    exact Fin.ext ((List.Nodup.getElem_inj_iff hout_nd).mp hwEq)
  · intro i
    dsimp only
    rw [hget i]
    set w := outL[i.1]'(by simpa [extractPathsOfList, outL] using i.2)
    have hsw : (s, w) ∈ F := hout_mem w (List.getElem_mem _)
    have hnd := (tracePathOfList_nodup_of_in hF hverts verts.length w hsw).1
    have hlast : (s :: tracePathOfList verts F t verts.length w).getLast? = some t := by
      rw [List.getLast?_cons_of_ne_nil (tracePathOfList_ne_nil verts F t verts.length w)]
      exact tracePathOfList_getLast?_eq_tgt hF hverts hsw
    have harcs : ∀ e ∈ pathArcs (s :: tracePathOfList verts F t verts.length w), G.Adj e.1 e.2 := by
      intro e he
      rcases htr : tracePathOfList verts F t verts.length w with _ | ⟨x, xs⟩
      · exact absurd htr (tracePathOfList_ne_nil verts F t verts.length w)
      · have hx : x = w := by
          have hh := head?_tracePathOfList verts F t verts.length w
          rw [htr] at hh
          exact Option.some.inj hh
        subst hx
        rw [htr, pathArcs_cons_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact (hF.mem_adj hsw).2
        · exact (hF.mem_adj (tracePathOfList_arc (htr ▸ he'))).2
    exact ⟨hnd, rfl, hlast, forall_mem_pathArcs_iff_isChain.mp harcs⟩
  · intro i j hij v hvi hvj
    dsimp only at hvi hvj
    rw [hget i] at hvi
    rw [hget j] at hvj
    rcases List.mem_cons.mp hvi with rfl | hvi'
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hvj with rfl | hvj'
      · exact Or.inl rfl
      · set w₁ := outL[i.1]'(by simpa [extractPathsOfList, outL] using i.2)
        set w₂ := outL[j.1]'(by simpa [extractPathsOfList, outL] using j.2)
        have hne : w₁ ≠ w₂ := fun hEq =>
          hij (Fin.ext ((List.Nodup.getElem_inj_iff hout_nd).mp hEq))
        exact tracePathOfList_disjoint_of_ne hF
          (hout_mem w₁ (List.getElem_mem _)) (hout_mem w₂ (List.getElem_mem _)) hne v hvi' hvj'

/-- Noncomputable `Fintype` corollary of `extractPathsOfList_length`. -/
theorem extractPaths_length [Fintype V] (F : Finset (V × V)) (s t : V) :
    (extractPaths F s t).length = flowValue s F :=
  extractPathsOfList_length (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)) F s t

/-- Noncomputable `Fintype` corollary of `extractPathsOfList_isKDisjointPaths`. -/
theorem extractPaths_isKDisjointPaths [Fintype V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) :
    IsKDisjointPaths G s t (extractPaths F s t).length (fun i => (extractPaths F s t)[i.1]) :=
  extractPathsOfList_isKDisjointPaths hF (fun v => Finset.mem_toList.mpr (Finset.mem_univ v))

end PathExtraction

section CompletenessAndMenger

variable {V : Type*}

/-- Edge set `E(P)` formed by the union of arcs of an indexed family `P` of `k` paths. -/
private def edgesOfPaths [DecidableEq V] {k : ℕ} (P : Fin k → List V) : Finset (V × V) :=
  Finset.univ.biUnion fun i => (pathArcs (P i)).toFinset

private theorem mem_edgesOfPaths [DecidableEq V] {k : ℕ} {P : Fin k → List V} {e : V × V} :
    e ∈ edgesOfPaths P ↔ ∃ i : Fin k, e ∈ pathArcs (P i) := by
  simp [edgesOfPaths]

private theorem exists_out_arc_of_mem_not_last {p : List V} {t v : V}
    (hv : v ∈ p) (hlast : p.getLast? = some t) (hvt : v ≠ t) :
    ∃ w, (v, w) ∈ pathArcs p := by
  induction p with
  | nil => simp at hv
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp only [List.mem_singleton] at hv
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hv.trans hlast) hvt
    · rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨b, List.mem_cons_self⟩
      · obtain ⟨w, hw⟩ := ih hv' (by simpa using hlast)
        exact ⟨w, List.mem_cons_of_mem _ hw⟩

private theorem unique_out_arc_of_nodup {p : List V} (hnd : p.Nodup) {v w₁ w₂ : V}
    (h1 : (v, w₁) ∈ pathArcs p) (h2 : (v, w₂) ∈ pathArcs p) : w₁ = w₂ := by
  induction p with
  | nil => simp at h1
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp at h1
    · obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · rcases h2 with ⟨_, rfl⟩ | h2'
        · rfl
        · exact absurd (fst_mem_of_mem_pathArcs h2') ha
      · rcases h2 with ⟨rfl, rfl⟩ | h2'
        · exact absurd (fst_mem_of_mem_pathArcs h1') ha
        · exact ih hnd' h1' h2'

private theorem unique_in_arc_of_nodup {p : List V} (hnd : p.Nodup) {u₁ u₂ v : V}
    (h1 : (u₁, v) ∈ pathArcs p) (h2 : (u₂, v) ∈ pathArcs p) : u₁ = u₂ := by
  induction p with
  | nil => simp at h1
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp at h1
    · obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1'
      · rcases h2 with ⟨rfl, _⟩ | h2'
        · rfl
        · exfalso
          have hb_not := (List.nodup_cons.mp hnd').1
          have hmem : v ∈ rest' := by
            rcases rest' with _ | ⟨c, rest''⟩
            · simp at h2'
            · simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at h2'
              rcases h2' with ⟨hvc, rfl⟩ | h2''
              · exact absurd hvc (by intro h; exact hb_not (h ▸ List.mem_cons_self))
              · exact snd_mem_of_mem_pathArcs h2''
          exact hb_not hmem
      · rcases h2 with ⟨rfl, rfl⟩ | h2'
        · exfalso
          have hb_not := (List.nodup_cons.mp hnd').1
          have hmem : v ∈ rest' := by
            rcases rest' with _ | ⟨c, rest''⟩
            · simp at h1'
            · simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at h1'
              rcases h1' with ⟨hvc, rfl⟩ | h1''
              · exact absurd hvc (by intro h; exact hb_not (h ▸ List.mem_cons_self))
              · exact snd_mem_of_mem_pathArcs h1''
          exact hb_not hmem
        · exact ih hnd' h1' h2'

private theorem not_mem_pathArcs_of_snd_eq_head {p : List V} {s u : V}
    (hnd : p.Nodup) (hs : p.head? = some s) : (u, s) ∉ pathArcs p := by
  rcases p with _ | ⟨a, rest⟩
  · simp
  · simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    obtain ⟨ha, _⟩ := List.nodup_cons.mp hnd
    intro hm
    rcases rest with _ | ⟨b, rest'⟩
    · simp at hm
    · simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl⟩ | hm'
      · exact ha List.mem_cons_self
      · exact ha (snd_mem_of_mem_pathArcs hm')

private theorem edgesOfPaths_isUnitVertexFlow [DecidableEq V] {G : Digraph V} {s t : V}
    (hst : s ≠ t) {k : ℕ} {P : Fin k → List V} (hP : IsKDisjointPaths G s t k P) :
    IsUnitVertexFlow G s t (edgesOfPaths P) ∧ flowValue s (edgesOfPaths P) = k := by
  obtain ⟨hdi, hint, harc⟩ :=
    (isKDisjointPaths_iff_internallyDisjoint_and_arcDisjoint hst).mp hP
  have hF : IsUnitVertexFlow G s t (edgesOfPaths P) :=
    { mem_adj := fun u v h => by
        obtain ⟨i, hi⟩ := mem_edgesOfPaths.mp h
        exact ⟨ne_of_mem_pathArcs (hdi i).1 hi,
          (forall_mem_pathArcs_iff_isChain.mpr (hdi i).2.2.2) (u, v) hi⟩
      no_antiparallel := fun u v h1 h2 => by
        obtain ⟨i, hi⟩ := mem_edgesOfPaths.mp h1
        obtain ⟨j, hj⟩ := mem_edgesOfPaths.mp h2
        by_cases hij : i = j
        · subst hij
          exact not_swap_mem_pathArcs (hdi i).1 hi hj
        · have hu := hint hij u (fst_mem_of_mem_pathArcs hi) (snd_mem_of_mem_pathArcs hj)
          have hv := hint hij v (snd_mem_of_mem_pathArcs hi) (fst_mem_of_mem_pathArcs hj)
          rcases hu with rfl | rfl
          · exact not_mem_pathArcs_of_snd_eq_head (hdi j).1 (hdi j).2.1 hj
          · exact not_mem_pathArcs_of_fst_eq_last (hdi i).1 (hdi i).2.2.1 hi
      no_in_src := fun u h => by
        obtain ⟨i, hi⟩ := mem_edgesOfPaths.mp h
        exact not_mem_pathArcs_of_snd_eq_head (hdi i).1 (hdi i).2.1 hi
      no_out_tgt := fun v h => by
        obtain ⟨i, hi⟩ := mem_edgesOfPaths.mp h
        exact not_mem_pathArcs_of_fst_eq_last (hdi i).1 (hdi i).2.2.1 hi
      conserve := fun v hvs hvt => by
        by_cases hex : ∃ i : Fin k, v ∈ P i
        · obtain ⟨i, hvi⟩ := hex
          obtain ⟨u, hu⟩ := exists_mem_pathArcs_snd_eq hvi (by rw [(hdi i).2.1]; simp [Ne.symm hvs])
          obtain ⟨w, hw⟩ := exists_out_arc_of_mem_not_last hvi (hdi i).2.2.1 hvt
          have hin1 : inVerts (edgesOfPaths P) v = {u} := by
            ext u'
            simp only [mem_inVerts, mem_edgesOfPaths, Finset.mem_singleton]
            constructor
            · rintro ⟨j, hj⟩
              have hij : j = i := by
                by_contra hne
                exact (hint hne v (snd_mem_of_mem_pathArcs hj) hvi).elim hvs hvt
              subst hij
              exact unique_in_arc_of_nodup (hdi j).1 hj hu
            · rintro rfl
              exact ⟨i, hu⟩
          have hout1 : outVerts (edgesOfPaths P) v = {w} := by
            ext w'
            simp only [mem_outVerts, mem_edgesOfPaths, Finset.mem_singleton]
            constructor
            · rintro ⟨j, hj⟩
              have hij : j = i := by
                by_contra hne
                exact (hint hne v (fst_mem_of_mem_pathArcs hj) hvi).elim hvs hvt
              subst hij
              exact unique_out_arc_of_nodup (hdi j).1 hj hw
            · rintro rfl
              exact ⟨i, hw⟩
          rw [hin1, hout1, Finset.card_singleton, Finset.card_singleton]
        · push Not at hex
          have hin0 : inVerts (edgesOfPaths P) v = ∅ := by
            ext u
            simp only [mem_inVerts, mem_edgesOfPaths, Finset.notMem_empty, iff_false, not_exists]
            intro i hi
            exact hex i (snd_mem_of_mem_pathArcs hi)
          have hout0 : outVerts (edgesOfPaths P) v = ∅ := by
            ext w
            simp only [mem_outVerts, mem_edgesOfPaths, Finset.notMem_empty, iff_false, not_exists]
            intro i hi
            exact hex i (fst_mem_of_mem_pathArcs hi)
          rw [hin0, hout0]
      unit_cap := fun v hvs hvt => by
        refine Finset.card_le_one.mpr fun w₁ hw1 w₂ hw2 => ?_
        obtain ⟨i, hi⟩ := mem_edgesOfPaths.mp (mem_outVerts.mp hw1)
        obtain ⟨j, hj⟩ := mem_edgesOfPaths.mp (mem_outVerts.mp hw2)
        have hij : i = j := by
          by_contra hne
          exact (hint hne v (fst_mem_of_mem_pathArcs hi) (fst_mem_of_mem_pathArcs hj)).elim hvs hvt
        subst hij
        exact unique_out_arc_of_nodup (hdi i).1 hi hj }
  refine ⟨hF, ?_⟩
  have hex_first : ∀ i : Fin k, ∃ w, (s, w) ∈ pathArcs (P i) := fun i =>
    exists_out_arc_of_mem_not_last (List.mem_of_head? (hdi i).2.1) (hdi i).2.2.1 hst
  choose first hfirst using hex_first
  have himg : Finset.univ.image first = outVerts (edgesOfPaths P) s := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_outVerts, mem_edgesOfPaths]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, hfirst i⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, unique_out_arc_of_nodup (hdi i).1 (hfirst i) hi⟩
  have hinj_first : Function.Injective first := by
    intro i j hEq
    by_contra hij
    have h1 : (s, first i) ∈ (P i).zip (P i).tail := by
      have : pathArcs (P i) = (P i).zip (P i).tail := by
        clear hfirst; induction P i with
        | nil => rfl
        | cons a r ih => cases r with | nil => rfl | cons b r' => simp [pathArcs_cons_cons, ih]
      exact this ▸ hfirst i
    have h2 : (s, first i) ∈ (P j).zip (P j).tail := by
      have : pathArcs (P j) = (P j).zip (P j).tail := by
        clear hfirst; induction P j with
        | nil => rfl
        | cons a r ih => cases r with | nil => rfl | cons b r' => simp [pathArcs_cons_cons, ih]
      exact this ▸ (hEq ▸ hfirst j)
    exact harc hij (s, first i) h1 h2
  rw [← card_outVerts_eq_flowValue, ← himg, Finset.card_image_of_injective _ hinj_first,
    Finset.card_fin]

/-- **Single-query augmenting-path characterization** (Section 4, `main.tex:321-329`): for
distinct terminals `s ≠ t` and a valid unit-vertex-capacity edge set `F`, an augmenting path
exists in `fullSplitDigraph G s t F` if and only if `G` admits `flowValue s F + 1` distinct,
pairwise internally vertex-disjoint simple `s`–`t` paths. -/
theorem exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ [Finite V] [DecidableEq V]
    {G : Digraph V} {s t : V} (hst : s ≠ t) {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) :
    (∃ π, (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π) ↔
      HasKDisjointPaths G s t (flowValue s F + 1) := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨hF', hval'⟩ := augmentEdges_isUnitVertexFlow_and_value hF hπ
    have hlen : (extractPaths (augmentEdges F π) s t).length = flowValue s F + 1 := by
      rw [extractPaths_length, hval']
    have hdisj := extractPaths_isKDisjointPaths hF'
    refine ⟨fun i => (extractPaths (augmentEdges F π) s t)[(Fin.cast hlen.symm i).1], ?_, ?_, ?_⟩
    · intro i j hEq
      have h' := hdisj.1 hEq
      exact Fin.cast_injective hlen.symm h'
    · intro i
      exact hdisj.2.1 (Fin.cast hlen.symm i)
    · intro i j hij
      exact hdisj.2.2 (fun h => hij (Fin.cast_injective hlen.symm h))
  · rintro ⟨P, hP⟩
    obtain ⟨hFP, hvalP⟩ := edgesOfPaths_isUnitVertexFlow hst hP
    have hst' : (unitSplitNetwork G s t).s ≠ (unitSplitNetwork G s t).t := by simp
    have hnotmax : ¬ (toSplitFlow hF).IsMaxFlow := by
      intro hmax
      have hle := hmax (toSplitFlow hFP)
      rw [toSplitFlow_value hF, toSplitFlow_value hFP, hvalP] at hle
      omega
    rw [(toSplitFlow hF).isMaxFlow_iff_not_exists_augmentingPath hst', not_not] at hnotmax
    obtain ⟨π, hπ⟩ := hnotmax
    exact ⟨π, (isDipath_fullSplitDigraph_iff_isAugmentingPath hF π).mpr hπ⟩

/-- **Collapsed split-graph augmenting-path characterization** (Section 4, `main.tex:286-329`):
an augmenting path exists in the paper's collapsed split-graph `collapsedSplitDigraph G s t F`
if and only if `G` admits `flowValue s F + 1` distinct, pairwise internally vertex-disjoint
simple `s`–`t` paths. -/
theorem exists_collapsedSplitDigraph_dipath_iff_hasKDisjointPaths_succ [Finite V] [DecidableEq V]
    {G : Digraph V} {s t : V} (hst : s ≠ t) {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) :
    (∃ p, (collapsedSplitDigraph G s t F).IsDipath (.outV s) (.outV t) p) ↔
      HasKDisjointPaths G s t (flowValue s F + 1) :=
  (exists_collapsedSplitDigraph_dipath_iff_fullSplitDigraph hF hst).trans
    (exists_fullSplitDigraph_dipath_iff_hasKDisjointPaths_succ hst hF)

/-- **Menger vertex-cut bridge** for non-adjacent terminals `s ≠ t`, `¬ G.Adj s t`: `G` admits
`k` distinct, pairwise internally vertex-disjoint simple `s`–`t` paths if and only if every
`s`–`t` vertex cut of `G` has cardinality at least `k`. Directly derived from
`Cslib.Algorithms.Lean.MaxFlow.exists_internallyDisjoint_iff_forall_isVertexCut`. -/
theorem hasKDisjointPaths_iff_forall_isVertexCut [Finite V] {G : Digraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ G.Adj s t) (k : ℕ) :
    HasKDisjointPaths G s t k ↔ ∀ T : Finset V, G.IsVertexCut s t T → k ≤ T.card := by
  rw [← exists_internallyDisjoint_iff_forall_isVertexCut G s t k]
  constructor
  · rintro ⟨P, _, hdi, hint⟩
    exact ⟨P, hdi, hint⟩
  · rintro ⟨P, hdi, hint⟩
    refine ⟨P, fun i j hEq => ?_, hdi, hint⟩
    by_contra hij
    -- Every simple `s`–`t` path when `¬ G.Adj s t` has an intermediate vertex `v ≠ s, t`.
    rcases hp : P i with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · have := (hdi i).2.1; rw [hp] at this; simp at this
    · have hs := (hdi i).2.1; have ht := (hdi i).2.2.1
      rw [hp] at hs ht
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hs ht
      exact hst (hs.symm.trans ht)
    · have hs := (hdi i).2.1; rw [hp] at hs
      simp only [List.head?_cons, Option.some.injEq] at hs; subst hs
      have hnd := (hdi i).1; rw [hp] at hnd
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have hch := (hdi i).2.2.2; rw [hp, List.isChain_cons_cons] at hch
      have hbt : b ≠ t := fun h => hadj (h ▸ hch.1)
      have hb1 : b ∈ P i := by rw [hp]; simp
      have hb2 : b ∈ P j := hEq ▸ hb1
      exact (hint hij b hb1 hb2).elim hab.symm hbt

end CompletenessAndMenger

end Papers.arxiv_2502_16506

