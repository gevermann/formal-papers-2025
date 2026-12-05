module

public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2512_08601.ExampleCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Traveling Salesman Problem (TSP) Example

Formalization of the Traveling Salesman Problem instantiation (`sec:TSP`, L637–698, Figure 3,
and Appendix B.1, L2217–2276) of Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- `tspDDP`, `tspPrefixOk`, `tspRel`, Karp–Held conditions (`tspRel_isKHCompatible`),
  Assumptions 3–5 (`tsp_hasBoundedObjectiveExtension`, `tspRel_preservesStateInfty`,
  `tsp_hasPartialToFeasible`).
- Explicit transition law (`tsp_khStep_nil_zero`, `tsp_khStep_succ`, `tsp_khStep_final`,
  `tsp_khStep_stateInfty`), extension `tspExtension`, incremental reward `tspIncrReward`
  (`eq:iota_tsp_appendix`), and additive SDP `tspSDP` representing `tspDDP`.
- Edge-disjointness penalty bound (`tspExtension_penalty_bounds`, L697/L2274), `thm:approximation`
  instantiation (`tsp_khSDP_approx`), and Figure 3 witness (`tspFig3_witness`).
-/

@[expose] public section

open ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2512_08601

section TSP

/-- Directed transition edge list `[(x₀, x₁), ..., (x_{k-1}, x_k)]` along a route `x`. -/
def tspEdges {A : Type*} : List A → List (A × A)
  | [] => []
  | [_] => []
  | a :: b :: xs => (a, b) :: tspEdges (b :: xs)

/-- Route cost `∑_{j=0}^{l-1} c[x_j, x_{j+1}]` along a route `x : List (Fin d)`. -/
def tspCost {d : ℕ} (c : Fin d → Fin d → ℝ) (x : List (Fin d)) : ℝ :=
  ((tspEdges x).map fun e ↦ c e.1 e.2).sum

private lemma tspEdges_map_fst {A : Type*} (x : List A) :
    (tspEdges x).map Prod.fst = x.dropLast := by
  match x with
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => simp [tspEdges, List.dropLast_cons_of_ne_nil, tspEdges_map_fst (b :: xs)]

private lemma tspEdges_nodup {A : Type*} {x : List A} (h : x.dropLast.Nodup) :
    (tspEdges x).Nodup := List.Nodup.of_map Prod.fst (by rwa [tspEdges_map_fst])

private lemma tspEdges_append {A : Type*} (x u : List A) :
    tspEdges (x ++ u) = tspEdges x ++
      ((match x.getLast?, u with | some a, b :: _ => [(a, b)] | _, _ => []) ++ tspEdges u) := by
  match x with
  | [] => simp [tspEdges]
  | [a] => cases u <;> simp [tspEdges]
  | a :: b :: xs =>
    have hgl : (a :: b :: xs).getLast? = (b :: xs).getLast? := by simp [List.getLast?_cons]
    change (a, b) :: tspEdges ((b :: xs) ++ u) = _
    rw [tspEdges_append (b :: xs) u, hgl]; simp [tspEdges]

private lemma tspCost_append {d : ℕ} (c : Fin d → Fin d → ℝ) (x u : List (Fin d)) :
    tspCost c (x ++ u) = tspCost c x +
      (match x.getLast?, u with | some a, b :: _ => c a b | _, _ => 0) + tspCost c u := by
  simp only [tspCost, tspEdges_append, List.map_append, List.sum_append]
  cases x.getLast? <;> cases u <;> simp; ring

/-- Sum-over-`Fin` characterization of `tspCost`. -/
theorem tspCost_eq_sum {d : ℕ} (c : Fin d → Fin d → ℝ) (x : List (Fin d)) :
    tspCost c x = ∑ j : Fin (x.length - 1),
      c (x[j.1]'(by omega)) (x[j.1 + 1]'(by omega)) := by
  match x with
  | [] => simp [tspCost, tspEdges]
  | [a] => simp [tspCost, tspEdges]
  | a :: b :: xs =>
    simp only [tspCost, tspEdges, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_one_sub_one, Fin.sum_univ_succ]
    congr 1; simpa [tspCost, List.length_cons, Nat.add_one_sub_one] using tspCost_eq_sum c (b :: xs)

/-- Traveling Salesman Problem (`sec:TSP`, L640–641) as a DDP over `Fin d` (`[NeZero d]`). -/
def tspDDP (d : ℕ) [NeZero d] :
    DDP {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j} (Fin d) where
  fintypeA := inferInstance
  feasible := {x : List (Fin d) |
    x.length = d + 1 ∧ x.head? = some 0 ∧ x.getLast? = some 0 ∧ ∀ a : Fin d, a ∈ x}
  feasible_nonempty := ⟨List.finRange d ++ [0], by simp, by
    rw [List.head?_append_of_ne_nil _ (by simp [NeZero.ne d]), List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by simp [NeZero.pos d])]; simp, by simp, fun a ↦ by simp⟩
  obj x c := -tspCost c.1 x

@[simp, grind =]
theorem tspDDP_feasible_iff (d : ℕ) [NeZero d] (x : List (Fin d)) :
    x ∈ (tspDDP d).feasible ↔
      x.length = d + 1 ∧ x.head? = some 0 ∧ x.getLast? = some 0 ∧ ∀ a : Fin d, a ∈ x := Iff.rfl

@[simp, grind =]
theorem tspDDP_obj (d : ℕ) [NeZero d] (x : List (Fin d))
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) :
    (tspDDP d).obj x c = -tspCost c.1 x := rfl

private lemma finRange_tour_feasible (d : ℕ) [NeZero d] :
    List.finRange d ++ [0] ∈ (tspDDP d).feasible :=
  ⟨by simp, by rw [List.head?_append_of_ne_nil _ (by simp [NeZero.ne d]), List.head?_eq_getElem?,
    List.getElem?_eq_getElem (by simp [NeZero.pos d])]; simp, by simp, fun a ↦ by simp⟩

theorem tspDDP_isFinite (d : ℕ) [NeZero d] : (tspDDP d).IsFinite :=
  ddp_isFinite_of_bounded (d + 1) fun x hx ↦ ((tspDDP_feasible_iff d x).mp hx).1.le

theorem tspDDP_depth (d : ℕ) [NeZero d] : (tspDDP d).depth (tspDDP_isFinite d) = d + 1 :=
  ddp_depth_eq _ (d + 1) (fun x hx ↦ ((tspDDP_feasible_iff d x).mp hx).1.le)
    ⟨List.finRange d ++ [0], finRange_tour_feasible d, by simp⟩

/-- Valid non-empty, non-final TSP prefix (`1 ≤ length ≤ d`, `x₀ = 0`, distinct cities). -/
def tspPrefixOk (d : ℕ) [NeZero d] (x : List (Fin d)) : Prop :=
  1 ≤ x.length ∧ x.length ≤ d ∧ x.head? = some 0 ∧ x.Nodup

private lemma tspDropLast_nodup_of_feasible {d : ℕ} [NeZero d] {x : List (Fin d)}
    (hx : x ∈ (tspDDP d).feasible) :
    x.dropLast.Nodup ∧ x.dropLast.length = d ∧ ∀ a : Fin d, a ∈ x.dropLast := by
  rcases (tspDDP_feasible_iff d x).mp hx with ⟨hlen, hhead, hlast, hcov⟩
  have hne : x ≠ [] := List.ne_nil_of_length_eq_add_one hlen
  have hgl : x.getLast hne = 0 :=
    Option.some.inj (by rw [← hlast, List.getLast?_eq_some_getLast hne])
  have hdl : x = x.dropLast ++ [0] := by simpa [hgl] using (List.dropLast_append_getLast hne).symm
  have hdl_len : x.dropLast.length = d := by simp [List.length_dropLast, hlen]
  have hdl_ne : x.dropLast ≠ [] := fun h0 ↦ by simp [h0] at hdl_len; exact NeZero.ne d hdl_len.symm
  have hx_head : (x.dropLast ++ [0]).head? = some 0 := hdl ▸ hhead
  rw [List.head?_append_of_ne_nil _ hdl_ne] at hx_head
  have h0_mem : (0 : Fin d) ∈ x.dropLast := List.mem_of_head? hx_head
  have hdl_cov : ∀ a : Fin d, a ∈ x.dropLast := fun a ↦ by
    have ha := hcov a; rw [hdl, List.mem_append, List.mem_singleton] at ha
    exact ha.elim id fun h0 ↦ h0 ▸ h0_mem
  have hsub : (Finset.univ : Finset (Fin d)) ⊆ x.dropLast.toFinset :=
    fun a _ ↦ List.mem_toFinset.mpr (hdl_cov a)
  have hcard : x.dropLast.toFinset.card = x.dropLast.length := le_antisymm
    (List.toFinset_card_le _) (by simpa [hdl_len] using Finset.card_le_card hsub)
  exact ⟨Multiset.coe_nodup.mp ((Multiset.toFinset_card_eq_card_iff_nodup).mp hcard),
    hdl_len, hdl_cov⟩

private lemma tspPrefixOk_ext_feasible {d : ℕ} [NeZero d] {x : List (Fin d)}
    (hx : tspPrefixOk d x) :
    x ++ ((List.finRange d).filter (· ∉ x) ++ [0]) ∈ (tspDDP d).feasible := by
  let rest := (List.finRange d).filter (· ∉ x)
  have hnd : (x ++ rest).Nodup := List.nodup_append.mpr ⟨hx.2.2.2, (List.nodup_finRange d).filter _,
    fun a ha b hb hab ↦ by simp [rest, hab ▸ ha] at hb⟩
  have hcov : ∀ a : Fin d, a ∈ x ++ rest := fun a ↦ by
    by_cases ha : a ∈ x <;> [exact List.mem_append_left _ ha;
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange a, by simp [ha]⟩)]
  have hlen : x.length + rest.length = d := by
    rw [← List.length_append, ← List.toFinset_card_of_nodup hnd]
    simp [Finset.eq_univ_iff_forall.mpr fun a ↦ List.mem_toFinset.mpr (hcov a)]
  have hxne : x ≠ [] := fun h0 ↦ by have := hx.1; simp [h0] at this
  rw [tspDDP_feasible_iff]
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; change
      x.length + (rest.length + 1) = d + 1; omega,
    by rw [List.head?_append_of_ne_nil _ hxne]; exact hx.2.2.1,
    by rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp, fun a ↦ ?_⟩
  rcases List.mem_append.mp (hcov a) with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_append_left _ h)

theorem tspDDP_mem_stateInfty_iff (d : ℕ) [NeZero d] (x : List (Fin d)) :
    x ∈ (tspDDP d).stateInfty ↔ ¬ (x = [] ∨ tspPrefixOk d x ∨ x ∈ (tspDDP d).feasible) := by
  rw [DDP.mem_stateInfty_iff, not_iff_not]; constructor
  · rintro ⟨u, hu⟩; have hdl := tspDropLast_nodup_of_feasible hu
    rcases x with _ | ⟨a, xs⟩
    · exact Or.inl rfl
    · right; have h0 := ((tspDDP_feasible_iff d _).mp hu).1
      have hlen_le : (a :: xs).length ≤ d + 1 := by simp at h0 ⊢; omega
      by_cases hfull : (a :: xs).length = d + 1
      · right; have hu0 : u = [] := List.length_eq_zero_iff.mp (by
          rw [List.length_append] at h0; omega)
        simpa [hu0] using hu
      · left; have hlen_d : (a :: xs).length ≤ d := by omega
        have hhead : (a :: xs).head? = some 0 := by
          simpa [List.head?_cons] using ((tspDDP_feasible_iff d _).mp hu).2.1
        have hdl_take : (a :: xs ++ u).dropLast = (a :: xs ++ u).take d := by
          rw [List.dropLast_eq_take, h0, Nat.add_one_sub_one]
        have htake : a :: xs = (a :: xs ++ u).dropLast.take (a :: xs).length := by
          rw [hdl_take, List.take_take, min_eq_left hlen_d, List.take_left]
        exact ⟨by simp, hlen_d, hhead, htake ▸ hdl.1.sublist (List.take_sublist _ _)⟩
  · rintro (rfl | hok | hfea)
    · exact (tspDDP d).feasible_nonempty
    · exact ⟨_, tspPrefixOk_ext_feasible hok⟩
    · exact ⟨[], by simpa using hfea⟩

/-- Traveling Salesman state equivalence `tspRel` (`L646–658`): equates `[]` (`s_e`), dead-end
strings (`s_∞`), valid routes (`s_{d+1}`), and legal prefixes `x` with identical visited set
and identical endpoint `x_l` (`s_∅` and `s_{(B, b)}`). -/
def tspRel (d : ℕ) [NeZero d] (x y : List (Fin d)) : Prop :=
  (x = [] ∧ y = []) ∨ (x ∈ (tspDDP d).stateInfty ∧ y ∈ (tspDDP d).stateInfty) ∨
  (x ∈ (tspDDP d).feasible ∧ y ∈ (tspDDP d).feasible) ∨
  (tspPrefixOk d x ∧ tspPrefixOk d y ∧ x.getLast? = y.getLast? ∧ ∀ a : Fin d, a ∈ x ↔ a ∈ y)

private lemma tspPrefixOk_not_mem_stateInfty {d : ℕ} [NeZero d] {x : List (Fin d)}
    (hx : tspPrefixOk d x) : x ∉ (tspDDP d).stateInfty := fun h ↦ h ⟨_, tspPrefixOk_ext_feasible hx⟩

private lemma tspPrefixOk_disjoint_feasible {d : ℕ} [NeZero d] {x : List (Fin d)}
    (hx : tspPrefixOk d x) : x ∉ (tspDDP d).feasible := fun h ↦ by
  have h1 := hx.2.1; have h2 := ((tspDDP_feasible_iff d x).mp h).1; omega

private lemma tspPrefixOk_length_eq {d : ℕ} [NeZero d] {x y : List (Fin d)} (hx : tspPrefixOk d x)
    (hy : tspPrefixOk d y) (hmem : ∀ a : Fin d, a ∈ x ↔ a ∈ y) : x.length = y.length := by
  rw [← List.toFinset_card_of_nodup hx.2.2.2, ← List.toFinset_card_of_nodup hy.2.2.2]
  congr 1; exact List.toFinset.ext hmem

private lemma tspRel_equivalence (d : ℕ) [NeZero d] : Equivalence (tspRel d) where
  refl x := by
    by_cases hx : x ∈ (tspDDP d).stateInfty
    · exact Or.inr (Or.inl ⟨hx, hx⟩)
    · rw [tspDDP_mem_stateInfty_iff, not_not] at hx
      rcases hx with rfl | hok | hfea
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hok, hok, rfl, fun _ ↦ Iff.rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hfea, hfea⟩))
  symm := by
    rintro x y (⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hl, hm⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, hl.symm, fun a ↦ (hm a).symm⟩))
  trans := by
    rintro x y z (⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hl1, hm1⟩)
      (⟨hy0, hz0⟩ | ⟨hy2, hz⟩ | ⟨hy2, hz⟩ | ⟨hy2, hz, hl2, hm2⟩)
    · exact Or.inl ⟨rfl, hz0⟩
    · exact False.elim ((tspDDP d).nil_not_mem_stateInfty hy2)
    · exact False.elim (by have := ((tspDDP_feasible_iff d []).mp hy2).1; simp at this)
    · exact False.elim (by have := hy2.1; simp at this)
    · exact False.elim ((tspDDP d).nil_not_mem_stateInfty (hy0 ▸ hy))
    · exact Or.inr (Or.inl ⟨hx, hz⟩)
    · exact False.elim ((tspDDP d).not_mem_stateInfty_of_mem hy2 hy)
    · exact False.elim (tspPrefixOk_not_mem_stateInfty hy2 hy)
    · exact False.elim (by have := ((tspDDP_feasible_iff d y).mp hy).1; simp [hy0] at this)
    · exact False.elim ((tspDDP d).not_mem_stateInfty_of_mem hy hy2)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hz⟩))
    · exact False.elim (tspPrefixOk_disjoint_feasible hy2 hy)
    · exact False.elim (by have := hy.1; simp [hy0] at this)
    · exact False.elim (tspPrefixOk_not_mem_stateInfty hy hy2)
    · exact False.elim (tspPrefixOk_disjoint_feasible hy hy2)
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hz, hl1.trans hl2, fun a ↦ (hm1 a).trans (hm2 a)⟩))

/-- `tspRel` is a right congruence on `List (Fin d)`. -/
theorem tspRel_isRightCongruence (d : ℕ) [NeZero d] : IsRightCongruence (tspRel d) := by
  refine ⟨tspRel_equivalence d, fun x y u hxy ↦ ?_⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hlast, hmem⟩
  · exact (tspRel_equivalence d).refl u
  · exact Or.inr (Or.inl ⟨(tspDDP d).append_mem_stateInfty hx u,
      (tspDDP d).append_mem_stateInfty hy u⟩)
  · cases u with
    | nil =>
      rw [List.append_nil, List.append_nil]
      exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
    | cons a u' =>
      have hbad : ∀ z ∈ (tspDDP d).feasible, z ++ a :: u' ∈ (tspDDP d).stateInfty :=
        fun z hz ↦ (tspDDP d).mem_stateInfty_of_depth_lt (tspDDP_isFinite d) (by
          rw [tspDDP_depth, List.length_append, List.length_cons,
            ((tspDDP_feasible_iff d z).mp hz).1]; omega)
      exact Or.inr (Or.inl ⟨hbad x hx, hbad y hy⟩)
  · cases u with
    | nil =>
      rw [List.append_nil, List.append_nil]
      exact Or.inr (Or.inr (Or.inr ⟨hx, hy, hlast, hmem⟩))
    | cons a u' =>
      have hlen := tspPrefixOk_length_eq hx hy hmem
      have hnx : x ≠ [] := fun h ↦ by have := hx.1; simp [h] at this
      have hny : y ≠ [] := fun h ↦ by have := hy.1; simp [h] at this
      have hnu : a :: u' ≠ [] := List.cons_ne_nil _ _
      have hfea_iff : x ++ (a :: u') ∈ (tspDDP d).feasible ↔
          y ++ (a :: u') ∈ (tspDDP d).feasible := by
        simp only [tspDDP_feasible_iff, List.length_append, hlen,
          List.head?_append_of_ne_nil _ hnx, List.head?_append_of_ne_nil _ hny,
          hx.2.2.1, hy.2.2.1, List.getLast?_append_of_ne_nil _ hnu, List.mem_append, hmem]
      have hok_iff : tspPrefixOk d (x ++ (a :: u')) ↔ tspPrefixOk d (y ++ (a :: u')) := by
        simp only [tspPrefixOk, List.length_append, hlen, List.head?_append_of_ne_nil _ hnx,
          List.head?_append_of_ne_nil _ hny, hx.2.2.1, hy.2.2.1, List.nodup_append, hx.2.2.2,
          hy.2.2.2, true_and]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          ⟨fun h z hz b hb ↦ h z ((hmem z).mpr hz) b hb,
           fun h z hz b hb ↦ h z ((hmem z).mp hz) b hb⟩
      by_cases hfea : x ++ (a :: u') ∈ (tspDDP d).feasible
      · exact Or.inr (Or.inr (Or.inl ⟨hfea, hfea_iff.mp hfea⟩))
      · by_cases hok : tspPrefixOk d (x ++ (a :: u'))
        · exact Or.inr (Or.inr (Or.inr ⟨hok, hok_iff.mp hok,
            by rw [List.getLast?_append_of_ne_nil _ hnu, List.getLast?_append_of_ne_nil _ hnu],
            fun z ↦ by simp only [List.mem_append, hmem]⟩))
        · have hinf : ∀ z, z ≠ [] → ¬ tspPrefixOk d z → z ∉ (tspDDP d).feasible →
              z ∈ (tspDDP d).stateInfty := fun z hz1 hz2 hz3 ↦
            (tspDDP_mem_stateInfty_iff d z).mpr (by rintro (h | h | h) <;> contradiction)
          exact Or.inr (Or.inl ⟨hinf _ (by simp) hok hfea,
            hinf _ (by simp) (hok_iff.not.mp hok) (hfea_iff.not.mp hfea)⟩)

/-- `tspRel` has finite rank over `List (Fin d)`. -/
theorem tspRel_hasFiniteRank (d : ℕ) [NeZero d] : HasFiniteRank (tspRel d) :=
  hasFiniteRank_of_bounded (tspRel d) (d + 1) (List.replicate (d + 2) 0) fun x ↦
    if h : x.length ≤ d + 1 then Or.inl h
    else Or.inr (Or.inr (Or.inl ⟨(tspDDP d).mem_stateInfty_of_depth_lt (tspDDP_isFinite d)
      (by rw [tspDDP_depth]; omega), (tspDDP d).mem_stateInfty_of_depth_lt (tspDDP_isFinite d)
      (by rw [tspDDP_depth]; simp)⟩))

/-- `tspRel` preserves `stateInfty` (`assum:s_infinity`). -/
theorem tspRel_preservesStateInfty (d : ℕ) [NeZero d] :
    PreservesStateInfty (tspDDP d) (tspRel d) := fun _ hx _ hy ↦ Or.inr (Or.inl ⟨hx, hy⟩)

/-- Verification of Karp–Held compatibility (`thm:KH` conditions (i)–(ii)) for TSP. -/
theorem tspRel_isKHCompatible (d : ℕ) [NeZero d] : IsKHCompatible (tspDDP d) (tspRel d) := by
  refine ⟨⟨tspRel_isRightCongruence d, tspRel_hasFiniteRank d, ?_⟩, ?_⟩
  · intro x y hxy; rw [DDP.simPi_iff_forall]; intro u
    rcases (tspRel_isRightCongruence d).2 x y u hxy with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _, _⟩
    · rw [h1, h2]
    · exact iff_of_false (fun hm ↦ (tspDDP d).not_mem_stateInfty_of_mem hm h1)
        (fun hm ↦ (tspDDP d).not_mem_stateInfty_of_mem hm h2)
    · exact iff_of_true h1 h2
    · exact iff_of_false (tspPrefixOk_disjoint_feasible h1) (tspPrefixOk_disjoint_feasible h2)
  · intro x y u v hxy hxu hxv c
    rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, _, hl, _⟩
    · ring
    · exact False.elim (hx ⟨u, hxu⟩)
    · have hu : u = [] := List.length_eq_zero_iff.mp (by
        have h1 := ((tspDDP_feasible_iff d _).mp hxu).1
        have h2 := ((tspDDP_feasible_iff d x).mp hx).1
        rw [List.length_append, h2] at h1; omega)
      have hv : v = [] := List.length_eq_zero_iff.mp (by
        have h1 := ((tspDDP_feasible_iff d _).mp hxv).1
        have h2 := ((tspDDP_feasible_iff d x).mp hx).1
        rw [List.length_append, h2] at h1; omega)
      rw [hu, hv, List.append_nil, List.append_nil]
    · have happ : ∀ w : List (Fin d),
          (tspDDP d).obj (x ++ w) c - (tspDDP d).obj (y ++ w) c =
            tspCost c.1 y - tspCost c.1 x := fun w ↦ by
        simp only [tspDDP_obj]; rw [tspCost_append, tspCost_append, hl]; ring
      rw [happ u, happ v]

/-- Verification of Assumption 3 (`assum:x_extension`) for TSP. -/
theorem tsp_hasBoundedObjectiveExtension (d : ℕ) [NeZero d] :
    HasBoundedObjectiveExtension (tspDDP d) (tspDDP_isFinite d) := by
  intro x hx; refine ⟨[], by simpa using hx, ?_, fun _ ↦ by simp⟩
  rw [List.append_nil, ((tspDDP_feasible_iff d x).mp hx).1, tspDDP_depth]

/-- Verification of Assumption 5 (`assum:partial_to_feasible`) for TSP. -/
theorem tsp_hasPartialToFeasible (d : ℕ) [NeZero d] :
    HasPartialToFeasible (tspDDP d) (tspRel d) := by
  intro x hx; rw [tspDDP_mem_stateInfty_iff, not_not] at hx
  rcases hx with rfl | hok | hfea
  · exact ⟨List.finRange d ++ [0], List.finRange d ++ [0], finRange_tour_feasible d,
      (tspRel_equivalence d).refl _⟩
  · exact ⟨_, _, tspPrefixOk_ext_feasible hok, (tspRel_equivalence d).refl _⟩
  · exact ⟨[], x, hfea, by simpa using (tspRel_equivalence d).refl x⟩

/-- Empty-word normalization for `tspDDP`. -/
theorem tsp_nil_obj (d : ℕ) [NeZero d] :
    ([] : List (Fin d)) ∈ (tspDDP d).feasible →
      ∀ c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}, (tspDDP d).obj [] c = 0 :=
  fun h _ ↦ by have := ((tspDDP_feasible_iff d []).mp h).1; simp at this

/-! #### TSP Transition Law (`L662–669`), Explicit `tg` / `ι`, Penalty `M`, and Fig. 3 -/

/-- TSP Karp–Held transition from `s_e = [e]` on home-base city `0` (`L664`). -/
theorem tsp_khStep_nil_zero (d : ℕ) [NeZero d] :
    (khSDP (tspDDP d) (tspRel d) (tspRel_isKHCompatible d)).step (Quot.mk _ []) 0 =
      Quot.mk _ [0] := rfl

/-- TSP Karp–Held transition to a new unvisited city (`L665–666`). -/
theorem tsp_khStep_succ {d : ℕ} [NeZero d] {x : List (Fin d)} (hx : tspPrefixOk d x)
    {a : Fin d} (ha : a ∉ x) {y : List (Fin d)} (hy : tspPrefixOk d y)
    (hlast : y.getLast? = some a) (hmem : ∀ z : Fin d, z ∈ y ↔ z ∈ x ∨ z = a) :
    (khSDP (tspDDP d) (tspRel d) (tspRel_isKHCompatible d)).step (Quot.mk _ x) a =
      Quot.mk _ y := by
  rw [khSDP_step_mk]
  have hne_x : x ≠ [] := fun h ↦ by have := hx.1; simp [h] at this
  have hnd : (x ++ [a]).Nodup := List.nodup_append.mpr ⟨hx.2.2.2, List.nodup_singleton a,
    fun z hz1 b hb hzb ↦ by rw [List.mem_singleton] at hb; exact ha (hb ▸ hzb ▸ hz1)⟩
  have hlen : (x ++ [a]).length ≤ d := by
    rw [← List.toFinset_card_of_nodup hnd]; simpa using Finset.card_le_univ (x ++ [a]).toFinset
  refine Quot.sound (Or.inr (Or.inr (Or.inr ⟨⟨by simp, hlen,
    by rw [List.head?_append_of_ne_nil _ hne_x]; exact hx.2.2.1, hnd⟩, hy,
    by simp [hlast], fun z ↦ by simpa [List.mem_append, List.mem_singleton] using (hmem z).symm⟩)))

/-- TSP Karp–Held final step returning to home base `0` when all `d` cities are visited
(`L667`). -/
theorem tsp_khStep_final {d : ℕ} [NeZero d] {x : List (Fin d)} (hx : tspPrefixOk d x)
    (hlen : x.length = d) :
    let hKH := tspRel_isKHCompatible d
    (khSDP (tspDDP d) (tspRel d) hKH).step (Quot.mk _ x) 0 =
        Quot.mk _ (List.finRange d ++ [0]) ∧
      (khSDP (tspDDP d) (tspRel d) hKH).step (Quot.mk _ x) 0 ∈
        (khSDP (tspDDP d) (tspRel d) hKH).final := by
  intro hKH
  have hcov : ∀ a : Fin d, a ∈ x := fun a ↦ List.mem_toFinset.mp (Finset.eq_univ_of_card x.toFinset
    (by rw [List.toFinset_card_of_nodup hx.2.2.2, hlen, Fintype.card_fin]) ▸ Finset.mem_univ a)
  have hne_x : x ≠ [] := fun h ↦ by have := hx.1; simp [h] at this
  have hfea : x ++ [0] ∈ (tspDDP d).feasible := (tspDDP_feasible_iff d _).mpr
    ⟨by simp [hlen], by rw [List.head?_append_of_ne_nil _ hne_x]; exact hx.2.2.1, by simp,
     fun a ↦ List.mem_append_left _ (hcov a)⟩
  rw [khSDP_step_mk]
  exact ⟨Quot.sound (Or.inr (Or.inr (Or.inl ⟨hfea, finRange_tour_feasible d⟩))),
    (mem_khFinal_iff (tspDDP d) (tspRel d) hKH (tsp_nil_obj d) _).mpr hfea⟩

/-- TSP Karp–Held transition entering `s_∞` on illegal continuations (`L668`). -/
theorem tsp_khStep_stateInfty {d : ℕ} [NeZero d] (x : List (Fin d)) (a : Fin d)
    (hinf : x ++ [a] ∈ (tspDDP d).stateInfty) :
    (khSDP (tspDDP d) (tspRel d) (tspRel_isKHCompatible d)).step (Quot.mk _ x) a =
      khStateInfty (tspDDP d) (tspRel d) (tspDDP_isFinite d) := by
  rw [khSDP_step_mk, eq_khStateInfty_iff (tspDDP d) (tspRel d) (tspDDP_isFinite d)
    (tspRel_isKHCompatible d) (tspRel_preservesStateInfty d)]
  exact hinf

/-- Longest legal TSP prefix length (`L2253`). -/
noncomputable def tspValidLen (d : ℕ) [NeZero d] (x : List (Fin d)) : ℕ :=
  validPrefixLen (fun z ↦ z ∉ (tspDDP d).stateInfty) x

/-- Explicit Karp–Held extension `tg(x; c) = -cost(x_valid)` for TSP (`L2253`). -/
noncomputable def tspExtension (d : ℕ) [NeZero d]
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) (x : List (Fin d)) : ℝ :=
  -tspCost c.1 (x.take (tspValidLen d x))

private lemma tspExtension_eq_of_not_mem {d : ℕ} [NeZero d]
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) {x : List (Fin d)}
    (hx : x ∉ (tspDDP d).stateInfty) : tspExtension d c x = -tspCost c.1 x := by
  rw [tspExtension, tspValidLen, validPrefixLen_eq_of (tspDDP d).nil_not_mem_stateInfty hx,
    List.take_length]

private lemma tspExtension_append_singleton_of_mem {d : ℕ} [NeZero d]
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) {x : List (Fin d)} (a : Fin d)
    (hxa : x ++ [a] ∈ (tspDDP d).stateInfty) :
    tspExtension d c (x ++ [a]) = tspExtension d c x := by
  rw [tspExtension, tspExtension, tspValidLen, tspValidLen,
    take_validPrefixLen_append_singleton_of_bad (tspDDP d).nil_not_mem_stateInfty a
      (not_not.mpr hxa)]

/-- Explicit incremental reward `ι_TSP(s, a; c)` (`eq:iota_tsp_appendix`, L2255–2264). -/
noncomputable def tspIncrReward (d : ℕ) [NeZero d] (s : Quot (tspRel d)) (a : Fin d)
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) : ℝ :=
  Quot.liftOn s (fun x ↦ tspExtension d c (x ++ [a]) - tspExtension d c x)
    (fun x y hxy ↦ by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, hl, hmem⟩
      · rfl
      · rw [tspExtension_append_singleton_of_mem c a ((tspDDP d).append_mem_stateInfty hx [a]),
          tspExtension_append_singleton_of_mem c a ((tspDDP d).append_mem_stateInfty hy [a]),
          sub_self, sub_self]
      · have hbad : ∀ z ∈ (tspDDP d).feasible, z ++ [a] ∈ (tspDDP d).stateInfty :=
          fun z hz ↦ (tspDDP d).mem_stateInfty_of_depth_lt (tspDDP_isFinite d) (by
            rw [tspDDP_depth, List.length_append, List.length_singleton,
              ((tspDDP_feasible_iff d z).mp hz).1]; omega)
        rw [tspExtension_append_singleton_of_mem c a (hbad x hx),
          tspExtension_append_singleton_of_mem c a (hbad y hy), sub_self, sub_self]
      · have hxy_a := (tspRel_isRightCongruence d).2 x y [a]
          (Or.inr (Or.inr (Or.inr ⟨hx, hy, hl, hmem⟩)))
        have hsim := (tspDDP d).simPi_mem_stateInfty_iff ((tspRel_isKHCompatible d).1.2.2 _ _ hxy_a)
        by_cases hxa : x ++ [a] ∈ (tspDDP d).stateInfty
        · rw [tspExtension_append_singleton_of_mem c a hxa,
            tspExtension_append_singleton_of_mem c a (hsim.mp hxa), sub_self, sub_self]
        · have hya : y ++ [a] ∉ (tspDDP d).stateInfty := fun hyi ↦ hxa (hsim.mpr hyi)
          have hx0 : x ∉ (tspDDP d).stateInfty :=
            fun h ↦ hxa ((tspDDP d).append_mem_stateInfty h [a])
          have hy0 : y ∉ (tspDDP d).stateInfty :=
            fun h ↦ hya ((tspDDP d).append_mem_stateInfty h [a])
          rw [tspExtension_eq_of_not_mem c hxa, tspExtension_eq_of_not_mem c hx0,
            tspExtension_eq_of_not_mem c hya, tspExtension_eq_of_not_mem c hy0,
            tspCost_append, tspCost_append, hl]; ring)

/-- Value of `tspIncrReward` along a legal route extension (`eq:iota_tsp_appendix`). -/
theorem tspIncrReward_of_prefixOk {d : ℕ} [NeZero d] {x : List (Fin d)} (hx : tspPrefixOk d x)
    {a : Fin d} (hxa : x ++ [a] ∉ (tspDDP d).stateInfty)
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) :
    tspIncrReward d (Quot.mk _ x) a c = -c.1 (x.getLast?.getD 0) a := by
  have hx0 : x ∉ (tspDDP d).stateInfty := fun h ↦ hxa ((tspDDP d).append_mem_stateInfty h [a])
  have hne : x ≠ [] := fun h ↦ by have := hx.1; simp [h] at this
  change tspExtension d c (x ++ [a]) - tspExtension d c x = _
  rw [tspExtension_eq_of_not_mem c hxa, tspExtension_eq_of_not_mem c hx0, tspCost_append,
    List.getLast?_eq_some_getLast hne]
  simp [tspCost, tspEdges]

/-- Zero incremental reward for starting at city `0` from `s_e` (`L2259`). -/
theorem tspIncrReward_nil_zero {d : ℕ} [NeZero d]
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) :
    tspIncrReward d (Quot.mk _ []) 0 c = 0 := by
  have h0 : [0] ∉ (tspDDP d).stateInfty := tspPrefixOk_not_mem_stateInfty
    ⟨by simp, NeZero.pos d, by simp, List.nodup_singleton 0⟩
  change tspExtension d c [0] - tspExtension d c [] = 0
  rw [tspExtension_eq_of_not_mem c h0,
    tspExtension_eq_of_not_mem c (tspDDP d).nil_not_mem_stateInfty]
  simp [tspCost, tspEdges]

/-- Vanishing of `tspIncrReward` upon entering `s_∞` (`L2263`). -/
theorem tspIncrReward_eq_zero_of_mem_stateInfty {d : ℕ} [NeZero d] {x : List (Fin d)} (a : Fin d)
    (hxa : x ++ [a] ∈ (tspDDP d).stateInfty)
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) :
    tspIncrReward d (Quot.mk _ x) a c = 0 := by
  change tspExtension d c (x ++ [a]) - tspExtension d c x = 0
  rw [tspExtension_append_singleton_of_mem c a hxa, sub_self]

/-- Zero incremental reward from `s_e` for every action `a` (`L695`, `L2262`). -/
theorem tspIncrReward_nil {d : ℕ} [NeZero d] (a : Fin d)
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) :
    tspIncrReward d (Quot.mk _ []) a c = 0 := by
  by_cases ha : a = 0
  · rw [ha]; exact tspIncrReward_nil_zero c
  · refine tspIncrReward_eq_zero_of_mem_stateInfty a ?_ c
    rw [tspDDP_mem_stateInfty_iff]
    rintro (h | h | h)
    · cases h
    · have := h.2.2.1; simp [ha] at this
    · have := ((tspDDP_feasible_iff d [a]).mp h).2.1; simp [ha] at this

/-- Explicit additive Karp–Held SDP representing `tspDDP` (`sec:TSP`, App. B.1). -/
noncomputable def tspSDP (d : ℕ) [NeZero d] :
    SDP {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j} (Fin d) (Quot (tspRel d)) where
  fintypeA := inferInstance
  fintypeS := @Fintype.ofFinite _ (tspRel_hasFiniteRank d)
  s0 := (khSDP (tspDDP d) (tspRel d) (tspRel_isKHCompatible d)).s0
  final := (khSDP (tspDDP d) (tspRel d) (tspRel_isKHCompatible d)).final
  step := (khSDP (tspDDP d) (tspRel d) (tspRel_isKHCompatible d)).step
  rewardStep ξ s a c := ξ + tspIncrReward d s a c

theorem tspSDP_isAdditive (d : ℕ) [NeZero d] :
    (tspSDP d).IsAdditive (tspIncrReward d) := fun _ _ _ _ ↦ rfl

theorem tspSDP_represents (d : ℕ) [NeZero d] : (tspSDP d).Represents (tspDDP d) :=
  sdp_represents_of_extension (tspDDP d) (tspRel d) (tspRel_isKHCompatible d) (tsp_nil_obj d)
    (tspSDP d) rfl rfl rfl (fun x c ↦ tspExtension d c x) (tspIncrReward d)
    (tspSDP_isAdditive d) (fun _ _ _ ↦ rfl)
    (fun c ↦ by
      rw [tspExtension_eq_of_not_mem c (tspDDP d).nil_not_mem_stateInfty]
      simp [tspCost, tspEdges])
    (fun x hx c ↦ tspExtension_eq_of_not_mem c ((tspDDP d).not_mem_stateInfty_of_mem hx))

/-- Edge-disjointness penalty bound (`L697`, `L2274`): any `M > ∑ i, ∑ j, c i j` works for TSP. -/
theorem tspExtension_penalty_bounds (d : ℕ) [NeZero d]
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j})
    {M : ℝ} (hM : ∑ i : Fin d, ∑ j : Fin d, c.1 i j < M) :
    (∀ z ∉ (tspDDP d).stateInfty,
      tspExtension d c z - M ≤ (tspDDP d).optVal (tspDDP_isFinite d) c) ∧
    (∀ x ∉ (tspDDP d).stateInfty, ∀ a' : Fin d, ∀ u : List (Fin d),
      (x ++ [a']) ++ u ∈ (tspDDP d).feasible →
      0 < M + (tspDDP d).obj ((x ++ [a']) ++ u) c - tspExtension d c x) := by
  have hsum_eq : ∑ e : Fin d × Fin d, c.1 e.1 e.2 = ∑ i : Fin d, ∑ j : Fin d, c.1 i j :=
    Fintype.sum_prod_type (fun e : Fin d × Fin d ↦ c.1 e.1 e.2)
  constructor
  · intro z hz; rw [tspExtension_eq_of_not_mem c hz]
    obtain ⟨x_opt, hx_opt, hx_val⟩ := (tspDDP d).exists_optVal_mem (tspDDP_isFinite d) c
    have hnd := tspEdges_nodup (tspDropLast_nodup_of_feasible hx_opt).1
    have hcost_le : tspCost c.1 x_opt ≤ ∑ i : Fin d, ∑ j : Fin d, c.1 i j := by
      rw [← hsum_eq, tspCost, ← List.sum_toFinset _ hnd]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ c.2 e.1 e.2
    have hcost_nn : 0 ≤ tspCost c.1 z := List.sum_nonneg fun r hr ↦ by
      rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; exact c.2 e.1 e.2
    rw [← hx_val, tspDDP_obj]; linarith
  · intro x hx a' u hfea; rw [tspExtension_eq_of_not_mem c hx, tspDDP_obj]
    have hnd_all : (tspEdges (x ++ (a' :: u))).Nodup :=
      tspEdges_nodup (tspDropLast_nodup_of_feasible (by simpa [List.append_assoc] using hfea)).1
    have happ := tspEdges_append x (a' :: u)
    rw [happ] at hnd_all
    have hnd_tail := hnd_all.of_append_right
    have h1 : tspCost c.1 ((x ++ [a']) ++ u) - tspCost c.1 x =
        (((match x.getLast?, a' :: u with
          | some a, b :: _ => [(a, b)] | _, _ => []) ++ tspEdges (a' :: u)).map
          fun e ↦ c.1 e.1 e.2).sum := by
      simp only [List.append_assoc, List.singleton_append, tspCost, happ, List.map_append,
        List.sum_append]
      cases x.getLast? with
      | none => simp
      | some a => simp
    have hdiff_le : tspCost c.1 ((x ++ [a']) ++ u) - tspCost c.1 x ≤
        ∑ i : Fin d, ∑ j : Fin d, c.1 i j := by
      rw [h1, ← hsum_eq]
      cases hgl : x.getLast? with
      | none =>
        simp only [hgl] at hnd_tail ⊢
        rw [← List.sum_toFinset _ hnd_tail]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ c.2 e.1 e.2
      | some a =>
        simp only [hgl] at hnd_tail ⊢
        rw [← List.sum_toFinset _ hnd_tail]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ c.2 e.1 e.2
    linarith

/-- Instantiation of `prop:V^*_co_problem` and `thm:approximation` on the Karp–Held MDP of TSP. -/
theorem tsp_khSDP_approx (d : ℕ) [NeZero d]
    (c : {c : Fin d → Fin d → ℝ // ∀ i j, 0 ≤ c i j}) :
    let P := tspDDP d; let r := tspRel d; let hfin := tspDDP_isFinite d
    let hKH := tspRel_isKHCompatible d; let hs_inf := tspRel_preservesStateInfty d
    let hext := tsp_hasBoundedObjectiveExtension d
    ∃ M0 > (0 : ℝ), ∀ M ≥ M0,
      coOptValue P r hfin hKH M (khSDP P r hKH).s0 c = P.optVal hfin c ∧
      ∀ {τ_seq : Fin (P.depth hfin + 2) → ℝ}, IsValidWeightSeq τ_seq →
        ∃ eps0 > (0 : ℝ), ∀ (V : Quot r → ℝ) (ε : ℝ) (π : Quot r → Fin d),
          V (khStateInfty P r hfin) = 0 →
          @IsTauApprox (Quot r) (@Fintype.ofFinite _ hKH.1.2.1)
            (tauFn (khLayer P r hfin hKH hext) τ_seq) V
            (fun s ↦ coOptValue P r hfin hKH M s c) ε → ε ≤ eps0 →
          @IsGreedyPolicy (Quot r) (Fin d) (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
            (detTrans (khSDP P r hKH).step)
            (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V π →
          let k := firstHitStep P r hfin hKH hs_inf hext π
          let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
          y ∈ P.feasible ∧
            P.optVal hfin c ≤ 2 * ε * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c :=
  exists_penalty_thm_approximation (tspDDP d) (tspRel d) (tspDDP_isFinite d)
    (tspRel_isKHCompatible d) (tspRel_preservesStateInfty d)
    (tsp_hasBoundedObjectiveExtension d) (tsp_hasPartialToFeasible d) (tsp_nil_obj d) c

/-- Concrete state equivalence and transition checks for TSP Figure 3 (`d = 3`, `L671–691`). -/
theorem tspFig3_witness :
    let P := tspDDP 3; let r := tspRel 3; let hKH := tspRel_isKHCompatible 3
    r [(0 : Fin 3), 1, 2] [0, 1, 2] ∧ ¬ r [(0 : Fin 3), 2, 1] [0, 1, 2] ∧
    [(0 : Fin 3), 1, 2, 0] ∈ P.feasible ∧ [(0 : Fin 3), 2, 1, 0] ∈ P.feasible ∧
    r [(0 : Fin 3), 1, 2, 0] [0, 2, 1, 0] ∧
    (khSDP P r hKH).step (Quot.mk r [(0 : Fin 3), 1, 2]) 0 = Quot.mk r (List.finRange 3 ++ [0]) ∧
    (khSDP P r hKH).step (Quot.mk r [(0 : Fin 3), 1, 2]) 0 ∈ (khSDP P r hKH).final ∧
    (khSDP P r hKH).step (Quot.mk r [(0 : Fin 3), 1, 2]) 1 =
      khStateInfty P r (tspDDP_isFinite 3) := by
  intro P r hKH
  have hok12 : tspPrefixOk 3 [(0 : Fin 3), 1, 2] := ⟨by decide, by decide, by decide, by decide⟩
  have hfea1 : [(0 : Fin 3), 1, 2, 0] ∈ P.feasible :=
    (tspDDP_feasible_iff 3 _).mpr ⟨by decide, by decide, by decide, fun a ↦ by fin_cases a <;> simp⟩
  have hfea2 : [(0 : Fin 3), 2, 1, 0] ∈ P.feasible :=
    (tspDDP_feasible_iff 3 _).mpr ⟨by decide, by decide, by decide, fun a ↦ by fin_cases a <;> simp⟩
  have hfin := tsp_khStep_final hok12 (by decide)
  refine ⟨(tspRel_equivalence 3).refl _, ?_, hfea1, hfea2, Or.inr (Or.inr (Or.inl ⟨hfea1, hfea2⟩)),
    hfin.1, hfin.2, ?_⟩
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, hlast, _⟩)
    · cases h
    · exact tspPrefixOk_not_mem_stateInfty hok12 h
    · have := ((tspDDP_feasible_iff 3 _).mp h).1; simp at this
    · simp at hlast
  · refine tsp_khStep_stateInfty [(0 : Fin 3), 1, 2] 1 ?_
    rw [tspDDP_mem_stateInfty_iff]
    rintro (h | h | h)
    · cases h
    · have := h.2.1; simp at this
    · have := ((tspDDP_feasible_iff 3 _).mp h).2.2.1; simp at this

end TSP

end Papers.arxiv_2512_08601
