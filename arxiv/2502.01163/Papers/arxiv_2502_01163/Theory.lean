module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Emmerich, "Minimum Riesz s-Energy
   Subset Selection in Ordered Point Sets via Dynamic Programming", arXiv:2502.01163,
   https://arxiv.org/abs/2502.01163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01163.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Soundness, Pareto Front Geometry, and Exact Optimality Regimes

This module proves the general mathematical properties of the dynamic programming algorithms
(`alg:dp1d`, `alg:dp2d`) and 2D Pareto front geometry from Michael Emmerich, *"Minimum Riesz
s-Energy Subset Selection in Ordered Point Sets via Dynamic Programming"* (`arXiv:2502.01163`),
Sections 2--3.

## Main results

* `dpTable_spec`, `dpTable_le_transition`, `dpSelect_spec`, `optimal_le_dpSelect`: every valid
  DP state `(i, r)` stores a genuine `r`-subset of `{0, ..., i}` ending at `i` whose exact
  Riesz `s`-energy equals `DP(i, r)`, satisfying the Bellman transition inequality and upper
  bounding the global minimum energy.
* `isStrictlySortedParetoFront_of_nonDominated`: distinct mutually non-dominated 2D points sorted
  by non-decreasing `f₁` are automatically strictly increasing in `f₁` and strictly decreasing in
  `f₂` (`main.tex` Section 3.2).
* `pareto_dist_ge_f1_sub`, `pareto_dist_ge_f2_sub`, `pareto_dist_le_l1`: Euclidean distance lower
  and upper bounds on 2D Pareto fronts (`main.tex` Section 3.4, line 328).
* `pareto_dist_strictMono_right`, `pareto_dist_strictMono_left`, `pareto_rieszDelta_anti`:
  monotonicity of pairwise Euclidean distances and antitonicity of incremental Riesz costs
  `Δ(S, i)` along a 2D Pareto front (`main.tex` Section 3.4).
* `dpSelect_optimal_one`, `dpSelect_optimal_two`, `dpSelect_optimal_full`: exact global
  optimality of DP for `k ∈ {1, 2, n}` in any pseudo-metric space.
* `optimalSubset_mem_endpoints_1d`, `optimalSubset_mem_endpoints_2d`: every globally optimal
  `k`-subset (`2 ≤ k ≤ n`, `s > 0`) on a strictly sorted 1D point set or strictly sorted 2D
  Pareto front includes both extreme points `0` and `n - 1`.
* `dp1D_optimal_three`, `dp2D_optimal_three`: exact global optimality of Algorithms 1 and 2 for
  `k = 3` (`s > 0`) on every strictly sorted 1D point set and strictly sorted 2D Pareto front.
* `powerParetoPoint`, `powerPareto_isStrictlySortedParetoFront`, `zdt3Point`: analytical Pareto
  front benchmark curves from Sections 3.7 and 3.8 (`main.tex:562, 581-586`).
-/

public section

namespace Papers.arxiv_2502_01163

/-! ### Auxiliary left-insertion decomposition of Riesz `s`-energy -/

section LeftInsert

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Exact additive decomposition of Riesz `s`-energy when prepending an index `a` strictly smaller
than every index in `S`: `E({a} ∪ S) = (∑ q ∈ S, 1 / dist (P a) (P q) ^ s) + E(S)`. -/
theorem rieszEnergy_insert_of_gt (P : Fin n → X) (s : ℝ) {S : Finset (Fin n)} {a : Fin n}
    (hS : ∀ q ∈ S, a < q) :
    rieszEnergy P s (insert a S) =
      (∑ q ∈ S, 1 / (dist (P a) (P q) ^ s)) + rieszEnergy P s S := by
  have ha_notMem : a ∉ S := fun ha ↦ lt_irrefl a (hS a ha)
  rw [rieszEnergy_eq_half_sum_offDiag, rieszEnergy_eq_half_sum_offDiag]
  have hpart : (insert a S).offDiag =
      S.offDiag ∪ (S.image (fun q ↦ (a, q)) ∪ S.image (fun q ↦ (q, a))) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | hu, rfl | hv, huv⟩
      · exact (huv rfl).elim
      · exact Or.inr (Or.inl ⟨v, hv, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, hu, rfl, rfl⟩)
      · exact Or.inl ⟨hu, hv, huv⟩
    · rintro (⟨hu, hv, huv⟩ | ⟨q, hq, rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩)
      · exact ⟨Or.inr hu, Or.inr hv, huv⟩
      · exact ⟨Or.inl rfl, Or.inr hq, ne_of_lt (hS q hq)⟩
      · exact ⟨Or.inr hq, Or.inl rfl, ne_of_gt (hS q hq)⟩
  have hdisj1 : Disjoint S.offDiag (S.image (fun q ↦ (a, q)) ∪ S.image (fun q ↦ (q, a))) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ huv hmem
    simp only [Finset.mem_offDiag] at huv
    simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨q, _, rfl, rfl⟩ | ⟨q, _, rfl, rfl⟩
    · exact ha_notMem huv.1
    · exact ha_notMem huv.2.1
  have hdisj2 : Disjoint (S.image (fun q ↦ (a, q))) (S.image (fun q ↦ (q, a))) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨q₁, hq₁, rfl, rfl⟩ := h1
    obtain ⟨q₂, _, _, hq₂q₁⟩ := h2
    exact (ne_of_lt (hS q₁ hq₁)) hq₂q₁
  have hinj1 : Set.InjOn (fun q : Fin n ↦ (a, q)) (S : Set (Fin n)) :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have hinj2 : Set.InjOn (fun q : Fin n ↦ (q, a)) (S : Set (Fin n)) :=
    fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
    Finset.sum_image hinj1, Finset.sum_image hinj2]
  have hcomm :
      ∑ x ∈ S, 1 / (dist (P x) (P a) ^ s) = ∑ x ∈ S, 1 / (dist (P a) (P x) ^ s) :=
    Finset.sum_congr rfl fun q _ ↦ by rw [dist_comm]
  rw [hcomm]
  ring

end LeftInsert

/-! ### Dynamic programming soundness and invariants -/

section DPSoundness

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- Unreachable states `(i, r)` with `r = 0` or `i.1 + 1 < r` evaluate to `none` (`+∞`). -/
theorem dpTable_eq_none_of_lt (P : Fin n → X) (s : ℝ) {r : ℕ} {i : Fin n}
    (h : r = 0 ∨ i.1 + 1 < r) :
    dpTable P s r i = none := by
  rcases h with rfl | hlt
  · exact dpTable_zero P s i
  · cases r with
    | zero => exact dpTable_zero P s i
    | succ r' =>
        cases r' with
        | zero => omega
        | succ m =>
            rw [dpTable_succ_succ]
            exact dpStep_eq_none_of_le P s _ (by omega)

/-- Core DP invariant (`main.tex` Algorithms 1 and 2): for every valid state `(i, m + 1)` with
`m ≤ i.1`, `dpTable P s (m + 1) i = some e` where `e.subset` is an `(m + 1)`-element subset of
`{0, ..., i}` containing `i` and `e.energy = rieszEnergy P s e.subset` holds exactly. -/
theorem dpTable_spec (P : Fin n → X) (s : ℝ) :
    ∀ (m : ℕ) (i : Fin n), m ≤ i.1 →
      ∃ e : DPEntry n,
        dpTable P s (m + 1) i = some e ∧
        e.subset.card = m + 1 ∧
        i ∈ e.subset ∧
        (∀ j ∈ e.subset, j ≤ i) ∧
        e.energy = rieszEnergy P s e.subset
  | 0, i, _ => by
      refine ⟨⟨0, {i}⟩, dpTable_one P s i, Finset.card_singleton i, Finset.mem_singleton_self i,
        ?_, (rieszEnergy_singleton P s i).symm⟩
      intro j hj
      rw [Finset.mem_singleton.mp hj]
  | m + 1, i, hi => by
      classical
      have ih := dpTable_spec P s m
      let f : Fin n → DPEntry n := fun p ↦
        if hp : m ≤ p.1 then (ih p hp).choose else ⟨0, ∅⟩
      have hf : ∀ p ∈ dpPredIndices n m i, dpTable P s (m + 1) p = some (f p) := by
        intro p hp
        rw [mem_dpPredIndices_iff] at hp
        simp only [f, hp.1, ↓reduceDIte]
        exact (ih p hp.1).choose_spec.1
      let cand : Fin n → DPEntry n := fun p ↦
        ⟨(f p).energy + rieszDelta P s (f p).subset i, insert i (f p).subset⟩
      have hstep : dpTable P s (m + 2) i =
          ((dpPredIndices n m i).map cand).foldl updateBest none := by
        rw [dpTable_succ_succ]
        exact dpStep_eq_foldl_map P s m (dpTable P s (m + 1)) i f hf
      have hne : (dpPredIndices n m i).map cand ≠ [] := by
        simpa using dpPredIndices_ne_nil_of_lt (n := n) (rPrev := m) (i := i) (by omega)
      obtain ⟨e, hfold, hemem, _⟩ := foldl_updateBest_nonempty hne
      rw [List.mem_map] at hemem
      obtain ⟨p, hp_mem, rfl⟩ := hemem
      rw [mem_dpPredIndices_iff] at hp_mem
      have hspec := (ih p hp_mem.1).choose_spec
      have hfp : f p = (ih p hp_mem.1).choose := by simp [f, hp_mem.1]
      have hlt_all : ∀ j ∈ (f p).subset, j < i := by
        intro j hj
        rw [hfp] at hj
        exact lt_of_le_of_lt (hspec.2.2.2.1 j hj) hp_mem.2
      have hi_notMem : i ∉ (f p).subset := fun h ↦ lt_irrefl i (hlt_all i h)
      refine ⟨cand p, hstep.trans hfold, ?_, Finset.mem_insert_self i _, ?_, ?_⟩
      · dsimp only [cand]
        rw [Finset.card_insert_of_notMem hi_notMem, hfp, hspec.2.1]
      · intro j hj
        dsimp only [cand] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_rfl
        · exact le_of_lt (hlt_all j hj)
      · dsimp only [cand]
        rw [rieszEnergy_insert_of_lt P s hlt_all, hfp, hspec.2.2.2.2]

/-- Bellman transition inequality: at state `(i, m + 2)`, `DP(i, m + 2)` is at most
`DP(p, m + 1) + Δ(S(p, m + 1), i)` for every valid predecessor `p` (`m ≤ p < i`). -/
theorem dpTable_le_transition (P : Fin n → X) (s : ℝ) {m : ℕ} {i p : Fin n}
    {e ep : DPEntry n} (hp_lo : m ≤ p.1) (hp_hi : p.1 < i.1)
    (he : dpTable P s (m + 2) i = some e) (hep : dpTable P s (m + 1) p = some ep) :
    e.energy ≤ ep.energy + rieszDelta P s ep.subset i := by
  classical
  have ih := dpTable_spec P s m
  let f : Fin n → DPEntry n := fun q ↦
    if hq : m ≤ q.1 then (ih q hq).choose else ⟨0, ∅⟩
  have hf : ∀ q ∈ dpPredIndices n m i, dpTable P s (m + 1) q = some (f q) := by
    intro q hq
    rw [mem_dpPredIndices_iff] at hq
    simp only [f, hq.1, ↓reduceDIte]
    exact (ih q hq.1).choose_spec.1
  let cand : Fin n → DPEntry n := fun q ↦
    ⟨(f q).energy + rieszDelta P s (f q).subset i, insert i (f q).subset⟩
  have hstep : dpTable P s (m + 2) i =
      ((dpPredIndices n m i).map cand).foldl updateBest none := by
    rw [dpTable_succ_succ]
    exact dpStep_eq_foldl_map P s m (dpTable P s (m + 1)) i f hf
  have hpmem : p ∈ dpPredIndices n m i := mem_dpPredIndices_iff.mpr ⟨hp_lo, hp_hi⟩
  have hfp_eq : f p = ep := Option.some.inj ((hf p hpmem).symm.trans hep)
  have hne : (dpPredIndices n m i).map cand ≠ [] := by
    intro hnil
    have hmem_map : cand p ∈ (dpPredIndices n m i).map cand := List.mem_map.mpr ⟨p, hpmem, rfl⟩
    rw [hnil] at hmem_map
    exact nomatch hmem_map
  obtain ⟨e', hfold, _, hmin⟩ := foldl_updateBest_nonempty hne
  have hee' : e = e' := Option.some.inj (he.symm.trans (hstep.trans hfold))
  subst hee'
  have hcand_mem : (⟨ep.energy + rieszDelta P s ep.subset i, insert i ep.subset⟩ : DPEntry n) ∈
      (dpPredIndices n m i).map cand := by
    rw [List.mem_map]
    exact ⟨p, hpmem, by simp [cand, hfp_eq]⟩
  exact hmin _ hcand_mem

/-- Soundness of `dpSelect` (`main.tex` Algorithms 1 and 2): whenever `1 ≤ k ≤ n`, `dpSelect`
returns `some e` where `e.subset` has size `k`, `e.energy = rieszEnergy P s e.subset`, and
`e.energy ≤ DP(i, k)` for every valid endpoint `i` (`k - 1 ≤ i.1`). -/
theorem dpSelect_spec (P : Fin n → X) (s : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ e : DPEntry n,
      dpSelect P s k = some e ∧
      e.subset.card = k ∧
      e.energy = rieszEnergy P s e.subset ∧
      ∀ (i : Fin n) (ei : DPEntry n), k - 1 ≤ i.1 → dpTable P s k i = some ei →
        e.energy ≤ ei.energy := by
  classical
  cases k with
  | zero => omega
  | succ m =>
      have hspec := dpTable_spec P s m
      let f : Fin n → DPEntry n := fun i ↦
        if hi : m ≤ i.1 then (hspec i hi).choose else ⟨0, ∅⟩
      have hf : ∀ i ∈ dpEndIndices n m, dpTable P s (m + 1) i = some (f i) := by
        intro i hi
        rw [mem_dpEndIndices_iff] at hi
        simp only [f, hi, ↓reduceDIte]
        exact (hspec i hi).choose_spec.1
      have hsel : dpSelect P s (m + 1) = ((dpEndIndices n m).map f).foldl updateBest none :=
        dpSelect_succ_eq_foldl_map P s m f hf
      have hne : (dpEndIndices n m).map f ≠ [] := by
        intro hnil
        have himem : (⟨m, by omega⟩ : Fin n) ∈ dpEndIndices n m := by
          rw [mem_dpEndIndices_iff]
        have hmem_map : f ⟨m, by omega⟩ ∈ (dpEndIndices n m).map f :=
          List.mem_map.mpr ⟨⟨m, by omega⟩, himem, rfl⟩
        rw [hnil] at hmem_map
        exact nomatch hmem_map
      obtain ⟨e, hfold, hemem, hmin⟩ := foldl_updateBest_nonempty hne
      rw [List.mem_map] at hemem
      obtain ⟨i₀, hi₀mem, rfl⟩ := hemem
      rw [mem_dpEndIndices_iff] at hi₀mem
      have hi₀spec := (hspec i₀ hi₀mem).choose_spec
      have hfi₀ : f i₀ = (hspec i₀ hi₀mem).choose := by simp [f, hi₀mem]
      refine ⟨f i₀, hsel.trans hfold, ?_, ?_, ?_⟩
      · rw [hfi₀]; exact hi₀spec.2.1
      · rw [hfi₀]; exact hi₀spec.2.2.2.2
      · intro i ei hi hei
        have himem : i ∈ dpEndIndices n m := mem_dpEndIndices_iff.mpr (by omega)
        have hfi_eq : f i = ei := Option.some.inj ((hf i himem).symm.trans hei)
        have hcmem : ei ∈ (dpEndIndices n m).map f :=
          List.mem_map.mpr ⟨i, himem, hfi_eq⟩
        exact hmin ei hcmem

/-- Every globally optimal `k`-subset has Riesz `s`-energy at most the energy returned by DP. -/
theorem optimal_le_dpSelect (P : Fin n → X) (s : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {e : DPEntry n} {Sopt : Finset (Fin n)} (hdp : dpSelect P s k = some e)
    (hopt : IsOptimalSubset P s k Sopt) :
    rieszEnergy P s Sopt ≤ e.energy := by
  obtain ⟨e', hdp', hcard', henergy', _⟩ := dpSelect_spec P s hk1 hkn
  have hee' : e = e' := Option.some.inj (hdp.symm.trans hdp')
  subst hee'
  rw [henergy']
  exact ((isOptimalSubset_iff P s k Sopt).mp hopt).2 e.subset hcard'

end DPSoundness

/-! ### 2D Pareto front geometry and distance bounds (`main.tex` Sections 3.2 and 3.4) -/

section ParetoGeometry

variable {n : ℕ}

/-- Distinct mutually non-dominated 2D points sorted by non-decreasing first coordinate `f₁`
automatically have strictly increasing `f₁` and strictly decreasing `f₂`
(`main.tex` Section 3.2, lines 237--244). -/
theorem isStrictlySortedParetoFront_of_nonDominated {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hinj : Function.Injective P) (hnd : IsNonDominated P) (hmono : Monotone (fun i ↦ P i 0)) :
    IsStrictlySortedParetoFront P := by
  rw [isNonDominated_iff] at hnd
  rw [isStrictlySortedParetoFront_iff]
  have hstrict0 : StrictMono (fun i ↦ P i 0) := by
    intro i j hij
    have h0le : P i 0 ≤ P j 0 := hmono (le_of_lt hij)
    rcases lt_or_eq_of_le h0le with h0lt | h0eq
    · exact h0lt
    · exfalso
      have hne : P i ≠ P j := hinj.ne (ne_of_lt hij)
      have h1ne : P i 1 ≠ P j 1 := by
        intro h1eq
        apply hne
        ext c
        fin_cases c
        · exact h0eq
        · exact h1eq
      rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
      · exact hnd i j ((paretoDominates_iff _ _).mpr ⟨le_of_eq h0eq, le_of_lt h1lt, Or.inr h1lt⟩)
      · exact hnd j i
          ((paretoDominates_iff _ _).mpr ⟨le_of_eq h0eq.symm, le_of_lt h1gt, Or.inr h1gt⟩)
  refine ⟨hstrict0, fun i j hij ↦ ?_⟩
  have h0lt : P i 0 < P j 0 := hstrict0 hij
  by_contra hnot
  push Not at hnot
  exact hnd i j ((paretoDominates_iff _ _).mpr ⟨le_of_lt h0lt, hnot, Or.inl h0lt⟩)

/-- Squared Euclidean distance formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (v 0 - u 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]
  ring

/-- Natural lower bound on Euclidean distance along a sorted 2D Pareto front:
`d(P_i, P_j) ≥ f₁(P_j) - f₁(P_i)` for `i ≤ j` (`main.tex` Section 3.4, line 328). -/
theorem pareto_dist_ge_f1_sub {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsSortedParetoFront P) {i j : Fin n} (hij : i ≤ j) :
    P j 0 - P i 0 ≤ dist (P i) (P j) := by
  obtain ⟨h0m, _⟩ := (isSortedParetoFront_iff P).mp hP
  have hnonneg : 0 ≤ P j 0 - P i 0 := sub_nonneg.mpr (h0m hij)
  have hsq : (P j 0 - P i 0) ^ 2 ≤ dist (P i) (P j) ^ 2 := by
    rw [dist_sq_fin2]
    nlinarith [sq_nonneg (P i 1 - P j 1)]
  calc
    P j 0 - P i 0 = Real.sqrt ((P j 0 - P i 0) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (dist (P i) (P j) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = dist (P i) (P j) := Real.sqrt_sq dist_nonneg

/-- Symmetric lower bound in the second coordinate along a sorted 2D Pareto front:
`d(P_i, P_j) ≥ f₂(P_i) - f₂(P_j)` for `i ≤ j`. -/
theorem pareto_dist_ge_f2_sub {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsSortedParetoFront P) {i j : Fin n} (hij : i ≤ j) :
    P i 1 - P j 1 ≤ dist (P i) (P j) := by
  obtain ⟨_, h1a⟩ := (isSortedParetoFront_iff P).mp hP
  have hnonneg : 0 ≤ P i 1 - P j 1 := sub_nonneg.mpr (h1a hij)
  have hsq : (P i 1 - P j 1) ^ 2 ≤ dist (P i) (P j) ^ 2 := by
    rw [dist_sq_fin2]
    nlinarith [sq_nonneg (P j 0 - P i 0)]
  calc
    P i 1 - P j 1 = Real.sqrt ((P i 1 - P j 1) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (dist (P i) (P j) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = dist (P i) (P j) := Real.sqrt_sq dist_nonneg

/-- Upper bound on Euclidean distance by the `ℓ₁` coordinate gap along a sorted 2D Pareto front. -/
theorem pareto_dist_le_l1 {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsSortedParetoFront P) {i j : Fin n} (hij : i ≤ j) :
    dist (P i) (P j) ≤ (P j 0 - P i 0) + (P i 1 - P j 1) := by
  obtain ⟨h0m, h1a⟩ := (isSortedParetoFront_iff P).mp hP
  have h0 : 0 ≤ P j 0 - P i 0 := sub_nonneg.mpr (h0m hij)
  have h1 : 0 ≤ P i 1 - P j 1 := sub_nonneg.mpr (h1a hij)
  have hsq : dist (P i) (P j) ^ 2 ≤ ((P j 0 - P i 0) + (P i 1 - P j 1)) ^ 2 := by
    rw [dist_sq_fin2]
    nlinarith
  calc
    dist (P i) (P j) = Real.sqrt (dist (P i) (P j) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (((P j 0 - P i 0) + (P i 1 - P j 1)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (P j 0 - P i 0) + (P i 1 - P j 1) := Real.sqrt_sq (add_nonneg h0 h1)

/-- Monotonicity of pairwise Euclidean distances as the right endpoint moves along a sorted 2D
Pareto front: `i ≤ j ≤ l → d(P_i, P_j) ≤ d(P_i, P_l)`. -/
theorem pareto_dist_mono_right {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsSortedParetoFront P) {i j l : Fin n} (hij : i ≤ j) (hjl : j ≤ l) :
    dist (P i) (P j) ≤ dist (P i) (P l) := by
  obtain ⟨h0m, h1a⟩ := (isSortedParetoFront_iff P).mp hP
  have h0a : 0 ≤ P j 0 - P i 0 := sub_nonneg.mpr (h0m hij)
  have h0b : P j 0 - P i 0 ≤ P l 0 - P i 0 := sub_le_sub_right (h0m hjl) _
  have h1a' : 0 ≤ P i 1 - P j 1 := sub_nonneg.mpr (h1a hij)
  have h1b : P i 1 - P j 1 ≤ P i 1 - P l 1 := sub_le_sub_left (h1a hjl) _
  have hsq : dist (P i) (P j) ^ 2 ≤ dist (P i) (P l) ^ 2 := by
    rw [dist_sq_fin2, dist_sq_fin2]
    nlinarith
  calc
    dist (P i) (P j) = Real.sqrt (dist (P i) (P j) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (dist (P i) (P l) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = dist (P i) (P l) := Real.sqrt_sq dist_nonneg

/-- Monotonicity of pairwise Euclidean distances as the left endpoint moves along a sorted 2D
Pareto front: `i ≤ j ≤ l → d(P_j, P_l) ≤ d(P_i, P_l)`. -/
theorem pareto_dist_mono_left {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsSortedParetoFront P) {i j l : Fin n} (hij : i ≤ j) (hjl : j ≤ l) :
    dist (P j) (P l) ≤ dist (P i) (P l) := by
  obtain ⟨h0m, h1a⟩ := (isSortedParetoFront_iff P).mp hP
  have h0a : 0 ≤ P l 0 - P j 0 := sub_nonneg.mpr (h0m hjl)
  have h0b : P l 0 - P j 0 ≤ P l 0 - P i 0 := sub_le_sub_left (h0m hij) _
  have h1a' : 0 ≤ P j 1 - P l 1 := sub_nonneg.mpr (h1a hjl)
  have h1b : P j 1 - P l 1 ≤ P i 1 - P l 1 := sub_le_sub_right (h1a hij) _
  have hsq : dist (P j) (P l) ^ 2 ≤ dist (P i) (P l) ^ 2 := by
    rw [dist_sq_fin2, dist_sq_fin2]
    nlinarith
  calc
    dist (P j) (P l) = Real.sqrt (dist (P j) (P l) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (dist (P i) (P l) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = dist (P i) (P l) := Real.sqrt_sq dist_nonneg

/-- Strict distance monotonicity on the right along a strictly sorted 2D Pareto front. -/
theorem pareto_dist_strictMono_right {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsStrictlySortedParetoFront P) {i j l : Fin n} (hij : i < j) (hjl : j < l) :
    dist (P i) (P j) < dist (P i) (P l) := by
  obtain ⟨h0m, h1a⟩ := (isStrictlySortedParetoFront_iff P).mp hP
  have h0a : 0 < P j 0 - P i 0 := sub_pos.mpr (h0m hij)
  have h0b : P j 0 - P i 0 < P l 0 - P i 0 := sub_lt_sub_right (h0m hjl) _
  have h1a' : 0 < P i 1 - P j 1 := sub_pos.mpr (h1a hij)
  have h1b : P i 1 - P j 1 < P i 1 - P l 1 := sub_lt_sub_left (h1a hjl) _
  have hsq : dist (P i) (P j) ^ 2 < dist (P i) (P l) ^ 2 := by
    rw [dist_sq_fin2, dist_sq_fin2]
    nlinarith
  calc
    dist (P i) (P j) = Real.sqrt (dist (P i) (P j) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ < Real.sqrt (dist (P i) (P l) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    _ = dist (P i) (P l) := Real.sqrt_sq dist_nonneg

/-- Strict distance monotonicity on the left along a strictly sorted 2D Pareto front. -/
theorem pareto_dist_strictMono_left {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsStrictlySortedParetoFront P) {i j l : Fin n} (hij : i < j) (hjl : j < l) :
    dist (P j) (P l) < dist (P i) (P l) := by
  obtain ⟨h0m, h1a⟩ := (isStrictlySortedParetoFront_iff P).mp hP
  have h0a : 0 < P l 0 - P j 0 := sub_pos.mpr (h0m hjl)
  have h0b : P l 0 - P j 0 < P l 0 - P i 0 := sub_lt_sub_left (h0m hij) _
  have h1a' : 0 < P j 1 - P l 1 := sub_pos.mpr (h1a hjl)
  have h1b : P j 1 - P l 1 < P i 1 - P l 1 := sub_lt_sub_right (h1a hij) _
  have hsq : dist (P j) (P l) ^ 2 < dist (P i) (P l) ^ 2 := by
    rw [dist_sq_fin2, dist_sq_fin2]
    nlinarith
  calc
    dist (P j) (P l) = Real.sqrt (dist (P j) (P l) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ < Real.sqrt (dist (P i) (P l) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    _ = dist (P i) (P l) := Real.sqrt_sq dist_nonneg

/-- For a strictly sorted 2D Pareto front and `s > 0`, the incremental Riesz cost `Δ(S, i)` is
monotonically non-increasing as `i` moves rightward past `S` (`main.tex` Section 3.4, line 331). -/
theorem pareto_rieszDelta_anti {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsStrictlySortedParetoFront P) {s : ℝ} (hs : 0 < s) {S : Finset (Fin n)} {i j : Fin n}
    (hS : ∀ p ∈ S, p < i) (hij : i ≤ j) :
    rieszDelta P s S j ≤ rieszDelta P s S i := by
  refine rieszDelta_le_rieszDelta P s fun p hp ↦ ?_
  have hpi : p < i := hS p hp
  have hd_pos : 0 < dist (P p) (P i) := dist_pos.mpr (hP.injective.ne (ne_of_lt hpi))
  have hd_le : dist (P p) (P i) ≤ dist (P p) (P j) :=
    pareto_dist_mono_right hP.isSortedParetoFront (le_of_lt hpi) hij
  have hr_pos : 0 < dist (P p) (P i) ^ s := Real.rpow_pos_of_pos hd_pos s
  have hr_le : dist (P p) (P i) ^ s ≤ dist (P p) (P j) ^ s :=
    Real.rpow_le_rpow (le_of_lt hd_pos) hd_le (le_of_lt hs)
  exact one_div_le_one_div_of_le hr_pos hr_le

/-- The 2D Riesz `s`-energy of any subset on a strictly sorted Pareto front is bounded above by
the 1D Riesz `s`-energy of its `f₁`-projection (`main.tex` Section 3.4). -/
theorem pareto_rieszEnergy_le_f1 {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsStrictlySortedParetoFront P) {s : ℝ} (hs : 0 < s) (S : Finset (Fin n)) :
    rieszEnergy P s S ≤ rieszEnergy (fun i ↦ P i 0) s S := by
  obtain ⟨h0m, _⟩ := (isStrictlySortedParetoFront_iff P).mp hP
  refine rieszEnergy_le_rieszEnergy P (fun i ↦ P i 0) s S fun p _ q _ hpq ↦ ?_
  have hgap : 0 < P q 0 - P p 0 := sub_pos.mpr (h0m hpq)
  have hdist1d : dist (P p 0) (P q 0) = P q 0 - P p 0 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (le_of_lt hgap)]
  have hle : dist (P p 0) (P q 0) ≤ dist (P p) (P q) := by
    rw [hdist1d]
    exact pareto_dist_ge_f1_sub hP.isSortedParetoFront (le_of_lt hpq)
  have hr_pos : 0 < dist (P p 0) (P q 0) ^ s := by
    rw [hdist1d]
    exact Real.rpow_pos_of_pos hgap s
  have hr_le : dist (P p 0) (P q 0) ^ s ≤ dist (P p) (P q) ^ s :=
    Real.rpow_le_rpow dist_nonneg hle (le_of_lt hs)
  exact one_div_le_one_div_of_le hr_pos hr_le

end ParetoGeometry

/-! ### Exact global optimality regimes of DP -/

section ExactOptimality

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- For `k = 1`, DP is always globally optimal with energy `0` in any pseudo-metric space. -/
theorem dpSelect_optimal_one (P : Fin n → X) (s : ℝ) (hn : 1 ≤ n) :
    ∃ e : DPEntry n, dpSelect P s 1 = some e ∧ e.energy = 0 ∧ IsOptimalSubset P s 1 e.subset := by
  obtain ⟨e, hdp, hcard, henergy, hmin⟩ := dpSelect_spec P s le_rfl hn
  have h0le : e.energy ≤ 0 := hmin ⟨0, hn⟩ ⟨0, {⟨0, hn⟩}⟩ (Nat.zero_le _) (dpTable_one P s _)
  have h0ge : 0 ≤ e.energy := henergy ▸ rieszEnergy_nonneg P s e.subset
  have he0 : e.energy = 0 := le_antisymm h0le h0ge
  refine ⟨e, hdp, he0, (isOptimalSubset_iff P s 1 e.subset).mpr ⟨hcard, fun T _ ↦ ?_⟩⟩
  rw [← henergy, he0]
  exact rieszEnergy_nonneg P s T

/-- For `k = 2`, DP is always globally optimal in any pseudo-metric space. -/
theorem dpSelect_optimal_two (P : Fin n → X) (s : ℝ) (hn : 2 ≤ n) :
    ∃ e : DPEntry n, dpSelect P s 2 = some e ∧ IsOptimalSubset P s 2 e.subset := by
  obtain ⟨e, hdp, hcard, henergy, hmin⟩ := dpSelect_spec P s (by omega) hn
  refine ⟨e, hdp, (isOptimalSubset_iff P s 2 e.subset).mpr ⟨hcard, fun T hT ↦ ?_⟩⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨eb, heb, _, _, _, _⟩ := dpTable_spec P s 1 b (by omega : 1 ≤ b.1)
    have hle1 : e.energy ≤ eb.energy := hmin b eb (by omega) heb
    have hle2 : eb.energy ≤ 0 + rieszDelta P s {a} b :=
      dpTable_le_transition P s (m := 0) (Nat.zero_le a.1) hlt heb (dpTable_one P s a)
    rw [← henergy, rieszEnergy_pair P s hlt]
    simpa [rieszDelta_singleton] using le_trans hle1 hle2
  · obtain ⟨ea, hea, _, _, _, _⟩ := dpTable_spec P s 1 a (by omega : 1 ≤ a.1)
    have hle1 : e.energy ≤ ea.energy := hmin a ea (by omega) hea
    have hle2 : ea.energy ≤ 0 + rieszDelta P s {b} a :=
      dpTable_le_transition P s (m := 0) (Nat.zero_le b.1) hgt hea (dpTable_one P s b)
    rw [Finset.pair_comm, ← henergy, rieszEnergy_pair P s hgt]
    simpa [rieszDelta_singleton] using le_trans hle1 hle2

/-- For `k = n` (`n ≥ 1`), DP is always globally optimal and returns `Finset.univ`. -/
theorem dpSelect_optimal_full (P : Fin n → X) (s : ℝ) (hn : 1 ≤ n) :
    ∃ e : DPEntry n,
      dpSelect P s n = some e ∧ e.subset = Finset.univ ∧ IsOptimalSubset P s n e.subset := by
  obtain ⟨e, hdp, hcard, _, _⟩ := dpSelect_spec P s hn le_rfl
  have huniv : e.subset = Finset.univ :=
    Finset.eq_univ_of_card e.subset (by simpa using hcard)
  refine ⟨e, hdp, huniv, (isOptimalSubset_iff P s n e.subset).mpr ⟨hcard, fun T hT ↦ ?_⟩⟩
  have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
  rw [huniv, hTuniv]

/-- Helper for strictly distance-monotone sequences (unifying strictly sorted 1D point sets and
strictly sorted 2D Pareto fronts): every globally optimal `k`-subset (`2 ≤ k ≤ n`, `s > 0`)
contains both the first index `0` and the last index `n - 1`. -/
theorem optimalSubset_mem_endpoints_of_dist_mono (P : Fin n → X) {s : ℝ} (hs : 0 < s)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hpos : ∀ ⦃i j : Fin n⦄, i < j → 0 < dist (P i) (P j))
    (hright : ∀ ⦃i j l : Fin n⦄, i < j → j < l → dist (P i) (P j) < dist (P i) (P l))
    (hleft : ∀ ⦃i j l : Fin n⦄, i < j → j < l → dist (P j) (P l) < dist (P i) (P l))
    {S : Finset (Fin n)} (hS : IsOptimalSubset P s k S) :
    (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
  obtain ⟨hScard, hSmin⟩ := (isOptimalSubset_iff P s k S).mp hS
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  constructor
  · by_contra h0
    set zeroIdx : Fin n := ⟨0, by omega⟩
    set m : Fin n := S.min' hSne
    have hm_mem : m ∈ S := Finset.min'_mem S hSne
    have h0_lt_m : zeroIdx < m := by
      refine lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) ?_
      intro heq
      exact h0 (heq ▸ hm_mem)
    set T : Finset (Fin n) := S.erase m
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hm_mem, hScard]
      omega
    have hm_lt : ∀ q ∈ T, m < q := by
      intro q hq
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      have hqne : q ≠ m := (Finset.mem_erase.mp hq).1
      exact lt_of_le_of_ne (Finset.min'_le S q hqS) hqne.symm
    have h0_lt : ∀ q ∈ T, zeroIdx < q := fun q hq ↦ lt_trans h0_lt_m (hm_lt q hq)
    have hS_eq : S = insert m T := (Finset.insert_erase hm_mem).symm
    set S' : Finset (Fin n) := insert zeroIdx T
    have h0_notT : zeroIdx ∉ T := fun h ↦ h0 (Finset.mem_of_mem_erase h)
    have hS'card : S'.card = k := by
      rw [Finset.card_insert_of_notMem h0_notT, Finset.card_erase_of_mem hm_mem, hScard]
      omega
    have hlt_sum :
        ∑ q ∈ T, 1 / (dist (P zeroIdx) (P q) ^ s) <
          ∑ q ∈ T, 1 / (dist (P m) (P q) ^ s) := by
      refine Finset.sum_lt_sum_of_nonempty hTne fun q hq ↦ ?_
      have hdm : 0 < dist (P m) (P q) := hpos (hm_lt q hq)
      have hdlt : dist (P m) (P q) < dist (P zeroIdx) (P q) := hleft h0_lt_m (hm_lt q hq)
      have hr_pos : 0 < dist (P m) (P q) ^ s := Real.rpow_pos_of_pos hdm s
      have hr_lt : dist (P m) (P q) ^ s < dist (P zeroIdx) (P q) ^ s :=
        Real.rpow_lt_rpow (le_of_lt hdm) hdlt hs
      exact one_div_lt_one_div_of_lt hr_pos hr_lt
    have hE_lt : rieszEnergy P s S' < rieszEnergy P s S := by
      rw [hS_eq, rieszEnergy_insert_of_gt P s h0_lt, rieszEnergy_insert_of_gt P s hm_lt]
      linarith
    have hE_le : rieszEnergy P s S ≤ rieszEnergy P s S' := hSmin S' hS'card
    linarith
  · by_contra hlast
    set lastIdx : Fin n := ⟨n - 1, by omega⟩
    set M : Fin n := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    have hM_lt_last : M < lastIdx := by
      refine lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) ?_
      intro heq
      exact hlast (heq ▸ hM_mem)
    set T : Finset (Fin n) := S.erase M
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hM_mem, hScard]
      omega
    have hlt_M : ∀ q ∈ T, q < M := by
      intro q hq
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      have hqne : q ≠ M := (Finset.mem_erase.mp hq).1
      exact lt_of_le_of_ne (Finset.le_max' S q hqS) hqne
    have hlt_last : ∀ q ∈ T, q < lastIdx := fun q hq ↦ lt_trans (hlt_M q hq) hM_lt_last
    have hS_eq : S = insert M T := (Finset.insert_erase hM_mem).symm
    set S' : Finset (Fin n) := insert lastIdx T
    have hlast_notT : lastIdx ∉ T := fun h ↦ hlast (Finset.mem_of_mem_erase h)
    have hS'card : S'.card = k := by
      rw [Finset.card_insert_of_notMem hlast_notT, Finset.card_erase_of_mem hM_mem, hScard]
      omega
    have hlt_delta : rieszDelta P s T lastIdx < rieszDelta P s T M := by
      refine rieszDelta_lt_rieszDelta P s hTne fun q hq ↦ ?_
      have hdM : 0 < dist (P q) (P M) := hpos (hlt_M q hq)
      have hdlt : dist (P q) (P M) < dist (P q) (P lastIdx) := hright (hlt_M q hq) hM_lt_last
      have hr_pos : 0 < dist (P q) (P M) ^ s := Real.rpow_pos_of_pos hdM s
      have hr_lt : dist (P q) (P M) ^ s < dist (P q) (P lastIdx) ^ s :=
        Real.rpow_lt_rpow (le_of_lt hdM) hdlt hs
      exact one_div_lt_one_div_of_lt hr_pos hr_lt
    have hE_lt : rieszEnergy P s S' < rieszEnergy P s S := by
      rw [hS_eq, rieszEnergy_insert_of_lt P s hlt_last, rieszEnergy_insert_of_lt P s hlt_M]
      linarith
    have hE_le : rieszEnergy P s S ≤ rieszEnergy P s S' := hSmin S' hS'card
    linarith

/-- For any strictly distance-monotone point sequence and `s > 0`, row `r = 2` of the DP table
always selects the pair `{0, p}` for every `p > 0`. -/
theorem dpTable_two_eq_of_dist_mono (P : Fin n → X) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ ⦃i j : Fin n⦄, i < j → 0 < dist (P i) (P j))
    (hleft : ∀ ⦃i j l : Fin n⦄, i < j → j < l → dist (P j) (P l) < dist (P i) (P l))
    {p : Fin n} (hp : 0 < p.1) :
    dpTable P s 2 p = some ⟨1 / (dist (P ⟨0, by omega⟩) (P p) ^ s), {⟨0, by omega⟩, p}⟩ := by
  have hn0 : 0 < n := lt_trans hp p.2
  set zeroIdx : Fin n := ⟨0, hn0⟩
  have hstep : dpTable P s 2 p =
      ((dpPredIndices n 0 p).map fun q ↦
        ⟨0 + rieszDelta P s {q} p, insert p {q}⟩).foldl updateBest none := by
    rw [dpTable_succ_succ]
    exact dpStep_eq_foldl_map P s 0 (dpTable P s 1) p (fun q ↦ ⟨0, {q}⟩)
      (fun q _ ↦ dpTable_one P s q)
  rw [hstep]
  have h0mem : zeroIdx ∈ dpPredIndices n 0 p := mem_dpPredIndices_iff.mpr ⟨Nat.zero_le _, hp⟩
  have hpair_comm : insert p ({zeroIdx} : Finset (Fin n)) = {zeroIdx, p} := by
    ext x
    simp [or_comm]
  have hcand0 :
      (⟨1 / (dist (P zeroIdx) (P p) ^ s), {zeroIdx, p}⟩ : DPEntry n) ∈
        (dpPredIndices n 0 p).map (fun q ↦ ⟨0 + rieszDelta P s {q} p, insert p {q}⟩) := by
    rw [List.mem_map]
    exact ⟨zeroIdx, h0mem, by simp [rieszDelta_singleton, hpair_comm]⟩
  refine foldl_updateBest_eq_of_strictMin hcand0 ?_
  intro c hc hne
  rw [List.mem_map] at hc
  obtain ⟨q, hqmem, rfl⟩ := hc
  rw [mem_dpPredIndices_iff] at hqmem
  have hq_ne_zero : q ≠ zeroIdx := by
    intro hq0
    apply hne
    rw [hq0]
    simp [rieszDelta_singleton, hpair_comm]
  have h0_lt_q : zeroIdx < q :=
    lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) hq_ne_zero.symm
  have hd_pos : 0 < dist (P q) (P p) := hpos hqmem.2
  have hd_lt : dist (P q) (P p) < dist (P zeroIdx) (P p) := hleft h0_lt_q hqmem.2
  have hr_pos : 0 < dist (P q) (P p) ^ s := Real.rpow_pos_of_pos hd_pos s
  have hr_lt : dist (P q) (P p) ^ s < dist (P zeroIdx) (P p) ^ s :=
    Real.rpow_lt_rpow (le_of_lt hd_pos) hd_lt hs
  simpa [rieszDelta_singleton] using one_div_lt_one_div_of_lt hr_pos hr_lt

/-- Exact global optimality of DP for `k = 3` on any strictly distance-monotone point sequence
(`s > 0`). -/
theorem dpSelect_optimal_three_of_dist_mono (P : Fin n → X) {s : ℝ} (hs : 0 < s) (hn : 3 ≤ n)
    (hpos : ∀ ⦃i j : Fin n⦄, i < j → 0 < dist (P i) (P j))
    (hright : ∀ ⦃i j l : Fin n⦄, i < j → j < l → dist (P i) (P j) < dist (P i) (P l))
    (hleft : ∀ ⦃i j l : Fin n⦄, i < j → j < l → dist (P j) (P l) < dist (P i) (P l)) :
    ∃ e : DPEntry n, dpSelect P s 3 = some e ∧ IsOptimalSubset P s 3 e.subset := by
  obtain ⟨e, hdp, hcard, henergy, hmin⟩ := dpSelect_spec P s (by omega) hn
  obtain ⟨Sopt, hSopt⟩ := exists_isOptimalSubset P s hn
  obtain ⟨hSopt_card, hSopt_min⟩ := (isOptimalSubset_iff P s 3 Sopt).mp hSopt
  obtain ⟨h0_mem, hlast_mem⟩ :=
    optimalSubset_mem_endpoints_of_dist_mono P hs (by omega) hn hpos hright hleft hSopt
  set zeroIdx : Fin n := ⟨0, by omega⟩
  set lastIdx : Fin n := ⟨n - 1, by omega⟩
  have h0_ne_last : zeroIdx ≠ lastIdx := by
    intro h
    have : (0 : ℕ) = n - 1 := congrArg Fin.val h
    omega
  have hmid_card : ((Sopt.erase zeroIdx).erase lastIdx).card = 1 := by
    have hlast_in : lastIdx ∈ Sopt.erase zeroIdx :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, hlast_mem⟩
    rw [Finset.card_erase_of_mem hlast_in, Finset.card_erase_of_mem h0_mem, hSopt_card]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hmid_card
  have hp_in_erased : p ∈ (Sopt.erase zeroIdx).erase lastIdx := by rw [hp_eq]; simp
  have hp_ne_last : p ≠ lastIdx := (Finset.mem_erase.mp hp_in_erased).1
  have hp_ne_zero : p ≠ zeroIdx := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp_in_erased)).1
  have hp_mem : p ∈ Sopt := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp_in_erased)
  have h0_lt_p : zeroIdx < p := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) hp_ne_zero.symm
  have hp_lt_last : p < lastIdx :=
    lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) hp_ne_last
  have hSopt_eq : Sopt = insert lastIdx ({zeroIdx, p} : Finset (Fin n)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases hxlast : x = lastIdx
      · exact Or.inl hxlast
      · by_cases hx0 : x = zeroIdx
        · exact Or.inr (Or.inl hx0)
        · have : x ∈ (Sopt.erase zeroIdx).erase lastIdx :=
            Finset.mem_erase.mpr ⟨hxlast, Finset.mem_erase.mpr ⟨hx0, hx⟩⟩
          rw [hp_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl)
      · exact hlast_mem
      · exact h0_mem
      · exact hp_mem
  obtain ⟨elast, helast, _, _, _, _⟩ := dpTable_spec P s 2 lastIdx (by omega : 2 ≤ lastIdx.1)
  have hdp_le_last : e.energy ≤ elast.energy := hmin lastIdx elast (by omega) helast
  have hp_table := dpTable_two_eq_of_dist_mono P hs hpos hleft (p := p) h0_lt_p
  have hlast_le : elast.energy ≤
      1 / (dist (P zeroIdx) (P p) ^ s) + rieszDelta P s {zeroIdx, p} lastIdx :=
    dpTable_le_transition P s (m := 1) (by exact h0_lt_p) hp_lt_last helast hp_table
  have hpair_lt : ∀ q ∈ ({zeroIdx, p} : Finset (Fin n)), q < lastIdx := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact lt_trans h0_lt_p hp_lt_last
    · exact hp_lt_last
  have hSopt_energy :
      rieszEnergy P s Sopt =
        1 / (dist (P zeroIdx) (P p) ^ s) + rieszDelta P s {zeroIdx, p} lastIdx := by
    rw [hSopt_eq, rieszEnergy_insert_of_lt P s hpair_lt, rieszEnergy_pair P s h0_lt_p]
  refine ⟨e, hdp, (isOptimalSubset_iff P s 3 e.subset).mpr ⟨hcard, fun T hT ↦ ?_⟩⟩
  calc
    rieszEnergy P s e.subset = e.energy := henergy.symm
    _ ≤ elast.energy := hdp_le_last
    _ ≤ rieszEnergy P s Sopt := by rw [hSopt_energy]; exact hlast_le
    _ ≤ rieszEnergy P s T := hSopt_min T hT

/-- Every globally optimal `k`-subset (`2 ≤ k ≤ n`, `s > 0`) on a strictly increasing 1D point
set contains both endpoints `0` and `n - 1`. -/
theorem optimalSubset_mem_endpoints_1d {x : Fin n → ℝ} (hx : StrictMono x) {s : ℝ} (hs : 0 < s)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {S : Finset (Fin n)} (hS : IsOptimalSubset x s k S) :
    (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
  refine optimalSubset_mem_endpoints_of_dist_mono x hs hk2 hkn ?_ ?_ ?_ hS
  · intro i j hij
    exact dist_pos.mpr (ne_of_lt (hx hij))
  · intro i j l hij hjl
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (x i),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx hij))),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx (lt_trans hij hjl))))]
    linarith [hx hjl]
  · intro i j l hij hjl
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (x i),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx hjl))),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx (lt_trans hij hjl))))]
    linarith [hx hij]

/-- Algorithm 1 (`alg:dp1d`) is always globally optimal for `k = 3` (`s > 0`) on any strictly
increasing 1D point set. -/
theorem dp1D_optimal_three {x : Fin n → ℝ} (hx : StrictMono x) {s : ℝ} (hs : 0 < s) (hn : 3 ≤ n) :
    ∃ e : DPEntry n, dp1D x s 3 = some e ∧ IsOptimalSubset x s 3 e.subset := by
  refine dpSelect_optimal_three_of_dist_mono x hs hn ?_ ?_ ?_
  · intro i j hij
    exact dist_pos.mpr (ne_of_lt (hx hij))
  · intro i j l hij hjl
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (x i),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx hij))),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx (lt_trans hij hjl))))]
    linarith [hx hjl]
  · intro i j l hij hjl
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm (x i),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx hjl))),
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx (lt_trans hij hjl))))]
    linarith [hx hij]

/-- Every globally optimal `k`-subset (`2 ≤ k ≤ n`, `s > 0`) on a strictly sorted 2D Pareto front
contains both extreme points `0` and `n - 1`. -/
theorem optimalSubset_mem_endpoints_2d {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsStrictlySortedParetoFront P) {s : ℝ} (hs : 0 < s) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {S : Finset (Fin n)} (hS : IsOptimalSubset P s k S) :
    (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨n - 1, by omega⟩ : Fin n) ∈ S :=
  optimalSubset_mem_endpoints_of_dist_mono P hs hk2 hkn
    (fun _ _ hij ↦ dist_pos.mpr (hP.injective.ne (ne_of_lt hij)))
    (fun _ _ _ hij hjl ↦ pareto_dist_strictMono_right hP hij hjl)
    (fun _ _ _ hij hjl ↦ pareto_dist_strictMono_left hP hij hjl)
    hS

/-- Algorithm 2 (`alg:dp2d`) is always globally optimal for `k = 3` (`s > 0`) on every strictly
sorted 2D Pareto front. This confirms `main.tex:131` and `main.tex:470` and shows that the
non-optimality cross-reference in the caption of `fig:subset3` (`main.tex:417`) refers to the
`k = 5` counterexample (`fig:counterex`) rather than `k = 3`. -/
theorem dp2D_optimal_three {P : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hP : IsStrictlySortedParetoFront P) {s : ℝ} (hs : 0 < s) (hn : 3 ≤ n) :
    ∃ e : DPEntry n, dp2D P s 3 = some e ∧ IsOptimalSubset P s 3 e.subset :=
  dpSelect_optimal_three_of_dist_mono P hs hn
    (fun _ _ hij ↦ dist_pos.mpr (hP.injective.ne (ne_of_lt hij)))
    (fun _ _ _ hij hjl ↦ pareto_dist_strictMono_right hP hij hjl)
    (fun _ _ _ hij hjl ↦ pareto_dist_strictMono_left hP hij hjl)

end ExactOptimality

/-! ### Analytical benchmark curves (`main.tex` Sections 3.7 and 3.8) -/

section BenchmarkCurves

/-- The continuous Pareto front curve `f₂ = 1 - f₁^{0.3}` from Section 3.7 (`main.tex:562`). -/
noncomputable def powerParetoPoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint2D t (1 - t ^ ((3 : ℝ) / 10))

/-- Any strictly increasing sample `t : Fin n → ℝ` in `[0, ∞)` maps under `f₂ = 1 - f₁^{0.3}`
to a strictly sorted 2D Pareto front (`main.tex` Section 3.7, lines 560--564). -/
theorem powerPareto_isStrictlySortedParetoFront {n : ℕ} {t : Fin n → ℝ}
    (ht_nonneg : ∀ i, 0 ≤ t i) (ht_mono : StrictMono t) :
    IsStrictlySortedParetoFront (fun i ↦ powerParetoPoint (t i)) := by
  rw [isStrictlySortedParetoFront_iff]
  constructor
  · intro i j hij
    simpa [powerParetoPoint] using ht_mono hij
  · intro i j hij
    simp only [powerParetoPoint, mkPoint2D_one]
    have hpow : t i ^ ((3 : ℝ) / 10) < t j ^ ((3 : ℝ) / 10) :=
      Real.rpow_lt_rpow (ht_nonneg i) (ht_mono hij) (by norm_num)
    linarith

/-- Any strictly increasing sample in `[0, ∞)` on `f₂ = 1 - f₁^{0.3}` yields mutually
non-dominated points (`main.tex` line 564). -/
theorem powerPareto_isNonDominated {n : ℕ} {t : Fin n → ℝ}
    (ht_nonneg : ∀ i, 0 ≤ t i) (ht_mono : StrictMono t) :
    IsNonDominated (fun i ↦ powerParetoPoint (t i)) :=
  (powerPareto_isStrictlySortedParetoFront ht_nonneg ht_mono).isNonDominated

/-- The ZDT3 benchmark Pareto front curve `f₁(x) = x`, `f₂(x) = 1 - √x - x sin(10 π x)` from
Section 3.8 (`main.tex:581-586`). -/
noncomputable def zdt3Point (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPoint2D t (1 - Real.sqrt t - t * Real.sin (10 * Real.pi * t))

end BenchmarkCurves

end Papers.arxiv_2502_01163

end
