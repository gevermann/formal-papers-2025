module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_17938.Basic
public import Papers.arxiv_2505_17938.LazyMask
public import Papers.arxiv_2505_17938.ProbabilisticModel
public import Papers.arxiv_2505_17938.Training

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Traveling Salesman Problem with Draft Limits (TSPDL): Formulation, Feasibility, and Lookahead

Formalization of the Traveling Salesman Problem with Draft Limits (TSPDL) from Li, Zou, Wu, and
Wen (`arXiv:2505.17938`) under standard Lean axioms:

1. **TSPDL formulation**: `TSPDLProblem`, `accumLoad`, `prefixLoad`, `tspdlTourLength`,
   `tspdlVisitConstraint`, `toRoutingProblem`, and `l1Penalty_toRoutingProblem`.
2. **Ascending-draft-limit feasibility characterization**: `feasible_swap_of_draftLimit_le`,
   `tspdl_feasible_iff_sorted`, `exists_sorted_tour`, and `feasibleSet_nonempty_iff_exists_sorted`.
3. **SSL and TSL lookahead initializers**: `tspdlUnvisited`, `tspdlSSL`, `tspdlTSL`,
   `isValidOverestimator_tspdlSSL`, `isValidOverestimator_tspdlTSL`, and LazyMask validity.
4. **3-port Euclidean non-vacuity witness**: `tspdlThreePort`, instantiating Proposition 4.1,
   Theorem 4.3 (`c = 0` and `c = 1`), and the fixed-support policy gradient identity.

## Main declarations

- `Papers.arxiv_2505_17938.TSPDLProblem`, `TSPDLProblem.accumLoad`,
  `TSPDLProblem.toRoutingProblem`
- `Papers.arxiv_2505_17938.TSPDLProblem.feasible_swap_of_draftLimit_le`
- `Papers.arxiv_2505_17938.TSPDLProblem.tspdl_feasible_iff_sorted`
- `Papers.arxiv_2505_17938.TSPDLProblem.tspdlSSL`, `TSPDLProblem.tspdlTSL`
- `Papers.arxiv_2505_17938.TSPDLProblem.isValidOverestimator_tspdlSSL`
- `Papers.arxiv_2505_17938.TSPDLProblem.isValidOverestimator_tspdlTSL`
- `Papers.arxiv_2505_17938.tspdlThreePort`, `tspdlThreePort_theorem_probmodel_unif`
- `Papers.arxiv_2505_17938.tspdlThreePort_hasFDerivAt_penalizedEntropyLoss`

## Source correspondence

- `camera_ready.tex`: Appendix A.1 (Eq. 5), Appendix B.1,
  Appendix B.2, Appendix E.1.2 (`prop:tspdl-feasiblity`), and Appendix E.2.
-/

public section

open Finset InformationTheory ProbabilityTheory
namespace Papers.arxiv_2505_17938

section TSPDLFormulation
/-- A TSPDL instance with depot `0` and `n` ports `{1, …, n}` in `EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure TSPDLProblem (n d : ℕ) where
  /-- Port and depot coordinates in `EuclideanSpace ℝ (Fin d)`. -/
  coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d)
  /-- Demand `q_i` collected at each node. -/
  demand : Fin (n + 1) → ℝ
  /-- Vessel draft limit `D_i` specifying the maximum cumulative load upon visiting `i`. -/
  draftLimit : Fin (n + 1) → ℝ

variable {n d : ℕ}
section LoadAndRoute
variable (inst : TSPDLProblem n d)

/-- Accumulated vessel load `δ_{k+1} = ∑_{t ≤ k} q_{π(t)}` after visiting step `k` of `π`. -/
noncomputable def TSPDLProblem.accumLoad (π : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) : ℝ :=
  ∑ t : Fin (n + 1) with t ≤ k, inst.demand (π t)
lemma TSPDLProblem.accumLoad_def (π : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) :
    inst.accumLoad π k = ∑ t : Fin (n + 1) with t ≤ k, inst.demand (π t) := by rfl

@[simp] lemma TSPDLProblem.accumLoad_zero (π : Fin (n + 1) → Fin (n + 1)) :
    inst.accumLoad π 0 = inst.demand (π 0) := by
  have h : (Finset.univ.filter fun t : Fin (n + 1) ↦ t ≤ 0) = {0} := by ext t; simp
  rw [TSPDLProblem.accumLoad_def, h, Finset.sum_singleton]

lemma TSPDLProblem.accumLoad_succ (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    inst.accumLoad π i.succ = inst.accumLoad π i.castSucc + inst.demand (π i.succ) := by
  have h : (Finset.univ.filter fun t : Fin (n + 1) ↦ t ≤ i.succ) =
      insert i.succ (Finset.univ.filter fun t : Fin (n + 1) ↦ t ≤ i.castSucc) := by
    ext t; simp [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
  rw [TSPDLProblem.accumLoad_def, TSPDLProblem.accumLoad_def, h,
    Finset.sum_insert (by simp [Fin.le_iff_val_le_val]), add_comm]

/-- Cumulative load along a partial route list `pref`. -/
noncomputable def TSPDLProblem.prefixLoad (pref : List (Fin (n + 1))) : ℝ :=
  (pref.map inst.demand).sum
lemma TSPDLProblem.prefixLoad_def (pref : List (Fin (n + 1))) :
    inst.prefixLoad pref = (pref.map inst.demand).sum := by rfl
@[simp] lemma TSPDLProblem.prefixLoad_nil : inst.prefixLoad [] = 0 := by
  simp [TSPDLProblem.prefixLoad_def]
@[simp] lemma TSPDLProblem.prefixLoad_singleton (v : Fin (n + 1)) :
    inst.prefixLoad [v] = inst.demand v := by simp [TSPDLProblem.prefixLoad_def]
@[simp] lemma TSPDLProblem.prefixLoad_append (l₁ l₂ : List (Fin (n + 1))) :
    inst.prefixLoad (l₁ ++ l₂) = inst.prefixLoad l₁ + inst.prefixLoad l₂ := by
  simp [TSPDLProblem.prefixLoad_def]

/-- Prefix load along `routePrefix π (k + 1)` coincides with `accumLoad π ⟨k, hk⟩`. -/
theorem TSPDLProblem.prefixLoad_routePrefix (π : Fin (n + 1) → Fin (n + 1)) {k : ℕ}
    (hk : k < n + 1) :
    inst.prefixLoad (routePrefix π (k := k + 1) hk) = inst.accumLoad π ⟨k, hk⟩ := by
  induction k with
  | zero =>
    have hpref : routePrefix π (k := 1) hk = [π 0] := List.ext_getElem (by simp) fun i hi _ ↦ by
      obtain rfl : i = 0 := by simp at hi; omega
      rw [getElem_routePrefix]; rfl
    rw [hpref, inst.prefixLoad_singleton]; exact (inst.accumLoad_zero π).symm
  | succ k ih =>
    rw [← routePrefix_append_singleton π (k := k + 1) hk, inst.prefixLoad_append,
      inst.prefixLoad_singleton, ih (by omega)]; exact (inst.accumLoad_succ π ⟨k, by omega⟩).symm
end LoadAndRoute

/-- Closed Euclidean tour length of a route `π` through coordinates `coords`. -/
noncomputable def tspdlTourLength (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (π : Fin (n + 1) → Fin (n + 1)) : ℝ :=
  (∑ i : Fin n, ‖coords (π i.castSucc) - coords (π i.succ)‖) +
    ‖coords (π (Fin.last n)) - coords (π 0)‖
lemma tspdlTourLength_def (coords : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (π : Fin (n + 1) → Fin (n + 1)) :
    tspdlTourLength coords π = (∑ i : Fin n, ‖coords (π i.castSucc) - coords (π i.succ)‖) +
      ‖coords (π (Fin.last n)) - coords (π 0)‖ := by rfl

/-- Equality constraints enforcing `π 0 = 0` and that each port `1, …, n` is visited once. -/
noncomputable def tspdlVisitConstraint (π : Fin (n + 1) → Fin (n + 1)) (k : Fin (n + 1)) : ℝ :=
  Fin.cases ((π 0 : ℕ) : ℝ)
    (fun i : Fin n ↦ (∑ t : Fin (n + 1), if π t = i.succ then (1 : ℝ) else 0) - 1) k
@[simp] lemma tspdlVisitConstraint_zero (π : Fin (n + 1) → Fin (n + 1)) :
    tspdlVisitConstraint π 0 = ((π 0 : ℕ) : ℝ) := by simp [tspdlVisitConstraint]
@[simp] lemma tspdlVisitConstraint_succ (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    tspdlVisitConstraint π i.succ =
      (∑ t : Fin (n + 1), if π t = i.succ then (1 : ℝ) else 0) - 1 := by
  simp [tspdlVisitConstraint]

/-- Satisfying all visit constraints is equivalent to `π` being a permutation with `π 0 = 0`. -/
theorem forall_tspdlVisitConstraint_eq_zero_iff (π : Fin (n + 1) → Fin (n + 1)) :
    (∀ k : Fin (n + 1), tspdlVisitConstraint π k = 0) ↔ Function.Bijective π ∧ π 0 = 0 := by
  refine ⟨fun hall ↦ ?_, fun ⟨hbij, h0⟩ k ↦ Fin.cases (by simp [h0]) (fun i ↦ ?_) k⟩
  · have h0 : π 0 = 0 := by simpa using hall 0
    refine ⟨Finite.surjective_iff_bijective.mp fun v ↦ Fin.cases ⟨0, h0⟩ (fun i ↦ ?_) v, h0⟩
    have hk := hall i.succ
    rw [tspdlVisitConstraint_succ, sub_eq_zero, Finset.sum_boole, Nat.cast_eq_one] at hk
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (π · = i.succ)).card)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  · rw [tspdlVisitConstraint_succ, sub_eq_zero, Finset.sum_boole, Nat.cast_eq_one]
    obtain ⟨t, ht⟩ := hbij.surjective i.succ
    rw [show (Finset.univ.filter fun s : Fin (n + 1) ↦ π s = i.succ) = {t} by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hs ↦ hbij.injective (hs.trans ht.symm), fun hs ↦ hs ▸ ht⟩, Finset.card_singleton]

section ToRouting
variable (inst : TSPDLProblem n d)
/-- Embedding of a TSPDL instance into the unified `RoutingProblem` formulation. -/
noncomputable def TSPDLProblem.toRoutingProblem : RoutingProblem n (n + 1) n (n + 1) where
  obj := tspdlTourLength inst.coords
  ineq π i := inst.accumLoad π i.succ - inst.draftLimit (π i.succ)
  eq := tspdlVisitConstraint

@[simp] lemma TSPDLProblem.toRoutingProblem_obj :
    inst.toRoutingProblem.obj = tspdlTourLength inst.coords := by rfl
@[simp] lemma TSPDLProblem.toRoutingProblem_ineq (π : Fin (n + 1) → Fin (n + 1)) (i : Fin n) :
    inst.toRoutingProblem.ineq π i =
      inst.accumLoad π i.succ - inst.draftLimit (π i.succ) := by rfl
@[simp] lemma TSPDLProblem.toRoutingProblem_eq :
    inst.toRoutingProblem.eq = tspdlVisitConstraint := by rfl

/-- Exact feasibility characterization for a TSPDL instance. -/
theorem TSPDLProblem.mem_feasibleSet_toRoutingProblem_iff (π : Fin (n + 1) → Fin (n + 1)) :
    π ∈ inst.toRoutingProblem.feasibleSet ↔ (Function.Bijective π ∧ π 0 = 0) ∧
      ∀ i : Fin n, inst.accumLoad π i.succ ≤ inst.draftLimit (π i.succ) := by
  rw [RoutingProblem.mem_feasibleSet_iff, toRoutingProblem_eq,
    forall_tspdlVisitConstraint_eq_zero_iff, and_comm]; simp

/-- Exact `ℓ₁` penalty function for a TSPDL instance. -/
theorem TSPDLProblem.l1Penalty_toRoutingProblem (ρ : ℝ) (π : Fin (n + 1) → Fin (n + 1)) :
    inst.toRoutingProblem.l1Penalty ρ π = tspdlTourLength inst.coords π +
      ρ * ∑ i : Fin n, max (inst.accumLoad π i.succ - inst.draftLimit (π i.succ)) 0 := by
  rw [RoutingProblem.l1Penalty_def, RoutingProblem.ineqViolation_def]; rfl
end ToRouting
end TSPDLFormulation

section FeasibilityCharacterization
variable {n d : ℕ}

private lemma strictMono_fin_eq_id {m : ℕ} {g : Fin m → Fin m} (hg : StrictMono g) :
    ∀ i : Fin m, g i = i := by
  have hge : ∀ (k : ℕ) (hk : k < m), k ≤ (g ⟨k, hk⟩).1 := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have := hg (by change k < k + 1; omega : (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩)
      have := ih (by omega); omega
  have hle : ∀ (r k : ℕ) (hk : k < m), m - 1 - k = r → (g ⟨k, hk⟩).1 ≤ k := fun r ↦ by
    induction r with
    | zero => intro k hk _; have := (g ⟨k, hk⟩).2; omega
    | succ r ih =>
      intro k hk _; have hk1 : k + 1 < m := by omega
      have := hg (by change k < k + 1; omega : (⟨k, hk⟩ : Fin m) < ⟨k + 1, hk1⟩)
      have := ih (k + 1) hk1 (by omega); omega
  exact fun i ↦ Fin.ext (le_antisymm (hle (m - 1 - i.1) i.1 i.2 rfl) (hge i.1 i.2))

private lemma monotone_of_le_adj {m : ℕ} {α : Type*} [Preorder α] {h : Fin m → α}
    (hadj : ∀ (k : Fin m) (hk : k.1 + 1 < m), h k ≤ h ⟨k.1 + 1, hk⟩) : Monotone h := by
  have hstep : ∀ (d : ℕ) (i j : Fin m), j.1 = i.1 + d → h i ≤ h j := fun d ↦ by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega)]
    | succ d ih =>
      intro i j hij; have hk : i.1 + d < m := by have := j.2; omega
      have hk1 : i.1 + d + 1 < m := by have := j.2; omega
      exact (ih i ⟨i.1 + d, hk⟩ rfl).trans
        ((show (⟨i.1 + d + 1, hk1⟩ : Fin m) = j from Fin.ext (by dsimp; omega)) ▸
          hadj ⟨i.1 + d, hk⟩ hk1)
  exact fun i j _ ↦ hstep (j.1 - i.1) i j (by omega)

private lemma swap_adj_lt {m : ℕ} {k i j : Fin m} (hk : k.1 + 1 < m) (hij : i < j)
    (hne : (i, j) ≠ (k, ⟨k.1 + 1, hk⟩)) :
    Equiv.swap k ⟨k.1 + 1, hk⟩ i < Equiv.swap k ⟨k.1 + 1, hk⟩ j := by
  set k1 : Fin m := ⟨k.1 + 1, hk⟩; have hijv : i.1 < j.1 := hij
  change (Equiv.swap k k1 i).1 < (Equiv.swap k k1 j).1
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]; split_ifs with h1 h2 h3 h4 h5 h6
  all_goals (try rw [h1] at hijv); (try rw [h2] at hijv); (try rw [h3] at hijv)
  all_goals (try rw [h4] at hijv); (try rw [h5] at hijv); (try rw [h6] at hijv)
  all_goals simp only [Fin.ext_iff, k1] at *
  all_goals first | omega | exact absurd (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) hne

section Rakke
variable (inst : TSPDLProblem n d)

/-- Adjacent-swap feasibility preservation for TSPDL under nonnegative demands. -/
theorem TSPDLProblem.feasible_swap_of_draftLimit_le (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v)
    {σ : Fin (n + 1) → Fin (n + 1)} (hσ : σ ∈ inst.toRoutingProblem.feasibleSet)
    (k : Fin n) (hk : k.1 + 1 < n)
    (hD : inst.draftLimit (σ ⟨k.1 + 2, by omega⟩) ≤ inst.draftLimit (σ k.succ)) :
    σ ∘ Equiv.swap k.succ ⟨k.1 + 2, by omega⟩ ∈ inst.toRoutingProblem.feasibleSet := by
  let a : Fin (n + 1) := k.succ; let b : Fin (n + 1) := ⟨k.1 + 2, by omega⟩
  let k1 : Fin n := ⟨k.1 + 1, hk⟩; let σ' : Fin (n + 1) → Fin (n + 1) := σ ∘ Equiv.swap a b
  change σ' ∈ inst.toRoutingProblem.feasibleSet
  have hk1_cast : k1.castSucc = a := Fin.ext rfl; have hk1_succ : k1.succ = b := Fin.ext rfl
  have h0a : (0 : Fin (n + 1)) ≠ a := (Fin.succ_ne_zero k).symm
  have h0b : (0 : Fin (n + 1)) ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [b] at this
  obtain ⟨⟨hσbij, hσ0⟩, hσload⟩ := (inst.mem_feasibleSet_toRoutingProblem_iff σ).mp hσ
  have hpre : ∀ {t : Fin (n + 1)}, t < a → inst.accumLoad σ' t = inst.accumLoad σ t := fun ht ↦ by
    rw [TSPDLProblem.accumLoad_def, TSPDLProblem.accumLoad_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s.1 < a.1 := lt_of_le_of_lt (Finset.mem_filter.mp hs).2 ht
    have hsa : s ≠ a := fun h ↦ by rw [h] at hst; omega
    have hsb : s ≠ b := fun h ↦ by rw [h] at hst; simp [a, b] at hst
    simp [σ', Equiv.swap_apply_of_ne_of_ne hsa hsb]
  rw [inst.mem_feasibleSet_toRoutingProblem_iff]
  refine ⟨⟨hσbij.comp (Equiv.swap a b).bijective,
    by simp [σ', Equiv.swap_apply_of_ne_of_ne h0a h0b, hσ0]⟩, fun i ↦ ?_⟩
  have hload_b : inst.accumLoad σ b =
      inst.accumLoad σ k.castSucc + inst.demand (σ a) + inst.demand (σ b) := by
    rw [← hk1_succ, inst.accumLoad_succ, hk1_cast, hk1_succ, inst.accumLoad_succ]
  by_cases hlt : i.succ < a
  · have hib : i.succ ≠ b := fun h ↦ by
      have h1 : i.succ.1 < a.1 := hlt; rw [h] at h1; simp [a, b] at h1
    rw [hpre hlt]; simpa [σ', Equiv.swap_apply_of_ne_of_ne (ne_of_lt hlt) hib] using hσload i
  · by_cases heqa : i.succ = a
    · obtain rfl : i = k := Fin.succ_injective n heqa
      rw [show i.succ = a from rfl, inst.accumLoad_succ, hpre Fin.castSucc_lt_succ,
        show σ' a = σ b by simp [σ']]
      have hσb := hσload k1; rw [hk1_succ, hload_b] at hσb; linarith [hq (σ a)]
    · by_cases heqb : i.succ = b
      · obtain rfl : i = k1 := Fin.succ_injective n (heqb.trans hk1_succ.symm)
        have hσ'b : σ' b = σ a := by simp [σ']
        have hload'_b : inst.accumLoad σ' b = inst.accumLoad σ b := by
          rw [← hk1_succ, inst.accumLoad_succ, hk1_cast, hk1_succ, inst.accumLoad_succ,
            hpre Fin.castSucc_lt_succ, show σ' a = σ b by simp [σ'], hσ'b, hload_b]; ring
        rw [hk1_succ, hload'_b, hσ'b]; exact (hk1_succ ▸ hσload k1).trans hD
      · have hgt : b < i.succ := by
          have h1 : a.1 ≤ i.succ.1 := not_lt.mp hlt
          have h2 : i.succ.1 ≠ a.1 := fun h ↦ heqa (Fin.ext h)
          have h3 : i.succ.1 ≠ b.1 := fun h ↦ heqb (Fin.ext h)
          change b.1 < i.succ.1; simp [a, b] at h1 h2 h3 ⊢; omega
        have hab_lt : a < b := by change a.1 < b.1; simp [a, b]
        have hsum_eq : inst.accumLoad σ' i.succ = inst.accumLoad σ i.succ := by
          rw [TSPDLProblem.accumLoad_def, TSPDLProblem.accumLoad_def]
          refine Finset.sum_equiv (Equiv.swap a b) (fun s ↦ ?_) (fun _ _ ↦ rfl)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hsa : s = a
          · subst hsa; simp [le_of_lt hgt, le_of_lt (hab_lt.trans hgt)]
          · by_cases hsb : s = b
            · subst hsb; simp [le_of_lt hgt, le_of_lt (hab_lt.trans hgt)]
            · simp [Equiv.swap_apply_of_ne_of_ne hsa hsb]
        rw [hsum_eq]; simpa [σ', Equiv.swap_apply_of_ne_of_ne heqa heqb] using hσload i

/-- Necessary and sufficient feasibility criterion for TSPDL: under nonnegative demands, any tour
`π` ordering `{1, …, n}` in nondecreasing order of draft limits is feasible iff the TSPDL instance
admits a feasible tour. -/
theorem TSPDLProblem.tspdl_feasible_iff_sorted (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v)
    {π : Fin (n + 1) → Fin (n + 1)} (hπbij : Function.Bijective π) (hπ0 : π 0 = 0)
    (hSorted : ∀ i j : Fin n, i ≤ j → inst.draftLimit (π i.succ) ≤ inst.draftLimit (π j.succ)) :
    inst.toRoutingProblem.feasibleSet.Nonempty ↔ π ∈ inst.toRoutingProblem.feasibleSet := by
  refine ⟨?_, fun hπ ↦ ⟨π, hπ⟩⟩
  rintro ⟨σ₀, hσ₀⟩; let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.ofBijective π hπbij
  let invSet : (Fin (n + 1) → Fin (n + 1)) → Finset (Fin n × Fin n) := fun σ ↦
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ e.symm (σ p.2.succ) < e.symm (σ p.1.succ)
  suffices hmain : ∀ m : ℕ, ∀ σ ∈ inst.toRoutingProblem.feasibleSet,
      (invSet σ).card = m → π ∈ inst.toRoutingProblem.feasibleSet from
    hmain (invSet σ₀).card σ₀ hσ₀ rfl
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro σ hσ hcard
    obtain ⟨⟨hσbij, hσ0⟩, _⟩ := (inst.mem_feasibleSet_toRoutingProblem_iff σ).mp hσ
    have hσ_ne0 : ∀ i : Fin n, e.symm (σ i.succ) ≠ 0 := fun i hi ↦ Fin.succ_ne_zero i
      (hσbij.injective ((by simpa [e, hπ0] using congrArg e hi : σ i.succ = 0).trans hσ0.symm))
    by_cases hm0 : m = 0
    · have hempty : invSet σ = ∅ := Finset.card_eq_zero.mp (hcard.trans hm0)
      let g : Fin n → Fin n := fun i ↦ (e.symm (σ i.succ)).pred (hσ_ne0 i)
      have hg_strict : StrictMono g := fun i j hij ↦ by
        have hnot : (i, j) ∉ invSet σ := by simp [hempty]
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
        have hne : e.symm (σ i.succ) ≠ e.symm (σ j.succ) := fun heq ↦
          ne_of_lt hij (Fin.succ_injective n (hσbij.injective (e.symm.injective heq)))
        exact Fin.succ_lt_succ_iff.mp (by simpa [g] using lt_of_le_of_ne (hnot hij) hne)
      have hσeq : σ = π := funext fun t ↦ Fin.cases (hσ0.trans hπ0.symm) (fun i ↦ by
        have h1 : e.symm (σ i.succ) = i.succ := by
          rw [← Fin.succ_pred _ (hσ_ne0 i)]
          exact congrArg Fin.succ (strictMono_fin_eq_id hg_strict i)
        simpa [e] using congrArg e h1) t
      rwa [← hσeq]
    · have hne : (invSet σ).Nonempty := Finset.card_pos.mp (by omega)
      have hex_adj : ∃ (k : Fin n) (hk : k.1 + 1 < n),
          e.symm (σ ⟨k.1 + 2, by omega⟩) < e.symm (σ k.succ) := by
        by_contra hno; push Not at hno; obtain ⟨⟨i, j⟩, hij⟩ := hne
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        exact not_lt_of_ge (monotone_of_le_adj hno (le_of_lt hij.1)) hij.2
      obtain ⟨k, hk, hinv⟩ := hex_adj
      let k1 : Fin n := ⟨k.1 + 1, hk⟩; let a : Fin (n + 1) := k.succ
      let b : Fin (n + 1) := ⟨k.1 + 2, by omega⟩; have hk1_succ : k1.succ = b := Fin.ext rfl
      have hD : inst.draftLimit (σ b) ≤ inst.draftLimit (σ a) := by
        let u : Fin n := (e.symm (σ b)).pred (hk1_succ ▸ hσ_ne0 k1)
        let v : Fin n := (e.symm (σ a)).pred (hσ_ne0 k)
        rw [← (by change e u.succ = σ b; simp [u] : π u.succ = σ b),
          ← (by change e v.succ = σ a; simp [v] : π v.succ = σ a)]
        exact hSorted u v (le_of_lt (Fin.succ_lt_succ_iff.mp (by simpa [u, v] using hinv)))
      let σ' : Fin (n + 1) → Fin (n + 1) := σ ∘ Equiv.swap a b
      let s : Fin n ≃ Fin n := Equiv.swap k k1
      have hswap_succ : ∀ i : Fin n, Equiv.swap a b i.succ = (s i).succ := fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [s, a, b, k1]
        · by_cases hik1 : i = k1
          · subst hik1; simp [s, a, b, hk1_succ]
          · have hia : i.succ ≠ a := fun h ↦ hik (Fin.succ_injective n h)
            have hib : i.succ ≠ b := fun h ↦ hik1 (Fin.succ_injective n (h.trans hk1_succ.symm))
            simp [s, Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hik hik1]
      have hmem_kk1 : (k, k1) ∈ invSet σ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change k.1 < k.1 + 1; omega, hk1_succ.symm ▸ hinv⟩
      have himg_sub : (invSet σ').image (Prod.map s s) ⊆ (invSet σ).erase (k, k1) := by
        intro q hqmem; obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hqmem
        simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        rw [show σ' i.succ = σ (s i).succ by simp [σ', hswap_succ],
          show σ' j.succ = σ (s j).succ by simp [σ', hswap_succ]] at hij
        have hne_pair : (i, j) ≠ (k, k1) := fun hEq ↦ by
          obtain ⟨hi, hj⟩ := Prod.mk.inj hEq
          rw [hi, hj, Equiv.swap_apply_left, Equiv.swap_apply_right, hk1_succ] at hij
          exact lt_asymm hinv hij.2
        have hne_out : (s i, s j) ≠ (k, k1) := fun hEq ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          rw [s.injective (h1.trans (Equiv.swap_apply_right k k1).symm),
            s.injective (h2.trans (Equiv.swap_apply_left k k1).symm)] at hij
          have : k.1 + 1 < k.1 := hij.1; omega
        exact Finset.mem_erase.mpr ⟨hne_out, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, swap_adj_lt hk hij.1 hne_pair, hij.2⟩⟩
      have hcard_lt : (invSet σ').card < m := calc
        (invSet σ').card = ((invSet σ').image (Prod.map s s)).card :=
          (Finset.card_image_of_injective _ (s.injective.prodMap s.injective)).symm
        _ ≤ ((invSet σ).erase (k, k1)).card := Finset.card_le_card himg_sub
        _ < (invSet σ).card := Finset.card_erase_lt_of_mem hmem_kk1
        _ = m := hcard
      exact ih _ hcard_lt σ' (inst.feasible_swap_of_draftLimit_le hq hσ k hk hD) rfl

/-- Every TSPDL instance admits a draft-limit-sorted permutation starting at depot `0`. -/
theorem TSPDLProblem.exists_sorted_tour :
    ∃ π : Fin (n + 1) → Fin (n + 1), Function.Bijective π ∧ π 0 = 0 ∧
      ∀ i j : Fin n, i ≤ j → inst.draftLimit (π i.succ) ≤ inst.draftLimit (π j.succ) := by
  let p : Equiv.Perm (Fin n) := Tuple.sort fun i : Fin n ↦ inst.draftLimit i.succ
  let π : Fin (n + 1) → Fin (n + 1) := Fin.cases 0 fun i : Fin n ↦ (p i).succ
  refine ⟨π, Finite.injective_iff_bijective.mp fun x y ↦ ?_, by simp [π], fun i j hij ↦
    by simpa [π] using Tuple.monotone_sort (fun i : Fin n ↦ inst.draftLimit i.succ) hij⟩
  cases x using Fin.cases <;> cases y using Fin.cases
  · exact fun _ ↦ rfl
  · intro h; simp only [π, Fin.cases_zero, Fin.cases_succ] at h
    exact absurd h.symm (Fin.succ_ne_zero _)
  · intro h; simp only [π, Fin.cases_zero, Fin.cases_succ] at h
    exact absurd h (Fin.succ_ne_zero _)
  · intro h; simp only [π, Fin.cases_succ] at h
    exact congrArg Fin.succ (p.injective (Fin.succ_injective n h))

/-- A TSPDL instance with nonnegative demands is feasible iff some sorted tour is feasible. -/
theorem TSPDLProblem.feasibleSet_nonempty_iff_exists_sorted
    (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v) :
    inst.toRoutingProblem.feasibleSet.Nonempty ↔
      ∃ π : Fin (n + 1) → Fin (n + 1), Function.Bijective π ∧ π 0 = 0 ∧
        (∀ i j : Fin n, i ≤ j → inst.draftLimit (π i.succ) ≤ inst.draftLimit (π j.succ)) ∧
        π ∈ inst.toRoutingProblem.feasibleSet := by
  refine ⟨fun hC ↦ ?_, fun ⟨π, _, _, _, hπ⟩ ↦ ⟨π, hπ⟩⟩
  obtain ⟨π, hbij, h0, hSorted⟩ := inst.exists_sorted_tour
  exact ⟨π, hbij, h0, hSorted, (inst.tspdl_feasible_iff_sorted hq hbij h0 hSorted).mp hC⟩
end Rakke
end FeasibilityCharacterization

section LookaheadInitializers
variable {n d : ℕ}

/-- Set of unvisited nodes not yet appearing in the partial route `pref`. -/
def tspdlUnvisited (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (· ∉ pref)

@[simp] lemma mem_tspdlUnvisited_iff (pref : List (Fin (n + 1))) (v : Fin (n + 1)) :
    v ∈ tspdlUnvisited pref ↔ v ∉ pref := by simp [tspdlUnvisited]

section LookaheadDefs
variable (inst : TSPDLProblem n d)

/-- Single-step lookahead (SSL) overestimation initializer for TSPDL. -/
noncomputable def TSPDLProblem.tspdlSSL (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical exact if pref ≠ [] ∧
      ∀ v ∈ tspdlUnvisited pref, inst.prefixLoad pref + inst.demand v ≤ inst.draftLimit v
    then tspdlUnvisited pref else ∅

lemma TSPDLProblem.mem_tspdlSSL_iff (pref : List (Fin (n + 1))) (w : Fin (n + 1)) :
    w ∈ inst.tspdlSSL pref ↔ pref ≠ [] ∧ w ∈ tspdlUnvisited pref ∧
      ∀ v ∈ tspdlUnvisited pref, inst.prefixLoad pref + inst.demand v ≤ inst.draftLimit v := by
  classical simp only [TSPDLProblem.tspdlSSL]; split_ifs with h
  · exact ⟨fun hw ↦ ⟨h.1, hw, h.2⟩, fun hw ↦ hw.2.1⟩
  · simp only [Finset.notMem_empty, false_iff]; rintro ⟨hne, _, hall⟩; exact h ⟨hne, hall⟩

/-- Two-step lookahead (TSL) overestimation initializer for TSPDL. -/
noncomputable def TSPDLProblem.tspdlTSL (pref : List (Fin (n + 1))) : Finset (Fin (n + 1)) := by
  classical exact if pref ≠ [] then
    (tspdlUnvisited pref).filter fun w ↦
      inst.prefixLoad pref + inst.demand w ≤ inst.draftLimit w ∧
      ∀ v ∈ (tspdlUnvisited pref).erase w,
        inst.prefixLoad pref + inst.demand w + inst.demand v ≤ inst.draftLimit v
  else ∅

lemma TSPDLProblem.mem_tspdlTSL_iff (pref : List (Fin (n + 1))) (w : Fin (n + 1)) :
    w ∈ inst.tspdlTSL pref ↔ pref ≠ [] ∧ w ∈ tspdlUnvisited pref ∧
      inst.prefixLoad pref + inst.demand w ≤ inst.draftLimit w ∧
      ∀ v ∈ (tspdlUnvisited pref).erase w,
        inst.prefixLoad pref + inst.demand w + inst.demand v ≤ inst.draftLimit v := by
  classical simp only [TSPDLProblem.tspdlTSL]; split_ifs with h <;> simp [h]

/-- Under nonnegative demands, two-step lookahead `tspdlTSL` is contained in `tspdlSSL`. -/
theorem TSPDLProblem.tspdlTSL_subset_tspdlSSL (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v)
    (pref : List (Fin (n + 1))) : inst.tspdlTSL pref ⊆ inst.tspdlSSL pref := by
  intro w hw; obtain ⟨hne, hwU, hwLoad, hnext⟩ := (inst.mem_tspdlTSL_iff pref w).mp hw
  refine (inst.mem_tspdlSSL_iff pref w).mpr ⟨hne, hwU, fun v hvU ↦ ?_⟩
  by_cases hvw : v = w
  · simpa [hvw] using hwLoad
  · linarith [hnext v (Finset.mem_erase.mpr ⟨hvw, hvU⟩), hq w]

private lemma subset_potentialSet_last_of_step
    {initMask : List (Fin (n + 1)) → Finset (Fin (n + 1))}
    (hStep : ∀ pref v, v ∈ initMask pref →
      v ∉ pref ∧ inst.prefixLoad pref + inst.demand v ≤ inst.draftLimit v)
    {pref : List (Fin (n + 1))} (hR : InitReachable initMask pref) :
    pref.length + 1 = n + 1 → initMask pref ⊆ inst.toRoutingProblem.potentialSet pref := by
  have ⟨hnodup, hload⟩ : pref.Nodup ∧ ∀ (j : ℕ) (hj : j + 1 < pref.length),
      inst.prefixLoad (pref.take (j + 2)) ≤ inst.draftLimit (pref[j + 1]'hj) := by
    induction hR with
    | base => exact ⟨List.nodup_singleton 0, fun _ hj ↦ by simp at hj⟩
    | @step p v _ hv ih =>
      obtain ⟨hnd, hld⟩ := ih; obtain ⟨hvN, hvL⟩ := hStep p v hv
      refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun _ hx _ hy hxy ↦ by
        subst hxy; exact hvN (List.mem_singleton.mp hy ▸ hx)⟩, fun j hj ↦ ?_⟩
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j + 1 < p.length
      · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt]
        exact hld j hlt
      · rw [List.take_of_length_le (by simp; omega), inst.prefixLoad_append,
          inst.prefixLoad_singleton, List.getElem_append_right (by omega)]
        simpa [show j + 1 = p.length by omega] using hvL
  intro hlen w hw; obtain ⟨hwNotMem, hwLoad⟩ := hStep pref w hw
  rw [RoutingProblem.mem_potentialSet_iff_last _ hlen]
  let π : Fin (n + 1) → Fin (n + 1) := fun i ↦ (pref ++ [w])[i.1]'(by simp; omega)
  change π ∈ inst.toRoutingProblem.feasibleSet; rw [inst.mem_feasibleSet_toRoutingProblem_iff]
  have hnodup' : (pref ++ [w]).Nodup := List.nodup_append.mpr
    ⟨hnodup, List.nodup_singleton w, fun _ hx _ hy hxy ↦ by
      subst hxy; exact hwNotMem (List.mem_singleton.mp hy ▸ hx)⟩
  have hpos0 : 0 < pref.length := Nat.lt_of_lt_of_le Nat.zero_lt_one hR.length_pos
  refine ⟨⟨Finite.injective_iff_bijective.mp fun _ _ hij ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup').mp hij),
    by change (pref ++ [w])[0]'(by simp) = 0
       rw [List.getElem_append_left hpos0]; exact hR.head_eq_zero hpos0⟩, fun i ↦ ?_⟩
  have hprefEq : routePrefix π (k := i.1 + 2) (by omega) = (pref ++ [w]).take (i.1 + 2) :=
    List.ext_getElem (by simp; omega) fun r _ _ ↦ by rw [getElem_routePrefix, List.getElem_take]
  rw [show i.succ = ⟨i.1 + 1, by omega⟩ from rfl,
    ← inst.prefixLoad_routePrefix π (k := i.1 + 1) (by omega), hprefEq]
  by_cases hlt : i.1 + 1 < pref.length
  · rw [List.take_append_of_le_length (by omega),
      show π ⟨i.1 + 1, by omega⟩ = pref[i.1 + 1]'hlt from List.getElem_append_left hlt]
    exact hload i.1 hlt
  · have hπi : π ⟨i.1 + 1, by omega⟩ = w := by
      change (pref ++ [w])[i.1 + 1]'(by simp; omega) = w
      rw [List.getElem_append_right (by omega)]; simp [show i.1 + 1 = pref.length by omega]
    rw [List.take_of_length_le (by simp; omega), inst.prefixLoad_append,
      inst.prefixLoad_singleton, hπi]; exact hwLoad

/-- Under nonnegative demands, two-step lookahead `tspdlTSL` is a valid overestimation initializer
for `inst.toRoutingProblem`. -/
theorem TSPDLProblem.isValidOverestimator_tspdlTSL (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v) :
    IsValidOverestimator inst.toRoutingProblem inst.tspdlTSL := by
  rw [isValidOverestimator_iff]
  refine ⟨fun pref h1 hlt w hw ↦ ?_, fun pref hR hlen ↦
    subset_potentialSet_last_of_step inst (fun p v hv ↦ by
      obtain ⟨_, hvU, hvLoad, _⟩ := (inst.mem_tspdlTSL_iff p v).mp hv
      exact ⟨(mem_tspdlUnvisited_iff p v).mp hvU, hvLoad⟩) hR hlen⟩
  obtain ⟨π, hπC, hπext⟩ := (inst.toRoutingProblem.mem_potentialSet_iff pref w).mp hw
  obtain ⟨⟨hπbij, _⟩, hπload⟩ := (inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπC
  obtain ⟨hmlt, hprefExt, hπw⟩ := (routeExtends_append_singleton_iff pref w π).mp hπext
  have hprefRoute : routePrefix π (k := pref.length + 1) hmlt = pref ++ [w] :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      rw [getElem_routePrefix]; have hi' : i < pref.length + 1 := by simpa using hi
      by_cases hil : i < pref.length
      · rw [List.getElem_append_left hil]
        exact ((routeExtends_iff _ _).mp hprefExt).2 ⟨i, by omega⟩ hil
      · rw [List.getElem_append_right (by omega)]; simp [show i = pref.length by omega, hπw]
  have hwU : w ∈ tspdlUnvisited pref := (mem_tspdlUnvisited_iff pref w).mpr fun hwmem ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwmem
    have hEq := (((routeExtends_iff _ _).mp hprefExt).2 ⟨i, by omega⟩ hi).trans hπw.symm
    have := congrArg Fin.val (hπbij.injective hEq); dsimp only at this; omega
  have hloadEq : inst.prefixLoad pref + inst.demand w = inst.accumLoad π ⟨pref.length, hmlt⟩ := by
    rw [← inst.prefixLoad_singleton w, ← inst.prefixLoad_append, ← hprefRoute,
      inst.prefixLoad_routePrefix π hmlt]
  have hwLoad : inst.prefixLoad pref + inst.demand w ≤ inst.draftLimit w := by
    rw [hloadEq, ← hπw, ← show (⟨pref.length - 1, by omega⟩ : Fin n).succ = ⟨pref.length, hmlt⟩
      from Fin.ext (by simp; omega)]
    exact hπload ⟨pref.length - 1, by omega⟩
  refine (inst.mem_tspdlTSL_iff pref w).mpr
    ⟨fun h ↦ by simp [h] at h1, hwU, hwLoad, fun v hvErase ↦ ?_⟩
  obtain ⟨hvw, hvU⟩ := Finset.mem_erase.mp hvErase; obtain ⟨t, ht⟩ := hπbij.surjective v
  have htm : pref.length < t.1 := by
    by_contra hle; push Not at hle
    by_cases hlt' : t.1 < pref.length
    · exact ((mem_tspdlUnvisited_iff pref v).mp hvU)
        ((ht.symm.trans (((routeExtends_iff _ _).mp hprefExt).2 t hlt')) ▸ List.getElem_mem hlt')
    · exact hvw (ht.symm.trans
        ((show t = ⟨pref.length, hmlt⟩ from Fin.ext (by dsimp; omega)) ▸ hπw))
  have hsub : insert t (Finset.univ.filter fun s : Fin (n + 1) ↦ s ≤ ⟨pref.length, hmlt⟩) ⊆
      Finset.univ.filter fun s : Fin (n + 1) ↦ s ≤ t := fun s hs ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact le_rfl
      · exact (Finset.mem_filter.mp hs').2.trans
          (le_of_lt (show (⟨pref.length, hmlt⟩ : Fin _) < t from htm))⟩
  have hload2 : inst.prefixLoad pref + inst.demand w + inst.demand v ≤ inst.accumLoad π t := by
    rw [hloadEq, ← ht, TSPDLProblem.accumLoad_def, TSPDLProblem.accumLoad_def, add_comm,
      ← Finset.sum_insert (f := fun s ↦ inst.demand (π s))
        (by simp [Fin.le_iff_val_le_val]; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hq (π s)
  exact hload2.trans (by
    rw [← ht, ← show (⟨t.1 - 1, by omega⟩ : Fin n).succ = t from Fin.ext (by simp; omega)]
    exact hπload ⟨t.1 - 1, by omega⟩)

/-- Under nonnegative demands, `tspdlSSL` is a valid overestimator for `inst.toRoutingProblem`. -/
theorem TSPDLProblem.isValidOverestimator_tspdlSSL (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v) :
    IsValidOverestimator inst.toRoutingProblem inst.tspdlSSL := by
  rw [isValidOverestimator_iff]
  exact ⟨fun pref h1 hlt ↦
      ((inst.isValidOverestimator_tspdlTSL hq).potentialSet_subset h1 hlt).trans
        (inst.tspdlTSL_subset_tspdlSSL hq pref),
    fun pref hR hlen ↦ subset_potentialSet_last_of_step inst (fun p v hv ↦ by
      obtain ⟨_, hvU, hall⟩ := (inst.mem_tspdlSSL_iff p v).mp hv
      exact ⟨(mem_tspdlUnvisited_iff p v).mp hvU, hall v hvU⟩) hR hlen⟩

lemma TSPDLProblem.exists_feasible_start_zero (hC : inst.toRoutingProblem.feasibleSet.Nonempty) :
    ∃ π ∈ inst.toRoutingProblem.feasibleSet, π ⟨0, Nat.succ_pos n⟩ = 0 := by
  obtain ⟨π, hπ⟩ := hC; exact ⟨π, hπ, ((inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπ).1.2⟩

/-- Unbounded-budget LazyMask validity instantiated with single-step lookahead `tspdlSSL`. -/
theorem TSPDLProblem.tspdl_lazyMask_ssl_valid (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v)
    (hC : inst.toRoutingProblem.feasibleSet.Nonempty)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    (∀ π ∈ (lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hC) inst.tspdlSSL
        (inst.isValidOverestimator_tspdlSSL hq) logits).support,
        π ∈ inst.toRoutingProblem.feasibleSet ∧ π 0 = 0) ∧
    (∀ π ∈ inst.toRoutingProblem.feasibleSet,
        0 < lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
          (inst.exists_feasible_start_zero hC) inst.tspdlSSL
          (inst.isValidOverestimator_tspdlSSL hq) logits π) := by
  have h := proposition_lazyMask_validity inst.toRoutingProblem (Nat.succ_pos n)
    (inst.exists_feasible_start_zero hC) inst.tspdlSSL (inst.isValidOverestimator_tspdlSSL hq)
    logits
  exact ⟨h.1, fun π hπ ↦ h.2 π hπ ((inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπ).1.2⟩

/-- Unbounded-budget LazyMask validity instantiated with two-step lookahead `tspdlTSL`. -/
theorem TSPDLProblem.tspdl_lazyMask_tsl_valid (hq : ∀ v : Fin (n + 1), 0 ≤ inst.demand v)
    (hC : inst.toRoutingProblem.feasibleSet.Nonempty)
    (logits : List (Fin (n + 1)) → Fin (n + 1) → ℝ) :
    (∀ π ∈ (lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
        (inst.exists_feasible_start_zero hC) inst.tspdlTSL
        (inst.isValidOverestimator_tspdlTSL hq) logits).support,
        π ∈ inst.toRoutingProblem.feasibleSet ∧ π 0 = 0) ∧
    (∀ π ∈ inst.toRoutingProblem.feasibleSet,
        0 < lazyMaskPMF inst.toRoutingProblem (Nat.succ_pos n)
          (inst.exists_feasible_start_zero hC) inst.tspdlTSL
          (inst.isValidOverestimator_tspdlTSL hq) logits π) := by
  have h := proposition_lazyMask_validity inst.toRoutingProblem (Nat.succ_pos n)
    (inst.exists_feasible_start_zero hC) inst.tspdlTSL (inst.isValidOverestimator_tspdlTSL hq)
    logits
  exact ⟨h.1, fun π hπ ↦ h.2 π hπ ((inst.mem_feasibleSet_toRoutingProblem_iff π).mp hπ).1.2⟩
end LookaheadDefs
end LookaheadInitializers

section IntendedDomainWitness
/-- Embedding of `(x, 0)` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def tspdlPoint2 (x : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, 0]
private lemma norm_tspdlPoint2_sub (x y : ℝ) : ‖tspdlPoint2 x - tspdlPoint2 y‖ = |x - y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [tspdlPoint2, Real.sqrt_sq_eq_abs]

/-- Concrete 3-port TSPDL instance in `EuclideanSpace ℝ (Fin 2)`: depot `0` at `(0, 0)` (`q = 0,
D = 3`), ports `1, 2, 3` at `(1, 0), (3, 0), (2, 0)` (`q = 1`, `D = 2, 2, 3`). -/
noncomputable def tspdlThreePort : TSPDLProblem 3 2 where
  coords := ![tspdlPoint2 0, tspdlPoint2 1, tspdlPoint2 3, tspdlPoint2 2]
  demand := ![0, 1, 1, 1]
  draftLimit := ![3, 2, 2, 3]
/-- Optimal feasible tour `(0, 1, 2, 3)` (length `6`). -/
def tspdlThreePortTour1 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
/-- Suboptimal feasible tour `(0, 2, 1, 3)` (length `8`). -/
def tspdlThreePortTour2 : Fin 4 → Fin 4 := ![0, 2, 1, 3]
/-- Infeasible tour `(0, 3, 1, 2)`. -/
def tspdlThreePortTourInfeas : Fin 4 → Fin 4 := ![0, 3, 1, 2]
lemma tspdlThreePort_demand_nonneg (v : Fin 4) : 0 ≤ tspdlThreePort.demand v := by
  fin_cases v <;> norm_num [tspdlThreePort]
lemma tspdlThreePortTour1_ne_tour2 : tspdlThreePortTour1 ≠ tspdlThreePortTour2 := fun h ↦ by
  have := congrFun h 1; simp [tspdlThreePortTour1, tspdlThreePortTour2] at this

/-- Exact feasible set of `tspdlThreePort`: `{(0, 1, 2, 3), (0, 2, 1, 3)}`. -/
theorem tspdlThreePort_feasibleSet_eq :
    tspdlThreePort.toRoutingProblem.feasibleSet = {tspdlThreePortTour1, tspdlThreePortTour2} := by
  ext π; rw [tspdlThreePort.mem_feasibleSet_toRoutingProblem_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨⟨hbij, h0⟩, hload⟩ ↦ ?_, ?_⟩
  · have hne0 : ∀ t : Fin 4, t ≠ 0 → π t ≠ 0 := fun t ht h ↦ ht (hbij.injective (h.trans h0.symm))
    have hdem : ∀ t : Fin 4, t ≠ 0 → tspdlThreePort.demand (π t) = 1 := fun t ht ↦ by
      match hv : π t with
      | ⟨0, _⟩ => exact absurd hv (hne0 t ht)
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => norm_num [tspdlThreePort]
    have hload3 : tspdlThreePort.accumLoad π 3 = 3 := by
      rw [TSPDLProblem.accumLoad_def, Finset.sum_filter, Fin.sum_univ_four]
      simp only [h0, hdem 1 (by decide), hdem 2 (by decide), hdem 3 (by decide)]
      norm_num [tspdlThreePort]
    have hπ3 : π 3 = 3 := by
      have hle3 : (3 : ℝ) ≤ tspdlThreePort.draftLimit (π 3) := by simpa [hload3] using hload 2
      match hv : π 3 with
      | ⟨0, _⟩ => exact absurd hv (hne0 3 (by decide))
      | ⟨1, _⟩ | ⟨2, _⟩ => rw [hv] at hle3; norm_num [tspdlThreePort] at hle3
      | ⟨3, _⟩ => rfl
    have hopt : ∀ t : Fin 4, t ≠ 0 → t ≠ 3 → (π t).1 = 1 ∨ (π t).1 = 2 := fun t ht0 ht3 ↦ by
      have := (π t).2; have : (π t).1 ≠ 0 := fun h ↦ hne0 t ht0 (Fin.ext h)
      have : (π t).1 ≠ 3 := fun h ↦ ht3 (hbij.injective ((Fin.ext h : π t = 3).trans hπ3.symm))
      omega
    have h12 : (π 1).1 ≠ (π 2).1 := fun h ↦ absurd (hbij.injective (Fin.ext h)) (by decide)
    rcases hopt 1 (by decide) (by decide) with h1 | h1 <;>
      rcases hopt 2 (by decide) (by decide) with h2 | h2
    · omega
    · left; funext t; fin_cases t <;> ext <;> simp [tspdlThreePortTour1, h0, h1, h2, hπ3]
    · right; funext t; fin_cases t <;> ext <;> simp [tspdlThreePortTour2, h0, h1, h2, hπ3]
    · omega
  · rintro (rfl | rfl) <;>
      refine ⟨⟨Finite.injective_iff_bijective.mp (by decide), by decide⟩, fun i ↦ ?_⟩ <;>
      fin_cases i <;> simp [TSPDLProblem.accumLoad_def, Finset.sum_filter, Fin.sum_univ_four,
        tspdlThreePort, tspdlThreePortTour1, tspdlThreePortTour2] <;> norm_num

lemma tspdlThreePort_feasibleSet_nonempty :
    tspdlThreePort.toRoutingProblem.feasibleSet.Nonempty := by
  rw [tspdlThreePort_feasibleSet_eq]; exact ⟨tspdlThreePortTour1, by simp⟩
private lemma tspdlThreePort_obj_tour1 :
    tspdlTourLength tspdlThreePort.coords tspdlThreePortTour1 = 6 := by
  simp [tspdlTourLength_def, Fin.sum_univ_three, tspdlThreePort, tspdlThreePortTour1,
    norm_tspdlPoint2_sub]; norm_num
private lemma tspdlThreePort_obj_tour2 :
    tspdlTourLength tspdlThreePort.coords tspdlThreePortTour2 = 8 := by
  simp [tspdlTourLength_def, Fin.sum_univ_three, tspdlThreePort, tspdlThreePortTour2,
    norm_tspdlPoint2_sub]; norm_num

lemma tspdlThreePort_optVal :
    tspdlThreePort.toRoutingProblem.optVal tspdlThreePort_feasibleSet_nonempty = 6 := by
  rw [RoutingProblem.optVal_def]
  simp [tspdlThreePort_feasibleSet_eq, tspdlThreePort_obj_tour1, tspdlThreePort_obj_tour2]
  norm_num
lemma tspdlThreePort_optSet :
    tspdlThreePort.toRoutingProblem.optSet tspdlThreePort_feasibleSet_nonempty =
      {tspdlThreePortTour1} := by
  ext π; rw [RoutingProblem.mem_optSet_iff, tspdlThreePort_feasibleSet_eq, tspdlThreePort_optVal]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ⟨Or.inl h, h ▸ tspdlThreePort_obj_tour1⟩⟩
  rintro ⟨rfl | rfl, hobj⟩; · rfl
  · simp [tspdlThreePort_obj_tour2] at hobj
private lemma tspdlThreePort_sdiff_eq :
    tspdlThreePort.toRoutingProblem.feasibleSet \
      tspdlThreePort.toRoutingProblem.optSet tspdlThreePort_feasibleSet_nonempty =
      {tspdlThreePortTour2} := by
  rw [tspdlThreePort_feasibleSet_eq, tspdlThreePort_optSet]; ext π
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
    fun h ↦ ⟨Or.inr h, h ▸ tspdlThreePortTour1_ne_tour2.symm⟩⟩
lemma tspdlThreePort_sdiff_nonempty :
    (tspdlThreePort.toRoutingProblem.feasibleSet \
      tspdlThreePort.toRoutingProblem.optSet tspdlThreePort_feasibleSet_nonempty).Nonempty := by
  rw [tspdlThreePort_sdiff_eq]; exact ⟨tspdlThreePortTour2, by simp⟩
lemma tspdlThreePort_suboptGap :
    tspdlThreePort.toRoutingProblem.suboptGap tspdlThreePort_feasibleSet_nonempty
      tspdlThreePort_sdiff_nonempty = 2 := by
  rw [RoutingProblem.suboptGap_def]
  simp [tspdlThreePort_sdiff_eq, tspdlThreePort_obj_tour2, tspdlThreePort_optVal]; norm_num
private lemma tspdlThreePort_card_C : tspdlThreePort.toRoutingProblem.feasibleSet.card = 2 := by
  rw [tspdlThreePort_feasibleSet_eq, Finset.card_pair tspdlThreePortTour1_ne_tour2]
private lemma tspdlThreePort_card_O :
    (tspdlThreePort.toRoutingProblem.optSet tspdlThreePort_feasibleSet_nonempty).card = 1 := by
  rw [tspdlThreePort_optSet, Finset.card_singleton]

/-- Infeasibility of `(0, 3, 1, 2)`, SSL overestimation and dead end at `[0, 3, 1]`, and earlier
TSL pruning at `[0, 3]` on `tspdlThreePort`. -/
theorem tspdlThreePort_backtrack_and_pruning :
    tspdlThreePortTourInfeas ∉ tspdlThreePort.toRoutingProblem.feasibleSet ∧
    (3 : Fin 4) ∈ tspdlThreePort.tspdlSSL [0] ∧
    (3 : Fin 4) ∉ tspdlThreePort.toRoutingProblem.potentialSet [0] ∧
    tspdlThreePort.tspdlSSL [0, 3, 1] = ∅ ∧ tspdlThreePort.tspdlTSL [0, 3] = ∅ ∧
    (1 : Fin 4) ∈ tspdlThreePort.tspdlSSL [0, 3] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tspdlThreePort_feasibleSet_eq]; intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · have := congrFun h1 1; simp [tspdlThreePortTourInfeas, tspdlThreePortTour1] at this
    · have := congrFun (Finset.mem_singleton.mp h2) 1
      simp [tspdlThreePortTourInfeas, tspdlThreePortTour2] at this
  · rw [tspdlThreePort.mem_tspdlSSL_iff]; refine ⟨by simp, by simp, fun v hv ↦ ?_⟩
    fin_cases v <;> simp [tspdlThreePort] at hv ⊢
  · rw [RoutingProblem.mem_potentialSet_iff]; rintro ⟨π, hπC, hπext⟩
    have hπ1 : π 1 = 3 := by simpa using ((routeExtends_iff _ _).mp hπext).2 1 (by simp)
    rw [tspdlThreePort_feasibleSet_eq] at hπC
    rcases Finset.mem_insert.mp hπC with rfl | h2
    · simp [tspdlThreePortTour1] at hπ1
    · rw [Finset.mem_singleton.mp h2] at hπ1; simp [tspdlThreePortTour2] at hπ1
  · ext w; simp only [Finset.notMem_empty, iff_false, tspdlThreePort.mem_tspdlSSL_iff]
    rintro ⟨_, _, hall⟩; have h2 := hall 2 (by simp)
    norm_num [TSPDLProblem.prefixLoad_def, tspdlThreePort] at h2
  · ext w; simp only [Finset.notMem_empty, iff_false, tspdlThreePort.mem_tspdlTSL_iff]
    rintro ⟨_, hwU, _, hnext⟩; fin_cases w
    · simp at hwU
    · have h2 := hnext 2 (by simp); norm_num [TSPDLProblem.prefixLoad_def, tspdlThreePort] at h2
    · have h1 := hnext 1 (by simp); norm_num [TSPDLProblem.prefixLoad_def, tspdlThreePort] at h1
    · simp at hwU
  · rw [tspdlThreePort.mem_tspdlSSL_iff]; refine ⟨by simp, by simp, fun v hv ↦ ?_⟩
    fin_cases v <;> simp [TSPDLProblem.prefixLoad_def, tspdlThreePort] at hv ⊢ <;> norm_num

/-- Intended-domain instantiation of unbounded-budget LazyMask validity on `tspdlThreePort`. -/
theorem tspdlThreePort_lazyMask_ssl_valid (logits : List (Fin 4) → Fin 4 → ℝ) :
    (lazyMaskPMF tspdlThreePort.toRoutingProblem (Nat.succ_pos 3)
      (tspdlThreePort.exists_feasible_start_zero tspdlThreePort_feasibleSet_nonempty)
      tspdlThreePort.tspdlSSL
      (tspdlThreePort.isValidOverestimator_tspdlSSL tspdlThreePort_demand_nonneg)
      logits).support = {tspdlThreePortTour1, tspdlThreePortTour2} := by
  have hval := tspdlThreePort.tspdl_lazyMask_ssl_valid tspdlThreePort_demand_nonneg
    tspdlThreePort_feasibleSet_nonempty logits
  ext π; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun hπ ↦ by simpa [tspdlThreePort_feasibleSet_eq] using (hval.1 π hπ).1,
    fun hπ ↦ (PMF.mem_support_iff _ _).mpr
      (hval.2 π (by rw [tspdlThreePort_feasibleSet_eq]; simpa using hπ)).ne'⟩

/-- The Gibbs family satisfies `KLApproxAssumption` on `{tspdlThreePort}` for any `c ≥ 0`. -/
theorem tspdlThreePort_klApprox_gibbs {c : ℝ} (hc : 0 ≤ c) :
    KLApproxAssumption (fun _ : Unit ↦ tspdlThreePort.toRoutingProblem) {()}
      (fun _ _ ↦ tspdlThreePort_feasibleSet_nonempty)
      (fun lam _ ↦ tspdlThreePort.toRoutingProblem.gibbsDist tspdlThreePort_feasibleSet_nonempty
        lam) id c := by
  rw [klApproxAssumption_iff]; intro lam hlam _ _
  refine ⟨tspdlThreePort.toRoutingProblem.isProbDist_gibbsDist _ lam, fun π hne ↦ ?_,
    by rw [id_eq, discreteKLDiv_self]; exact div_nonneg hc hlam.le⟩
  by_contra hnot; exact hne (tspdlThreePort.toRoutingProblem.gibbsDist_of_not_mem _ lam hnot)

/-- Uniform feasible policy on `tspdlThreePort` (mass `1 / 2` on each feasible tour). -/
noncomputable def tspdlThreePortUnifDist (π : Fin 4 → Fin 4) : ℝ :=
  by classical exact if π = tspdlThreePortTour1 ∨ π = tspdlThreePortTour2 then (1 / 2 : ℝ) else 0
lemma tspdlThreePortUnifDist_isProbDist : IsProbDist tspdlThreePortUnifDist := by
  classical rw [isProbDist_iff]
  refine ⟨fun π ↦ by simp only [tspdlThreePortUnifDist]; split_ifs <;> norm_num, ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ {tspdlThreePortTour1, tspdlThreePortTour2})
      (fun π _ hnot ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                         simp [tspdlThreePortUnifDist, hnot.1, hnot.2]),
    Finset.sum_pair tspdlThreePortTour1_ne_tour2]; simp [tspdlThreePortUnifDist]; norm_num

/-- The non-Gibbs uniform feasible policy `tspdlThreePortUnifDist` satisfies `KLApproxAssumption`
on `{tspdlThreePort}` with positive constant `c = 1`. -/
theorem tspdlThreePort_klApprox_unif :
    KLApproxAssumption (fun _ : Unit ↦ tspdlThreePort.toRoutingProblem) {()}
      (fun _ _ ↦ tspdlThreePort_feasibleSet_nonempty)
      (fun (_ : Unit) _ ↦ tspdlThreePortUnifDist) (fun _ ↦ ()) 1 := by
  classical rw [klApproxAssumption_iff]; intro lam hlam _ _
  refine ⟨tspdlThreePortUnifDist_isProbDist, fun π hne ↦ ?_, ?_⟩
  · rw [tspdlThreePort_feasibleSet_eq]; by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hne (by simp [tspdlThreePortUnifDist, hnot.1, hnot.2])
  · let P := tspdlThreePort.toRoutingProblem; have hC := tspdlThreePort_feasibleSet_nonempty
    have hZ : P.gibbsPartition hC lam = 1 + Real.exp (-2 / lam) := by
      rw [RoutingProblem.gibbsPartition_def, tspdlThreePort_feasibleSet_eq,
        Finset.sum_pair tspdlThreePortTour1_ne_tour2, tspdlThreePort_optVal]
      simp [P, tspdlThreePort_obj_tour1, tspdlThreePort_obj_tour2]; norm_num
    have hZpos := P.gibbsPartition_pos hC lam
    have hq1 : P.gibbsDist hC lam tspdlThreePortTour1 = 1 / P.gibbsPartition hC lam := by
      rw [P.gibbsDist_of_mem hC lam (by rw [tspdlThreePort_feasibleSet_eq]; simp),
        tspdlThreePort_optVal]; simp [P, tspdlThreePort_obj_tour1]
    have hq2 : P.gibbsDist hC lam tspdlThreePortTour2 =
        Real.exp (-2 / lam) / P.gibbsPartition hC lam := by
      rw [P.gibbsDist_of_mem hC lam (by rw [tspdlThreePort_feasibleSet_eq]; simp),
        tspdlThreePort_optVal]; simp [P, tspdlThreePort_obj_tour2]; norm_num
    have hkl_eq : discreteKLDiv tspdlThreePortUnifDist (P.gibbsDist hC lam) =
        Real.log (P.gibbsPartition hC lam / 2) + 1 / lam := by
      rw [discreteKLDiv_eq_sum,
        ← Finset.sum_subset (Finset.subset_univ {tspdlThreePortTour1, tspdlThreePortTour2})
          (fun π _ hnot ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                             simp [tspdlThreePortUnifDist, hnot.1, hnot.2]),
        Finset.sum_pair tspdlThreePortTour1_ne_tour2, hq1, hq2,
        show tspdlThreePortUnifDist tspdlThreePortTour1 = 1 / 2 by simp [tspdlThreePortUnifDist],
        show tspdlThreePortUnifDist tspdlThreePortTour2 = 1 / 2 by simp [tspdlThreePortUnifDist],
        show (1 / 2 : ℝ) / (1 / P.gibbsPartition hC lam) = P.gibbsPartition hC lam / 2 by
          field_simp [hZpos.ne'],
        show (1 / 2 : ℝ) / (Real.exp (-2 / lam) / P.gibbsPartition hC lam) =
          (P.gibbsPartition hC lam / 2) * Real.exp (2 / lam) by
          rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg,
            show -(-2 / lam) = 2 / lam by ring]; ring,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
    have hexp_lt : Real.exp (-2 / lam) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hlam)
    have hlog_le := Real.log_nonpos (by positivity)
      (by rw [hZ]; linarith : P.gibbsPartition hC lam / 2 ≤ 1)
    rw [hkl_eq]; linarith

/-- Probabilistic performance guarantee on `tspdlThreePort` at `lam = 1`, `ε = 1` for `c = 0`
(constrained Gibbs policy), giving `2 * exp (-2)`. -/
theorem tspdlThreePort_theorem_probmodel_gibbs :
    ∑ π with tspdlThreePort.toRoutingProblem.optVal tspdlThreePort_feasibleSet_nonempty + 1 ≤
        tspdlThreePort.toRoutingProblem.obj π,
      tspdlThreePort.toRoutingProblem.gibbsDist tspdlThreePort_feasibleSet_nonempty 1 π ≤
        2 * Real.exp (-2) := by
  have h := theorem_probmodel (tspdlThreePort_klApprox_gibbs le_rfl) (i := ())
    (Set.mem_singleton ()) tspdlThreePort_sdiff_nonempty (ε := 1) (lam := 1) (by norm_num)
    (by norm_num) (by rw [tspdlThreePort_suboptGap]; norm_num)
  simp only [tspdlThreePort_card_C, tspdlThreePort_card_O, tspdlThreePort_suboptGap,
    Nat.cast_ofNat, Nat.cast_one, one_mul, div_one, zero_div, Real.sqrt_zero, add_zero,
    id_eq] at h
  rw [show max (1 : ℝ) 2 = 2 by norm_num] at h; linarith

/-- Probabilistic performance guarantee on `tspdlThreePort` at `lam = 1`, `ε = 1` for `c = 1`
(non-Gibbs uniform feasible policy), giving `2 * exp (-2) + √(1 / 2)`. -/
theorem tspdlThreePort_theorem_probmodel_unif :
    ∑ π with tspdlThreePort.toRoutingProblem.optVal tspdlThreePort_feasibleSet_nonempty + 1 ≤
        tspdlThreePort.toRoutingProblem.obj π,
      tspdlThreePortUnifDist π ≤ 2 * Real.exp (-2) + Real.sqrt (1 / 2) := by
  have h := theorem_probmodel tspdlThreePort_klApprox_unif (i := ()) (Set.mem_singleton ())
    tspdlThreePort_sdiff_nonempty (ε := 1) (lam := 1) (by norm_num) (by norm_num)
    (by rw [tspdlThreePort_suboptGap]; norm_num)
  simp only [tspdlThreePort_card_C, tspdlThreePort_card_O, tspdlThreePort_suboptGap,
    Nat.cast_ofNat, Nat.cast_one, one_mul, div_one, mul_one] at h
  rw [show max (1 : ℝ) 2 = 2 by norm_num] at h; linarith

/-- Parameterized prefix logits on `tspdlThreePort` assigning logit `θ` to port `1` and `0` to all
other nodes. -/
def tspdlThreePortLogits (θ : ℝ) (_pref : List (Fin 4)) (v : Fin 4) : ℝ :=
  if v = 1 then θ else 0

/-- Exact-mask autoregressive policy family `p_θ` on `tspdlThreePort` generated by
`tspdlThreePortLogits θ` (`p_θ(π₁) = e^θ / (e^θ + 1)`, `p_θ(π₂) = 1 / (e^θ + 1)`, and `0` off
`feasibleSet`). -/
noncomputable def tspdlThreePortSoftmaxPolicy (θ : ℝ) : (Fin 4 → Fin 4) → ℝ :=
  autoRegDist (by decide) (tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ))

private lemma tspdlThreePort_potentialSet_depot :
    tspdlThreePort.toRoutingProblem.potentialSet [0] = {1, 2} := by
  ext v
  rw [RoutingProblem.mem_potentialSet_iff, tspdlThreePort_feasibleSet_eq]
  constructor
  · rintro ⟨π, hπ, hext⟩
    rcases Finset.mem_insert.mp hπ with rfl | hπ2
    · obtain ⟨_, _, hv⟩ := (routeExtends_append_singleton_iff [0] v tspdlThreePortTour1).mp hext
      exact Finset.mem_insert.mpr (Or.inl hv.symm)
    · rw [Finset.mem_singleton.mp hπ2] at hext
      obtain ⟨_, _, hv⟩ := (routeExtends_append_singleton_iff [0] v tspdlThreePortTour2).mp hext
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hv.symm))
  · intro hv
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · refine ⟨tspdlThreePortTour1, by simp, ?_⟩
      exact (routeExtends_append_singleton_iff [0] 1 tspdlThreePortTour1).mpr
        ⟨by decide, (routeExtends_singleton_iff 0 tspdlThreePortTour1).mpr ⟨by decide, rfl⟩, rfl⟩
    · rw [Finset.mem_singleton.mp hv2]
      refine ⟨tspdlThreePortTour2, by simp, ?_⟩
      exact (routeExtends_append_singleton_iff [0] 2 tspdlThreePortTour2).mpr
        ⟨by decide, (routeExtends_singleton_iff 0 tspdlThreePortTour2).mpr ⟨by decide, rfl⟩, rfl⟩

private lemma tspdlThreePort_potentialSet_step {a b : Fin 4} {π : Fin 4 → Fin 4}
    (huniq : ∀ σ ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
      RouteExtends [0, a] σ → σ = π)
    (hπ : π ∈ tspdlThreePort.toRoutingProblem.feasibleSet)
    (hext2 : RouteExtends ([0, a] ++ [b]) π) :
    tspdlThreePort.toRoutingProblem.potentialSet [0, a] = {b} := by
  ext v
  rw [RoutingProblem.mem_potentialSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ, hext⟩
    obtain ⟨_, h0a, hv⟩ := (routeExtends_append_singleton_iff [0, a] v σ).mp hext
    have hEq := huniq σ hσ h0a
    subst hEq
    obtain ⟨_, _, hb⟩ := (routeExtends_append_singleton_iff [0, a] b σ).mp hext2
    exact hv.symm.trans hb
  · rintro rfl
    exact ⟨π, hπ, hext2⟩

private lemma tspdlThreePort_potentialSet_step3 {a b c : Fin 4} {π : Fin 4 → Fin 4}
    (huniq : ∀ σ ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
      RouteExtends [0, a, b] σ → σ = π)
    (hπ : π ∈ tspdlThreePort.toRoutingProblem.feasibleSet)
    (hext3 : RouteExtends ([0, a, b] ++ [c]) π) :
    tspdlThreePort.toRoutingProblem.potentialSet [0, a, b] = {c} := by
  ext v
  rw [RoutingProblem.mem_potentialSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, hσ, hext⟩
    obtain ⟨_, h0ab, hv⟩ := (routeExtends_append_singleton_iff [0, a, b] v σ).mp hext
    have hEq := huniq σ hσ h0ab
    subst hEq
    obtain ⟨_, _, hc⟩ := (routeExtends_append_singleton_iff [0, a, b] c σ).mp hext3
    exact hv.symm.trans hc
  · rintro rfl
    exact ⟨π, hπ, hext3⟩

private lemma tspdlThreePortSoftmaxPolicy_tour1 (θ : ℝ) :
    tspdlThreePortSoftmaxPolicy θ tspdlThreePortTour1 = Real.exp θ / (Real.exp θ + 1) := by
  rw [tspdlThreePortSoftmaxPolicy, autoRegDist_of_start_zero (by decide) _ rfl]
  rw [Fin.prod_univ_three]
  have hp0 : routePrefix tspdlThreePortTour1 (k := 1) (by decide) = [0] := by
    rw [routePrefix_one]; rfl
  have hp1 : routePrefix tspdlThreePortTour1 (k := 2) (by decide) = [0, 1] := by
    rw [← routePrefix_append_singleton tspdlThreePortTour1 (k := 1) (by decide), hp0]; rfl
  have hp2 : routePrefix tspdlThreePortTour1 (k := 3) (by decide) = [0, 1, 2] := by
    rw [← routePrefix_append_singleton tspdlThreePortTour1 (k := 2) (by decide), hp1]; rfl
  have hS1 : tspdlThreePort.toRoutingProblem.potentialSet [0, 1] = {2} := by
    refine tspdlThreePort_potentialSet_step (π := tspdlThreePortTour1) ?_ ?_ ?_
    · intro σ hσ hext
      rw [tspdlThreePort_feasibleSet_eq] at hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ2
      · rfl
      · rw [Finset.mem_singleton.mp hσ2, routeExtends_iff] at hext
        have h1 := hext.2 ⟨1, by decide⟩ (by decide)
        simp [tspdlThreePortTour2] at h1
    · rw [tspdlThreePort_feasibleSet_eq]; simp
    · rw [routeExtends_iff]
      refine ⟨by decide, fun i hi ↦ ?_⟩; fin_cases i <;> first | rfl | simp at hi
  have hS2 : tspdlThreePort.toRoutingProblem.potentialSet [0, 1, 2] = {3} := by
    refine tspdlThreePort_potentialSet_step3 (π := tspdlThreePortTour1) ?_ ?_ ?_
    · intro σ hσ hext
      rw [tspdlThreePort_feasibleSet_eq] at hσ
      rcases Finset.mem_insert.mp hσ with rfl | hσ2
      · rfl
      · rw [Finset.mem_singleton.mp hσ2, routeExtends_iff] at hext
        have h1 := hext.2 ⟨1, by decide⟩ (by decide)
        simp [tspdlThreePortTour2] at h1
    · rw [tspdlThreePort_feasibleSet_eq]; simp
    · rw [routeExtends_iff]
      refine ⟨by decide, fun i _ ↦ ?_⟩; fin_cases i <;> rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hp0, hp1, hp2]
  change tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ) [0] 1 *
      tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ) [0, 1] 2 *
      tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ) [0, 1, 2] 3 =
    Real.exp θ / (Real.exp θ + 1)
  have he0 : tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ) [0] 1 =
      maskedSoftmax {1, 2} (tspdlThreePortLogits θ [0]) 1 := by
    rw [RoutingProblem.exactMaskedCond_of_nonempty _ _
      (by rw [tspdlThreePort_potentialSet_depot]; exact Finset.insert_nonempty _ _),
      tspdlThreePort_potentialSet_depot]
  have he1 : tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ) [0, 1] 2 =
      maskedSoftmax {2} (tspdlThreePortLogits θ [0, 1]) 2 := by
    rw [RoutingProblem.exactMaskedCond_of_nonempty _ _
      (by rw [hS1]; exact Finset.singleton_nonempty _), hS1]
  have he2 : tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ) [0, 1, 2] 3 =
      maskedSoftmax {3} (tspdlThreePortLogits θ [0, 1, 2]) 3 := by
    rw [RoutingProblem.exactMaskedCond_of_nonempty _ _
      (by rw [hS2]; exact Finset.singleton_nonempty _), hS2]
  rw [he0, he1, he2,
    maskedSoftmax_of_mem (Finset.mem_insert_self _ _),
    maskedSoftmax_of_mem (Finset.mem_singleton_self _),
    maskedSoftmax_of_mem (Finset.mem_singleton_self _)]
  simp [Finset.softmax_apply, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), tspdlThreePortLogits]

private lemma tspdlThreePortSoftmaxPolicy_tour2 (θ : ℝ) :
    tspdlThreePortSoftmaxPolicy θ tspdlThreePortTour2 = 1 / (Real.exp θ + 1) := by
  have hsum := (isProbDist_autoRegDist (n := 3) (T := 4) (by decide)
    (tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ))
    (fun pref _ _ ↦ tspdlThreePort.toRoutingProblem.isProbDist_exactMaskedCond _ pref)).sum_eq_one
  have hsupp : ∀ π ∉ tspdlThreePort.toRoutingProblem.feasibleSet,
      tspdlThreePortSoftmaxPolicy θ π = 0 := by
    intro π hnot
    have hnn := (isProbDist_autoRegDist (n := 3) (T := 4) (by decide)
      (tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ))
      (fun pref _ _ ↦ tspdlThreePort.toRoutingProblem.isProbDist_exactMaskedCond _ pref)).nonneg π
    by_contra hne
    have hpos : 0 < tspdlThreePortSoftmaxPolicy θ π := lt_of_le_of_ne hnn (Ne.symm hne)
    have hfeas := (tspdlThreePort.toRoutingProblem.autoRegDist_exactMaskedCond_pos_iff
      (by decide) (tspdlThreePort.exists_feasible_start_zero tspdlThreePort_feasibleSet_nonempty)
      (tspdlThreePortLogits θ) π).mp hpos
    exact hnot hfeas.1
  have hsub : ∑ π ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
      tspdlThreePortSoftmaxPolicy θ π = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun π _ hnot ↦ hsupp π hnot)]
    exact hsum
  rw [tspdlThreePort_feasibleSet_eq, Finset.sum_pair tspdlThreePortTour1_ne_tour2,
    tspdlThreePortSoftmaxPolicy_tour1] at hsub
  have hpos : 0 < Real.exp θ + 1 := by positivity
  have h1 : Real.exp θ / (Real.exp θ + 1) + 1 / (Real.exp θ + 1) = 1 := by
    field_simp [hpos.ne']
  linarith

/-- Differentiable derivative family `p'` for `tspdlThreePortSoftmaxPolicy` at `θ₀`. -/
noncomputable def tspdlThreePortSoftmaxDeriv (θ₀ : ℝ) (π : Fin 4 → Fin 4) : ℝ →L[ℝ] ℝ :=
  if π = tspdlThreePortTour1 then
    ContinuousLinearMap.toSpanSingleton ℝ (Real.exp θ₀ / (Real.exp θ₀ + 1) ^ 2)
  else if π = tspdlThreePortTour2 then
    ContinuousLinearMap.toSpanSingleton ℝ (-(Real.exp θ₀ / (Real.exp θ₀ + 1) ^ 2))
  else 0

/-- Intended-domain instantiation of `RoutingProblem.hasFDerivAt_penalizedEntropyLoss` on the
3-port Euclidean TSPDL instance `tspdlThreePort` and its exact-mask autoregressive softmax policy
family `tspdlThreePortSoftmaxPolicy` over `feasibleSet`. -/
theorem tspdlThreePort_hasFDerivAt_penalizedEntropyLoss (ρ lam b θ₀ : ℝ) :
    HasFDerivAt
      (fun θ ↦ tspdlThreePort.toRoutingProblem.penalizedEntropyLoss ρ lam
        (tspdlThreePortSoftmaxPolicy θ))
      (∑ π ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
        (tspdlThreePortSoftmaxPolicy θ₀ π *
          advantage (tspdlThreePort.toRoutingProblem.l1Penalty ρ) lam b
            (tspdlThreePortSoftmaxPolicy θ₀) π) •
          ((tspdlThreePortSoftmaxPolicy θ₀ π)⁻¹ • tspdlThreePortSoftmaxDeriv θ₀ π)) θ₀ := by
  have hsupp : ∀ θ, ∀ π ∉ tspdlThreePort.toRoutingProblem.feasibleSet,
      tspdlThreePortSoftmaxPolicy θ π = 0 := by
    intro θ π hnot
    have hnn := (isProbDist_autoRegDist (n := 3) (T := 4) (by decide)
      (tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ))
      (fun pref _ _ ↦ tspdlThreePort.toRoutingProblem.isProbDist_exactMaskedCond _ pref)).nonneg π
    by_contra hne
    have hpos : 0 < tspdlThreePortSoftmaxPolicy θ π := lt_of_le_of_ne hnn (Ne.symm hne)
    exact hnot ((tspdlThreePort.toRoutingProblem.autoRegDist_exactMaskedCond_pos_iff
      (by decide) (tspdlThreePort.exists_feasible_start_zero tspdlThreePort_feasibleSet_nonempty)
      (tspdlThreePortLogits θ) π).mp hpos).1
  have hsum : ∀ θ, ∑ π ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
      tspdlThreePortSoftmaxPolicy θ π = 1 := by
    intro θ
    rw [Finset.sum_subset (Finset.subset_univ _) (fun π _ hnot ↦ hsupp θ π hnot)]
    exact (isProbDist_autoRegDist (n := 3) (T := 4) (by decide)
      (tspdlThreePort.toRoutingProblem.exactMaskedCond (tspdlThreePortLogits θ))
      (fun pref _ _ ↦ tspdlThreePort.toRoutingProblem.isProbDist_exactMaskedCond _ pref)).sum_eq_one
  have hpos : ∀ π ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
      0 < tspdlThreePortSoftmaxPolicy θ₀ π := by
    intro π hπ
    rw [tspdlThreePort_feasibleSet_eq] at hπ
    rcases Finset.mem_insert.mp hπ with rfl | hπ2
    · rw [tspdlThreePortSoftmaxPolicy_tour1]; positivity
    · rw [Finset.mem_singleton.mp hπ2, tspdlThreePortSoftmaxPolicy_tour2]; positivity
  have hp' : ∀ π ∈ tspdlThreePort.toRoutingProblem.feasibleSet,
      HasFDerivAt (fun θ ↦ tspdlThreePortSoftmaxPolicy θ π)
        (tspdlThreePortSoftmaxDeriv θ₀ π) θ₀ := by
    have hexp : HasDerivAt Real.exp (Real.exp θ₀) θ₀ := Real.hasDerivAt_exp θ₀
    have hden : HasDerivAt (fun θ ↦ Real.exp θ + 1) (Real.exp θ₀) θ₀ := by
      simpa using hexp.add_const (1 : ℝ)
    have hne : Real.exp θ₀ + 1 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun θ ↦ Real.exp θ / (Real.exp θ + 1))
        (Real.exp θ₀ / (Real.exp θ₀ + 1) ^ 2) θ₀ := by
      convert hexp.div hden hne using 1
      ring
    have hd2 : HasDerivAt (fun θ ↦ 1 / (Real.exp θ + 1))
        (-(Real.exp θ₀ / (Real.exp θ₀ + 1) ^ 2)) θ₀ := by
      convert (hasDerivAt_const θ₀ (1 : ℝ)).div hden hne using 1
      ring
    intro π hπ
    rw [tspdlThreePort_feasibleSet_eq] at hπ
    rcases Finset.mem_insert.mp hπ with rfl | hπ2
    · simp only [tspdlThreePortSoftmaxPolicy_tour1, tspdlThreePortSoftmaxDeriv, ↓reduceIte]
      exact hd1.hasFDerivAt
    · have hEq := Finset.mem_singleton.mp hπ2
      subst hEq
      have hne12 : tspdlThreePortTour2 ≠ tspdlThreePortTour1 := tspdlThreePortTour1_ne_tour2.symm
      simp only [tspdlThreePortSoftmaxPolicy_tour2, tspdlThreePortSoftmaxDeriv, hne12, ↓reduceIte]
      exact hd2.hasFDerivAt
  exact tspdlThreePort.toRoutingProblem.hasFDerivAt_penalizedEntropyLoss
    tspdlThreePort.toRoutingProblem.feasibleSet ρ lam b hsum hsupp hpos hp'
end IntendedDomainWitness
end Papers.arxiv_2505_17938
end
