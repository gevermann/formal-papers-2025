module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2501_11077.StepExpectation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic One-Step Second-Moment Increment Bounds

Deterministic pathwise and one-step expectation bounds on squared degree-count increments
`(degreeCount H k - degreeCount G k) ^ 2` for `SimpleGraph (Fin n)` (`arXiv:2501.11077v1`, under
standard Lean axioms):

1. **Duplication-divergence vertexwise increments and squared bounds**: exact formulas for
   `degreeCount (dupDivStepGraph G v keepParent keepNbr) k - degreeCount G k` at `k = 0` and
   `1 ≤ k`, monotonicity `degreeCount_dupDivStepGraph_true_zero_le`, uniform isolated-vertex bound
   `sq_sub_degreeCount_dupDivStepGraph_zero_le`, and quadratic parent-degree bounds
   `sq_sub_degreeCount_dupDivStepGraph_true_pos_le` and
   `sq_sub_degreeCount_dupDivStepGraph_false_pos_le`.
2. **Deletion-step vertexwise increments and squared bounds**: exact formulas for
   `degreeCount (delAddStepGraph G v) k - degreeCount G k` at `k = 0` and `1 ≤ k`, isolated-vertex
   growth `add_one_le_degreeCount_delAddStepGraph_zero`, and quadratic parent-degree bounds
   `sq_sub_degreeCount_delAddStepGraph_zero_le` and `sq_sub_degreeCount_delAddStepGraph_pos_le`.
3. **One-step second-moment bounds and `p = q = 1` sharp bound**: one-step second-moment estimates
   `modelAStepExpectation_sq_sub_degreeCount_zero_le` and
   `modelAStepExpectation_sq_sub_degreeCount_pos_le` (in both `Finset.range n` and
   `Finset.Icc 0 (n - 1)` forms, plus Model B analogues), together with the sharp `p = q = 1`
   bound `modelAStepExpectation_one_one_sq_sub_degreeCount_le`.

## Main declarations

* `Papers.«arxiv-2501.11077».degreeCount_dupDivStepGraph_zero_cast_sub_of_eq_zero`,
  `Papers.«arxiv-2501.11077».degreeCount_dupDivStepGraph_zero_cast_sub_of_ne_zero`,
  `Papers.«arxiv-2501.11077».degreeCount_dupDivStepGraph_pos_cast_sub`
* `Papers.«arxiv-2501.11077».sq_sub_degreeCount_dupDivStepGraph_zero_le`,
  `Papers.«arxiv-2501.11077».sq_sub_degreeCount_dupDivStepGraph_true_pos_le`,
  `Papers.«arxiv-2501.11077».sq_sub_degreeCount_dupDivStepGraph_false_pos_le`,
  `Papers.«arxiv-2501.11077».dupDivExpectation_sq_sub_degreeCount_zero_le`,
  `Papers.«arxiv-2501.11077».dupDivExpectation_sq_sub_degreeCount_pos_le`
* `Papers.«arxiv-2501.11077».degreeCount_delAddStepGraph_zero_cast_sub_of_eq_zero`,
  `Papers.«arxiv-2501.11077».degreeCount_delAddStepGraph_zero_cast_sub_of_ne_zero`,
  `Papers.«arxiv-2501.11077».degreeCount_delAddStepGraph_pos_cast_sub`,
  `Papers.«arxiv-2501.11077».sq_sub_degreeCount_delAddStepGraph_zero_le`,
  `Papers.«arxiv-2501.11077».sq_sub_degreeCount_delAddStepGraph_pos_le`
* `Papers.«arxiv-2501.11077».modelAStepExpectation_sq_sub_degreeCount_zero_le`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation_sq_sub_degreeCount_zero_le_Icc`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation_sq_sub_degreeCount_pos_le`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation_sq_sub_degreeCount_pos_le_Icc`
* `Papers.«arxiv-2501.11077».sq_sub_degreeCount_dupDivStepGraph_false_le`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation_one_one_sq_sub_degreeCount_le`

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* Proposition 4.2 (`\label{prop:isolatedbound}`, equations `\eqref{eq:isolatedbd}` and
  `\eqref{eq:sqdiffk}`, lines 482–493, proof lines 1079–1167):
  `dupDivExpectation_sq_sub_degreeCount_zero_le`, `dupDivExpectation_sq_sub_degreeCount_pos_le`,
  `modelAStepExpectation_sq_sub_degreeCount_zero_le`,
  `modelAStepExpectation_sq_sub_degreeCount_zero_le_Icc`,
  `modelAStepExpectation_sq_sub_degreeCount_pos_le`, and
  `modelAStepExpectation_sq_sub_degreeCount_pos_le_Icc`.
* Remark 4.5 (lines 557–560): `modelBStepExpectation_sq_sub_degreeCount_zero_le` and
  `modelBStepExpectation_sq_sub_degreeCount_pos_le`.
* Theorem 3.6 proof, equation `\eqref{eq:pq11}` (lines 857–865):
  `sq_sub_degreeCount_dupDivStepGraph_false_le` and
  `modelAStepExpectation_one_one_sq_sub_degreeCount_le`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset SimpleGraph

/-! ### 1. Internal algebraic, cardinality, and expectation helpers -/

private lemma sq_le_of_bounds {x b : ℝ} (h₁ : -b ≤ x) (h₂ : x ≤ b) : x ^ 2 ≤ b ^ 2 := by
  nlinarith

private lemma ite_zero_one_bounds (P : Prop) [Decidable P] :
    0 ≤ (if P then (1 : ℝ) else 0) ∧ (if P then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

private lemma add_two_sq_le_five_mul_sq_add_four (l : ℕ) :
    ((l : ℝ) + 2) ^ 2 ≤ 5 * (l : ℝ) ^ 2 + 4 := by
  rcases eq_or_ne l 0 with rfl | hl
  · norm_num
  · have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
    nlinarith

private lemma add_one_sq_le_three_mul_sq_add_one (l : ℕ) :
    ((l : ℝ) + 1) ^ 2 ≤ 3 * (l : ℝ) ^ 2 + 1 := by
  rcases eq_or_ne l 0 with rfl | hl
  · norm_num
  · have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
    nlinarith

private lemma ncard_setOf_cast_eq_sum {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ({u : Fin n | P u}.ncard : ℝ) = ∑ u : Fin n, if P u then (1 : ℝ) else 0 := by
  have hnat : {u : Fin n | P u}.ncard = ∑ u : Fin n, if P u then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← Finset.card_filter]; simp
  rw [hnat]; push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

private lemma ncard_disjoint_nbr_subsets_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    {A B : Set (Fin n)} (hdisj : Disjoint A B) (hA : ∀ u ∈ A, G.Adj v u)
    (hB : ∀ u ∈ B, G.Adj v u) : A.ncard + B.ncard ≤ vertexDegree G v := by
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), vertexDegree_def]
  exact Set.ncard_le_ncard (fun u hu ↦ hu.elim (hA u) (hB u)) (Set.toFinite _)

private lemma degNeighborCountOfVert_zero_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    degNeighborCountOfVert G 0 v = 0 := by
  rw [degNeighborCountOfVert_def, Set.ncard_eq_zero (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]
  exact fun u ⟨hvu, hu⟩ ↦ (vertexDegree_eq_zero_iff G u).mp hu v hvu.symm

private lemma inv_mul_sum_sq_vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) :
    (n : ℝ)⁻¹ * (∑ v : Fin n, (vertexDegree G v : ℝ) ^ 2) =
      ∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n) := by
  rw [← sum_range_mul_degreeCount G (fun j ↦ (j : ℝ) ^ 2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inv_mul_sum_linear_sq_vertexDegree {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    (a c : ℝ) :
    (n : ℝ)⁻¹ * (∑ v : Fin n, (a * (vertexDegree G v : ℝ) ^ 2 + c)) =
      a * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc, mul_comm (n : ℝ)⁻¹ a, mul_assoc,
    inv_mul_sum_sq_vertexDegree]
  congr 1; field_simp [hn']

private lemma inv_mul_sum_le_linear_sq_vertexDegree {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (a c : ℝ) {f : Fin n → ℝ}
    (hf : ∀ v, f v ≤ a * (vertexDegree G v : ℝ) ^ 2 + c) :
    (n : ℝ)⁻¹ * (∑ v : Fin n, f v) ≤
      a * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + c :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hf v) (by positivity)).trans_eq
    (inv_mul_sum_linear_sq_vertexDegree hn G a c)

private lemma sum_Icc_zero_pred_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 0 (n - 1), f j = ∑ j ∈ Finset.range n, f j := by
  congr 1; ext j; simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]; omega

private lemma dupDivExpectation_le_of_step {n : ℕ} {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {f : SimpleGraph (Fin (n + 1)) → ℝ} {B : Fin n → ℝ}
    (hf : ∀ v keepParent keepNbr, f (dupDivStepGraph G v keepParent keepNbr) ≤ B v) :
    dupDivExpectation p r G f ≤ (n : ℝ)⁻¹ * ∑ v : Fin n, B v := by
  rw [dupDivExpectation_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
  have hinner (b : Bool) :
      (∑ keepNbr : Fin n → Bool,
          dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr)) ≤ B v := by
    calc ∑ keepNbr : Fin n → Bool,
          dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr)
        ≤ ∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr * B v :=
          Finset.sum_le_sum fun keepNbr _ ↦
            mul_le_mul_of_nonneg_left (hf v b keepNbr) (dupDivNbrWeight_nonneg hp₀ hp₁ keepNbr)
      _ = (∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr) * B v :=
          (Finset.sum_mul _ _ _).symm
      _ = B v := by rw [sum_dupDivNbrWeight, one_mul]
  rw [Fintype.sum_bool]
  have htrue := mul_le_mul_of_nonneg_left (hinner true) hr₀
  have hfalse := mul_le_mul_of_nonneg_left (hinner false) (by linarith : 0 ≤ 1 - r)
  simp only [↓reduceIte, Bool.false_eq_true]; linarith

/-! ### 2. Duplication-divergence vertexwise degree-count increments and squared bounds -/

private lemma degreeCount_dupDivStepGraph_zero_cast_sub_aux {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (keepParent : Bool) (keepNbr : Fin n → Bool) :
    (degreeCount (dupDivStepGraph G v keepParent keepNbr) 0 : ℝ) - (degreeCount G 0 : ℝ) =
      ((if vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.castSucc v) = 0 then
          (1 : ℝ) else 0) -
        (if vertexDegree G v = 0 then (1 : ℝ) else 0)) +
      (if vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.last n) = 0 then
        (1 : ℝ) else 0) := by
  let H := dupDivStepGraph G v keepParent keepNbr
  rw [degreeCount_cast_eq_sum_ite H 0, Fin.sum_univ_castSucc, degreeCount_cast_eq_sum_ite G 0,
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_eq_single v (fun u _ huv ↦ ?_) (fun hv ↦ absurd (Finset.mem_univ v) hv)
  by_cases hvu : G.Adj v u
  · have hpos : 0 < vertexDegree G u := (vertexDegree_pos_iff G u).mpr ⟨v, hvu.symm⟩
    have hne₁ : vertexDegree H (Fin.castSucc u) ≠ 0 := by
      rw [vertexDegree_dupDivStepGraph_castSucc_of_adj G keepParent keepNbr hvu]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne', sub_self]
  · rw [vertexDegree_dupDivStepGraph_castSucc_of_not_adj G keepParent keepNbr huv hvu, sub_self]

/-- Change in the isolated-vertex count under `dupDivStepGraph` when the chosen parent `v` is
isolated (`vertexDegree G v = 0`): `-1` if `keepParent = true` and `+1` otherwise. -/
theorem degreeCount_dupDivStepGraph_zero_cast_sub_of_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    {v : Fin n} (keepParent : Bool) (keepNbr : Fin n → Bool) (hv : vertexDegree G v = 0) :
    (degreeCount (dupDivStepGraph G v keepParent keepNbr) 0 : ℝ) - (degreeCount G 0 : ℝ) =
      if keepParent = true then -1 else 1 := by
  have hempty : {u : Fin n | G.Adj v u ∧ keepNbr u = true} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    exact fun u hu ↦ (vertexDegree_eq_zero_iff G v).mp hv u hu.1
  rw [degreeCount_dupDivStepGraph_zero_cast_sub_aux, vertexDegree_dupDivStepGraph_castSucc_self,
    vertexDegree_dupDivStepGraph_last, hempty, Set.ncard_empty, add_zero, hv, zero_add]
  cases keepParent <;> simp

/-- Change in the isolated-vertex count under `dupDivStepGraph` when the chosen parent `v` is
non-isolated (`vertexDegree G v ≠ 0`): `+1` if the new child vertex is isolated and `0`
otherwise. -/
theorem degreeCount_dupDivStepGraph_zero_cast_sub_of_ne_zero {n : ℕ} (G : SimpleGraph (Fin n))
    {v : Fin n} (keepParent : Bool) (keepNbr : Fin n → Bool) (hv : vertexDegree G v ≠ 0) :
    (degreeCount (dupDivStepGraph G v keepParent keepNbr) 0 : ℝ) - (degreeCount G 0 : ℝ) =
      if vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.last n) = 0 then 1
      else 0 := by
  rw [degreeCount_dupDivStepGraph_zero_cast_sub_aux, vertexDegree_dupDivStepGraph_castSucc_self]
  have hne : vertexDegree G v + (if keepParent = true then 1 else 0) ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hv,
    sub_self, zero_add]

/-- When a parent-child edge is retained (`keepParent = true`), `dupDivStepGraph` never increases
the number of isolated vertices. -/
theorem degreeCount_dupDivStepGraph_true_zero_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (keepNbr : Fin n → Bool) :
    degreeCount (dupDivStepGraph G v true keepNbr) 0 ≤ degreeCount G 0 := by
  rw [← Nat.cast_le (α := ℝ), ← sub_nonpos]
  by_cases hv : vertexDegree G v = 0
  · rw [degreeCount_dupDivStepGraph_zero_cast_sub_of_eq_zero G true keepNbr hv]; norm_num
  · rw [degreeCount_dupDivStepGraph_zero_cast_sub_of_ne_zero G true keepNbr hv,
      vertexDegree_dupDivStepGraph_last]; simp

/-- When neither the parent-child edge nor any neighbor edge is retained, `dupDivStepGraph`
increases the isolated-vertex count by `1`. -/
theorem degreeCount_dupDivStepGraph_false_false_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) :
    degreeCount (dupDivStepGraph G v false (fun _ ↦ false)) 0 = degreeCount G 0 + 1 := by
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, Nat.cast_one, ← sub_eq_iff_eq_add']
  by_cases hv : vertexDegree G v = 0
  · rw [degreeCount_dupDivStepGraph_zero_cast_sub_of_eq_zero G false _ hv]; simp
  · rw [degreeCount_dupDivStepGraph_zero_cast_sub_of_ne_zero G false _ hv,
      vertexDegree_dupDivStepGraph_last]; simp

/-- Pathwise bound `((degreeCount H 0 : ℝ) - degreeCount G 0) ^ 2 ≤ 1` for every
duplication-divergence transition `H = dupDivStepGraph G v keepParent keepNbr`. -/
theorem sq_sub_degreeCount_dupDivStepGraph_zero_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (keepParent : Bool) (keepNbr : Fin n → Bool) :
    ((degreeCount (dupDivStepGraph G v keepParent keepNbr) 0 : ℝ) -
      (degreeCount G 0 : ℝ)) ^ 2 ≤ 1 := by
  by_cases hv : vertexDegree G v = 0
  · rw [degreeCount_dupDivStepGraph_zero_cast_sub_of_eq_zero G keepParent keepNbr hv]
    cases keepParent <;> norm_num
  · rw [degreeCount_dupDivStepGraph_zero_cast_sub_of_ne_zero G keepParent keepNbr hv]
    split_ifs <;> norm_num

/-- Under `dupDivExpectation p r G` (`p, r ∈ [0, 1]`, `1 ≤ n`), the expected squared change in the
isolated-vertex count is at most `1`. -/
theorem dupDivExpectation_sq_sub_degreeCount_zero_le {n : ℕ} (hn : 1 ≤ n) {p r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) :
    dupDivExpectation p r G
        (fun H ↦ ((degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2) ≤ 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc dupDivExpectation p r G (fun H ↦ ((degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2)
      ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) :=
        dupDivExpectation_le_of_step hp₀ hp₁ hr₀ hr₁ G fun v b keepNbr ↦
          sq_sub_degreeCount_dupDivStepGraph_zero_le G v b keepNbr
    _ = 1 := by simp [hn']

/-- Exact vertexwise degree-`k` count increment formula (`1 ≤ k`) for
`dupDivStepGraph G v keepParent keepNbr` in terms of parent degree, child degree, and retained
neighbors of degrees `k - 1` and `k`. -/
theorem degreeCount_dupDivStepGraph_pos_cast_sub {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (v : Fin n) (keepParent : Bool) (keepNbr : Fin n → Bool) :
    (degreeCount (dupDivStepGraph G v keepParent keepNbr) k : ℝ) - (degreeCount G k : ℝ) =
      (if keepParent = true then
          (if vertexDegree G v = k - 1 then (1 : ℝ) else 0) -
            (if vertexDegree G v = k then (1 : ℝ) else 0)
        else 0) +
        (if vertexDegree (dupDivStepGraph G v keepParent keepNbr) (Fin.last n) = k then
          (1 : ℝ) else 0) +
        ({u : Fin n | G.Adj v u ∧ vertexDegree G u = k - 1 ∧ keepNbr u = true}.ncard : ℝ) -
        ({u : Fin n | G.Adj v u ∧ vertexDegree G u = k ∧ keepNbr u = true}.ncard : ℝ) := by
  classical
  let H := dupDivStepGraph G v keepParent keepNbr
  rw [degreeCount_cast_eq_sum_ite H k, Fin.sum_univ_castSucc, degreeCount_cast_eq_sum_ite G k,
    add_sub_right_comm, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hvterm :
      (if vertexDegree H (Fin.castSucc v) = k then (1 : ℝ) else 0) -
          (if vertexDegree G v = k then (1 : ℝ) else 0) =
        if keepParent = true then
          (if vertexDegree G v = k - 1 then (1 : ℝ) else 0) -
            (if vertexDegree G v = k then (1 : ℝ) else 0)
        else 0 := by
    rw [vertexDegree_dupDivStepGraph_castSucc_self]
    cases keepParent
    · simp
    · simp only [↓reduceIte]
      congr 1; exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let fNbr (u : Fin n) : ℝ :=
    (if G.Adj v u ∧ vertexDegree G u = k - 1 ∧ keepNbr u = true then (1 : ℝ) else 0) -
      (if G.Adj v u ∧ vertexDegree G u = k ∧ keepNbr u = true then (1 : ℝ) else 0)
  have herase :
      (∑ u ∈ Finset.univ.erase v,
          ((if vertexDegree H (Fin.castSucc u) = k then (1 : ℝ) else 0) -
            (if vertexDegree G u = k then (1 : ℝ) else 0))) =
        ∑ u : Fin n, fNbr u := by
    have hpt : ∀ u ∈ Finset.univ.erase v,
        (if vertexDegree H (Fin.castSucc u) = k then (1 : ℝ) else 0) -
          (if vertexDegree G u = k then (1 : ℝ) else 0) = fNbr u := by
      intro u hu
      have huv : u ≠ v := Finset.ne_of_mem_erase hu
      by_cases hvu : G.Adj v u
      · rw [vertexDegree_dupDivStepGraph_castSucc_of_adj G keepParent keepNbr hvu]
        cases hkn : keepNbr u
        · simp [fNbr, hvu, hkn]
        · simp only [fNbr, hvu, hkn, ↓reduceIte, true_and, and_true]
          congr 1; exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [vertexDegree_dupDivStepGraph_castSucc_of_not_adj G keepParent keepNbr huv hvu]
        simp [fNbr, hvu]
    rw [Finset.sum_congr rfl hpt, ← Finset.add_sum_erase _ fNbr (Finset.mem_univ v)]
    have hfv : fNbr v = 0 := by simp [fNbr]
    rw [hfv, zero_add]
  rw [hvterm, herase, ncard_setOf_cast_eq_sum, ncard_setOf_cast_eq_sum]
  simp only [fNbr, Finset.sum_sub_distrib]; ring

/-- Squared degree-`k` increment bound (`1 ≤ k`) for `dupDivStepGraph G v true keepNbr`:
`((degreeCount H k : ℝ) - degreeCount G k) ^ 2 ≤ 5 * (vertexDegree G v : ℝ) ^ 2 + 4`. -/
theorem sq_sub_degreeCount_dupDivStepGraph_true_pos_le {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (v : Fin n) (keepNbr : Fin n → Bool) :
    ((degreeCount (dupDivStepGraph G v true keepNbr) k : ℝ) - (degreeCount G k : ℝ)) ^ 2 ≤
      5 * (vertexDegree G v : ℝ) ^ 2 + 4 := by
  let H := dupDivStepGraph G v true keepNbr
  rw [show dupDivStepGraph G v true keepNbr = H from rfl,
    degreeCount_dupDivStepGraph_pos_cast_sub hk]
  simp only [↓reduceIte]
  let A : Set (Fin n) := {u | G.Adj v u ∧ vertexDegree G u = k ∧ keepNbr u = true}
  let B : Set (Fin n) := {u | G.Adj v u ∧ vertexDegree G u = k - 1 ∧ keepNbr u = true}
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (by omega : k ≠ k - 1) (h₁.2.1.symm.trans h₂.2.1)
  have hab : (A.ncard : ℝ) + (B.ncard : ℝ) ≤ (vertexDegree G v : ℝ) := by
    exact_mod_cast ncard_disjoint_nbr_subsets_le G v hdisj (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have ha : (0 : ℝ) ≤ A.ncard := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ B.ncard := Nat.cast_nonneg _
  have hi₁ := ite_zero_one_bounds (vertexDegree G v = k - 1)
  have hi₂ := ite_zero_one_bounds (vertexDegree G v = k)
  have hi₃ := ite_zero_one_bounds (vertexDegree H (Fin.last n) = k)
  exact (sq_le_of_bounds (b := (vertexDegree G v : ℝ) + 2) (by linarith) (by linarith)).trans
    (add_two_sq_le_five_mul_sq_add_four (vertexDegree G v))

/-- Squared degree-`k` increment bound (`1 ≤ k`) for `dupDivStepGraph G v false keepNbr`:
`((degreeCount H k : ℝ) - degreeCount G k) ^ 2 ≤ 3 * (vertexDegree G v : ℝ) ^ 2 + 1`. -/
theorem sq_sub_degreeCount_dupDivStepGraph_false_pos_le {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (v : Fin n) (keepNbr : Fin n → Bool) :
    ((degreeCount (dupDivStepGraph G v false keepNbr) k : ℝ) - (degreeCount G k : ℝ)) ^ 2 ≤
      3 * (vertexDegree G v : ℝ) ^ 2 + 1 := by
  let H := dupDivStepGraph G v false keepNbr
  rw [show dupDivStepGraph G v false keepNbr = H from rfl,
    degreeCount_dupDivStepGraph_pos_cast_sub hk]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  let A : Set (Fin n) := {u | G.Adj v u ∧ vertexDegree G u = k ∧ keepNbr u = true}
  let B : Set (Fin n) := {u | G.Adj v u ∧ vertexDegree G u = k - 1 ∧ keepNbr u = true}
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (by omega : k ≠ k - 1) (h₁.2.1.symm.trans h₂.2.1)
  have hab : (A.ncard : ℝ) + (B.ncard : ℝ) ≤ (vertexDegree G v : ℝ) := by
    exact_mod_cast ncard_disjoint_nbr_subsets_le G v hdisj (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have ha : (0 : ℝ) ≤ A.ncard := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ B.ncard := Nat.cast_nonneg _
  have hi := ite_zero_one_bounds (vertexDegree H (Fin.last n) = k)
  exact (sq_le_of_bounds (b := (vertexDegree G v : ℝ) + 1) (by linarith) (by linarith)).trans
    (add_one_sq_le_three_mul_sq_add_one (vertexDegree G v))

/-- Uniform squared degree-`k` increment bound (`1 ≤ k`) across both `keepParent` flags:
`((degreeCount H k : ℝ) - degreeCount G k) ^ 2 ≤ 5 * (vertexDegree G v : ℝ) ^ 2 + 4`. -/
theorem sq_sub_degreeCount_dupDivStepGraph_pos_le {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (v : Fin n) (keepParent : Bool) (keepNbr : Fin n → Bool) :
    ((degreeCount (dupDivStepGraph G v keepParent keepNbr) k : ℝ) - (degreeCount G k : ℝ)) ^ 2 ≤
      5 * (vertexDegree G v : ℝ) ^ 2 + 4 := by
  cases keepParent
  · exact (sq_sub_degreeCount_dupDivStepGraph_false_pos_le hk G v keepNbr).trans
      (by nlinarith [sq_nonneg (vertexDegree G v : ℝ)])
  · exact sq_sub_degreeCount_dupDivStepGraph_true_pos_le hk G v keepNbr

/-- One-step duplication-divergence second-moment bound for positive degree `1 ≤ k` (`1 ≤ n`,
`p, r ∈ [0, 1]`). -/
theorem dupDivExpectation_sq_sub_degreeCount_pos_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G : SimpleGraph (Fin n)) :
    dupDivExpectation p r G
        (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) ≤
      5 * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 4 := by
  calc dupDivExpectation p r G (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2)
      ≤ (n : ℝ)⁻¹ * ∑ v : Fin n, (5 * (vertexDegree G v : ℝ) ^ 2 + 4) :=
        dupDivExpectation_le_of_step hp₀ hp₁ hr₀ hr₁ G fun v b keepNbr ↦
          sq_sub_degreeCount_dupDivStepGraph_pos_le hk G v b keepNbr
    _ = 5 * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 4 :=
        inv_mul_sum_linear_sq_vertexDegree hn G 5 4

/-! ### 3. Deletion-step vertexwise degree-count increments and squared bounds -/

private lemma degreeCount_delOnlyStepGraph_cast_sub {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (k : ℕ) :
    (degreeCount (delOnlyStepGraph G v) k : ℝ) - (degreeCount G k : ℝ) =
      (if k = 0 then (1 : ℝ) else 0) -
        (if vertexDegree G v = k then (1 : ℝ) else 0) +
        (degNeighborCountOfVert G (k + 1) v : ℝ) -
        (degNeighborCountOfVert G k v : ℝ) := by
  classical
  rw [degreeCount_cast_eq_sum_ite (delOnlyStepGraph G v) k, degreeCount_cast_eq_sum_ite G k,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have hvterm :
      (if vertexDegree (delOnlyStepGraph G v) v = k then (1 : ℝ) else 0) -
          (if vertexDegree G v = k then (1 : ℝ) else 0) =
        (if k = 0 then (1 : ℝ) else 0) - (if vertexDegree G v = k then (1 : ℝ) else 0) := by
    rw [vertexDegree_delOnlyStepGraph_self]; congr 1; simp [eq_comm]
  let fNbr (u : Fin n) : ℝ :=
    (if G.Adj v u ∧ vertexDegree G u = k + 1 then (1 : ℝ) else 0) -
      (if G.Adj v u ∧ vertexDegree G u = k then (1 : ℝ) else 0)
  have herase :
      (∑ u ∈ Finset.univ.erase v,
          ((if vertexDegree (delOnlyStepGraph G v) u = k then (1 : ℝ) else 0) -
            (if vertexDegree G u = k then (1 : ℝ) else 0))) =
        ∑ u : Fin n, fNbr u := by
    have hpt : ∀ u ∈ Finset.univ.erase v,
        (if vertexDegree (delOnlyStepGraph G v) u = k then (1 : ℝ) else 0) -
          (if vertexDegree G u = k then (1 : ℝ) else 0) = fNbr u := by
      intro u hu
      have huv : u ≠ v := Finset.ne_of_mem_erase hu
      by_cases hvu : G.Adj v u
      · have hpos : 0 < vertexDegree G u := (vertexDegree_pos_iff G u).mpr ⟨v, hvu.symm⟩
        rw [vertexDegree_delOnlyStepGraph_of_adj G hvu]
        simp only [fNbr, hvu, true_and]
        congr 1; exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [vertexDegree_delOnlyStepGraph_of_not_adj G huv hvu]; simp [fNbr, hvu]
    rw [Finset.sum_congr rfl hpt, ← Finset.add_sum_erase _ fNbr (Finset.mem_univ v)]
    have hfv : fNbr v = 0 := by simp [fNbr]
    rw [hfv, zero_add]
  rw [hvterm, herase, degNeighborCountOfVert_def, degNeighborCountOfVert_def,
    ncard_setOf_cast_eq_sum, ncard_setOf_cast_eq_sum]
  simp only [fNbr, Finset.sum_sub_distrib]; ring

/-- Change in the isolated-vertex count under `delAddStepGraph G v` when `v` is already isolated:
only the newly added isolated vertex `Fin.last n` contributes `+1`. -/
theorem degreeCount_delAddStepGraph_zero_cast_sub_of_eq_zero {n : ℕ} (G : SimpleGraph (Fin n))
    {v : Fin n} (hv : vertexDegree G v = 0) :
    (degreeCount (delAddStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ) = 1 := by
  have hdeg1 : degNeighborCountOfVert G 1 v = 0 := by
    have hle := degNeighborCountOfVert_le_vertexDegree G 1 v; omega
  rw [degreeCount_delAddStepGraph_zero, Nat.cast_add, Nat.cast_one, add_sub_right_comm,
    degreeCount_delOnlyStepGraph_cast_sub, degNeighborCountOfVert_zero_eq, hdeg1, hv]
  simp

/-- Change in the isolated-vertex count under `delAddStepGraph G v` when `v` is non-isolated:
both `v` and `Fin.last n` become isolated (`+2`), plus every degree-`1` neighbor of `v`. -/
theorem degreeCount_delAddStepGraph_zero_cast_sub_of_ne_zero {n : ℕ} (G : SimpleGraph (Fin n))
    {v : Fin n} (hv : vertexDegree G v ≠ 0) :
    (degreeCount (delAddStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ) =
      (degNeighborCountOfVert G 1 v : ℝ) + 2 := by
  rw [degreeCount_delAddStepGraph_zero, Nat.cast_add, Nat.cast_one, add_sub_right_comm,
    degreeCount_delOnlyStepGraph_cast_sub, degNeighborCountOfVert_zero_eq,
    ite_eq_right_iff.mpr fun h ↦ absurd h hv]
  simp; ring

/-- Every deletion-and-addition step increases the isolated-vertex count by at least `1`. -/
theorem add_one_le_degreeCount_delAddStepGraph_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) :
    degreeCount G 0 + 1 ≤ degreeCount (delAddStepGraph G v) 0 := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_one, ← le_sub_iff_add_le']
  by_cases hv : vertexDegree G v = 0
  · rw [degreeCount_delAddStepGraph_zero_cast_sub_of_eq_zero G hv]
  · rw [degreeCount_delAddStepGraph_zero_cast_sub_of_ne_zero G hv]
    have : (0 : ℝ) ≤ (degNeighborCountOfVert G 1 v : ℝ) := Nat.cast_nonneg _
    linarith

/-- Squared isolated-vertex increment bound for `delAddStepGraph G v`:
`((degreeCount (delAddStepGraph G v) 0 : ℝ) - degreeCount G 0) ^ 2 ≤ 5 * l ^ 2 + 4` where
`l = vertexDegree G v`. -/
theorem sq_sub_degreeCount_delAddStepGraph_zero_le {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((degreeCount (delAddStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2 ≤
      5 * (vertexDegree G v : ℝ) ^ 2 + 4 := by
  by_cases hv : vertexDegree G v = 0
  · rw [degreeCount_delAddStepGraph_zero_cast_sub_of_eq_zero G hv, hv]; norm_num
  · rw [degreeCount_delAddStepGraph_zero_cast_sub_of_ne_zero G hv]
    have hle : (degNeighborCountOfVert G 1 v : ℝ) ≤ (vertexDegree G v : ℝ) := by
      exact_mod_cast degNeighborCountOfVert_le_vertexDegree G 1 v
    have hnn : (0 : ℝ) ≤ (degNeighborCountOfVert G 1 v : ℝ) := Nat.cast_nonneg _
    exact (sq_le_of_bounds (b := (vertexDegree G v : ℝ) + 2) (by linarith) (by linarith)).trans
      (add_two_sq_le_five_mul_sq_add_four (vertexDegree G v))

/-- Squared isolated-vertex increment bound for `delOnlyStepGraph G v`:
`((degreeCount (delOnlyStepGraph G v) 0 : ℝ) - degreeCount G 0) ^ 2 ≤ 3 * l ^ 2 + 1`. -/
theorem sq_sub_degreeCount_delOnlyStepGraph_zero_le {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) :
    ((degreeCount (delOnlyStepGraph G v) 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2 ≤
      3 * (vertexDegree G v : ℝ) ^ 2 + 1 := by
  rw [degreeCount_delOnlyStepGraph_cast_sub, degNeighborCountOfVert_zero_eq]
  simp only [↓reduceIte, Nat.cast_zero, sub_zero, zero_add]
  have hle : (degNeighborCountOfVert G 1 v : ℝ) ≤ (vertexDegree G v : ℝ) := by
    exact_mod_cast degNeighborCountOfVert_le_vertexDegree G 1 v
  have hnn : (0 : ℝ) ≤ (degNeighborCountOfVert G 1 v : ℝ) := Nat.cast_nonneg _
  have hi := ite_zero_one_bounds (vertexDegree G v = 0)
  exact (sq_le_of_bounds (b := (vertexDegree G v : ℝ) + 1) (by linarith) (by linarith)).trans
    (add_one_sq_le_three_mul_sq_add_one (vertexDegree G v))

/-- Exact vertexwise degree-`k` count increment formula (`1 ≤ k`) for `delAddStepGraph G v`:
`(degNeighborCountOfVert G (k + 1) v : ℝ) - degNeighborCountOfVert G k v - 1_{d(v) = k}`. -/
theorem degreeCount_delAddStepGraph_pos_cast_sub {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (v : Fin n) :
    (degreeCount (delAddStepGraph G v) k : ℝ) - (degreeCount G k : ℝ) =
      (degNeighborCountOfVert G (k + 1) v : ℝ) -
        (degNeighborCountOfVert G k v : ℝ) -
        (if vertexDegree G v = k then 1 else 0) := by
  rw [degreeCount_delAddStepGraph_of_pos G v hk, degreeCount_delOnlyStepGraph_cast_sub,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : k ≠ 0)]
  ring

/-- Squared degree-`k` increment bound (`1 ≤ k`) for `delAddStepGraph G v`:
`((degreeCount (delAddStepGraph G v) k : ℝ) - degreeCount G k) ^ 2 ≤ 3 * l ^ 2 + 1`. -/
theorem sq_sub_degreeCount_delAddStepGraph_pos_le {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((degreeCount (delAddStepGraph G v) k : ℝ) - (degreeCount G k : ℝ)) ^ 2 ≤
      3 * (vertexDegree G v : ℝ) ^ 2 + 1 := by
  rw [degreeCount_delAddStepGraph_pos_cast_sub hk]
  have hdisj : Disjoint {u : Fin n | G.Adj v u ∧ vertexDegree G u = k + 1}
      {u : Fin n | G.Adj v u ∧ vertexDegree G u = k} :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (by omega : k + 1 ≠ k) (h₁.2.symm.trans h₂.2)
  have hab_nat : degNeighborCountOfVert G (k + 1) v + degNeighborCountOfVert G k v ≤
      vertexDegree G v := by
    rw [degNeighborCountOfVert_def, degNeighborCountOfVert_def]
    exact ncard_disjoint_nbr_subsets_le G v hdisj (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hab : (degNeighborCountOfVert G (k + 1) v : ℝ) + (degNeighborCountOfVert G k v : ℝ) ≤
      (vertexDegree G v : ℝ) := by exact_mod_cast hab_nat
  have hs : (0 : ℝ) ≤ (degNeighborCountOfVert G (k + 1) v : ℝ) := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ (degNeighborCountOfVert G k v : ℝ) := Nat.cast_nonneg _
  have hi := ite_zero_one_bounds (vertexDegree G v = k)
  exact (sq_le_of_bounds (b := (vertexDegree G v : ℝ) + 1) (by linarith) (by linarith)).trans
    (add_one_sq_le_three_mul_sq_add_one (vertexDegree G v))

/-! ### 4. One-step second-moment bounds for Model A and Model B -/

/-- One-step isolated-vertex second-moment upper bound (`Finset.range n` form) for Model A
(`1 ≤ n`, `p, q, r ∈ [0, 1]`). -/
theorem modelAStepExpectation_sq_sub_degreeCount_zero_le {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G
        (fun H ↦ ((degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2) ≤
      5 * (1 - q) * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 5 := by
  rw [modelAStepExpectation_def]
  have h₁ := mul_le_mul_of_nonneg_left
    (dupDivExpectation_sq_sub_degreeCount_zero_le hn hp₀ hp₁ hr₀ hr₁ G) hq₀
  have h₂ := mul_le_mul_of_nonneg_left
    (inv_mul_sum_le_linear_sq_vertexDegree hn G 5 4
      (sq_sub_degreeCount_delAddStepGraph_zero_le G))
    (by linarith : 0 ≤ 1 - q)
  linarith

/-- One-step isolated-vertex second-moment upper bound (`Finset.Icc 0 (n - 1)` form) for Model A
(`1 ≤ n`, `p, q, r ∈ [0, 1]`). -/
theorem modelAStepExpectation_sq_sub_degreeCount_zero_le_Icc {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G
        (fun H ↦ ((degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2) ≤
      5 * (1 - q) *
        (∑ j ∈ Finset.Icc 0 (n - 1), (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 5 := by
  rw [sum_Icc_zero_pred_eq_sum_range hn]
  exact modelAStepExpectation_sq_sub_degreeCount_zero_le hn hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G

/-- One-step positive-degree second-moment upper bound (`Finset.range n` form) for Model A
(`1 ≤ n`, `1 ≤ k`, `p, q, r ∈ [0, 1]`). -/
theorem modelAStepExpectation_sq_sub_degreeCount_pos_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G
        (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) ≤
      (3 + 2 * q) * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 4 := by
  rw [modelAStepExpectation_def]
  have h₁ := mul_le_mul_of_nonneg_left
    (dupDivExpectation_sq_sub_degreeCount_pos_le hn hk hp₀ hp₁ hr₀ hr₁ G) hq₀
  have h₂ := mul_le_mul_of_nonneg_left
    (inv_mul_sum_le_linear_sq_vertexDegree hn G 3 1
      (sq_sub_degreeCount_delAddStepGraph_pos_le hk G))
    (by linarith : 0 ≤ 1 - q)
  linarith

/-- One-step positive-degree second-moment upper bound (`Finset.Icc 0 (n - 1)` form) for Model A
(`1 ≤ n`, `1 ≤ k`, `p, q, r ∈ [0, 1]`). -/
theorem modelAStepExpectation_sq_sub_degreeCount_pos_le_Icc {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G
        (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) ≤
      (3 + 2 * q) *
        (∑ j ∈ Finset.Icc 0 (n - 1), (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 4 := by
  rw [sum_Icc_zero_pred_eq_sum_range hn]
  exact modelAStepExpectation_sq_sub_degreeCount_pos_le hn hk hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G

/-- One-step isolated-vertex second-moment upper bound for Model B (`1 ≤ n`, `p, q, r ∈ [0, 1]`),
using `delOnlyStepGraph` on deletion transitions. -/
theorem modelBStepExpectation_sq_sub_degreeCount_zero_le {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ ((degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2)
        (fun H ↦ ((degreeCount H 0 : ℝ) - (degreeCount G 0 : ℝ)) ^ 2) ≤
      3 * (1 - q) * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 1 := by
  rw [modelBStepExpectation_def]
  have h₁ := mul_le_mul_of_nonneg_left
    (dupDivExpectation_sq_sub_degreeCount_zero_le hn hp₀ hp₁ hr₀ hr₁ G) hq₀
  have h₂ := mul_le_mul_of_nonneg_left
    (inv_mul_sum_le_linear_sq_vertexDegree hn G 3 1
      (sq_sub_degreeCount_delOnlyStepGraph_zero_le G))
    (by linarith : 0 ≤ 1 - q)
  linarith

/-- One-step positive-degree second-moment upper bound for Model B (`1 ≤ n`, `1 ≤ k`,
`p, q, r ∈ [0, 1]`): since `delAddStepGraph` and `delOnlyStepGraph` agree on positive degrees,
Model B satisfies the same bound as Model A. -/
theorem modelBStepExpectation_sq_sub_degreeCount_pos_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G
        (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2)
        (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) ≤
      (3 + 2 * q) * (∑ j ∈ Finset.range n, (j : ℝ) ^ 2 * ((degreeCount G j : ℝ) / n)) + 4 := by
  have heq :
      modelBStepExpectation p q r G
          (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2)
          (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) =
        modelAStepExpectation p q r G
          (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) := by
    simp only [modelBStepExpectation_def, modelAStepExpectation_def,
      degreeCount_delAddStepGraph_of_pos G _ hk]
  rw [heq]
  exact modelAStepExpectation_sq_sub_degreeCount_pos_le hn hk hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G

/-! ### 5. Sharp `p = 1, q = 1` second-moment bound -/

/-- Pathwise sharp squared degree-count increment bound when `keepNbr = fun _ ↦ false` (`p = 1`
duplication-divergence): at most `4` for leaves (`k = 1`) and at most `1` for every `k ≠ 1`. -/
theorem sq_sub_degreeCount_dupDivStepGraph_false_le {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (keepParent : Bool) (k : ℕ) :
    ((degreeCount (dupDivStepGraph G v keepParent (fun _ ↦ false)) k : ℝ) -
        (degreeCount G k : ℝ)) ^ 2 ≤
      if k = 1 then 4 else 1 := by
  rcases eq_or_ne k 0 with rfl | hk₀
  · simpa using sq_sub_degreeCount_dupDivStepGraph_zero_le G v keepParent (fun _ ↦ false)
  · have hk₁ : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk₀
    rw [degreeCount_dupDivStepGraph_pos_cast_sub hk₁, vertexDegree_dupDivStepGraph_last]
    simp only [Bool.false_eq_true, and_false, Set.ofPred_false, Set.ncard_empty, add_zero,
      Nat.cast_zero, sub_zero]
    rcases eq_or_ne k 1 with rfl | hk_ne_one
    · cases keepParent <;> simp only [↓reduceIte, Bool.false_eq_true]
      · norm_num
      · split_ifs <;> first | omega | norm_num
    · simp only [hk_ne_one, ↓reduceIte]
      cases keepParent <;> simp only [↓reduceIte, Bool.false_eq_true]
      · have hne : (0 : ℕ) ≠ k := hk₀.symm
        simp [hne]
      · have hne : (1 : ℕ) ≠ k := hk_ne_one.symm
        simp only [hne, ↓reduceIte, add_zero]
        split_ifs <;> first | omega | norm_num

/-- Sharp one-step second-moment bound at `p = 1, q = 1` (`1 ≤ n`, `0 ≤ r ≤ 1`): the expected
squared change in `degreeCount · k` is bounded by `4` when `k = 1` and by `1` when `k ≠ 1`. -/
theorem modelAStepExpectation_one_one_sq_sub_degreeCount_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n)) (k : ℕ) :
    modelAStepExpectation 1 1 r G
        (fun H ↦ ((degreeCount H k : ℝ) - (degreeCount G k : ℝ)) ^ 2) ≤
      if k = 1 then 4 else 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℝ := if k = 1 then 4 else 1
  rw [modelAStepExpectation_percolation_rrt]
  have hv (v : Fin n) :
      r * ((degreeCount (dupDivStepGraph G v true (fun _ ↦ false)) k : ℝ) -
          (degreeCount G k : ℝ)) ^ 2 +
        (1 - r) * ((degreeCount (dupDivStepGraph G v false (fun _ ↦ false)) k : ℝ) -
          (degreeCount G k : ℝ)) ^ 2 ≤ c := by
    have ht := mul_le_mul_of_nonneg_left
      (sq_sub_degreeCount_dupDivStepGraph_false_le G v true k) hr₀
    have hf := mul_le_mul_of_nonneg_left
      (sq_sub_degreeCount_dupDivStepGraph_false_le G v false k) (by linarith : 0 ≤ 1 - r)
    linarith
  calc (n : ℝ)⁻¹ * ∑ v : Fin n,
        (r * ((degreeCount (dupDivStepGraph G v true (fun _ ↦ false)) k : ℝ) -
            (degreeCount G k : ℝ)) ^ 2 +
          (1 - r) * ((degreeCount (dupDivStepGraph G v false (fun _ ↦ false)) k : ℝ) -
            (degreeCount G k : ℝ)) ^ 2)
      ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv v) (by positivity)
    _ = c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn']

end Papers.arxiv_2501_11077
