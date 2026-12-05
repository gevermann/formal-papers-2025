module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.RecursionTree
public import Papers.arxiv_2501_09091.Algorithm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Runtime Analysis of the Recursive QPTAS (`arXiv:2501.09091`, Lemma 1)

This module formalizes the operation-count model and running-time bound (**Lemma 1**,
`lemma:runtime`, `main.tex:406-416`) for the Section 2 recursive algorithm of Syamantak Das and
Andreas Wiese, *"A simpler QPTAS for scheduling jobs with precedence constraints"*
(`arXiv:2501.09091`), reusing `Nat.recursionBound` and `Nat.recursionBound_le` from
`CslibFrontier.Foundations.Data.Nat.RecursionTree`.

## Main definitions

* `solveRecSteps`: input-dependent operation count tracing every candidate `(al, pts)` and
  recursive subcall executed by `solveRec`.
* `solveRecWork`, `solveFixedTWork`: recursion-tree work upper bounds for `solveRec` and
  `solveFixedT`.

## Main results

* `solveRecSteps_le_work`: every execution of `solveRec` takes at most `solveRecWork` steps.
* `solveRecWork_le_recursionBound`: comparison with `Nat.recursionBound`.
* `solveFixedTWork_le_pow`: explicit `n ^ (16 * k * maxDepth)` bound (`main.tex:415`).
* `lemma_runtime`: **Lemma 1 (`lemma:runtime`, `main.tex:406-416`)**, bounding `solveFixedTWork`
  by `n ^ ((Nat.log 2 n) ^ ((m * q) ^ 2 + 2 * (m * q) + 7))` for all `n ≥ 4`.
* `lemma_runtime_asymp`: asymptotic form `n ^ ((Nat.log 2 n) ^ (10 * (m * q)))` once
  `Nat.log 2 n ≥ m * q`.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset

/-- Exact input-dependent operation count tracing every candidate `(al, pts)` and recursive call
executed by `solveRec` (charging `(I.len + 1) * (n + 1) ^ 3` per `edfRun`/validity check). -/
def solveRecSteps {J : Type*} [LinearOrder J] (m : ℕ) (prec : J → J → Prop) [DecidableRel prec]
    (k n : ℕ) : ℕ → TimeInterval → Finset J → (J → ℕ) → Finset J → ℕ
  | 0, _, _, _, _ => 1
  | fuel + 1, I, G_in, σ_in, J_bottom =>
    if I.len ≤ 1 then
      1 + (I.len + 1) * (n + 1) ^ 3
    else
      let assigns := allAssignLists (J_bottom.sort (· ≤ ·)) (I.toFinset.sort (· ≤ ·)) k
      let parts := allPartitionLists I k
      1 + (assigns.map fun al =>
        let (G_add, σ_add) := assignToFinset al
        let G := G_in ∪ G_add
        let σ := fun j => if j ∈ G_in then σ_in j else σ_add j
        if checkValidGuess m prec I G σ (G_in ∪ J_bottom) then
          (parts.map fun pts =>
            match toPartition? I pts with
            | none => 1
            | some P =>
              (I.len + 1) * (n + 1) ^ 3 +
              ∑ i : Fin P.numSegs,
                solveRecSteps m prec k n fuel (P.seg i)
                  (G.filter fun g => (P.seg i).contains (σ g)) σ
                  (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i)).sum
        else 1).sum

/-- Combinatorial upper bound on the recursion-tree work of `solveRec` with parameters
`(k, n, T, fuel)` (matching every branching factor of `allAssignLists`, `allPartitionLists`,
`max 1 k` subcalls, and `(T + 1) * (n + 1) ^ 3` local work per candidate). -/
@[expose] def solveRecWork (k n T : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel + 1 =>
    1 + (1 + n * T) ^ k * (T + 1) ^ (max 1 k - 1) *
      ((T + 1) * (n + 1) ^ 3 + max 1 k * solveRecWork k n T fuel)

/-- `solveRecWork` is always at least `1`. -/
theorem one_le_solveRecWork (k n T : ℕ) : ∀ fuel, 1 ≤ solveRecWork k n T fuel
  | 0 => le_rfl
  | _ + 1 => Nat.le_add_right 1 _

/-- Total operation count of `solveFixedT` (recursive search + greedy reinsertion). -/
@[expose] def solveFixedTWork (m q n T : ℕ) : ℕ :=
  solveRecWork (paramK m q n) n T (maxDepth m q n) + (T + 1) * (n + 1) ^ 3

/-- Every call to `solveFixedTWork` performs at least the root node's job-guessing branching
work `(1 + n * T) ^ (paramK m q n)`. -/
theorem branch_le_solveFixedTWork (m q n T : ℕ) :
    (1 + n * T) ^ (paramK m q n) ≤ solveFixedTWork m q n T := by
  unfold solveFixedTWork
  have hD : maxDepth m q n = (maxDepth m q n - 1) + 1 :=
    (Nat.sub_add_cancel (one_le_maxDepth m q n)).symm
  rw [hD, solveRecWork]
  have hpos1 : 0 < (T + 1) ^ (max 1 (paramK m q n) - 1) := Nat.pow_pos (by omega)
  have hpos2 : 0 < (T + 1) * (n + 1) ^ 3 +
      max 1 (paramK m q n) * solveRecWork (paramK m q n) n T (maxDepth m q n - 1) := by
    have : 0 < (T + 1) * (n + 1) ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  have hmul : (1 + n * T) ^ (paramK m q n) ≤
      ((1 + n * T) ^ (paramK m q n) * (T + 1) ^ (max 1 (paramK m q n) - 1)) *
      ((T + 1) * (n + 1) ^ 3 +
        max 1 (paramK m q n) * solveRecWork (paramK m q n) n T (maxDepth m q n - 1)) := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hpos1 hpos2)
  exact (hmul.trans (Nat.le_add_left _ 1)).trans (Nat.le_add_right _ _)

private theorem list_map_sum_le {α : Type*} (l : List α) (f : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).sum ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Every execution of `solveRec` performs at most `solveRecWork k n T fuel` operations
whenever `#J_bottom ≤ n` and `I.len ≤ T`. -/
theorem solveRecSteps_le_work {J : Type*} [LinearOrder J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (k n T : ℕ) :
    ∀ (fuel : ℕ) (I : TimeInterval) (G_in : Finset J) (σ_in : J → ℕ) (J_bottom : Finset J),
      #J_bottom ≤ n → I.len ≤ T →
      solveRecSteps m prec k n fuel I G_in σ_in J_bottom ≤ solveRecWork k n T fuel
  | 0, _, _, _, _, _, _ => le_rfl
  | fuel + 1, I, G_in, σ_in, J_bottom, hJn, hIT => by
    unfold solveRecSteps solveRecWork
    split_ifs with hlen1
    · have h1 : 1 ≤ (1 + n * T) ^ k := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (T + 1) ^ (max 1 k - 1) := Nat.one_le_pow _ _ (by omega)
      have h3 : (I.len + 1) * (n + 1) ^ 3 ≤ (T + 1) * (n + 1) ^ 3 :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : 1 ≤ (1 + n * T) ^ k * (T + 1) ^ (max 1 k - 1) := Nat.mul_pos h1 h2
      have h5 : (I.len + 1) * (n + 1) ^ 3 ≤
          (1 + n * T) ^ k * (T + 1) ^ (max 1 k - 1) *
            ((T + 1) * (n + 1) ^ 3 + max 1 k * solveRecWork k n T fuel) :=
        (h3.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_left _ h4)
      omega
    · set assigns := allAssignLists (J_bottom.sort (· ≤ ·)) (I.toFinset.sort (· ≤ ·)) k
      set parts := allPartitionLists I k
      set W := (T + 1) * (n + 1) ^ 3 + max 1 k * solveRecWork k n T fuel
      have hW_pos : 1 ≤ W := by
        have h1 := one_le_solveRecWork k n T fuel
        have h2 : 1 ≤ max 1 k := le_max_left 1 k
        have h3 : 1 ≤ max 1 k * solveRecWork k n T fuel := Nat.mul_pos h2 h1
        dsimp only [W]
        omega
      have hpart_len : parts.length = (I.len + 1) ^ (max 1 k - 1) :=
        length_allPartitionLists I k
      have hpart_le : parts.length ≤ (T + 1) ^ (max 1 k - 1) := by
        rw [hpart_len]
        exact Nat.pow_le_pow_left (by omega) _
      have hassign_len : assigns.length ≤ (1 + n * T) ^ k := by
        dsimp only [assigns]
        rw [length_allAssignLists, Finset.length_sort, Finset.length_sort,
          TimeInterval.card_toFinset]
        exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul hJn hIT) 1) k
      have heach_assign : ∀ al ∈ assigns,
          (let (G_add, σ_add) := assignToFinset al
           let G := G_in ∪ G_add
           let σ := fun j => if j ∈ G_in then σ_in j else σ_add j
           if checkValidGuess m prec I G σ (G_in ∪ J_bottom) then
             (parts.map fun pts =>
               match toPartition? I pts with
               | none => 1
               | some P =>
                 (I.len + 1) * (n + 1) ^ 3 +
                 ∑ i : Fin P.numSegs,
                   solveRecSteps m prec k n fuel (P.seg i)
                     (G.filter fun g => (P.seg i).contains (σ g)) σ
                     (bottomJobsIn prec P G σ (G_in ∪ J_bottom) i)).sum
           else 1) ≤ (T + 1) ^ (max 1 k - 1) * W := by
        intro al hal
        dsimp only
        split_ifs with hval
        · have heach_part : ∀ pts ∈ parts,
              (match toPartition? I pts with
               | none => 1
               | some P =>
                 (I.len + 1) * (n + 1) ^ 3 +
                 ∑ i : Fin P.numSegs,
                   solveRecSteps m prec k n fuel (P.seg i)
                     ((G_in ∪ (assignToFinset al).1).filter fun g =>
                       (P.seg i).contains (if g ∈ G_in then σ_in g else (assignToFinset al).2 g))
                     (fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j)
                     (bottomJobsIn prec P (G_in ∪ (assignToFinset al).1)
                       (fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j)
                       (G_in ∪ J_bottom) i)) ≤ W := by
            intro pts hpts
            cases htp : toPartition? I pts with
            | none => exact hW_pos
            | some P =>
              have hpts_len : pts.length = max 1 k + 1 := length_of_mem_allPartitionLists hpts
              have hPpts : P.pts = pts := pts_eq_of_toPartition?_eq_some htp
              have hPnum : P.numSegs = max 1 k := by
                have := P.numSegs_add_one; rw [hPpts, hpts_len] at this; omega
              have hsum_le : ∑ i : Fin P.numSegs,
                  solveRecSteps m prec k n fuel (P.seg i)
                    ((G_in ∪ (assignToFinset al).1).filter fun g =>
                      (P.seg i).contains (if g ∈ G_in then σ_in g else (assignToFinset al).2 g))
                    (fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j)
                    (bottomJobsIn prec P (G_in ∪ (assignToFinset al).1)
                      (fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j)
                      (G_in ∪ J_bottom) i) ≤ max 1 k * solveRecWork k n T fuel := by
                calc ∑ i : Fin P.numSegs, _
                    ≤ ∑ _i : Fin P.numSegs, solveRecWork k n T fuel := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      refine solveRecSteps_le_work k n T fuel _ _ _ _ ?_ ?_
                      · have hBsub : bottomJobsIn prec P (G_in ∪ (assignToFinset al).1)
                            (fun j => if j ∈ G_in then σ_in j else (assignToFinset al).2 j)
                            (G_in ∪ J_bottom) i ⊆ J_bottom := by
                          intro u hu
                          have hs := (mem_bottomJobsIn.mp hu).1
                          rw [Finset.mem_sdiff] at hs
                          rcases Finset.mem_union.mp hs.1 with huG | huJ
                          · exact absurd (Finset.mem_union_left _ huG) hs.2
                          · exact huJ
                        exact (Finset.card_le_card hBsub).trans hJn
                      · have hb := P.seg_bounds i
                        exact (TimeInterval.len_mono hb.1 hb.2).trans hIT
                  _ = P.numSegs * solveRecWork k n T fuel := by simp
                  _ = max 1 k * solveRecWork k n T fuel := by rw [hPnum]
              have hloc : (I.len + 1) * (n + 1) ^ 3 ≤ (T + 1) * (n + 1) ^ 3 :=
                Nat.mul_le_mul_right _ (by omega)
              exact Nat.add_le_add hloc hsum_le
          exact (list_map_sum_le parts _ W heach_part).trans (Nat.mul_le_mul_right W hpart_le)
        · have hp : 1 ≤ (T + 1) ^ (max 1 k - 1) := Nat.one_le_pow _ _ (by omega)
          exact Nat.mul_pos hp hW_pos
      refine Nat.add_le_add_left ?_ 1
      have htot := (list_map_sum_le assigns _ _ heach_assign).trans
        (Nat.mul_le_mul_right _ hassign_len)
      rwa [← Nat.mul_assoc] at htot

/-- `solveRecWork` is bounded by `Nat.recursionBound`
(`CslibFrontier.Foundations.Data.Nat.RecursionTree`). -/
theorem solveRecWork_le_recursionBound (k n T fuel d : ℕ) :
    solveRecWork k n T fuel ≤
      Nat.recursionBound
        (fun _ => (1 + n * T) ^ k * (T + 1) ^ (max 1 k - 1) *
          (max 1 k + (T + 1) * (n + 1) ^ 3))
        fuel d := by
  induction fuel generalizing d with
  | zero => simp [solveRecWork]
  | succ fuel ih =>
    rw [solveRecWork, Nat.recursionBound_succ]
    have h1 := one_le_solveRecWork k n T fuel
    have hmul : (T + 1) * (n + 1) ^ 3 + max 1 k * solveRecWork k n T fuel ≤
        (max 1 k + (T + 1) * (n + 1) ^ 3) * solveRecWork k n T fuel := by
      have : (T + 1) * (n + 1) ^ 3 ≤ (T + 1) * (n + 1) ^ 3 * solveRecWork k n T fuel :=
        Nat.le_mul_of_pos_right _ h1
      nlinarith
    have hstep := Nat.mul_le_mul_left ((1 + n * T) ^ k * (T + 1) ^ (max 1 k - 1)) hmul
    rw [← Nat.mul_assoc] at hstep
    have hrb := Nat.mul_le_mul_left
      ((1 + n * T) ^ k * (T + 1) ^ (max 1 k - 1) * (max 1 k + (T + 1) * (n + 1) ^ 3))
      (ih (d + 1))
    exact Nat.add_le_add_left (hstep.trans hrb) 1

/-- Explicit `n ^ O(k · log n)` bound on `solveFixedTWork` for all `n ≥ 4`, `T ≤ 2 * n`,
`m ≥ 1`, `q ≥ 1` (`main.tex:415`). -/
theorem solveFixedTWork_le_pow {m q n T : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hn : 4 ≤ n) (hT : T ≤ 2 * n) :
    solveFixedTWork m q n T ≤ n ^ (16 * paramK m q n * maxDepth m q n) := by
  set k := paramK m q n
  set D := maxDepth m q n
  have hk : 1 ≤ k := paramK_pos hm hq n
  have hD : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have hmaxk : max 1 k = k := max_eq_right hk
  set B := (1 + n * T) ^ k * (T + 1) ^ (k - 1) * (k + (T + 1) * (n + 1) ^ 3)
  have h1 : 1 + n * T ≤ n ^ 3 := by
    calc 1 + n * T ≤ 1 + n * (2 * n) := Nat.add_le_add_left (Nat.mul_le_mul_left n hT) 1
      _ ≤ n * n + 2 * (n * n) := by nlinarith
      _ = 3 * (n * n) := by ring
      _ ≤ n * (n * n) := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ 3 := by ring
  have h2 : T + 1 ≤ n ^ 2 := by nlinarith
  have hk_pow : k ≤ n ^ k := by
    calc k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ n ^ k := Nat.pow_le_pow_left (by omega) k
  have hloc : (T + 1) * (n + 1) ^ 3 ≤ n ^ 7 := by
    have hnp : (n + 1) ^ 3 ≤ 8 * n ^ 3 := by nlinarith
    have h8 : 8 ≤ n ^ 2 := by nlinarith
    calc (T + 1) * (n + 1) ^ 3 ≤ n ^ 2 * (8 * n ^ 3) := Nat.mul_le_mul h2 hnp
      _ = 8 * n ^ 5 := by ring
      _ ≤ n ^ 2 * n ^ 5 := Nat.mul_le_mul_right _ h8
      _ = n ^ 7 := by ring
  have hsum_le : k + (T + 1) * (n + 1) ^ 3 ≤ n ^ (k + 8) := by
    have hle1 : n ^ k ≤ n ^ (k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : n ^ 7 ≤ n ^ (k + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    calc k + (T + 1) * (n + 1) ^ 3 ≤ n ^ k + n ^ 7 := Nat.add_le_add hk_pow hloc
      _ ≤ 2 * n ^ (k + 7) := by omega
      _ ≤ n * n ^ (k + 7) := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (k + 8) := by rw [← pow_succ']
  have hB_le : B ≤ n ^ (14 * k) := by
    have hp1 : (1 + n * T) ^ k ≤ n ^ (3 * k) := by
      calc (1 + n * T) ^ k ≤ (n ^ 3) ^ k := Nat.pow_le_pow_left h1 k
        _ = n ^ (3 * k) := by rw [← pow_mul]
    have hp2 : (T + 1) ^ (k - 1) ≤ n ^ (2 * k) := by
      calc (T + 1) ^ (k - 1) ≤ (T + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left h2 k
        _ = n ^ (2 * k) := by rw [← pow_mul]
    calc B ≤ n ^ (3 * k) * n ^ (2 * k) * n ^ (k + 8) :=
          Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hsum_le
      _ = n ^ (6 * k + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ n ^ (14 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hD_le_n : D + 1 ≤ n := maxDepth_add_one_le_self hn
  have hrec := (solveRecWork_le_recursionBound k n T D 0).trans (Nat.recursionBound_le _ D 0)
  rw [Finset.prod_const, Finset.card_range, hmaxk] at hrec
  have hmaxB : max 1 B ≤ n ^ (14 * k) := max_le (Nat.one_le_pow _ _ (by omega)) hB_le
  have hrec_pow : solveRecWork k n T D ≤ n ^ (1 + 14 * k * D) := by
    calc solveRecWork k n T D
        ≤ (D + 1) * (max 1 B) ^ D := hrec
      _ ≤ n * (n ^ (14 * k)) ^ D := Nat.mul_le_mul hD_le_n (Nat.pow_le_pow_left hmaxB D)
      _ = n ^ (1 + 14 * k * D) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
  have h7_le : 7 ≤ 1 + 14 * k * D := by nlinarith
  have hloc_le : (T + 1) * (n + 1) ^ 3 ≤ n ^ (1 + 14 * k * D) :=
    hloc.trans (Nat.pow_le_pow_right (by omega) h7_le)
  have htot : solveFixedTWork m q n T ≤ n ^ (2 + 14 * k * D) := by
    unfold solveFixedTWork
    calc solveRecWork k n T D + (T + 1) * (n + 1) ^ 3
        ≤ 2 * n ^ (1 + 14 * k * D) := by omega
      _ ≤ n * n ^ (1 + 14 * k * D) := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (2 + 14 * k * D) := by rw [← pow_succ']; congr 1; omega
  have hexp : 2 + 14 * k * D ≤ 16 * k * D := by nlinarith
  exact htot.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- **Lemma 1 (`lemma:runtime`, `main.tex:406-416`)**: For any `m ≥ 1`, `q = 1 / ε ≥ 1`,
`n ≥ 4`, and `T ≤ 2 * n`, the Section 2 algorithm runs in time
`n ^ ((log₂ n) ^ O_{m,ε}(m / ε))` — specifically with explicit exponent
`(Nat.log 2 n) ^ ((m * q) ^ 2 + 2 * (m * q) + 7)` for all `n ≥ 4`. -/
theorem lemma_runtime {m q n T : ℕ} (hm : 0 < m) (hq : 0 < q) (hn : 4 ≤ n) (hT : T ≤ 2 * n) :
    solveFixedTWork m q n T ≤
      n ^ ((Nat.log 2 n) ^ ((m * q) ^ 2 + 2 * (m * q) + 7)) := by
  set M := m * q
  set L := Nat.log 2 n
  have hM : 1 ≤ M := Nat.mul_pos hm hq
  have hL : 2 ≤ L := by
    have : 2 ^ 2 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
  have hD_le : maxDepth m q n ≤ 2 * L := by
    have h1 := maxDepth_le_of_div_le (m := m) (q := q) (n := n)
      (Nat.div_le_self (Nat.log 2 n) (m * q))
    omega
  have hM_le_pow : M ≤ L ^ M := by
    calc M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ L ^ M := Nat.pow_le_pow_left hL M
  have h32 : 32 ≤ L ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ L ^ 5 := Nat.pow_le_pow_left hL 5
  have hexp : 16 * paramK m q n * maxDepth m q n ≤ L ^ (M ^ 2 + 2 * M + 7) := by
    rw [paramK_eq_of_ge_two (by omega), mul_pow]
    calc 16 * (M ^ (M + 1) * L ^ (M + 1)) * maxDepth m q n
        ≤ 16 * (M ^ (M + 1) * L ^ (M + 1)) * (2 * L) := Nat.mul_le_mul_left _ hD_le
      _ = 32 * M ^ (M + 1) * L ^ (M + 2) := by rw [pow_succ]; ring
      _ ≤ L ^ 5 * (L ^ M) ^ (M + 1) * L ^ (M + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h32 (Nat.pow_le_pow_left hM_le_pow _))
      _ = L ^ (5 + M * (M + 1) + (M + 2)) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ = L ^ (M ^ 2 + 2 * M + 7) := by congr 1; ring
  exact (solveFixedTWork_le_pow hm hq hn hT).trans (Nat.pow_le_pow_right (by omega) hexp)

/-- Asymptotic form of **Lemma 1 (`lemma:runtime`, `main.tex:406-416`)**: once
`Nat.log 2 n ≥ m * q` (i.e. `n ≥ 2 ^ (m * q)` and `n ≥ 4`), the runtime bound has an
absolute linear-in-`m/ε` exponent `n ^ ((Nat.log 2 n) ^ (10 * (m * q)))`. -/
theorem lemma_runtime_asymp {m q n T : ℕ} (hm : 0 < m) (hq : 0 < q) (hn : 4 ≤ n)
    (hT : T ≤ 2 * n) (hLge : m * q ≤ Nat.log 2 n) :
    solveFixedTWork m q n T ≤ n ^ ((Nat.log 2 n) ^ (10 * (m * q))) := by
  set M := m * q
  set L := Nat.log 2 n
  have hM : 1 ≤ M := Nat.mul_pos hm hq
  have hL : 2 ≤ L := by
    have : 2 ^ 2 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr this
  have hD_le : maxDepth m q n ≤ 2 * L := by
    have h1 := maxDepth_le_of_div_le (m := m) (q := q) (n := n)
      (Nat.div_le_self (Nat.log 2 n) (m * q))
    omega
  have h32 : 32 ≤ L ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ L ^ 5 := Nat.pow_le_pow_left hL 5
  have hexp : 16 * paramK m q n * maxDepth m q n ≤ L ^ (10 * M) := by
    rw [paramK_eq_of_ge_two (by omega), mul_pow]
    calc 16 * (M ^ (M + 1) * L ^ (M + 1)) * maxDepth m q n
        ≤ 16 * (M ^ (M + 1) * L ^ (M + 1)) * (2 * L) := Nat.mul_le_mul_left _ hD_le
      _ = 32 * M ^ (M + 1) * L ^ (M + 2) := by rw [pow_succ]; ring
      _ ≤ L ^ 5 * L ^ (M + 1) * L ^ (M + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h32 (Nat.pow_le_pow_left hLge _))
      _ = L ^ (2 * M + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ L ^ (10 * M) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (solveFixedTWork_le_pow hm hq hn hT).trans (Nat.pow_le_pow_right (by omega) hexp)

end Papers.arxiv_2501_09091
