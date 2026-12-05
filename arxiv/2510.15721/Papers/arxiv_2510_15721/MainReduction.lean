module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15721.Section5Stages
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Main Worst-Case to Average-Case Reduction (Theorems 5.7 and 1.1)

This module completes the formalization of Aggarwal and Kwan (`arXiv:2510.15721`), establishing:

* `exactMvMCircuit`: exact quantum query circuit computing `M *ᵥ v` in `n^2` matrix queries
  (used in the small-dimension base case `n < k`).
* `blockLocalMap` and `embedBlockVec`: zero-padded `d × d` block extraction and embedding for
  general `n ≥ k` (without requiring `k ∣ n`).
* **Theorem 5.7** (`main_theorem`): for every `δ > 0`, there is a constant `C > 0` (depending
  only on `δ`) such that for every `n ≥ 1`, every finite commutative ring `F`, every
  `α ∈ (0, 1]`, and every average-case quantum MvM algorithm `A` with `avgSuccessProb A ≥ α`,
  there exists a worst-case quantum MvM algorithm `ALG'` succeeding on every `(M, v)` with
  probability at least `1 - δ` while making at most
  `C * (A.matrixQueries + n^(3/2)) * α⁻² * log(22 / α)^2 * log(log(22 / α))` matrix queries.
* **Theorem 1.1** (`main_theorem_informal`): specialization of `main_theorem` to prime fields
  `F = ZMod p` (`[Fact p.Prime]`).
* **Non-vacuity & Source-Note Witnesses**:
  - `main_theorem_nonvacuous`: concrete intended-domain witness over `ZMod 2` with `n = 2`,
    `α = 1 / 2`, `δ = 1 / 10`.
  - `thm56_algCalls_superlinear`: compiling witness showing the proof's `O(k² log k) * α⁻²`
    call count to `ALG` grows strictly faster than `O(α⁻²)` as `α → 0⁺`.
  - `sampler_param_order_witness`: compiling witness that Lemma 5.4's parameters
    `(δ, c) = (1 / 100, 1 / 2)` satisfy `δ < c`.
-/

namespace Papers.arxiv_2510_15721

open scoped BigOperators
open Finset Matrix CtrlCircuit

/-! ### Part 1: Exact Small-Dimension Circuit (`exactMvMCircuit`) -/

section ExactMvM

variable {n : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- Operation schedule for `exactMvMCircuit`: `n * n` matrix queries and `n` vector queries. -/
public abbrev exactMvMOps (n : ℕ) : List MvMOracleOp :=
  List.replicate (n * n) MvMOracleOp.matFwd ++ List.replicate n MvMOracleOp.vecFwd

public theorem exactMvMOps_countP_isMatrix (n : ℕ) :
    (exactMvMOps n).countP MvMOracleOp.isMatrix = n * n := by
  rw [exactMvMOps, List.countP_append, List.countP_replicate, List.countP_replicate]
  simp

/-- Workspace for `exactMvMCircuit`. -/
public abbrev ExactMvMWork (n : ℕ) (F : Type) : Type :=
  SeqWork n n F (Matrix (Fin n) (Fin n) F) Unit ((Fin n → F) × Unit)

/-- Exact quantum MvM circuit that reads all `n * n` entries of `M` and `n` entries of `v` and
computes `M *ᵥ v` with probability `1`. -/
public noncomputable def exactMvMCircuit (hn : 0 < n) :
    CtrlCircuit n n F (Fin n → F) (ExactMvMWork n F) (exactMvMOps n) :=
  let b₂₀ : CtrlBasis n n F (Fin n → F) ((Fin n → F) × Unit) :=
    ⟨⟨false, ⟨⟨0, hn⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ => 0, ⟨fun _ => 0, ()⟩⟩
  CtrlCircuit.seq b₂₀
    (CtrlCircuit.readMatrixCircuit (F := F) hn hn)
    (fun M' =>
      (CtrlCircuit.readVectorCircuit (F := F) hn hn).mapOut (fun _ => 0) (fun v' => M' *ᵥ v'))

/-- `exactMvMCircuit` computes `M *ᵥ v` with probability `1` for every `(M, v)`. -/
public theorem exactMvMCircuit_outputProb (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    (exactMvMCircuit (F := F) hn).outputProb M v (M *ᵥ v) = 1 := by
  unfold exactMvMCircuit
  dsimp only
  rw [CtrlCircuit.seq_outputProb]
  rw [Finset.sum_eq_single M]
  · rw [CtrlCircuit.readMatrixCircuit_outputProb]
    simp only [↓reduceIte, one_mul]
    rw [CtrlCircuit.mapOut_outputProb, Finset.sum_eq_single v]
    · rw [CtrlCircuit.readVectorCircuit_outputProb]
      simp only [↓reduceIte]
    · intro y _ hy
      rw [CtrlCircuit.readVectorCircuit_outputProb]
      simp [hy]
    · intro hv; exact absurd (mem_univ v) hv
  · intro M' _ hM'
    rw [CtrlCircuit.readMatrixCircuit_outputProb]
    simp [hM']
  · intro hM; exact absurd (mem_univ M) hM

end ExactMvM

/-! ### Part 2: Zero-Padded `d × d` Block Decomposition -/

section BlockDecomp

variable {n d m_blocks : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- Local oracle map extracting the `(a, b)`-th `d × d` sub-matrix `M^{(a,b)}` and `b`-th
`d`-entry sub-vector `v^{(b)}` from `(M, v) ∈ F^{n × n} × F^n`, zero-padding entries `≥ n`. -/
@[expose] public def blockLocalMap (a b : Fin m_blocks) : LocalOracleMap d d n n F where
  matEntry r c :=
    if hr : a.val * d + r.val < n then
      if hc : b.val * d + c.val < n then
        some (⟨a.val * d + r.val, hr⟩, ⟨b.val * d + c.val, hc⟩)
      else none
    else none
  matShift _ _ := 0
  vecEntry c :=
    if hc : b.val * d + c.val < n then some ⟨b.val * d + c.val, hc⟩ else none
  vecShift _ := 0

/-- Embed a `d`-entry block vector `w` into row block `a` of `F^n`, placing `0` outside rows
`[a * d, (a + 1) * d)`. -/
@[expose] public def embedBlockVec (a : Fin m_blocks) (w : Fin d → F) : Fin n → F :=
  fun row =>
    if h : a.val * d ≤ row.val ∧ row.val < (a.val + 1) * d then
      w ⟨row.val - a.val * d, by rw [Nat.add_mul, one_mul] at h; omega⟩
    else 0

omit [Fintype F] [DecidableEq F] in
/-- Summing the embedded `d × d` block matrix-vector products over all `(a, b) ∈ Fin m_blocks ×
Fin m_blocks` recovers `M *ᵥ v` whenever `0 < d` and `n ≤ m_blocks * d`. -/
public theorem sum_embedBlockVec_mulVec (hd : 0 < d) (hm_pos : 0 < m_blocks)
    (hnd : n ≤ m_blocks * d) (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    (∑ p : Fin (m_blocks * m_blocks),
      let a : Fin m_blocks :=
        ⟨p.val / m_blocks, Nat.div_lt_of_lt_mul p.isLt⟩
      let b : Fin m_blocks := ⟨p.val % m_blocks, Nat.mod_lt p.val hm_pos⟩
      embedBlockVec (n := n) a
        ((blockLocalMap (n := n) (d := d) a b).applyMat M *ᵥ
          (blockLocalMap (n := n) (d := d) a b).applyVec v)) = M *ᵥ v := by
  let e : (Fin m_blocks × Fin m_blocks) ≃ Fin (m_blocks * m_blocks) :=
    { toFun := fun ⟨a, b⟩ => ⟨a.val * m_blocks + b.val, by
        have ha : a.val + 1 ≤ m_blocks := a.isLt
        have : (a.val + 1) * m_blocks ≤ m_blocks * m_blocks := Nat.mul_le_mul_right m_blocks ha
        nlinarith [b.isLt]⟩
      invFun := fun p => ⟨⟨p.val / m_blocks, Nat.div_lt_of_lt_mul p.isLt⟩,
        ⟨p.val % m_blocks, Nat.mod_lt p.val hm_pos⟩⟩
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · dsimp
          rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt b.isLt, add_zero]
        · dsimp
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun p => by
        refine Fin.ext ?_
        dsimp
        rw [Nat.mul_comm]
        exact Nat.div_add_mod p.val m_blocks }
  ext row
  rw [Finset.sum_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ (a b : Fin m_blocks),
      (let a' : Fin m_blocks := ⟨(e (a, b)).val / m_blocks, Nat.div_lt_of_lt_mul (e (a, b)).isLt⟩
       let b' : Fin m_blocks := ⟨(e (a, b)).val % m_blocks, Nat.mod_lt (e (a, b)).val hm_pos⟩
       embedBlockVec (n := n) a'
         ((blockLocalMap (n := n) (d := d) a' b').applyMat M *ᵥ
           (blockLocalMap (n := n) (d := d) a' b').applyVec v)) row =
      embedBlockVec (n := n) a
        ((blockLocalMap (n := n) (d := d) a b).applyMat M *ᵥ
          (blockLocalMap (n := n) (d := d) a b).applyVec v) row := fun a b => by
    have hinv : e.symm (e (a, b)) = (a, b) := e.left_inv (a, b)
    have ha : (⟨(e (a, b)).val / m_blocks, Nat.div_lt_of_lt_mul (e (a, b)).isLt⟩ :
        Fin m_blocks) = a := congrArg Prod.fst hinv
    have hb : (⟨(e (a, b)).val % m_blocks, Nat.mod_lt (e (a, b)).val hm_pos⟩ :
        Fin m_blocks) = b := congrArg Prod.snd hinv
    dsimp only
    rw [ha, hb]
  simp_rw [hterm]
  let a₀ : Fin m_blocks :=
    ⟨row.val / d,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_of_lt_of_le row.isLt hnd) (Nat.mul_comm _ _))⟩
  have ha₀_in : a₀.val * d ≤ row.val ∧ row.val < (a₀.val + 1) * d := by
    have hdm := Nat.div_add_mod row.val d
    rw [Nat.mul_comm] at hdm
    have hmlt := Nat.mod_lt row.val hd
    dsimp only [a₀]
    constructor
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  rw [Finset.sum_eq_single a₀]
  · have hr_eq : a₀.val * d + (row.val - a₀.val * d) = row.val := by omega
    have hinner : ∀ b : Fin m_blocks,
        embedBlockVec (n := n) a₀
          ((blockLocalMap (n := n) (d := d) a₀ b).applyMat M *ᵥ
            (blockLocalMap (n := n) (d := d) a₀ b).applyVec v) row =
        ∑ c : Fin d, if hc : b.val * d + c.val < n then
          M row ⟨b.val * d + c.val, hc⟩ * v ⟨b.val * d + c.val, hc⟩ else 0 := by
      intro b
      simp only [embedBlockVec, ha₀_in, Matrix.mulVec, dotProduct,
        LocalOracleMap.applyMat, LocalOracleMap.applyVec, blockLocalMap]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hrow_lt : a₀.val * d + (row.val - a₀.val * d) < n := by rw [hr_eq]; exact row.isLt
      have hrow_fin : (⟨a₀.val * d + (row.val - a₀.val * d), hrow_lt⟩ : Fin n) = row :=
        Fin.ext hr_eq
      by_cases hc : b.val * d + c.val < n
      · simp only [hrow_lt, hc, ↓reduceDIte, add_zero, hrow_fin]
      · simp only [hrow_lt, hc, ↓reduceDIte, mul_zero]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type', Matrix.mulVec, dotProduct]
    let S : Finset (Fin m_blocks × Fin d) :=
      univ.filter fun bc : Fin m_blocks × Fin d => bc.1.val * d + bc.2.val < n
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun bc _ hbc => by
      have hnot : ¬ (bc.1.val * d + bc.2.val < n) := by simpa [S] using hbc
      simp [hnot])]
    refine Finset.sum_bij (fun bc hbc => ⟨bc.1.val * d + bc.2.val, (mem_filter.mp hbc).2⟩)
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro ⟨b₁, c₁⟩ _ ⟨b₂, c₂⟩ _ heq
      have hval : b₁.val * d + c₁.val = b₂.val * d + c₂.val := congrArg Fin.val heq
      have hb : b₁.val = b₂.val := by
        have h1 : (b₁.val * d + c₁.val) / d = b₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt c₁.isLt, add_zero]
        have h2 : (b₂.val * d + c₂.val) / d = b₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt c₂.isLt, add_zero]
        rw [hval] at h1
        omega
      have hc : c₁.val = c₂.val := by
        have h1 : (b₁.val * d + c₁.val) % d = c₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.isLt]
        have h2 : (b₂.val * d + c₂.val) % d = c₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.isLt]
        rw [hval] at h1
        omega
      exact Prod.ext (Fin.ext hb) (Fin.ext hc)
    · intro col _
      have hb_lt : col.val / d < m_blocks :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (lt_of_lt_of_le col.isLt hnd) (Nat.mul_comm _ _))
      have hdm : col.val / d * d + col.val % d = col.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod col.val d
      refine ⟨(⟨col.val / d, hb_lt⟩, ⟨col.val % d, Nat.mod_lt col.val hd⟩), ?_, Fin.ext hdm⟩
      simp only [S, mem_filter, mem_univ, true_and]
      rw [hdm]; exact col.isLt
    · intro bc hbc
      have hc : bc.1.val * d + bc.2.val < n := (mem_filter.mp hbc).2
      simp only [hc, ↓reduceDIte]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    have hnot : ¬ (a.val * d ≤ row.val ∧ row.val < (a.val + 1) * d) := by
      intro hin
      apply ha
      have h2 : row.val - a.val * d < d := by
        have hmul : (a.val + 1) * d = a.val * d + d := by rw [Nat.add_mul, one_mul]
        omega
      have h1 : row.val = d * a.val + (row.val - a.val * d) := by
        rw [Nat.mul_comm d a.val]; omega
      have hdiv : row.val / d = a.val := by
        conv_lhs => rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt h2, add_zero]
      exact Fin.ext hdiv.symm
    simp only [embedBlockVec, hnot, ↓reduceDIte]
  · intro ha₀; exact absurd (mem_univ a₀) ha₀

end BlockDecomp

/-! ### Part 3: Analytic Parameter Bounds for Theorem 5.7 -/

section AnalyticBounds

/-- For every `α ∈ (0, 1]`, `3 < Real.log (22 / α)`. -/
private theorem three_lt_log_22_div {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (3 : ℝ) < Real.log (22 / α) := by
  have he3 : Real.exp 3 < 22 := by
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
    have hnum : (2.72 : ℝ) ^ 3 < 22 := by norm_num
    have h3 : (Real.exp 1) ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h22 : (22 : ℝ) ≤ 22 / α := by
    rw [le_div_iff₀ hα]; linarith
  have hlt : Real.exp 3 < 22 / α := lt_of_lt_of_le he3 h22
  have hlog := Real.log_lt_log (Real.exp_pos 3) hlt
  rwa [Real.log_exp] at hlog

/-- For every `α ∈ (0, 1]`, `1 < Real.log (Real.log (22 / α))`. -/
private theorem one_lt_log_log_22_div {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    (1 : ℝ) < Real.log (Real.log (22 / α)) := by
  have h3 : (3 : ℝ) < Real.log (22 / α) := three_lt_log_22_div hα hα1
  have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) (he1.trans h3)
  rwa [Real.log_exp] at hlog

/-- For `n ≥ 1`, `(n : ℝ) * (Real.sqrt d + 1) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ)` whenever `d ≤ n`. -/
private theorem mul_sqrt_add_one_le_two_rpow {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) :
    (n : ℝ) * (Real.sqrt d + 1) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_le : Real.sqrt d ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hdn)
  have hone_le_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hrpow : (n : ℝ) * Real.sqrt n = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < n)]
    norm_num
  have hmul : (n : ℝ) * (Real.sqrt d + 1) ≤ (n : ℝ) * (2 * Real.sqrt n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end AnalyticBounds

/-! ### Part 4: Main Theorems (Theorem 5.7 and Theorem 1.1) -/

section MainTheorems

/-- **Theorem 5.7 (`main_theorem`)**: Quantum worst-case to average-case reduction for
Matrix-Vector Multiplication over any finite commutative ring `F`.

For every constant `δ > 0`, there is a constant `C > 0` (depending only on `δ`) such that for
every `n ≥ 1`, every finite commutative ring `F`, every `α ∈ (0, 1]`, and every average-case
quantum query algorithm `A` satisfying `avgSuccessProb A ≥ α`, there exists a worst-case quantum
query algorithm `ALG'` making at most
`C * (A.matrixQueries + n^(3/2)) * α⁻² * log(22 / α)^2 * log(log(22 / α))` matrix queries
(`U_M` and `U_M†`) and satisfying `successProb ALG' M v ≥ 1 - δ` for every `M ∈ F^{n × n}` and
every `v ∈ F^n`. -/
public theorem main_theorem {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} (_hn : 0 < n) {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
        (A : QuantumMvMAlg n n F) {α : ℝ} (_hα : 0 < α) (_hα1 : α ≤ 1),
        α ≤ avgSuccessProb A →
        ∃ (ALG' : QuantumMvMAlg n n F),
          (ALG'.matrixQueries : ℝ) ≤
            C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * α⁻¹ ^ 2 *
              (Real.log (22 / α)) ^ 2 * Real.log (Real.log (22 / α)) ∧
          ∀ (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F),
            1 - δ ≤ successProb ALG' M v := by
  -- Define a positive constant `C` depending only on `δ`.
  let B_δ : ℝ := 20 * (max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) + 2) + 2
  let C : ℝ := 2 * (4 * (3202 : ℝ) ^ 2) * B_δ * (12008 * 128128)
  have hB_pos : 0 < B_δ := by dsimp only [B_δ]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro n hn F _ _ _ A α hα hα1 havg
  have hL_gt3 : (3 : ℝ) < Real.log (22 / α) := three_lt_log_22_div hα hα1
  have hLL_gt1 : (1 : ℝ) < Real.log (Real.log (22 / α)) := one_lt_log_log_22_div hα hα1
  have hinv_ge1 : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα1
  have hL_pos : 0 < Real.log (22 / α) := by linarith
  have hLL_pos : 0 < Real.log (Real.log (22 / α)) := by linarith
  let k : ℕ := Nat.ceil (3200 * Real.log (4 / α)) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α := by
    have hge : 3200 * Real.log (4 / α) ≤ (k : ℝ) := by
      have h1 : 3200 * Real.log (4 / α) ≤ (Nat.ceil (3200 * Real.log (4 / α)) : ℝ) := Nat.le_ceil _
      have h2 : (k : ℝ) = (Nat.ceil (3200 * Real.log (4 / α)) : ℝ) + 1 := by push_cast [k]; rfl
      linarith
    have hexp : Real.exp (-(k : ℝ) / 3200) ≤ Real.exp (-Real.log (4 / α)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-Real.log (4 / α)) = α / 4 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rw [hval] at hexp
    linarith
  have hk_le : (k : ℝ) ≤ 3202 * Real.log (22 / α) := by
    have hlog4 : Real.log (4 / α) ≤ Real.log (22 / α) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hα.le)
    have hceil : (Nat.ceil (3200 * Real.log (4 / α)) : ℝ) < 3200 * Real.log (4 / α) + 1 :=
      Nat.ceil_lt_add_one (by
        have h4 : (1 : ℝ) ≤ 4 / α := by rw [le_div_iff₀ hα]; linarith
        exact mul_nonneg (by norm_num) (Real.log_nonneg h4))
    have hk_eq : (k : ℝ) = (Nat.ceil (3200 * Real.log (4 / α)) : ℝ) + 1 := by push_cast [k]; rfl
    linarith
  by_cases hkn : k ≤ n
  · -- Main regime `k ≤ n`: cover `[n] × [n]` with `N = m_blocks^2 ≤ 4 k^2` padded `d × d` blocks.
    let d : ℕ := n / k
    have hd : 0 < d := Nat.div_pos hkn hk_pos
    have hkd : k * d ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n k
    have hd_le_n : d ≤ n := (Nat.le_mul_of_pos_left d hk_pos).trans hkd
    let m_blocks : ℕ := (n + d - 1) / d
    have hm_pos : 0 < m_blocks := by
      apply Nat.div_pos _ hd
      omega
    have hnd : n ≤ m_blocks * d := by
      have hdm := Nat.div_add_mod (n + d - 1) d
      have hmlt := Nat.mod_lt (n + d - 1) hd
      have hmul : m_blocks * d = d * ((n + d - 1) / d) := by rw [Nat.mul_comm]
      omega
    have hm_le_2k : m_blocks ≤ 2 * k := by
      have hlt_kd : n < k * (d + 1) := by
        have hdm := Nat.div_add_mod n k
        have hmlt := Nat.mod_lt n hk_pos
        dsimp only [d]
        nlinarith
      have hle_2kd : n + d - 1 < (2 * k + 1) * d := by
        have hk_le_kd : k ≤ k * d := Nat.le_mul_of_pos_right k hd
        have h1 : k * (d + 1) = k * d + k := by ring
        have h2 : (2 * k + 1) * d = k * d + k * d + d := by ring
        omega
      have hdiv_lt : (n + d - 1) / d < 2 * k + 1 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hle_2kd (Nat.mul_comm _ _))
      omega
    let N : ℕ := m_blocks * m_blocks
    have hN_pos : 0 < N := Nat.mul_pos hm_pos hm_pos
    have hN_le : (N : ℝ) ≤ 4 * (3202 : ℝ) ^ 2 * (Real.log (22 / α)) ^ 2 := by
      have h1 : (N : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
        have hNat : N ≤ (2 * k) ^ 2 := by
          dsimp only [N]
          rw [sq]
          exact Nat.mul_le_mul hm_le_2k hm_le_2k
        exact_mod_cast hNat
      have h2 : (2 * (k : ℝ)) ^ 2 ≤ (2 * (3202 * Real.log (22 / α))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    let R₁ : ℕ := Nat.ceil (36 / α) + 1
    let R₃ : ℕ := Nat.ceil (75 / (2 * α)) + 1
    let η : ℝ := δ / (N : ℝ)
    have hη_pos : 0 < η := div_pos hδ (Nat.cast_pos.mpr hN_pos)
    let T : ℕ := max 1 (Nat.ceil (20 * Real.log (1 / η)) + 1)
    have hT_le : (T : ℝ) ≤ B_δ * Real.log (Real.log (22 / α)) := by
      have hlog_inv_η : Real.log (1 / η) ≤
          (max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) + 2) * Real.log (Real.log (22 / α)) := by
        have h1 : 1 / η ≤ (4 * (3202 : ℝ) ^ 2 / δ) * (Real.log (22 / α)) ^ 2 := by
          have hinv : 1 / η = (N : ℝ) / δ := by simp [η]
          rw [hinv]
          have hdiv := div_le_div_of_nonneg_right hN_le hδ.le
          have hring : (4 * (3202 : ℝ) ^ 2 * (Real.log (22 / α)) ^ 2) / δ =
              (4 * (3202 : ℝ) ^ 2 / δ) * (Real.log (22 / α)) ^ 2 := by ring
          linarith
        have hlog1 : Real.log (1 / η) ≤
            Real.log ((4 * (3202 : ℝ) ^ 2 / δ) * (Real.log (22 / α)) ^ 2) :=
          Real.log_le_log (by positivity) h1
        have hlog2 : Real.log ((4 * (3202 : ℝ) ^ 2 / δ) * (Real.log (22 / α)) ^ 2) =
            Real.log (4 * (3202 : ℝ) ^ 2 / δ) + 2 * Real.log (Real.log (22 / α)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
        rw [hlog2] at hlog1
        have hmax : Real.log (4 * (3202 : ℝ) ^ 2 / δ) ≤
            max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) := le_max_right _ _
        have hmax_nn : 0 ≤ max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) := le_max_left _ _
        nlinarith
      have hceil_le : ((Nat.ceil (20 * Real.log (1 / η)) + 1 : ℕ) : ℝ) ≤
          B_δ * Real.log (Real.log (22 / α)) := by
        by_cases hneg : 20 * Real.log (1 / η) ≤ 0
        · have h0 : Nat.ceil (20 * Real.log (1 / η)) = 0 := Nat.ceil_eq_zero.mpr hneg
          rw [h0]
          push_cast
          have hB1 : (2 : ℝ) ≤ B_δ := by
            dsimp only [B_δ]
            have : 0 ≤ max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) := le_max_left _ _
            linarith
          nlinarith
        · push Not at hneg
          have hlt : (Nat.ceil (20 * Real.log (1 / η)) : ℝ) < 20 * Real.log (1 / η) + 1 :=
            Nat.ceil_lt_add_one hneg.le
          push_cast
          dsimp only [B_δ]
          nlinarith
      have h1_le : (1 : ℝ) ≤ B_δ * Real.log (Real.log (22 / α)) := by
        have hB1 : (2 : ℝ) ≤ B_δ := by
          dsimp only [B_δ]
          have : 0 ≤ max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) := le_max_left _ _
          linarith
        nlinarith
      dsimp only [T]
      rcases max_cases 1 (Nat.ceil (20 * Real.log (1 / η)) + 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; simpa using h1_le
      · rw [hmax]; exact hceil_le
    -- Construct the concrete `n × n` worst-case circuit from `alg4Circuit`.
    have : Nonempty A.W := A.nonempty_W
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Alg4Work n d k F A.W R₁ R₃) := nonempty_alg4Work hd hk_pos hn R₁ R₃
    let C₄ := alg4Circuit hd hk_pos hkd A R₁ R₃
    let blockRow : Fin N → Fin m_blocks := fun p =>
      ⟨p.val / m_blocks, Nat.div_lt_of_lt_mul p.isLt⟩
    let blockCol : Fin N → Fin m_blocks := fun p =>
      ⟨p.val % m_blocks, Nat.mod_lt p.val hm_pos⟩
    let Wblock := (Fin d → F) × LiftWork d d F (Alg4Work n d k F A.W R₁ R₃)
    have : Nonempty Wblock := inferInstance
    let w₀ : Wblock := Classical.arbitrary _
    let Cblock : Fin N → CtrlCircuit n n F (Fin n → F) Wblock (alg4Ops d n A.ops R₁ R₃) :=
      fun p =>
        (C₄.liftLocal hn hn (blockLocalMap (n := n) (d := d) (blockRow p) (blockCol p))).mapOut
          (fun _ => 0) (embedBlockVec (n := n) (blockRow p))
    let Wmaj := (Fin T → (Fin n → F)) × RepeatDrawWork n n F (Fin n → F) Wblock T
    have : Nonempty (RepeatDrawWork n n F (Fin n → F) Wblock T) := nonempty_repeatDrawWork T
    let w₀' : Wmaj := Classical.arbitrary _
    let Cmaj : Fin N → CtrlCircuit n n F (Fin n → F) Wmaj
        (repeatDrawOps (alg4Ops d n A.ops R₁ R₃) T) :=
      fun p => majorityVoteCircuit hn hn (fun _ => 0) w₀ (Cblock p) T
    let _ : DecidableEq (SeqSumWork n n F (Fin n → F) Wmaj N) := Classical.decEq _
    let Cfull := seqSumCircuit hn hn w₀' N Cmaj
    refine ⟨Cfull.toRaw, ?_, ?_⟩
    · -- Matrix query bound.
      have hmq : (Cfull.toRaw.matrixQueries : ℝ) =
          2 * (N : ℝ) * (T : ℝ) *
            (2 * ((twoPhaseVerifyOps d d (alg2Ops d n A.ops R₁) R₃).countP
              MvMOracleOp.isMatrix : ℝ)) := by
        rw [CtrlCircuit.toRaw_matrixQueries, seqListOps_countP_isMatrix,
          repeatDrawOps_countP_isMatrix, alg4Ops_countP_isMatrix]
        push_cast; ring
      rw [hmq]
      have halg3 := alg3Ops_countP_isMatrix_le hd hk_pos hkd A.ops hα hα1
      rw [← A.matrixQueries_eq] at halg3
      have hsqrt := mul_sqrt_add_one_le_two_rpow hn hd_le_n
      have hbase : (A.matrixQueries : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1) ≤
          128128 * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) := by
        have hA_nn : (0 : ℝ) ≤ (A.matrixQueries : ℝ) := Nat.cast_nonneg _
        linarith
      have hinner_bound :
          2 * ((twoPhaseVerifyOps d d (alg2Ops d n A.ops R₁) R₃).countP
            MvMOracleOp.isMatrix : ℝ) ≤
          (12008 * 128128) * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * α⁻¹ ^ 2 := by
        have h1 : 2 * ((twoPhaseVerifyOps d d (alg2Ops d n A.ops R₁) R₃).countP
              MvMOracleOp.isMatrix : ℝ) ≤
            6004 * α⁻¹ ^ 2 * ((A.matrixQueries : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) := by
          linarith
        have h2 : 6004 * α⁻¹ ^ 2 * ((A.matrixQueries : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) ≤
            6004 * α⁻¹ ^ 2 * (128128 * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
        have h3 : 6004 * α⁻¹ ^ 2 * (128128 * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ))) ≤
            (12008 * 128128) * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * α⁻¹ ^ 2 := by
          have hnn : 0 ≤ ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * α⁻¹ ^ 2 := by positivity
          linarith
        exact h1.trans (h2.trans h3)
      have hNT : 2 * (N : ℝ) * (T : ℝ) ≤
          2 * (4 * (3202 : ℝ) ^ 2) * B_δ * (Real.log (22 / α)) ^ 2 *
            Real.log (Real.log (22 / α)) := by
        have hprod := mul_le_mul hN_le hT_le (Nat.cast_nonneg T) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hfin := mul_le_mul hNT hinner_bound (by positivity) (by positivity)
      dsimp only [C]
      linarith
    · -- Worst-case correctness: `successProb Cfull.toRaw M v ≥ 1 - δ`.
      intro M v
      rw [successProb_eq, CtrlCircuit.toRaw_outputProb]
      let target : Fin N → (Fin n → F) := fun p =>
        embedBlockVec (n := n) (blockRow p)
          ((blockLocalMap (n := n) (d := d) (blockRow p) (blockCol p)).applyMat M *ᵥ
            (blockLocalMap (n := n) (d := d) (blockRow p) (blockCol p)).applyVec v)
      have hsum_target : ∑ p : Fin N, target p = M *ᵥ v :=
        sum_embedBlockVec_mulVec hd hm_pos hnd M v
      have hmaj : ∀ p : Fin N, 1 - η ≤ (Cmaj p).outputProb M v (target p) := by
        intro p
        have hblock : (24 / 25 : ℝ) ≤ (Cblock p).outputProb M v (target p) := by
          dsimp only [Cblock, target]
          rw [CtrlCircuit.mapOut_outputProb]
          let φ := blockLocalMap (n := n) (d := d) (F := F) (blockRow p) (blockCol p)
          let Msub := φ.applyMat M
          let vsub := φ.applyVec v
          have hsingle :
              (if embedBlockVec (n := n) (blockRow p) (Msub *ᵥ vsub) =
                    embedBlockVec (n := n) (blockRow p) (Msub *ᵥ vsub) then
                (C₄.liftLocal hn hn φ).outputProb M v (Msub *ᵥ vsub)
              else 0) ≤
              ∑ y : Fin d → F,
                if embedBlockVec (n := n) (blockRow p) y =
                    embedBlockVec (n := n) (blockRow p) (Msub *ᵥ vsub) then
                  (C₄.liftLocal hn hn φ).outputProb M v y
                else 0 :=
            Finset.single_le_sum
              (f := fun y : Fin d → F =>
                if embedBlockVec (n := n) (blockRow p) y =
                    embedBlockVec (n := n) (blockRow p) (Msub *ᵥ vsub) then
                  (C₄.liftLocal hn hn φ).outputProb M v y
                else 0)
              (fun y _ => by
                split_ifs
                · exact CtrlCircuit.outputProb_nonneg _ M v y
                · exact le_rfl)
              (mem_univ (Msub *ᵥ vsub))
          refine le_trans ?_ hsingle
          simp only [↓reduceIte]
          rw [CtrlCircuit.liftLocal_outputProb]
          have h4 := alg4Circuit_success hd hk_pos hkd A hα havg hcond Msub vsub
          linarith
        exact majorityVoteCircuit_success hn hn (fun _ => 0) w₀ (Cblock p) M v
          (target p) hblock hη_pos
      have hseq := seqSumCircuit_success hn hn w₀' M v hη_pos.le N Cmaj target hmaj
      rw [hsum_target] at hseq
      have hNη : (N : ℝ) * η = δ := by
        dsimp only [η]
        exact mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hN_pos.ne')
      rwa [hNη] at hseq
  · -- Small-dimension base case `n < k`: run `exactMvMCircuit` directly.
    push Not at hkn
    let _ : DecidableEq (ExactMvMWork n F) := Classical.decEq _
    let Cex := exactMvMCircuit (F := F) hn
    refine ⟨Cex.toRaw, ?_, ?_⟩
    · have hmq : (Cex.toRaw.matrixQueries : ℝ) = 2 * ((n : ℝ) * (n : ℝ)) := by
        rw [CtrlCircuit.toRaw_matrixQueries, exactMvMOps_countP_isMatrix]
        push_cast; ring
      rw [hmq]
      have hn_lt_k : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn.le
      have hsqrt_le_n : Real.sqrt n ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hsq : (Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
        nlinarith [Real.sqrt_nonneg n]
      have hn2 : (n : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ) := by
        have hpow : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < n)]
          norm_num
          rw [sq]
        rw [hpow]
        exact mul_le_mul_of_nonneg_left (hsqrt_le_n.trans hn_lt_k) (by positivity)
      have h2n2 : 2 * ((n : ℝ) * (n : ℝ)) ≤
          2 * 3202 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (22 / α) := by
        have h1 : 2 * ((n : ℝ) * (n : ℝ)) ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ)) := by linarith
        have h2 : 2 * ((n : ℝ) ^ (3 / 2 : ℝ) * (k : ℝ)) ≤
            2 * ((n : ℝ) ^ (3 / 2 : ℝ) * (3202 * Real.log (22 / α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_le (by positivity)) (by norm_num)
        linarith
      have hfactor : (1 : ℝ) ≤ α⁻¹ ^ 2 * Real.log (22 / α) * Real.log (Real.log (22 / α)) := by
        have h1 : (1 : ℝ) ≤ α⁻¹ ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ Real.log (22 / α) := by linarith
        have h12 : (1 : ℝ) ≤ α⁻¹ ^ 2 * Real.log (22 / α) := by nlinarith
        nlinarith
      have hC_ge : (2 * 3202 : ℝ) ≤ C := by
        dsimp only [C, B_δ]
        have : 0 ≤ max 0 (Real.log (4 * (3202 : ℝ) ^ 2 / δ)) := le_max_left _ _
        nlinarith
      have hterm_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) A.matrixQueries]
      have hstep : 2 * 3202 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (22 / α) ≤
          C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * Real.log (22 / α) := by
        have h1 : 2 * 3202 * (n : ℝ) ^ (3 / 2 : ℝ) ≤
            C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul hC_ge hterm_le (by positivity) hC_pos.le
        exact mul_le_mul_of_nonneg_right h1 hL_pos.le
      have hstep2 : C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * Real.log (22 / α) ≤
          C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * α⁻¹ ^ 2 *
            (Real.log (22 / α)) ^ 2 * Real.log (Real.log (22 / α)) := by
        have hnn : 0 ≤ C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * Real.log (22 / α) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hfactor hnn
        linarith
      exact h2n2.trans (hstep.trans hstep2)
    · intro M v
      rw [successProb_eq, CtrlCircuit.toRaw_outputProb, exactMvMCircuit_outputProb]
      linarith

/-- **Theorem 1.1 (`main_theorem_informal`)**: specialization of `main_theorem` to a prime field
`F = ZMod p` (`[Fact p.Prime]`), matching Theorem 1.1 of `arXiv:2510.15721`. -/
public theorem main_theorem_informal {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} [Fact p.Prime] {n : ℕ} (_hn : 0 < n)
        (A : QuantumMvMAlg n n (ZMod p)) {α : ℝ} (_hα : 0 < α) (_hα1 : α ≤ 1),
        α ≤ avgSuccessProb A →
        ∃ (ALG' : QuantumMvMAlg n n (ZMod p)),
          (ALG'.matrixQueries : ℝ) ≤
            C * ((A.matrixQueries : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ)) * α⁻¹ ^ 2 *
              (Real.log (22 / α)) ^ 2 * Real.log (Real.log (22 / α)) ∧
          ∀ (M : Matrix (Fin n) (Fin n) (ZMod p)) (v : Fin n → ZMod p),
            1 - δ ≤ successProb ALG' M v := by
  rcases main_theorem hδ with ⟨C, hC, hmain⟩
  exact ⟨C, hC, fun {p} _ {n} hn A {α} hα hα1 havg => hmain hn A hα hα1 havg⟩

end MainTheorems

/-! ### Part 5: Non-Vacuity and Source-Note Compiling Witnesses -/

section Witnesses

/-- Intended-domain joint non-vacuity witness for `main_theorem` and `main_theorem_informal`:
over `F = ZMod 2` with `n = 2`, `α = 1 / 2`, and `δ = 1 / 10`, there exists a concrete
`QuantumMvMAlg 2 2 (ZMod 2)` satisfying every hypothesis of `main_theorem_informal`, and the
theorem yields a worst-case algorithm succeeding with probability `≥ 9 / 10` on all inputs. -/
public theorem main_theorem_nonvacuous :
    ∃ (C : ℝ) (A ALG' : QuantumMvMAlg 2 2 (ZMod 2)),
      0 < C ∧
      (1 / 2 : ℝ) ≤ avgSuccessProb A ∧
      (ALG'.matrixQueries : ℝ) ≤
        C * ((A.matrixQueries : ℝ) + (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / 2 : ℝ)⁻¹ ^ 2 *
          (Real.log (22 / (1 / 2 : ℝ))) ^ 2 * Real.log (Real.log (22 / (1 / 2 : ℝ))) ∧
      ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : Fin 2 → ZMod 2),
        1 - (1 / 10 : ℝ) ≤ successProb ALG' M v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases main_theorem_informal (by norm_num : (0 : ℝ) < 1 / 10) with ⟨C, hC, hmain⟩
  let _ : DecidableEq (ExactMvMWork 2 (ZMod 2)) := Classical.decEq _
  let Cex := exactMvMCircuit (F := ZMod 2) (by decide : 0 < 2)
  let A : QuantumMvMAlg 2 2 (ZMod 2) := Cex.toRaw
  have havg : (1 / 2 : ℝ) ≤ avgSuccessProb A := by
    rw [avgSuccessProb_eq]
    have h1 : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (v : Fin 2 → ZMod 2),
        successProb A M v = 1 := fun M v => by
      dsimp only [A]
      rw [successProb_eq, CtrlCircuit.toRaw_outputProb, exactMvMCircuit_outputProb]
    simp_rw [h1]
    have hpos : (0 : ℝ) < (Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) : ℝ) *
        (Fintype.card (Fin 2 → ZMod 2) : ℝ) := by positivity
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_self hpos.ne']
    norm_num
  rcases hmain (by decide : 0 < 2) A (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) havg with
    ⟨ALG', hq, hsucc⟩
  exact ⟨C, A, ALG', hC, havg, hq, hsucc⟩

/-- Compiling witness for the Theorem 5.7 `ALG`-query count remark in `README.md`:
in the proof of Theorem 5.7 (`main.tex:491`), combining `k = Θ(log(1/α))` blocks makes
`Θ(k² log k)` calls to `ALG₄`, each making `Θ(α⁻²)` calls to `ALG`. The resulting total call
count `k² log k * α⁻²` is strictly super-quadratic in `1 / α` (exceeds `B * α⁻²` for every
constant `B` once `α` is sufficiently small). -/
public theorem thm56_algCalls_superlinear (B : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      B * α⁻¹ ^ 2 < (Real.log (1 / α)) ^ 2 * Real.log (Real.log (1 / α)) * α⁻¹ ^ 2 := by
  let M : ℝ := max 3 (max B 0 + 1)
  let α : ℝ := Real.exp (-M)
  have hM3 : (3 : ℝ) ≤ M := le_max_left _ _
  have hMB : B < M :=
    lt_of_le_of_lt (le_max_left B 0) (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have hα_pos : 0 < α := Real.exp_pos (-M)
  have hα_le1 : α ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlog : Real.log (1 / α) = M := by
    simp [α, Real.exp_neg]
  have hloglog : (1 : ℝ) < Real.log M := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he hM3)
    rwa [Real.log_exp] at h1
  refine ⟨α, hα_pos, hα_le1, ?_⟩
  rw [hlog]
  have hM_lt : B < M ^ 2 * Real.log M := by
    have hM_le_sq : M ≤ M ^ 2 := by nlinarith
    have hM_pos : 0 < M := by linarith
    have hsq_lt : M ^ 2 < M ^ 2 * Real.log M := by nlinarith
    linarith
  exact mul_lt_mul_of_pos_right hM_lt (by positivity)

/-- Compiling witness for the Definitions 3.3–3.4 parameter-order remark in `README.md`:
Lemma 5.4 (`main.tex:438`) instantiates a `(δ, c)`-sampler with `(δ, c) = (0.01, 0.5)`, which
satisfies `0 < δ`, `0 < c < 1`, and `δ < c` (violating `c < δ` from `main.tex:155, 160`). -/
public theorem sampler_param_order_witness :
    let δ : ℝ := 1 / 100
    let c : ℝ := 1 / 2
    0 < δ ∧ 0 < c ∧ c < 1 ∧ δ < c := by
  norm_num

end Witnesses

end Papers.arxiv_2510_15721
