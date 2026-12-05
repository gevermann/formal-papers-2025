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

public import Papers.arxiv_2510_15721.Section5Stage12
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 5 Reduction Stages (Part 2): Lemma 5.4 and Corollary 5.5

This module formalizes `ALG₃` (Lemma 5.4) and `ALG₄` (Corollary 5.5) of Section 5.1 of Aggarwal
and Kwan (`arXiv:2510.15721`), building on `Section5Stage12`.
-/

namespace Papers.arxiv_2510_15721

open scoped BigOperators
open Finset Matrix CtrlCircuit

/-! ### Lemma 5.4 and Corollary 5.5 (`ALG₃` and `ALG₄` on `d × d` Matrices) -/

section Stage3And4

variable {n d k : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]

/-- Assemble `k` blocks of size `d` and a remainder vector of size `n - k * d` into `F^n`. -/
@[expose] public def assembleVecBlocks (hd : 0 < d) (hkd : k * d ≤ n)
    (vs : Fin k → (Fin d → F)) (vrem : Fin (n - k * d) → F) : Fin n → F :=
  fun col =>
    if h : col.val < k * d then
      vs ⟨col.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm k d))⟩
        ⟨col.val % d, Nat.mod_lt col.val hd⟩
    else
      vrem ⟨col.val - k * d, by omega⟩

private def vecBlocksEquiv (hd : 0 < d) (hkd : k * d ≤ n) :
    ((Fin k → (Fin d → F)) × (Fin (n - k * d) → F)) ≃ (Fin n → F) where
  toFun := fun ⟨vs, vrem⟩ => assembleVecBlocks hd hkd vs vrem
  invFun := fun v =>
    ⟨fun i r => v ⟨i.val * d + r.val, by
        have hi : i.val + 1 ≤ k := i.isLt
        have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
        have : i.val * d + r.val < (i.val + 1) * d := by nlinarith [r.isLt]
        omega⟩,
     fun r => v ⟨k * d + r.val, by omega⟩⟩
  left_inv := fun ⟨vs, vrem⟩ => by
    refine Prod.ext ?_ ?_
    · ext i r
      have hlt : i.val * d + r.val < k * d := by
        have hi : i.val + 1 ≤ k := i.isLt
        have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
        nlinarith [r.isLt]
      have hdiv : (i.val * d + r.val) / d = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (i.val * d + r.val) % d = r.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      simp only [assembleVecBlocks, hlt, ↓reduceDIte]
      have h1 : (⟨(i.val * d + r.val) / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ : Fin k) = i :=
        Fin.ext hdiv
      have h2 : (⟨(i.val * d + r.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
      rw [h1, h2]
    · ext r
      have hnot : ¬ (k * d + r.val < k * d) := by omega
      simp only [assembleVecBlocks, hnot, ↓reduceDIte]
      have hsub : (⟨k * d + r.val - k * d, by omega⟩ : Fin (n - k * d)) = r :=
        Fin.ext (by dsimp; omega)
      rw [hsub]
  right_inv := fun v => by
    ext col
    by_cases h : col.val < k * d
    · simp only [assembleVecBlocks, h, ↓reduceDIte]
      have hdm : col.val / d * d + col.val % d = col.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod col.val d
      have hfin : (⟨col.val / d * d + col.val % d, by omega⟩ : Fin n) = col :=
        Fin.ext hdm
      rw [hfin]
    · simp only [assembleVecBlocks, h, ↓reduceDIte]
      have hfin : (⟨k * d + (col.val - k * d), by omega⟩ : Fin n) = col :=
        Fin.ext (by dsimp; omega)
      rw [hfin]

/-- Local oracle map embedding `(M, v) ∈ F^{d × d} × F^d` into `(M', vbar) ∈ F^{d × n} × F^n`
where `M'` places `M` in column block `i` and `0` elsewhere, and `vbar` places `v` in block `i`
and `(vs, vrem)` elsewhere (Figure 2 of the paper). -/
@[expose] public def alg3LocalMap (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (vs : Fin k → (Fin d → F)) (vrem : Fin (n - k * d) → F) :
    LocalOracleMap d n d d F where
  matEntry row col :=
    if h : i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d then
      some (row, ⟨col.val - i.val * d, by rw [Nat.add_mul, one_mul] at h; omega⟩)
    else none
  matShift _ _ := 0
  vecEntry col :=
    if h : i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d then
      some ⟨col.val - i.val * d, by rw [Nat.add_mul, one_mul] at h; omega⟩
    else none
  vecShift col :=
    if i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d then 0
    else if h : col.val < k * d then
      vs ⟨col.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm k d))⟩
        ⟨col.val % d, Nat.mod_lt col.val hd⟩
    else vrem ⟨col.val - k * d, by omega⟩

omit [Fintype F] [DecidableEq F] in
private theorem alg3LocalMap_applyVec (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (vs : Fin k → (Fin d → F)) (vrem : Fin (n - k * d) → F) (v : Fin d → F) :
    (alg3LocalMap hd hkd i vs vrem).applyVec v =
      assembleVecBlocks hd hkd (Function.update vs i v) vrem := by
  ext col
  simp only [LocalOracleMap.applyVec, alg3LocalMap, assembleVecBlocks]
  by_cases hin : i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d
  · have hlt : col.val < k * d := by
      have hi : i.val + 1 ≤ k := i.isLt
      have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
      omega
    have h2 : col.val - i.val * d < d := by
      have hmul : (i.val + 1) * d = i.val * d + d := by rw [Nat.add_mul, one_mul]
      omega
    have h1 : col.val = d * i.val + (col.val - i.val * d) := by
      rw [Nat.mul_comm d i.val]; omega
    have hdiv : col.val / d = i.val := by
      conv_lhs => rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt h2, add_zero]
    have hmod : col.val % d = col.val - i.val * d := by
      conv_lhs => rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    have hq : (⟨col.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ :
        Fin k) = i := Fin.ext hdiv
    have hr : (⟨col.val % d, Nat.mod_lt col.val hd⟩ : Fin d) =
        ⟨col.val - i.val * d, h2⟩ := Fin.ext hmod
    simp only [hin, and_self, ↓reduceDIte, ↓reduceIte, add_zero, hlt, hq, hr, Function.update_self]
  · simp only [hin, ↓reduceDIte, ↓reduceIte]
    by_cases hlt : col.val < k * d
    · simp only [hlt, ↓reduceDIte]
      have hne : (⟨col.val / d,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm k d))⟩ : Fin k) ≠ i := by
        intro heq
        have hdiv : col.val / d = i.val := congrArg Fin.val heq
        have hdm := Nat.div_add_mod col.val d
        rw [Nat.mul_comm, hdiv] at hdm
        have hmlt := Nat.mod_lt col.val hd
        apply hin
        constructor
        · omega
        · rw [Nat.add_mul, one_mul]; omega
      rw [Function.update_of_ne hne]
    · simp only [hlt, ↓reduceDIte]

omit [Fintype F] [DecidableEq F] in
private theorem alg3LocalMap_mulVec (hd : 0 < d) (hkd : k * d ≤ n) (i : Fin k)
    (vs : Fin k → (Fin d → F)) (vrem : Fin (n - k * d) → F)
    (M : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    (alg3LocalMap hd hkd i vs vrem).applyMat M *ᵥ
        (alg3LocalMap hd hkd i vs vrem).applyVec v = M *ᵥ v := by
  ext row
  simp only [Matrix.mulVec, dotProduct, LocalOracleMap.applyMat, LocalOracleMap.applyVec,
    alg3LocalMap]
  let S : Finset (Fin n) := univ.filter fun col : Fin n =>
    i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  swap
  · intro col _ hcol
    have hnot : ¬ (i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d) := by
      simpa [S] using hcol
    simp [hnot]
  refine Finset.sum_bij (fun col hcol => ⟨col.val - i.val * d, by
      have h := (mem_filter.mp hcol).2
      have hmul : (i.val + 1) * d = i.val * d + d := by rw [Nat.add_mul, one_mul]
      omega⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hval : a.val - i.val * d = b.val - i.val * d := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro c _
    have hlt : i.val * d + c.val < n := by
      have hi : i.val + 1 ≤ k := i.isLt
      have : (i.val + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi
      have : i.val * d + c.val < (i.val + 1) * d := by nlinarith [c.isLt]
      omega
    refine ⟨⟨i.val * d + c.val, hlt⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · omega
    · rw [Nat.add_mul, one_mul]; omega
  · intro col hcol
    have hin : i.val * d ≤ col.val ∧ col.val < (i.val + 1) * d := (mem_filter.mp hcol).2
    simp [hin]

/-- Sample space for one direct-product trial of `ALG₃`. -/
public abbrev Alg3Sample (n d k : ℕ) (F : Type) :=
  Fin k × (Fin k → (Fin d → F)) × (Fin (n - k * d) → F)

/-- One randomized direct-product trial of `ALG₃`: embeds `(M, v)` into `(M', vbar)` via
`alg3LocalMap` and runs `alg2Circuit`. -/
public noncomputable def alg3TrialCircuit (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) (R₁ : ℕ) :
    CtrlCircuit d d F (Fin d → F)
      (Alg3Sample n d k F × LiftWork d n F (Alg2Work n d k F A.W R₁))
      (alg2Ops d n A.ops R₁) :=
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  CtrlCircuit.uniformMix fun s : Alg3Sample n d k F =>
    (alg2Circuit hd hk hkd A R₁).liftLocal hd hd (alg3LocalMap hd hkd s.1 s.2.1 s.2.2)

/-- Workspace for `alg3Circuit`. -/
@[expose] public noncomputable def Alg3Work (n d k : ℕ) (F W : Type) (R₁ R₃ : ℕ) : Type :=
  TwoPhaseVerifyWork d d F
    (Alg3Sample n d k F × LiftWork d n F (Alg2Work n d k F W R₁)) R₃

omit [CommRing F] [DecidableEq F] in
public noncomputable instance instFintypeAlg3Work {W : Type} [Fintype W] (R₁ R₃ : ℕ) :
    Fintype (Alg3Work n d k F W R₁ R₃) := by
  unfold Alg3Work
  infer_instance

omit [Fintype F] [DecidableEq F] in
public theorem nonempty_alg3Work {W : Type} [Nonempty W]
    (hd : 0 < d) (hk : 0 < k) (hn : 0 < n) (R₁ R₃ : ℕ) :
    Nonempty (Alg3Work n d k F W R₁ R₃) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg2Work n d k F W R₁) := nonempty_alg2Work hd hk hn R₁
  unfold Alg3Work
  exact nonempty_twoPhaseVerifyWork hd hd R₃

/-- Concrete controlled circuit `ALG₃` (Lemma 5.4): applies `twoPhaseVerifyCircuit` with `R₃`
candidates to `alg3TrialCircuit`. -/
public noncomputable def alg3Circuit (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) (R₁ R₃ : ℕ) :
    CtrlCircuit d d F (Fin d → F) (Alg3Work n d k F A.W R₁ R₃)
      (twoPhaseVerifyOps d d (alg2Ops d n A.ops R₁) R₃) :=
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty A.W := A.nonempty_W
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg2Work n d k F A.W R₁) := nonempty_alg2Work hd hk hn R₁
  let w₀ : Alg3Sample n d k F × LiftWork d n F (Alg2Work n d k F A.W R₁) := Classical.arbitrary _
  twoPhaseVerifyCircuit hd hd w₀ (alg3TrialCircuit hd hk hkd A R₁) R₃

/-- Success-probability guarantee for `alg3Circuit` (Lemma 5.4): for every `M ∈ F^{d × d}`,
at least a `0.99` fraction of `v ∈ F^d` satisfy `outputProb M v (M *ᵥ v) ≥ 0.99`. -/
public theorem alg3Circuit_good_fraction (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α) (havg : α ≤ avgSuccessProb A)
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α) (M : Matrix (Fin d) (Fin d) F) :
    let R₁ : ℕ := Nat.ceil (36 / α) + 1
    let R₃ : ℕ := Nat.ceil (75 / (2 * α)) + 1
    (99 / 100 : ℝ) * (Fintype.card (Fin d → F) : ℝ) ≤
      ((univ.filter fun v : Fin d → F =>
        (99 / 100 : ℝ) ≤ (alg3Circuit hd hk hkd A R₁ R₃).outputProb M v (M *ᵥ v)).card : ℝ) := by
  classical
  intro R₁ R₃
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let w : (Fin k → (Fin d → F)) → ℝ := fun vs =>
    (∑ vrem : Fin (n - k * d) → F,
      if IsGoodVector A α (assembleVecBlocks hd hkd vs vrem) then (1 : ℝ) else 0) /
      (Fintype.card (Fin (n - k * d) → F) : ℝ)
  have hRem_pos : (0 : ℝ) < (Fintype.card (Fin (n - k * d) → F) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hw_range : ∀ vs, 0 ≤ w vs ∧ w vs ≤ 1 := fun vs => by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hRem_pos.le
    · rw [div_le_one hRem_pos]
      calc ∑ vrem : Fin (n - k * d) → F,
            (if IsGoodVector A α (assembleVecBlocks hd hkd vs vrem) then (1 : ℝ) else 0)
          ≤ ∑ _vrem : Fin (n - k * d) → F, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (Fintype.card (Fin (n - k * d) → F) : ℝ) := by simp
  have hw_avg : α / 2 ≤ (∑ vs : Fin k → (Fin d → F), w vs) /
      (Fintype.card (Fin k → (Fin d → F)) : ℝ) := by
    have hcard : (Fintype.card (Fin n → F) : ℝ) =
        (Fintype.card (Fin k → (Fin d → F)) : ℝ) *
        (Fintype.card (Fin (n - k * d) → F) : ℝ) := by
      have h1 := Fintype.card_congr (vecBlocksEquiv (F := F) hd hkd)
      rw [Fintype.card_prod] at h1
      exact_mod_cast h1.symm
    have hsum_eq : ((univ.filter fun v : Fin n → F => IsGoodVector A α v).card : ℝ) =
        ∑ vs : Fin k → (Fin d → F), ∑ vrem : Fin (n - k * d) → F,
          if IsGoodVector A α (assembleVecBlocks hd hkd vs vrem) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_boole, ← Equiv.sum_comp (vecBlocksEquiv hd hkd), Fintype.sum_prod_type]
      rfl
    have hdens := good_vectors_density A havg
    have hVpos : (0 : ℝ) < (Fintype.card (Fin n → F) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hv' : α / 2 ≤ ((univ.filter fun v : Fin n → F => IsGoodVector A α v).card : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) := (le_div_iff₀ hVpos).mpr hdens
    rw [hsum_eq, hcard] at hv'
    have hdiv : (∑ vs : Fin k → (Fin d → F), w vs) /
        (Fintype.card (Fin k → (Fin d → F)) : ℝ) =
        (∑ vs : Fin k → (Fin d → F), ∑ vrem : Fin (n - k * d) → F,
          if IsGoodVector A α (assembleVecBlocks hd hkd vs vrem) then (1 : ℝ) else 0) /
        ((Fintype.card (Fin k → (Fin d → F)) : ℝ) *
         (Fintype.card (Fin (n - k * d) → F) : ℝ)) := by
      simp only [w, ← Finset.sum_div, div_div, mul_comm]
    rwa [hdiv]
  have hgood := directProduct_uniform_good_fraction hk hcond w hw_range hw_avg
  have htrial_ge : ∀ v : Fin d → F,
      (96 / 100 : ℝ) *
        ((∑ i : Fin k, ∑ vs : Fin k → (Fin d → F), w (Function.update vs i v)) /
          ((k : ℝ) * (Fintype.card (Fin k → (Fin d → F)) : ℝ))) ≤
      (alg3TrialCircuit hd hk hkd A R₁).outputProb M v (M *ᵥ v) := by
    intro v
    rw [alg3TrialCircuit, CtrlCircuit.uniformMix_outputProb]
    have hcard_s : (Fintype.card (Alg3Sample n d k F) : ℝ) =
        (k : ℝ) * (Fintype.card (Fin k → (Fin d → F)) : ℝ) *
          (Fintype.card (Fin (n - k * d) → F) : ℝ) := by
      simp only [Alg3Sample, Fintype.card_prod, Fintype.card_fin]
      push_cast; ring
    have hsum_ge :
        (96 / 100 : ℝ) *
          ∑ i : Fin k, ∑ vs : Fin k → (Fin d → F), ∑ vrem : Fin (n - k * d) → F,
            (if IsGoodVector A α (assembleVecBlocks hd hkd (Function.update vs i v) vrem)
              then (1 : ℝ) else 0) ≤
        ∑ s : Alg3Sample n d k F,
          ((alg2Circuit hd hk hkd A R₁).liftLocal hd hd
            (alg3LocalMap hd hkd s.1 s.2.1 s.2.2)).outputProb M v (M *ᵥ v) := by
      simp only [Alg3Sample, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun vs _ =>
        Finset.sum_le_sum fun vrem _ => ?_
      rw [CtrlCircuit.liftLocal_outputProb]
      by_cases hgv : IsGoodVector A α (assembleVecBlocks hd hkd (Function.update vs i v) vrem)
      · simp only [hgv, ↓reduceIte, mul_one]
        rw [← alg3LocalMap_mulVec hd hkd i vs vrem M v]
        have hgv' : IsGoodVector A α ((alg3LocalMap hd hkd i vs vrem).applyVec v) := by
          rw [alg3LocalMap_applyVec]; exact hgv
        exact alg2Circuit_success hd hk hkd A hα hcond hgv'
          ((alg3LocalMap hd hkd i vs vrem).applyMat M)
      · simp only [hgv, ↓reduceIte, mul_zero]
        exact CtrlCircuit.outputProb_nonneg _ _ _ _
    have hlhs :
        (96 / 100 : ℝ) *
          ((∑ i : Fin k, ∑ vs : Fin k → (Fin d → F), w (Function.update vs i v)) /
            ((k : ℝ) * (Fintype.card (Fin k → (Fin d → F)) : ℝ))) =
        ((96 / 100 : ℝ) *
          ∑ i : Fin k, ∑ vs : Fin k → (Fin d → F), ∑ vrem : Fin (n - k * d) → F,
            if IsGoodVector A α (assembleVecBlocks hd hkd (Function.update vs i v) vrem)
            then (1 : ℝ) else 0) /
          (Fintype.card (Alg3Sample n d k F) : ℝ) := by
      simp only [w, ← Finset.sum_div, hcard_s, div_div, mul_div_assoc]
      congr 2; ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right hsum_ge (Nat.cast_nonneg _)
  refine le_trans hgood ?_
  exact_mod_cast Finset.card_le_card fun v hv => by
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    have h425 : 4 * α / 25 ≤ (alg3TrialCircuit hd hk hkd A R₁).outputProb M v (M *ᵥ v) := by
      have hv' : α / 6 ≤ (∑ i : Fin k, ∑ vs : Fin k → (Fin d → F),
          w (Function.update vs i v)) /
          ((k : ℝ) * (Fintype.card (Fin k → (Fin d → F)) : ℝ)) := by
        simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul] using hv
      have h1 : (96 / 100 : ℝ) * (α / 6) ≤
          (96 / 100 : ℝ) *
            ((∑ i : Fin k, ∑ vs : Fin k → (Fin d → F), w (Function.update vs i v)) /
              ((k : ℝ) * (Fintype.card (Fin k → (Fin d → F)) : ℝ))) :=
        mul_le_mul_of_nonneg_left hv' (by norm_num)
      have h2 : 4 * α / 25 = (96 / 100 : ℝ) * (α / 6) := by ring
      linarith [htrial_ge v]
    have : Nonempty A.W := A.nonempty_W
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nonempty (Alg2Work n d k F A.W R₁) := nonempty_alg2Work hd hk hn R₁
    have h75 : (6 : ℝ) / (4 * α / 25) = 75 / (2 * α) := by field_simp; ring
    have hsucc := twoPhaseVerifyCircuit_success hd hd
      (Classical.arbitrary (Alg3Sample n d k F × LiftWork d n F (Alg2Work n d k F A.W R₁)))
      (alg3TrialCircuit hd hk hkd A R₁) M v (by positivity : 0 < 4 * α / 25) h425
    rw [h75] at hsucc
    exact hsucc

/-- Matrix-query upper bound on `alg3Circuit`'s operation schedule. -/
public theorem alg3Ops_countP_isMatrix_le (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (ops : List MvMOracleOp) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    let R₁ : ℕ := Nat.ceil (36 / α) + 1
    let R₃ : ℕ := Nat.ceil (75 / (2 * α)) + 1
    ((twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃).countP MvMOracleOp.isMatrix : ℝ) ≤
      3002 * α⁻¹ ^ 2 *
        ((ops.countP MvMOracleOp.isMatrix : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) := by
  intro R₁ R₃
  have hR₁_pos : 0 < R₁ := Nat.succ_pos _
  have hR₃_pos : 0 < R₃ := Nat.succ_pos _
  have hinv_ge : (1 : ℝ) ≤ α⁻¹ := one_le_inv₀ hα |>.mpr hα1
  have hR₁_le : (R₁ : ℝ) ≤ 38 * α⁻¹ := by
    have h1 : (Nat.ceil (36 / α) : ℝ) < 36 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (R₁ : ℝ) = (Nat.ceil (36 / α) : ℝ) + 1 := by push_cast [R₁]; rfl
    rw [div_eq_mul_inv] at h1 h3; linarith
  have hR₃_le : (R₃ : ℝ) ≤ 79 / 2 * α⁻¹ := by
    have h1 : (Nat.ceil (75 / (2 * α)) : ℝ) < 75 / (2 * α) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (R₃ : ℝ) = (Nat.ceil (75 / (2 * α)) : ℝ) + 1 := by push_cast [R₃]; rfl
    have h4 : 75 / (2 * α) = (75 / 2) * α⁻¹ := by ring
    rw [h4] at h1 h3; linarith
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
    have h1 : d ≤ k * d := Nat.le_mul_of_pos_left d hk
    exact_mod_cast h1.trans hkd
  have houter := twoPhaseVerifyOps_countP_isMatrix_le hd d (alg2Ops d n ops R₁) hR₃_pos
  have hinner := twoPhaseVerifyOps_countP_isMatrix_le hd n ops hR₁_pos
  have halg2 : ((alg2Ops d n ops R₁).countP MvMOracleOp.isMatrix : ℝ) =
      2 * ((twoPhaseVerifyOps d n ops R₁).countP MvMOracleOp.isMatrix : ℝ) := by
    rw [alg2Ops_countP_isMatrix]; push_cast; ring
  rw [halg2] at houter
  have hR₁_ge1 : (1 : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR₁_pos
  have hnn_sqrt : 0 ≤ Real.sqrt d + 1 := by positivity
  have hd_term : 32032 * (d : ℝ) * (Real.sqrt d + 1) ≤
      32032 * (R₁ : ℝ) * (n : ℝ) * (Real.sqrt d + 1) := by
    have h1 : (d : ℝ) ≤ (R₁ : ℝ) * (n : ℝ) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hnn_sqrt
    linarith
  have hcomb : ((twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃).countP MvMOracleOp.isMatrix : ℝ) ≤
      (R₃ : ℝ) * (2 * (R₁ : ℝ) *
        ((ops.countP MvMOracleOp.isMatrix : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1))) := by
    have hstep1 : 2 * ((twoPhaseVerifyOps d n ops R₁).countP MvMOracleOp.isMatrix : ℝ) +
        32032 * (d : ℝ) * (Real.sqrt d + 1) ≤
        2 * (R₁ : ℝ) * ((ops.countP MvMOracleOp.isMatrix : ℝ) +
          64064 * (n : ℝ) * (Real.sqrt d + 1)) := by
      have hnonneg_n : 0 ≤ (n : ℝ) * (Real.sqrt d + 1) := by positivity
      nlinarith
    calc ((twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃).countP MvMOracleOp.isMatrix : ℝ)
        ≤ (R₃ : ℝ) * (2 * ((twoPhaseVerifyOps d n ops R₁).countP MvMOracleOp.isMatrix : ℝ) +
            32032 * (d : ℝ) * (Real.sqrt d + 1)) := by linarith
      _ ≤ (R₃ : ℝ) * (2 * (R₁ : ℝ) *
            ((ops.countP MvMOracleOp.isMatrix : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1))) :=
          mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg R₃)
  have hprod_le : (R₃ : ℝ) * (2 * (R₁ : ℝ)) ≤ 3002 * α⁻¹ ^ 2 := by
    calc (R₃ : ℝ) * (2 * (R₁ : ℝ))
        ≤ (79 / 2 * α⁻¹) * (2 * (38 * α⁻¹)) :=
          mul_le_mul hR₃_le (by linarith) (by positivity) (by positivity)
      _ = 3002 * α⁻¹ ^ 2 := by ring
  have hbase_nn : 0 ≤ (ops.countP MvMOracleOp.isMatrix : ℝ) +
      64064 * (n : ℝ) * (Real.sqrt d + 1) := by positivity
  calc ((twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃).countP MvMOracleOp.isMatrix : ℝ)
      ≤ ((R₃ : ℝ) * (2 * (R₁ : ℝ))) *
          ((ops.countP MvMOracleOp.isMatrix : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) := by
        linarith
    _ ≤ (3002 * α⁻¹ ^ 2) *
          ((ops.countP MvMOracleOp.isMatrix : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) :=
        mul_le_mul_of_nonneg_right hprod_le hbase_nn

/-- **Lemma 5.4 (`alg3_exists`)**: for `k * d ≤ n` with `4 exp(-k / 3200) ≤ α`, there exists
`ALG₃ : QuantumMvMAlg d d F` making `O(α⁻² * (A.matrixQueries + n √d))` matrix queries such that
for every `M ∈ F^{d × d}`, at least a `0.99` fraction of `v ∈ F^d` satisfy
`successProb ALG₃ M v ≥ 0.99`. -/
public theorem alg3_exists (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (havg : α ≤ avgSuccessProb A) (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α) :
    ∃ (ALG₃ : QuantumMvMAlg d d F),
      (ALG₃.matrixQueries : ℝ) ≤
        6004 * α⁻¹ ^ 2 * ((A.matrixQueries : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) ∧
      ∀ M : Matrix (Fin d) (Fin d) F,
        (99 / 100 : ℝ) * (Fintype.card (Fin d → F) : ℝ) ≤
          ((univ.filter fun v : Fin d → F => (99 / 100 : ℝ) ≤ successProb ALG₃ M v).card : ℝ) := by
  let R₁ : ℕ := Nat.ceil (36 / α) + 1
  let R₃ : ℕ := Nat.ceil (75 / (2 * α)) + 1
  let _ : DecidableEq (Alg3Work n d k F A.W R₁ R₃) := Classical.decEq _
  let C := alg3Circuit hd hk hkd A R₁ R₃
  refine ⟨C.toRaw, ?_, ?_⟩
  · have hmq : (C.toRaw.matrixQueries : ℝ) =
        2 * ((twoPhaseVerifyOps d d (alg2Ops d n A.ops R₁) R₃).countP
          MvMOracleOp.isMatrix : ℝ) := by
      rw [CtrlCircuit.toRaw_matrixQueries]; push_cast; rfl
    rw [hmq]
    have hle := alg3Ops_countP_isMatrix_le hd hk hkd A.ops hα hα1
    rw [← A.matrixQueries_eq] at hle
    linarith
  · intro M
    have hgood := alg3Circuit_good_fraction hd hk hkd A hα havg hcond M
    simpa only [C, successProb_eq, CtrlCircuit.toRaw_outputProb] using hgood

/-- Local oracle map replacing the vector oracle by a constant `r₁` (keeping `M` unchanged). -/
@[expose] public def constVecMap (r₁ : Fin d → F) : LocalOracleMap d d d d F where
  matEntry r c := some (r, c)
  matShift _ _ := 0
  vecEntry _ := none
  vecShift := r₁

/-- Local oracle map shifting the vector oracle `v` to `v - r₁` (keeping `M` unchanged). -/
@[expose] public def subVecMap (r₁ : Fin d → F) : LocalOracleMap d d d d F where
  matEntry r c := some (r, c)
  matShift _ _ := 0
  vecEntry c := some c
  vecShift c := -r₁ c

omit [Fintype F] [DecidableEq F] in
private theorem constVecMap_apply (r₁ : Fin d → F) (M : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    (constVecMap r₁).applyMat M = M ∧ (constVecMap r₁).applyVec v = r₁ := by
  constructor <;> ext <;> simp [LocalOracleMap.applyMat, LocalOracleMap.applyVec, constVecMap]

omit [Fintype F] [DecidableEq F] in
private theorem subVecMap_apply (r₁ : Fin d → F) (M : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    (subVecMap r₁).applyMat M = M ∧ (subVecMap r₁).applyVec v = v - r₁ := by
  constructor <;> ext <;>
    simp [LocalOracleMap.applyMat, LocalOracleMap.applyVec, subVecMap, sub_eq_add_neg]

/-- Operation schedule for `alg4Circuit`: two calls to `alg3Circuit`. -/
public noncomputable abbrev alg4Ops (d n : ℕ) (ops : List MvMOracleOp) (R₁ R₃ : ℕ) :
    List MvMOracleOp :=
  twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃ ++
    twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃

public theorem alg4Ops_countP_isMatrix (d n : ℕ) (ops : List MvMOracleOp) (R₁ R₃ : ℕ) :
    (alg4Ops d n ops R₁ R₃).countP MvMOracleOp.isMatrix =
      2 * (twoPhaseVerifyOps d d (alg2Ops d n ops R₁) R₃).countP MvMOracleOp.isMatrix := by
  rw [alg4Ops, List.countP_append, two_mul]

/-- Workspace for `alg4Circuit`. -/
@[expose] public noncomputable def Alg4Work (n d k : ℕ) (F W : Type) (R₁ R₃ : ℕ) : Type :=
  (Fin d → F) ×
    SeqWork d d F (Fin d → F)
      (LiftWork d d F (Alg3Work n d k F W R₁ R₃))
      ((Fin d → F) × LiftWork d d F (Alg3Work n d k F W R₁ R₃))

omit [CommRing F] [DecidableEq F] in
public noncomputable instance instFintypeAlg4Work {W : Type} [Fintype W] (R₁ R₃ : ℕ) :
    Fintype (Alg4Work n d k F W R₁ R₃) := by
  unfold Alg4Work
  infer_instance

omit [Fintype F] [DecidableEq F] in
public theorem nonempty_alg4Work {W : Type} [Nonempty W]
    (hd : 0 < d) (hk : 0 < k) (hn : 0 < n) (R₁ R₃ : ℕ) :
    Nonempty (Alg4Work n d k F W R₁ R₃) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg3Work n d k F W R₁ R₃) := nonempty_alg3Work hd hk hn R₁ R₃
  unfold Alg4Work
  exact inferInstance

/-- Concrete controlled circuit `ALG₄` (Corollary 5.5): samples `r₁ ~ Unif(F^d)`, runs `ALG₃` on
`(M, r₁)` and `(M, v - r₁)`, and outputs their sum. -/
public noncomputable def alg4Circuit (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) (R₁ R₃ : ℕ) :
    CtrlCircuit d d F (Fin d → F) (Alg4Work n d k F A.W R₁ R₃)
      (alg4Ops d n A.ops R₁ R₃) :=
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty A.W := A.nonempty_W
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg3Work n d k F A.W R₁ R₃) := nonempty_alg3Work hd hk hn R₁ R₃
  let _ : DecidableEq ((Fin d → F) × LiftWork d d F (Alg3Work n d k F A.W R₁ R₃)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis d d F (Fin d → F)
      ((Fin d → F) × LiftWork d d F (Alg3Work n d k F A.W R₁ R₃)) :=
    Classical.arbitrary _
  let C₃ := alg3Circuit hd hk hkd A R₁ R₃
  CtrlCircuit.uniformMix fun r₁ : Fin d → F =>
    CtrlCircuit.seq b₂₀
      (C₃.liftLocal hd hd (constVecMap r₁))
      (fun y₁ => (C₃.liftLocal hd hd (subVecMap r₁)).mapOut (fun _ => 0) (fun y₂ => y₁ + y₂))

/-- Worst-case guarantee for `alg4Circuit` (Corollary 5.5): for every `M ∈ F^{d × d}` and every
`v ∈ F^d`, `alg4Circuit` succeeds with probability at least `0.96`. -/
public theorem alg4Circuit_success (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α) (havg : α ≤ avgSuccessProb A)
    (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α)
    (M : Matrix (Fin d) (Fin d) F) (v : Fin d → F) :
    let R₁ : ℕ := Nat.ceil (36 / α) + 1
    let R₃ : ℕ := Nat.ceil (75 / (2 * α)) + 1
    (96 / 100 : ℝ) ≤ (alg4Circuit hd hk hkd A R₁ R₃).outputProb M v (M *ᵥ v) := by
  intro R₁ R₃
  let C₃ := alg3Circuit hd hk hkd A R₁ R₃
  have hgood := alg3Circuit_good_fraction hd hk hkd A hα havg hcond M
  have hblr := blr_split_success
    (fun r : Fin d → F => C₃.outputProb M r (M *ᵥ r))
    (fun r => C₃.outputProb_nonneg M r (M *ᵥ r)) (by convert hgood) v
  refine hblr.trans ?_
  change (∑ r₁ : Fin d → F,
      C₃.outputProb M r₁ (M *ᵥ r₁) * C₃.outputProb M (v - r₁) (M *ᵥ (v - r₁))) /
      (Fintype.card (Fin d → F) : ℝ) ≤
    (alg4Circuit hd hk hkd A R₁ R₃).outputProb M v (M *ᵥ v)
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk hd) hkd
  have : Nonempty A.W := A.nonempty_W
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Alg3Work n d k F A.W R₁ R₃) := nonempty_alg3Work hd hk hn R₁ R₃
  let _ : DecidableEq ((Fin d → F) × LiftWork d d F (Alg3Work n d k F A.W R₁ R₃)) :=
    Classical.decEq _
  let b₂₀ : CtrlBasis d d F (Fin d → F)
      ((Fin d → F) × LiftWork d d F (Alg3Work n d k F A.W R₁ R₃)) :=
    Classical.arbitrary _
  have hmix : (alg4Circuit hd hk hkd A R₁ R₃).outputProb M v (M *ᵥ v) =
      (∑ r₁ : Fin d → F,
        (CtrlCircuit.seq b₂₀
          (C₃.liftLocal hd hd (constVecMap r₁))
          (fun y₁ => (C₃.liftLocal hd hd (subVecMap r₁)).mapOut
            (fun _ => 0) (fun y₂ => y₁ + y₂))).outputProb M v (M *ᵥ v)) /
        (Fintype.card (Fin d → F) : ℝ) :=
    CtrlCircuit.uniformMix_outputProb _ M v (M *ᵥ v)
  rw [hmix]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun r₁ _ => ?_
  rw [CtrlCircuit.seq_outputProb]
  have hsingle :
      (C₃.liftLocal hd hd (constVecMap r₁)).outputProb M v (M *ᵥ r₁) *
        ((C₃.liftLocal hd hd (subVecMap r₁)).mapOut (fun _ => 0)
          (fun y₂ => M *ᵥ r₁ + y₂)).outputProb M v (M *ᵥ v) ≤
      ∑ y₁ : Fin d → F,
        (C₃.liftLocal hd hd (constVecMap r₁)).outputProb M v y₁ *
          ((C₃.liftLocal hd hd (subVecMap r₁)).mapOut (fun _ => 0)
            (fun y₂ => y₁ + y₂)).outputProb M v (M *ᵥ v) :=
    Finset.single_le_sum
      (f := fun y₁ : Fin d → F =>
        (C₃.liftLocal hd hd (constVecMap r₁)).outputProb M v y₁ *
          ((C₃.liftLocal hd hd (subVecMap r₁)).mapOut (fun _ => 0)
            (fun y₂ => y₁ + y₂)).outputProb M v (M *ᵥ v))
      (fun y₁ _ =>
        mul_nonneg (CtrlCircuit.outputProb_nonneg _ M v y₁)
          (CtrlCircuit.outputProb_nonneg _ M v _))
      (mem_univ (M *ᵥ r₁))
  refine le_trans ?_ hsingle
  rw [CtrlCircuit.liftLocal_outputProb, (constVecMap_apply r₁ M v).1, (constVecMap_apply r₁ M v).2]
  refine mul_le_mul_of_nonneg_left ?_ (C₃.outputProb_nonneg M r₁ (M *ᵥ r₁))
  rw [CtrlCircuit.mapOut_outputProb]
  have hsum_vec : M *ᵥ r₁ + M *ᵥ (v - r₁) = M *ᵥ v := by
    rw [← Matrix.mulVec_add, add_sub_cancel]
  have hy2 :
      (if M *ᵥ r₁ + M *ᵥ (v - r₁) = M *ᵥ v then
        (C₃.liftLocal hd hd (subVecMap r₁)).outputProb M v (M *ᵥ (v - r₁))
      else 0) ≤
      ∑ y₂ : Fin d → F,
        if M *ᵥ r₁ + y₂ = M *ᵥ v then
          (C₃.liftLocal hd hd (subVecMap r₁)).outputProb M v y₂
        else 0 :=
    Finset.single_le_sum
      (f := fun y₂ : Fin d → F =>
        if M *ᵥ r₁ + y₂ = M *ᵥ v then
          (C₃.liftLocal hd hd (subVecMap r₁)).outputProb M v y₂
        else 0)
      (fun y₂ _ => by
        split_ifs
        · exact CtrlCircuit.outputProb_nonneg _ M v y₂
        · exact le_rfl)
      (mem_univ (M *ᵥ (v - r₁)))
  refine le_trans ?_ hy2
  rw [hsum_vec]
  simp only [↓reduceIte]
  rw [CtrlCircuit.liftLocal_outputProb, (subVecMap_apply r₁ M v).1, (subVecMap_apply r₁ M v).2]

/-- **Corollary 5.5 (`alg4_exists`)**: for `k * d ≤ n` with `4 exp(-k / 3200) ≤ α`, there exists
`ALG₄ : QuantumMvMAlg d d F` making `O(α⁻² * (A.matrixQueries + n √d))` matrix queries and
succeeding on every `M ∈ F^{d × d}` and every `v ∈ F^d` with probability at least `0.96`. -/
public theorem alg4_exists (hd : 0 < d) (hk : 0 < k) (hkd : k * d ≤ n)
    (A : QuantumMvMAlg n n F) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (havg : α ≤ avgSuccessProb A) (hcond : 4 * Real.exp (-(k : ℝ) / 3200) ≤ α) :
    ∃ (ALG₄ : QuantumMvMAlg d d F),
      (ALG₄.matrixQueries : ℝ) ≤
        12008 * α⁻¹ ^ 2 * ((A.matrixQueries : ℝ) + 64064 * (n : ℝ) * (Real.sqrt d + 1)) ∧
      ∀ (M : Matrix (Fin d) (Fin d) F) (v : Fin d → F),
        (96 / 100 : ℝ) ≤ successProb ALG₄ M v := by
  let R₁ : ℕ := Nat.ceil (36 / α) + 1
  let R₃ : ℕ := Nat.ceil (75 / (2 * α)) + 1
  let _ : DecidableEq (Alg4Work n d k F A.W R₁ R₃) := Classical.decEq _
  let C := alg4Circuit hd hk hkd A R₁ R₃
  refine ⟨C.toRaw, ?_, ?_⟩
  · have hmq : (C.toRaw.matrixQueries : ℝ) =
        4 * ((twoPhaseVerifyOps d d (alg2Ops d n A.ops R₁) R₃).countP
          MvMOracleOp.isMatrix : ℝ) := by
      rw [CtrlCircuit.toRaw_matrixQueries, alg4Ops, List.countP_append]
      push_cast; ring
    rw [hmq]
    have hle := alg3Ops_countP_isMatrix_le hd hk hkd A.ops hα hα1
    rw [← A.matrixQueries_eq] at hle
    linarith
  · intro M v
    rw [successProb_eq, CtrlCircuit.toRaw_outputProb]
    exact alg4Circuit_success hd hk hkd A hα havg hcond M v

end Stage3And4

end Papers.arxiv_2510_15721
