module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.TruncatedSamplingBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset

/-!
# Dynamic Programming State Space and Permanent Table (`arXiv:2507.08108v1`)

This module formalizes the forward dynamic programming state space, shift-and-flip transitions,
and inductive partial-permutation layer invariant (`Algorithm 2` in Section 3.3 and Appendices
C.3–C.5) under standard Lean axioms:

1. **DP state space and binomial cardinality**: `DPState k` representing length-$2k$ binary vectors
   with exactly $k$ ones (`card_dpState : Fintype.card (DPState k) = Nat.choose (2 * k) k`,
   `choose_two_mul_le_four_pow : Nat.choose (2 * k) k ≤ 4 ^ k`), together with the boundary state
   `dpInitState k` (`1...10...0`).
2. **Shift-and-flip transitions and forward DP table (Algorithm 2)**: `IsDPTransition`,
   `dpPredTransitions` with per-state predecessor bound `card_dpPredTransitions_le` ($\le k + 1$),
   and the layered forward table `dpTable` accumulating partial permutation weights.
3. **Partial-permutation layer invariant**: `IsValidPartialPerm`, `partialPermStateVec`, step
   characterization `isValidPartialPerm_snoc_and_stateVec_iff`, and inductive layer invariant
   `dpTable_eq_sum_partialPerms`.

## Main declarations

* `Papers.arxiv_2507_08108.DPState`,
  `Papers.arxiv_2507_08108.card_dpState`,
  `Papers.arxiv_2507_08108.choose_two_mul_le_four_pow`,
  `Papers.arxiv_2507_08108.dpInitState`.
* `Papers.arxiv_2507_08108.IsDPTransition`,
  `Papers.arxiv_2507_08108.dpPredTransitions`,
  `Papers.arxiv_2507_08108.card_dpPredTransitions_le`,
  `Papers.arxiv_2507_08108.dpTable`.
* `Papers.arxiv_2507_08108.IsValidPartialPerm`,
  `Papers.arxiv_2507_08108.partialPermStateVec`,
  `Papers.arxiv_2507_08108.isValidPartialPerm_snoc_and_stateVec_iff`,
  `Papers.arxiv_2507_08108.dpTable_eq_sum_partialPerms`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/sampling.tex` (`\label{sec:samplingDP}`, `\label{thm:DP}`, lines 116–135).
* `text/appendix.tex` (`\label{sec:dp construct}`, `\label{sec:dp proof}`, `\label{alg:build_tag}`,
  lines 1231–1415) and `Figures/dp.png`.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory

/-! ### 1. DP State Space, Binomial Cardinality, and Boundary State -/

/-- Dynamic programming state at bandwidth $k$: a binary vector of length $2k$ containing
exactly $k$ set (`true`) bits, recording occupied versus available columns in the sliding window
$[i - k,\, i + k - 1]$. -/
@[ext]
structure DPState (k : ℕ) where
  /-- Length-$2k$ availability bit-vector (`true` = occupied, `false` = available). -/
  vec : Fin (2 * k) → Bool
  /-- Exactly $k$ positions in the window are marked occupied (`true`). -/
  card_true : (Finset.univ.filter (fun t ↦ vec t = true)).card = k
  deriving DecidableEq

/-- Equivalence between `DPState k` and the corresponding subtype of `Fin (2 * k) → Bool`. -/
def dpStateEquivSubtype (k : ℕ) :
    DPState k ≃ {s : Fin (2 * k) → Bool // (Finset.univ.filter (fun t ↦ s t = true)).card = k} where
  toFun s := ⟨s.vec, s.card_true⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDPState (k : ℕ) : Fintype (DPState k) :=
  Fintype.ofEquiv _ (dpStateEquivSubtype k).symm

/-- The state space `DPState k` has cardinality $\binom{2k}{k}$. -/
theorem card_dpState (k : ℕ) : Fintype.card (DPState k) = Nat.choose (2 * k) k := by
  let e : DPState k ≃ {A : Finset (Fin (2 * k)) //
      A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k)))} :=
    { toFun := fun s ↦ ⟨Finset.univ.filter (fun t ↦ s.vec t = true),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.card_true⟩⟩
      invFun := fun A ↦ ⟨fun t ↦ decide (t ∈ A.val), by
        have hA := (Finset.mem_powersetCard.mp A.property).2
        have hfilt : (Finset.univ.filter (fun t : Fin (2 * k) ↦ decide (t ∈ A.val) = true)) =
            A.val := by ext t; simp
        rw [hfilt, hA]⟩
      left_inv := fun s ↦ by
        ext t
        cases h : s.vec t <;> simp [h]
      right_inv := fun A ↦ by
        ext t
        simp }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Central binomial bound $\binom{2k}{k} \le 4^k$. -/
theorem choose_two_mul_le_four_pow (k : ℕ) : Nat.choose (2 * k) k ≤ 4 ^ k := by
  have hle : Nat.choose (2 * k) k ≤ ∑ m ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) m :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose, show 2 ^ (2 * k) = (2 ^ 2) ^ k from pow_mul 2 2 k] at hle
  simpa using hle

/-- Upper bound `Fintype.card (DPState k) ≤ 4 ^ k`. -/
theorem card_dpState_le_four_pow (k : ℕ) : Fintype.card (DPState k) ≤ 4 ^ k := by
  rw [card_dpState]
  exact choose_two_mul_le_four_pow k

/-- Initial and terminal boundary DP state `1...10...0` with the first $k$ bits set to `true` and
the remaining $k$ bits set to `false`. -/
def dpInitState (k : ℕ) : DPState k where
  vec t := decide (t.val < k)
  card_true := by
    have hbij : (Finset.univ.filter (fun t : Fin (2 * k) ↦ decide (t.val < k) = true)).card =
        (Finset.univ : Finset (Fin k)).card := by
      refine (Finset.card_bij (fun (r : Fin k) _ ↦ (⟨r.val, by omega⟩ : Fin (2 * k)))
        (fun r _ ↦ by simp [r.isLt])
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun t ht ↦ ?_)).symm
      have hlt : t.val < k := by simpa using (Finset.mem_filter.mp ht).2
      exact ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hbij, Finset.card_fin]

@[simp]
theorem dpInitState_vec (k : ℕ) (t : Fin (2 * k)) :
    (dpInitState k).vec t = decide (t.val < k) :=
  rfl

/-! ### 2. Shift-and-Flip Predecessor Transitions and Forward DP Table (Algorithm 2) -/

/-- Non-dependent tuple prepend on `Fin m → α`. -/
def finTupleCons {m : ℕ} {α : Type*} (x : α) (v : Fin m → α) (u : Fin (m + 1)) : α :=
  if h : u.val = 0 then x else v ⟨u.val - 1, by omega⟩

@[simp]
theorem finTupleCons_zero {m : ℕ} {α : Type*} (x : α) (v : Fin m → α) :
    finTupleCons x v 0 = x := by
  simp [finTupleCons]

@[simp]
theorem finTupleCons_succ {m : ℕ} {α : Type*} (x : α) (v : Fin m → α) (t : Fin m) :
    finTupleCons x v t.succ = v t := by
  simp [finTupleCons]

/-- Non-dependent tuple append on `Fin m → α`. -/
def finTupleSnoc {m : ℕ} {α : Type*} (v : Fin m → α) (x : α) (u : Fin (m + 1)) : α :=
  if h : u.val < m then v ⟨u.val, h⟩ else x

@[simp]
theorem finTupleSnoc_castSucc {m : ℕ} {α : Type*} (v : Fin m → α) (x : α) (t : Fin m) :
    finTupleSnoc v x t.castSucc = v t := by
  simp [finTupleSnoc, t.isLt]

@[simp]
theorem finTupleSnoc_last {m : ℕ} {α : Type*} (v : Fin m → α) (x : α) :
    finTupleSnoc v x (Fin.last m) = x := by
  simp [finTupleSnoc]

/-- Non-dependent prefix restriction `Fin (m + 1) → α` to `Fin m → α`. -/
def finTupleInit {m : ℕ} {α : Type*} (g : Fin (m + 1) → α) (r : Fin m) : α :=
  g r.castSucc

@[simp]
theorem finTupleInit_snoc {m : ℕ} {α : Type*} (v : Fin m → α) (x : α) :
    finTupleInit (finTupleSnoc v x) = v := by
  ext t
  simp [finTupleInit]

@[simp]
theorem finTupleSnoc_init_last {m : ℕ} {α : Type*} (g : Fin (m + 1) → α) :
    finTupleSnoc (finTupleInit g) (g (Fin.last m)) = g := by
  ext u
  by_cases hu : u.val < m
  · simp [finTupleSnoc, finTupleInit, hu]
  · have hul : u = Fin.last m := Fin.ext (by simp; omega)
    subst hul
    simp

/-- Shift-and-flip transition predicate at row `i`: extending `s_old` by appending `false` for the
newly entering column `i + k`, flipping an available (`false`) bit `b` corresponding to column
`j = i - k + b` to `true`, verifying the outgoing leftmost column `i - k` is occupied (`true`), and
dropping bit `0` to form `s_new`. -/
def IsDPTransition (n k i : ℕ) (s_old : DPState k) (j : Fin n) (s_new : DPState k) : Prop :=
  ∃ b : Fin (2 * k + 1),
    (j : ℤ) = (i : ℤ) - (k : ℤ) + (b : ℤ) ∧
    finTupleSnoc s_old.vec false b = false ∧
    Function.update (finTupleSnoc s_old.vec false) b true = finTupleCons true s_new.vec

instance instDecidableIsDPTransition (n k i : ℕ) (s_old : DPState k) (j : Fin n)
    (s_new : DPState k) : Decidable (IsDPTransition n k i s_old j s_new) := by
  unfold IsDPTransition
  infer_instance

/-- Every valid DP transition at row `i` assigns a column `j` within bandwidth `k` of `i`. -/
theorem IsDPTransition.natAbs_sub_le {n k i : ℕ} {s_old : DPState k} {j : Fin n}
    {s_new : DPState k} (h : IsDPTransition n k i s_old j s_new) :
    Int.natAbs ((j : ℤ) - (i : ℤ)) ≤ k := by
  obtain ⟨b, hj, _, _⟩ := h
  have hb := b.isLt
  omega

/-- Coordinate distance bound `coordAbsDiff j ⟨i, hi⟩ ≤ k` for any valid DP transition. -/
theorem IsDPTransition.coordAbsDiff_le {n k i : ℕ} (hi : i < n) {s_old : DPState k} {j : Fin n}
    {s_new : DPState k} (h : IsDPTransition n k i s_old j s_new) :
    coordAbsDiff j ⟨i, hi⟩ ≤ (k : ℝ) := by
  have hnat := h.natAbs_sub_le
  have h₁ : ((j : ℤ) - (i : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (j : ℤ) - i ≤ k)
  have h₂ : ((i : ℤ) - (j : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℤ) - j ≤ k)
  push_cast at h₁ h₂
  rw [coordAbsDiff_def, abs_sub_le_iff]
  exact ⟨h₁, h₂⟩

/-- Finite set of predecessor `(s_old, j)` pairs transitioning into `s_new` when assigning row `i`.
-/
def dpPredTransitions (n k i : ℕ) (s_new : DPState k) : Finset (DPState k × Fin n) :=
  Finset.univ.filter fun p ↦ IsDPTransition n k i p.1 p.2 s_new

@[simp, grind =]
theorem mem_dpPredTransitions {n k i : ℕ} {s_new : DPState k} {p : DPState k × Fin n} :
    p ∈ dpPredTransitions n k i s_new ↔ IsDPTransition n k i p.1 p.2 s_new := by
  simp [dpPredTransitions]

private lemma card_true_finTupleCons_dpState {k : ℕ} (s : DPState k) :
    (Finset.univ.filter (fun b : Fin (2 * k + 1) ↦
      finTupleCons true s.vec b = true)).card = k + 1 := by
  rw [Finset.card_filter, Fin.sum_univ_succ]
  have hrest : (∑ t : Fin (2 * k), if finTupleCons true s.vec t.succ = true then 1 else 0) =
      (Finset.univ.filter (fun t : Fin (2 * k) ↦ s.vec t = true)).card := by
    rw [Finset.card_filter]
    simp only [finTupleCons_succ]
  rw [hrest, s.card_true]
  simp [Nat.add_comm]

/-- Each state `s_new : DPState k` at layer `i + 1` has at most `k + 1` predecessor transitions
`(s_old, j)`. -/
theorem card_dpPredTransitions_le (n k i : ℕ) (s_new : DPState k) :
    (dpPredTransitions n k i s_new).card ≤ k + 1 := by
  rw [← card_true_finTupleCons_dpState s_new]
  let bOf : DPState k × Fin n → Fin (2 * k + 1) := fun p ↦
    if h : Int.toNat ((p.2 : ℤ) - (i : ℤ) + (k : ℤ)) < 2 * k + 1 then
      ⟨Int.toNat ((p.2 : ℤ) - (i : ℤ) + (k : ℤ)), h⟩
    else 0
  refine Finset.card_le_card_of_injOn bOf (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hbeq ↦ ?_)
  · obtain ⟨b, hj, _, hupd⟩ := mem_dpPredTransitions.mp hp
    have hto : Int.toNat ((p.2 : ℤ) - (i : ℤ) + (k : ℤ)) = b.val := by omega
    have hb_eq : bOf p = b := by
      dsimp only [bOf]
      rw [dite_eq_left (hto ▸ b.isLt)]
      ext
      exact hto
    rw [hb_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := congrFun hupd b
    simpa using this.symm
  · obtain ⟨b₁, hj₁, hfalse₁, hupd₁⟩ := mem_dpPredTransitions.mp hp₁
    obtain ⟨b₂, hj₂, hfalse₂, hupd₂⟩ := mem_dpPredTransitions.mp hp₂
    have hto₁ : Int.toNat ((p₁.2 : ℤ) - (i : ℤ) + (k : ℤ)) = b₁.val := by omega
    have hb₁ : bOf p₁ = b₁ := by
      dsimp only [bOf]; rw [dite_eq_left (hto₁ ▸ b₁.isLt)]; ext; exact hto₁
    have hto₂ : Int.toNat ((p₂.2 : ℤ) - (i : ℤ) + (k : ℤ)) = b₂.val := by omega
    have hb₂ : bOf p₂ = b₂ := by
      dsimp only [bOf]; rw [dite_eq_left (hto₂ ▸ b₂.isLt)]; ext; exact hto₂
    have hbb : b₁ = b₂ := hb₁.symm.trans (hbeq.trans hb₂)
    subst hbb
    have hj_eq : p₁.2 = p₂.2 := Fin.ext (by omega)
    have hs_eq : p₁.1 = p₂.1 := by
      ext t
      have hext : finTupleSnoc p₁.1.vec false t.castSucc =
          finTupleSnoc p₂.1.vec false t.castSucc := by
        by_cases htb : t.castSucc = b₁
        · rw [htb, hfalse₁, hfalse₂]
        · have hu₁ := congrFun hupd₁ t.castSucc
          have hu₂ := congrFun hupd₂ t.castSucc
          simp only [Function.update_of_ne htb] at hu₁ hu₂
          exact hu₁.trans hu₂.symm
      simpa using hext
    exact Prod.ext hs_eq hj_eq

/-- Recursive layer evaluator underlying `dpTable`. -/
noncomputable def dpTableAux (n k : ℕ) (α β : ℝ) :
    ∀ (m : ℕ), m ≤ n → DPState k → ℝ
  | 0, _, s => if s = dpInitState k then 1 else 0
  | i + 1, hm, s_new =>
    ∑ p ∈ dpPredTransitions n k i s_new,
      dpTableAux n k α β i (Nat.le_of_succ_le hm) p.1 * mallowsMatrix n α β p.2 ⟨i, hm⟩

/-- Forward dynamic programming table `dpTable n k α β layer s`, storing at
`layer : Fin (n + 1)` and state `s : DPState k` the cumulative weight of all valid $k$-banded
partial permutations of the first `layer.val` rows ending in window state `s`. -/
noncomputable def dpTable (n k : ℕ) (α β : ℝ) (layer : Fin (n + 1)) (s : DPState k) : ℝ :=
  dpTableAux n k α β layer.val (Nat.le_of_lt_succ layer.isLt) s

@[simp]
theorem dpTable_zero (n k : ℕ) (α β : ℝ) (s : DPState k) :
    dpTable n k α β 0 s = if s = dpInitState k then 1 else 0 := by
  simp [dpTable, dpTableAux]

/-- Forward recurrence of `dpTable` from layer `i` to layer `i + 1` (`i < n`). -/
theorem dpTable_succ (n k : ℕ) (α β : ℝ) {i : ℕ} (hi : i < n) (s_new : DPState k) :
    dpTable n k α β ⟨i + 1, Nat.succ_lt_succ hi⟩ s_new =
      ∑ p ∈ dpPredTransitions n k i s_new,
        dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 * mallowsMatrix n α β p.2 ⟨i, hi⟩ :=
  rfl

/-- Every entry of `dpTable` is nonnegative. -/
theorem dpTable_nonneg (n k : ℕ) (α β : ℝ) (layer : Fin (n + 1)) (s : DPState k) :
    0 ≤ dpTable n k α β layer s := by
  obtain ⟨m, hm⟩ := layer
  induction m generalizing s with
  | zero =>
    rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 from rfl, dpTable_zero]
    split_ifs <;> norm_num
  | succ i ih =>
    have hi : i < n := Nat.lt_of_succ_lt_succ hm
    rw [dpTable_succ n k α β hi s]
    exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (ih p.1 (Nat.lt_succ_of_lt hi)) (mallowsMatrix_pos n α β p.2 ⟨i, hi⟩).le

/-! ### 3. Partial-Permutation Invariant and Exact Permanent Identity -/

/-- Valid $k$-banded partial permutation assigning rows `Fin i` injectively into columns `Fin n`
within bandwidth `k` and covering all columns strictly below `i - k`. -/
def IsValidPartialPerm (n k i : ℕ) (f : Fin i → Fin n) : Prop :=
  Function.Injective f ∧
    (∀ r : Fin i, Int.natAbs ((f r : ℤ) - (r : ℤ)) ≤ k) ∧
    (∀ j : Fin n, (j : ℤ) < (i : ℤ) - (k : ℤ) → ∃ r : Fin i, f r = j)

instance instDecidableIsValidPartialPerm (n k i : ℕ) (f : Fin i → Fin n) :
    Decidable (IsValidPartialPerm n k i f) := by
  unfold IsValidPartialPerm
  infer_instance

/-- Binary window vector of length $2k$ induced by a partial assignment `f : Fin i → Fin n`, where
bit `t` (`c = i - k + t`) is `true` iff `c < 0` or `c` is in the range of `f`. -/
def partialPermStateVec {n : ℕ} (k i : ℕ) (f : Fin i → Fin n) (t : Fin (2 * k)) : Bool :=
  decide (((i : ℤ) - (k : ℤ) + (t : ℤ) < 0) ∨
    ∃ r : Fin i, ((f r : ℤ) = (i : ℤ) - (k : ℤ) + (t : ℤ)))

@[simp]
theorem partialPermStateVec_zero {n : ℕ} (k : ℕ) (f : Fin 0 → Fin n) :
    partialPermStateVec k 0 f = (dpInitState k).vec := by
  ext t
  simp only [partialPermStateVec, Nat.cast_zero, zero_sub, IsEmpty.exists_iff, or_false,
    dpInitState_vec]
  congr 1
  exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Every map `Fin 0 → Fin n` is a valid empty partial permutation. -/
theorem isValidPartialPerm_zero (n k : ℕ) (f : Fin 0 → Fin n) :
    IsValidPartialPerm n k 0 f :=
  ⟨fun r ↦ r.elim0, fun r ↦ r.elim0, fun _ hj ↦ by omega⟩

private lemma fin_eq_castSucc_or_last {m : ℕ} (r : Fin (m + 1)) :
    (∃ r₀ : Fin m, r = r₀.castSucc) ∨ r = Fin.last m := by
  by_cases hr : r.val < m
  · exact Or.inl ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp; omega))

private lemma fin_eq_zero_or_succ {m : ℕ} (u : Fin (m + 1)) :
    u = 0 ∨ ∃ t : Fin m, u = t.succ := by
  by_cases hu : u.val = 0
  · exact Or.inl (Fin.ext hu)
  · exact Or.inr ⟨⟨u.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma isValidPartialPerm_snoc_forward {n k i : ℕ} (hi : i < n) (f : Fin i → Fin n)
    (j : Fin n) (hg : IsValidPartialPerm n k (i + 1) (finTupleSnoc f j)) :
    IsValidPartialPerm n k i f ∧
      ∃ b : Fin (2 * k + 1),
        (j : ℤ) = (i : ℤ) - (k : ℤ) + (b : ℤ) ∧
        finTupleSnoc (partialPermStateVec k i f) false b = false ∧
        Function.update (finTupleSnoc (partialPermStateVec k i f) false) b true =
          finTupleCons true (partialPermStateVec k (i + 1) (finTupleSnoc f j)) := by
  obtain ⟨hinj_g, hband_g, hcov_g⟩ := hg
  have hj_band : Int.natAbs ((j : ℤ) - (i : ℤ)) ≤ k := by
    simpa using hband_g (Fin.last i)
  have hf_valid : IsValidPartialPerm n k i f := by
    refine ⟨fun r₁ r₂ h ↦ ?_, fun r ↦ ?_, fun j' hj' ↦ ?_⟩
    · have hg_eq : finTupleSnoc f j r₁.castSucc = finTupleSnoc f j r₂.castSucc := by
        simpa using h
      exact Fin.castSucc_inj.mp (hinj_g hg_eq)
    · simpa using hband_g r.castSucc
    · obtain ⟨r, hr⟩ := hcov_g j' (by omega)
      rcases fin_eq_castSucc_or_last r with ⟨r₀, rfl⟩ | rfl
      · simp only [finTupleSnoc_castSucc] at hr; exact ⟨r₀, hr⟩
      · simp only [finTupleSnoc_last] at hr; subst hr; omega
  have hb_lt : Int.toNat ((j : ℤ) - (i : ℤ) + (k : ℤ)) < 2 * k + 1 := by omega
  let b : Fin (2 * k + 1) := ⟨Int.toNat ((j : ℤ) - (i : ℤ) + (k : ℤ)), hb_lt⟩
  have hj_eq : (j : ℤ) = (i : ℤ) - (k : ℤ) + (b : ℤ) := by dsimp [b]; omega
  have hj_not_mem : ∀ r : Fin i, f r ≠ j := fun r hr ↦ by
    have hg_eq : finTupleSnoc f j r.castSucc = finTupleSnoc f j (Fin.last i) := by simp [hr]
    exact (Fin.castSucc_lt_last r).ne (hinj_g hg_eq)
  have hsnoc_false : finTupleSnoc (partialPermStateVec k i f) false b = false := by
    rcases fin_eq_castSucc_or_last b with ⟨t₀, ht₀⟩ | hlast
    · rw [ht₀, finTupleSnoc_castSucc, partialPermStateVec, decide_eq_false_iff_not]
      have ht₀_eq : (t₀ : ℤ) = (b : ℤ) := by
        have := congrArg Fin.val ht₀; simp at this; omega
      push Not
      refine ⟨by omega, fun r hr ↦ hj_not_mem r (Fin.ext ?_)⟩
      have : (f r : ℤ) = (j : ℤ) := by omega
      omega
    · simp [hlast]
  refine ⟨hf_valid, b, hj_eq, hsnoc_false, ?_⟩
  ext u
  rcases fin_eq_zero_or_succ u with rfl | ⟨t, rfl⟩
  · rw [finTupleCons_zero]
    by_cases hb0 : (0 : Fin (2 * k + 1)) = b
    · rw [hb0]; simp
    · rw [Function.update_of_ne hb0]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exfalso; exact hb0 (Fin.ext (by omega))
      · have h0_cast : (0 : Fin (2 * k + 1)) = (⟨0, by omega⟩ : Fin (2 * k)).castSucc := rfl
        rw [h0_cast, finTupleSnoc_castSucc, partialPermStateVec, decide_eq_true_eq]
        simp only [Nat.cast_zero, add_zero]
        rcases lt_or_ge ((i : ℤ) - (k : ℤ)) 0 with hneg | hnonneg
        · exact Or.inl hneg
        · right
          let j₀ : Fin n := ⟨Int.toNat ((i : ℤ) - (k : ℤ)), Nat.lt_of_le_of_lt (by omega) hi⟩
          have hj₀_val : (j₀ : ℤ) = (i : ℤ) - (k : ℤ) := by dsimp [j₀]; omega
          obtain ⟨r, hr⟩ := hcov_g j₀ (by omega)
          rcases fin_eq_castSucc_or_last r with ⟨r₀, rfl⟩ | rfl
          · simp only [finTupleSnoc_castSucc] at hr
            exact ⟨r₀, by rw [hr, hj₀_val]⟩
          · simp only [finTupleSnoc_last] at hr
            exfalso
            apply hb0
            refine Fin.ext ?_
            have hb_zero : (b : ℤ) = 0 := by
              have : (j : ℤ) = (i : ℤ) - (k : ℤ) := by rw [hr, hj₀_val]
              omega
            simp only [Fin.val_zero]
            omega
  · rw [finTupleCons_succ, partialPermStateVec]
    have hcol : (i + 1 : ℤ) - (k : ℤ) + (t : ℤ) = (i : ℤ) - (k : ℤ) + (t.succ : ℤ) := by
      push_cast [Fin.val_succ]; ring
    by_cases htb : t.succ = b
    · rw [htb, Function.update_self, Eq.comm, decide_eq_true_eq]
      right
      refine ⟨Fin.last i, ?_⟩
      rw [finTupleSnoc_last]
      have hts : (t.succ : ℤ) = (b : ℤ) := by rw [htb]
      omega
    · rw [Function.update_of_ne htb]
      have hj_ne_col : (j : ℤ) ≠ (i + 1 : ℤ) - (k : ℤ) + (t : ℤ) := by
        intro heq; apply htb; ext; omega
      have hex_iff : (∃ r : Fin (i + 1),
          (((finTupleSnoc f j r : Fin n) : ℤ) = (i + 1 : ℤ) - (k : ℤ) + (t : ℤ))) ↔
          ∃ r₀ : Fin i, ((f r₀ : ℤ) = (i : ℤ) - (k : ℤ) + (t.succ : ℤ)) := by
        constructor
        · rintro ⟨r, hr⟩
          rcases fin_eq_castSucc_or_last r with ⟨r₀, rfl⟩ | rfl
          · simp only [finTupleSnoc_castSucc] at hr; exact ⟨r₀, hr.trans hcol⟩
          · simp only [finTupleSnoc_last] at hr; exact absurd hr hj_ne_col
        · rintro ⟨r₀, hr₀⟩
          exact ⟨r₀.castSucc, by rw [finTupleSnoc_castSucc, hcol]; exact hr₀⟩
      rcases fin_eq_castSucc_or_last t.succ with ⟨t₀, ht₀⟩ | hlast
      · rw [ht₀, finTupleSnoc_castSucc, partialPermStateVec]
        have ht₀_eq : (t₀ : ℤ) = (t.succ : ℤ) := by
          have := congrArg Fin.val ht₀; simp at this; omega
        congr 1
        exact propext ⟨fun h ↦ h.imp (by omega) (fun ⟨r₀, hr₀⟩ ↦
          hex_iff.mpr ⟨r₀, by omega⟩),
          fun h ↦ h.imp (by omega) (fun hr ↦ by
            obtain ⟨r₀, hr₀⟩ := hex_iff.mp hr; exact ⟨r₀, by omega⟩)⟩
      · rw [hlast, finTupleSnoc_last, Eq.comm, decide_eq_false_iff_not]
        have hts_val : (t.succ : ℤ) = 2 * (k : ℤ) := by
          have := congrArg Fin.val hlast; simp at this; omega
        push Not
        refine ⟨by omega, fun r hr ↦ ?_⟩
        obtain ⟨r₀, hr₀⟩ := hex_iff.mp ⟨r, hr⟩
        have hfr₀ := hf_valid.2.1 r₀
        have hr₀_lt := r₀.isLt
        omega

/-- Exact characterization of extending a partial permutation `f : Fin i → Fin n` by column `j`
to reach target state vector `s_vec`. -/
theorem isValidPartialPerm_snoc_and_stateVec_iff {n k i : ℕ} (hi : i < n)
    (f : Fin i → Fin n) (j : Fin n) (s_vec : Fin (2 * k) → Bool) :
    IsValidPartialPerm n k (i + 1) (finTupleSnoc f j) ∧
        partialPermStateVec k (i + 1) (finTupleSnoc f j) = s_vec ↔
      IsValidPartialPerm n k i f ∧
        ∃ b : Fin (2 * k + 1),
          (j : ℤ) = (i : ℤ) - (k : ℤ) + (b : ℤ) ∧
          finTupleSnoc (partialPermStateVec k i f) false b = false ∧
          Function.update (finTupleSnoc (partialPermStateVec k i f) false) b true =
            finTupleCons true s_vec := by
  constructor
  · rintro ⟨hg, rfl⟩
    exact isValidPartialPerm_snoc_forward hi f j hg
  · rintro ⟨hf, b, hj_eq, hsnoc_false, hupd⟩
    obtain ⟨hinj_f, hband_f, hcov_f⟩ := hf
    have hj_not_mem : ∀ r : Fin i, f r ≠ j := by
      intro r hr
      rcases fin_eq_castSucc_or_last b with ⟨t₀, rfl⟩ | rfl
      · rw [finTupleSnoc_castSucc, partialPermStateVec, decide_eq_false_iff_not] at hsnoc_false
        push Not at hsnoc_false
        exact hsnoc_false.2 r (by simpa [Fin.val_castSucc, hr] using hj_eq)
      · have hfr := hband_f r
        have hr_lt := r.isLt
        have : (f r : ℤ) = (j : ℤ) := by rw [hr]
        simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat] at hj_eq
        omega
    have hg : IsValidPartialPerm n k (i + 1) (finTupleSnoc f j) := by
      refine ⟨?_, ?_, ?_⟩
      · intro r₁ r₂ h
        rcases fin_eq_castSucc_or_last r₁ with ⟨a₁, rfl⟩ | rfl <;>
        rcases fin_eq_castSucc_or_last r₂ with ⟨a₂, rfl⟩ | rfl
        · simp only [finTupleSnoc_castSucc] at h
          exact congrArg Fin.castSucc (hinj_f h)
        · simp only [finTupleSnoc_castSucc, finTupleSnoc_last] at h
          exact absurd h (hj_not_mem a₁)
        · simp only [finTupleSnoc_last, finTupleSnoc_castSucc] at h
          exact absurd h.symm (hj_not_mem a₂)
        · rfl
      · intro r
        rcases fin_eq_castSucc_or_last r with ⟨r₀, rfl⟩ | rfl
        · simpa using hband_f r₀
        · rw [finTupleSnoc_last, Fin.val_last]; have hb_lt := b.isLt; omega
      · intro j' hj'
        have hj'_le : (j' : ℤ) < (i : ℤ) - (k : ℤ) ∨ (j' : ℤ) = (i : ℤ) - (k : ℤ) := by omega
        rcases hj'_le with hlt | heq
        · obtain ⟨r₀, hr₀⟩ := hcov_f j' hlt
          exact ⟨r₀.castSucc, by simp [hr₀]⟩
        · have hu0 := congrFun hupd 0
          rw [finTupleCons_zero] at hu0
          by_cases hb0 : (0 : Fin (2 * k + 1)) = b
          · refine ⟨Fin.last i, ?_⟩
            rw [finTupleSnoc_last]
            have hb_zero : (b : ℤ) = 0 := by rw [← hb0]; rfl
            exact Fin.ext (by omega)
          · rw [Function.update_of_ne hb0] at hu0
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · exfalso; exact hb0 (Fin.ext (by omega))
            · have h0_cast : (0 : Fin (2 * k + 1)) = (⟨0, by omega⟩ : Fin (2 * k)).castSucc := rfl
              rw [h0_cast, finTupleSnoc_castSucc, partialPermStateVec, decide_eq_true_eq] at hu0
              simp only [Nat.cast_zero, add_zero] at hu0
              rcases hu0 with hneg | ⟨r₀, hr₀⟩
              · omega
              · exact ⟨r₀.castSucc, Fin.ext (by rw [finTupleSnoc_castSucc]; omega)⟩
    obtain ⟨_, b', hj_eq', _, hupd'⟩ := isValidPartialPerm_snoc_forward hi f j hg
    have hbb : b' = b := Fin.ext (by omega)
    subst hbb
    have hcons_eq : finTupleCons true (partialPermStateVec k (i + 1) (finTupleSnoc f j)) =
        finTupleCons true s_vec := hupd'.symm.trans hupd
    refine ⟨hg, ?_⟩
    ext t
    simpa [finTupleCons_succ] using congrFun hcons_eq t.succ

/-- Every valid partial permutation up to layer `m ≤ n` induces a window bit-vector with exactly
`k` set (`true`) bits. -/
theorem card_partialPermStateVec {n k m : ℕ} (hm : m ≤ n) {f : Fin m → Fin n}
    (hf : IsValidPartialPerm n k m f) :
    (Finset.univ.filter (fun t ↦ partialPermStateVec k m f t = true)).card = k := by
  induction m with
  | zero =>
    rw [partialPermStateVec_zero]
    exact (dpInitState k).card_true
  | succ i ih =>
    have hi : i < n := Nat.lt_of_succ_le hm
    let f₀ := finTupleInit f
    let j := f (Fin.last i)
    have hsnoc : finTupleSnoc f₀ j = f := finTupleSnoc_init_last f
    rw [← hsnoc] at hf ⊢
    obtain ⟨hf₀, b, _, hfalse, hupd⟩ := isValidPartialPerm_snoc_forward hi f₀ j hf
    have hcard₀ := ih hi.le hf₀
    let ext := finTupleSnoc (partialPermStateVec k i f₀) false
    have hlhs : (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
        Function.update ext b true u = true)).card = k + 1 := by
      have hsub : Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
          Function.update ext b true u = true) =
          insert b (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ ext u = true)) := by
        ext u
        by_cases hub : u = b
        · subst hub; simp
        · simp [hub]
      have hb_not : b ∉ Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ ext u = true) := by
        simp [ext, hfalse]
      have hext_card : (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦ ext u = true)).card = k := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc]
        have hsum_eq : (∑ t : Fin (2 * k), if ext t.castSucc = true then 1 else 0) =
            (Finset.univ.filter (fun t : Fin (2 * k) ↦
              partialPermStateVec k i f₀ t = true)).card := by
          rw [Finset.card_filter]
          simp [ext]
        rw [hsum_eq, hcard₀]
        simp [ext]
      rw [hsub, Finset.card_insert_of_notMem hb_not, hext_card]
    have hrhs : (Finset.univ.filter (fun u : Fin (2 * k + 1) ↦
        finTupleCons true (partialPermStateVec k (i + 1) (finTupleSnoc f₀ j)) u = true)).card =
        1 + (Finset.univ.filter (fun t : Fin (2 * k) ↦
          partialPermStateVec k (i + 1) (finTupleSnoc f₀ j) t = true)).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ]
      have hsum_eq : (∑ t : Fin (2 * k),
          if finTupleCons true (partialPermStateVec k (i + 1) (finTupleSnoc f₀ j)) t.succ = true
          then 1 else 0) =
          (Finset.univ.filter (fun t : Fin (2 * k) ↦
            partialPermStateVec k (i + 1) (finTupleSnoc f₀ j) t = true)).card := by
        rw [Finset.card_filter]
        simp
      rw [hsum_eq]
      simp
    rw [hupd] at hlhs
    omega

/-- Inductive DP layer invariant: for every `m ≤ n` and `s : DPState k`, `dpTable` at layer `m`
equals the sum of partial Mallows matrix products over all valid $k$-banded partial permutations
`f : Fin m → Fin n` whose window state vector equals `s.vec`. -/
theorem dpTable_eq_sum_partialPerms (n k : ℕ) (α β : ℝ) {m : ℕ} (hm : m ≤ n) (s : DPState k) :
    dpTable n k α β ⟨m, Nat.lt_succ_of_le hm⟩ s =
      ∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin n ↦
          IsValidPartialPerm n k m f ∧ partialPermStateVec k m f = s.vec),
        ∏ r : Fin m, mallowsMatrix n α β (f r) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ := by
  induction m generalizing s with
  | zero =>
    rw [show (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = 0 from rfl, dpTable_zero]
    split_ifs with hs
    · subst hs
      let f_empty : Fin 0 → Fin n := fun r ↦ r.elim0
      have huniq : Finset.univ.filter (fun f : Fin 0 → Fin n ↦
          IsValidPartialPerm n k 0 f ∧ partialPermStateVec k 0 f = (dpInitState k).vec) =
          {f_empty} := by
        ext f
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim f f_empty,
          fun _ ↦ ⟨Finset.mem_univ _, isValidPartialPerm_zero n k f, partialPermStateVec_zero k f⟩⟩
      rw [huniq, Finset.sum_singleton]
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
    · symm
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hvec := (Finset.mem_filter.mp hf).2.2
      rw [partialPermStateVec_zero] at hvec
      exact absurd (DPState.ext hvec.symm) hs
  | succ i ih =>
    have hi : i < n := Nat.lt_of_succ_le hm
    rw [dpTable_succ n k α β hi s]
    have hexpand : ∀ p ∈ dpPredTransitions n k i s,
        dpTable n k α β ⟨i, Nat.lt_succ_of_lt hi⟩ p.1 * mallowsMatrix n α β p.2 ⟨i, hi⟩ =
          ∑ f ∈ Finset.univ.filter (fun f : Fin i → Fin n ↦
              IsValidPartialPerm n k i f ∧ partialPermStateVec k i f = p.1.vec),
            (∏ r : Fin i, mallowsMatrix n α β (f r) ⟨r.val, Nat.lt_trans r.isLt hi⟩) *
              mallowsMatrix n α β p.2 ⟨i, hi⟩ := by
      intro p _
      rw [ih hi.le p.1, Finset.sum_mul]
    refine (Finset.sum_congr rfl hexpand).trans
      ((Finset.sum_sigma (dpPredTransitions n k i s)
        (fun p ↦ Finset.univ.filter (fun f : Fin i → Fin n ↦
          IsValidPartialPerm n k i f ∧ partialPermStateVec k i f = p.1.vec))
        (fun x ↦ (∏ r : Fin i, mallowsMatrix n α β (x.2 r) ⟨r.val, Nat.lt_trans r.isLt hi⟩) *
          mallowsMatrix n α β x.1.2 ⟨i, hi⟩)).symm.trans ?_)
    refine Finset.sum_bij
      (fun x _ ↦ finTupleSnoc x.2 x.1.2)
      (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun g hg ↦ ?_)
      (fun x _ ↦ ?_)
    · obtain ⟨hp, hf⟩ := Finset.mem_sigma.mp hx
      obtain ⟨b, hj, hfalse, hupd⟩ := mem_dpPredTransitions.mp hp
      obtain ⟨hf_val, hf_vec⟩ := (Finset.mem_filter.mp hf).2
      rw [← hf_vec] at hfalse hupd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isValidPartialPerm_snoc_and_stateVec_iff hi x.2 x.1.2 s.vec).mpr
          ⟨hf_val, b, hj, hfalse, hupd⟩⟩
    · have hf_eq : x₁.2 = x₂.2 := by
        simpa using congrArg finTupleInit h
      have hj_eq : x₁.1.2 = x₂.1.2 := by
        simpa using congrFun h (Fin.last i)
      have hs₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2.2
      have hs₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2.2
      have hs_eq : x₁.1.1 = x₂.1.1 := DPState.ext (hs₁.symm.trans (hf_eq ▸ hs₂))
      exact Sigma.ext (Prod.ext hs_eq hj_eq) (heq_of_eq hf_eq)
    · obtain ⟨hg_val, hg_vec⟩ := (Finset.mem_filter.mp hg).2
      let f₀ := finTupleInit g
      let j₀ := g (Fin.last i)
      have hsnoc : finTupleSnoc f₀ j₀ = g := finTupleSnoc_init_last g
      rw [← hsnoc] at hg_val hg_vec
      obtain ⟨hf₀_val, b, hj₀, hfalse, hupd⟩ :=
        (isValidPartialPerm_snoc_and_stateVec_iff hi f₀ j₀ s.vec).mp ⟨hg_val, hg_vec⟩
      let s_old : DPState k := ⟨partialPermStateVec k i f₀, card_partialPermStateVec hi.le hf₀_val⟩
      refine ⟨⟨(s_old, j₀), f₀⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hsnoc⟩
      · exact mem_dpPredTransitions.mpr ⟨b, hj₀, hfalse, hupd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀_val, rfl⟩
    · symm
      rw [Fin.prod_univ_castSucc]
      simp

end Papers.arxiv_2507_08108

end
