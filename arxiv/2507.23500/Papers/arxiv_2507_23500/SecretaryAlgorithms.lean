module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23500.AlphaSum
public import Papers.arxiv_2507_23500.Defs
public import Papers.arxiv_2507_23500.PermutationProb

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Secretary Algorithms for Interdependent Combinatorial Allocation

This module formalizes Sections 3.1 and 3.2 ("Secretary Algorithm when Buyers are XOS, and
Subadditive over Signals" and "4-Approximation when Buyers are XOS over Signals") of Feldman,
Mauras, Mohan, and Reiffenhäuser, *Online Combinatorial Allocation with Interdependent Values*
(`arXiv:2507.23500`).

## Main definitions

* `Papers.arxiv_2507_23500.secretaryRemaining`: remaining item set `J^{r+1}` after `r` steps of
  Algorithms 1 and 2 (`algo:2e-secretary`, `algo:4-secretary`).
* `Papers.arxiv_2507_23500.secretaryAlloc`: full online allocation produced by Algorithms 1 and 2.
* `Papers.arxiv_2507_23500.secretaryExpectedWelfare`: expected social welfare `E[ALG]` over a
  uniform random arrival order `σ : Equiv.Perm (Fin n)`.

## Main results

* `Papers.arxiv_2507_23500.lem_xos_items_prob`: Lemma 1 (`lem:xos_items_prob`, lines 454–460).
* `Papers.arxiv_2507_23500.thm_secretary_algo_2e`: Theorem 1 (`thm:secretary-algo-2e`,
  lines 392–394) for all `n ≥ 3` (and `thm_secretary_algo_2e_one` for `n = 1`), plus
  `counterexample_secretary_algo_2e_n2` documenting the `n = 2` minimal-bundle tie-breaking edge
  case.
* `Papers.arxiv_2507_23500.thm_secretary_algo_XOSoS`: Theorem 2 (`thm:secretary-algo-XOSoS`,
  lines 500–502) for all `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset
open Cslib.GameTheory.CombinatorialAuction

section OnlineSecretary

variable {n m : ℕ}

/-- Remaining available items `J^{r+1}` after the first `r` agents have arrived in Algorithms 1
and 2 (`algo:2e-secretary`, `algo:4-secretary`, `main.tex`, lines 379–390, 487–498) with sample
size `k` and deterministic optimal-allocation oracle `oracle`. -/
@[expose] def secretaryRemaining (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    ℕ → Finset (Fin m)
  | 0 => Finset.univ
  | r + 1 =>
    let J := secretaryRemaining inst oracle k σ r
    if h : r < n ∧ k ≤ r then
      let A := arrivedSet σ (r + 1)
      let O := oracle A (inst.valOn A) Finset.univ
      J \ (O.bundle (σ ⟨r, h.1⟩) ∩ J)
    else J

theorem secretaryRemaining_of_le (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n))
    {r : ℕ} (hr : r ≤ k) :
    secretaryRemaining inst oracle k σ r = Finset.univ := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    have hlt : ¬ (k ≤ r') := by omega
    simp [secretaryRemaining, hlt, ih (by omega)]

theorem secretaryRemaining_antitone (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n))
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    secretaryRemaining inst oracle k σ r₂ ⊆ secretaryRemaining inst oracle k σ r₁ := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := Nat.eq_zero_of_le_zero h
    subst this; exact Finset.Subset.refl _
  | succ r' ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.refl _
    · refine Finset.Subset.trans ?_ (ih (Nat.lt_succ_iff.1 hlt))
      dsimp only [secretaryRemaining]
      split_ifs
      · exact Finset.sdiff_subset
      · exact Finset.Subset.refl _

/-- `secretaryRemaining ... r` depends only on the first `r` arrivals `σ 0, ..., σ (r - 1)`. -/
theorem secretaryRemaining_dep_prefix (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) :
    ∀ (r : ℕ) (σ τ : Equiv.Perm (Fin n)),
      (∀ idx : Fin n, idx.1 < r → σ idx = τ idx) →
      secretaryRemaining inst oracle k σ r = secretaryRemaining inst oracle k τ r := by
  intro r
  induction r with
  | zero => intro _ _ _; rfl
  | succ r' ih =>
    intro σ τ hagree
    have hprev := ih σ τ (fun idx hidx => hagree idx (Nat.lt_succ_of_lt hidx))
    dsimp only [secretaryRemaining]
    rw [hprev]
    split_ifs with h
    · have harr : arrivedSet σ (r' + 1) = arrivedSet τ (r' + 1) := by
        ext a
        simp only [arrivedSet_eq_image, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨idx, hidx, rfl⟩
          exact ⟨idx, hidx, (hagree idx hidx).symm⟩
        · rintro ⟨idx, hidx, rfl⟩
          exact ⟨idx, hidx, hagree idx hidx⟩
      have hlast : σ ⟨r', h.1⟩ = τ ⟨r', h.1⟩ := hagree ⟨r', h.1⟩ (Nat.lt_succ_self r')
      rw [harr, hlast]
    · rfl

/-- Bundle `B^{r+1}` allocated to the `(r + 1)`-th agent `σ r` (0-indexed `r : Fin n`). -/
@[expose] def secretaryStepBundle (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n))
    (r : Fin n) : Finset (Fin m) :=
  if k ≤ r.1 then
    let A := arrivedSet σ (r.1 + 1)
    let O := oracle A (inst.valOn A) Finset.univ
    O.bundle (σ r) ∩ secretaryRemaining inst oracle k σ r.1
  else ∅

theorem secretaryStepBundle_subset_remaining (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    secretaryStepBundle inst oracle k σ r ⊆ secretaryRemaining inst oracle k σ r.1 := by
  dsimp only [secretaryStepBundle]
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.empty_subset _

theorem secretaryRemaining_succ_disjoint (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    Disjoint (secretaryStepBundle inst oracle k σ r)
      (secretaryRemaining inst oracle k σ (r.1 + 1)) := by
  dsimp only [secretaryStepBundle, secretaryRemaining]
  by_cases hk : k ≤ r.1
  · have hcond : r.1 < n ∧ k ≤ r.1 := ⟨r.2, hk⟩
    simp only [hk, hcond, ↓reduceIte]
    exact Finset.disjoint_sdiff
  · simp only [hk, ↓reduceIte]
    exact Finset.disjoint_empty_left _

/-- The complete allocation produced by Algorithms 1 and 2 for arrival order `σ`. -/
@[expose] def secretaryAlloc (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    Allocation (Fin n) (Fin m) where
  bundle := fun i => secretaryStepBundle inst oracle k σ (σ.symm i)
  disjoint := by
    intro i₁ i₂ hne
    dsimp only [Function.onFun]
    have hne' : σ.symm i₁ ≠ σ.symm i₂ := fun h => hne (σ.symm.injective h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
    · have hsub : secretaryStepBundle inst oracle k σ (σ.symm i₂) ⊆
          secretaryRemaining inst oracle k σ ((σ.symm i₁).1 + 1) :=
        (secretaryStepBundle_subset_remaining inst oracle k σ (σ.symm i₂)).trans
          (secretaryRemaining_antitone inst oracle k σ hlt)
      exact (secretaryRemaining_succ_disjoint inst oracle k σ (σ.symm i₁)).mono_right hsub
    · have hsub : secretaryStepBundle inst oracle k σ (σ.symm i₁) ⊆
          secretaryRemaining inst oracle k σ ((σ.symm i₂).1 + 1) :=
        (secretaryStepBundle_subset_remaining inst oracle k σ (σ.symm i₁)).trans
          (secretaryRemaining_antitone inst oracle k σ hgt)
      exact ((secretaryRemaining_succ_disjoint inst oracle k σ (σ.symm i₂)).mono_right hsub).symm

/-- Expected social welfare `E[ALG]` (evaluated on the true signal profile `inst.signal`) of
Algorithms 1 and 2 with sample size `k` (`main.tex`, line 362). -/
@[expose] noncomputable def secretaryExpectedWelfare (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) : ℝ :=
  expectPerm fun σ =>
    welfare (fun i X => inst.val i X inst.signal) (secretaryAlloc inst oracle k σ)

/-- Key inductive availability bound (proof of Lemma 1, `main.tex`, lines 464–480): for any
`k ≤ ℓ ≤ n`, any `A` of size `ℓ`, and any item `j`, the conditional probability that
`j ∈ J^{ℓ+1}` given `A^ℓ = A` is at least `k / ℓ`. -/
theorem item_avail_prob_ge (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k : ℕ) :
    ∀ (ℓ : ℕ), k ≤ ℓ → ℓ ≤ n → ∀ (A : Finset (Fin n)), A.card = ℓ → ∀ (j : Fin m),
      ((k : ℝ) / (ℓ : ℝ)) * ((permsWithPrefix A ℓ).card : ℝ) ≤
        ∑ σ ∈ permsWithPrefix A ℓ,
          if j ∈ secretaryRemaining inst oracle k σ ℓ then (1 : ℝ) else 0 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hk0 _ A _ j
    have hk : k = 0 := Nat.eq_zero_of_le_zero hk0
    subst hk
    simp only [Nat.cast_zero, zero_div, zero_mul]
    exact Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num
  | succ ℓ' ih =>
    intro hk hℓn A hA j
    rcases Nat.eq_or_lt_of_le hk with hk_eq | hk_lt
    · -- Base case `ℓ = k`: all items remain available after the sample phase!
      rw [← hk_eq]
      have hrem : ∀ σ ∈ permsWithPrefix A k,
          j ∈ secretaryRemaining inst oracle k σ k := fun σ _ => by
        rw [secretaryRemaining_of_le inst oracle k σ le_rfl]
        exact Finset.mem_univ j
      have hsum : ∑ σ ∈ permsWithPrefix A k,
          (if j ∈ secretaryRemaining inst oracle k σ k then (1 : ℝ) else 0) =
          ((permsWithPrefix A k).card : ℝ) := by
        have h1 : ∀ σ ∈ permsWithPrefix A k,
            (if j ∈ secretaryRemaining inst oracle k σ k then (1 : ℝ) else 0) = 1 :=
          fun σ hσ => by simp [hrem σ hσ]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      have hdiv : (k : ℝ) / (k : ℝ) ≤ 1 := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · rw [div_self (Nat.cast_ne_zero.2 hk0)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (permsWithPrefix A k).card]
    · -- Inductive step `k ≤ ℓ' < n`
      have hk_le : k ≤ ℓ' := Nat.lt_succ_iff.1 hk_lt
      have hℓ'_lt : ℓ' < n := by omega
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.cast_zero, zero_div, zero_mul]
        exact Finset.sum_nonneg fun σ _ => by split_ifs <;> norm_num
      have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le hk_pos hk_le
      rw [sum_permsWithPrefix_succ_split A hℓ'_lt]
      let O := oracle A (inst.valOn A) Finset.univ
      -- Restrict the outer sum to agents `i ∈ A` with `j ∉ O.bundle i`.
      let A_good := A.filter fun i => j ∉ O.bundle i
      have hdrop : ∑ i ∈ A_good,
          ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
            (if j ∈ secretaryRemaining inst oracle k σ (ℓ' + 1) then (1 : ℝ) else 0) ≤
          ∑ i ∈ A,
            ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
              (if j ∈ secretaryRemaining inst oracle k σ (ℓ' + 1) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      -- By pairwise disjointness of `O.bundle`, at most 1 agent in `A` contains `j`,
      -- so `ℓ' ≤ A_good.card`.
      have hAgood_card : ℓ' ≤ A_good.card := by
        have hbad_le1 : (A.filter fun i => j ∈ O.bundle i).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          rw [Finset.mem_filter] at ha hb
          by_contra hne
          exact Finset.disjoint_left.1 (O.disjoint hne) ha.2 hb.2
        have hpart : A_good.card + (A.filter fun i => j ∈ O.bundle i).card = A.card := by
          have hsdiff : A_good = A \ (A.filter fun i => j ∈ O.bundle i) := by
            ext i; simp only [A_good, Finset.mem_filter, Finset.mem_sdiff]; tauto
          rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)]
        omega
      -- For each `i ∈ A_good`, on `σ` with `arrivedSet σ ℓ' = A.erase i` and `σ ℓ' = i`,
      -- `j ∈ J^{ℓ'+2} ↔ j ∈ J^{ℓ'+1}`!
      have hterm_ge : ∀ i ∈ A_good,
          ((k : ℝ) / (ℓ' : ℝ)) * ((ℓ'.factorial : ℝ) * ((n - (ℓ' + 1)).factorial : ℝ)) ≤
          ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
            (if j ∈ secretaryRemaining inst oracle k σ (ℓ' + 1) then (1 : ℝ) else 0) := by
        intro i hi
        have hiA : i ∈ A := (Finset.mem_filter.1 hi).1
        have hj_not : j ∉ O.bundle i := (Finset.mem_filter.1 hi).2
        have hcongr : ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
            (if j ∈ secretaryRemaining inst oracle k σ (ℓ' + 1) then (1 : ℝ) else 0) =
            ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
              (if j ∈ secretaryRemaining inst oracle k σ ℓ' then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [Finset.mem_filter, mem_permsWithPrefix_iff] at hσ
          have harr : arrivedSet σ (ℓ' + 1) = A := by
            rw [arrivedSet_succ σ hℓ'_lt, hσ.2, hσ.1, Finset.insert_erase hiA]
          have hcond : ℓ' < n ∧ k ≤ ℓ' := ⟨hℓ'_lt, hk_le⟩
          have hiff : j ∈ secretaryRemaining inst oracle k σ (ℓ' + 1) ↔
              j ∈ secretaryRemaining inst oracle k σ ℓ' := by
            dsimp only [secretaryRemaining]
            rw [dite_eq_left_of_eq_true (eq_true hcond), harr, hσ.2,
              Finset.mem_sdiff, Finset.mem_inter]
            constructor
            · exact fun h => h.1
            · exact fun hj => ⟨hj, fun h => hj_not h.1⟩
          simp [hiff]
        rw [hcongr]
        have hcard_er : (A.erase i).card = ℓ' := by
          rw [Finset.card_erase_of_mem hiA, hA]; omega
        have hfix := sum_permsWithPrefix_fix_next (A.erase i) hℓ'_lt hcard_er
          (Finset.notMem_erase i A)
          (fun σ => if j ∈ secretaryRemaining inst oracle k σ ℓ' then (1 : ℝ) else 0)
          (fun σ τ hagree => by rw [secretaryRemaining_dep_prefix inst oracle k ℓ' σ τ hagree])
        have hih := ih hk_le (by omega) (A.erase i) hcard_er j
        rw [card_permsWithPrefix (A.erase i) hcard_er] at hih
        have hfact_split : (n - ℓ').factorial = (n - ℓ') * (n - (ℓ' + 1)).factorial := by
          have hsub : n - ℓ' = (n - (ℓ' + 1)) + 1 := by omega
          rw [hsub, Nat.factorial_succ]
        have hnl_pos : (0 : ℝ) < ((n - ℓ' : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hmul_ih : ((n - ℓ' : ℕ) : ℝ) *
            (((k : ℝ) / (ℓ' : ℝ)) * ((ℓ'.factorial : ℝ) * ((n - (ℓ' + 1)).factorial : ℝ))) ≤
            ((n - ℓ' : ℕ) : ℝ) *
              ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
                (if j ∈ secretaryRemaining inst oracle k σ ℓ' then (1 : ℝ) else 0) := by
          rw [hfix]
          have heq : ((n - ℓ' : ℕ) : ℝ) *
              (((k : ℝ) / (ℓ' : ℝ)) * ((ℓ'.factorial : ℝ) * ((n - (ℓ' + 1)).factorial : ℝ))) =
              ((k : ℝ) / (ℓ' : ℝ)) * ((ℓ'.factorial * (n - ℓ').factorial : ℕ) : ℝ) := by
            rw [hfact_split]; push_cast; ring
          rw [heq]
          exact hih
        exact le_of_mul_le_mul_left hmul_ih hnl_pos
      have hsum_good : (A_good.card : ℝ) *
          (((k : ℝ) / (ℓ' : ℝ)) * ((ℓ'.factorial : ℝ) * ((n - (ℓ' + 1)).factorial : ℝ))) ≤
          ∑ i ∈ A_good,
            ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ').filter (fun σ => σ ⟨ℓ', hℓ'_lt⟩ = i),
              (if j ∈ secretaryRemaining inst oracle k σ (ℓ' + 1) then (1 : ℝ) else 0) := by
        calc
          (A_good.card : ℝ) * _ = ∑ _i ∈ A_good, _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hterm_ge
      have hAgood_r : (ℓ' : ℝ) ≤ (A_good.card : ℝ) := by exact_mod_cast hAgood_card
      have hnonneg_fac : 0 ≤ ((k : ℝ) / (ℓ' : ℝ)) *
          ((ℓ'.factorial : ℝ) * ((n - (ℓ' + 1)).factorial : ℝ)) := by positivity
      have hfinal_lhs : ((k : ℝ) / ((ℓ' + 1 : ℕ) : ℝ)) *
          ((permsWithPrefix A (ℓ' + 1)).card : ℝ) =
          (ℓ' : ℝ) * (((k : ℝ) / (ℓ' : ℝ)) *
            ((ℓ'.factorial : ℝ) * ((n - (ℓ' + 1)).factorial : ℝ))) := by
        rw [card_permsWithPrefix A hA, Nat.factorial_succ]
        push_cast
        have hℓ'_ne : (ℓ' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ'_pos.ne'
        have hℓ1_ne : ((ℓ' : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hℓ'_ne, hℓ1_ne]
      rw [hfinal_lhs]
      exact (mul_le_mul_of_nonneg_right hAgood_r hnonneg_fac).trans (hsum_good.trans hdrop)

/-- **Lemma 1 (`lem:xos_items_prob`, `main.tex`, lines 454–460)**: for any sample size `k`,
any `A ⊆ [n]` of size `ℓ` with `k ≤ ℓ ≤ n`, any bundle `B ⊆ [m]`, and any nonnegative
XOS-over-items valuation `vHat`, the conditional expectation of `vHat (B ∩ J^{ℓ+1})` given
`A^ℓ = A` is at least `(k / ℓ) * vHat B`. -/
theorem lem_xos_items_prob (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m))
    {k ℓ : ℕ} (hkℓ : k ≤ ℓ) (hℓn : ℓ ≤ n)
    (A : Finset (Fin n)) (hA : A.card = ℓ) (B : Finset (Fin m))
    {vHat : Finset (Fin m) → ℝ} (hv_nn : ∀ X, 0 ≤ vHat X) (hv_xos : IsXOSOverItems vHat) :
    ((k : ℝ) / (ℓ : ℝ)) * vHat B ≤
      ((permsWithPrefix A ℓ).card : ℝ)⁻¹ *
        ∑ σ ∈ permsWithPrefix A ℓ, vHat (B ∩ secretaryRemaining inst oracle k σ ℓ) := by
  have hS_ne : (permsWithPrefix A ℓ).Nonempty := by
    rw [← Finset.card_pos, card_permsWithPrefix A hA]
    exact Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.factorial_pos (n - ℓ))
  have hcard_pos : (0 : ℝ) < ((permsWithPrefix A ℓ).card : ℝ) := Nat.cast_pos.2 hS_ne.card_pos
  let μ₀ := Cslib.Probability.PMF.uniformOfFinset (permsWithPrefix A ℓ) hS_ne
  let f : Equiv.Perm (Fin n) → Finset (Fin m) :=
    fun σ => B ∩ secretaryRemaining inst oracle k σ ℓ
  let μ : PMF (Finset (Fin m)) := μ₀.map f
  have hsupp : ∀ X, X ∈ μ.support → X ⊆ B := by
    intro X hX
    rw [PMF.mem_support_map_iff] at hX
    rcases hX with ⟨σ, _, rfl⟩
    exact Finset.inter_subset_left
  have hexpect : ∑ X : Finset (Fin m), (μ X).toReal * vHat X =
      ((permsWithPrefix A ℓ).card : ℝ)⁻¹ *
        ∑ σ ∈ permsWithPrefix A ℓ, vHat (f σ) := by
    rw [Cslib.Probability.PMF.sum_map_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (μ₀ σ).toReal * vHat (f σ) =
          if σ ∈ permsWithPrefix A ℓ then
            ((permsWithPrefix A ℓ).card : ℝ)⁻¹ * vHat (f σ)
          else 0 := by
      intro σ
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      split_ifs
      · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  have hprob : ∀ j ∈ B, ((k : ℝ) / (ℓ : ℝ)) ≤
      ∑ X : Finset (Fin m) with j ∈ X, (μ X).toReal := by
    intro j hjB
    have hrewrite : ∑ X : Finset (Fin m) with j ∈ X, (μ X).toReal =
        ∑ X : Finset (Fin m), (μ X).toReal * (if j ∈ X then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun X _ => by split_ifs <;> ring
    rw [hrewrite, Cslib.Probability.PMF.sum_map_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (μ₀ σ).toReal * (if j ∈ f σ then (1 : ℝ) else 0) =
          if σ ∈ permsWithPrefix A ℓ then
            ((permsWithPrefix A ℓ).card : ℝ)⁻¹ *
              (if j ∈ secretaryRemaining inst oracle k σ ℓ then (1 : ℝ) else 0)
          else 0 := by
      intro σ
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      by_cases h1 : σ ∈ permsWithPrefix A ℓ
      · simp only [h1, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast, f, Finset.mem_inter,
          hjB, true_and]
      · simp [h1]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
    have havail := item_avail_prob_ge inst oracle k ℓ hkℓ hℓn A hA j
    have hmul := mul_le_mul_of_nonneg_left havail (inv_nonneg.2 hcard_pos.le)
    have hlhs : ((permsWithPrefix A ℓ).card : ℝ)⁻¹ *
        (((k : ℝ) / (ℓ : ℝ)) * ((permsWithPrefix A ℓ).card : ℝ)) = (k : ℝ) / (ℓ : ℝ) := by
      field_simp [hcard_pos.ne']
    linarith
  have hp1 : (k : ℝ) / (ℓ : ℝ) ≤ 1 := by
    by_cases hℓ0 : ℓ = 0
    · simp [hℓ0]
    · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hℓ0))]
      exact_mod_cast hkℓ
  have hxos := hv_xos.mul_le_expect (hv_nn ∅) (hv_nn B) μ hsupp hp1 hprob
  rw [hexpect] at hxos
  linarith

/-- Conditional expected value `α_t(i) = E[v_i(O_i^*, s_{A^t}) | i ∈ A^t]` (`main.tex`, line 426)
for a fixed reference allocation `optAlloc` (typically the global optimal allocation). -/
@[expose] noncomputable def alphaVal (inst : InterdependentInstance (Fin n) (Fin m))
    (optAlloc : Allocation (Fin n) (Fin m)) (t : ℕ) (i : Fin n) : ℝ :=
  (((n - 1).choose (t - 1) : ℝ)⁻¹) *
    ∑ B ∈ (Finset.univ.erase i).powersetCard (t - 1),
      inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i B))

theorem alphaVal_nonneg (inst : InterdependentInstance (Fin n) (Fin m))
    (optAlloc : Allocation (Fin n) (Fin m)) (t : ℕ) (i : Fin n) :
    0 ≤ alphaVal inst optAlloc t i := by
  unfold alphaVal
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun B _ => ?_)
  exact inst.val_nonneg i _ _ (restrictSignal_nonneg inst.signal_nonneg _)

theorem alphaVal_n (inst : InterdependentInstance (Fin n) (Fin m))
    (optAlloc : Allocation (Fin n) (Fin m)) (i : Fin n) :
    alphaVal inst optAlloc n i = inst.val i (optAlloc.bundle i) inst.signal := by
  unfold alphaVal
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hpow : (Finset.univ.erase i).powersetCard (n - 1) = {Finset.univ.erase i} := by
    rw [← hcard, Finset.powersetCard_self]
  rw [hpow, Nat.choose_self, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    Finset.insert_erase (Finset.mem_univ i), restrictSignal_univ]

theorem alphaVal_mono (inst : InterdependentInstance (Fin n) (Fin m))
    (optAlloc : Allocation (Fin n) (Fin m)) (i : Fin n)
    {t₁ t₂ : ℕ} (h1 : 1 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ n) :
    alphaVal inst optAlloc t₁ i ≤ alphaVal inst optAlloc t₂ i := by
  unfold alphaVal
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hmono : Monotone (fun B : Finset (Fin n) =>
      inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i B))) := by
    intro B₁ B₂ hB
    exact inst.val_mono_signal i (optAlloc.bundle i) _ _
      (restrictSignal_nonneg inst.signal_nonneg _)
      (restrictSignal_mono inst.signal_nonneg (Finset.insert_subset_insert i hB))
  have h := average_powersetCard_mono_le (Finset.univ.erase i) (r₁ := t₁ - 1) (r₂ := t₂ - 1)
    (by omega) (by rw [hcard]; omega) hmono
  simpa [hcard] using h

theorem alphaVal_subadd (inst : InterdependentInstance (Fin n) (Fin m))
    (hsub : ∀ i X, IsSubadditiveOverSignals (inst.val i X))
    (optAlloc : Allocation (Fin n) (Fin m)) (i : Fin n)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    alphaVal inst optAlloc n i ≤
      alphaVal inst optAlloc t i + alphaVal inst optAlloc (n + 1 - t) i := by
  rw [alphaVal_n inst optAlloc i]
  unfold alphaVal
  have hcard_er : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hsub_eq : n + 1 - t - 1 = n - t := by omega
  rw [hsub_eq]
  have hchoose_symm : (n - 1).choose (n - t) = (n - 1).choose (t - 1) := by
    have : n - 1 - (t - 1) = n - t := by omega
    rw [← this, Nat.choose_symm (by omega)]
  rw [hchoose_symm]
  -- Bijection `B ↦ (univ.erase i) \ B` between `(t - 1)`- and `(n - t)`-subsets of `univ.erase i`.
  have hbij : ∑ C ∈ (Finset.univ.erase i).powersetCard (n - t),
      inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i C)) =
      ∑ B ∈ (Finset.univ.erase i).powersetCard (t - 1),
        inst.val i (optAlloc.bundle i)
          (restrictSignal inst.signal (insert i ((Finset.univ.erase i) \ B))) := by
    refine Finset.sum_bij (fun C _ => (Finset.univ.erase i) \ C) ?_ ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCsub, hCcard⟩ := Finset.mem_powersetCard.1 hC
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hCsub, hcard_er, hCcard]; omega
    · intro C₁ h1 C₂ h2 heq
      have h1s := (Finset.mem_powersetCard.1 h1).1
      have h2s := (Finset.mem_powersetCard.1 h2).1
      have := congrArg (fun S => (Finset.univ.erase i) \ S) heq
      simpa [Finset.sdiff_sdiff_eq_self h1s, Finset.sdiff_sdiff_eq_self h2s] using this
    · intro B hB
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.1 hB
      refine ⟨(Finset.univ.erase i) \ B, ?_, Finset.sdiff_sdiff_eq_self hBsub⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hBsub, hcard_er, hBcard]; omega
    · intro C hC
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.1 hC).1]
  rw [hbij, ← mul_add, ← Finset.sum_add_distrib]
  have hch_pos : (0 : ℝ) < ((n - 1).choose (t - 1) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hcard_pow : ((Finset.univ.erase i).powersetCard (t - 1)).card = (n - 1).choose (t - 1) := by
    rw [Finset.card_powersetCard, hcard_er]
  have hpoint : ∀ B ∈ (Finset.univ.erase i).powersetCard (t - 1),
      inst.val i (optAlloc.bundle i) inst.signal ≤
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i B)) +
          inst.val i (optAlloc.bundle i)
            (restrictSignal inst.signal (insert i ((Finset.univ.erase i) \ B))) := by
    intro B _
    have h1 := hsub i (optAlloc.bundle i) inst.signal inst.signal_nonneg (insert i B)
    have hcompl_sub : Finset.univ \ insert i B ⊆ insert i ((Finset.univ.erase i) \ B) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or, true_and,
        Finset.mem_erase] at hx ⊢
      exact Or.inr ⟨⟨hx.1, trivial⟩, hx.2⟩
    have h2 := inst.val_mono_signal i (optAlloc.bundle i) _ _
      (restrictSignal_nonneg inst.signal_nonneg _)
      (restrictSignal_mono inst.signal_nonneg hcompl_sub)
    linarith
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_const, hcard_pow, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hch_pos.le)
  have hlhs : (((n - 1).choose (t - 1) : ℝ)⁻¹) *
      (((n - 1).choose (t - 1) : ℝ) * inst.val i (optAlloc.bundle i) inst.signal) =
      inst.val i (optAlloc.bundle i) inst.signal := by
    field_simp [hch_pos.ne']
  linarith

/-- 5-singleton subadditivity bound used for `n = 5` in Theorem 1:
for any `n ≥ 2` and subadditive-over-signals valuations, `α_n(i) ≤ n * α_2(i)`. -/
theorem alphaVal_le_n_mul_two (inst : InterdependentInstance (Fin n) (Fin m))
    (hsub : ∀ i X, IsSubadditiveOverSignals (inst.val i X))
    (optAlloc : Allocation (Fin n) (Fin m)) (hn : 2 ≤ n) (i : Fin n) :
    alphaVal inst optAlloc n i ≤ (n : ℝ) * alphaVal inst optAlloc 2 i := by
  rw [alphaVal_n inst optAlloc i]
  have h1 : inst.val i (optAlloc.bundle i) inst.signal ≤
      ∑ j : Fin n, inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {j}) := by
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    have h := (hsub i (optAlloc.bundle i)).le_sum_singleton_of_nonempty inst.signal_nonneg huniv
    simpa [restrictSignal_univ] using h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
  have h2 : ∑ j ∈ Finset.univ.erase i,
      inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {j}) ≤
      ∑ j ∈ Finset.univ.erase i,
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {i, j}) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact inst.val_mono_signal i (optAlloc.bundle i) _ _
      (restrictSignal_nonneg inst.signal_nonneg _)
      (restrictSignal_mono inst.signal_nonneg (by
        intro x hx
        simp only [Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        exact Or.inr hx))
  have ha2_eq : ((n - 1 : ℕ) : ℝ) * alphaVal inst optAlloc 2 i =
      ∑ j ∈ Finset.univ.erase i,
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {i, j}) := by
    unfold alphaVal
    have hch : (n - 1).choose 1 = n - 1 := Nat.choose_one_right (n - 1)
    have hnm1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [show (2 - 1 : ℕ) = 1 from rfl, hch]
    have hpow1 : (Finset.univ.erase i).powersetCard 1 =
        (Finset.univ.erase i).image (fun j => {j}) := by
      ext B
      simp only [Finset.mem_powersetCard, Finset.card_eq_one, Finset.mem_image]
      constructor
      · rintro ⟨hBsub, j, rfl⟩
        exact ⟨j, hBsub (Finset.mem_singleton_self j), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.singleton_subset_iff.2 hj, j, rfl⟩
    rw [hpow1, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    have hcancel : ((n - 1 : ℕ) : ℝ) * (((n - 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.erase i,
          inst.val i (optAlloc.bundle i) (restrictSignal inst.signal (insert i {j}))) =
        ∑ j ∈ Finset.univ.erase i,
          inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {i, j}) := by
      field_simp [hnm1_ne]
    exact hcancel
  have ha1_le_a2 : inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {i}) ≤
      alphaVal inst optAlloc 2 i := by
    have ha1_eq : alphaVal inst optAlloc 1 i =
        inst.val i (optAlloc.bundle i) (restrictSignal inst.signal {i}) := by
      unfold alphaVal
      simp
    rw [← ha1_eq]
    exact alphaVal_mono inst optAlloc i le_rfl (by omega) hn
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have : n - 1 + 1 = n := by omega
    exact_mod_cast this
  have hmul_sum : ((n - 1 : ℕ) : ℝ) * alphaVal inst optAlloc 2 i + alphaVal inst optAlloc 2 i =
      (n : ℝ) * alphaVal inst optAlloc 2 i := by
    rw [← hcast]; ring
  linarith

/-- Shared core inequality (`eq:ALG_sum_2e`, `main.tex`, line 430) for Theorems 1 and 2:
for any `1 ≤ k ≤ n`, XOS-over-items valuations, any valid optimal-allocation oracle, and any
feasible allocation `optAlloc`,
`E[ALG_k] ≥ (k / n) * ∑ i, ∑_{t=k+1}^n α_t(i) / (t - 1)`. -/
theorem secretaryExpectedWelfare_ge_alpha_sum (inst : InterdependentInstance (Fin n) (Fin m))
    (hxos_items : ∀ i s, IsNonnegSignal s → IsXOSOverItems (fun X => inst.val i X s))
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidOptOracle oracle)
    {k : ℕ} (hk1 : 1 ≤ k) (optAlloc : Allocation (Fin n) (Fin m)) :
    ((k : ℝ) / (n : ℝ)) *
      ∑ i : Fin n, ∑ t ∈ Finset.Icc (k + 1) n, alphaVal inst optAlloc t i / ((t - 1 : ℕ) : ℝ) ≤
      secretaryExpectedWelfare inst oracle k := by
  -- Step 1: By signal monotonicity, `v_{i_t}(B^t, s) ≥ v_{i_t}(B^t, s_{A^t})` at each step `t`.
  have hstep_sum : ∀ σ : Equiv.Perm (Fin n),
      ∑ t ∈ Finset.Icc (k + 1) n,
        (if h : t - 1 < n then
          inst.val (σ ⟨t - 1, h⟩) (secretaryStepBundle inst oracle k σ ⟨t - 1, h⟩)
            (restrictSignal inst.signal (arrivedSet σ t))
        else 0) ≤
      welfare (fun i X => inst.val i X inst.signal) (secretaryAlloc inst oracle k σ) := by
    intro σ
    -- Rewrite `welfare` as a sum over arrival positions `r : Fin n`.
    have hw_perm : welfare (fun i X => inst.val i X inst.signal) (secretaryAlloc inst oracle k σ) =
        ∑ r : Fin n, inst.val (σ r) (secretaryStepBundle inst oracle k σ r) inst.signal := by
      unfold welfare secretaryAlloc
      dsimp only
      exact (Equiv.sum_comp σ fun i =>
        inst.val i (secretaryStepBundle inst oracle k σ (σ.symm i)) inst.signal).symm.trans
        (Finset.sum_congr rfl fun r _ => by simp)
    rw [hw_perm]
    -- Map `t ∈ Icc (k + 1) n` bijectively to `{ r : Fin n | k ≤ r.1 }` via `r = ⟨t - 1, _⟩`.
    have hbij : ∑ t ∈ Finset.Icc (k + 1) n,
        (if h : t - 1 < n then
          inst.val (σ ⟨t - 1, h⟩) (secretaryStepBundle inst oracle k σ ⟨t - 1, h⟩)
            (restrictSignal inst.signal (arrivedSet σ t))
        else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n => k ≤ r.1),
          inst.val (σ r) (secretaryStepBundle inst oracle k σ r)
            (restrictSignal inst.signal (arrivedSet σ (r.1 + 1))) := by
      refine Finset.sum_bij (fun t ht => ⟨t - 1, by rw [Finset.mem_Icc] at ht; omega⟩) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.mem_Icc] at ht; omega
      · intro t₁ h1 t₂ h2 heq
        rw [Finset.mem_Icc] at h1 h2
        have := congrArg Fin.val heq; dsimp only at this; omega
      · intro r hr
        rw [Finset.mem_filter] at hr
        refine ⟨r.1 + 1, Finset.mem_Icc.2 ⟨by omega, r.2⟩, Fin.ext (by simp)⟩
      · intro t ht
        have hlt : t - 1 < n := by rw [Finset.mem_Icc] at ht; omega
        have ht_eq : t - 1 + 1 = t := by rw [Finset.mem_Icc] at ht; omega
        simp [hlt, ht_eq]
    rw [hbij]
    refine (Finset.sum_le_sum fun r _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
        inst.val_nonneg _ _ _ inst.signal_nonneg)
    exact inst.val_mono_signal _ _ _ _ (restrictSignal_nonneg inst.signal_nonneg _)
      (restrictSignal_le_self inst.signal_nonneg _)
  -- Take expectation over `σ` and swap with `∑ t ∈ Icc (k + 1) n`.
  have hexp_ge : ∑ t ∈ Finset.Icc (k + 1) n,
      expectPerm (fun σ =>
        if h : t - 1 < n then
          inst.val (σ ⟨t - 1, h⟩) (secretaryStepBundle inst oracle k σ ⟨t - 1, h⟩)
            (restrictSignal inst.signal (arrivedSet σ t))
        else 0) ≤
      secretaryExpectedWelfare inst oracle k := by
    rw [← expectPerm_sum]
    exact expectPerm_mono hstep_sum
  -- Step 2: For each `t ∈ Icc (k + 1) n`, bound the step-`t` expectation by
  -- `(k / n) * (1 / (t - 1)) * ∑ i, alphaVal inst optAlloc t i`!
  have hstep_lb : ∀ t ∈ Finset.Icc (k + 1) n,
      ((k : ℝ) / (n : ℝ)) * (1 / ((t - 1 : ℕ) : ℝ)) *
        ∑ i : Fin n, alphaVal inst optAlloc t i ≤
      expectPerm (fun σ =>
        if h : t - 1 < n then
          inst.val (σ ⟨t - 1, h⟩) (secretaryStepBundle inst oracle k σ ⟨t - 1, h⟩)
            (restrictSignal inst.signal (arrivedSet σ t))
        else 0) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    let ℓ := t - 1
    have hℓ_lt : ℓ < n := by omega
    have ht_eq : ℓ + 1 = t := by omega
    have hkℓ : k ≤ ℓ := by omega
    have hℓ_pos : 0 < ℓ := by omega
    have ht_pos : 0 < t := by omega
    have hn_pos : 0 < n := by omega
    -- Rewrite `expectPerm` by splitting on `A = arrivedSet σ t` and `i = σ ⟨ℓ, hℓ_lt⟩ ∈ A`.
    rw [expectPerm_eq_avg, sum_perm_eq_sum_powersetCard ht.2]
    have hcard_perm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [hcard_perm]
    -- Bound the inner fiber sum for each `A` of size `t`.
    have hfiber : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ((k : ℝ) / (ℓ : ℝ)) * ((ℓ.factorial : ℝ) * ((n - t).factorial : ℝ)) *
          ∑ i ∈ A, inst.val i (optAlloc.bundle i) (restrictSignal inst.signal A) ≤
        ∑ σ ∈ permsWithPrefix A t,
          (if h : t - 1 < n then
            inst.val (σ ⟨t - 1, h⟩) (secretaryStepBundle inst oracle k σ ⟨t - 1, h⟩)
              (restrictSignal inst.signal (arrivedSet σ t))
          else 0) := by
      intro A hA
      have hAcard : A.card = t := (Finset.mem_powersetCard.1 hA).2
      rw [← ht_eq]
      simp only [Nat.add_sub_cancel]
      rw [sum_permsWithPrefix_succ_split A hℓ_lt]
      let O := oracle A (inst.valOn A) Finset.univ
      have hO_opt : IsOptimalAllocation A (inst.valOn A) Finset.univ O :=
        horacle A (inst.valOn A) Finset.univ
      -- For each `i ∈ A`, apply `sum_permsWithPrefix_fix_next` and `lem_xos_items_prob`!
      have hper_i : ∀ i ∈ A,
          ((k : ℝ) / (ℓ : ℝ)) * ((ℓ.factorial : ℝ) * ((n - t).factorial : ℝ)) *
            inst.val i (O.bundle i) (restrictSignal inst.signal A) ≤
          ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ).filter (fun σ => σ ⟨ℓ, hℓ_lt⟩ = i),
            (if h : ℓ < n then
              inst.val (σ ⟨ℓ, h⟩) (secretaryStepBundle inst oracle k σ ⟨ℓ, h⟩)
                (restrictSignal inst.signal (arrivedSet σ (ℓ + 1)))
            else 0) := by
        intro i hiA
        have hcongr : ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ).filter (fun σ => σ ⟨ℓ, hℓ_lt⟩ = i),
            (if h : ℓ < n then
              inst.val (σ ⟨ℓ, h⟩) (secretaryStepBundle inst oracle k σ ⟨ℓ, h⟩)
                (restrictSignal inst.signal (arrivedSet σ (ℓ + 1)))
            else 0) =
            ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ).filter (fun σ => σ ⟨ℓ, hℓ_lt⟩ = i),
              inst.val i (O.bundle i ∩ secretaryRemaining inst oracle k σ ℓ)
                (restrictSignal inst.signal A) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [Finset.mem_filter, mem_permsWithPrefix_iff] at hσ
          have harr : arrivedSet σ (ℓ + 1) = A := by
            rw [arrivedSet_succ σ hℓ_lt, hσ.2, hσ.1, Finset.insert_erase hiA]
          simp only [hℓ_lt, ↓reduceDIte, secretaryStepBundle, hkℓ, ↓reduceIte, harr, hσ.2, O]
        rw [hcongr]
        have hcard_er : (A.erase i).card = ℓ := by
          rw [Finset.card_erase_of_mem hiA, hAcard]
        have hfix := sum_permsWithPrefix_fix_next (A.erase i) hℓ_lt hcard_er
          (Finset.notMem_erase i A)
          (fun σ => inst.val i (O.bundle i ∩ secretaryRemaining inst oracle k σ ℓ)
            (restrictSignal inst.signal A))
          (fun σ τ hagree => by
            rw [secretaryRemaining_dep_prefix inst oracle k ℓ σ τ hagree])
        have hlem := lem_xos_items_prob inst oracle hkℓ (by omega) (A.erase i) hcard_er
          (O.bundle i)
          (fun X => inst.val_nonneg i X _ (restrictSignal_nonneg inst.signal_nonneg A))
          (hxos_items i _ (restrictSignal_nonneg inst.signal_nonneg A))
        have hcard_pos : (0 : ℝ) < ((permsWithPrefix (A.erase i) ℓ).card : ℝ) := by
          rw [card_permsWithPrefix (A.erase i) hcard_er]
          exact Nat.cast_pos.2 (Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.factorial_pos (n - ℓ)))
        have hlem' : ((k : ℝ) / (ℓ : ℝ)) * ((permsWithPrefix (A.erase i) ℓ).card : ℝ) *
            inst.val i (O.bundle i) (restrictSignal inst.signal A) ≤
            ∑ σ ∈ permsWithPrefix (A.erase i) ℓ,
              inst.val i (O.bundle i ∩ secretaryRemaining inst oracle k σ ℓ)
                (restrictSignal inst.signal A) := by
          have h := mul_le_mul_of_nonneg_left hlem hcard_pos.le
          have hR : ((permsWithPrefix (A.erase i) ℓ).card : ℝ) *
              (((permsWithPrefix (A.erase i) ℓ).card : ℝ)⁻¹ *
                ∑ σ ∈ permsWithPrefix (A.erase i) ℓ,
                  inst.val i (O.bundle i ∩ secretaryRemaining inst oracle k σ ℓ)
                    (restrictSignal inst.signal A)) =
              ∑ σ ∈ permsWithPrefix (A.erase i) ℓ,
                inst.val i (O.bundle i ∩ secretaryRemaining inst oracle k σ ℓ)
                  (restrictSignal inst.signal A) := by
            field_simp [hcard_pos.ne']
          linarith
        rw [card_permsWithPrefix (A.erase i) hcard_er, ← hfix] at hlem'
        have hfact_split : (n - ℓ).factorial = (n - ℓ) * (n - t).factorial := by
          have hsub : n - ℓ = (n - t) + 1 := by omega
          rw [hsub, Nat.factorial_succ]
        have hnl_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hEqL : ((k : ℝ) / (ℓ : ℝ)) * ((ℓ.factorial * (n - ℓ).factorial : ℕ) : ℝ) *
            inst.val i (O.bundle i) (restrictSignal inst.signal A) =
            ((n - ℓ : ℕ) : ℝ) *
              (((k : ℝ) / (ℓ : ℝ)) * ((ℓ.factorial : ℝ) * ((n - t).factorial : ℝ)) *
                inst.val i (O.bundle i) (restrictSignal inst.signal A)) := by
          rw [hfact_split]; push_cast; ring
        rw [hEqL] at hlem'
        exact le_of_mul_le_mul_left hlem' hnl_pos
      have hsum_O : ((k : ℝ) / (ℓ : ℝ)) * ((ℓ.factorial : ℝ) * ((n - t).factorial : ℝ)) *
          welfareOn A (inst.valOn A) O ≤
          ∑ i ∈ A, ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ).filter (fun σ => σ ⟨ℓ, hℓ_lt⟩ = i),
            (if h : ℓ < n then
              inst.val (σ ⟨ℓ, h⟩) (secretaryStepBundle inst oracle k σ ⟨ℓ, h⟩)
                (restrictSignal inst.signal (arrivedSet σ (ℓ + 1)))
            else 0) := by
        rw [welfareOn_eq_sum, Finset.mul_sum]
        exact Finset.sum_le_sum hper_i
      -- Compare `welfareOn A (inst.valOn A) O` with the restriction of `optAlloc` to `A`!
      have hO_ge_opt : ∑ i ∈ A, inst.val i (optAlloc.bundle i) (restrictSignal inst.signal A) ≤
          welfareOn A (inst.valOn A) O := by
        let optA := restrictAllocation optAlloc A Finset.univ
        have hfeas : IsFeasibleOn A Finset.univ optA := restrictAllocation_isFeasibleOn _ _ _
        have hweq : welfareOn A (inst.valOn A) optA =
            ∑ i ∈ A, inst.val i (optAlloc.bundle i) (restrictSignal inst.signal A) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [optA, hi, InterdependentInstance.valOn_apply]
        rw [← hweq]
        exact hO_opt.2 optA hfeas
      have hsub_t : n - (ℓ + 1) = n - t := by omega
      rw [hsub_t]
      exact (mul_le_mul_of_nonneg_left hO_ge_opt (by positivity)).trans hsum_O
    -- Sum `hfiber` over all `t`-subsets `A`, swap sums, and match `alphaVal`!
    have hsum_A := Finset.sum_le_sum hfiber
    rw [← Finset.mul_sum, sum_powersetCard_mem_swap] at hsum_A
    have hswap_alpha : ∑ i : Fin n,
        ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).filter (i ∈ ·),
          inst.val i (optAlloc.bundle i) (restrictSignal inst.signal A) =
        ((n - 1).choose ℓ : ℝ) * ∑ i : Fin n, alphaVal inst optAlloc t i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_powersetCard_filter_mem (by omega) i]
      unfold alphaVal
      have hch_ne : ((n - 1).choose ℓ : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
      change ∑ B ∈ (Finset.univ.erase i).powersetCard ℓ, _ =
        ((n - 1).choose ℓ : ℝ) * (((n - 1).choose ℓ : ℝ)⁻¹ *
          ∑ B ∈ (Finset.univ.erase i).powersetCard ℓ, _)
      field_simp [hch_ne]
    rw [hswap_alpha] at hsum_A
    have hmul_inv := mul_le_mul_of_nonneg_left hsum_A (inv_nonneg.2 (Nat.cast_nonneg n.factorial))
    have hfact_id : (n.factorial : ℝ) =
        (n : ℝ) * ((n - 1).choose ℓ : ℝ) * (ℓ.factorial : ℝ) * ((n - t).factorial : ℝ) := by
      have h1 : (n - 1).choose ℓ * ℓ.factorial * (n - 1 - ℓ).factorial = (n - 1).factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have hsub : n - 1 - ℓ = n - t := by omega
      rw [hsub] at h1
      have h2 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred hn_pos.ne'
      have h3 : n.factorial = n * (n - 1).choose ℓ * ℓ.factorial * (n - t).factorial := by
        calc
          n.factorial = n * (n - 1).factorial := h2.symm
          _ = n * ((n - 1).choose ℓ * ℓ.factorial * (n - t).factorial) := by rw [← h1]
          _ = n * (n - 1).choose ℓ * ℓ.factorial * (n - t).factorial := by ring
      exact_mod_cast h3
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ_pos.ne'
    have hch_ne : ((n - 1).choose ℓ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hf1_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2_ne : ((n - t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hsimp : (n.factorial : ℝ)⁻¹ *
        (((k : ℝ) / (ℓ : ℝ)) * ((ℓ.factorial : ℝ) * ((n - t).factorial : ℝ)) *
          (((n - 1).choose ℓ : ℝ) * ∑ i : Fin n, alphaVal inst optAlloc t i)) =
        ((k : ℝ) / (n : ℝ)) * (1 / (ℓ : ℝ)) * ∑ i : Fin n, alphaVal inst optAlloc t i := by
      rw [hfact_id]
      field_simp [hn_ne, hℓ_ne, hch_ne, hf1_ne, hf2_ne]
    rw [hsimp] at hmul_inv
    exact hmul_inv
  -- Sum `hstep_lb` over `t ∈ Icc (k + 1) n` and swap with `∑ i : Fin n`.
  have htot : ((k : ℝ) / (n : ℝ)) *
      ∑ i : Fin n, ∑ t ∈ Finset.Icc (k + 1) n, alphaVal inst optAlloc t i / ((t - 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.Icc (k + 1) n,
        ((k : ℝ) / (n : ℝ)) * (1 / ((t - 1 : ℕ) : ℝ)) *
          ∑ i : Fin n, alphaVal inst optAlloc t i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htot]
  exact (Finset.sum_le_sum hstep_lb).trans hexp_ge

/-- **Theorem 1 (`thm:secretary-algo-2e`, `main.tex`, lines 392–394)**: for all `n ≥ 3`,
Algorithm 1 (`algo:2e-secretary`, sampling `⌊n / e⌋₊` agents) is a `2e`-approximation in
expectation to the offline optimal allocation whenever valuations are XOS over items and
subadditive over signals, for every valid deterministic optimal-allocation oracle. -/
theorem thm_secretary_algo_2e {n m : ℕ} (hn : 3 ≤ n)
    (inst : InterdependentInstance (Fin n) (Fin m))
    (hxos_items : ∀ i s, IsNonnegSignal s → IsXOSOverItems (fun X => inst.val i X s))
    (hsub_sig : ∀ i X, IsSubadditiveOverSignals (inst.val i X))
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidOptOracle oracle) :
    inst.opt / (2 * Real.exp 1) ≤
      secretaryExpectedWelfare inst oracle (Nat.floor ((n : ℝ) / Real.exp 1)) := by
  let k := Nat.floor ((n : ℝ) / Real.exp 1)
  obtain ⟨hk1, _⟩ := floor_div_exp_bounds hn
  obtain ⟨optAlloc, hopt⟩ :=
    exists_isOptimalAllocation Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ
  have hopt_eq : inst.opt = ∑ i : Fin n, alphaVal inst optAlloc n i := by
    rw [InterdependentInstance.opt_eq, optWelfare_eq_of_isOptimal hopt, welfareOn_eq_sum]
    exact Finset.sum_congr rfl fun i _ => (alphaVal_n inst optAlloc i).symm
  have hcore := secretaryExpectedWelfare_ge_alpha_sum inst hxos_items horacle hk1 optAlloc
  have hper_i : ∀ i : Fin n,
      alphaVal inst optAlloc n i / (2 * Real.exp 1) ≤
        ((k : ℝ) / (n : ℝ)) *
          ∑ t ∈ Finset.Icc (k + 1) n, alphaVal inst optAlloc t i / ((t - 1 : ℕ) : ℝ) := by
    intro i
    by_cases hn5 : n = 5
    · subst hn5
      exact claim_alpha_sum_2e_five
        (fun t _ => alphaVal_nonneg inst optAlloc t i)
        (alphaVal_subadd inst hsub_sig optAlloc i (by omega) (by omega))
        (alphaVal_subadd inst hsub_sig optAlloc i (by omega) (by omega))
        (by simpa using alphaVal_le_n_mul_two inst hsub_sig optAlloc (by omega) i)
    · exact claim_alpha_sum_2e hn hn5
        (fun t _ => alphaVal_nonneg inst optAlloc t i)
        (fun t₁ t₂ h1 h12 h2 => alphaVal_mono inst optAlloc i h1 h12 h2)
        (fun t ht => alphaVal_subadd inst hsub_sig optAlloc i
          (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
  rw [← Finset.sum_div, ← hopt_eq, ← Finset.mul_sum] at hsum
  exact hsum.trans hcore

/-- Single-agent (`n = 1`) case of Theorem 1: Algorithm 1 (`k = ⌊1 / e⌋₊ = 0`) achieves exact
offline optimality, hence `≥ OPT / (2 * e)`. -/
theorem thm_secretary_algo_2e_one {m : ℕ}
    (inst : InterdependentInstance (Fin 1) (Fin m))
    {oracle : IsOptimalOracle (Fin 1) (Fin m)} (horacle : IsValidOptOracle oracle) :
    inst.opt / (2 * Real.exp 1) ≤
      secretaryExpectedWelfare inst oracle (Nat.floor ((1 : ℝ) / Real.exp 1)) := by
  have hk0 : Nat.floor ((1 : ℝ) / Real.exp 1) = 0 := by
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    rw [Nat.floor_eq_zero]
    rw [div_lt_one (Real.exp_pos 1)]; linarith
  rw [hk0]
  have hEq : secretaryExpectedWelfare inst oracle 0 = inst.opt := by
    unfold secretaryExpectedWelfare
    have hconst : ∀ σ : Equiv.Perm (Fin 1),
        welfare (fun i X => inst.val i X inst.signal) (secretaryAlloc inst oracle 0 σ) =
          inst.opt := by
      intro σ
      have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ
      have harr : arrivedSet (1 : Equiv.Perm (Fin 1)) 1 = Finset.univ :=
        arrivedSet_eq_univ 1 le_rfl
      have hO : IsOptimalAllocation Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ
          (oracle Finset.univ (inst.valOn Finset.univ) Finset.univ) := by
        rw [inst.valOn_univ]
        exact horacle Finset.univ _ Finset.univ
      rw [InterdependentInstance.opt_eq, optWelfare_eq_of_isOptimal hO, welfareOn_eq_sum]
      unfold welfare secretaryAlloc secretaryStepBundle secretaryRemaining
      simp [harr]
    simp_rw [hconst]
    exact expectPerm_const inst.opt
  rw [hEq]
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hopt_nn : 0 ≤ inst.opt := inst.opt_nonneg
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Witness for `## Formalization Notes`: at `n = 2` (where `⌊2 / e⌋₊ = 0`), under a valid
minimal-bundle optimal-allocation oracle, Algorithm 1 (`algo:2e-secretary`) fails to be a
`2e`-approximation on a monotone, unit-demand (hence XOS over items), additive-over-signals
(hence subadditive and XOS over signals) 2-agent, 1-item instance. -/
theorem counterexample_secretary_algo_2e_n2 :
    ∃ (inst : InterdependentInstance (Fin 2) (Fin 1))
      (oracle : IsOptimalOracle (Fin 2) (Fin 1)),
      IsValidOptOracle oracle ∧
      (∀ i s, IsNonnegSignal s → IsXOSOverItems (fun X => inst.val i X s)) ∧
      (∀ i X, IsSubadditiveOverSignals (inst.val i X)) ∧
      secretaryExpectedWelfare inst oracle (Nat.floor ((2 : ℝ) / Real.exp 1)) <
        inst.opt / (2 * Real.exp 1) := by
  -- Agent 0 values item 0 at `10 * s 1`; agent 1 values item 0 at `1` (constant); `s = (1, 1)`.
  let v : Fin 2 → Finset (Fin 1) → (Fin 2 → ℝ) → ℝ := fun i X s =>
    if (0 : Fin 1) ∈ X then (if i = 0 then 10 * s 1 else 1) else 0
  let s₀ : Fin 2 → ℝ := fun _ => 1
  let inst : InterdependentInstance (Fin 2) (Fin 1) :=
    { val := v
      signal := s₀
      signal_nonneg := fun _ => by simp [s₀]
      val_nonneg := fun i X s hs => by
        dsimp only [v]; split_ifs
        · linarith [hs 1]
        · norm_num
        · norm_num
      val_mono_bundle := fun i s hs X Y hXY => by
        dsimp only [v]
        by_cases hX : (0 : Fin 1) ∈ X
        · have hY : (0 : Fin 1) ∈ Y := hXY hX
          simp [hX, hY]
        · simp only [hX, ↓reduceIte]
          split_ifs
          · linarith [hs 1]
          · norm_num
          · norm_num
      val_mono_signal := fun i X s s' _ hss' => by
        dsimp only [v]
        split_ifs
        · linarith [hss' 1]
        · exact le_rfl
        · exact le_rfl }
  -- Oracle: always picks an optimal allocation, preferring `emptyAllocation` on `{0}` when
  -- `w 0 {0} ≤ w 0 ∅` (so on `A^1 = {0}` with `s_{0} = (1, 0)`, agent 0 receives `∅`).
  let oracle : IsOptimalOracle (Fin 2) (Fin 1) := fun A w J =>
    if A = {0} ∧ w 0 {0} ≤ w 0 ∅ then emptyAllocation
    else canonicalOptOracle A w J
  have horacle : IsValidOptOracle oracle := by
    intro A w J
    dsimp only [oracle]
    split_ifs with h
    · rcases h with ⟨rfl, hw⟩
      refine ⟨emptyAllocation_isFeasibleOn _ _, fun b hb => ?_⟩
      simp only [welfareOn_eq_sum, Finset.sum_singleton, emptyAllocation_bundle]
      have hsub : b.bundle 0 ⊆ ({0} : Finset (Fin 1)) := Finset.subset_univ _
      rcases Finset.subset_singleton_iff.1 hsub with h0 | h1
      · rw [h0]
      · rw [h1]; exact hw
    · exact canonicalOptOracle_valid A w J
  refine ⟨inst, oracle, horacle, ?_, ?_, ?_⟩
  · intro i s hs
    apply IsUnitDemand.isXOSOverItems
    refine ⟨fun _ => if i = 0 then 10 * s 1 else 1, fun _ => by split_ifs <;> linarith [hs 1], ?_⟩
    intro X
    dsimp only [inst, v]
    rcases Finset.subset_singleton_iff.1 (Finset.subset_univ X) with rfl | rfl
    · simp
    · rw [unitDemandValuation_singleton, max_eq_left (by split_ifs <;> linarith [hs 1])]
      simp
  · intro i X s hs S
    dsimp only [inst, v]
    by_cases hX : (0 : Fin 1) ∈ X
    · simp only [hX, ↓reduceIte]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h1]
      · simp [hi]
    · simp [hX]
  · have hk0 : Nat.floor ((2 : ℝ) / Real.exp 1) = 0 := by
      have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      rw [Nat.floor_eq_zero, div_lt_one (Real.exp_pos 1)]; linarith
    rw [hk0]
    -- `OPT ≥ 10` (give item 0 to agent 0).
    have hopt_ge : (10 : ℝ) ≤ inst.opt := by
      let a0 : Allocation (Fin 2) (Fin 1) :=
        { bundle := fun i => if i = 0 then {0} else ∅
          disjoint := fun i j hij => by
            dsimp only [Function.onFun]
            fin_cases i <;> fin_cases j <;> simp_all }
      have hfeas : IsFeasibleOn Finset.univ Finset.univ a0 :=
        ⟨fun _ _ => Finset.subset_univ _, fun _ h => (h (Finset.mem_univ _)).elim⟩
      have hw : welfareOn Finset.univ (fun i X => inst.val i X inst.signal) a0 = 10 := by
        rw [welfareOn_eq_sum, Fin.sum_univ_two]
        simp [a0, inst, v, s₀]
      rw [← hw, InterdependentInstance.opt_eq]
      exact welfareOn_le_optWelfare hfeas
    -- Evaluate `secretaryExpectedWelfare` over the 2 permutations of `Fin 2`: `1` and `swap 0 1`.
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    -- For `σ = 1`: at step 0, `A^1 = {0}`, agent 0 gets `∅`; at step 1, `A^2 = univ`,
    -- unique optimal gives `{0}` to agent 0 (value 10 > 1), so agent 1 gets `∅`! Total = 0!
    have hval1 : welfare (fun i X => inst.val i X inst.signal)
        (secretaryAlloc inst oracle 0 (1 : Equiv.Perm (Fin 2))) = 0 := by
      have ha1 : arrivedSet (1 : Equiv.Perm (Fin 2)) 1 = {0} := by decide
      have ha2 : arrivedSet (1 : Equiv.Perm (Fin 2)) 2 = Finset.univ := by decide
      have hb0 : secretaryStepBundle inst oracle 0 1 0 = ∅ := by
        simp [secretaryStepBundle, ha1, oracle, inst, InterdependentInstance.valOn_apply, v,
          emptyAllocation_bundle]
      have hO2_1 : (oracle Finset.univ (inst.valOn Finset.univ) Finset.univ).bundle 1 = ∅ := by
        have hopt2 := horacle Finset.univ (inst.valOn Finset.univ) Finset.univ
        let O2 := oracle Finset.univ (inst.valOn Finset.univ) Finset.univ
        change O2.bundle 1 = ∅
        by_contra hne_emp
        have hmem1 : (0 : Fin 1) ∈ O2.bundle 1 := by
          rcases Finset.subset_singleton_iff.1 (Finset.subset_univ (O2.bundle 1)) with h | h
          · exact (hne_emp h).elim
          · rw [h]; exact Finset.mem_singleton_self 0
        have hnot0 : (0 : Fin 1) ∉ O2.bundle 0 :=
          Finset.disjoint_right.1 (O2.disjoint (by decide : (0 : Fin 2) ≠ 1)) hmem1
        have hwO2 : welfareOn Finset.univ (inst.valOn Finset.univ) O2 = 1 := by
          rw [welfareOn_eq_sum, Fin.sum_univ_two]
          simp [InterdependentInstance.valOn_apply, inst, v, s₀, hnot0, hmem1]
        let a0 : Allocation (Fin 2) (Fin 1) :=
          { bundle := fun i => if i = 0 then {0} else ∅
            disjoint := fun i j hij => by
              dsimp only [Function.onFun]
              fin_cases i <;> fin_cases j <;> simp_all }
        have hwa0 : welfareOn Finset.univ (inst.valOn Finset.univ) a0 = 10 := by
          rw [welfareOn_eq_sum, Fin.sum_univ_two]
          simp [a0, InterdependentInstance.valOn_apply, inst, v, s₀]
        have hfeas0 : IsFeasibleOn Finset.univ Finset.univ a0 :=
          ⟨fun _ _ => Finset.subset_univ _, fun _ h => (h (Finset.mem_univ _)).elim⟩
        have hle := hopt2.2 a0 hfeas0
        linarith
      have hb1 : secretaryStepBundle inst oracle 0 1 1 = ∅ := by
        dsimp only [secretaryStepBundle]
        rw [show ((1 : Fin 2) : ℕ) + 1 = 2 from rfl, show ((1 : Fin 2) : ℕ) = 1 from rfl, ha2]
        simp only [Nat.zero_le, ↓reduceIte, Equiv.Perm.one_apply, hO2_1, Finset.empty_inter]
      rw [welfare, Fin.sum_univ_two]
      dsimp only [secretaryAlloc]
      have h10 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := rfl
      have h11 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := rfl
      rw [h10, h11, hb0, hb1]
      simp [inst, v]
    -- For `σ = swap 0 1`: at step 0, `A^1 = {1}`, agent 1 gets `{0}` (value 1); at step 1,
    -- `J^2 = ∅`, so agent 0 gets `∅`. Total welfare ≤ 1.
    have hval2 : welfare (fun i X => inst.val i X inst.signal)
        (secretaryAlloc inst oracle 0 (Equiv.swap (0 : Fin 2) 1)) ≤ 1 := by
      let σ := Equiv.swap (0 : Fin 2) 1
      have ha1 : arrivedSet σ 1 = {1} := by decide
      have hO1_1 : (oracle {1} (inst.valOn {1}) Finset.univ).bundle 1 = {0} := by
        have hopt1 := horacle {1} (inst.valOn {1}) Finset.univ
        let O1 := oracle {1} (inst.valOn {1}) Finset.univ
        change O1.bundle 1 = {0}
        rcases Finset.subset_singleton_iff.1 (Finset.subset_univ (O1.bundle 1)) with hemp | hsing
        · let a1 : Allocation (Fin 2) (Fin 1) :=
            { bundle := fun i => if i = 1 then {0} else ∅
              disjoint := fun i j hij => by
                dsimp only [Function.onFun]
                fin_cases i <;> fin_cases j <;> simp_all }
          have hfeas : IsFeasibleOn {1} Finset.univ a1 :=
            ⟨fun i _ => Finset.subset_univ _, fun i hi => by
              fin_cases i <;> simp_all [a1]⟩
          have hle := hopt1.2 a1 hfeas
          have hL : welfareOn {1} (inst.valOn {1}) a1 = 1 := by
            simp [welfareOn_eq_sum, a1, InterdependentInstance.valOn_apply, inst, v]
          have hR : welfareOn {1} (inst.valOn {1}) O1 = 0 := by
            rw [welfareOn_eq_sum, Finset.sum_singleton, hemp]
            simp [InterdependentInstance.valOn_apply, inst, v]
          linarith
        · exact hsing
      have hrem1 : secretaryRemaining inst oracle 0 σ 1 = ∅ := by
        have hσ0 : σ ⟨0, by omega⟩ = 1 := by decide
        have hcond : 0 < 2 ∧ 0 ≤ 0 := ⟨by omega, le_rfl⟩
        dsimp only [secretaryRemaining]
        rw [dite_eq_left_of_eq_true (eq_true hcond), ha1, hσ0, hO1_1]
        simp
      have hb1 : secretaryStepBundle inst oracle 0 σ 1 = ∅ := by
        simp [secretaryStepBundle, hrem1]
      have hsym0 : σ.symm 0 = 1 := by decide
      have hsym1 : σ.symm 1 = 0 := by decide
      change welfare (fun i X => inst.val i X inst.signal) (secretaryAlloc inst oracle 0 σ) ≤ 1
      rw [welfare, Fin.sum_univ_two]
      dsimp only [secretaryAlloc]
      rw [hsym0, hsym1, hb1]
      have h0 : inst.val 0 ∅ inst.signal = 0 := by simp [inst, v]
      have h1 : inst.val 1 (secretaryStepBundle inst oracle 0 σ 0) inst.signal ≤ 1 := by
        dsimp only [inst, v]
        split_ifs with hmem h10
        · exact (by decide : (1 : Fin 2) ≠ 0) h10 |>.elim
        · norm_num
        · norm_num
      linarith
    have hexp_le : secretaryExpectedWelfare inst oracle 0 ≤ 1 / 2 := by
      unfold secretaryExpectedWelfare
      rw [expectPerm_eq_avg, hcard, huniv, Finset.sum_pair hne, hval1]
      norm_num
      linarith
    have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hgt : (1 / 2 : ℝ) < 10 / (2 * Real.exp 1) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hdiv : 10 / (2 * Real.exp 1) ≤ inst.opt / (2 * Real.exp 1) :=
      div_le_div_of_nonneg_right hopt_ge (by positivity)
    linarith

/-- **Theorem 2 (`thm:secretary-algo-XOSoS`, `main.tex`, lines 500–502)**: for all `n ≥ 1`,
Algorithm 2 (`algo:4-secretary`, sampling `⌊n / 2⌋` agents) is a `4`-approximation in expectation
to the offline optimal allocation whenever valuations are XOS over items and XOS over signals,
for every valid deterministic optimal-allocation oracle. -/
theorem thm_secretary_algo_XOSoS {n m : ℕ} [NeZero n]
    (inst : InterdependentInstance (Fin n) (Fin m))
    (hxos_items : ∀ i s, IsNonnegSignal s → IsXOSOverItems (fun X => inst.val i X s))
    (hxos_sig : ∀ i X, IsXOSOverSignals (inst.val i X))
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidOptOracle oracle) :
    inst.opt / 4 ≤ secretaryExpectedWelfare inst oracle (n / 2) := by
  have hn : 1 ≤ n := NeZero.pos n
  rcases eq_or_lt_of_le hn with rfl | hn2
  · -- `n = 1`: `1 / 2 = 0`, exact optimality!
    have hEq : secretaryExpectedWelfare inst oracle 0 = inst.opt := by
      unfold secretaryExpectedWelfare
      have hconst : ∀ σ : Equiv.Perm (Fin 1),
          welfare (fun i X => inst.val i X inst.signal) (secretaryAlloc inst oracle 0 σ) =
            inst.opt := by
        intro σ
        have hσ : σ = 1 := Subsingleton.elim _ _
        subst hσ
        have harr : arrivedSet (1 : Equiv.Perm (Fin 1)) 1 = Finset.univ :=
          arrivedSet_eq_univ 1 le_rfl
        have hO : IsOptimalAllocation Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ
            (oracle Finset.univ (inst.valOn Finset.univ) Finset.univ) := by
          rw [inst.valOn_univ]
          exact horacle Finset.univ _ Finset.univ
        rw [InterdependentInstance.opt_eq, optWelfare_eq_of_isOptimal hO, welfareOn_eq_sum]
        unfold welfare secretaryAlloc secretaryStepBundle secretaryRemaining
        simp [harr]
      simp_rw [hconst]
      exact expectPerm_const inst.opt
    rw [show (1 : ℕ) / 2 = 0 from rfl, hEq]
    linarith [inst.opt_nonneg]
  · -- `n ≥ 2`: `k = n / 2 ≥ 1`.
    let k := n / 2
    have hk1 : 1 ≤ k := by omega
    obtain ⟨optAlloc, hopt⟩ :=
      exists_isOptimalAllocation Finset.univ (fun i X => inst.val i X inst.signal) Finset.univ
    have hopt_eq : inst.opt = ∑ i : Fin n, inst.val i (optAlloc.bundle i) inst.signal := by
      rw [InterdependentInstance.opt_eq, optWelfare_eq_of_isOptimal hopt, welfareOn_eq_sum]
    have hcore := secretaryExpectedWelfare_ge_alpha_sum inst hxos_items horacle hk1 optAlloc
    -- By XOS over signals on the uniform distribution over `t`-subsets containing `i`:
    -- `α_t(i) ≥ ((t - 1) / (n - 1)) * OPT_i` (`main.tex`, line 514)!
    have halpha_lb : ∀ (i : Fin n) (t : ℕ), k + 1 ≤ t → t ≤ n →
        (((t - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * inst.val i (optAlloc.bundle i) inst.signal ≤
          alphaVal inst optAlloc t i := by
      intro i t ht1 htn
      let S := ((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun A => i ∈ A)
      have hS_card : S.card = (n - 1).choose (t - 1) := card_powersetCard_filter_mem (by omega) i
      have hS_ne : S.Nonempty := by
        rw [← Finset.card_pos, hS_card]
        exact Nat.choose_pos (by omega)
      let μ := Cslib.Probability.PMF.uniformOfFinset S hS_ne
      have hprob := uniformSubsetContaining_prob_ge hn2 (by omega : 1 ≤ t) htn i
      have hxos := (hxos_sig i (optAlloc.bundle i)).mul_le_expect inst.signal_nonneg
        (inst.val_nonneg i _ _ inst.signal_nonneg) μ hprob
      have hexpect : ∑ X : Finset (Fin n),
          (μ X).toReal * inst.val i (optAlloc.bundle i) (restrictSignal inst.signal X) =
          alphaVal inst optAlloc t i := by
        have hterm : ∀ X : Finset (Fin n),
            (μ X).toReal * inst.val i (optAlloc.bundle i) (restrictSignal inst.signal X) =
              if X ∈ S then
                (S.card : ℝ)⁻¹ * inst.val i (optAlloc.bundle i) (restrictSignal inst.signal X)
              else 0 := by
          intro X
          rw [Cslib.Probability.PMF.uniformOfFinset_apply]
          split_ifs
          · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · simp
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum,
          hS_card, sum_powersetCard_filter_mem (by omega) i]
        rfl
      rw [hexpect] at hxos
      linarith
    -- Plug into `hcore`: each term `α_t(i) / (t - 1) ≥ OPT_i / (n - 1)`!
    have hinner : ∀ i : Fin n,
        (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * inst.val i (optAlloc.bundle i) inst.signal ≤
          ∑ t ∈ Finset.Icc (k + 1) n, alphaVal inst optAlloc t i / ((t - 1 : ℕ) : ℝ) := by
      intro i
      have hterm : ∀ t ∈ Finset.Icc (k + 1) n,
          inst.val i (optAlloc.bundle i) inst.signal / ((n - 1 : ℕ) : ℝ) ≤
            alphaVal inst optAlloc t i / ((t - 1 : ℕ) : ℝ) := by
        intro t ht
        rw [Finset.mem_Icc] at ht
        have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have h := div_le_div_of_nonneg_right (halpha_lb i t ht.1 ht.2) htm1_pos.le
        have hcancel : (((t - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            inst.val i (optAlloc.bundle i) inst.signal / ((t - 1 : ℕ) : ℝ) =
            inst.val i (optAlloc.bundle i) inst.signal / ((n - 1 : ℕ) : ℝ) := by
          field_simp [htm1_pos.ne']
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
      have hcard_eq : n + 1 - (k + 1) = n - k := by omega
      rw [hcard_eq] at hsum
      have heq : ((n - k : ℕ) : ℝ) *
          (inst.val i (optAlloc.bundle i) inst.signal / ((n - 1 : ℕ) : ℝ)) =
          (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * inst.val i (optAlloc.bundle i) inst.signal := by
        ring
      linarith
    have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hinner i
    rw [← Finset.mul_sum, ← hopt_eq] at hsum_all
    have hmul := mul_le_mul_of_nonneg_left hsum_all
      (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n))
    -- Finally show `1 / 4 ≤ (k / n) * ((n - k) / (n - 1))` for `k = n / 2` and `n ≥ 2`!
    have hratio : (1 / 4 : ℝ) ≤
        ((k : ℝ) / (n : ℝ)) * (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (mul_pos hn_pos hnm1_pos)]
      have hnat : n * (n - 1) ≤ 4 * (k * (n - k)) := by
        rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
        · have hk_eq : k = r := by omega
          rw [hk_eq]
          have h1 : 2 * r - r = r := by omega
          rw [h1]
          have hle : 2 * r - 1 ≤ 2 * r := Nat.sub_le _ _
          nlinarith
        · have hk_eq : k = r := by omega
          rw [hk_eq]
          have h1 : 2 * r + 1 - r = r + 1 := by omega
          have h2 : 2 * r + 1 - 1 = 2 * r := by omega
          rw [h1, h2]
          nlinarith
      have hr : ((n * (n - 1) : ℕ) : ℝ) ≤ ((4 * (k * (n - k)) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hr
      linarith
    have hopt_nn : 0 ≤ inst.opt := inst.opt_nonneg
    have hfinal : inst.opt / 4 ≤
        ((k : ℝ) / (n : ℝ)) * ((((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * inst.opt) := by
      have : inst.opt / 4 = (1 / 4 : ℝ) * inst.opt := by ring
      rw [this, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hratio hopt_nn
    exact hfinal.trans (hmul.trans hcore)

end OnlineSecretary

end Papers.arxiv_2507_23500
