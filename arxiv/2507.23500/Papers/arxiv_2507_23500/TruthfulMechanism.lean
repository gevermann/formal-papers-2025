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

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2507_23500.Defs
public import Papers.arxiv_2507_23500.PermutationProb

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Truthful Mechanism and Lemma 3 (Universal Truthfulness)

This module formalizes Section 4.1 (Incentive Compatibility Preliminaries, Definition 5), the
literal `Rei19-Allocation-Subroutine` (`main.tex`, lines 587–596), Algorithm 4
(`alg:secretary-mechanism`, lines 608–634), and **Lemma 3** (`lem:truthful`, lines 638–668) of
Feldman, Mauras, Mohan, and Reiffenhäuser, *Online Combinatorial Allocation with Interdependent
Values* (`arXiv:2507.23500`).

## Main definitions

* `Papers.arxiv_2507_23500.DeterministicMechanism`, `IsEPIC`, `IsIR`, `HasNonnegPayments`,
  `IsUniversallyTruthful`: incentive compatibility definitions (Section 4.1, Definition 5).
* `Papers.arxiv_2507_23500.IsLocalMatchingOracle`, `canonicalLocalMatchingOracle`: optimal
  matching oracles depending only on valuations restricted to the queried agent and item subsets.
* `Papers.arxiv_2507_23500.twoPhaseRei19Remaining`, `twoPhaseRei19Alloc`: unified literal
  implementation of `Rei19-Allocation-Subroutine` (`k₁ = 0`) and Algorithm 4.
* `Papers.arxiv_2507_23500.rei19ExpectedWelfare`: expected welfare of literal
  `Rei19-Allocation-Subroutine`.
* `Papers.arxiv_2507_23500.alg4Mechanism`, `alg4ExpectedWelfare`: Algorithm 4 allocation rule,
  payment rule, and expected social welfare.

## Main results

* `Papers.arxiv_2507_23500.lem_truthful`: **Lemma 3** (`lem:truthful`, lines 638–668): Algorithm
  4 is universally truthful under separability and a local optimal-matching oracle.
* `Papers.arxiv_2507_23500.alg4_isIR`, `alg4_hasNonnegPayments`: ex-post individual rationality
  and nonnegative payments for Algorithm 4.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset
open Cslib.GameTheory.CombinatorialAuction

section IncentiveCompatibility

variable {N M : Type*}

/-- A deterministic allocation and payment mechanism mapping nonnegative signal profiles to an
allocation and per-agent payments (`main.tex`, Section 4.1, lines 554–558). -/
structure DeterministicMechanism (N M : Type*) where
  /-- Allocation rule `x(s)`. -/
  alloc : (N → ℝ) → Allocation N M
  /-- Payment rule `p_i(s)`. -/
  pay : (N → ℝ) → N → ℝ

/-- **Definition 5 (EPIC, `main.tex`, lines 560–563)**: a deterministic mechanism `(x, p)` is
*ex-post incentive compatible* if truth-telling maximizes each agent's quasilinear utility for
every nonnegative signal profile `s` and every nonnegative misreport `s'_i`. -/
@[expose] def IsEPIC [DecidableEq N] (v : N → Finset M → (N → ℝ) → ℝ)
    (mech : DeterministicMechanism N M) : Prop :=
  ∀ (i : N) (s : N → ℝ) (s'_i : ℝ), IsNonnegSignal s → 0 ≤ s'_i →
    let s' := Function.update s i s'_i
    v i ((mech.alloc s').bundle i) s - mech.pay s' i ≤
      v i ((mech.alloc s).bundle i) s - mech.pay s i

/-- Ex-post individual rationality: every truthful agent receives nonnegative utility. -/
@[expose] def IsIR (v : N → Finset M → (N → ℝ) → ℝ)
    (mech : DeterministicMechanism N M) : Prop :=
  ∀ (i : N) (s : N → ℝ), IsNonnegSignal s →
    0 ≤ v i ((mech.alloc s).bundle i) s - mech.pay s i

/-- Nonnegative payments (`main.tex`, Section 4.1, line 558): `p_i(s) ≥ 0`. -/
@[expose] def HasNonnegPayments (mech : DeterministicMechanism N M) : Prop :=
  ∀ (i : N) (s : N → ℝ), IsNonnegSignal s → 0 ≤ mech.pay s i

/-- **Universal Truthfulness (`main.tex`, Section 4.1, line 565)**: a randomized mechanism given by
a distribution `D` over deterministic mechanisms is *universally truthful* (randomized EPIC) if
every realization in the support of `D` is deterministic EPIC. -/
@[expose] def IsUniversallyTruthful [DecidableEq N] {Ω : Type*}
    (v : N → Finset M → (N → ℝ) → ℝ) (D : PMF Ω)
    (mech : Ω → DeterministicMechanism N M) : Prop :=
  ∀ ω, ω ∈ D.support → IsEPIC v (mech ω)

/-- A deterministic optimal-matching oracle is *local* if it returns an optimal matching on
`(A, w, J)` depending only on the values `w i B` for `i ∈ A` and `B ⊆ J`. -/
@[expose] def IsLocalMatchingOracle {N M : Type*} (oracle : IsOptimalOracle N M) : Prop :=
  IsValidMatchingOracle oracle ∧
  ∀ (A : Finset N) (J : Finset M) (w₁ w₂ : N → Finset M → ℝ),
    (∀ i ∈ A, ∀ B ⊆ J, w₁ i B = w₂ i B) → oracle A w₁ J = oracle A w₂ J

/-- Canonical local optimal-matching oracle on finite agent and item sets, obtained by masking
valuation weights outside `(A, J)` before selecting an optimal matching. -/
noncomputable def canonicalLocalMatchingOracle [Finite N] [Finite M]
    [DecidableEq N] [DecidableEq M] : IsOptimalOracle N M :=
  fun A w J => canonicalMatchingOracle A (fun i B => if i ∈ A ∧ B ⊆ J then w i B else 0) J

theorem canonicalLocalMatchingOracle_valid [Finite N] [Finite M]
    [DecidableEq N] [DecidableEq M] :
    IsLocalMatchingOracle (canonicalLocalMatchingOracle (N := N) (M := M)) := by
  refine ⟨fun A w J => ?_, fun A J w₁ w₂ h => ?_⟩
  · let wMask : N → Finset M → ℝ := fun i B => if i ∈ A ∧ B ⊆ J then w i B else 0
    have hopt := canonicalMatchingOracle_valid A wMask J
    have hweq : ∀ a : Allocation N M, IsMatchingOn A J a → welfareOn A wMask a = welfareOn A w a :=
      fun a ha => Finset.sum_congr rfl fun i hi => by simp [wMask, hi, ha.1.1 i hi]
    refine ⟨hopt.1, fun b hb => ?_⟩
    dsimp only [canonicalLocalMatchingOracle]
    rw [← hweq _ hopt.1, ← hweq b hb]
    exact hopt.2 b hb
  · dsimp only [canonicalLocalMatchingOracle]
    congr 1
    funext i B
    by_cases hi : i ∈ A ∧ B ⊆ J
    · simp [hi, h i hi.1 B hi.2]
    · simp [hi]

theorem optMatchingWelfare_mono_agents [Finite N] [Finite M]
    {A₁ A₂ : Finset N} (hA : A₁ ⊆ A₂) {w : N → Finset M → ℝ}
    (hw0 : ∀ i ∈ A₂, 0 ≤ w i ∅) (J : Finset M) :
    optMatchingWelfare A₁ w J ≤ optMatchingWelfare A₂ w J := by
  classical
  let a := (exists_isOptimalMatching A₁ w J).choose
  have ha : IsMatchingOn A₁ J a := (exists_isOptimalMatching A₁ w J).choose_spec.1
  have hmatch : IsMatchingOn A₂ J a := by
    refine ⟨⟨fun i hi => ?_, fun i hi => ha.1.2 i (fun h => hi (hA h))⟩, ha.2⟩
    by_cases hi1 : i ∈ A₁
    · exact ha.1.1 i hi1
    · rw [ha.1.2 i hi1]; exact Finset.empty_subset J
  have hsum : welfareOn A₁ w a ≤ welfareOn A₂ w a := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hA fun i hi2 hi1 => ?_
    rw [ha.1.2 i hi1]
    exact hw0 i hi2
  rw [optMatchingWelfare_eq_of_isOptimal (exists_isOptimalMatching A₁ w J).choose_spec]
  exact hsum.trans (welfareOn_le_optMatchingWelfare hmatch)

end IncentiveCompatibility

section LiteralRei19AndAlgorithm4

variable {n m : ℕ}

/-- The post-first-sample arrived set `\hat A^t = {i_{k_1 + 1}, ..., i_t}` (`main.tex`, line 624):
agents arriving in positions `k₁, ..., t - 1`. -/
@[expose] def hatArrivedSet (σ : Equiv.Perm (Fin n)) (k₁ t : ℕ) : Finset (Fin n) :=
  arrivedSet σ t \ arrivedSet σ k₁

theorem mem_hatArrivedSet_iff {σ : Equiv.Perm (Fin n)} {k₁ t : ℕ} {a : Fin n} :
    a ∈ hatArrivedSet σ k₁ t ↔ k₁ ≤ (σ.symm a).1 ∧ (σ.symm a).1 < t := by
  simp only [hatArrivedSet, Finset.mem_sdiff, mem_arrivedSet_iff]
  omega

theorem notMem_hatArrivedSet_at (σ : Equiv.Perm (Fin n)) (k₁ : ℕ) {r : ℕ} (hr : r < n) :
    σ ⟨r, hr⟩ ∉ hatArrivedSet σ k₁ r := by
  rw [mem_hatArrivedSet_iff]
  simp

theorem hatArrivedSet_succ (σ : Equiv.Perm (Fin n)) {k₁ r : ℕ} (hk : k₁ ≤ r) (hr : r < n) :
    hatArrivedSet σ k₁ (r + 1) = insert (σ ⟨r, hr⟩) (hatArrivedSet σ k₁ r) := by
  ext a
  simp only [mem_hatArrivedSet_iff, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with hlt | heq
    · exact Or.inr ⟨h1, hlt⟩
    · left
      have hsym : σ.symm a = ⟨r, hr⟩ := Fin.ext heq
      rw [← hsym, σ.apply_symm_apply]
  · rintro (rfl | ⟨h1, h2⟩)
    · simp [hk]
    · exact ⟨h1, Nat.lt_succ_of_lt h2⟩

theorem hatArrivedSet_erase_last (σ : Equiv.Perm (Fin n)) {k₁ r : ℕ} (hk : k₁ ≤ r) (hr : r < n) :
    (hatArrivedSet σ k₁ (r + 1)).erase (σ ⟨r, hr⟩) = hatArrivedSet σ k₁ r := by
  rw [hatArrivedSet_succ σ hk hr, Finset.erase_insert (notMem_hatArrivedSet_at σ k₁ hr)]

theorem hatArrivedSet_zero_left (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    hatArrivedSet σ 0 t = arrivedSet σ t := by
  simp [hatArrivedSet]

/-- Proxy valuation profile `w_i(X) = v_i(X, s_{\hat A ∪ {i}})` parameterized by an arbitrary
reported signal profile `s` (`main.tex`, Algorithm 4, line 615). -/
@[expose] def proxyValOf (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (s : Fin n → ℝ) (Ahat : Finset (Fin n)) : Fin n → Finset (Fin m) → ℝ :=
  fun i X => v i X (restrictSignal s (insert i Ahat))

/-- Remaining available items `J^{r+1}` after `r` steps of the literal two-phase `Rei19` online
matching procedure (`main.tex`, lines 587–596 for `k₁ = 0` and Algorithm 4 lines 608–627 for
`k₁ = ⌊n / 2⌋`, `k₂ = ⌊n / (2 * e)⌋₊`). -/
@[expose] def twoPhaseRei19Remaining (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) :
    ℕ → Finset (Fin m)
  | 0 => Finset.univ
  | r + 1 =>
    let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r
    if h : r < n ∧ k₁ + k₂ ≤ r then
      let A := hatArrivedSet σ k₁ (r + 1)
      let O := oracle A w J
      J \ O.bundle (σ ⟨r, h.1⟩)
    else J

@[simp] theorem twoPhaseRei19Remaining_zero (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) :
    twoPhaseRei19Remaining w oracle k₁ k₂ σ 0 = Finset.univ :=
  rfl

theorem twoPhaseRei19Remaining_succ_of_active (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n))
    {r : ℕ} (hrn : r < n) (hrk : k₁ + k₂ ≤ r) :
    twoPhaseRei19Remaining w oracle k₁ k₂ σ (r + 1) =
      twoPhaseRei19Remaining w oracle k₁ k₂ σ r \
        (oracle (hatArrivedSet σ k₁ (r + 1)) w
          (twoPhaseRei19Remaining w oracle k₁ k₂ σ r)).bundle (σ ⟨r, hrn⟩) := by
  dsimp only [twoPhaseRei19Remaining]
  have hcond : r < n ∧ k₁ + k₂ ≤ r := ⟨hrn, hrk⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

theorem twoPhaseRei19Remaining_succ_of_not_active (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n))
    {r : ℕ} (h : ¬ (r < n ∧ k₁ + k₂ ≤ r)) :
    twoPhaseRei19Remaining w oracle k₁ k₂ σ (r + 1) =
      twoPhaseRei19Remaining w oracle k₁ k₂ σ r := by
  dsimp only [twoPhaseRei19Remaining]
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem twoPhaseRei19Remaining_of_le (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n))
    {r : ℕ} (hr : r ≤ k₁ + k₂) :
    twoPhaseRei19Remaining w oracle k₁ k₂ σ r = Finset.univ := by
  induction r with
  | zero => rfl
  | succ r' ih =>
    have hnot : ¬ (r' < n ∧ k₁ + k₂ ≤ r') := by omega
    dsimp only [twoPhaseRei19Remaining]
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    exact ih (by omega)

theorem twoPhaseRei19Remaining_antitone (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n))
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    twoPhaseRei19Remaining w oracle k₁ k₂ σ r₂ ⊆ twoPhaseRei19Remaining w oracle k₁ k₂ σ r₁ := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := Nat.eq_zero_of_le_zero h
    subst this; exact Finset.Subset.refl _
  | succ r' ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.refl _
    · refine Finset.Subset.trans ?_ (ih (Nat.lt_succ_iff.1 hlt))
      dsimp only [twoPhaseRei19Remaining]
      split_ifs
      · exact Finset.sdiff_subset
      · exact Finset.Subset.refl _

/-- Bundle `B^{r+1}` allocated to agent `σ r` at 0-indexed step `r` by the literal two-phase
`Rei19` procedure. -/
@[expose] def twoPhaseRei19StepBundle (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n))
    (r : Fin n) : Finset (Fin m) :=
  if k₁ + k₂ ≤ r.1 then
    let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1
    let A := hatArrivedSet σ k₁ (r.1 + 1)
    (oracle A w J).bundle (σ r) ∩ J
  else ∅

@[simp] theorem twoPhaseRei19StepBundle_of_lt (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n))
    {r : Fin n} (hr : r.1 < k₁ + k₂) :
    twoPhaseRei19StepBundle w oracle k₁ k₂ σ r = ∅ := by
  have hnot : ¬ (k₁ + k₂ ≤ r.1) := by omega
  simp [twoPhaseRei19StepBundle, hnot]

theorem twoPhaseRei19StepBundle_eq_of_valid (w : Fin n → Finset (Fin m) → ℝ)
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidMatchingOracle oracle)
    (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) {r : Fin n} (hr : k₁ + k₂ ≤ r.1) :
    twoPhaseRei19StepBundle w oracle k₁ k₂ σ r =
      (oracle (hatArrivedSet σ k₁ (r.1 + 1)) w
        (twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1)).bundle (σ r) := by
  dsimp only [twoPhaseRei19StepBundle]
  simp only [hr, ↓reduceIte]
  have hmem : σ r ∈ hatArrivedSet σ k₁ (r.1 + 1) := by
    rw [mem_hatArrivedSet_iff]; simp; omega
  have hsub := (horacle (hatArrivedSet σ k₁ (r.1 + 1)) w
    (twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1)).1.1.1 (σ r) hmem
  exact Finset.inter_eq_left.2 hsub

theorem twoPhaseRei19StepBundle_subset_remaining (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    twoPhaseRei19StepBundle w oracle k₁ k₂ σ r ⊆
      twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1 := by
  dsimp only [twoPhaseRei19StepBundle]
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.empty_subset _

theorem twoPhaseRei19Remaining_succ_disjoint (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    Disjoint (twoPhaseRei19StepBundle w oracle k₁ k₂ σ r)
      (twoPhaseRei19Remaining w oracle k₁ k₂ σ (r.1 + 1)) := by
  dsimp only [twoPhaseRei19StepBundle, twoPhaseRei19Remaining]
  by_cases hr : k₁ + k₂ ≤ r.1
  · have hcond : r.1 < n ∧ k₁ + k₂ ≤ r.1 := ⟨r.2, hr⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    simp only [hr, ↓reduceIte]
    exact Finset.disjoint_left.2 fun x hx1 hx2 =>
      (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).1
  · simp only [hr, ↓reduceIte]
    exact Finset.disjoint_empty_left _

/-- Complete feasible allocation produced by the literal two-phase `Rei19` procedure. -/
@[expose] def twoPhaseRei19Alloc (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) :
    Allocation (Fin n) (Fin m) where
  bundle := fun i => twoPhaseRei19StepBundle w oracle k₁ k₂ σ (σ.symm i)
  disjoint := by
    intro i₁ i₂ hne
    dsimp only [Function.onFun]
    have hne' : σ.symm i₁ ≠ σ.symm i₂ := fun h => hne (σ.symm.injective h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
    · have hsub := (twoPhaseRei19StepBundle_subset_remaining w oracle k₁ k₂ σ (σ.symm i₂)).trans
        (twoPhaseRei19Remaining_antitone w oracle k₁ k₂ σ hlt)
      exact (twoPhaseRei19Remaining_succ_disjoint w oracle k₁ k₂ σ (σ.symm i₁)).mono_right hsub
    · have hsub := (twoPhaseRei19StepBundle_subset_remaining w oracle k₁ k₂ σ (σ.symm i₁)).trans
        (twoPhaseRei19Remaining_antitone w oracle k₁ k₂ σ hgt)
      exact ((twoPhaseRei19Remaining_succ_disjoint w oracle k₁ k₂ σ
        (σ.symm i₂)).mono_right hsub).symm

theorem twoPhaseRei19Alloc_bundle (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (twoPhaseRei19Alloc w oracle k₁ k₂ σ).bundle i =
      twoPhaseRei19StepBundle w oracle k₁ k₂ σ (σ.symm i) :=
  rfl

theorem twoPhaseRei19Alloc_card_le_one (w : Fin n → Finset (Fin m) → ℝ)
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidMatchingOracle oracle)
    (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((twoPhaseRei19Alloc w oracle k₁ k₂ σ).bundle i).card ≤ 1 := by
  dsimp only [twoPhaseRei19Alloc, twoPhaseRei19StepBundle]
  split_ifs
  · exact (Finset.card_le_card Finset.inter_subset_left).trans ((horacle _ _ _).1.2 _)
  · simp

/-- Literal **`Rei19-Allocation-Subroutine`** (`main.tex`, lines 587–596) for classic
(non-interdependent) weighted bipartite matching: sample `k = ⌊n / e⌋₊` agents, then at each step
`t > k` compute `OPT(A^t, w; J^t)` and allocate `i_t`'s matched item. -/
@[expose] noncomputable def rei19ExpectedWelfare (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) : ℝ :=
  expectPerm fun σ =>
    welfare w (twoPhaseRei19Alloc w oracle 0 (Nat.floor ((n : ℝ) / Real.exp 1)) σ)

theorem rei19ExpectedWelfare_eq_expectPerm (w : Fin n → Finset (Fin m) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) :
    rei19ExpectedWelfare w oracle =
      expectPerm fun σ =>
        welfare w (twoPhaseRei19Alloc w oracle 0 (Nat.floor ((n : ℝ) / Real.exp 1)) σ) :=
  rfl

/-- **Algorithm 4 (`alg:secretary-mechanism`, `main.tex`, lines 608–634)** allocation rule for a
fixed arrival order `σ` and reported signal profile `s`. -/
@[expose] noncomputable def alg4Alloc (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) :
    Allocation (Fin n) (Fin m) :=
  let k₁ := n / 2
  let k₂ := Nat.floor ((n : ℝ) / (2 * Real.exp 1))
  let w := proxyValOf v s (arrivedSet σ k₁)
  twoPhaseRei19Alloc w oracle k₁ k₂ σ

/-- **Algorithm 4 (`alg:secretary-mechanism`, `main.tex`, line 630)** payment rule for separable
valuations `v_i(X, s) = f_i(X, s_i) + g_i(X, s_{-i})`:
`p_t(s) = OPT(\hat A^{t-1}, w; J^t) - OPT_{-i^t}(\hat A^t, w; J^t) + g_{i^t}(B^t, s_{-i^t})`
`- g_{i^t}(B^t, s_{\hat A})` for `t > k₁ + k₂`, and `0` for sample agents. -/
@[expose] noncomputable def alg4Payment (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (g : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (σ : Equiv.Perm (Fin n))
    (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  let k₁ := n / 2
  let k₂ := Nat.floor ((n : ℝ) / (2 * Real.exp 1))
  let r := σ.symm i
  if k₁ + k₂ ≤ r.1 then
    let Ahat := arrivedSet σ k₁
    let w := proxyValOf v s Ahat
    let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1
    let Aprev := hatArrivedSet σ k₁ r.1
    let Acur := hatArrivedSet σ k₁ (r.1 + 1)
    let O := oracle Acur w J
    let B := O.bundle i ∩ J
    optMatchingWelfare Aprev w J - (∑ a ∈ Aprev, w a (O.bundle a)) +
      g i B s - g i B (restrictSignal s Ahat)
  else 0

/-- Deterministic realization of Algorithm 4 (`alg:secretary-mechanism`) for a fixed arrival order
`σ : Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def alg4Mechanism (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (g : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (oracle : IsOptimalOracle (Fin n) (Fin m)) (σ : Equiv.Perm (Fin n)) :
    DeterministicMechanism (Fin n) (Fin m) where
  alloc := alg4Alloc v oracle σ
  pay := alg4Payment v g oracle σ

/-- Expected true social welfare of Algorithm 4 (`alg:secretary-mechanism`) over a uniform random
arrival order `σ : Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def alg4ExpectedWelfare (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) : ℝ :=
  expectPerm fun σ =>
    welfare (fun i X => inst.val i X inst.signal) (alg4Alloc inst.val oracle σ inst.signal)

theorem alg4ExpectedWelfare_eq_expectPerm (inst : InterdependentInstance (Fin n) (Fin m))
    (oracle : IsOptimalOracle (Fin n) (Fin m)) :
    alg4ExpectedWelfare inst oracle =
      expectPerm fun σ =>
        welfare (fun i X => inst.val i X inst.signal)
          (twoPhaseRei19Alloc (proxyValOf inst.val inst.signal (arrivedSet σ (n / 2)))
            oracle (n / 2) (Nat.floor ((n : ℝ) / (2 * Real.exp 1))) σ) :=
  rfl

/-- Key invariance for Lemma 3: if agent `i = σ r` (`r ≥ k₁ + k₂`) unilaterally changes its report
from `s i` to `s'_i`, all proxy valuations of agents in `hatArrivedSet σ k₁ r'` (`r' ≤ r`) and
all remaining item sets `J^{r'}` (`r' ≤ r`) are completely unchanged. -/
private theorem twoPhaseRei19Remaining_indep_after
    (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsLocalMatchingOracle oracle)
    (k₁ k₂ : ℕ) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (i : Fin n) (s'_i : ℝ)
    (hi : k₁ + k₂ ≤ (σ.symm i).1) :
    ∀ r ≤ (σ.symm i).1,
      twoPhaseRei19Remaining (proxyValOf v (Function.update s i s'_i) (arrivedSet σ k₁))
        oracle k₁ k₂ σ r =
      twoPhaseRei19Remaining (proxyValOf v s (arrivedSet σ k₁)) oracle k₁ k₂ σ r := by
  let s' := Function.update s i s'_i
  let Ahat := arrivedSet σ k₁
  have hi_not_Ahat : i ∉ Ahat := by
    rw [mem_arrivedSet_iff]; omega
  have hproxy_eq : ∀ a : Fin n, a ≠ i → ∀ X : Finset (Fin m),
      proxyValOf v s' Ahat a X = proxyValOf v s Ahat a X := by
    intro a ha X
    dsimp only [proxyValOf]
    congr 1
    funext x
    by_cases hx : x ∈ insert a Ahat
    · have hxi : x ≠ i := by
        intro h; subst h
        rcases Finset.mem_insert.1 hx with rfl | hm
        · exact ha rfl
        · exact hi_not_Ahat hm
      simp [hx, s', hxi]
    · simp [hx]
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r' ih =>
    intro hr
    have hprev := ih (by omega)
    dsimp only [twoPhaseRei19Remaining]
    rw [hprev]
    split_ifs with hcond
    · have hor : oracle (hatArrivedSet σ k₁ (r' + 1)) (proxyValOf v s' Ahat)
          (twoPhaseRei19Remaining (proxyValOf v s Ahat) oracle k₁ k₂ σ r') =
          oracle (hatArrivedSet σ k₁ (r' + 1)) (proxyValOf v s Ahat)
            (twoPhaseRei19Remaining (proxyValOf v s Ahat) oracle k₁ k₂ σ r') := by
        apply horacle.2
        intro a ha B _
        have hne : a ≠ i := by
          intro h; subst h
          rw [mem_hatArrivedSet_iff] at ha
          omega
        exact hproxy_eq a hne B
      rw [hor]
    · rfl

/-- **Lemma 3 (`lem:truthful`, `main.tex`, lines 638–668)**: for any separable valuations
`v_i(X, s) = f_i(X, s_i) + g_i(X, s_{-i})` and any local deterministic optimal-matching oracle,
Algorithm 4 (`alg:secretary-mechanism`) is universally truthful (EPIC for every arrival order `σ`
under the uniform permutation distribution). -/
theorem lem_truthful
    (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (f : Fin n → Finset (Fin m) → ℝ → ℝ)
    (g : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (hg_indep : ∀ i X s s', (∀ j ≠ i, s j = s' j) → g i X s = g i X s')
    (hsep : ∀ i X s, IsNonnegSignal s → v i X s = f i X (s i) + g i X s)
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsLocalMatchingOracle oracle) :
    IsUniversallyTruthful v
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)))
      (alg4Mechanism v g oracle) := by
  intro σ _ i s s'_i hs hs'_i
  let k₁ := n / 2
  let k₂ := Nat.floor ((n : ℝ) / (2 * Real.exp 1))
  let s' := Function.update s i s'_i
  let r := σ.symm i
  have hs' : IsNonnegSignal s' := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [s', hs'_i]
    · simp [s', hji, hs j]
  change v i ((alg4Alloc v oracle σ s').bundle i) s - alg4Payment v g oracle σ s' i ≤
    v i ((alg4Alloc v oracle σ s).bundle i) s - alg4Payment v g oracle σ s i
  by_cases hr : k₁ + k₂ ≤ r.1
  · -- Active agent `r ≥ k₁ + k₂`: `J^r` and `w_{-i}` do not depend on `s'_i`.
    let Ahat := arrivedSet σ k₁
    let w := proxyValOf v s Ahat
    let w' := proxyValOf v s' Ahat
    let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1
    let Aprev := hatArrivedSet σ k₁ r.1
    let Acur := hatArrivedSet σ k₁ (r.1 + 1)
    let O := oracle Acur w J
    let O' := oracle Acur w' J
    have hJ_eq : twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1 = J :=
      twoPhaseRei19Remaining_indep_after v horacle k₁ k₂ σ s i s'_i hr r.1 le_rfl
    have hi_not_Ahat : i ∉ Ahat := by
      rw [mem_arrivedSet_iff]; change ¬ r.1 < k₁; omega
    have hw_agree : ∀ a ∈ Aprev, ∀ B : Finset (Fin m), w' a B = w a B := by
      intro a ha B
      have hai : a ≠ i := by
        intro h; subst h
        rw [mem_hatArrivedSet_iff] at ha
        exact Nat.lt_irrefl r.1 ha.2
      dsimp only [w, w', proxyValOf]
      congr 1
      funext x
      by_cases hx : x ∈ insert a Ahat
      · have hxi : x ≠ i := by
          intro h; subst h
          rcases Finset.mem_insert.1 hx with rfl | hm
          · exact hai rfl
          · exact hi_not_Ahat hm
        simp [hx, s', hxi]
      · simp [hx]
    have hopt_prev_eq : optMatchingWelfare Aprev w' J = optMatchingWelfare Aprev w J :=
      optMatchingWelfare_congr_weights Aprev J fun a ha B _ => hw_agree a ha B
    -- Separability identity: `v_i(B, s) - (g_i(B, x) - g_i(B, x_{Ahat})) = w_i(B)`.
    have hsep_cancel : ∀ (B : Finset (Fin m)) (x : Fin n → ℝ),
        (∀ j ≠ i, x j = s j) →
        v i B s - (g i B x - g i B (restrictSignal x Ahat)) = w i B := by
      intro B x hxs
      have h1 : v i B s = f i B (s i) + g i B s := hsep i B s hs
      have h2 : w i B = f i B (s i) + g i B (restrictSignal s (insert i Ahat)) := by
        dsimp only [w, proxyValOf]
        rw [hsep i B _ (restrictSignal_nonneg hs _),
          restrictSignal_apply_of_mem _ (Finset.mem_insert_self i Ahat)]
      have hg1 : g i B x = g i B s := hg_indep i B x s hxs
      have hg2 : g i B (restrictSignal x Ahat) = g i B (restrictSignal s (insert i Ahat)) := by
        apply hg_indep
        intro j hji
        by_cases hj : j ∈ Ahat
        · simp [hj, hxs j hji]
        · simp [hj, hji]
      linarith
    have hxs' : ∀ j ≠ i, s' j = s j := fun j hji => by simp [s', hji]
    have hσr : σ r = i := σ.apply_symm_apply i
    have hr' : n / 2 + Nat.floor ((n : ℝ) / (2 * Real.exp 1)) ≤ (σ.symm i).1 := hr
    have hB_eq : (alg4Alloc v oracle σ s).bundle i = O.bundle i ∩ J := by
      change twoPhaseRei19StepBundle w oracle k₁ k₂ σ r = O.bundle i ∩ J
      dsimp only [twoPhaseRei19StepBundle]
      simp only [hr, ↓reduceIte, hσr]
      rfl
    have hB'_eq : (alg4Alloc v oracle σ s').bundle i = O'.bundle i ∩ J := by
      change twoPhaseRei19StepBundle w' oracle k₁ k₂ σ r = O'.bundle i ∩ J
      dsimp only [twoPhaseRei19StepBundle]
      simp only [hr, ↓reduceIte, hJ_eq, hσr]
      rfl
    have hO_sub : O.bundle i ∩ J = O.bundle i := by
      have hiAcur : i ∈ Acur := by
        rw [mem_hatArrivedSet_iff]; change k₁ ≤ r.1 ∧ r.1 < r.1 + 1; omega
      exact Finset.inter_eq_left.2 ((horacle.1 Acur w J).1.1.1 i hiAcur)
    have hO'_sub : O'.bundle i ∩ J = O'.bundle i := by
      have hiAcur : i ∈ Acur := by
        rw [mem_hatArrivedSet_iff]; change k₁ ≤ r.1 ∧ r.1 < r.1 + 1; omega
      exact Finset.inter_eq_left.2 ((horacle.1 Acur w' J).1.1.1 i hiAcur)
    have hu_true : v i ((alg4Alloc v oracle σ s).bundle i) s - alg4Payment v g oracle σ s i =
        welfareOn Acur w O - optMatchingWelfare Aprev w J := by
      rw [hB_eq, hO_sub]
      dsimp only [alg4Payment]
      simp only [hr', ↓reduceIte]
      change v i (O.bundle i) s -
        (optMatchingWelfare Aprev w J - (∑ a ∈ Aprev, w a (O.bundle a)) +
          g i (O.bundle i ∩ J) s - g i (O.bundle i ∩ J) (restrictSignal s Ahat)) = _
      rw [hO_sub]
      have hsc := hsep_cancel (O.bundle i) s (fun _ _ => rfl)
      have hcur : Acur = insert i Aprev := by
        have h := hatArrivedSet_succ σ (by omega : k₁ ≤ r.1) r.2
        simpa [Acur, Aprev, r] using h
      have hnot : i ∉ Aprev := by
        have h := notMem_hatArrivedSet_at σ k₁ r.2
        simpa [Aprev, r] using h
      have hwO : welfareOn Acur w O = w i (O.bundle i) + ∑ a ∈ Aprev, w a (O.bundle a) := by
        rw [welfareOn_eq_sum, hcur, Finset.sum_insert hnot]
      linarith
    have hu_mis : v i ((alg4Alloc v oracle σ s').bundle i) s - alg4Payment v g oracle σ s' i =
        welfareOn Acur w O' - optMatchingWelfare Aprev w J := by
      rw [hB'_eq, hO'_sub]
      dsimp only [alg4Payment]
      simp only [hr', ↓reduceIte]
      change v i (O'.bundle i) s -
        (optMatchingWelfare Aprev w' (twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1) -
          (∑ a ∈ Aprev, w' a ((oracle Acur w'
            (twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1)).bundle a)) +
          g i ((oracle Acur w' (twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1)).bundle i ∩
            twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1) s' -
          g i ((oracle Acur w' (twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1)).bundle i ∩
            twoPhaseRei19Remaining w' oracle k₁ k₂ σ r.1) (restrictSignal s' Ahat)) = _
      rw [hJ_eq, hopt_prev_eq]
      change v i (O'.bundle i) s -
        (optMatchingWelfare Aprev w J - (∑ a ∈ Aprev, w' a (O'.bundle a)) +
          g i (O'.bundle i ∩ J) s' - g i (O'.bundle i ∩ J) (restrictSignal s' Ahat)) = _
      rw [hO'_sub]
      have hsum_eq : ∑ a ∈ Aprev, w' a (O'.bundle a) = ∑ a ∈ Aprev, w a (O'.bundle a) :=
        Finset.sum_congr rfl fun a ha => hw_agree a ha (O'.bundle a)
      have hsc := hsep_cancel (O'.bundle i) s' hxs'
      have hcur : Acur = insert i Aprev := by
        have h := hatArrivedSet_succ σ (by omega : k₁ ≤ r.1) r.2
        simpa [Acur, Aprev, r] using h
      have hnot : i ∉ Aprev := by
        have h := notMem_hatArrivedSet_at σ k₁ r.2
        simpa [Aprev, r] using h
      have hwO' : welfareOn Acur w O' = w i (O'.bundle i) + ∑ a ∈ Aprev, w a (O'.bundle a) := by
        rw [welfareOn_eq_sum, hcur, Finset.sum_insert hnot]
      linarith
    rw [hu_true, hu_mis]
    have hopt_le : welfareOn Acur w O' ≤ welfareOn Acur w O :=
      (horacle.1 Acur w J).2 O' (horacle.1 Acur w' J).1
    linarith
  · -- Sample agent `r < k₁ + k₂`: gets `∅` and pays `0` regardless of report `s'_i`.
    have hr' : ¬ (n / 2 + Nat.floor ((n : ℝ) / (2 * Real.exp 1)) ≤ (σ.symm i).1) := hr
    have hB : (alg4Alloc v oracle σ s).bundle i = ∅ := by
      change twoPhaseRei19StepBundle _ oracle k₁ k₂ σ r = ∅
      simp [twoPhaseRei19StepBundle, hr]
    have hB' : (alg4Alloc v oracle σ s').bundle i = ∅ := by
      change twoPhaseRei19StepBundle _ oracle k₁ k₂ σ r = ∅
      simp [twoPhaseRei19StepBundle, hr]
    have hp : alg4Payment v g oracle σ s i = 0 := by
      dsimp only [alg4Payment]; simp only [hr', ↓reduceIte]
    have hp' : alg4Payment v g oracle σ s' i = 0 := by
      dsimp only [alg4Payment]; simp only [hr', ↓reduceIte]
    rw [hB, hB', hp, hp']

/-- Algorithm 4 is ex-post individually rational for every arrival order `σ` under nonnegative,
separable valuations and a valid optimal-matching oracle. -/
theorem alg4_isIR
    (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (hv_nn : ∀ i, IsNonnegValuation (v i))
    (f : Fin n → Finset (Fin m) → ℝ → ℝ)
    (g : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (hg_indep : ∀ i X s s', (∀ j ≠ i, s j = s' j) → g i X s = g i X s')
    (hsep : ∀ i X s, IsNonnegSignal s → v i X s = f i X (s i) + g i X s)
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidMatchingOracle oracle)
    (σ : Equiv.Perm (Fin n)) :
    IsIR v (alg4Mechanism v g oracle σ) := by
  intro i s hs
  let k₁ := n / 2
  let k₂ := Nat.floor ((n : ℝ) / (2 * Real.exp 1))
  let r := σ.symm i
  change 0 ≤ v i ((alg4Alloc v oracle σ s).bundle i) s - alg4Payment v g oracle σ s i
  by_cases hr : k₁ + k₂ ≤ r.1
  · let Ahat := arrivedSet σ k₁
    let w := proxyValOf v s Ahat
    let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1
    let Aprev := hatArrivedSet σ k₁ r.1
    let Acur := hatArrivedSet σ k₁ (r.1 + 1)
    let O := oracle Acur w J
    have hiAcur : i ∈ Acur := by
      rw [mem_hatArrivedSet_iff]; change k₁ ≤ r.1 ∧ r.1 < r.1 + 1; omega
    have hO_sub : O.bundle i ∩ J = O.bundle i :=
      Finset.inter_eq_left.2 ((horacle Acur w J).1.1.1 i hiAcur)
    have hσr : σ r = i := σ.apply_symm_apply i
    have hB_eq : (alg4Alloc v oracle σ s).bundle i = O.bundle i := by
      change twoPhaseRei19StepBundle w oracle k₁ k₂ σ r = O.bundle i
      dsimp only [twoPhaseRei19StepBundle]
      simp only [hr, ↓reduceIte, hσr]
      exact hO_sub
    have hsep_cancel : v i (O.bundle i) s -
        (g i (O.bundle i) s - g i (O.bundle i) (restrictSignal s Ahat)) = w i (O.bundle i) := by
      have h1 := hsep i (O.bundle i) s hs
      have h2 : w i (O.bundle i) = f i (O.bundle i) (s i) +
          g i (O.bundle i) (restrictSignal s (insert i Ahat)) := by
        dsimp only [w, proxyValOf]
        rw [hsep i _ _ (restrictSignal_nonneg hs _),
          restrictSignal_apply_of_mem _ (Finset.mem_insert_self i Ahat)]
      have hg2 : g i (O.bundle i) (restrictSignal s Ahat) =
          g i (O.bundle i) (restrictSignal s (insert i Ahat)) := by
        apply hg_indep
        intro j hji
        by_cases hj : j ∈ Ahat <;> simp [hj, hji]
      linarith
    have hcur : Acur = insert i Aprev := by
      have h := hatArrivedSet_succ σ (by omega : k₁ ≤ r.1) r.2
      simpa [Acur, Aprev, r] using h
    have hnot : i ∉ Aprev := by
      have h := notMem_hatArrivedSet_at σ k₁ r.2
      simpa [Aprev, r] using h
    have hwO : welfareOn Acur w O = w i (O.bundle i) + ∑ a ∈ Aprev, w a (O.bundle a) := by
      rw [welfareOn_eq_sum, hcur, Finset.sum_insert hnot]
    have hmono : optMatchingWelfare Aprev w J ≤ optMatchingWelfare Acur w J :=
      optMatchingWelfare_mono_agents (by rw [hcur]; exact Finset.subset_insert i Aprev)
        (fun a _ => hv_nn a ∅ _ (restrictSignal_nonneg hs _)) J
    have hopt_eq : optMatchingWelfare Acur w J = welfareOn Acur w O :=
      optMatchingWelfare_eq_of_isOptimal (horacle Acur w J)
    have hr' : n / 2 + Nat.floor ((n : ℝ) / (2 * Real.exp 1)) ≤ (σ.symm i).1 := hr
    rw [hB_eq]
    dsimp only [alg4Payment]
    simp only [hr', ↓reduceIte]
    change 0 ≤ v i (O.bundle i) s -
      (optMatchingWelfare Aprev w J - (∑ a ∈ Aprev, w a (O.bundle a)) +
        g i (O.bundle i ∩ J) s - g i (O.bundle i ∩ J) (restrictSignal s Ahat))
    rw [hO_sub]
    linarith
  · have hr' : ¬ (n / 2 + Nat.floor ((n : ℝ) / (2 * Real.exp 1)) ≤ (σ.symm i).1) := hr
    have hB : (alg4Alloc v oracle σ s).bundle i = ∅ := by
      change twoPhaseRei19StepBundle _ oracle k₁ k₂ σ r = ∅
      simp [twoPhaseRei19StepBundle, hr]
    have hp : alg4Payment v g oracle σ s i = 0 := by
      dsimp only [alg4Payment]; simp only [hr', ↓reduceIte]
    rw [hB, hp, sub_zero]
    exact hv_nn i ∅ s hs

/-- Algorithm 4 charges nonnegative payments for every arrival order `σ` under signal-monotone,
separable valuations and a valid optimal-matching oracle (`main.tex`, Section 4.1, line 558). -/
theorem alg4_hasNonnegPayments
    (v : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (hv_mono : ∀ i X, IsMonotoneOverSignals (v i X))
    (f : Fin n → Finset (Fin m) → ℝ → ℝ)
    (g : Fin n → Finset (Fin m) → (Fin n → ℝ) → ℝ)
    (hg_indep : ∀ i X s s', (∀ j ≠ i, s j = s' j) → g i X s = g i X s')
    (hsep : ∀ i X s, IsNonnegSignal s → v i X s = f i X (s i) + g i X s)
    {oracle : IsOptimalOracle (Fin n) (Fin m)} (horacle : IsValidMatchingOracle oracle)
    (σ : Equiv.Perm (Fin n)) :
    HasNonnegPayments (alg4Mechanism v g oracle σ) := by
  intro i s hs
  let k₁ := n / 2
  let k₂ := Nat.floor ((n : ℝ) / (2 * Real.exp 1))
  let r := σ.symm i
  change 0 ≤ alg4Payment v g oracle σ s i
  by_cases hr : k₁ + k₂ ≤ r.1
  · let Ahat := arrivedSet σ k₁
    let w := proxyValOf v s Ahat
    let J := twoPhaseRei19Remaining w oracle k₁ k₂ σ r.1
    let Aprev := hatArrivedSet σ k₁ r.1
    let Acur := hatArrivedSet σ k₁ (r.1 + 1)
    let O := oracle Acur w J
    have hiAcur : i ∈ Acur := by
      rw [mem_hatArrivedSet_iff]; change k₁ ≤ r.1 ∧ r.1 < r.1 + 1; omega
    have hO_sub : O.bundle i ∩ J = O.bundle i :=
      Finset.inter_eq_left.2 ((horacle Acur w J).1.1.1 i hiAcur)
    -- Part 1: `∑_{a ∈ Aprev} w a (O.bundle a) ≤ optMatchingWelfare Aprev w J`.
    have hvcg_nn : ∑ a ∈ Aprev, w a (O.bundle a) ≤ optMatchingWelfare Aprev w J := by
      let Oprev := restrictAllocation O Aprev J
      have hmatch : IsMatchingOn Aprev J Oprev :=
        restrictAllocation_isMatchingOn (horacle Acur w J).1 Aprev J
      have hweq : welfareOn Aprev w Oprev = ∑ a ∈ Aprev, w a (O.bundle a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have haCur : a ∈ Acur := by
          rw [mem_hatArrivedSet_iff] at ha ⊢; omega
        have haSub : O.bundle a ⊆ J := (horacle Acur w J).1.1.1 a haCur
        simp [Oprev, ha, Finset.inter_eq_left.2 haSub]
      rw [← hweq]
      exact welfareOn_le_optMatchingWelfare hmatch
    -- Part 2: `g_i(B, s) - g_i(B, s_{Ahat}) = v_i(B, s) - v_i(B, s_{Ahat ∪ {i}}) ≥ 0`.
    have hg_nn : g i (O.bundle i) (restrictSignal s Ahat) ≤ g i (O.bundle i) s := by
      have h1 := hsep i (O.bundle i) s hs
      have h2 := hsep i (O.bundle i) (restrictSignal s (insert i Ahat))
        (restrictSignal_nonneg hs _)
      rw [restrictSignal_apply_of_mem _ (Finset.mem_insert_self i Ahat)] at h2
      have hg2 : g i (O.bundle i) (restrictSignal s Ahat) =
          g i (O.bundle i) (restrictSignal s (insert i Ahat)) := by
        apply hg_indep
        intro j hji
        by_cases hj : j ∈ Ahat <;> simp [hj, hji]
      have hmono := hv_mono i (O.bundle i) (restrictSignal s (insert i Ahat)) s
        (restrictSignal_nonneg hs (insert i Ahat))
        (restrictSignal_le_self hs (insert i Ahat))
      linarith
    have hr' : n / 2 + Nat.floor ((n : ℝ) / (2 * Real.exp 1)) ≤ (σ.symm i).1 := hr
    dsimp only [alg4Payment]
    simp only [hr', ↓reduceIte]
    change 0 ≤ optMatchingWelfare Aprev w J - (∑ a ∈ Aprev, w a (O.bundle a)) +
      g i (O.bundle i ∩ J) s - g i (O.bundle i ∩ J) (restrictSignal s Ahat)
    rw [hO_sub]
    linarith
  · have hr' : ¬ (n / 2 + Nat.floor ((n : ℝ) / (2 * Real.exp 1)) ≤ (σ.symm i).1) := hr
    dsimp only [alg4Payment]; simp only [hr', ↓reduceIte]; exact le_rfl

end LiteralRei19AndAlgorithm4

end Papers.arxiv_2507_23500
