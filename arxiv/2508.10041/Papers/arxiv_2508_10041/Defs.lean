module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mellaerts, "Quantum Prime
   Factorization: A Novel Approach Based on Fermat Method", arXiv:2508.10041,
   https://arxiv.org/abs/2508.10041. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fermat Factorization and Quantum QUBO Formulations

Shared mathematical definitions, carriers, and basic interface lemmas for the formalization of
Julien Mellaerts, *Quantum Prime Factorization: A Novel Approach Based on Fermat Method*
(`arXiv:2508.10041`).

## Main definitions

- `Papers.arxiv_2508_10041.ceilSqrt`: exact integer ceiling square root `⌈√N⌉` (§2.1).
- `Papers.arxiv_2508_10041.IsFermatRep`: difference-of-squares representation `N = x^2 - y^2`
  (§2.1).
- `Papers.arxiv_2508_10041.fermatXMax`, `Papers.arxiv_2508_10041.fermatYMax`: Fermat upper
  bounds parametrized by a factor lower bound `δ_min` (§2.1).
- `Papers.arxiv_2508_10041.fermatParamK`, `Papers.arxiv_2508_10041.IsFermatMod4Candidate`,
  `Papers.arxiv_2508_10041.IsFermatSec3Candidate`: residue filters for Xiang's mod-4 method
  (§2.2) and the proposed 4-fold mod-8 / mod-16 improvement (§3).
- `Papers.arxiv_2508_10041.fermatSearch`, `Papers.arxiv_2508_10041.fermatSearchFiltered`:
  classical and residue-filtered Fermat factorization search algorithms (§2.1–§3).
- `Papers.arxiv_2508_10041.IsingModel`, `Papers.arxiv_2508_10041.QuboModel`,
  `Papers.arxiv_2508_10041.spinToBinary`, `Papers.arxiv_2508_10041.binaryToSpin`: Ising and
  QUBO Hamiltonians and the spin-to-binary bijection (§4).
- `Papers.arxiv_2508_10041.fermatObjective`, `Papers.arxiv_2508_10041.sumOfOddsObjective`,
  `Papers.arxiv_2508_10041.patternObjective`: Fermat optimization objectives for the base
  problem (§4), the sum-of-odds encoding (§4.1), and the binary ending-pattern encoding (§4.2).
-/

public section

namespace Papers.arxiv_2508_10041

/-! ### Classical Fermat Representation and Bounds (§2.1) -/

/-- Exact integer ceiling square root `⌈√N⌉`, agreeing with `Cslib.Crypto.fermatFactor`'s
starting point `if N = 0 then 0 else (N - 1).sqrt + 1`. -/
def ceilSqrt (N : ℕ) : ℕ :=
  if N = 0 then 0 else (N - 1).sqrt + 1

/-- `ceilSqrt 0 = 0`. -/
@[simp]
theorem ceilSqrt_zero : ceilSqrt 0 = 0 := by rfl

/-- Characterization of `ceilSqrt N` for positive `N`. -/
theorem ceilSqrt_of_pos {N : ℕ} (hN : 0 < N) : ceilSqrt N = (N - 1).sqrt + 1 := by
  simp [ceilSqrt, Nat.ne_of_gt hN]

/-- `ceilSqrt N` is the least natural number whose square is at least `N`:
`N ≤ (ceilSqrt N) ^ 2`. -/
theorem le_ceilSqrt_sq (N : ℕ) : N ≤ ceilSqrt N ^ 2 := by
  by_cases hN : N = 0
  · simp [hN]
  · rw [ceilSqrt_of_pos (Nat.pos_of_ne_zero hN), sq]
    have h := Nat.lt_succ_sqrt (N - 1)
    rw [Nat.succ_eq_add_one] at h
    omega

/-- Any natural number `x` with `N ≤ x ^ 2` satisfies `ceilSqrt N ≤ x`. -/
theorem ceilSqrt_le_of_le_sq {N x : ℕ} (h : N ≤ x ^ 2) : ceilSqrt N ≤ x := by
  by_cases hN : N = 0
  · simp [hN]
  · rw [ceilSqrt_of_pos (Nat.pos_of_ne_zero hN)]
    have hx : 0 < x := by
      by_contra hx0
      have hx' : x = 0 := by omega
      subst hx'
      exact hN (Nat.le_zero.1 (by simpa using h))
    have hlt : N - 1 < x ^ 2 := by omega
    have hsqrt : (N - 1).sqrt < x := Nat.sqrt_lt'.2 hlt
    omega

/-- Equivalence characterizing `ceilSqrt N ≤ x` by `N ≤ x ^ 2`. -/
theorem ceilSqrt_le_iff {N x : ℕ} : ceilSqrt N ≤ x ↔ N ≤ x ^ 2 :=
  ⟨fun h ↦ le_trans (le_ceilSqrt_sq N) (Nat.pow_le_pow_left h 2), ceilSqrt_le_of_le_sq⟩

/-- `ceilSqrt N` coincides with `⌈Real.sqrt (N : ℝ)⌉₊`. -/
theorem ceilSqrt_eq_natCeil_sqrt (N : ℕ) : ceilSqrt N = ⌈Real.sqrt (N : ℝ)⌉₊ := by
  apply le_antisymm
  · rw [ceilSqrt_le_iff]
    have h1 : Real.sqrt (N : ℝ) ≤ (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ ((⌈Real.sqrt (N : ℝ)⌉₊ : ℝ)) ^ 2 := by
      calc
        (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
        _ ≤ (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) ^ 2 := by gcongr
    exact_mod_cast h2
  · rw [Nat.ceil_le]
    have h : (N : ℝ) ≤ (ceilSqrt N : ℝ) ^ 2 := by exact_mod_cast le_ceilSqrt_sq N
    exact Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, h⟩

/-- A Fermat difference-of-squares representation `N = x^2 - y^2` with `y ≤ x` (§2.1,
`main.tex:165`). -/
def IsFermatRep (N x y : ℕ) : Prop :=
  y ≤ x ∧ x ^ 2 - y ^ 2 = N

/-- Characterization of `IsFermatRep`. -/
theorem isFermatRep_iff {N x y : ℕ} : IsFermatRep N x y ↔ y ≤ x ∧ x ^ 2 - y ^ 2 = N :=
  Iff.rfl

/-- Constructor for `IsFermatRep`. -/
theorem IsFermatRep.mk {N x y : ℕ} (hle : y ≤ x) (heq : x ^ 2 - y ^ 2 = N) :
    IsFermatRep N x y :=
  isFermatRep_iff.2 ⟨hle, heq⟩

/-- First projection `y ≤ x` of `IsFermatRep`. -/
theorem IsFermatRep.le {N x y : ℕ} (h : IsFermatRep N x y) : y ≤ x :=
  (isFermatRep_iff.1 h).1

/-- Second projection `x ^ 2 - y ^ 2 = N` of `IsFermatRep`. -/
theorem IsFermatRep.sq_sub_eq {N x y : ℕ} (h : IsFermatRep N x y) : x ^ 2 - y ^ 2 = N :=
  (isFermatRep_iff.1 h).2

/-- Integer-ring form of a Fermat representation: `(x : ℤ) ^ 2 - (y : ℤ) ^ 2 = (N : ℤ)`. -/
theorem IsFermatRep.int_eq {N x y : ℕ} (h : IsFermatRep N x y) :
    (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = (N : ℤ) := by
  have hyx : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h.1 2
  have hcast : ((x ^ 2 - y ^ 2 : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast h.2
  rw [Nat.cast_sub hyx] at hcast
  simpa using hcast

/-- Real-valued form of a Fermat representation: `(x : ℝ) ^ 2 - (y : ℝ) ^ 2 = (N : ℝ)`. -/
theorem IsFermatRep.real_eq {N x y : ℕ} (h : IsFermatRep N x y) :
    (x : ℝ) ^ 2 - (y : ℝ) ^ 2 = (N : ℝ) := by
  exact_mod_cast h.int_eq

/-- Theoretical upper bound `x_max = (N + δ_min^2) / (2 * δ_min)` on `x` (§2.1, `main.tex:179`). -/
noncomputable def fermatXMax (N d : ℕ) : ℝ :=
  ((N : ℝ) + (d : ℝ) ^ 2) / (2 * (d : ℝ))

/-- Upper bound `y_max = √(x_max^2 - N)` on `y` derived from `x_max` (§2.1, `main.tex:182`). -/
noncomputable def fermatYMax (N d : ℕ) : ℝ :=
  Real.sqrt (fermatXMax N d ^ 2 - (N : ℝ))

/-- `fermatXMax N d` evaluation formula. -/
theorem fermatXMax_eq (N d : ℕ) : fermatXMax N d = ((N : ℝ) + (d : ℝ) ^ 2) / (2 * (d : ℝ)) := by
  rfl

/-- `fermatYMax N d` evaluation formula. -/
theorem fermatYMax_eq_sqrt (N d : ℕ) :
    fermatYMax N d = Real.sqrt (fermatXMax N d ^ 2 - (N : ℝ)) := by
  rfl

/-! ### Residue Parameters and Search Filters (§2.2, §3) -/

/-- The auxiliary parameter `k` defined in §3 (`main.tex:243-248`): `k = (N + 1) / 4` when
`N ≡ -1 (mod 4)` and `k = (N - 1) / 4` when `N ≡ 1 (mod 4)`. -/
def fermatParamK (N : ℕ) : ℕ :=
  if N % 4 = 3 then (N + 1) / 4 else (N - 1) / 4

/-- Value of `fermatParamK N` when `N % 4 = 3`. -/
theorem fermatParamK_of_mod_four_three {N : ℕ} (hN : N % 4 = 3) :
    fermatParamK N = (N + 1) / 4 := by
  simp [fermatParamK, hN]

/-- Value of `fermatParamK N` when `N % 4 = 1`. -/
theorem fermatParamK_of_mod_four_one {N : ℕ} (hN : N % 4 = 1) :
    fermatParamK N = (N - 1) / 4 := by
  simp [fermatParamK, hN]

/-- Xiang's mod-4 candidate test for `x` (§2.2, `main.tex:212-229`): `x` must be odd when
`N ≡ 1 (mod 4)` and even when `N ≡ 3 (mod 4)`. -/
def isFermatMod4Candidate (N x : ℕ) : Bool :=
  if N % 4 = 1 then decide (x % 2 = 1) else decide (x % 2 = 0)

/-- Characterization of `isFermatMod4Candidate` when `N % 4 = 1`. -/
theorem isFermatMod4Candidate_of_mod_four_one {N x : ℕ} (hN : N % 4 = 1) :
    isFermatMod4Candidate N x = true ↔ Odd x := by
  simp [isFermatMod4Candidate, hN, Nat.odd_iff]

/-- Characterization of `isFermatMod4Candidate` when `N % 4 = 3`. -/
theorem isFermatMod4Candidate_of_mod_four_three {N x : ℕ} (hN : N % 4 = 3) :
    isFermatMod4Candidate N x = true ↔ Even x := by
  simp [isFermatMod4Candidate, hN, Nat.even_iff]

/-- Section 3's 4-fold residue candidate test for `x` (§3, `main.tex:270-313`):
- when `N ≡ 3 (mod 4)`, requires `x^2 ≡ (7 - 4 * (k % 2)) + 1 (mod 8)`,
- when `N ≡ 1 (mod 4)`, requires `x^2 ≡ N + 4 * (k % 2) (mod 16)`. -/
def isFermatSec3Candidate (N x : ℕ) : Bool :=
  if N % 4 = 3 then
    decide (x ^ 2 % 8 = (7 - 4 * (fermatParamK N % 2) + 1) % 8)
  else
    decide (x ^ 2 % 16 = (N + 4 * (fermatParamK N % 2)) % 16)

/-- Characterization of `isFermatSec3Candidate` when `N % 4 = 3`. -/
theorem isFermatSec3Candidate_of_mod_four_three {N x : ℕ} (hN : N % 4 = 3) :
    isFermatSec3Candidate N x = true ↔
      x ^ 2 % 8 = (7 - 4 * (fermatParamK N % 2) + 1) % 8 := by
  simp [isFermatSec3Candidate, hN]

/-- Characterization of `isFermatSec3Candidate` when `N % 4 = 1`. -/
theorem isFermatSec3Candidate_of_mod_four_one {N x : ℕ} (hN : N % 4 = 1) :
    isFermatSec3Candidate N x = true ↔
      x ^ 2 % 16 = (N + 4 * (fermatParamK N % 2)) % 16 := by
  simp [isFermatSec3Candidate, hN]

/-! ### Classical and Residue-Filtered Fermat Search Algorithms (§2.1–§3) -/

/-- Fuel-bounded Fermat search starting at `x` with residue filter `P`: tests `x^2 - N` for
being a perfect square only at candidates with `P x = true`. -/
def fermatSearchFilteredAux (P : ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ × ℕ
  | x, 0 => (x, (x ^ 2 - N).sqrt)
  | x, fuel + 1 =>
      if P x then
        let y := (x ^ 2 - N).sqrt
        if y ^ 2 = x ^ 2 - N then (x, y)
        else fermatSearchFilteredAux P N (x + 1) fuel
      else
        fermatSearchFilteredAux P N (x + 1) fuel

/-- Unfolding equation for `fermatSearchFilteredAux` at zero fuel. -/
@[simp]
theorem fermatSearchFilteredAux_zero (P : ℕ → Bool) (N x : ℕ) :
    fermatSearchFilteredAux P N x 0 = (x, (x ^ 2 - N).sqrt) := by
  rfl

/-- Unfolding equation for `fermatSearchFilteredAux` at successor fuel. -/
@[simp]
theorem fermatSearchFilteredAux_succ (P : ℕ → Bool) (N x fuel : ℕ) :
    fermatSearchFilteredAux P N x (fuel + 1) =
      if P x then
        if (x ^ 2 - N).sqrt ^ 2 = x ^ 2 - N then (x, (x ^ 2 - N).sqrt)
        else fermatSearchFilteredAux P N (x + 1) fuel
      else
        fermatSearchFilteredAux P N (x + 1) fuel := by
  rfl

/-- Classical Fermat factorization search starting at `⌈√N⌉` and incrementing `x` by `1` until
`x^2 - N` is a perfect square (§2.1, `main.tex:173`). -/
def fermatSearch (N : ℕ) : ℕ × ℕ :=
  fermatSearchFilteredAux (fun _ ↦ true) N (ceilSqrt N) ((N + 1) / 2 - ceilSqrt N)

/-- Residue-filtered Fermat factorization search using a filter `P` (§2.2, §3). -/
def fermatSearchFiltered (P : ℕ → Bool) (N : ℕ) : ℕ × ℕ :=
  fermatSearchFilteredAux P N (ceilSqrt N) ((N + 1) / 2 - ceilSqrt N)

/-- Section 3 Fermat search filtered by `isFermatSec3Candidate N`. -/
def fermatSearchSec3 (N : ℕ) : ℕ × ℕ :=
  fermatSearchFiltered (isFermatSec3Candidate N) N

/-- `fermatSearch N` equals `fermatSearchFiltered (fun _ ↦ true) N`. -/
theorem fermatSearch_eq_filtered (N : ℕ) :
    fermatSearch N = fermatSearchFiltered (fun _ ↦ true) N := by
  rfl

/-- `fermatSearchFiltered` evaluation equation. -/
theorem fermatSearchFiltered_eq (P : ℕ → Bool) (N : ℕ) :
    fermatSearchFiltered P N =
      fermatSearchFilteredAux P N (ceilSqrt N) ((N + 1) / 2 - ceilSqrt N) := by
  rfl

/-- `fermatSearchSec3` evaluation equation. -/
theorem fermatSearchSec3_eq (N : ℕ) :
    fermatSearchSec3 N = fermatSearchFiltered (isFermatSec3Candidate N) N := by
  rfl

/-! ### Ising and QUBO Combinatorial Optimization Models (§4) -/

/-- Ising spin model on `n` spins with linear external fields `h` and pairwise couplings `J`
(§4, `main.tex:323-327`). -/
@[ext]
structure IsingModel (n : ℕ) where
  /-- External magnetic field `h_i` acting on spin `i`. -/
  h : Fin n → ℝ
  /-- Pairwise interaction strength `J_{i,j}` between spins `i < j`. -/
  J : Matrix (Fin n) (Fin n) ℝ

/-- Default zero Ising model. -/
instance instInhabitedIsingModel (n : ℕ) : Inhabited (IsingModel n) :=
  ⟨⟨0, 0⟩⟩

/-- Ising Hamiltonian `H_ising(σ) = ∑_i h_i σ_i + ∑_{i < j} J_{i,j} σ_i σ_j`
(§4, `main.tex:325`). -/
def IsingModel.energy {n : ℕ} (M : IsingModel n) (σ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, M.h i * σ i +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j * σ i * σ j

/-- Evaluation equation for `IsingModel.energy`. -/
theorem IsingModel.energy_eq {n : ℕ} (M : IsingModel n) (σ : Fin n → ℝ) :
    M.energy σ =
      ∑ i : Fin n, M.h i * σ i +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.J i j * σ i * σ j := by
  rfl

/-- Quadratic Unconstrained Binary Optimization (QUBO) model on `n` binary variables with linear
coefficients `q` and pairwise quadratic coefficients `Q` (§4, `main.tex:337-341`). -/
@[ext]
structure QuboModel (n : ℕ) where
  /-- Linear coefficient `Q_i` of binary variable `x_i`. -/
  q : Fin n → ℝ
  /-- Pairwise quadratic coefficient `Q_{i,j}` for `i < j`. -/
  Q : Matrix (Fin n) (Fin n) ℝ

/-- Default zero QUBO model. -/
instance instInhabitedQuboModel (n : ℕ) : Inhabited (QuboModel n) :=
  ⟨⟨0, 0⟩⟩

/-- QUBO Hamiltonian `H_QUBO(x) = ∑_i Q_i x_i + ∑_{i < j} Q_{i,j} x_i x_j`
(§4, `main.tex:339`). -/
def QuboModel.energy {n : ℕ} (M : QuboModel n) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, M.q i * x i +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j * x i * x j

/-- Evaluation equation for `QuboModel.energy`. -/
theorem QuboModel.energy_eq {n : ℕ} (M : QuboModel n) (x : Fin n → ℝ) :
    M.energy x =
      ∑ i : Fin n, M.q i * x i +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), M.Q i j * x i * x j := by
  rfl

/-- Pointwise sum of two QUBO models on the same variables. -/
@[expose, simps]
def QuboModel.add {n : ℕ} (M₁ M₂ : QuboModel n) : QuboModel n where
  q := fun i ↦ M₁.q i + M₂.q i
  Q := M₁.Q + M₂.Q

/-- Additivity of QUBO energy under `QuboModel.add`. -/
theorem QuboModel.energy_add {n : ℕ} (M₁ M₂ : QuboModel n) (x : Fin n → ℝ) :
    (M₁.add M₂).energy x = M₁.energy x + M₂.energy x := by
  simp only [QuboModel.energy, QuboModel.add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- A vector `σ : Fin n → ℝ` is a valid Ising spin configuration (`σ_i ∈ {-1, +1}`). -/
def IsSpinConfig {n : ℕ} (σ : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, σ i = 1 ∨ σ i = -1

/-- Characterization of `IsSpinConfig`. -/
theorem isSpinConfig_iff {n : ℕ} {σ : Fin n → ℝ} :
    IsSpinConfig σ ↔ ∀ i : Fin n, σ i = 1 ∨ σ i = -1 :=
  Iff.rfl

/-- A vector `x : Fin n → ℝ` is a valid binary configuration (`x_i ∈ {0, 1}`). -/
def IsBinaryConfig {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, x i = 0 ∨ x i = 1

/-- Characterization of `IsBinaryConfig`. -/
theorem isBinaryConfig_iff {n : ℕ} {x : Fin n → ℝ} :
    IsBinaryConfig x ↔ ∀ i : Fin n, x i = 0 ∨ x i = 1 :=
  Iff.rfl

/-- Idempotence of binary coordinates: `x i ^ 2 = x i` for every `i`. -/
theorem IsBinaryConfig.sq_eq_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryConfig x) (i : Fin n) :
    x i ^ 2 = x i := by
  rcases hx i with h | h <;> simp [h]

/-- Multiplicative idempotence `x i * x i = x i` for binary coordinates. -/
theorem IsBinaryConfig.mul_self {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryConfig x) (i : Fin n) :
    x i * x i = x i := by
  rw [← sq]
  exact hx.sq_eq_self i

/-- Spin-to-binary transformation `x_i = (1 + σ_i) / 2` (§4, `main.tex:332`). -/
noncomputable def spinToBinary {n : ℕ} (σ : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (1 + σ i) / 2

/-- Inverse binary-to-spin transformation `σ_i = 2 x_i - 1` (§4, `main.tex:332`). -/
def binaryToSpin {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 2 * x i - 1

/-- Coordinate evaluation of `spinToBinary`. -/
@[simp]
theorem spinToBinary_apply {n : ℕ} (σ : Fin n → ℝ) (i : Fin n) :
    spinToBinary σ i = (1 + σ i) / 2 := by
  rfl

/-- Coordinate evaluation of `binaryToSpin`. -/
@[simp]
theorem binaryToSpin_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    binaryToSpin x i = 2 * x i - 1 := by
  rfl

/-- Global minimizer of `f : α → ℝ` over the feasible set `P : α → Prop`. -/
def IsGlobalMinOn {α : Type*} (f : α → ℝ) (P : α → Prop) (x : α) : Prop :=
  P x ∧ ∀ y, P y → f x ≤ f y

/-- Characterization of `IsGlobalMinOn`. -/
theorem isGlobalMinOn_iff {α : Type*} {f : α → ℝ} {P : α → Prop} {x : α} :
    IsGlobalMinOn f P x ↔ P x ∧ ∀ y, P y → f x ≤ f y :=
  Iff.rfl

/-! ### Fermat Optimization Objectives (§4, §4.1, §4.2) -/

/-- Base Fermat optimization objective `f(x, y) = (x^2 - y^2 - N)^2` (§4, `main.tex:358`). -/
def fermatObjective (N : ℕ) (x y : ℝ) : ℝ :=
  (x ^ 2 - y ^ 2 - (N : ℝ)) ^ 2

/-- Evaluation equation for `fermatObjective`. -/
theorem fermatObjective_eq (N : ℕ) (x y : ℝ) :
    fermatObjective N x y = (x ^ 2 - y ^ 2 - (N : ℝ)) ^ 2 := by
  rfl

/-- Nonnegativity of `fermatObjective`. -/
theorem fermatObjective_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ fermatObjective N x y :=
  sq_nonneg _

/-- Prefix-monotonicity constraint `u_i ≥ u_{i+1}` for consecutive-odds selection
(§4.1, `main.tex:395`). -/
def IsPrefixMonotone {m : ℕ} (u : Fin m → ℝ) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < m), u ⟨i + 1, h⟩ ≤ u ⟨i, Nat.lt_of_succ_lt h⟩

/-- Characterization of `IsPrefixMonotone`. -/
theorem isPrefixMonotone_iff {m : ℕ} {u : Fin m → ℝ} :
    IsPrefixMonotone u ↔
      ∀ (i : ℕ) (h : i + 1 < m), u ⟨i + 1, h⟩ ≤ u ⟨i, Nat.lt_of_succ_lt h⟩ :=
  Iff.rfl

/-- Quadratic monotonicity penalty `∑_i P (u_{i+1} - u_{i+1} u_i)` enforcing `u_i ≥ u_{i+1}` on
binary vectors (§4.1, `main.tex:401`). -/
def monotonePenalty {m : ℕ} (P : ℝ) (u : Fin m → ℝ) : ℝ :=
  ∑ i : Fin (m - 1),
    P * (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1 + 1, by omega⟩ * u ⟨i.1, by omega⟩)

/-- Evaluation equation for `monotonePenalty`. -/
theorem monotonePenalty_eq {m : ℕ} (P : ℝ) (u : Fin m → ℝ) :
    monotonePenalty P u =
      ∑ i : Fin (m - 1),
        P * (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1 + 1, by omega⟩ * u ⟨i.1, by omega⟩) := by
  rfl

/-- Sum-of-odds encoding of `x^2` starting from `r₀^2` (§4.1, repaired from `main.tex:379` by
using `r₀ = ⌈√N⌉` rather than `r₀^2` inside the odd increments `2(r₀ + j) - 1`). -/
def sumOfOddsXVal (r₀ : ℕ) {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (r₀ : ℝ) ^ 2 + ∑ i : Fin m, (2 * ((r₀ + i.1 + 1 : ℕ) : ℝ) - 1) * u i

/-- Sum-of-odds encoding of `y^2` starting from `0` (§4.1, `main.tex:382`). -/
def sumOfOddsYVal {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (2 * ((j.1 + 1 : ℕ) : ℝ) - 1) * v j

/-- Evaluation equation for `sumOfOddsXVal`. -/
theorem sumOfOddsXVal_eq (r₀ : ℕ) {m : ℕ} (u : Fin m → ℝ) :
    sumOfOddsXVal r₀ u =
      (r₀ : ℝ) ^ 2 + ∑ i : Fin m, (2 * ((r₀ + i.1 + 1 : ℕ) : ℝ) - 1) * u i := by
  rfl

/-- Evaluation equation for `sumOfOddsYVal`. -/
theorem sumOfOddsYVal_eq {m : ℕ} (v : Fin m → ℝ) :
    sumOfOddsYVal v = ∑ j : Fin m, (2 * ((j.1 + 1 : ℕ) : ℝ) - 1) * v j := by
  rfl

/-- Penalized sum-of-odds objective function (§4.1, `main.tex:387, 401`):
`(x_lo + x' - y' - N)^2 + P ∑ (u_{i+1} - u_{i+1} u_i) + P ∑ (v_{j+1} - v_{j+1} v_j)`. -/
def sumOfOddsObjective (N r₀ : ℕ) {m_x m_y : ℕ} (P : ℝ)
    (u : Fin m_x → ℝ) (v : Fin m_y → ℝ) : ℝ :=
  (sumOfOddsXVal r₀ u - sumOfOddsYVal v - (N : ℝ)) ^ 2 +
    monotonePenalty P u + monotonePenalty P v

/-- Evaluation equation for `sumOfOddsObjective`. -/
theorem sumOfOddsObjective_eq (N r₀ : ℕ) {m_x m_y : ℕ} (P : ℝ)
    (u : Fin m_x → ℝ) (v : Fin m_y → ℝ) :
    sumOfOddsObjective N r₀ P u v =
      (sumOfOddsXVal r₀ u - sumOfOddsYVal v - (N : ℝ)) ^ 2 +
        monotonePenalty P u + monotonePenalty P v := by
  rfl

/-- Binary-pattern integer encoding `p + ∑_{i=0}^{m-1} 2^{l_p + i} b_i`, fixing the lowest `l_p`
bits to `p` and optimizing over the `m` higher bits (§4.2, `main.tex:419`). -/
def patternVal (l_p p : ℕ) {m : ℕ} (b : Fin m → ℝ) : ℝ :=
  (p : ℝ) + ∑ i : Fin m, (2 : ℝ) ^ (l_p + i.1) * b i

/-- Evaluation equation for `patternVal`. -/
theorem patternVal_eq (l_p p : ℕ) {m : ℕ} (b : Fin m → ℝ) :
    patternVal l_p p b = (p : ℝ) + ∑ i : Fin m, (2 : ℝ) ^ (l_p + i.1) * b i := by
  rfl

/-- Binary-pattern Fermat objective `f(b, c) = (X(b) - Y(c) - N)^2` (§4.2, `main.tex:424`). -/
def patternObjective (N l_px p_x l_py p_y : ℕ) {m_x m_y : ℕ}
    (b : Fin m_x → ℝ) (c : Fin m_y → ℝ) : ℝ :=
  (patternVal l_px p_x b - patternVal l_py p_y c - (N : ℝ)) ^ 2

/-- Evaluation equation for `patternObjective`. -/
theorem patternObjective_eq (N l_px p_x l_py p_y : ℕ) {m_x m_y : ℕ}
    (b : Fin m_x → ℝ) (c : Fin m_y → ℝ) :
    patternObjective N l_px p_x l_py p_y b c =
      (patternVal l_px p_x b - patternVal l_py p_y c - (N : ℝ)) ^ 2 := by
  rfl

/-- Nonnegativity of `patternObjective`. -/
theorem patternObjective_nonneg (N l_px p_x l_py p_y : ℕ) {m_x m_y : ℕ}
    (b : Fin m_x → ℝ) (c : Fin m_y → ℝ) :
    0 ≤ patternObjective N l_px p_x l_py p_y b c :=
  sq_nonneg _

end Papers.arxiv_2508_10041
