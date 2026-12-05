module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeth Mysore Venkatesh, Antonio
   Macaluso, Diego Arenas, Matthias Klusch, Andreas Dengel, "i-QLS: Quantum-supported Algorithm
   for Least Squares Optimization in Non-Linear Regression", arXiv:2505.02788,
   https://arxiv.org/abs/2505.02788, DOI: https://doi.org/10.1007/978-3-031-97629-2_2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02788.LeastSquares
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretization and QUBO Construction (`arXiv:2505.02788`, Section 2.2)

This module formalizes the weight-space discretization, big-endian binary encoding, and exact
Quadratic Unconstrained Binary Optimization (QUBO) reformulation from Section 2.2
(`main.tex:161-253`, Eqs. `eqn:weight_vector_discretization` and `eqn:qubo`) of Venkatesh et al.,
*i-QLS: Quantum-supported Algorithm for Least Squares Optimization in Non-Linear Regression*
(`arXiv:2505.02788`).

## Main definitions

- `Papers.arxiv_2505_02788.intervalWidth`: Search-interval width $\Delta_i = u_i - \ell_i$
  (`main.tex:167`).
- `Papers.arxiv_2505_02788.stepSize`: Discretization step $\delta_i = \Delta_i / (2^m - 1)$
  (`main.tex:166`).
- `Papers.arxiv_2505_02788.binaryDecodeNat`: Big-endian binary decoding
  $B_i(\mathbf{b}_i) = \sum_{p=0}^{m-1} 2^{m-1-p} b_{i,p}$ (`main.tex:206-208`).
- `Papers.arxiv_2505_02788.discretizedWeight`: Linear weight map
  $\mathbf{w}(\mathbf{b}) = \boldsymbol{\ell} + \mathrm{diag}(\boldsymbol{\delta})
  \mathbf{B}(\mathbf{b})$ (`main.tex:187-201`, Eq. `eqn:weight_vector_discretization`).
- `Papers.arxiv_2505_02788.quboConst`, `Papers.arxiv_2505_02788.quboLinear`,
  `Papers.arxiv_2505_02788.quboQuad`, `Papers.arxiv_2505_02788.quboEnergy`: Explicit QUBO
  coefficients and objective $\alpha + \sum_r \gamma_r b_r + \sum_{r < s} \Gamma_{r,s} b_r b_s$
  (`main.tex:229-251`, Eq. `eqn:qubo`).

## Main results

- `Papers.arxiv_2505_02788.binaryDecodeNat_bijective`: Big-endian decoding is a bijection
  between `{0, 1}^m` and `{0, …, 2^m - 1}`.
- `Papers.arxiv_2505_02788.discretizedWeight_mem_Icc`: Every discretized weight vector lies in
  the bounding box $\prod_i [\ell_i, u_i]$.
- `Papers.arxiv_2505_02788.discretizedSSE_eq_quboEnergy`: Exact equivalence between the
  discretized sum of squared errors and the QUBO polynomial using $b_r^2 = b_r$
  (`main.tex:229-251`).
- `Papers.arxiv_2505_02788.exists_min_discretizedSSE`: Every discretized QUBO subproblem attains
  a global minimum over $\{0, 1\}^{d \times m}$.
-/

public section

namespace Papers.arxiv_2505_02788

open Matrix

/-- Search-interval width `Δ_i = u_i - l_i` (`main.tex:167`). -/
def intervalWidth {d : ℕ} (l u : Fin d → ℝ) (i : Fin d) : ℝ :=
  u i - l i

/-- Discretization step size `δ_i = (u_i - l_i) / (2^m - 1)` for `m` bits per weight
(`main.tex:166`). -/
noncomputable def stepSize {d : ℕ} (m : ℕ) (l u : Fin d → ℝ) (i : Fin d) : ℝ :=
  intervalWidth l u i / ((2 : ℝ) ^ m - 1)

/-- The `p`-th equally spaced grid point `l_i + δ_i * p` in `[l_i, u_i]` for `p < 2^m`
(`main.tex:179`). -/
noncomputable def gridPoint {d : ℕ} (m : ℕ) (l u : Fin d → ℝ) (i : Fin d)
    (p : Fin (2 ^ m)) : ℝ :=
  l i + stepSize m l u i * (p.1 : ℝ)

/-- Real indicator `{0, 1}` value of a Boolean bit. -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Big-endian binary decoding `B_i(b_i) = ∑_{p=0}^{m-1} 2^{m - 1 - p} b_{i,p}` into `ℕ`
(`main.tex:206-208`). -/
def binaryDecodeNat (m : ℕ) (bits : Fin m → Bool) : ℕ :=
  ∑ p : Fin m, 2 ^ (m - 1 - p.1) * (if bits p then 1 else 0)

/-- Big-endian binary encoding of a natural number `n` into `m` bits. -/
def binaryEncodeNat (m n : ℕ) : Fin m → Bool :=
  fun p ↦ n.testBit (m - 1 - p.1)

/-- Vector of real-valued binary decodings `(B_1(b_1), ..., B_d(b_d))` (`main.tex:205`). -/
def binaryDecodeVec {d : ℕ} (m : ℕ) (b : Fin d → Fin m → Bool) : Fin d → ℝ :=
  fun i ↦ (binaryDecodeNat m (b i) : ℝ)

/-- Discretized weight vector `w(b) = l + diag(δ) *ᵥ B(b)`
(`main.tex:187-201`, Eq. `eqn:weight_vector_discretization`). -/
noncomputable def discretizedWeight {d : ℕ} (m : ℕ) (l u : Fin d → ℝ)
    (b : Fin d → Fin m → Bool) : Fin d → ℝ :=
  l + Matrix.diagonal (stepSize m l u) *ᵥ binaryDecodeVec m b

/-- Discretized sum of squared errors `S(w(b))` (`main.tex:216-220`). -/
noncomputable def discretizedSSE {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (m : ℕ)
    (l u : Fin d → ℝ) (b : Fin d → Fin m → Bool) : ℝ :=
  sse X y (discretizedWeight m l u b)

/-- Linear coefficient `c_{n,r} = δ_i * 2^{m - 1 - p} * X_{n, i}` of flattened bit `r = (i, p)`
in sample `n`. -/
noncomputable def quboWeightCoeff {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (m : ℕ)
    (l u : Fin d → ℝ) (n : Fin N) (r : Fin (d * m)) : ℝ :=
  let ip := finProdFinEquiv.symm r
  stepSize m l u ip.1 * (2 : ℝ) ^ (m - 1 - ip.2.1) * X n ip.1

/-- Constant QUBO term `α = S(l)` (`main.tex:232-238`). -/
def quboConst {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (l : Fin d → ℝ) : ℝ :=
  sse X y l

/-- Linear QUBO coefficients `γ_r` after applying `b_r^2 = b_r` (`main.tex:234-240`). -/
noncomputable def quboLinear {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (m : ℕ)
    (l u : Fin d → ℝ) (r : Fin (d * m)) : ℝ :=
  ∑ n : Fin N,
    (quboWeightCoeff X m l u n r ^ 2 -
      2 * (y n - (X *ᵥ l) n) * quboWeightCoeff X m l u n r)

/-- Pairwise quadratic QUBO coefficients `Γ_{r,s}` for `r < s` (`main.tex:236-250`). -/
noncomputable def quboQuad {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (m : ℕ) (l u : Fin d → ℝ)
    (r s : Fin (d * m)) : ℝ :=
  2 * ∑ n : Fin N, quboWeightCoeff X m l u n r * quboWeightCoeff X m l u n s

/-- Flattened real bit vector `b_r ∈ {0, 1}` indexed by `r : Fin (d * m)` (`main.tex:183-184`). -/
def flatBit {d m : ℕ} (b : Fin d → Fin m → Bool) (r : Fin (d * m)) : ℝ :=
  let ip := finProdFinEquiv.symm r
  bitVal (b ip.1 ip.2)

/-- Strict upper-triangular QUBO objective `α + ∑ r, γ_r x_r + ∑_{r < s} Γ_{r,s} x_r x_s`
(`main.tex:230-251`, Eq. `eqn:qubo`). -/
def quboEnergy {n : ℕ} (α : ℝ) (γ : Fin n → ℝ) (Γ : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  α + (∑ r : Fin n, γ r * x r) +
    ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), Γ r s * x r * x s

/-- Interval width formula `intervalWidth l u i = u i - l i`. -/
theorem intervalWidth_eq_sub {d : ℕ} (l u : Fin d → ℝ) (i : Fin d) :
    intervalWidth l u i = u i - l i := by
  rfl

/-- Discretization step-size formula `stepSize m l u i = intervalWidth l u i / (2^m - 1)`. -/
theorem stepSize_eq_div {d : ℕ} (m : ℕ) (l u : Fin d → ℝ) (i : Fin d) :
    stepSize m l u i = intervalWidth l u i / ((2 : ℝ) ^ m - 1) := by
  rfl

/-- Grid-point formula `gridPoint m l u i p = l i + stepSize m l u i * p`. -/
theorem gridPoint_eq {d : ℕ} (m : ℕ) (l u : Fin d → ℝ) (i : Fin d) (p : Fin (2 ^ m)) :
    gridPoint m l u i p = l i + stepSize m l u i * (p.1 : ℝ) := by
  rfl

/-- Discretized SSE formula `discretizedSSE X y m l u b = sse X y (discretizedWeight m l u b)`. -/
theorem discretizedSSE_eq {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ) (m : ℕ)
    (l u : Fin d → ℝ) (b : Fin d → Fin m → Bool) :
    discretizedSSE X y m l u b = sse X y (discretizedWeight m l u b) := by
  rfl

/-- Idempotence `b^2 = b` for binary `{0, 1}` variables (`main.tex:240`). -/
theorem bitVal_sq (b : Bool) : bitVal b ^ 2 = bitVal b := by
  cases b <;> simp [bitVal]

/-- For `1 ≤ m`, the denominator `2^m - 1` is at least `1`. -/
theorem one_le_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : (1 : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  linarith

/-- For `1 ≤ m`, the denominator `2^m - 1` is strictly positive. -/
theorem two_pow_sub_one_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 :=
  lt_of_lt_of_le zero_lt_one (one_le_two_pow_sub_one hm)

/-- Nonnegativity of `stepSize` when `l i ≤ u i` and `1 ≤ m`. -/
theorem stepSize_nonneg {d m : ℕ} (hm : 1 ≤ m) {l u : Fin d → ℝ} {i : Fin d}
    (hlu : l i ≤ u i) : 0 ≤ stepSize m l u i :=
  div_nonneg (sub_nonneg.mpr hlu) (le_of_lt (two_pow_sub_one_pos hm))

/-- Recurrence splitting the least-significant bit of `binaryDecodeNat (m + 1)`. -/
private theorem binaryDecodeNat_succ (m : ℕ) (bits : Fin (m + 1) → Bool) :
    binaryDecodeNat (m + 1) bits =
      2 * binaryDecodeNat m (fun p ↦ bits p.castSucc) + (if bits (Fin.last m) then 1 else 0) := by
  unfold binaryDecodeNat
  rw [Fin.sum_univ_castSucc]
  have hlast : m + 1 - 1 - (Fin.last m).1 = 0 := by simp
  rw [hlast, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hexp : m + 1 - 1 - p.castSucc.1 = (m - 1 - p.1) + 1 := by
    have hp : p.1 < m := p.2
    simp only [Fin.val_castSucc]
    omega
  rw [hexp, pow_succ]
  ring

/-- Every `m`-bit big-endian decoding is strictly less than `2^m`. -/
theorem binaryDecodeNat_lt (m : ℕ) (bits : Fin m → Bool) : binaryDecodeNat m bits < 2 ^ m := by
  induction m with
  | zero => simp [binaryDecodeNat]
  | succ m ih =>
    rw [binaryDecodeNat_succ, pow_succ]
    have hprev := ih (fun p ↦ bits p.castSucc)
    cases bits (Fin.last m) <;> simp <;> omega

/-- Left inverse: decoding the `m`-bit big-endian encoding of any `n < 2^m` recovers `n`. -/
theorem binaryDecodeNat_binaryEncodeNat (m : ℕ) {n : ℕ} (hn : n < 2 ^ m) :
    binaryDecodeNat m (binaryEncodeNat m n) = n := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [binaryDecodeNat, hn]
  | succ m ih =>
    rw [binaryDecodeNat_succ]
    have hdiv : n / 2 < 2 ^ m := by
      rw [pow_succ] at hn
      omega
    have hfun : (fun p : Fin m ↦ binaryEncodeNat (m + 1) n p.castSucc) =
        binaryEncodeNat m (n / 2) := by
      ext p
      unfold binaryEncodeNat
      have hp : p.1 < m := p.2
      have hexp : m + 1 - 1 - p.castSucc.1 = (m - 1 - p.1) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hexp, Nat.testBit_succ]
    rw [hfun, ih hdiv]
    have hbit : (if binaryEncodeNat (m + 1) n (Fin.last m) then 1 else 0) = n % 2 := by
      unfold binaryEncodeNat
      have h0 : m + 1 - 1 - (Fin.last m).1 = 0 := by simp
      rw [h0, Nat.testBit_zero]
      by_cases hodd : n % 2 = 1
      · simp [hodd]
      · have heven : n % 2 = 0 := by omega
        simp [heven]
    rw [hbit]
    omega

/-- Right inverse: encoding a decoded `m`-bit vector recovers the original bit vector. -/
theorem binaryEncodeNat_binaryDecodeNat (m : ℕ) (bits : Fin m → Bool) :
    binaryEncodeNat m (binaryDecodeNat m bits) = bits := by
  induction m with
  | zero =>
    ext p
    exact Fin.elim0 p
  | succ m ih =>
    ext p
    rw [binaryDecodeNat_succ]
    refine Fin.lastCases ?_ ?_ p
    · unfold binaryEncodeNat
      have h0 : m + 1 - 1 - (Fin.last m).1 = 0 := by simp
      rw [h0, Nat.testBit_zero]
      cases hlast : bits (Fin.last m) <;> simp
    · intro q
      unfold binaryEncodeNat
      have hq : q.1 < m := q.2
      have hexp : m + 1 - 1 - q.castSucc.1 = (m - 1 - q.1) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hexp, Nat.testBit_succ]
      have hdiv : (2 * binaryDecodeNat m (fun r ↦ bits r.castSucc) +
          if bits (Fin.last m) then 1 else 0) / 2 =
          binaryDecodeNat m (fun r ↦ bits r.castSucc) := by
        cases bits (Fin.last m)
        · simp
        · simp only [↓reduceIte]
          omega
      rw [hdiv]
      exact congrFun (ih (fun r ↦ bits r.castSucc)) q

/-- `binaryDecodeNat m` is injective on `Fin m → Bool`. -/
theorem binaryDecodeNat_injective (m : ℕ) : Function.Injective (binaryDecodeNat m) := by
  intro b₁ b₂ h
  have := congrArg (binaryEncodeNat m) h
  simpa [binaryEncodeNat_binaryDecodeNat] using this

/-- `binaryDecodeNat m` maps onto `{0, …, 2^m - 1}`. -/
theorem binaryDecodeNat_surjective (m : ℕ) {n : ℕ} (hn : n < 2 ^ m) :
    ∃ bits : Fin m → Bool, binaryDecodeNat m bits = n :=
  ⟨binaryEncodeNat m n, binaryDecodeNat_binaryEncodeNat m hn⟩

/-- Canonical bijection between `m`-bit vectors and `Fin (2^m)`. -/
def binaryDecodeEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun bits := ⟨binaryDecodeNat m bits, binaryDecodeNat_lt m bits⟩
  invFun p := binaryEncodeNat m p.1
  left_inv bits := binaryEncodeNat_binaryDecodeNat m bits
  right_inv p := Fin.ext (binaryDecodeNat_binaryEncodeNat m p.2)

/-- Componentwise formula for `discretizedWeight` (`main.tex:189-208`). -/
theorem discretizedWeight_apply {d : ℕ} (m : ℕ) (l u : Fin d → ℝ)
    (b : Fin d → Fin m → Bool) (i : Fin d) :
    discretizedWeight m l u b i = l i + stepSize m l u i * (binaryDecodeNat m (b i) : ℝ) := by
  simp [discretizedWeight, binaryDecodeVec, Matrix.mulVec_diagonal]

/-- Every discretized weight component equals `gridPoint` at the decoded index. -/
theorem discretizedWeight_eq_gridPoint {d : ℕ} (m : ℕ) (l u : Fin d → ℝ)
    (b : Fin d → Fin m → Bool) (i : Fin d) :
    discretizedWeight m l u b i =
      gridPoint m l u i ⟨binaryDecodeNat m (b i), binaryDecodeNat_lt m (b i)⟩ := by
  simp [discretizedWeight_apply, gridPoint]

/-- Every target grid point tuple `p : Fin d → Fin (2^m)` is realized by a unique binary vector. -/
theorem exists_bits_discretizedWeight_eq_gridPoint {d : ℕ} (m : ℕ) (l u : Fin d → ℝ)
    (p : Fin d → Fin (2 ^ m)) :
    ∃ b : Fin d → Fin m → Bool, ∀ i : Fin d,
      discretizedWeight m l u b i = gridPoint m l u i (p i) := by
  refine ⟨fun i ↦ binaryEncodeNat m (p i).1, fun i ↦ ?_⟩
  rw [discretizedWeight_apply, gridPoint, binaryDecodeNat_binaryEncodeNat m (p i).2]

/-- Boundary values of the equally spaced grid: index `0` is `l i`, and index `2^m - 1` is `u i`. -/
theorem gridPoint_zero {d : ℕ} (m : ℕ) (l u : Fin d → ℝ) (i : Fin d) :
    gridPoint m l u i ⟨0, Nat.two_pow_pos m⟩ = l i := by
  simp [gridPoint]

/-- The top grid point `2^m - 1` equals the upper bound `u i` for `1 ≤ m`. -/
theorem gridPoint_last {d m : ℕ} (hm : 1 ≤ m) (l u : Fin d → ℝ) (i : Fin d) :
    gridPoint m l u i ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one⟩ = u i := by
  unfold gridPoint stepSize intervalWidth
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos hm
  have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast, div_mul_cancel₀ _ (ne_of_gt hpos)]
  ring

/-- Every grid point lies inside `[l i, u i]` when `1 ≤ m` and `l i ≤ u i`. -/
theorem gridPoint_mem_Icc {d m : ℕ} (hm : 1 ≤ m) {l u : Fin d → ℝ} {i : Fin d}
    (hlu : l i ≤ u i) (p : Fin (2 ^ m)) :
    gridPoint m l u i p ∈ Set.Icc (l i) (u i) := by
  unfold gridPoint stepSize intervalWidth
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := two_pow_sub_one_pos hm
  have hnonneg : 0 ≤ u i - l i := sub_nonneg.mpr hlu
  have hp_le : (p.1 : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
    have hnat : p.1 ≤ 2 ^ m - 1 := Nat.le_sub_one_of_lt p.2
    have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hnat
  constructor
  · have : 0 ≤ (u i - l i) / ((2 : ℝ) ^ m - 1) * (p.1 : ℝ) :=
      mul_nonneg (div_nonneg hnonneg (le_of_lt hpos)) (Nat.cast_nonneg p.1)
    linarith
  · have hmul : (u i - l i) / ((2 : ℝ) ^ m - 1) * (p.1 : ℝ) ≤
        (u i - l i) / ((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 1) :=
      mul_le_mul_of_nonneg_left hp_le (div_nonneg hnonneg (le_of_lt hpos))
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    linarith

/-- Every discretized weight vector lies inside `∏ i, [l i, u i]` when `1 ≤ m` and `l ≤ u`. -/
theorem discretizedWeight_mem_Icc {d m : ℕ} (hm : 1 ≤ m) {l u : Fin d → ℝ}
    (hlu : ∀ i : Fin d, l i ≤ u i) (b : Fin d → Fin m → Bool) (i : Fin d) :
    discretizedWeight m l u b i ∈ Set.Icc (l i) (u i) := by
  rw [discretizedWeight_eq_gridPoint]
  exact gridPoint_mem_Icc hm (hlu i) _

/-- Expanded residual form of the discretized SSE matching `main.tex:222-227`. -/
theorem discretizedSSE_eq_expanded {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (m : ℕ) (l u : Fin d → ℝ) (b : Fin d → Fin m → Bool) :
    discretizedSSE X y m l u b =
      ∑ n : Fin N,
        (y n - l ⬝ᵥ X n -
          binaryDecodeVec m b ⬝ᵥ ((Matrix.diagonal (stepSize m l u))ᵀ *ᵥ X n)) ^ 2 := by
  unfold discretizedSSE discretizedWeight
  rw [sse_eq_sum_sq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mulVec_add, Pi.add_apply, mulVec_apply, dotProduct_comm (X.row n) l]
  have hrow_eq : X.row n = X n := rfl
  rw [hrow_eq]
  have hterm : (X *ᵥ (Matrix.diagonal (stepSize m l u) *ᵥ binaryDecodeVec m b)) n =
      binaryDecodeVec m b ⬝ᵥ ((Matrix.diagonal (stepSize m l u))ᵀ *ᵥ X n) := by
    rw [mulVec_apply, hrow_eq, dotProduct_mulVec, dotProduct_comm]
    simp only [Matrix.diagonal_transpose, dotProduct, mulVec_diagonal, vecMul_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hterm]
  ring

/-- Expresses the linear contribution `(X *ᵥ (diag(δ) *ᵥ B(b))) n` as a flat sum over
`r : Fin (d * m)` of `quboWeightCoeff X m l u n r * flatBit b r`. -/
private theorem linear_contrib_eq_flat_sum {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ)
    (m : ℕ) (l u : Fin d → ℝ) (b : Fin d → Fin m → Bool) (n : Fin N) :
    (X *ᵥ (Matrix.diagonal (stepSize m l u) *ᵥ binaryDecodeVec m b)) n =
      ∑ r : Fin (d * m), quboWeightCoeff X m l u n r * flatBit b r := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  rw [mulVec_apply (M := X)]
  simp only [dotProduct, Matrix.row_apply, Matrix.mulVec_diagonal,
    binaryDecodeVec, binaryDecodeNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    quboWeightCoeff, flatBit, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases b i p
  · simp [bitVal]
  · simp [bitVal]
    ring

/-- Algebraic identity expanding `(∑ r, c r * x r)^2` into diagonal terms plus twice the strict
upper-triangular pairwise terms. -/
private theorem sq_sum_eq_diag_add_two_mul_upper {n : ℕ} (f : Fin n → ℝ) :
    (∑ r : Fin n, f r) ^ 2 =
      (∑ r : Fin n, f r ^ 2) +
        2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s := by
  have hsplit : ∀ r : Fin n,
      (∑ s : Fin n, f r * f s) =
        f r ^ 2 +
          (∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s) +
          (∑ s ∈ Finset.univ.filter (fun s ↦ s < r), f r * f s) := by
    intro r
    have hdisj₁ : Disjoint (Finset.univ.filter fun s : Fin n ↦ r < s)
        (Finset.univ.filter fun s : Fin n ↦ s < r) := by
      rw [Finset.disjoint_filter]
      intro s _ h1 h2
      exact lt_asymm h1 h2
    have hdisj₂ : Disjoint ({r} : Finset (Fin n))
        ((Finset.univ.filter fun s : Fin n ↦ r < s) ∪
          (Finset.univ.filter fun s : Fin n ↦ s < r)) := by
      rw [Finset.disjoint_singleton_left]
      simp
    have hunion : ({r} : Finset (Fin n)) ∪
        ((Finset.univ.filter fun s : Fin n ↦ r < s) ∪
          (Finset.univ.filter fun s : Fin n ↦ s < r)) = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy r s with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
    calc
      ∑ s : Fin n, f r * f s
          = ∑ s ∈ ({r} : Finset (Fin n)) ∪
              ((Finset.univ.filter fun s : Fin n ↦ r < s) ∪
                (Finset.univ.filter fun s : Fin n ↦ s < r)), f r * f s := by rw [hunion]
      _ = f r * f r +
            ((∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s) +
              ∑ s ∈ Finset.univ.filter (fun s ↦ s < r), f r * f s) := by
            rw [Finset.sum_union hdisj₂, Finset.sum_singleton, Finset.sum_union hdisj₁]
      _ = f r ^ 2 + (∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s) +
            ∑ s ∈ Finset.univ.filter (fun s ↦ s < r), f r * f s := by ring
  have hsymm :
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ s < r), f r * f s) =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s := by
    have h1 : ∀ g : Fin n → Fin n → ℝ,
        (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ s < r), g r s) =
          ∑ r : Fin n, ∑ s : Fin n, if s < r then g r s else 0 := fun g ↦ by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_filter]
    have h2 : ∀ g : Fin n → Fin n → ℝ,
        (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), g r s) =
          ∑ r : Fin n, ∑ s : Fin n, if r < s then g r s else 0 := fun g ↦ by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_filter]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  calc
    (∑ r : Fin n, f r) ^ 2 = (∑ r : Fin n, f r) * (∑ s : Fin n, f s) := sq _
    _ = ∑ r : Fin n, ∑ s : Fin n, f r * f s := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ r : Fin n, (f r ^ 2 +
          (∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s) +
          (∑ s ∈ Finset.univ.filter (fun s ↦ s < r), f r * f s)) :=
          Finset.sum_congr rfl fun r _ ↦ hsplit r
    _ = (∑ r : Fin n, f r ^ 2) +
          (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s) +
          (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ s < r), f r * f s) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ r : Fin n, f r ^ 2) +
          2 * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s := by
          rw [hsymm]
          ring

/-- Exact QUBO reduction theorem: for every binary assignment `b : Fin d → Fin m → Bool`,
the discretized least squares objective `discretizedSSE X y m l u b` equals the QUBO energy
`quboEnergy (quboConst X y l) (quboLinear X y m l u) (quboQuad X m l u) (flatBit b)`
(`main.tex:229-251`, Eq. `eqn:qubo`). -/
theorem discretizedSSE_eq_quboEnergy {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (m : ℕ) (l u : Fin d → ℝ) (b : Fin d → Fin m → Bool) :
    discretizedSSE X y m l u b =
      quboEnergy (quboConst X y l) (quboLinear X y m l u) (quboQuad X m l u) (flatBit b) := by
  have hbit_sq : ∀ r : Fin (d * m), flatBit b r ^ 2 = flatBit b r := fun r ↦
    bitVal_sq _
  have hsample : ∀ n : Fin N,
      (y n - (X *ᵥ discretizedWeight m l u b) n) ^ 2 =
        (y n - (X *ᵥ l) n) ^ 2 +
          (∑ r : Fin (d * m),
            (quboWeightCoeff X m l u n r ^ 2 -
              2 * (y n - (X *ᵥ l) n) * quboWeightCoeff X m l u n r) * flatBit b r) +
          ∑ r : Fin (d * m), ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
            (2 * (quboWeightCoeff X m l u n r * quboWeightCoeff X m l u n s)) *
              flatBit b r * flatBit b s := by
    intro n
    have hmul : (X *ᵥ discretizedWeight m l u b) n =
        (X *ᵥ l) n + ∑ r : Fin (d * m), quboWeightCoeff X m l u n r * flatBit b r := by
      unfold discretizedWeight
      rw [mulVec_add, Pi.add_apply, linear_contrib_eq_flat_sum]
    rw [hmul]
    set res := y n - (X *ᵥ l) n
    set f : Fin (d * m) → ℝ := fun r ↦ quboWeightCoeff X m l u n r * flatBit b r
    have hsub : y n - ((X *ᵥ l) n + ∑ r : Fin (d * m), f r) = res - ∑ r : Fin (d * m), f r := by
      dsimp only [res]
      ring
    rw [hsub, sub_sq, sq_sum_eq_diag_add_two_mul_upper f]
    have hlin : (∑ r : Fin (d * m), f r ^ 2) - 2 * res * ∑ r : Fin (d * m), f r =
        ∑ r : Fin (d * m),
          (quboWeightCoeff X m l u n r ^ 2 - 2 * res * quboWeightCoeff X m l u n r) *
            flatBit b r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [f]
      rw [mul_pow, hbit_sq r]
      ring
    have hquad :
        2 * (∑ r : Fin (d * m), ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), f r * f s) =
          ∑ r : Fin (d * m), ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
            (2 * (quboWeightCoeff X m l u n r * quboWeightCoeff X m l u n s)) *
              flatBit b r * flatBit b s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [f]
      ring
    linarith
  unfold discretizedSSE quboEnergy quboConst quboLinear quboQuad
  rw [sse_eq_sum_sq, sse_eq_sum_sq]
  calc
    ∑ n : Fin N, (y n - (X *ᵥ discretizedWeight m l u b) n) ^ 2
        = ∑ n : Fin N,
            ((y n - (X *ᵥ l) n) ^ 2 +
              (∑ r : Fin (d * m),
                (quboWeightCoeff X m l u n r ^ 2 -
                  2 * (y n - (X *ᵥ l) n) * quboWeightCoeff X m l u n r) * flatBit b r) +
              ∑ r : Fin (d * m), ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
                (2 * (quboWeightCoeff X m l u n r * quboWeightCoeff X m l u n s)) *
                  flatBit b r * flatBit b s) :=
          Finset.sum_congr rfl fun n _ ↦ hsample n
    _ = (∑ n : Fin N, (y n - (X *ᵥ l) n) ^ 2) +
          (∑ n : Fin N, ∑ r : Fin (d * m),
            (quboWeightCoeff X m l u n r ^ 2 -
              2 * (y n - (X *ᵥ l) n) * quboWeightCoeff X m l u n r) * flatBit b r) +
          ∑ n : Fin N, ∑ r : Fin (d * m), ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
            (2 * (quboWeightCoeff X m l u n r * quboWeightCoeff X m l u n s)) *
              flatBit b r * flatBit b s := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (∑ n : Fin N, (y n - (X *ᵥ l) n) ^ 2) +
          (∑ r : Fin (d * m),
            (∑ n : Fin N,
              (quboWeightCoeff X m l u n r ^ 2 -
                2 * (y n - (X *ᵥ l) n) * quboWeightCoeff X m l u n r)) * flatBit b r) +
          ∑ r : Fin (d * m), ∑ s ∈ Finset.univ.filter (fun s ↦ r < s),
            (2 * ∑ n : Fin N, quboWeightCoeff X m l u n r * quboWeightCoeff X m l u n s) *
              flatBit b r * flatBit b s := by
          congr 1
          · congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]

/-- Every discretized QUBO subproblem attains a global minimum over `{0, 1}^{d × m}`. -/
theorem exists_min_discretizedSSE {N d : ℕ} (X : Matrix (Fin N) (Fin d) ℝ) (y : Fin N → ℝ)
    (m : ℕ) (l u : Fin d → ℝ) :
    ∃ bStar : Fin d → Fin m → Bool, ∀ b : Fin d → Fin m → Bool,
      discretizedSSE X y m l u bStar ≤ discretizedSSE X y m l u b := by
  obtain ⟨bStar, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (discretizedSSE X y m l u) Finset.univ_nonempty
  exact ⟨bStar, fun b ↦ hmin b (Finset.mem_univ b)⟩

end Papers.arxiv_2505_02788
