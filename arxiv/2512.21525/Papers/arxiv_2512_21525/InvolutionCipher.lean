module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keshav Sinha, Sumitra, Richa Kumari,
   Akashdeep Bhardwaj, Shawon Rahman, "Enhancing Distributed Authorization With Lagrange
   Interpolation And Attribute-Based Encryption", arXiv:2512.21525,
   https://arxiv.org/abs/2512.21525, DOI: https://doi.org/10.5121/ijcnc.2025.17608. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Involution Function-Based Stream Cipher, LCG, and XOR Operations

This module formalizes Sections 3.1.1, 3.2, Algorithm 2, and the Section 4 LCG configuration of
*Enhancing Distributed Authorization With Lagrange Interpolation And Attribute-Based Encryption*
(`arXiv:2512.21525`, `paper.md`):

- **Group inversion and abstract involutions** (Section 3.2, `paper.md:102-120`, Eqs. 1–4).
- **Real involution cipher `f(x) = (a - x^(1/n))^n`** (Eqs. 5–6, `paper.md:123-131`):
  - Exact sharp domain repair on `[0, a^n]` for every `0 ≤ a` and `0 < n`
    (`involutionMap_involutive_on_Icc`), plus global involution for `n = 1` and for signed odd
    roots `2k + 1` (`oddInvolutionMap_involutive`).
  - Concrete counterexample (`a = 1, n = 2, x = 4`, `involutionMap_counterexample_1_2_4`) and
    general sharpness theorem (`involutionMap_involutive_fail_even`) showing that Eq. 6 fails
    whenever `a > 0`, `n` is a positive even integer, and `x > a^n` under the principal real root.
- **Bitwise XOR, LCG, file-key binding, and Algorithm 2 round-trip** (`paper.md:88,135,265-289`):
  - Exact decryption correctness (`decryptData_encryptData`) for `1 ≤ a`, `1 ≤ n`, and
    `data.length ≤ count`.
  - Section 4 LCG analysis (`paper.md:375`): `N2 = (9123, 1324, 2234, 432)` has all-even
    parameters and therefore generates the all-`false` bitstream (`lcgBits_n2_all_false`), so
    `xorBits (N1) (N2) = N1`, while `N1 = (9741, 1674, 1234, 231)` produces a non-constant stream.
-/

public section

namespace Papers.arxiv_2512_21525

/-! ## 1. Abstract Involutions and Group Anti-Homomorphism (Eqs. 1–4) -/

/-- In any group `G`, inversion is both an involution `(x⁻¹)⁻¹ = x` and an anti-homomorphism
`(x * y)⁻¹ = y⁻¹ * x⁻¹` (Section 3.2, `paper.md:102`, Eqs. 1–2). -/
theorem group_inv_involutive_and_antiHom {G : Type*} [Group G] :
    Function.Involutive (fun x : G ↦ x⁻¹) ∧ ∀ x y : G, (x * y)⁻¹ = y⁻¹ * x⁻¹ :=
  ⟨inv_inv, mul_inv_rev⟩

/-- Any involutory map `f : α → α` (`f (f x) = x`) is bijective and yields a self-inverse
symmetric encryption/decryption pair `E_k = D_k = f` (Section 3.2, Eqs. 2–4, `paper.md:111-119`). -/
theorem bijective_of_involutive_cipher {α : Type*} {f : α → α} (hf : Function.Involutive f) :
    Function.Bijective f ∧ ∀ x : α, f (f x) = x :=
  ⟨hf.bijective, hf⟩

/-! ## 2. Real Involution Function `f(x) = (a - x^(1/n))^n` (Eqs. 5–6) -/

/-- The involution cipher function `f_{a,n}(x) = (a - x^(1/n))^n` over `ℝ` using the principal
real power `Real.rpow` (Section 3.2, Eq. 5, `paper.md:123`). -/
noncomputable def involutionMap (a n x : ℝ) : ℝ :=
  (a - x ^ (1 / n)) ^ n

/-- For `n = 1`, `involutionMap a 1 x = a - x` is a global involution on all of `ℝ`. -/
theorem involutionMap_one_involutive (a x : ℝ) :
    involutionMap a 1 (involutionMap a 1 x) = x := by
  simp only [involutionMap, div_one, Real.rpow_one]
  ring

/-- `involutionMap a n` maps the interval `[0, a^n]` into `[0, a^n]` whenever `0 ≤ a` and
`0 < n`. -/
theorem involutionMap_mem_Icc {a n x : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (hx0 : 0 ≤ x) (hxa : x ≤ a ^ n) :
    0 ≤ involutionMap a n x ∧ involutionMap a n x ≤ a ^ n := by
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have h1n_nonneg : 0 ≤ 1 / n := div_nonneg zero_le_one hn.le
  have hx_root_le : x ^ (1 / n) ≤ a := by
    calc
      x ^ (1 / n) ≤ (a ^ n) ^ (1 / n) := Real.rpow_le_rpow hx0 hxa h1n_nonneg
      _ = a ^ (n * (1 / n)) := (Real.rpow_mul ha n (1 / n)).symm
      _ = a := by rw [mul_one_div_cancel hn_ne, Real.rpow_one]
  have hsub_nonneg : 0 ≤ a - x ^ (1 / n) := sub_nonneg.mpr hx_root_le
  have hsub_le : a - x ^ (1 / n) ≤ a := by
    have hx_root_nonneg : 0 ≤ x ^ (1 / n) := Real.rpow_nonneg hx0 (1 / n)
    linarith
  exact ⟨Real.rpow_nonneg hsub_nonneg n, Real.rpow_le_rpow hsub_nonneg hsub_le hn.le⟩

/-- **Sharp domain theorem for Eq. 6 (`paper.md:128`)**: for `0 ≤ a`, `0 < n`, and
`0 ≤ x ≤ a ^ n`, applying `involutionMap a n` twice recovers `x` exactly. -/
theorem involutionMap_involutive_on_Icc {a n x : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (hx0 : 0 ≤ x) (hxa : x ≤ a ^ n) :
    involutionMap a n (involutionMap a n x) = x := by
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have h1n_nonneg : 0 ≤ 1 / n := div_nonneg zero_le_one hn.le
  have hx_root_le : x ^ (1 / n) ≤ a := by
    calc
      x ^ (1 / n) ≤ (a ^ n) ^ (1 / n) := Real.rpow_le_rpow hx0 hxa h1n_nonneg
      _ = a ^ (n * (1 / n)) := (Real.rpow_mul ha n (1 / n)).symm
      _ = a := by rw [mul_one_div_cancel hn_ne, Real.rpow_one]
  have hsub_nonneg : 0 ≤ a - x ^ (1 / n) := sub_nonneg.mpr hx_root_le
  simp only [involutionMap]
  rw [← Real.rpow_mul hsub_nonneg n (1 / n), mul_one_div_cancel hn_ne, Real.rpow_one,
    sub_sub_cancel, ← Real.rpow_mul hx0 (1 / n) n, one_div_mul_cancel hn_ne, Real.rpow_one]

/-- `involutionMap a n` is a bijection on `Set.Icc 0 (a ^ n)` whenever `0 ≤ a` and `0 < n`. -/
theorem involutionMap_bijOn_Icc {a n : ℝ} (ha : 0 ≤ a) (hn : 0 < n) :
    Set.BijOn (involutionMap a n) (Set.Icc 0 (a ^ n)) (Set.Icc 0 (a ^ n)) := by
  refine ⟨fun x hx => involutionMap_mem_Icc ha hn hx.1 hx.2, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' := involutionMap_involutive_on_Icc ha hn hx.1 hx.2
    have hy' := involutionMap_involutive_on_Icc ha hn hy.1 hy.2
    rw [← hx', hxy, hy']
  · intro y hy
    exact ⟨involutionMap a n y, involutionMap_mem_Icc ha hn hy.1 hy.2,
      involutionMap_involutive_on_Icc ha hn hy.1 hy.2⟩

/-- **Concrete counterexample to unrestricted Eq. 6 (`paper.md:128,131`)**:
for positive integers `a = 1`, `x = 4`, and even exponent `n = 2`, the principal real root yields
`f(4) = 1` and `f(f(4)) = 0 ≠ 4`. -/
theorem involutionMap_counterexample_1_2_4 :
    involutionMap 1 2 4 = 1 ∧ involutionMap 1 2 (involutionMap 1 2 4) = 0 ∧
      involutionMap 1 2 (involutionMap 1 2 4) ≠ 4 := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    have hsq : ((2 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq]
    exact hsq
  have hf4 : involutionMap 1 2 4 = 1 := by
    simp only [involutionMap, h4]
    norm_num
  have hff4 : involutionMap 1 2 (involutionMap 1 2 4) = 0 := by
    rw [hf4]
    simp only [involutionMap]
    norm_num
  exact ⟨hf4, hff4, by rw [hff4]; norm_num⟩

/-- **General sharpness theorem for Eq. 6**: for any positive `a > 0`, any positive even integer
exponent `n = 2 * (k + 1)`, and any `x > a ^ n`, we have
`involutionMap a n (involutionMap a n x) < x`, so Eq. 6 fails throughout `(a ^ n, ∞)`. -/
theorem involutionMap_involutive_fail_even {a x : ℝ} {k : ℕ} (ha : 0 < a)
    (hx : a ^ ((2 * (k + 1) : ℕ) : ℝ) < x) :
    involutionMap a ((2 * (k + 1) : ℕ) : ℝ)
        (involutionMap a ((2 * (k + 1) : ℕ) : ℝ) x) < x := by
  set m : ℕ := 2 * (k + 1)
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real_pos
  have hm_even : Even m := ⟨k + 1, by omega⟩
  have han_nonneg : 0 ≤ a ^ (m : ℝ) := Real.rpow_nonneg ha.le (m : ℝ)
  have hx_pos : 0 < x := lt_of_le_of_lt han_nonneg hx
  set r : ℝ := x ^ (1 / (m : ℝ))
  have hr_gt_a : a < r := by
    have h1m_pos : 0 < 1 / (m : ℝ) := div_pos one_pos hm_real_pos
    calc
      a = (a ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
        rw [← Real.rpow_mul ha.le (m : ℝ) (1 / (m : ℝ)), mul_one_div_cancel hm_ne, Real.rpow_one]
      _ < x ^ (1 / (m : ℝ)) := Real.rpow_lt_rpow han_nonneg hx h1m_pos
  have hr_sub_a_pos : 0 < r - a := sub_pos.mpr hr_gt_a
  have hpow_even : ∀ y : ℝ, y ^ (m : ℝ) = y ^ m := fun y => Real.rpow_natCast y m
  have hf_eq : involutionMap a (m : ℝ) x = (r - a) ^ m := by
    simp only [involutionMap, hpow_even]
    have hneg : a - r = -(r - a) := by ring
    rw [hneg, hm_even.neg_pow]
  have hroot_f : (involutionMap a (m : ℝ) x) ^ (1 / (m : ℝ)) = r - a := by
    rw [hf_eq, ← Real.rpow_natCast (r - a) m, ← Real.rpow_mul hr_sub_a_pos.le (m : ℝ) (1 / (m : ℝ)),
      mul_one_div_cancel hm_ne, Real.rpow_one]
  have hff_eq : involutionMap a (m : ℝ) (involutionMap a (m : ℝ) x) = (2 * a - r) ^ m := by
    conv_lhs => rw [involutionMap]
    rw [hroot_f, hpow_even]
    congr 1
    ring
  have habs_lt : |2 * a - r| < r := by
    rw [abs_lt]
    constructor <;> linarith
  have hx_eq_rm : x = r ^ m := by
    rw [← Real.rpow_natCast r m, ← Real.rpow_mul hx_pos.le (1 / (m : ℝ)) (m : ℝ),
      one_div_mul_cancel hm_ne, Real.rpow_one]
  rw [hff_eq, hx_eq_rm]
  have hpow_abs : (2 * a - r) ^ m = |2 * a - r| ^ m := by
    rcases le_or_gt 0 (2 * a - r) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, hm_even.neg_pow]
  rw [hpow_abs]
  exact pow_lt_pow_left₀ habs_lt (abs_nonneg _) (Nat.ne_of_gt hm_pos)

/-- Signed odd `(2k + 1)`-th root on `ℝ`, extending `x ^ (1 / (2k + 1))` to negative reals. -/
noncomputable def oddRoot (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))
  else -((-x) ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))

/-- `(oddRoot k x) ^ (2 * k + 1) = x` for every `x : ℝ`. -/
theorem oddRoot_pow (k : ℕ) (x : ℝ) : (oddRoot k x) ^ (2 * k + 1) = x := by
  set m : ℕ := 2 * k + 1
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_odd : Odd m := ⟨k, rfl⟩
  unfold oddRoot
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hm_ne, Real.rpow_one]
  · have hnx : 0 ≤ -x := by linarith
    rw [hm_odd.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnx, one_div_mul_cancel hm_ne,
      Real.rpow_one, neg_neg]

/-- `oddRoot k (x ^ (2 * k + 1)) = x` for every `x : ℝ`. -/
theorem oddRoot_of_pow (k : ℕ) (x : ℝ) : oddRoot k (x ^ (2 * k + 1)) = x := by
  set m : ℕ := 2 * k + 1
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_odd : Odd m := ⟨k, rfl⟩
  unfold oddRoot
  rcases le_or_gt 0 x with hx | hx
  · have hpow : 0 ≤ x ^ m := pow_nonneg hx m
    simp only [hpow, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hm_ne, Real.rpow_one]
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hpow_neg : x ^ m < 0 := hm_odd.pow_neg hx
    have hnot : ¬ 0 ≤ x ^ m := not_le.mpr hpow_neg
    simp only [hnot, ↓reduceIte]
    have hneg_pow : -(x ^ m) = (-x) ^ m := (hm_odd.neg_pow x).symm
    rw [hneg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnx.le, mul_one_div_cancel hm_ne,
      Real.rpow_one, neg_neg]

/-- Signed odd-exponent involution map `x ↦ (a - oddRoot k x) ^ (2 * k + 1)` on `ℝ`. -/
noncomputable def oddInvolutionMap (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (a - oddRoot k x) ^ (2 * k + 1)

/-- For every odd exponent `2 * k + 1`, `oddInvolutionMap a k` is a global involution on all of
`ℝ` (removing the `x ≤ a^n` restriction of the even-exponent principal root). -/
theorem oddInvolutionMap_involutive (a : ℝ) (k : ℕ) :
    Function.Involutive (oddInvolutionMap a k) := by
  intro x
  simp only [oddInvolutionMap, oddRoot_of_pow, sub_sub_cancel, oddRoot_pow]

/-! ## 3. LCG, XOR, File-Key Binding, and Algorithm 2 Correctness -/

/-- Parameters `(seed, a, c, m)` of a Linear Congruential Generator (Algorithm 2, `LCG`). -/
@[ext]
structure LCGParams where
  /-- Initial seed `X₀`. -/
  seed : ℕ
  /-- Multiplier `a`. -/
  a : ℕ
  /-- Increment `c`. -/
  c : ℕ
  /-- Modulus `m`. -/
  m : ℕ

/-- One state transition `x ↦ (a * x + c) % m` of the Linear Congruential Generator
(Algorithm 2, `paper.md:270`). -/
def lcgStep (a c m x : ℕ) : ℕ :=
  (a * x + c) % m

/-- Arithmetic formula for `lcgStep a c m x`. -/
theorem lcgStep_eq (a c m x : ℕ) : lcgStep a c m x = (a * x + c) % m := by
  rfl

/-- Reducing the LCG state modulo `m` before a transition yields the same next state. -/
theorem lcgStep_mod_eq (a c m x : ℕ) : lcgStep a c m (x % m) = lcgStep a c m x := by
  simp only [lcgStep]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- `lcgStep a c m x` produces a residue strictly below `m` whenever `0 < m`. -/
theorem lcgStep_lt {a c m : ℕ} (hm : 0 < m) (x : ℕ) : lcgStep a c m x < m :=
  Nat.mod_lt _ hm

/-- Bit sequence of length `count` produced by `LCG(seed, a, c, m, count)`
(Algorithm 2, `paper.md:266-272`). -/
def lcgBits (seed a c m : ℕ) : ℕ → List Bool
  | 0 => []
  | count + 1 =>
    let next := lcgStep a c m seed
    (next % 2 == 1) :: lcgBits next a c m count

/-- `lcgBits` produces an empty list when `count = 0`. -/
@[simp]
theorem lcgBits_zero (seed a c m : ℕ) : lcgBits seed a c m 0 = [] := by
  rfl

/-- Unfolding one step of `lcgBits`. -/
@[simp]
theorem lcgBits_succ (seed a c m count : ℕ) :
    lcgBits seed a c m (count + 1) =
      (lcgStep a c m seed % 2 == 1) :: lcgBits (lcgStep a c m seed) a c m count := by
  rfl

/-- `lcgBits` always produces exactly `count` bits. -/
@[simp]
theorem lcgBits_length (seed a c m count : ℕ) :
    (lcgBits seed a c m count).length = count := by
  induction count generalizing seed with
  | zero => rfl
  | succ k ih => simp only [lcgBits_succ, List.length_cons, ih]

/-- Concrete Section 4 parameters `Rand(·) = N1 = (X₀ = 9741, a = 1674, c = 1234, m = 231)`
(`paper.md:375`). -/
def n1Params : LCGParams :=
  { seed := 9741, a := 1674, c := 1234, m := 231 }

/-- The modulus `m = 231` of `n1Params` is positive. -/
theorem n1Params_m_pos : 0 < n1Params.m := by
  decide

/-- Concrete Section 4 parameters `Rep(·) = N2 = (X₀ = 9123, a = 1324, c = 2234, m = 432)`
(`paper.md:375`). -/
def n2Params : LCGParams :=
  { seed := 9123, a := 1324, c := 2234, m := 432 }

/-- Bitwise XOR of two bit lists up to the minimum of their lengths (Algorithm 2,
`paper.md:273-277`, and Eq. 7, `paper.md:135`). -/
def xorBits (d₁ d₂ : List Bool) : List Bool :=
  List.zipWith xor d₁ d₂

/-- `xorBits` is pointwise `List.zipWith xor`. -/
theorem xorBits_eq_zipWith (d₁ d₂ : List Bool) : xorBits d₁ d₂ = List.zipWith xor d₁ d₂ := by
  rfl

/-- `xorBits` on an empty left operand is empty. -/
@[simp]
theorem xorBits_nil_left (d : List Bool) : xorBits [] d = [] := by
  rfl

/-- `xorBits` on an empty right operand is empty. -/
@[simp]
theorem xorBits_nil_right (d : List Bool) : xorBits d [] = [] := by
  cases d <;> rfl

/-- `xorBits` on cons cells computes bitwise XOR head-by-head. -/
@[simp]
theorem xorBits_cons (b₁ b₂ : Bool) (d₁ d₂ : List Bool) :
    xorBits (b₁ :: d₁) (b₂ :: d₂) = (b₁ ^^ b₂) :: xorBits d₁ d₂ := by
  rfl

/-- The length of `xorBits d₁ d₂` is `min d₁.length d₂.length`. -/
@[simp]
theorem xorBits_length (d₁ d₂ : List Bool) :
    (xorBits d₁ d₂).length = min d₁.length d₂.length := by
  simp [xorBits]

/-- `xorBits` is commutative. -/
theorem xorBits_comm (d₁ d₂ : List Bool) : xorBits d₁ d₂ = xorBits d₂ d₁ := by
  induction d₁ generalizing d₂ with
  | nil => simp
  | cons b₁ t₁ ih =>
    cases d₂ with
    | nil => simp
    | cons b₂ t₂ =>
      simp only [xorBits_cons, Bool.xor_comm, ih]

/-- `xorBits` is associative. -/
theorem xorBits_assoc (d₁ d₂ d₃ : List Bool) :
    xorBits (xorBits d₁ d₂) d₃ = xorBits d₁ (xorBits d₂ d₃) := by
  induction d₁ generalizing d₂ d₃ with
  | nil => simp
  | cons b₁ t₁ ih =>
    cases d₂ with
    | nil => simp
    | cons b₂ t₂ =>
      cases d₃ with
      | nil => simp
      | cons b₃ t₃ =>
        simp only [xorBits_cons, Bool.xor_assoc, ih]

/-- XORing twice with a keystream `r` of length at least `d.length` recovers `d`. -/
theorem xorBits_involutive {d r : List Bool} (h : d.length ≤ r.length) :
    xorBits (xorBits d r) r = d := by
  induction d generalizing r with
  | nil => simp
  | cons b t ih =>
    cases r with
    | nil => simp at h
    | cons k rk =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp only [xorBits_cons, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, ih h]

/-- XORing with a list of `false` bits of length at least `d.length` leaves `d` unchanged. -/
theorem xorBits_replicate_false {d : List Bool} {n : ℕ} (h : d.length ≤ n) :
    xorBits d (List.replicate n false) = d := by
  induction d generalizing n with
  | nil => simp
  | cons b t ih =>
    cases n with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp only [List.replicate_succ, xorBits_cons, Bool.xor_false, ih h]

/-- File-binding key `FK_i = a_i ⊕ x_i` (Section 3.2, Eq. 7, `paper.md:135`). -/
def fileKey (keyBits fileNameBits : List Bool) : List Bool :=
  xorBits keyBits fileNameBits

/-- Changing a file name `x₁ ≠ x₂` (with length at most `keyBits.length`) strictly changes the
derived file key `FK_i = a_i ⊕ x_i` (Section 3.2, Eq. 7, `paper.md:132-136`). -/
theorem fileKey_injective {keyBits x₁ x₂ : List Bool}
    (h₁ : x₁.length ≤ keyBits.length) (h₂ : x₂.length ≤ keyBits.length)
    (heq : fileKey keyBits x₁ = fileKey keyBits x₂) : x₁ = x₂ := by
  have h1' : xorBits (xorBits x₁ keyBits) keyBits = x₁ := xorBits_involutive h₁
  have h2' : xorBits (xorBits x₂ keyBits) keyBits = x₂ := xorBits_involutive h₂
  have hcomm : xorBits x₁ keyBits = xorBits x₂ keyBits := by
    rw [xorBits_comm, ← fileKey, heq, fileKey, xorBits_comm]
  rw [← h1', hcomm, h2']

/-- Discrete bit value `(a - b^(1/n))^n` of `InvolutionCipher` on `b ∈ {false, true}`:
`false ↦ a ^ n` and `true ↦ (a - 1) ^ n` (Algorithm 2, `paper.md:281`). -/
def involutionBit (a n : ℕ) (b : Bool) : ℕ :=
  if b then (a - 1) ^ n else a ^ n

/-- `involutionBit` on `false` equals `a ^ n`. -/
@[simp]
theorem involutionBit_false (a n : ℕ) : involutionBit a n false = a ^ n := by
  rfl

/-- `involutionBit` on `true` equals `(a - 1) ^ n`. -/
@[simp]
theorem involutionBit_true (a n : ℕ) : involutionBit a n true = (a - 1) ^ n := by
  rfl

/-- Agreement between discrete `involutionBit a n b` and the real formula
`involutionMap (a : ℝ) (n : ℝ) (if b then 1 else 0)` for `1 ≤ a` and `1 ≤ n`. -/
theorem involutionMap_bit_eq {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (b : Bool) :
    involutionMap (a : ℝ) (n : ℝ) (if b then 1 else 0) = (involutionBit a n b : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1n_ne : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hn_pos)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, involutionMap, Real.zero_rpow h1n_ne, sub_zero,
      Real.rpow_natCast, involutionBit_false, Nat.cast_pow]
  · simp only [↓reduceIte, involutionMap, Real.one_rpow, Real.rpow_natCast, involutionBit_true,
      Nat.cast_pow, Nat.cast_sub ha, Nat.cast_one]

/-- For `1 ≤ a` and `1 ≤ n`, `involutionBit a n` maps `false` and `true` to distinct natural
numbers (`(a - 1)^n < a^n`), so it is injective on `Bool`. -/
theorem involutionBit_injective {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Function.Injective (involutionBit a n) := by
  intro b₁ b₂ h
  have hlt : (a - 1) ^ n < a ^ n :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  cases b₁ <;> cases b₂
  · rfl
  · simp only [involutionBit_false, involutionBit_true] at h
    omega
  · simp only [involutionBit_true, involutionBit_false] at h
    omega
  · rfl

/-- Applying `involutionMap a n` twice on any bit `b ∈ {0, 1}` recovers the bit whenever `1 ≤ a`
and `0 < n` (special case of `involutionMap_involutive_on_Icc`). -/
theorem involutionMap_involutive_bit {a n : ℝ} (ha : 1 ≤ a) (hn : 0 < n) (b : Bool) :
    involutionMap a n (involutionMap a n (if b then 1 else 0)) = if b then 1 else 0 := by
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have h1le : (1 : ℝ) ≤ a ^ n := Real.one_le_rpow ha hn.le
  cases b
  · exact involutionMap_involutive_on_Icc ha0 hn le_rfl (Real.rpow_nonneg ha0 n)
  · exact involutionMap_involutive_on_Icc ha0 hn zero_le_one h1le

/-- Bit-by-bit real involution stream cipher `InvolutionCipher(data, secret_key, n)`
(Algorithm 2, `paper.md:278-283`). -/
noncomputable def involutionCipher (a n : ℝ) (data : List Bool) : List ℝ :=
  data.map fun b => involutionMap a n (if b then 1 else 0)

/-- The length of `involutionCipher a n data` equals `data.length`. -/
@[simp]
theorem involutionCipher_length (a n : ℝ) (data : List Bool) :
    (involutionCipher a n data).length = data.length := by
  simp [involutionCipher]

/-- Elementwise characterization of `involutionCipher`. -/
theorem involutionCipher_getElem (a n : ℝ) (data : List Bool) (i : ℕ) (hi : i < data.length) :
    (involutionCipher a n data)[i]'(by simpa using hi) =
      involutionMap a n (if data[i] then 1 else 0) := by
  simp [involutionCipher]

/-- Inverse of `involutionCipher`: applies `involutionMap a n` elementwise and recovers each bit. -/
noncomputable def decryptInvolutionCipher (a n : ℝ) (ct : List ℝ) : List Bool := by
  classical
  exact ct.map fun c => decide (involutionMap a n c = 1)

/-- `decryptInvolutionCipher` recovers `data` from `involutionCipher a n data` whenever `1 ≤ a`
and `0 < n`. -/
theorem decryptInvolutionCipher_involutionCipher {a n : ℝ} (ha : 1 ≤ a) (hn : 0 < n)
    (data : List Bool) :
    decryptInvolutionCipher a n (involutionCipher a n data) = data := by
  classical
  simp only [decryptInvolutionCipher, involutionCipher, List.map_map]
  refine List.map_id'' ?_ data
  intro b
  simp only [Function.comp_apply, involutionMap_involutive_bit ha hn b]
  cases b <;> norm_num

/-- Full Algorithm 2 encryption `EncryptData`: generates `count` LCG bits, XORs with `data`, and
applies `InvolutionCipher` (`paper.md:284-288`). -/
noncomputable def encryptData (data : List Bool) (p : LCGParams) (count : ℕ) (a n : ℝ) : List ℝ :=
  involutionCipher a n (xorBits data (lcgBits p.seed p.a p.c p.m count))

/-- Full Algorithm 2 decryption: applies `decryptInvolutionCipher` and XORs with the same LCG
keystream. -/
noncomputable def decryptData (ct : List ℝ) (p : LCGParams) (count : ℕ) (a n : ℝ) : List Bool :=
  xorBits (decryptInvolutionCipher a n ct) (lcgBits p.seed p.a p.c p.m count)

/-- **Algorithm 2 Round-Trip Correctness (`paper.md:265-289`)**: whenever `1 ≤ a`, `0 < n`, and
`data.length ≤ count`, `decryptData` recovers `data` identically from `encryptData`. -/
theorem decryptData_encryptData {a n : ℝ} (ha : 1 ≤ a) (hn : 0 < n)
    (p : LCGParams) {count : ℕ} {data : List Bool} (hcount : data.length ≤ count) :
    decryptData (encryptData data p count a n) p count a n = data := by
  simp only [decryptData, encryptData, decryptInvolutionCipher_involutionCipher ha hn]
  exact xorBits_involutive (by simpa only [lcgBits_length] using hcount)

/-! ## 4. Section 4 LCG Parameter Analysis (`N1` and `N2`, `paper.md:375`) -/

/-- Any LCG whose multiplier `a`, increment `c`, and modulus `m` are all even produces an even
state at every step, and therefore generates the constant all-`false` bitstream. -/
theorem lcgBits_all_false_of_even {seed a c m : ℕ} (ha : Even a) (hc : Even c) (hm : Even m)
    (count : ℕ) :
    lcgBits seed a c m count = List.replicate count false := by
  induction count generalizing seed with
  | zero => rfl
  | succ k ih =>
    have hstep_even : Even (lcgStep a c m seed) := by
      rcases ha with ⟨a', rfl⟩
      rcases hc with ⟨c', rfl⟩
      rcases hm with ⟨m', rfl⟩
      have hsum : (a' + a') * seed + (c' + c') = 2 * (a' * seed + c') := by ring
      have hmod : (2 * (a' * seed + c')) % (2 * m') = 2 * ((a' * seed + c') % m') :=
        Nat.mul_mod_mul_left 2 (a' * seed + c') m'
      refine ⟨(a' * seed + c') % m', ?_⟩
      unfold lcgStep
      rw [hsum, show m' + m' = 2 * m' by omega, hmod]
      omega
    have hbit : (lcgStep a c m seed % 2 == 1) = false := by
      rcases hstep_even with ⟨q, hq⟩
      have hmod2 : lcgStep a c m seed % 2 = 0 := by omega
      simp [hmod2]
    simp only [lcgBits_succ, hbit, List.replicate_succ, ih]

/-- **Section 4 `N2` degeneracy (`paper.md:375`)**: for `Rep(·) = N2 = (9123, 1324, 2234, 432)`,
all parameters `(a, c, m)` are even, so `N2` outputs the all-`false` bitstream and XORing `N1`
with `N2` leaves `N1` unchanged. -/
theorem section4_n2_degenerate (count : ℕ) :
    lcgBits n2Params.seed n2Params.a n2Params.c n2Params.m count = List.replicate count false ∧
      xorBits (lcgBits n1Params.seed n1Params.a n1Params.c n1Params.m count)
        (lcgBits n2Params.seed n2Params.a n2Params.c n2Params.m count) =
        lcgBits n1Params.seed n1Params.a n1Params.c n1Params.m count := by
  have hn2 : lcgBits n2Params.seed n2Params.a n2Params.c n2Params.m count =
      List.replicate count false :=
    lcgBits_all_false_of_even ⟨662, by decide⟩ ⟨1117, by decide⟩ ⟨216, by decide⟩ count
  refine ⟨hn2, ?_⟩
  rw [hn2]
  exact xorBits_replicate_false (by simp)

/-- Non-degeneracy of the first Section 4 LCG `N1 = (9741, 1674, 1234, 231)`: its first 4 bits
contain both `false` and `true`. -/
theorem section4_n1_first_four_bits :
    lcgBits n1Params.seed n1Params.a n1Params.c n1Params.m 4 = [true, true, true, false] := by
  decide

end Papers.arxiv_2512_21525
