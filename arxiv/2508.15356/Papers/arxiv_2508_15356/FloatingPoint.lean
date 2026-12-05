module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
public import Papers.arxiv_2508_15356.SolanContinuity
public import Papers.arxiv_2508_15356.DoubleExponentialPatience
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Floating-Point Arithmetic, Distribution Approximation, and Floating-Point ε-NE

This module formalizes the floating-point machinery of Section 3 of Asadi, Brice, Chatterjee,
and Thejaswini (`arXiv:2508.15356`, `main.tex:692-796`):

* `FloatNum`, `InFloatSet ℓ` (`ℱ(ℓ)`), `IsClose ℓ i` (`(ℓ, i)`-closeness), and
  `InFloatDistSet ℓ` (`𝒟(ℓ)`).
* Computable finite-precision operations `fpNorm`, `fpAdd`, `fpMul`, `fpDiv`, and `fpSumList`
  with exact `(ℓ, ·)`-closeness guarantees (FM13 Lemmas 1 and 4) and polynomial exponent-bit
  growth bounds.
* `fm13_lemma5_approx_dist`: Frederiksen–Miltersen [FM13] Lemma 5 (`main.tex:769-775`).
* `exists_floatingPoint_epsConstrainedNE`: Lemma `lem:floating-point-eps-nash`
  (`main.tex:763-766`), together with the exponent-bounded version combining
  `lem:double-exponential-patience` for succinct polynomial-size witness representations.
-/

public section

namespace Papers.arxiv_2508_15356

/-! ### Floating-point numbers, `ℱ(ℓ)`, `(ℓ, i)`-closeness, and `𝒟(ℓ)` -/

/-- A nonnegative dyadic floating-point number `mantissa * 2 ^ exp` (`main.tex:698-702`). -/
@[ext] structure FloatNum where
  /-- Nonnegative integer mantissa `m ∈ {0, ..., 2^ℓ - 1}`. -/
  mantissa : ℕ
  /-- Integer binary exponent `e ∈ ℤ`. -/
  exp : ℤ
  deriving DecidableEq, Repr

/-- Real value `m * 2 ^ e` of a floating-point number. -/
@[expose] noncomputable def FloatNum.val (f : FloatNum) : ℝ :=
  (f.mantissa : ℝ) * (2 : ℝ) ^ f.exp

/-- Precision predicate `m < 2 ^ ℓ` characterizing membership in `ℱ(ℓ)`. -/
@[expose] def FloatNum.IsPrec (ℓ : ℕ) (f : FloatNum) : Prop :=
  f.mantissa < 2 ^ ℓ

theorem FloatNum.val_eq_mul (f : FloatNum) : f.val = (f.mantissa : ℝ) * (2 : ℝ) ^ f.exp := rfl

theorem FloatNum.val_zero_mantissa (e : ℤ) : (FloatNum.mk 0 e).val = 0 := by
  simp [FloatNum.val]

theorem FloatNum.val_one_zero : (FloatNum.mk 1 0).val = 1 := by
  simp [FloatNum.val]

theorem FloatNum.isPrec_iff (ℓ : ℕ) (f : FloatNum) : f.IsPrec ℓ ↔ f.mantissa < 2 ^ ℓ := Iff.rfl

theorem FloatNum.val_nonneg (f : FloatNum) : 0 ≤ f.val :=
  mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num : (0 : ℝ) < 2) f.exp).le

theorem FloatNum.val_eq_zero_iff (f : FloatNum) : f.val = 0 ↔ f.mantissa = 0 := by
  have h2 : (2 : ℝ) ^ f.exp ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) f.exp).ne'
  simp [FloatNum.val, h2]

theorem FloatNum.val_pos_iff (f : FloatNum) : 0 < f.val ↔ 0 < f.mantissa := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ f.exp := zpow_pos (by norm_num : (0 : ℝ) < 2) f.exp
  constructor
  · intro h
    by_contra h0
    have hm : f.mantissa = 0 := by omega
    rw [(f.val_eq_zero_iff).mpr hm] at h
    exact lt_irrefl 0 h
  · intro h
    exact mul_pos (Nat.cast_pos.mpr h) h2

/-- The set `ℱ(ℓ)` of real numbers representable as `ℓ`-bit floating-point numbers
(`main.tex:699-702`). -/
@[expose] def InFloatSet (ℓ : ℕ) (x : ℝ) : Prop :=
  ∃ f : FloatNum, f.IsPrec ℓ ∧ f.val = x

/-- Base shrinkage factor `1 - 2 ^ (1 - ℓ)` governing `(ℓ, i)`-closeness. -/
@[expose] noncomputable def closeFactor (ℓ : ℕ) : ℝ :=
  1 - (2 : ℝ) ^ (1 - (ℓ : ℤ))

theorem closeFactor_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 < closeFactor ℓ := by
  unfold closeFactor
  have h1 : (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h2 : (2 : ℝ) ^ (-1 : ℤ) = (1 : ℝ) / 2 := by norm_num
  rw [h2] at h1; linarith

theorem closeFactor_le_one (ℓ : ℕ) : closeFactor ℓ ≤ 1 := by
  unfold closeFactor
  have h : 0 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) := (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
  linarith

/-- `(ℓ, i)`-closeness of two nonnegative real numbers (`main.tex:709-711`):
for positive reals, equivalent to `relDist x y ≤ (1 - 2^(1 - ℓ)) ^ (-i) - 1`; at zero, enforces
`x = 0 ↔ y = 0`. -/
@[expose] def IsClose (ℓ i : ℕ) (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ closeFactor ℓ ^ i * x ≤ y ∧ closeFactor ℓ ^ i * y ≤ x

theorem isClose_iff_relDist {ℓ i : ℕ} (hℓ : 2 ≤ ℓ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IsClose ℓ i x y ↔ relDist x y ≤ (closeFactor ℓ) ^ (-(i : ℤ)) - 1 := by
  have hc : 0 < closeFactor ℓ := closeFactor_pos hℓ
  have hci : 0 < closeFactor ℓ ^ i := pow_pos hc i
  have hinv : (closeFactor ℓ) ^ (-(i : ℤ)) = (closeFactor ℓ ^ i)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hrd : relDist x y = max (x / y) (y / x) - 1 := relDist_of_pos hx hy
  rw [hrd, hinv, sub_le_sub_iff_right, max_le_iff]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    constructor
    · exact (div_le_iff₀ hy).mpr (by rw [mul_comm]; exact (le_mul_inv_iff₀ hci).mpr (by linarith))
    · exact (div_le_iff₀ hx).mpr (by rw [mul_comm]; exact (le_mul_inv_iff₀ hci).mpr (by linarith))
  · rintro ⟨h1, h2⟩
    refine ⟨hx.le, hy.le, ?_, ?_⟩
    · rw [div_le_iff₀ hy] at h1
      have := mul_le_mul_of_nonneg_left h1 hci.le
      rwa [← mul_assoc, mul_inv_cancel₀ hci.ne', one_mul] at this
    · rw [div_le_iff₀ hx] at h2
      have := mul_le_mul_of_nonneg_left h2 hci.le
      rwa [← mul_assoc, mul_inv_cancel₀ hci.ne', one_mul] at this

theorem IsClose.refl {ℓ : ℕ} {x : ℝ} (hx : 0 ≤ x) : IsClose ℓ 0 x x := by
  simp [IsClose, hx]

theorem IsClose.zero_zero (ℓ i : ℕ) : IsClose ℓ i 0 0 := by
  simp [IsClose]

theorem IsClose.symm {ℓ i : ℕ} {x y : ℝ} (h : IsClose ℓ i x y) : IsClose ℓ i y x :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Monotonicity of `(ℓ, i)`-closeness in `i`. -/
theorem IsClose.mono {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) (hij : i ≤ j) {x y : ℝ}
    (h : IsClose ℓ i x y) : IsClose ℓ j x y := by
  have hc0 : 0 ≤ closeFactor ℓ := (closeFactor_pos hℓ).le
  have hc1 : closeFactor ℓ ≤ 1 := closeFactor_le_one ℓ
  have hpow : closeFactor ℓ ^ j ≤ closeFactor ℓ ^ i := pow_le_pow_of_le_one hc0 hc1 hij
  exact ⟨h.1, h.2.1, (mul_le_mul_of_nonneg_right hpow h.1).trans h.2.2.1,
    (mul_le_mul_of_nonneg_right hpow h.2.1).trans h.2.2.2⟩

/-- **FM13 Lemma 1 (Transitivity of `(ℓ, ·)`-closeness, `main.tex:733-736`)**:
if `x` is `(ℓ, i)`-close to `y` and `y` is `(ℓ, j)`-close to `z`, then `x` is `(ℓ, i + j)`-close
to `z`. -/
theorem IsClose.trans {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {x y z : ℝ}
    (hxy : IsClose ℓ i x y) (hyz : IsClose ℓ j y z) : IsClose ℓ (i + j) x z := by
  have hc : 0 ≤ closeFactor ℓ := (closeFactor_pos hℓ).le
  refine ⟨hxy.1, hyz.2.1, ?_, ?_⟩
  · calc closeFactor ℓ ^ (i + j) * x
        = closeFactor ℓ ^ j * (closeFactor ℓ ^ i * x) := by rw [pow_add]; ring
      _ ≤ closeFactor ℓ ^ j * y := mul_le_mul_of_nonneg_left hxy.2.2.1 (pow_nonneg hc j)
      _ ≤ z := hyz.2.2.1
  · calc closeFactor ℓ ^ (i + j) * z
        = closeFactor ℓ ^ i * (closeFactor ℓ ^ j * z) := by rw [pow_add]; ring
      _ ≤ closeFactor ℓ ^ i * y := mul_le_mul_of_nonneg_left hyz.2.2.2 (pow_nonneg hc i)
      _ ≤ x := hxy.2.2.2

theorem IsClose.add {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {x x' y y' : ℝ}
    (hx : IsClose ℓ i x x') (hy : IsClose ℓ j y y') :
    IsClose ℓ (max i j) (x + y) (x' + y') := by
  have hx' := hx.mono hℓ (le_max_left i j)
  have hy' := hy.mono hℓ (le_max_right i j)
  refine ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, ?_, ?_⟩
  · rw [mul_add]; exact add_le_add hx'.2.2.1 hy'.2.2.1
  · rw [mul_add]; exact add_le_add hx'.2.2.2 hy'.2.2.2

theorem IsClose.mul {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {x x' y y' : ℝ}
    (hx : IsClose ℓ i x x') (hy : IsClose ℓ j y y') :
    IsClose ℓ (i + j) (x * y) (x' * y') := by
  have hc : 0 ≤ closeFactor ℓ := (closeFactor_pos hℓ).le
  refine ⟨mul_nonneg hx.1 hy.1, mul_nonneg hx.2.1 hy.2.1, ?_, ?_⟩
  · calc closeFactor ℓ ^ (i + j) * (x * y)
        = (closeFactor ℓ ^ i * x) * (closeFactor ℓ ^ j * y) := by rw [pow_add]; ring
      _ ≤ x' * y' := mul_le_mul hx.2.2.1 hy.2.2.1
          (mul_nonneg (pow_nonneg hc j) hy.1) hx.2.1
  · calc closeFactor ℓ ^ (i + j) * (x' * y')
        = (closeFactor ℓ ^ i * x') * (closeFactor ℓ ^ j * y') := by rw [pow_add]; ring
      _ ≤ x * y := mul_le_mul hx.2.2.2 hy.2.2.2
          (mul_nonneg (pow_nonneg hc j) hy.2.1) hx.1

theorem IsClose.div {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {x x' y y' : ℝ}
    (hx : IsClose ℓ i x x') (hy : IsClose ℓ j y y') (hy_pos : 0 < y) :
    IsClose ℓ (i + j) (x / y) (x' / y') := by
  have hc : 0 < closeFactor ℓ := closeFactor_pos hℓ
  have hy'_pos : 0 < y' := lt_of_lt_of_le (mul_pos (pow_pos hc j) hy_pos) hy.2.2.1
  refine ⟨div_nonneg hx.1 hy_pos.le, div_nonneg hx.2.1 hy'_pos.le, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_div_iff₀ hy_pos hy'_pos]
    calc closeFactor ℓ ^ (i + j) * x * y'
        = (closeFactor ℓ ^ i * x) * (closeFactor ℓ ^ j * y') := by rw [pow_add]; ring
      _ ≤ x' * y := mul_le_mul hx.2.2.1 hy.2.2.2 (mul_nonneg (pow_nonneg hc.le j) hy'_pos.le) hx.2.1
  · rw [mul_div_assoc', div_le_div_iff₀ hy'_pos hy_pos]
    calc closeFactor ℓ ^ (i + j) * x' * y
        = (closeFactor ℓ ^ i * x') * (closeFactor ℓ ^ j * y) := by rw [pow_add]; ring
      _ ≤ x * y' := mul_le_mul hx.2.2.2 hy.2.2.1 (mul_nonneg (pow_nonneg hc.le j) hy_pos.le) hx.1

theorem IsClose.sum {ι : Type*} {ℓ k : ℕ} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ a ∈ s, IsClose ℓ k (f a) (g a)) :
    IsClose ℓ k (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1, Finset.sum_nonneg fun a ha => (h a ha).2.1,
    ?_, ?_⟩
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => (h a ha).2.2.1
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun a ha => (h a ha).2.2.2

theorem IsClose.eq_zero_iff {ℓ i : ℕ} (hℓ : 2 ≤ ℓ) {x y : ℝ} (h : IsClose ℓ i x y) :
    x = 0 ↔ y = 0 := by
  have hc : 0 < closeFactor ℓ ^ i := pow_pos (closeFactor_pos hℓ) i
  constructor
  · intro hx
    have h2 := h.2.2.2
    rw [hx] at h2
    have : y ≤ 0 := nonpos_of_mul_nonpos_right h2 hc
    exact le_antisymm this h.2.1
  · intro hy
    have h1 := h.2.2.1
    rw [hy] at h1
    have : x ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
    exact le_antisymm this h.1

/-- Converting `(ℓ, i)`-closeness into `RelClose` via Bernoulli's inequality
(`main.tex:778-783`). -/
theorem IsClose.relClose_of_small {ℓ i : ℕ} (hℓ : 2 ≤ ℓ)
    (hsmall : (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ 1 / 2) {x y : ℝ} (h : IsClose ℓ i x y) :
    RelClose (4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) x y := by
  have h2pow : (2 : ℝ) ^ (1 - (ℓ : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hneg : (-2 : ℝ) ≤ -((2 : ℝ) ^ (1 - (ℓ : ℤ))) := by
    have := closeFactor_pos hℓ; unfold closeFactor at this; linarith
  have hbern : 1 - (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ closeFactor ℓ ^ i := by
    have h1 := one_add_mul_le_pow hneg i
    have hsub : 1 + -((2 : ℝ) ^ (1 - (ℓ : ℤ))) = closeFactor ℓ := by unfold closeFactor; ring
    rw [hsub] at h1
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ closeFactor ℓ ^ i := by linarith
  have hmul_le : 1 ≤ (1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * closeFactor ℓ ^ i := by
    have h2 : (1 + 2 * (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ))) *
        (1 - (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ))) ≥ 1 := by
      have hpos : 0 ≤ (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) :=
        mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
      nlinarith
    have h4 : 1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) =
        1 + 2 * (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by rw [h2pow]; ring
    rw [h4]
    have hpos1 : 0 ≤ 1 + 2 * (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) := by
      have : 0 ≤ (i : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) :=
        mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hbern hpos1)
  have hfac_nonneg : 0 ≤ 1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    have : 0 ≤ (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
      mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
    linarith
  constructor
  · calc x = 1 * x := (one_mul x).symm
      _ ≤ ((1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * closeFactor ℓ ^ i) * x :=
          mul_le_mul_of_nonneg_right hmul_le h.1
      _ = (1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * (closeFactor ℓ ^ i * x) := by ring
      _ ≤ (1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * y :=
          mul_le_mul_of_nonneg_left h.2.2.1 hfac_nonneg
  · calc y = 1 * y := (one_mul y).symm
      _ ≤ ((1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * closeFactor ℓ ^ i) * y :=
          mul_le_mul_of_nonneg_right hmul_le h.2.1
      _ = (1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * (closeFactor ℓ ^ i * y) := by ring
      _ ≤ (1 + 4 * (i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))) * x :=
          mul_le_mul_of_nonneg_left h.2.2.2 hfac_nonneg

/-- Floating-point probability distribution set `𝒟(ℓ)` over a finite support `s`
(`main.tex:720-725`). -/
@[expose] def InFloatDistSet {α : Type*} (ℓ : ℕ) (s : Finset α) (d : α → ℝ) : Prop :=
  ∃ w : α → FloatNum,
    (∀ a ∈ s, (w a).IsPrec ℓ) ∧
    (0 < ∑ a ∈ s, (w a).val) ∧
    (∀ a ∈ s, d a = (w a).val / ∑ b ∈ s, (w b).val) ∧
    IsClose ℓ s.card (∑ a ∈ s, (w a).val) 1

/-! ### Executable finite-precision arithmetic (`⊕^ℓ, ⊗^ℓ, ⊘^ℓ`, FM13 Lemma 4) -/

/-- Normalize and truncate `m * 2 ^ e` to an `ℓ`-bit floating-point number. -/
@[expose] def fpNorm (ℓ : ℕ) (m : ℕ) (e : ℤ) : FloatNum :=
  if m = 0 then ⟨0, 0⟩
  else
    let s := m.size
    if s ≤ ℓ then ⟨m, e⟩
    else
      let k := s - ℓ
      ⟨m / 2 ^ k, e + (k : ℤ)⟩

theorem fpNorm_isPrec (ℓ m : ℕ) (e : ℤ) : (fpNorm ℓ m e).IsPrec ℓ := by
  unfold fpNorm FloatNum.IsPrec
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    by_cases hs : m.size ≤ ℓ
    · simp only [hs, ↓reduceIte]
      exact (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by omega) hs)
    · simp only [hs, ↓reduceIte]
      have hlt : m < 2 ^ m.size := Nat.lt_size_self m
      have hpow : 2 ^ m.size = 2 ^ ℓ * 2 ^ (m.size - ℓ) := by rw [← pow_add]; congr 1; omega
      rw [hpow] at hlt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

theorem fpNorm_val_le (ℓ m : ℕ) (e : ℤ) :
    (fpNorm ℓ m e).val ≤ (m : ℝ) * (2 : ℝ) ^ e := by
  unfold fpNorm FloatNum.val
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    by_cases hs : m.size ≤ ℓ
    · simp only [hs, ↓reduceIte]; exact le_rfl
    · simp only [hs, ↓reduceIte]
      have hdiv : (m / 2 ^ (m.size - ℓ)) * 2 ^ (m.size - ℓ) ≤ m := Nat.div_mul_le_self m _
      have hcast : ((m / 2 ^ (m.size - ℓ) : ℕ) : ℝ) * (2 : ℝ) ^ (m.size - ℓ) ≤ (m : ℝ) := by
        exact_mod_cast hdiv
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      calc ((m / 2 ^ (m.size - ℓ) : ℕ) : ℝ) * ((2 : ℝ) ^ e * (2 : ℝ) ^ (m.size - ℓ))
          = (((m / 2 ^ (m.size - ℓ) : ℕ) : ℝ) * (2 : ℝ) ^ (m.size - ℓ)) * (2 : ℝ) ^ e := by ring
        _ ≤ (m : ℝ) * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right hcast h2pos.le

theorem fpNorm_isClose {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (e : ℤ) :
    IsClose ℓ 1 (fpNorm ℓ m e).val ((m : ℝ) * (2 : ℝ) ^ e) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have hval_le := fpNorm_val_le ℓ m e
  have hc1 : closeFactor ℓ ≤ 1 := closeFactor_le_one ℓ
  refine ⟨(fpNorm ℓ m e).val_nonneg, mul_nonneg (Nat.cast_nonneg m) h2pos.le,
    ?_, ?_⟩
  · calc closeFactor ℓ ^ 1 * (fpNorm ℓ m e).val
        = closeFactor ℓ * (fpNorm ℓ m e).val := by rw [pow_one]
      _ ≤ 1 * (fpNorm ℓ m e).val :=
          mul_le_mul_of_nonneg_right hc1 (fpNorm ℓ m e).val_nonneg
      _ ≤ (m : ℝ) * (2 : ℝ) ^ e := by linarith
  · rw [pow_one]
    unfold fpNorm FloatNum.val
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      by_cases hs : m.size ≤ ℓ
      · simp only [hs, ↓reduceIte]
        calc closeFactor ℓ * ((m : ℝ) * (2 : ℝ) ^ e)
            ≤ 1 * ((m : ℝ) * (2 : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_right hc1 (mul_nonneg (Nat.cast_nonneg m) h2pos.le)
          _ = (m : ℝ) * (2 : ℝ) ^ e := one_mul _
      · simp only [hs, ↓reduceIte]
        set k := m.size - ℓ
        have hpos_m : 0 < m := Nat.pos_of_ne_zero hm
        have hge_pow : 2 ^ (m.size - 1) ≤ m := by
          have h := Nat.size_le.not.mp (show ¬ m.size ≤ m.size - 1 by
            have : 1 ≤ m.size := Nat.pos_iff_ne_zero.mpr (by
              intro h0; exact hm (Nat.size_eq_zero.mp h0))
            omega)
          exact not_lt.mp h
        have hmod : m < (m / 2 ^ k + 1) * 2 ^ k := by
          have := Nat.lt_div_mul_add (a := m) (b := 2 ^ k) (Nat.two_pow_pos k)
          linarith
        have hge_mul : 2 ^ (ℓ - 1) * 2 ^ k ≤ m := by
          rw [← pow_add]
          exact (Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega)).trans hge_pow
        have hcast_mod : (m : ℝ) ≤ ((m / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
          have : m ≤ (m / 2 ^ k) * 2 ^ k + 2 ^ k := by linarith
          exact_mod_cast this
        have hcast_ge : (2 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hge_mul
        have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (m : ℝ) := by
          have h1 : (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (2 : ℝ) ^ (ℓ - 1) = 1 := by
            rw [show ((2 : ℝ) ^ (ℓ - 1)) = (2 : ℝ) ^ ((ℓ : ℤ) - 1) by
              rw [← zpow_natCast]; congr 1; omega]
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            simp
          calc (2 : ℝ) ^ k = 1 * (2 : ℝ) ^ k := (one_mul _).symm
            _ = (2 : ℝ) ^ (1 - (ℓ : ℤ)) * ((2 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ k) := by
                rw [← mul_assoc, h1, one_mul]
            _ ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (m : ℝ) :=
                mul_le_mul_of_nonneg_left hcast_ge (zpow_pos (by norm_num) _).le
        have hcore : closeFactor ℓ * (m : ℝ) ≤ ((m / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k := by
          unfold closeFactor; linarith
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        calc closeFactor ℓ * ((m : ℝ) * (2 : ℝ) ^ e)
            = (closeFactor ℓ * (m : ℝ)) * (2 : ℝ) ^ e := by ring
          _ ≤ (((m / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right hcore h2pos.le
          _ = ((m / 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ e * (2 : ℝ) ^ k) := by ring

theorem fpNorm_exp_natAbs_le (ℓ m : ℕ) (e : ℤ) :
    (fpNorm ℓ m e).exp.natAbs ≤ e.natAbs + m.size := by
  unfold fpNorm
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    by_cases hs : m.size ≤ ℓ
    · simp [hs]
    · simp only [hs, ↓reduceIte]; omega

theorem fpNorm_eq (ℓ m : ℕ) (e : ℤ) :
    fpNorm ℓ m e =
      if m = 0 then ⟨0, 0⟩
      else if m.size ≤ ℓ then ⟨m, e⟩
      else ⟨m / 2 ^ (m.size - ℓ), e + ((m.size - ℓ : ℕ) : ℤ)⟩ := rfl

/-- Finite-precision multiplication `a ⊗^ℓ b`. -/
@[expose] def fpMul (ℓ : ℕ) (a b : FloatNum) : FloatNum :=
  fpNorm ℓ (a.mantissa * b.mantissa) (a.exp + b.exp)

theorem fpMul_eq (ℓ : ℕ) (a b : FloatNum) :
    fpMul ℓ a b = fpNorm ℓ (a.mantissa * b.mantissa) (a.exp + b.exp) := rfl

theorem fpMul_isPrec (ℓ : ℕ) (a b : FloatNum) : (fpMul ℓ a b).IsPrec ℓ :=
  fpNorm_isPrec ℓ _ _

theorem fpMul_isClose_exact {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : FloatNum) :
    IsClose ℓ 1 (fpMul ℓ a b).val (a.val * b.val) := by
  have heq : ((a.mantissa * b.mantissa : ℕ) : ℝ) * (2 : ℝ) ^ (a.exp + b.exp) = a.val * b.val := by
    unfold FloatNum.val
    rw [Nat.cast_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [← heq]
  exact fpNorm_isClose hℓ _ _

/-- **FM13 Lemma 4(3)**: finite-precision multiplication preserves `(ℓ, ·)`-closeness. -/
theorem fpMul_isClose {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {a b : FloatNum} {x y : ℝ}
    (ha : IsClose ℓ i a.val x) (hb : IsClose ℓ j b.val y) :
    IsClose ℓ (i + j + 1) (fpMul ℓ a b).val (x * y) := by
  have h := (fpMul_isClose_exact hℓ a b).trans hℓ (ha.mul hℓ hb)
  rwa [show 1 + (i + j) = i + j + 1 by omega] at h

theorem fpMul_exp_natAbs_le {ℓ : ℕ} {a b : FloatNum} (ha : a.IsPrec ℓ) (hb : b.IsPrec ℓ) :
    (fpMul ℓ a b).exp.natAbs ≤ a.exp.natAbs + b.exp.natAbs + 2 * ℓ := by
  have hmul : (a.mantissa * b.mantissa).size ≤ 2 * ℓ := by
    rw [Nat.size_le]
    calc a.mantissa * b.mantissa < 2 ^ ℓ * 2 ^ ℓ := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ (2 * ℓ) := by rw [← pow_add]; congr 1; omega
  have h1 := fpNorm_exp_natAbs_le ℓ (a.mantissa * b.mantissa) (a.exp + b.exp)
  have h2 : (a.exp + b.exp).natAbs ≤ a.exp.natAbs + b.exp.natAbs := Int.natAbs_add_le _ _
  unfold fpMul; omega

/-- Finite-precision addition `a ⊕^ℓ b` (avoids exponential shift when exponents differ by
`> 2ℓ`). -/
@[expose] def fpAdd (ℓ : ℕ) (a b : FloatNum) : FloatNum :=
  if a.mantissa = 0 then fpNorm ℓ b.mantissa b.exp
  else if b.mantissa = 0 then fpNorm ℓ a.mantissa a.exp
  else
    let big := if b.exp ≤ a.exp then a else b
    let small := if b.exp ≤ a.exp then b else a
    let d := (big.exp - small.exp).toNat
    if d ≤ 2 * ℓ then
      fpNorm ℓ (big.mantissa * 2 ^ d + small.mantissa) small.exp
    else
      fpNorm ℓ big.mantissa big.exp

theorem fpAdd_eq (ℓ : ℕ) (a b : FloatNum) :
    fpAdd ℓ a b =
      if a.mantissa = 0 then fpNorm ℓ b.mantissa b.exp
      else if b.mantissa = 0 then fpNorm ℓ a.mantissa a.exp
      else
        let big := if b.exp ≤ a.exp then a else b
        let small := if b.exp ≤ a.exp then b else a
        let d := (big.exp - small.exp).toNat
        if d ≤ 2 * ℓ then
          fpNorm ℓ (big.mantissa * 2 ^ d + small.mantissa) small.exp
        else
          fpNorm ℓ big.mantissa big.exp := rfl

theorem fpAdd_zero_right (ℓ : ℕ) (x : FloatNum) :
    fpAdd ℓ x ⟨0, 0⟩ = fpNorm ℓ x.mantissa x.exp := by
  unfold fpAdd
  by_cases h : x.mantissa = 0
  · simp [h, fpNorm]
  · simp [h]

theorem fpAdd_isPrec (ℓ : ℕ) (a b : FloatNum) : (fpAdd ℓ a b).IsPrec ℓ := by
  unfold fpAdd
  by_cases ha0 : a.mantissa = 0
  · simp [ha0, fpNorm_isPrec]
  · by_cases hb0 : b.mantissa = 0
    · simp [ha0, hb0, fpNorm_isPrec]
    · simp only [ha0, hb0, ↓reduceIte]
      split_ifs <;> exact fpNorm_isPrec ℓ _ _

theorem fpAdd_isClose_exact {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {a b : FloatNum}
    (ha : a.IsPrec ℓ) (hb : b.IsPrec ℓ) :
    IsClose ℓ 1 (fpAdd ℓ a b).val (a.val + b.val) := by
  unfold fpAdd
  by_cases ha0 : a.mantissa = 0
  · simp only [ha0, ↓reduceIte]
    have hav : a.val = 0 := (a.val_eq_zero_iff).mpr ha0
    rw [hav, zero_add]
    exact fpNorm_isClose hℓ b.mantissa b.exp
  · by_cases hb0 : b.mantissa = 0
    · simp only [ha0, hb0, ↓reduceIte]
      have hbv : b.val = 0 := (b.val_eq_zero_iff).mpr hb0
      rw [hbv, add_zero]
      exact fpNorm_isClose hℓ a.mantissa a.exp
    · simp only [ha0, hb0, ↓reduceIte]
      have hcore : ∀ (big small : FloatNum),
          big.mantissa ≠ 0 → small.mantissa ≠ 0 → big.IsPrec ℓ → small.IsPrec ℓ →
          small.exp ≤ big.exp →
          IsClose ℓ 1
            (if (big.exp - small.exp).toNat ≤ 2 * ℓ then
              fpNorm ℓ (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa) small.exp
            else fpNorm ℓ big.mantissa big.exp).val
            (big.val + small.val) := by
        intro big small hbig0 _hsmall0 hbigP hsmallP hle
        set d := (big.exp - small.exp).toNat
        have hd_eq : (d : ℤ) = big.exp - small.exp := Int.toNat_of_nonneg (by omega)
        split_ifs with hd
        · have heq : ((big.mantissa * 2 ^ d + small.mantissa : ℕ) : ℝ) * (2 : ℝ) ^ small.exp =
              big.val + small.val := by
            unfold FloatNum.val
            push_cast
            have hpow : (2 : ℝ) ^ d * (2 : ℝ) ^ small.exp = (2 : ℝ) ^ big.exp := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hd_eq, sub_add_cancel]
            calc ((big.mantissa : ℝ) * (2 : ℝ) ^ d + (small.mantissa : ℝ)) * (2 : ℝ) ^ small.exp
                = (big.mantissa : ℝ) * ((2 : ℝ) ^ d * (2 : ℝ) ^ small.exp) +
                    (small.mantissa : ℝ) * (2 : ℝ) ^ small.exp := by ring
              _ = (big.mantissa : ℝ) * (2 : ℝ) ^ big.exp +
                    (small.mantissa : ℝ) * (2 : ℝ) ^ small.exp := by rw [hpow]
          rw [← heq]
          exact fpNorm_isClose hℓ _ _
        · have hfn_eq : fpNorm ℓ big.mantissa big.exp = big := by
            have hsize : big.mantissa.size ≤ ℓ := Nat.size_le.mpr hbigP
            simp [fpNorm, hbig0, hsize]
          rw [hfn_eq]
          have hbig_ge : (2 : ℝ) ^ big.exp ≤ big.val := by
            unfold FloatNum.val
            have hm1 : (1 : ℝ) ≤ (big.mantissa : ℝ) := by
              exact_mod_cast Nat.pos_of_ne_zero hbig0
            nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) big.exp]
          have hsmall_lt : small.val ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) * big.val := by
            unfold FloatNum.val
            have hm_lt : (small.mantissa : ℝ) ≤ (2 : ℝ) ^ ℓ := by
              exact_mod_cast hsmallP.le
            have hexp : small.exp + (ℓ : ℤ) ≤ big.exp - (ℓ : ℤ) := by omega
            have h2exp : (2 : ℝ) ^ (small.exp + (ℓ : ℤ)) ≤ (2 : ℝ) ^ (big.exp - (ℓ : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
            calc (small.mantissa : ℝ) * (2 : ℝ) ^ small.exp
                ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ small.exp :=
                  mul_le_mul_of_nonneg_right hm_lt (zpow_pos (by norm_num) _).le
              _ = (2 : ℝ) ^ (small.exp + (ℓ : ℤ)) := by
                  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
              _ ≤ (2 : ℝ) ^ (big.exp - (ℓ : ℤ)) := h2exp
              _ = (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ big.exp := by
                  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
              _ ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) * big.val :=
                  mul_le_mul_of_nonneg_left hbig_ge (zpow_pos (by norm_num) _).le
          have hc1 : closeFactor ℓ ≤ 1 := closeFactor_le_one ℓ
          refine ⟨big.val_nonneg, add_nonneg big.val_nonneg small.val_nonneg, ?_, ?_⟩
          · rw [pow_one]
            calc closeFactor ℓ * big.val ≤ 1 * big.val :=
                  mul_le_mul_of_nonneg_right hc1 big.val_nonneg
              _ ≤ big.val + small.val := by linarith [small.val_nonneg]
          · rw [pow_one]
            have h2pow : (2 : ℝ) ^ (1 - (ℓ : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
              rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
            have h2neg_pos : 0 ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
            have hc_pos : 0 ≤ closeFactor ℓ := (closeFactor_pos hℓ).le
            have hkey : closeFactor ℓ * (1 + (2 : ℝ) ^ (-(ℓ : ℤ))) ≤ 1 := by
              unfold closeFactor; rw [h2pow]; nlinarith
            calc closeFactor ℓ * (big.val + small.val)
                ≤ closeFactor ℓ * (big.val + (2 : ℝ) ^ (-(ℓ : ℤ)) * big.val) :=
                  mul_le_mul_of_nonneg_left (by linarith) hc_pos
              _ = (closeFactor ℓ * (1 + (2 : ℝ) ^ (-(ℓ : ℤ)))) * big.val := by ring
              _ ≤ 1 * big.val := mul_le_mul_of_nonneg_right hkey big.val_nonneg
              _ = big.val := one_mul _
      by_cases hle : b.exp ≤ a.exp
      · simpa only [hle, ↓reduceIte] using hcore a b ha0 hb0 ha hb hle
      · rw [add_comm a.val b.val]
        simpa only [hle, ↓reduceIte] using hcore b a hb0 ha0 hb ha (le_of_not_ge hle)

/-- **FM13 Lemma 4(1)**: finite-precision addition preserves `(ℓ, ·)`-closeness. -/
theorem fpAdd_isClose {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {a b : FloatNum}
    (haP : a.IsPrec ℓ) (hbP : b.IsPrec ℓ) {x y : ℝ}
    (ha : IsClose ℓ i a.val x) (hb : IsClose ℓ j b.val y) :
    IsClose ℓ (max i j + 1) (fpAdd ℓ a b).val (x + y) := by
  have h := (fpAdd_isClose_exact hℓ haP hbP).trans hℓ (ha.add hℓ hb)
  rwa [show 1 + max i j = max i j + 1 by omega] at h

theorem fpAdd_exp_natAbs_le {ℓ : ℕ} {a b : FloatNum} (ha : a.IsPrec ℓ) (hb : b.IsPrec ℓ) :
    (fpAdd ℓ a b).exp.natAbs ≤ max a.exp.natAbs b.exp.natAbs + 3 * ℓ + 1 := by
  unfold fpAdd
  have ha_sz : a.mantissa.size ≤ ℓ := Nat.size_le.mpr ha
  have hb_sz : b.mantissa.size ≤ ℓ := Nat.size_le.mpr hb
  by_cases ha0 : a.mantissa = 0
  · simp only [ha0, ↓reduceIte]
    have := fpNorm_exp_natAbs_le ℓ b.mantissa b.exp
    omega
  · by_cases hb0 : b.mantissa = 0
    · simp only [ha0, hb0, ↓reduceIte]
      have := fpNorm_exp_natAbs_le ℓ a.mantissa a.exp
      omega
    · simp only [ha0, hb0, ↓reduceIte]
      have hcore : ∀ (big small : FloatNum), big.IsPrec ℓ → small.IsPrec ℓ →
          (if (big.exp - small.exp).toNat ≤ 2 * ℓ then
            fpNorm ℓ (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa) small.exp
          else fpNorm ℓ big.mantissa big.exp).exp.natAbs ≤
            max big.exp.natAbs small.exp.natAbs + 3 * ℓ + 1 := by
        intro big small hbp hsp
        split_ifs with hd
        · have hsz : (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa).size ≤
              3 * ℓ + 1 := by
            rw [Nat.size_le]
            have h1 : big.mantissa * 2 ^ (big.exp - small.exp).toNat < 2 ^ ℓ * 2 ^ (2 * ℓ) := by
              calc big.mantissa * 2 ^ (big.exp - small.exp).toNat
                  < 2 ^ ℓ * 2 ^ (big.exp - small.exp).toNat :=
                    Nat.mul_lt_mul_of_pos_right hbp (Nat.two_pow_pos _)
                _ ≤ 2 ^ ℓ * 2 ^ (2 * ℓ) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
            have h2 : small.mantissa < 2 ^ (3 * ℓ) :=
              hsp.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
            have h3 : 2 ^ ℓ * 2 ^ (2 * ℓ) = 2 ^ (3 * ℓ) := by rw [← pow_add]; congr 1; omega
            rw [pow_succ]; omega
          have := fpNorm_exp_natAbs_le ℓ
            (big.mantissa * 2 ^ (big.exp - small.exp).toNat + small.mantissa) small.exp
          omega
        · have hsz : big.mantissa.size ≤ ℓ := Nat.size_le.mpr hbp
          have := fpNorm_exp_natAbs_le ℓ big.mantissa big.exp
          omega
      by_cases hle : b.exp ≤ a.exp
      · simpa only [hle, ↓reduceIte] using hcore a b ha hb
      · rw [max_comm a.exp.natAbs b.exp.natAbs]
        simpa only [hle, ↓reduceIte] using hcore b a hb ha

/-- Finite-precision division `a ⊘^ℓ b` via a single floor division yielding strict
`(ℓ, 1)`-closeness. -/
@[expose] def fpDiv (ℓ : ℕ) (a b : FloatNum) : FloatNum :=
  if a.mantissa = 0 ∨ b.mantissa = 0 then ⟨0, 0⟩
  else
    let k := ℓ + b.mantissa.size
    let q0 := (a.mantissa * 2 ^ k) / b.mantissa
    let sh := q0.size - ℓ
    ⟨q0 / 2 ^ sh, a.exp - b.exp - (k : ℤ) + (sh : ℤ)⟩

theorem fpDiv_eq (ℓ : ℕ) (a b : FloatNum) :
    fpDiv ℓ a b =
      if a.mantissa = 0 ∨ b.mantissa = 0 then ⟨0, 0⟩
      else
        let k := ℓ + b.mantissa.size
        let q0 := (a.mantissa * 2 ^ k) / b.mantissa
        let sh := q0.size - ℓ
        ⟨q0 / 2 ^ sh, a.exp - b.exp - (k : ℤ) + (sh : ℤ)⟩ := rfl

theorem fpDiv_isPrec (ℓ : ℕ) (a b : FloatNum) : (fpDiv ℓ a b).IsPrec ℓ := by
  unfold fpDiv FloatNum.IsPrec
  split_ifs with h0
  · exact Nat.two_pow_pos ℓ
  · simp only
    set k := ℓ + b.mantissa.size
    set q0 := (a.mantissa * 2 ^ k) / b.mantissa
    set sh := q0.size - ℓ
    have hlt : q0 < 2 ^ q0.size := Nat.lt_size_self q0
    have hle : ℓ ≤ q0.size := by
      have ha1 : 1 ≤ a.mantissa := Nat.pos_of_ne_zero (fun h => h0 (Or.inl h))
      have hb_lt : b.mantissa < 2 ^ b.mantissa.size := Nat.lt_size_self b.mantissa
      have hq0_ge : 2 ^ ℓ ≤ q0 := by
        refine (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (fun h => h0 (Or.inr h)))).mpr ?_
        calc 2 ^ ℓ * b.mantissa ≤ 2 ^ ℓ * 2 ^ b.mantissa.size :=
              Nat.mul_le_mul_left _ hb_lt.le
          _ = 1 * 2 ^ k := by rw [one_mul, ← pow_add]
          _ ≤ a.mantissa * 2 ^ k := Nat.mul_le_mul_right _ ha1
      by_contra hlt'
      have hsz : q0.size ≤ ℓ := by omega
      have : q0 < 2 ^ ℓ := hlt.trans_le (Nat.pow_le_pow_right (by omega) hsz)
      omega
    have hpow : 2 ^ q0.size = 2 ^ ℓ * 2 ^ sh := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hlt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])

theorem fpDiv_isClose_exact {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (a b : FloatNum) (hb : b.mantissa ≠ 0) :
    IsClose ℓ 1 (fpDiv ℓ a b).val (a.val / b.val) := by
  unfold fpDiv
  by_cases ha0 : a.mantissa = 0
  · simp only [ha0, true_or, ↓reduceIte]
    simp [FloatNum.val, ha0, IsClose]
  · simp only [ha0, hb, or_self, ↓reduceIte]
    set k := ℓ + b.mantissa.size
    set q0 := (a.mantissa * 2 ^ k) / b.mantissa
    set sh := q0.size - ℓ
    set q := q0 / 2 ^ sh
    have ha1 : 1 ≤ a.mantissa := Nat.pos_of_ne_zero ha0
    have hbpos : 0 < b.mantissa := Nat.pos_of_ne_zero hb
    have hb_lt : b.mantissa < 2 ^ b.mantissa.size := Nat.lt_size_self b.mantissa
    have hq0_ge : 2 ^ ℓ ≤ q0 := by
      refine (Nat.le_div_iff_mul_le hbpos).mpr ?_
      calc 2 ^ ℓ * b.mantissa ≤ 2 ^ ℓ * 2 ^ b.mantissa.size := Nat.mul_le_mul_left _ hb_lt.le
        _ = 1 * 2 ^ k := by rw [one_mul, ← pow_add]
        _ ≤ a.mantissa * 2 ^ k := Nat.mul_le_mul_right _ ha1
    have hq0_sz : ℓ ≤ q0.size := by
      by_contra hlt'
      have hlt : q0 < 2 ^ ℓ := (Nat.lt_size_self q0).trans_le
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hq0_ge_sz : 2 ^ (q0.size - 1) ≤ q0 := by
      have h := Nat.size_le.not.mp (show ¬ q0.size ≤ q0.size - 1 by omega)
      exact not_lt.mp h
    have hq_ge : 2 ^ (ℓ - 1) ≤ q := by
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr ?_
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by omega) (by dsimp only [sh]; omega)).trans hq0_ge_sz
    have hq_eq : q = (a.mantissa * 2 ^ k) / (b.mantissa * 2 ^ sh) := by
      dsimp only [q, q0]; exact Nat.div_div_eq_div_mul _ _ _
    have hden_pos : 0 < b.mantissa * 2 ^ sh := Nat.mul_pos hbpos (Nat.two_pow_pos sh)
    have hdiv_le : q * (b.mantissa * 2 ^ sh) ≤ a.mantissa * 2 ^ k := by
      rw [hq_eq]; exact Nat.div_mul_le_self _ _
    have hdiv_lt : a.mantissa * 2 ^ k < (q + 1) * (b.mantissa * 2 ^ sh) := by
      rw [hq_eq]
      have := Nat.lt_div_mul_add (a := a.mantissa * 2 ^ k) (b := b.mantissa * 2 ^ sh) hden_pos
      linarith
    have hval_le : (⟨q, a.exp - b.exp - (k : ℤ) + (sh : ℤ)⟩ : FloatNum).val ≤ a.val / b.val := by
      unfold FloatNum.val
      have hcast : (q : ℝ) * ((b.mantissa : ℝ) * (2 : ℝ) ^ sh) ≤
          (a.mantissa : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hdiv_le
      have h2exp : (2 : ℝ) ^ (a.exp - b.exp - (k : ℤ) + (sh : ℤ)) =
          ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) := by
        rw [zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num),
          zpow_natCast, zpow_natCast]
        ring
      have hbR : (0 : ℝ) < (b.mantissa : ℝ) := Nat.cast_pos.mpr hbpos
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have h2b : (0 : ℝ) < (2 : ℝ) ^ b.exp := zpow_pos (by norm_num) b.exp
      have h2a : (0 : ℝ) < (2 : ℝ) ^ a.exp := zpow_pos (by norm_num) a.exp
      rw [h2exp]
      have hrat : (q : ℝ) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) ≤ (a.mantissa : ℝ) / (b.mantissa : ℝ) := by
        rw [mul_div_assoc', div_le_div_iff₀ h2k hbR]
        linarith
      calc (q : ℝ) * ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k))
          = ((q : ℝ) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k)) * ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) := by
            ring
        _ ≤ ((a.mantissa : ℝ) / (b.mantissa : ℝ)) * ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) :=
            mul_le_mul_of_nonneg_right hrat (div_nonneg h2a.le h2b.le)
        _ = (a.mantissa : ℝ) * (2 : ℝ) ^ a.exp / ((b.mantissa : ℝ) * (2 : ℝ) ^ b.exp) := by ring
    have hval_ge : closeFactor ℓ * (a.val / b.val) ≤
        (⟨q, a.exp - b.exp - (k : ℤ) + (sh : ℤ)⟩ : FloatNum).val := by
      unfold FloatNum.val
      have hcast : (a.mantissa : ℝ) * (2 : ℝ) ^ k ≤
          ((q : ℝ) + 1) * ((b.mantissa : ℝ) * (2 : ℝ) ^ sh) := by
        exact_mod_cast hdiv_lt.le
      have hqR : (2 : ℝ) ^ (ℓ - 1) ≤ (q : ℝ) := by exact_mod_cast hq_ge
      have hcf_mul : closeFactor ℓ * ((q : ℝ) + 1) ≤ (q : ℝ) := by
        unfold closeFactor
        have h1 : (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (2 : ℝ) ^ (ℓ - 1) = 1 := by
          rw [show ((2 : ℝ) ^ (ℓ - 1)) = (2 : ℝ) ^ ((ℓ : ℤ) - 1) by
            rw [← zpow_natCast]; congr 1; omega]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        have h2 : 1 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (q : ℝ) := by
          rw [← h1]
          exact mul_le_mul_of_nonneg_left hqR (zpow_pos (by norm_num) _).le
        have h3 : 0 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
        linarith
      have hbR : (0 : ℝ) < (b.mantissa : ℝ) := Nat.cast_pos.mpr hbpos
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have h2b : (0 : ℝ) < (2 : ℝ) ^ b.exp := zpow_pos (by norm_num) b.exp
      have h2a : (0 : ℝ) < (2 : ℝ) ^ a.exp := zpow_pos (by norm_num) a.exp
      have hrat : closeFactor ℓ * ((a.mantissa : ℝ) / (b.mantissa : ℝ)) ≤
          (q : ℝ) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) := by
        have h1 : (a.mantissa : ℝ) / (b.mantissa : ℝ) ≤
            ((q : ℝ) + 1) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) := by
          rw [mul_div_assoc', div_le_div_iff₀ hbR h2k]; linarith
        calc closeFactor ℓ * ((a.mantissa : ℝ) / (b.mantissa : ℝ))
            ≤ closeFactor ℓ * (((q : ℝ) + 1) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left h1 (closeFactor_pos hℓ).le
          _ = (closeFactor ℓ * ((q : ℝ) + 1)) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) := by ring
          _ ≤ (q : ℝ) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_right hcf_mul (div_nonneg (pow_nonneg (by norm_num) sh) h2k.le)
      have h2exp : (2 : ℝ) ^ (a.exp - b.exp - (k : ℤ) + (sh : ℤ)) =
          ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k) := by
        rw [zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num),
          zpow_natCast, zpow_natCast]
        ring
      rw [h2exp]
      calc closeFactor ℓ * ((a.mantissa : ℝ) * (2 : ℝ) ^ a.exp /
            ((b.mantissa : ℝ) * (2 : ℝ) ^ b.exp))
          = (closeFactor ℓ * ((a.mantissa : ℝ) / (b.mantissa : ℝ))) *
              ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) := by ring
        _ ≤ ((q : ℝ) * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k)) * ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp) :=
            mul_le_mul_of_nonneg_right hrat (div_nonneg h2a.le h2b.le)
        _ = (q : ℝ) * ((2 : ℝ) ^ a.exp / (2 : ℝ) ^ b.exp * ((2 : ℝ) ^ sh / (2 : ℝ) ^ k)) := by
            ring
    refine ⟨FloatNum.val_nonneg _, div_nonneg a.val_nonneg b.val_nonneg, ?_, ?_⟩
    · rw [pow_one]
      exact (mul_le_mul_of_nonneg_right (closeFactor_le_one ℓ) (FloatNum.val_nonneg _)).trans
        (by linarith)
    · rw [pow_one]; exact hval_ge

/-- **FM13 Lemma 4(4)**: finite-precision division preserves `(ℓ, ·)`-closeness. -/
theorem fpDiv_isClose {ℓ i j : ℕ} (hℓ : 2 ≤ ℓ) {a b : FloatNum} {x y : ℝ}
    (ha : IsClose ℓ i a.val x) (hb : IsClose ℓ j b.val y) (hy : 0 < y) :
    IsClose ℓ (i + j + 1) (fpDiv ℓ a b).val (x / y) := by
  have hb0 : b.mantissa ≠ 0 := by
    intro h0
    have hbv : b.val = 0 := (b.val_eq_zero_iff).mpr h0
    have hy0 := (hb.eq_zero_iff hℓ).mp hbv
    linarith
  have hbv_pos : 0 < b.val :=
    lt_of_le_of_ne b.val_nonneg (fun h => hb0 ((b.val_eq_zero_iff).mp h.symm))
  have h := (fpDiv_isClose_exact hℓ a b hb0).trans hℓ (ha.div hℓ hb hbv_pos)
  rwa [show 1 + (i + j) = i + j + 1 by omega] at h

theorem fpDiv_exp_natAbs_le {ℓ : ℕ} {a b : FloatNum} (ha : a.IsPrec ℓ) (hb : b.IsPrec ℓ) :
    (fpDiv ℓ a b).exp.natAbs ≤ a.exp.natAbs + b.exp.natAbs + 3 * ℓ := by
  unfold fpDiv
  split_ifs with h0
  · simp
  · simp only
    have hb_sz : b.mantissa.size ≤ ℓ := Nat.size_le.mpr hb
    have hq0_sz : ((a.mantissa * 2 ^ (ℓ + b.mantissa.size)) / b.mantissa).size ≤ 3 * ℓ := by
      rw [Nat.size_le]
      have hdiv : (a.mantissa * 2 ^ (ℓ + b.mantissa.size)) / b.mantissa ≤
          a.mantissa * 2 ^ (ℓ + b.mantissa.size) := Nat.div_le_self _ _
      have hlt : a.mantissa * 2 ^ (ℓ + b.mantissa.size) < 2 ^ (3 * ℓ) := by
        calc a.mantissa * 2 ^ (ℓ + b.mantissa.size)
            < 2 ^ ℓ * 2 ^ (ℓ + b.mantissa.size) :=
              Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
          _ = 2 ^ (ℓ + (ℓ + b.mantissa.size)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (3 * ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1 : (a.exp - b.exp).natAbs ≤ a.exp.natAbs + b.exp.natAbs := Int.natAbs_sub_le _ _
    omega

/-- Finite-precision sum of a list of floating-point numbers `⨁_j x_j`. -/
@[expose] def fpSumList (ℓ : ℕ) : List FloatNum → FloatNum
  | [] => ⟨0, 0⟩
  | [x] => fpNorm ℓ x.mantissa x.exp
  | x :: xs => fpAdd ℓ x (fpSumList ℓ xs)

theorem fpSumList_nil (ℓ : ℕ) : fpSumList ℓ [] = ⟨0, 0⟩ := rfl

theorem fpSumList_singleton (ℓ : ℕ) (x : FloatNum) :
    fpSumList ℓ [x] = fpNorm ℓ x.mantissa x.exp := rfl

theorem fpSumList_cons_cons (ℓ : ℕ) (x y : FloatNum) (ys : List FloatNum) :
    fpSumList ℓ (x :: y :: ys) = fpAdd ℓ x (fpSumList ℓ (y :: ys)) := rfl

theorem fpSumList_isPrec (ℓ : ℕ) (xs : List FloatNum) : (fpSumList ℓ xs).IsPrec ℓ := by
  induction xs with
  | nil => simp [fpSumList, FloatNum.IsPrec]
  | cons x xs ih =>
    cases xs with
    | nil => exact fpNorm_isPrec ℓ _ _
    | cons y ys => exact fpAdd_isPrec ℓ _ _

theorem fpSumList_isClose {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (xs : List FloatNum)
    (hxs : ∀ x ∈ xs, x.IsPrec ℓ) :
    IsClose ℓ xs.length (fpSumList ℓ xs).val (xs.map FloatNum.val).sum := by
  induction xs with
  | nil => simp [fpSumList, FloatNum.val, IsClose]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [fpSumList, List.length_singleton, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact fpNorm_isClose hℓ x.mantissa x.exp
    | cons y ys =>
      have hxP : x.IsPrec ℓ := hxs x List.mem_cons_self
      have hysP : ∀ z ∈ y :: ys, z.IsPrec ℓ := fun z hz => hxs z (List.mem_cons_of_mem x hz)
      have hih := ih hysP
      have hadd := fpAdd_isClose hℓ hxP (fpSumList_isPrec ℓ (y :: ys))
        (IsClose.refl x.val_nonneg) hih
      simp only [Nat.zero_max, List.length_cons] at hadd ⊢
      simpa [fpSumList] using hadd

theorem fpSumList_exp_natAbs_le {ℓ E : ℕ} (xs : List FloatNum)
    (hxs : ∀ x ∈ xs, x.IsPrec ℓ) (hexp : ∀ x ∈ xs, x.exp.natAbs ≤ E) :
    (fpSumList ℓ xs).exp.natAbs ≤ E + xs.length * (3 * ℓ + 1) := by
  induction xs with
  | nil => simp [fpSumList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hxP := hxs x List.mem_cons_self
      have hxE := hexp x List.mem_cons_self
      have hsz : x.mantissa.size ≤ ℓ := Nat.size_le.mpr hxP
      have h1 := fpNorm_exp_natAbs_le ℓ x.mantissa x.exp
      simp only [fpSumList, List.length_singleton, one_mul]; omega
    | cons y ys =>
      have hxP := hxs x List.mem_cons_self
      have hxE := hexp x List.mem_cons_self
      have hih := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz))
        (fun z hz => hexp z (List.mem_cons_of_mem x hz))
      have hadd := fpAdd_exp_natAbs_le hxP (fpSumList_isPrec ℓ (y :: ys))
      simp only [fpSumList, List.length_cons] at hih hadd ⊢
      have : (ys.length + 1 + 1) * (3 * ℓ + 1) = (ys.length + 1) * (3 * ℓ + 1) + (3 * ℓ + 1) := by
        ring
      omega

/-! ### FM13 Lemma 5 (`main.tex:769-775`) and Distribution Truncation -/

/-- **Frederiksen–Miltersen [FM13] Lemma 5 (`main.tex:769-775`)**:
given `x_0, ..., x_{t-1} ∈ ℱ(ℓ)` not all zero (`2 ≤ ℓ`), let `μ(i) = x_i ⊘ (⨁_j x_j)`.
Then `μ̃(i) = μ(i) / ∑_j μ(j)` belongs to `𝒟(ℓ)` and `μ` and `μ̃` are `(ℓ, 2t)`-close. -/
theorem fm13_lemma5_approx_dist {ℓ t : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin t → FloatNum)
    (hx : ∀ i, (x i).IsPrec ℓ) (hpos : 0 < ∑ i : Fin t, (x i).val) :
    let S := fpSumList ℓ (List.ofFn x)
    let μ : Fin t → FloatNum := fun i => fpDiv ℓ (x i) S
    let μ' : Fin t → ℝ := fun i => (μ i).val / ∑ j : Fin t, (μ j).val
    InFloatDistSet ℓ Finset.univ μ' ∧ ∀ i : Fin t, IsClose ℓ (2 * t) (μ i).val (μ' i) := by
  intro S μ μ'
  have hS_close : IsClose ℓ t S.val (∑ j : Fin t, (x j).val) := by
    have h := fpSumList_isClose hℓ (List.ofFn x) fun f hf => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf; exact hx i
    simpa [S, List.map_ofFn, Fin.sum_ofFn] using h
  have hμ_close : ∀ i : Fin t, IsClose ℓ (t + 1) (μ i).val
      ((x i).val / ∑ j : Fin t, (x j).val) := fun i => by
    have h := fpDiv_isClose hℓ (IsClose.refl (x i).val_nonneg) hS_close hpos
    simpa [μ] using h
  have hsum_exact : ∑ j : Fin t, (x j).val / ∑ k : Fin t, (x k).val = 1 := by
    rw [← Finset.sum_div, div_self hpos.ne']
  have hsum_close : IsClose ℓ (t + 1) (∑ j : Fin t, (μ j).val) 1 := by
    rw [← hsum_exact]
    exact IsClose.sum Finset.univ fun j _ => hμ_close j
  -- Note: `S` uses at most `t - 1` additions when `t ≥ 1` (`IsClose ℓ (t - 1)`), so `t + 1` can be
  -- tightened to `t`! Let's prove `IsClose ℓ (t - 1)` for `fpSumList` of a nonempty list:
  have hsum_tight : IsClose ℓ t (∑ j : Fin t, (μ j).val) 1 := by
    have ht_pos : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0; simp at hpos
    have hlen_sub : ∀ (xs : List FloatNum), xs ≠ [] → (∀ f ∈ xs, f.IsPrec ℓ) →
        IsClose ℓ (xs.length - 1) (fpSumList ℓ xs).val (xs.map FloatNum.val).sum := by
      intro xs
      induction xs with
      | nil => intro h; exact absurd rfl h
      | cons a xs ih =>
        intro _ hxs
        cases xs with
        | nil =>
          simp only [fpSumList, List.length_singleton, Nat.sub_self, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero]
          have haP := hxs a List.mem_cons_self
          have hsz : a.mantissa.size ≤ ℓ := Nat.size_le.mpr haP
          have hfn : (fpNorm ℓ a.mantissa a.exp).val = a.val := by
            unfold fpNorm FloatNum.val
            by_cases h0 : a.mantissa = 0
            · simp [h0]
            · simp [h0, hsz]
          rw [hfn]; exact IsClose.refl a.val_nonneg
        | cons b ys =>
          have haP := hxs a List.mem_cons_self
          have hih := ih (List.cons_ne_nil b ys) fun z hz => hxs z (List.mem_cons_of_mem a hz)
          have hadd := fpAdd_isClose hℓ haP (fpSumList_isPrec ℓ (b :: ys))
            (IsClose.refl a.val_nonneg) hih
          simp only [Nat.zero_max, List.length_cons, Nat.add_sub_cancel] at hadd ⊢
          simpa [fpSumList] using hadd
    have hS_tight : IsClose ℓ (t - 1) S.val (∑ j : Fin t, (x j).val) := by
      have hne : List.ofFn x ≠ [] := by
        intro hnil
        have : (List.ofFn x).length = 0 := by rw [hnil]; rfl
        simp at this; omega
      have h := hlen_sub (List.ofFn x) hne fun f hf => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf; exact hx i
      simpa [S, List.map_ofFn, Fin.sum_ofFn] using h
    have hμ_t : ∀ i : Fin t,
        IsClose ℓ t (μ i).val ((x i).val / ∑ j : Fin t, (x j).val) := fun i => by
      have h := fpDiv_isClose hℓ (IsClose.refl (x i).val_nonneg) hS_tight hpos
      have heq : 0 + (t - 1) + 1 = t := by omega
      rwa [heq] at h
    rw [← hsum_exact]
    exact IsClose.sum Finset.univ fun j _ => hμ_t j
  have hsum_pos : 0 < ∑ j : Fin t, (μ j).val := by
    have h1 := hsum_tight.2.2.2
    have hc : 0 < closeFactor ℓ ^ t := pow_pos (closeFactor_pos hℓ) t
    linarith
  refine ⟨⟨μ, fun i _ => fpDiv_isPrec ℓ (x i) S, hsum_pos, fun i _ => rfl, ?_⟩, fun i => ?_⟩
  · simpa using hsum_tight
  · have hdiv : IsClose ℓ t ((μ i).val / 1) ((μ i).val / ∑ j : Fin t, (μ j).val) := by
      have h := (IsClose.refl (μ i).val_nonneg).div hℓ hsum_tight.symm zero_lt_one
      simpa using h
    rw [div_one] at hdiv
    exact hdiv.mono hℓ (by omega)

/-- Truncating any positive real `r ∈ (0, 1]` to an `ℓ`-bit floating-point number `w ∈ ℱ(ℓ)`
that is `(ℓ, 1)`-close to `r` and satisfies `w.val ≤ r`, with explicit exponent bound. -/
theorem exists_floatNum_trunc_isClose {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {E : ℕ} (hlo : 0 < r → ((2 : ℝ) ^ E)⁻¹ ≤ r) :
    ∃ f : FloatNum, f.IsPrec ℓ ∧ IsClose ℓ 1 f.val r ∧ f.val ≤ r ∧
      f.exp.natAbs ≤ E + ℓ := by
  by_cases h0 : r = 0
  · refine ⟨⟨0, 0⟩, Nat.two_pow_pos ℓ, ?_, ?_, by simp⟩
    · simp [FloatNum.val, h0, IsClose]
    · simp [FloatNum.val, h0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
    have hlo' : ((2 : ℝ) ^ E)⁻¹ ≤ r := hlo hr_pos
    -- Find unique integer `k` (`0 ≤ k ≤ E`) with `2 ^ (-k - 1) < r ≤ 2 ^ (-k)` via `Nat.find`.
    have hex : ∃ k : ℕ, ((2 : ℝ) ^ k)⁻¹ ≤ r := ⟨E, hlo'⟩
    classical
    let k := Nat.find hex
    have hk_le : k ≤ E := Nat.find_min' hex hlo'
    have hk_ge : ((2 : ℝ) ^ k)⁻¹ ≤ r := Nat.find_spec hex
    have hk_lt : r ≤ (2 : ℝ) ^ (-(k : ℤ) + 1) := by
      cases hk : k with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zero_add, zpow_one]
        linarith
      | succ k' =>
        have hnot : ¬ ((2 : ℝ) ^ k')⁻¹ ≤ r := Nat.find_min hex (by omega)
        have hlt : r < ((2 : ℝ) ^ k')⁻¹ := not_le.mp hnot
        have heq : ((2 : ℝ) ^ k')⁻¹ = (2 : ℝ) ^ (-((k' + 1 : ℕ) : ℤ) + 1) := by
          rw [← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
        rw [heq] at hlt
        exact hlt.le
    -- Set exponent `e := -(k : ℤ) - (ℓ : ℤ) + 1`, mantissa `m := ⌊r * 2 ^ (-e)⌋₊`.
    -- Wait: if `r = 2 ^ (-k + 1)` (only when `k = 0, r = 1`!), handle `r = 1` separately!
    by_cases hr_one : r = 1
    · refine ⟨⟨1, 0⟩, by
        unfold FloatNum.IsPrec; dsimp only
        have : 2 ≤ 2 ^ ℓ := (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hℓ)
        omega, ?_, by simp [FloatNum.val, hr_one], by simp⟩
      simpa [FloatNum.val, hr_one] using (IsClose.refl zero_le_one).mono hℓ (by omega)
    · have hk_strict : r < (2 : ℝ) ^ (-(k : ℤ) + 1) := by
        cases hk : k with
        | zero =>
          simp only [Nat.cast_zero, neg_zero, zero_add, zpow_one]
          linarith
        | succ k' =>
          have hnot : ¬ ((2 : ℝ) ^ k')⁻¹ ≤ r := Nat.find_min hex (by omega)
          have hlt : r < ((2 : ℝ) ^ k')⁻¹ := not_le.mp hnot
          have heq : ((2 : ℝ) ^ k')⁻¹ = (2 : ℝ) ^ (-((k' + 1 : ℕ) : ℤ) + 1) := by
            rw [← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
          rwa [heq] at hlt
      let e : ℤ := -(k : ℤ) - (ℓ : ℤ) + 1
      let scale : ℝ := (2 : ℝ) ^ (k + ℓ - 1)
      have hscale_eq : scale = ((2 : ℝ) ^ e)⁻¹ := by
        dsimp only [scale, e]
        rw [← zpow_neg, ← zpow_natCast]
        congr 1; omega
      have hscale_pos : 0 < scale := pow_pos (by norm_num) _
      let m : ℕ := Nat.floor (r * scale)
      have hm_le : (m : ℝ) ≤ r * scale := Nat.floor_le (mul_nonneg hr_pos.le hscale_pos.le)
      have hm_lt_succ : r * scale < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_prec : m < 2 ^ ℓ := by
        have hlt : r * scale < (2 : ℝ) ^ ℓ := by
          have h1 : (2 : ℝ) ^ (-(k : ℤ) + 1) * scale = (2 : ℝ) ^ ℓ := by
            dsimp only [scale]
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast]
            congr 1; omega
          calc r * scale < (2 : ℝ) ^ (-(k : ℤ) + 1) * scale :=
                mul_lt_mul_of_pos_right hk_strict hscale_pos
            _ = (2 : ℝ) ^ ℓ := h1
        have : (m : ℝ) < ((2 ^ ℓ : ℕ) : ℝ) := by
          push_cast; exact hm_le.trans_lt hlt
        exact_mod_cast this
      have hm_ge : (2 : ℝ) ^ (ℓ - 1) ≤ (m : ℝ) := by
        have h1 : ((2 : ℝ) ^ k)⁻¹ * scale = (2 : ℝ) ^ (ℓ - 1) := by
          dsimp only [scale]
          rw [← zpow_natCast, ← zpow_neg, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast]
          congr 1; omega
        have hge : ((2 ^ (ℓ - 1) : ℕ) : ℝ) ≤ r * scale := by
          push_cast; rw [← h1]
          exact mul_le_mul_of_nonneg_right hk_ge hscale_pos.le
        exact_mod_cast Nat.le_floor hge
      let f : FloatNum := ⟨m, e⟩
      have hval_le : f.val ≤ r := by
        dsimp only [f, FloatNum.val]
        rw [← inv_inv ((2 : ℝ) ^ e), ← hscale_eq]
        rw [mul_inv_le_iff₀ hscale_pos]; exact hm_le
      have hval_ge : closeFactor ℓ * r ≤ f.val := by
        dsimp only [f, FloatNum.val]
        have h1 : (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (2 : ℝ) ^ (ℓ - 1) = 1 := by
          rw [show ((2 : ℝ) ^ (ℓ - 1)) = (2 : ℝ) ^ ((ℓ : ℤ) - 1) by
            rw [← zpow_natCast]; congr 1; omega]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
        have h2 : 1 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) * (m : ℝ) := by
          rw [← h1]; exact mul_le_mul_of_nonneg_left hm_ge (zpow_pos (by norm_num) _).le
        have hcf : closeFactor ℓ * ((m : ℝ) + 1) ≤ (m : ℝ) := by
          unfold closeFactor
          have h3 : 0 ≤ (2 : ℝ) ^ (1 - (ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
          linarith
        have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
        have hmul : r ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ e := by
          rw [← inv_inv ((2 : ℝ) ^ e), ← hscale_eq, le_mul_inv_iff₀ hscale_pos]
          exact hm_lt_succ.le
        calc closeFactor ℓ * r
            ≤ closeFactor ℓ * (((m : ℝ) + 1) * (2 : ℝ) ^ e) :=
              mul_le_mul_of_nonneg_left hmul (closeFactor_pos hℓ).le
          _ = (closeFactor ℓ * ((m : ℝ) + 1)) * (2 : ℝ) ^ e := by ring
          _ ≤ (m : ℝ) * (2 : ℝ) ^ e := mul_le_mul_of_nonneg_right hcf h2e_pos.le
      refine ⟨f, hm_prec, ⟨f.val_nonneg, hr_pos.le, ?_, ?_⟩, hval_le, ?_⟩
      · rw [pow_one]
        exact (mul_le_mul_of_nonneg_right (closeFactor_le_one ℓ) f.val_nonneg).trans (by linarith)
      · rw [pow_one]; exact hval_ge
      · dsimp only [f, e]; omega

/-- Approximating any probability distribution `d` over a nonempty finite set `s` by a
floating-point distribution `d' ∈ 𝒟(ℓ)` that is `(ℓ, 2)`-close to `d` and preserves exponent
bounds. -/
theorem exists_floatDist_approx {α : Type*} {ℓ E : ℕ} (hℓ : 2 ≤ ℓ)
    (s : Finset α) (hs : s.Nonempty) (d : α → ℝ)
    (hd0 : ∀ a ∈ s, 0 ≤ d a) (hd_sum : ∑ a ∈ s, d a = 1)
    (hlo : ∀ a ∈ s, 0 < d a → ((2 : ℝ) ^ E)⁻¹ ≤ d a) :
    ∃ w : α → FloatNum,
      (∀ a ∈ s, (w a).IsPrec ℓ) ∧
      (∀ a ∈ s, (w a).exp.natAbs ≤ E + ℓ) ∧
      (0 < ∑ a ∈ s, (w a).val) ∧
      IsClose ℓ s.card (∑ a ∈ s, (w a).val) 1 ∧
      (∀ a ∈ s, IsClose ℓ 2 (d a) ((w a).val / ∑ b ∈ s, (w b).val)) := by
  classical
  have hd1 : ∀ a ∈ s, d a ≤ 1 := fun a ha => by
    rw [← hd_sum]; exact Finset.single_le_sum (fun b hb => hd0 b hb) ha
  have hex : ∀ a ∈ s, ∃ f : FloatNum,
      f.IsPrec ℓ ∧ IsClose ℓ 1 f.val (d a) ∧ f.val ≤ d a ∧ f.exp.natAbs ≤ E + ℓ :=
    fun a ha => exists_floatNum_trunc_isClose hℓ (hd0 a ha) (hd1 a ha) (hlo a ha)
  let w : α → FloatNum := fun a => if h : a ∈ s then (hex a h).choose else ⟨0, 0⟩
  have hwP : ∀ a ∈ s, (w a).IsPrec ℓ := fun a ha => by
    simp only [w, ha, ↓reduceDIte]; exact (hex a ha).choose_spec.1
  have hwC : ∀ a ∈ s, IsClose ℓ 1 (w a).val (d a) := fun a ha => by
    simp only [w, ha, ↓reduceDIte]; exact (hex a ha).choose_spec.2.1
  have hwE : ∀ a ∈ s, (w a).exp.natAbs ≤ E + ℓ := fun a ha => by
    simp only [w, ha, ↓reduceDIte]; exact (hex a ha).choose_spec.2.2.2
  have hsum1 : IsClose ℓ 1 (∑ a ∈ s, (w a).val) 1 := by
    rw [← hd_sum]; exact IsClose.sum s hwC
  have hsum_pos : 0 < ∑ a ∈ s, (w a).val := by
    have := hsum1.2.2.2
    have hc : 0 < closeFactor ℓ ^ 1 := pow_pos (closeFactor_pos hℓ) 1
    linarith
  have hcard : 1 ≤ s.card := Finset.card_pos.mpr hs
  refine ⟨w, hwP, hwE, hsum_pos, hsum1.mono hℓ hcard, fun a ha => ?_⟩
  have hdiv := (hwC a ha).symm.div hℓ hsum1.symm zero_lt_one
  simpa using hdiv

/-! ### Floating-point `ε`-constrained Nash equilibria (`lem:floating-point-eps-nash`) -/

/-- **Lemma `lem:floating-point-eps-nash` (`main.tex:763-766`) with exponent-bound tracking**:
if a constrained stationary NE `σ` exists whose nonzero player probabilities are at least
`(2 ^ E)⁻¹`, then for every `ℓ ≥ 1000 * |V|²` there exists a `(32 * |V|² * 2 ^ (-ℓ))`-constrained
stationary NE `σ'` whose distributions at all player-owned non-terminal vertices lie in `𝒟(ℓ)`
with witnessing `FloatNum` weights having exponent magnitudes at most `E + ℓ`. -/
theorem exists_floatingPoint_epsConstrainedNE_of_lowerBound {V Pl : Type*}
    [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]
    (G : StochasticGame V Pl) (x y : Pl → ℝ) (ℓ E : ℕ)
    (hℓ : 1000 * Fintype.card V ^ 2 ≤ ℓ)
    (σ : G.StrategyProfile) (hσ : G.IsConstrainedNashEquilibrium x y σ)
    (hlo : ∀ (i : Pl) (v w : V), G.owner v = some i → 0 < (σ i).dist v w →
      ((2 : ℝ) ^ E)⁻¹ ≤ (σ i).dist v w) :
    ∃ (σ' : G.StrategyProfile) (w : V → V → FloatNum),
      G.IsEpsConstrainedNashEquilibrium
        (32 * (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) x y σ' ∧
      (∀ (i : Pl) (v : V), G.owner v = some i → (G.edges v).Nonempty →
        InFloatDistSet ℓ (G.edges v) (fun u => (σ' i).dist v u) ∧
        (∀ u ∈ G.edges v, (w v u).IsPrec ℓ ∧ (w v u).exp.natAbs ≤ E + ℓ) ∧
        (0 < ∑ u ∈ G.edges v, (w v u).val) ∧
        (∀ u ∈ G.edges v, (σ' i).dist v u = (w v u).val / ∑ z ∈ G.edges v, (w v z).val)) := by
  classical
  by_cases hn0 : Fintype.card V = 0
  · exfalso; exact absurd hn0 (by
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.init⟩; omega)
  have hn1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
  have hℓ2 : 2 ≤ ℓ := by nlinarith
  have happrox : ∀ (i : Pl) (v : V), G.owner v = some i → (G.edges v).Nonempty →
      ∃ fv : V → FloatNum,
        (∀ u ∈ G.edges v, (fv u).IsPrec ℓ) ∧
        (∀ u ∈ G.edges v, (fv u).exp.natAbs ≤ E + ℓ) ∧
        (0 < ∑ u ∈ G.edges v, (fv u).val) ∧
        IsClose ℓ (G.edges v).card (∑ u ∈ G.edges v, (fv u).val) 1 ∧
        (∀ u ∈ G.edges v, IsClose ℓ 2 ((σ i).dist v u)
          ((fv u).val / ∑ z ∈ G.edges v, (fv z).val)) := fun i v ho hne =>
    exists_floatDist_approx hℓ2 (G.edges v) hne (fun u => (σ i).dist v u)
      (fun u _ => (σ i).nonneg v u) ((σ i).sum_eq_one v ho hne)
      (fun u _ hpos => hlo i v u ho hpos)
  let w : V → V → FloatNum := fun v u =>
    match hown : G.owner v with
    | none => ⟨0, 0⟩
    | some i =>
      if hne : (G.edges v).Nonempty then (happrox i v hown hne).choose u else ⟨0, 0⟩
  have hw_spec : ∀ (i : Pl) (v : V) (ho : G.owner v = some i) (hne : (G.edges v).Nonempty),
      (∀ u ∈ G.edges v, (w v u).IsPrec ℓ) ∧
      (∀ u ∈ G.edges v, (w v u).exp.natAbs ≤ E + ℓ) ∧
      (0 < ∑ u ∈ G.edges v, (w v u).val) ∧
      IsClose ℓ (G.edges v).card (∑ u ∈ G.edges v, (w v u).val) 1 ∧
      (∀ u ∈ G.edges v, IsClose ℓ 2 ((σ i).dist v u)
        ((w v u).val / ∑ z ∈ G.edges v, (w v z).val)) := fun i v ho hne => by
    have hweq : w v = (happrox i v ho hne).choose := by
      funext u; dsimp only [w]
      split
      · rename_i hown; exact absurd (ho.symm.trans hown) (by simp)
      · rename_i j hown
        have hji : j = i := Option.some.inj (hown.symm.trans ho)
        subst hji; simp [hne]
    simpa only [hweq] using (happrox i v ho hne).choose_spec
  let σ' : G.StrategyProfile := fun i =>
    { dist := fun v u =>
        if G.owner v = some i ∧ u ∈ G.edges v then
          (w v u).val / ∑ z ∈ G.edges v, (w v z).val
        else 0
      nonneg := fun v u => by
        split_ifs
        · exact div_nonneg (FloatNum.val_nonneg _)
            (Finset.sum_nonneg fun z _ => FloatNum.val_nonneg _)
        · exact le_rfl
      support_subset := fun v u hu => by simp [hu]
      sum_eq_one := fun v ho hne => by
        have hpos := (hw_spec i v ho hne).2.2.1
        calc ∑ u ∈ G.edges v, (if G.owner v = some i ∧ u ∈ G.edges v then
                (w v u).val / ∑ z ∈ G.edges v, (w v z).val else 0)
            = ∑ u ∈ G.edges v, (w v u).val / ∑ z ∈ G.edges v, (w v z).val :=
              Finset.sum_congr rfl fun u hu => by simp [ho, hu]
          _ = (∑ u ∈ G.edges v, (w v u).val) / ∑ z ∈ G.edges v, (w v z).val :=
              (Finset.sum_div _ _ _).symm
          _ = 1 := div_self hpos.ne' }
  have hsmall : (2 : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ 1 / 2 := by
    have hℓ3 : 3 ≤ ℓ := by
      have : 1 ≤ Fintype.card V ^ 2 := by nlinarith
      omega
    have hle : (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hval : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [hval] at hle; linarith
  let δ : ℝ := 8 * (2 : ℝ) ^ (-(ℓ : ℤ))
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hrel_prof : ∀ (τ₁ τ₂ : G.StrategyProfile),
      (∀ i v u, G.owner v = some i → (G.edges v).Nonempty →
        RelClose δ ((τ₁ i).dist v u) ((τ₂ i).dist v u)) →
      ∀ v u, RelClose δ (G.transitionMatrix τ₁ v u) (G.transitionMatrix τ₂ v u) := by
    intro τ₁ τ₂ hτ v u
    by_cases ht : G.edges v = ∅
    · rw [G.transitionMatrix_terminal τ₁ ht u, G.transitionMatrix_terminal τ₂ ht u]
      exact relClose_refl hδ_nonneg (by split_ifs <;> norm_num)
    · have hne : (G.edges v).Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
      cases hov : G.owner v with
      | none =>
        rw [G.transitionMatrix_stochastic τ₁ hne hov u, G.transitionMatrix_stochastic τ₂ hne hov u]
        exact relClose_refl hδ_nonneg (G.prob_nonneg v u)
      | some j =>
        rw [G.transitionMatrix_player τ₁ hne hov u, G.transitionMatrix_player τ₂ hne hov u]
        exact hτ j v u hov hne
  have hrel_σσ' : ∀ i v u, G.owner v = some i → (G.edges v).Nonempty →
      RelClose δ ((σ i).dist v u) ((σ' i).dist v u) := by
    intro i v u ho hne
    by_cases hu : u ∈ G.edges v
    · have hcl := (hw_spec i v ho hne).2.2.2.2 u hu
      have hrc := hcl.relClose_of_small hℓ2 hsmall
      have hdist : (σ' i).dist v u = (w v u).val / ∑ z ∈ G.edges v, (w v z).val := by
        simp [σ', ho, hu]
      have h42 : (4 : ℝ) * (2 : ℕ) * (2 : ℝ) ^ (-(ℓ : ℤ)) = δ := by dsimp only [δ]; push_cast; ring
      rw [hdist]; rwa [h42] at hrc
    · rw [(σ i).support_subset v u hu, (σ' i).support_subset v u hu]
      exact relClose_refl hδ_nonneg le_rfl
  have hdiff_payoff : ∀ (τ₁ τ₂ : G.StrategyProfile),
      (∀ i v u, G.owner v = some i → (G.edges v).Nonempty →
        RelClose δ ((τ₁ i).dist v u) ((τ₂ i).dist v u)) →
      ∀ i : Pl, |G.expectedPayoff τ₁ i - G.expectedPayoff τ₂ i| ≤
        16 * (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    intro τ₁ τ₂ hτ i
    rw [G.expectedPayoff_eq_init, G.expectedPayoff_eq_init,
      G.expectedPayoffFrom_eq_expectedReward, G.expectedPayoffFrom_eq_expectedReward]
    have htight := solan_continuity_expectedReward_tight
      (G.transitionMatrix_isStochastic τ₁) (G.transitionMatrix_isStochastic τ₂)
      (fun t ht => G.transitionMatrix_terminal_self τ₁ ((G.mem_terminals t).mp ht))
      (fun t ht => G.transitionMatrix_terminal_self τ₂ ((G.mem_terminals t).mp ht))
      (fun t => G.payoff t i) (fun t _ => G.payoff_nonneg t i) (fun t _ => G.payoff_le_one t i)
      hδ_nonneg (hrel_prof τ₁ τ₂ hτ) G.init
    have hnR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn1
    have hnSq : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
    have h4le : (Fintype.card V : ℝ) * (δ / 2) ≤
        16 * (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      dsimp only [δ]; nlinarith
    exact htight.trans h4le
  refine ⟨σ', w, ⟨fun i σ_dev => ?_, fun i => ?_⟩, fun i v ho hne => ?_⟩
  · have h1 := hdiff_payoff σ σ' hrel_σσ' i
    have h2 := hdiff_payoff (σ.update i σ_dev) (σ'.update i σ_dev) (fun j v u ho hne => by
      by_cases hji : j = i
      · subst hji
        rw [StochasticGame.StrategyProfile.update_self,
          StochasticGame.StrategyProfile.update_self]
        exact relClose_refl hδ_nonneg (σ_dev.nonneg v u)
      · rw [StochasticGame.StrategyProfile.update_of_ne σ hji,
          StochasticGame.StrategyProfile.update_of_ne σ' hji]
        exact hrel_σσ' j v u ho hne) i
    have hNE := hσ.1 i σ_dev
    rw [abs_le] at h1 h2
    linarith
  · have h1 := hdiff_payoff σ σ' hrel_σσ' i
    have hcon := hσ.2 i
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
    have hn0' : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    rw [abs_le] at h1
    exact ⟨by nlinarith, by nlinarith⟩
  · have hs := hw_spec i v ho hne
    refine ⟨⟨w v, hs.1, hs.2.2.1, fun u hu => by simp [σ', ho, hu], hs.2.2.2.1⟩,
      fun u hu => ⟨hs.1 u hu, hs.2.1 u hu⟩, hs.2.2.1, fun u hu => by simp [σ', ho, hu]⟩

/-- **Lemma `lem:floating-point-eps-nash` (`main.tex:763-766`)**:
if there exists a constrained stationary Nash equilibrium `σ`, then for every `ℓ ≥ 1000 * |V|²`,
there exists a `(32 * |V|² * 2 ^ (-ℓ))`-constrained stationary Nash equilibrium `σ'` whose
distributions at all player-owned non-terminal vertices belong to `𝒟(ℓ)`. -/
theorem exists_floatingPoint_epsConstrainedNE {V Pl : Type*}
    [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]
    (G : StochasticGame V Pl) (x y : Pl → ℝ) (ℓ : ℕ)
    (hℓ : 1000 * Fintype.card V ^ 2 ≤ ℓ)
    (hex : ∃ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ) :
    ∃ σ' : G.StrategyProfile,
      G.IsEpsConstrainedNashEquilibrium
        (32 * (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) x y σ' ∧
      ∀ (i : Pl) (v : V), G.owner v = some i → (G.edges v).Nonempty →
        InFloatDistSet ℓ (G.edges v) (fun u => (σ' i).dist v u) := by
  classical
  obtain ⟨σ, hσ⟩ := hex
  -- Find a uniform finite lower bound `(2 ^ E)⁻¹` on all finitely many positive entries of `σ`.
  let posVals : Finset ℝ :=
    (Finset.univ.filter fun t : Pl × V × V =>
      G.owner t.2.1 = some t.1 ∧ 0 < (σ t.1).dist t.2.1 t.2.2).image
      fun t => (σ t.1).dist t.2.1 t.2.2
  have hexE : ∃ E : ℕ, ∀ (i : Pl) (v w : V), G.owner v = some i → 0 < (σ i).dist v w →
      ((2 : ℝ) ^ E)⁻¹ ≤ (σ i).dist v w := by
    by_cases hne : posVals.Nonempty
    · obtain ⟨rmin, hrmin_mem, hrmin_le⟩ := posVals.exists_min_image id hne
      obtain ⟨⟨i₀, v₀, w₀⟩, ht, rfl⟩ := Finset.mem_image.mp hrmin_mem
      have hpos : 0 < (σ i₀).dist v₀ w₀ := (Finset.mem_filter.mp ht).2.2
      obtain ⟨E, hE⟩ := exists_nat_gt ((σ i₀).dist v₀ w₀)⁻¹
      refine ⟨E, fun i v w ho hpw => ?_⟩
      have hmem : (σ i).dist v w ∈ posVals :=
        Finset.mem_image.mpr ⟨(i, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hpw⟩, rfl⟩
      have hle_r : (σ i₀).dist v₀ w₀ ≤ (σ i).dist v w := hrmin_le _ hmem
      have h2E : ((E : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast nat_le_two_pow E
      have hinv : ((2 : ℝ) ^ E)⁻¹ ≤ (σ i₀).dist v₀ w₀ := by
        rw [inv_le_comm₀ (pow_pos (by norm_num) E) hpos]
        exact hE.le.trans h2E
      exact hinv.trans hle_r
    · refine ⟨0, fun i v w ho hpw => ?_⟩
      exfalso
      have hmem : (σ i).dist v w ∈ posVals :=
        Finset.mem_image.mpr ⟨(i, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, hpw⟩, rfl⟩
      exact hne ⟨_, hmem⟩
  obtain ⟨E, hE⟩ := hexE
  obtain ⟨σ', _, hcon, hfl⟩ :=
    exists_floatingPoint_epsConstrainedNE_of_lowerBound G x y ℓ E hℓ σ hσ hE
  exact ⟨σ', hcon, fun i v ho hne => (hfl i v ho hne).1⟩

/-- Combined consequence of `lem:double-exponential-patience` and `lem:floating-point-eps-nash`
(`main.tex:853, 863`): on any rational game of bit-size `τ` admitting a constrained NE, there
exists a `(32 * |V|² * 2 ^ (-ℓ))`-constrained NE represented by `ℓ`-bit floating-point weights
whose exponents satisfy `|exp| ≤ τ * 2 ^ (80 * (m * |Pl| + 1)) + ℓ` (hence polynomial bit-size
`O(log τ + m * |Pl| + log ℓ)`). -/
theorem exists_succinct_floatingPoint_epsConstrainedNE {V Pl : Type*}
    [Fintype V] [DecidableEq V] [Fintype Pl] [DecidableEq Pl]
    (G : StochasticGame V Pl) (x y : Pl → ℝ) (τ ℓ : ℕ)
    (hτ : HasRationalBitSize G x y τ) (hℓ : 1000 * Fintype.card V ^ 2 ≤ ℓ)
    (hex : ∃ σ : G.StrategyProfile, G.IsConstrainedNashEquilibrium x y σ) :
    ∃ (σ' : G.StrategyProfile) (w : V → V → FloatNum),
      G.IsEpsConstrainedNashEquilibrium
        (32 * (Fintype.card V : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) x y σ' ∧
      (∀ (i : Pl) (v : V), G.owner v = some i → (G.edges v).Nonempty →
        InFloatDistSet ℓ (G.edges v) (fun u => (σ' i).dist v u) ∧
        (∀ u ∈ G.edges v, (w v u).IsPrec ℓ ∧
          (w v u).exp.natAbs ≤ τ * 2 ^ (80 * (G.numEdges * Fintype.card Pl + 1)) + ℓ) ∧
        (0 < ∑ u ∈ G.edges v, (w v u).val) ∧
        (∀ u ∈ G.edges v, (σ' i).dist v u = (w v u).val / ∑ z ∈ G.edges v, (w v z).val)) := by
  obtain ⟨σ, hσ, hlo⟩ := exists_constrainedNE_doubleExp_lower_bound G x y τ hτ hex
  exact exists_floatingPoint_epsConstrainedNE_of_lowerBound G x y ℓ
    (τ * 2 ^ (80 * (G.numEdges * Fintype.card Pl + 1))) hℓ σ hσ hlo

end Papers.arxiv_2508_15356
