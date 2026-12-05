module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Erickson, "Mage: Cracking Elliptic
   Curve Cryptography with Cross-Axis Transformers", arXiv:2512.12483,
   https://arxiv.org/abs/2512.12483. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2512_12483.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
# Modular Wrap-Around, Keyspace Storage, Uniform Byte Guessing, and AdamW (`arXiv:2512.12483`)

Formalizes the mathematical definitions and properties appearing in Sections 1 and 2 of Lily
Erickson, *Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers*
(`arXiv:2512.12483`):

- Section 1 (`main.tex:75-77`): Euclidean remainder identity `r = a - n * ⌊a / n⌋` and
  many-to-one wrap-around non-injectivity.
- Section 1 (`main.tex:100`): `secp256r1` 32-byte keyspace cardinality and full rainbow-table
  zettabyte storage bounds (`~7.41 * 10^57 ZB`).
- Section 2.2 (`main.tex:140`): uniform random byte guessing probability `1 / 256 ≈ 0.0039`.
- Section 2.2–2.3 (`main.tex:130-148`, Equation (1)): AdamW denominator `adamWDenom` and
  positivity (`adamW_denom_pos`), update equation (`adamWStep`), momentum-reversal ascent
  condition, and the `β₁ = 0` momentum-free reduction (`adamWNoMomentumStep`) with adaptive step
  bounds and guaranteed descent direction.
-/

public section

namespace Papers.arxiv_2512_12483

/-! ### Section 1: Modular Remainder and Wrap-Around (`main.tex:75-77`) -/

/-- Euclidean remainder formula `r = a - n * (a / n)` (`main.tex:75`). -/
def intRemainder (a n : ℤ) : ℤ := a - n * (a / n)

/-- Section 1 (`main.tex:75`): `intRemainder a n` coincides with `a % n`. -/
theorem intRemainder_eq_emod (a n : ℤ) : intRemainder a n = a % n := by
  unfold intRemainder
  linarith [Int.mul_ediv_add_emod a n]

/-- Section 1 (`main.tex:75`): for `0 < n`, `intRemainder a n` matches the real-floor expression
`a - n * ⌊a / n⌋`. -/
theorem intRemainder_eq_sub_mul_floor (a : ℤ) {n : ℤ} (hn : 0 < n) :
    (intRemainder a n : ℝ) = (a : ℝ) - (n : ℝ) * (⌊(a : ℝ) / (n : ℝ)⌋ : ℝ) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv_eq : ⌊(a : ℝ) / (n : ℝ)⌋ = a / n := by
    rw [Int.floor_eq_iff]
    have hrem_nn : 0 ≤ a % n := Int.emod_nonneg a (ne_of_gt hn)
    have hrem_lt : a % n < n := Int.emod_lt_of_pos a hn
    have hEq : (a : ℝ) = (n : ℝ) * (a / n : ℤ) + (a % n : ℤ) := by
      exact_mod_cast (Int.mul_ediv_add_emod a n).symm
    constructor
    · rw [le_div_iff₀ hn_real]
      have h1 : (0 : ℝ) ≤ (a % n : ℤ) := by exact_mod_cast hrem_nn
      linarith
    · rw [div_lt_iff₀ hn_real]
      have h2 : ((a % n : ℤ) : ℝ) < (n : ℝ) := by exact_mod_cast hrem_lt
      linarith
  rw [hdiv_eq]
  unfold intRemainder
  push_cast
  ring

/-- For `0 < n`, the remainder lies in `[0, n)`. -/
theorem intRemainder_mem_range (a : ℤ) {n : ℤ} (hn : 0 < n) :
    0 ≤ intRemainder a n ∧ intRemainder a n < n := by
  rw [intRemainder_eq_emod]
  exact ⟨Int.emod_nonneg a (ne_of_gt hn), Int.emod_lt_of_pos a hn⟩

/-- Adding any integer multiple of `n` preserves the remainder (`main.tex:77`). -/
theorem intRemainder_add_mul (a n k : ℤ) :
    intRemainder (a + n * k) n = intRemainder a n := by
  rw [intRemainder_eq_emod, intRemainder_eq_emod, Int.add_mul_emod_self_left]

/-- Section 1 (`main.tex:77`): for `0 < n`, reduction modulo `n` is not injective (recovering `a`
from `r = a % n` is impossible without the wrap-around quotient). -/
theorem intRemainder_not_injective {n : ℤ} (hn : 0 < n) :
    ¬ Function.Injective (fun a : ℤ ↦ intRemainder a n) := by
  intro hinj
  have hEq : intRemainder (0 + n * 1) n = intRemainder 0 n := intRemainder_add_mul 0 n 1
  have h0 : 0 + n * 1 = 0 := hinj hEq
  omega

/-! ### Section 1 & 2.2: `secp256r1` Keyspace, Rainbow Table Storage, and Random Byte Guessing -/

/-- A 32-byte array over `Fin 256` has cardinality `secp256r1Keyspace = 256 ^ 32`
(`main.tex:100`, `main.tex:301`, `main.tex:319`). -/
theorem secp256r1_keyspace_card : Fintype.card (Fin 32 → Fin 256) = secp256r1Keyspace := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, secp256r1Keyspace_eq]

/-- Section 1 (`main.tex:100`): a complete 64-byte-per-entry rainbow table for `secp256r1` occupies
between `7.41 * 10 ^ 57` and `7.42 * 10 ^ 57` zettabytes (`1 ZB = 10 ^ 21` bytes). -/
theorem rainbowTable_zettabytes_bounds :
    (741 / 100 : ℝ) * (10 : ℝ) ^ 57 < (rainbowTableTotalBytes : ℝ) / (10 : ℝ) ^ 21 ∧
      (rainbowTableTotalBytes : ℝ) / (10 : ℝ) ^ 21 < (742 / 100 : ℝ) * (10 : ℝ) ^ 57 := by
  have hbytes : (rainbowTableTotalBytes : ℝ) = 64 * ((2 : ℝ) ^ 128) * ((2 : ℝ) ^ 128) := by
    have hnat : rainbowTableTotalBytes = 64 * 2 ^ 128 * 2 ^ 128 := by
      rw [rainbowTableTotalBytes_eq_two_pow, show (262 : ℕ) = 6 + 128 + 128 by decide,
        pow_add, pow_add, show (2 : ℕ) ^ 6 = 64 by decide]
    exact_mod_cast hnat
  have hu_lo : (3402823 / 1000000 : ℝ) * (10 : ℝ) ^ 38 < (2 : ℝ) ^ 128 := by norm_num
  have hu_hi : (2 : ℝ) ^ 128 < (3402824 / 1000000 : ℝ) * (10 : ℝ) ^ 38 := by norm_num
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 21 := by positivity
  rw [hbytes, lt_div_iff₀ h10pos, div_lt_iff₀ h10pos]
  constructor
  · have hsq : ((3402823 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 < ((2 : ℝ) ^ 128) ^ 2 := by
      nlinarith
    have hmul :
        (741 / 100 : ℝ) * (10 : ℝ) ^ 57 * (10 : ℝ) ^ 21 <
          64 * ((3402823 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 := by
      norm_num
    nlinarith
  · have hsq : ((2 : ℝ) ^ 128) ^ 2 < ((3402824 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 := by
      nlinarith
    have hmul :
        64 * ((3402824 / 1000000 : ℝ) * (10 : ℝ) ^ 38) ^ 2 <
          (742 / 100 : ℝ) * (10 : ℝ) ^ 57 * (10 : ℝ) ^ 21 := by
      norm_num
    nlinarith

/-- Uniform guessing probability for a single byte `b : Fin 256` (`main.tex:140`). -/
noncomputable def uniformByteGuessProb (b : Fin 256) : ℝ :=
  ((Finset.univ.filter (fun x : Fin 256 ↦ x = b)).card : ℝ) / (Fintype.card (Fin 256) : ℝ)

/-- Section 2.2 (`main.tex:140`): guessing a uniformly random byte succeeds with probability
`1 / 256`. -/
theorem uniformByteGuessProb_eq (b : Fin 256) : uniformByteGuessProb b = 1 / 256 := by
  unfold uniformByteGuessProb
  have hcard : (Finset.univ.filter (fun x : Fin 256 ↦ x = b)).card = 1 := by
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
  rw [hcard, Fintype.card_fin]
  norm_num

/-- Section 2.2 (`main.tex:140`): `1 / 256 = 0.00390625` satisfies `0.0039 < 1 / 256 < 0.0040`. -/
theorem uniformByteGuessProb_bounds (b : Fin 256) :
    (39 / 10000 : ℝ) < uniformByteGuessProb b ∧ uniformByteGuessProb b < (40 / 10000 : ℝ) := by
  rw [uniformByteGuessProb_eq]
  norm_num

/-- Uniform guessing probability for a complete 32-byte `secp256r1` key `k : Fin 32 → Fin 256`. -/
noncomputable def uniformFullKeyGuessProb (k : Fin 32 → Fin 256) : ℝ :=
  ((Finset.univ.filter (fun x : Fin 32 → Fin 256 ↦ x = k)).card : ℝ) /
    (Fintype.card (Fin 32 → Fin 256) : ℝ)

/-- Guessing a full uniformly random 32-byte key succeeds with probability
`1 / secp256r1Keyspace`. -/
theorem uniformFullKeyGuessProb_eq (k : Fin 32 → Fin 256) :
    uniformFullKeyGuessProb k = 1 / (secp256r1Keyspace : ℝ) := by
  unfold uniformFullKeyGuessProb
  have hcard : (Finset.univ.filter (fun x : Fin 32 → Fin 256 ↦ x = k)).card = 1 := by
    simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton]
  rw [hcard, secp256r1_keyspace_card]
  norm_num

/-! ### Section 2.2–2.3: AdamW Update Rule and `β₁ = 0` Reduction (`main.tex:144-148`) -/

/-- Adaptive denominator `√(β₂ v_{t-1} + (1 - β₂) g_t^2) + ε` in Equation (1) (`main.tex:145`). -/
noncomputable def adamWDenom (β₂ ε v g : ℝ) : ℝ :=
  Real.sqrt (β₂ * v + (1 - β₂) * g ^ 2) + ε

/-- AdamW scalar parameter update rule from Equation (1) (`main.tex:145`):
`θ_{t+1} = θ_t - η * (β₁ m_{t-1} + (1 - β₁) g_t) / (√(β₂ v_{t-1} + (1 - β₂) g_t^2) + ε)
  - η λ θ_t`. -/
noncomputable def adamWStep (η β₁ β₂ ε lam θ m v g : ℝ) : ℝ :=
  θ - η * ((β₁ * m + (1 - β₁) * g) / adamWDenom β₂ ε v g) - η * lam * θ

/-- Momentum-free AdamW update obtained by setting `β₁ = 0` (`main.tex:148`):
`θ_{t+1} = (1 - η λ) θ_t - η * g_t / (√(β₂ v_{t-1} + (1 - β₂) g_t^2) + ε)`. -/
noncomputable def adamWNoMomentumStep (η β₂ ε lam θ v g : ℝ) : ℝ :=
  (1 - η * lam) * θ - η * (g / adamWDenom β₂ ε v g)

/-- The AdamW denominator `adamWDenom β₂ ε v g` is strictly positive whenever `0 < ε`. -/
theorem adamW_denom_pos {β₂ ε v g : ℝ} (hε : 0 < ε) : 0 < adamWDenom β₂ ε v g := by
  unfold adamWDenom
  linarith [Real.sqrt_nonneg (β₂ * v + (1 - β₂) * g ^ 2)]

/-- Section 2.3 (`main.tex:148`): setting `β₁ = 0` eliminates dependence on the previous first
moment `m` and reduces Equation (1) to `adamWNoMomentumStep`. -/
theorem adamWStep_beta1_zero (η β₂ ε lam θ m v g : ℝ) :
    adamWStep η 0 β₂ ε lam θ m v g = adamWNoMomentumStep η β₂ ε lam θ v g := by
  unfold adamWStep adamWNoMomentumStep
  ring

/-- When `β₁ = 0` and the gradient vanishes (`g = 0`), the update reduces to decoupled weight
decay `(1 - η λ) θ`. -/
theorem adamWNoMomentumStep_zero_grad (η β₂ ε lam θ v : ℝ) :
    adamWNoMomentumStep η β₂ ε lam θ v 0 = (1 - η * lam) * θ := by
  unfold adamWNoMomentumStep
  simp

/-- The momentum-free adaptive step magnitude is bounded by `|g| / ε`. -/
theorem adamWNoMomentumStep_step_abs_le_div_eps {β₂ ε v g : ℝ} (hε : 0 < ε) :
    |g / adamWDenom β₂ ε v g| ≤ |g| / ε := by
  have hden : 0 < adamWDenom β₂ ε v g := adamW_denom_pos hε
  rw [abs_div, abs_of_pos hden]
  gcongr
  unfold adamWDenom
  linarith [Real.sqrt_nonneg (β₂ * v + (1 - β₂) * g ^ 2)]

/-- For `0 ≤ β₂ < 1`, `0 ≤ v`, and `0 < ε`, the momentum-free normalized gradient is strictly
bounded by `1 / √(1 - β₂)` uniformly in `g : ℝ`. -/
theorem adamWNoMomentumStep_step_abs_lt {β₂ ε v g : ℝ} (hβ₂_nn : 0 ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hv : 0 ≤ v) (hε : 0 < ε) :
    |g / adamWDenom β₂ ε v g| < 1 / Real.sqrt (1 - β₂) := by
  have h1m : 0 < 1 - β₂ := by linarith
  have hs1m : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1m
  have hden : 0 < adamWDenom β₂ ε v g := adamW_denom_pos hε
  have hrad : (1 - β₂) * g ^ 2 ≤ β₂ * v + (1 - β₂) * g ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - β₂) * |g| ≤ Real.sqrt (β₂ * v + (1 - β₂) * g ^ 2) := by
    calc
      Real.sqrt (1 - β₂) * |g| = Real.sqrt (1 - β₂) * Real.sqrt (g ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
      _ = Real.sqrt ((1 - β₂) * g ^ 2) := (Real.sqrt_mul h1m.le (g ^ 2)).symm
      _ ≤ Real.sqrt (β₂ * v + (1 - β₂) * g ^ 2) := Real.sqrt_le_sqrt hrad
  rw [abs_div, abs_of_pos hden, div_lt_div_iff₀ hden hs1m]
  unfold adamWDenom
  linarith

/-- Section 2.3 (`main.tex:148`): with `β₁ = 0` and zero weight decay (`lam = 0`), every nonzero
gradient produces a strict descent step `(θ_{t+1} - θ_t) * g < 0`. -/
theorem adamWNoMomentumStep_descent_direction {η β₂ ε θ v g : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hg : g ≠ 0) :
    (adamWNoMomentumStep η β₂ ε 0 θ v g - θ) * g < 0 := by
  unfold adamWNoMomentumStep
  have hden : 0 < adamWDenom β₂ ε v g := adamW_denom_pos hε
  have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
  have hrew :
      ((1 - η * 0) * θ - η * (g / adamWDenom β₂ ε v g) - θ) * g =
        -(η * g ^ 2 / adamWDenom β₂ ε v g) := by
    ring
  rw [hrew]
  exact neg_lt_zero.mpr (div_pos (mul_pos hη hg2) hden)

/-- Section 2.2 (`main.tex:136`): when `β₁ > 0` and stale momentum opposes the current random
gradient strongly enough (`β₁ * m * g < -(1 - β₁) * g ^ 2`), the AdamW step (with `lam = 0`)
moves in the ascent direction `(θ_{t+1} - θ_t) * g > 0`. -/
theorem adamWStep_momentum_reversal {η β₁ β₂ ε θ m v g : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hrev : β₁ * m * g < -(1 - β₁) * g ^ 2) :
    0 < (adamWStep η β₁ β₂ ε 0 θ m v g - θ) * g := by
  unfold adamWStep
  have hden : 0 < adamWDenom β₂ ε v g := adamW_denom_pos hε
  have hnum_neg : β₁ * m * g + (1 - β₁) * g ^ 2 < 0 := by linarith
  have hrew :
      (θ - η * ((β₁ * m + (1 - β₁) * g) / adamWDenom β₂ ε v g) - η * 0 * θ - θ) * g =
        η * (-(β₁ * m * g + (1 - β₁) * g ^ 2)) / adamWDenom β₂ ε v g := by
    ring
  rw [hrew]
  exact div_pos (mul_pos hη (neg_pos.mpr hnum_neg)) hden

/-- Non-degenerate concrete witness of momentum reversal (`main.tex:136`) at standard AdamW
hyperparameters `β₁ = 0.9`, `β₂ = 0.999`, `η = 10⁻³`, `ε = 10⁻⁸`, `m = -1`, `g = 1`, `v = 1`. -/
theorem adamWStep_momentum_reversal_witness :
    0 < (adamWStep (1 / 1000) (9 / 10) (999 / 1000) (1 / 10 ^ 8) 0 1 (-1) 1 1 - 1) * 1 := by
  apply adamWStep_momentum_reversal <;> norm_num

/-- Non-degenerate concrete witness that setting `β₁ = 0` restores strict descent on the same
state where standard AdamW reversed direction. -/
theorem adamWNoMomentumStep_descent_witness :
    (adamWStep (1 / 1000) 0 (999 / 1000) (1 / 10 ^ 8) 0 1 (-1) 1 1 - 1) * 1 < 0 := by
  rw [adamWStep_beta1_zero]
  apply adamWNoMomentumStep_descent_direction <;> norm_num

end Papers.arxiv_2512_12483
