module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Morales, "On higher order Horadam
   3-parameter generalized quaternions", arXiv:2510.15931 (v1),
   https://arxiv.org/abs/2510.15931. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Algebra.Quaternion.ThreeParamQuaternion

/-!
# Higher-Order Horadam Sequences in 3-Parameter Generalized Quaternions

This module develops the scalar and quaternionic higher-order Horadam sequences introduced by
Gamaliel Morales (`arXiv:2510.15931v1`) over the canonical 3-parameter generalized quaternion
algebra `ℍ₃[R, c₁, c₂, c₃]` (`PaperLib.Algebra.ThreeParamQuaternion.Basic`), proved under
standard Lean axioms.

We formalize:
* scalar higher-order Horadam numbers `higherHoradam`, higher-order generalized Fibonacci numbers
  `higherGenFib`, and higher-order Fibonacci numbers `higherFib`, with bridges to
  `LinearRecurrence.horadam`, `LinearRecurrence.lucasU`, and `Nat.fib`, together with their
  recurrences, Cassini, Catalan, and d'Ocagne identities, finite-sum formula, and basis expansion;
* higher-order Horadam, generalized Fibonacci, and Fibonacci 3-parameter generalized quaternion
  sequences (`higherHoradamQuat`, `higherGenFibQuat`, `higherFibQuat`) in `ℍ₃[ℝ, l₁, l₂, l₃]`,
  their second-order quaternionic recurrence, quadratic norm identity via `phiNormFactor` and
  `ThreeParamQuaternion.normForm`, and Binet formulas via `thetaQuat`.

## Main declarations

* `Papers.arxiv_2510_15931.higherHoradam`, `Papers.arxiv_2510_15931.higherGenFib`,
  `Papers.arxiv_2510_15931.higherFib`: scalar higher-order Horadam, generalized Fibonacci, and
  Fibonacci sequences.
* `Papers.arxiv_2510_15931.higherHoradam_cassini`,
  `Papers.arxiv_2510_15931.higherHoradam_catalan`,
  `Papers.arxiv_2510_15931.higherHoradam_dOcagne`,
  `Papers.arxiv_2510_15931.sum_higherHoradam`,
  `Papers.arxiv_2510_15931.higherHoradam_eq_higherGenFib_comb`,
  `Papers.arxiv_2510_15931.higherGenFib_eq_higherFib_of_add_mul`: scalar Section 1 identities and
  Fibonacci specialization.
* `Papers.arxiv_2510_15931.higherHoradamQuat`, `Papers.arxiv_2510_15931.higherGenFibQuat`,
  `Papers.arxiv_2510_15931.higherFibQuat`, `Papers.arxiv_2510_15931.phiNormFactor`,
  `Papers.arxiv_2510_15931.thetaQuat`: quaternionic sequences in `ℍ₃[ℝ, l₁, l₂, l₃]` and
  Binet/norm auxiliaries.
* `Papers.arxiv_2510_15931.higherHoradamQuat_add_two`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_mul_star`,
  `Papers.arxiv_2510_15931.normForm_higherHoradamQuat`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_eq_binet`,
  `Papers.arxiv_2510_15931.higherGenFibQuat_eq_binet`: quaternionic recurrence, norm identity,
  and Binet formulas.

## Source correspondence

* `HIGHER_HORADAM.tex` (`arXiv:2510.15931v1`, Sections 1–2):
  * Equation (1): `horadamCoeffA`, `horadamCoeffB`, `higherHoradam`,
    `higherHoradam_eq_horadam_div_horadam`, `higherHoradam_eq_horadam`, `higherHoradam_step_one`.
  * Equation (2): `higherHoradam_add_two`, `higherHoradam_zero`, `higherHoradam_one`.
  * Equation (3) & Fibonacci specialization: `higherGenFib`, `higherHoradam_zero_one`,
    `higherGenFib_eq_lucasU_div_lucasU`, `higherGenFib_eq_lucasU`, `higherGenFib_step_one`,
    `higherFib`, `higherFib_eq_fib_div_fib`, `higherGenFib_eq_higherFib_of_add_mul`.
  * Section 1 unnumbered Cassini, Catalan, and d'Ocagne identities: `higherHoradam_cassini`,
    `higherHoradam_catalan`, `higherHoradam_dOcagne`, `higherGenFib_cassini`,
    `higherGenFib_catalan`, `higherGenFib_dOcagne`.
  * Equation (4): `sum_higherHoradam`.
  * Equation (6): `higherHoradam_eq_higherGenFib_comb`.
  * Section 2, Table 1: `ThreeParamQuaternion` (`PaperLib`),
    `ThreeParamQuaternion.normForm`, `ThreeParamQuaternion.mul_star_self`, `higherFibQuat`,
    `higherGenFibQuat_eq_higherFibQuat_of_add_mul`.
  * Equations (7)–(8): `higherHoradamQuat`, `higherGenFibQuat`.
  * Theorem 2.1: `higherHoradamQuat_add_two`.
  * Theorem 2.2: `phiNormFactor`, `normForm_higherHoradamQuat`,
    `higherHoradamQuat_mul_star`.
  * Theorem 2.3: `thetaQuat`, `higherHoradamQuat_eq_binet`.
  * Corollary 2.4: `higherGenFibQuat_eq_binet`.
-/

@[expose] public section

namespace Papers.arxiv_2510_15931

open PaperLib
open scoped PaperLib.ThreeParamQuaternion

/-! ### Part 2: Higher-order Horadam, generalized Fibonacci, and Fibonacci numbers -/

/-- First Binet numerator coefficient `A = W₁ - W₀ * β` of a Horadam sequence with initial values
`W₀, W₁` and characteristic root `β`. -/
def horadamCoeffA (W₀ W₁ β : ℝ) : ℝ := W₁ - W₀ * β

/-- Definitional formula for `horadamCoeffA`. -/
theorem horadamCoeffA_def (W₀ W₁ β : ℝ) : horadamCoeffA W₀ W₁ β = W₁ - W₀ * β := rfl

/-- Second Binet numerator coefficient `B = W₁ - W₀ * α` of a Horadam sequence with initial values
`W₀, W₁` and characteristic root `α`. -/
def horadamCoeffB (W₀ W₁ α : ℝ) : ℝ := W₁ - W₀ * α

/-- Definitional formula for `horadamCoeffB`. -/
theorem horadamCoeffB_def (W₀ W₁ α : ℝ) : horadamCoeffB W₀ W₁ α = W₁ - W₀ * α := rfl

/-- Difference identity `A - B = W₀ * (α - β)` for the Horadam Binet coefficients. -/
theorem horadamCoeffA_sub_horadamCoeffB (W₀ W₁ α β : ℝ) :
    horadamCoeffA W₀ W₁ β - horadamCoeffB W₀ W₁ α = W₀ * (α - β) := by
  rw [horadamCoeffA_def, horadamCoeffB_def]; ring

/-- Product identity `A * B = W₁² - (α + β) * W₀ * W₁ + α * β * W₀²` for the Horadam Binet
coefficients. -/
theorem horadamCoeffA_mul_horadamCoeffB (W₀ W₁ α β : ℝ) :
    horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α =
      W₁ ^ 2 - (α + β) * W₀ * W₁ + α * β * W₀ ^ 2 := by
  rw [horadamCoeffA_def, horadamCoeffB_def]; ring

/-- The `n`-th higher-order Horadam number `W_n(s) = (A α^(s n) - B β^(s n)) / (A α^s - B β^s)`
associated with initial parameters `W₀, W₁`, characteristic roots `α, β`, and order `s`. -/
noncomputable def higherHoradam (W₀ W₁ α β : ℝ) (s n : ℕ) : ℝ :=
  (horadamCoeffA W₀ W₁ β * α ^ (s * n) - horadamCoeffB W₀ W₁ α * β ^ (s * n)) /
    (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)

/-- Definitional formula for `higherHoradam`. -/
theorem higherHoradam_def (W₀ W₁ α β : ℝ) (s n : ℕ) :
    higherHoradam W₀ W₁ α β s n =
      (horadamCoeffA W₀ W₁ β * α ^ (s * n) - horadamCoeffB W₀ W₁ α * β ^ (s * n)) /
        (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) := rfl

/-- When `α ≠ β`, the higher-order Horadam number `W_n(s)` equals the quotient `W_{s n} / W_s` of
`LinearRecurrence.horadam W₀ W₁ (α + β) (-(α * β))` values. -/
theorem higherHoradam_eq_horadam_div_horadam (W₀ W₁ : ℝ) {α β : ℝ} (hαβ : α ≠ β) (s n : ℕ) :
    higherHoradam W₀ W₁ α β s n =
      LinearRecurrence.horadam W₀ W₁ (α + β) (-(α * β)) (s * n) /
        LinearRecurrence.horadam W₀ W₁ (α + β) (-(α * β)) s := by
  rw [LinearRecurrence.horadam_eq_div_of_ne W₀ W₁ hαβ (s * n),
    LinearRecurrence.horadam_eq_div_of_ne W₀ W₁ hαβ s, higherHoradam_def, horadamCoeffA_def,
    horadamCoeffB_def, div_div_div_cancel_right₀ (sub_ne_zero.mpr hαβ)]

/-- Second-order linear recurrence `W_{n + 2}(s) = (α^s + β^s) W_{n + 1}(s) - (α β)^s W_n(s)` for
higher-order Horadam numbers. -/
theorem higherHoradam_add_two (W₀ W₁ α β : ℝ) (s n : ℕ) :
    higherHoradam W₀ W₁ α β s (n + 2) =
      (α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s (n + 1) -
        (α * β) ^ s * higherHoradam W₀ W₁ α β s n := by
  rw [higherHoradam_def, higherHoradam_def, higherHoradam_def]
  have hn1 : s * (n + 1) = s * n + s := by ring
  have hn2 : s * (n + 2) = s * n + s + s := by ring
  rw [hn1, hn2, pow_add, pow_add, pow_add, pow_add, mul_pow]
  ring

/-- Initial value `W_0(s) = W₀ (α - β) / (A α^s - B β^s)` of the higher-order Horadam sequence. -/
theorem higherHoradam_zero (W₀ W₁ α β : ℝ) (s : ℕ) :
    higherHoradam W₀ W₁ α β s 0 =
      W₀ * (α - β) / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) := by
  rw [higherHoradam_def, mul_zero, pow_zero, pow_zero, mul_one, mul_one,
    horadamCoeffA_sub_horadamCoeffB]

/-- Normalized initial value `W_1(s) = 1` whenever the denominator `A α^s - B β^s` is nonzero. -/
theorem higherHoradam_one {W₀ W₁ α β : ℝ} {s : ℕ}
    (hWs : horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s ≠ 0) :
    higherHoradam W₀ W₁ α β s 1 = 1 := by
  rw [higherHoradam_def, mul_one]
  exact div_self hWs

/-- When `A α^s - B β^s ≠ 0`, `higherHoradam W₀ W₁ α β s` coincides with the Horadam sequence
`LinearRecurrence.horadam (W_0(s)) 1 (α^s + β^s) (-((α β)^s))`. -/
theorem higherHoradam_eq_horadam {W₀ W₁ α β : ℝ} {s : ℕ}
    (hWs : horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s ≠ 0) (n : ℕ) :
    higherHoradam W₀ W₁ α β s n =
      LinearRecurrence.horadam (higherHoradam W₀ W₁ α β s 0) 1 (α ^ s + β ^ s)
        (-((α * β) ^ s)) n := by
  have hsol :
      (LinearRecurrence.orderTwo (α ^ s + β ^ s) (-(-((α * β) ^ s)))).IsSolution
        (higherHoradam W₀ W₁ α β s) := by
    rw [neg_neg, LinearRecurrence.isSolution_orderTwo_iff]
    exact higherHoradam_add_two W₀ W₁ α β s
  have heq := LinearRecurrence.horadam_eq_of_isSolution hsol n
  rw [higherHoradam_one hWs] at heq
  exact heq.symm

/-- At order parameter `s = 1`, `W_n(1) = (A α^n - B β^n) / (A α - B β)`. -/
theorem higherHoradam_step_one (W₀ W₁ α β : ℝ) (n : ℕ) :
    higherHoradam W₀ W₁ α β 1 n =
      (horadamCoeffA W₀ W₁ β * α ^ n - horadamCoeffB W₀ W₁ α * β ^ n) /
        (horadamCoeffA W₀ W₁ β * α - horadamCoeffB W₀ W₁ α * β) := by
  rw [higherHoradam_def, one_mul, pow_one, pow_one]

/-- The `n`-th higher-order generalized Fibonacci number
`U_n(s) = (α^(s n) - β^(s n)) / (α^s - β^s)`. -/
noncomputable def higherGenFib (α β : ℝ) (s n : ℕ) : ℝ :=
  (α ^ (s * n) - β ^ (s * n)) / (α ^ s - β ^ s)

/-- Definitional formula for `higherGenFib`. -/
theorem higherGenFib_def (α β : ℝ) (s n : ℕ) :
    higherGenFib α β s n = (α ^ (s * n) - β ^ (s * n)) / (α ^ s - β ^ s) := rfl

/-- Specializing `higherHoradam` to `(W₀, W₁) = (0, 1)` yields `higherGenFib`. -/
@[simp, grind =]
theorem higherHoradam_zero_one (α β : ℝ) (s n : ℕ) :
    higherHoradam 0 1 α β s n = higherGenFib α β s n := by
  simp [higherHoradam_def, higherGenFib_def, horadamCoeffA_def, horadamCoeffB_def]

/-- When `α ≠ β`, `U_n(s)` equals the quotient `U_{s n} / U_s` of `LinearRecurrence.lucasU`
values with parameters `(α + β, α * β)`. -/
theorem higherGenFib_eq_lucasU_div_lucasU {α β : ℝ} (hαβ : α ≠ β) (s n : ℕ) :
    higherGenFib α β s n =
      LinearRecurrence.lucasU (α + β) (α * β) (s * n) /
        LinearRecurrence.lucasU (α + β) (α * β) s := by
  rw [← higherHoradam_zero_one, higherHoradam_eq_horadam_div_horadam 0 1 hαβ s n,
    LinearRecurrence.horadam_zero_one_eq_lucasU, LinearRecurrence.horadam_zero_one_eq_lucasU,
    neg_neg]

/-- When `α^s ≠ β^s`, `higherGenFib α β s` coincides with the Lucas sequence
`LinearRecurrence.lucasU (α^s + β^s) ((α β)^s)`. -/
theorem higherGenFib_eq_lucasU {α β : ℝ} {s : ℕ} (hαβs : α ^ s ≠ β ^ s) (n : ℕ) :
    higherGenFib α β s n = LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n := by
  have hWs : horadamCoeffA 0 1 β * α ^ s - horadamCoeffB 0 1 α * β ^ s ≠ 0 := by
    simpa [horadamCoeffA_def, horadamCoeffB_def] using sub_ne_zero.mpr hαβs
  rw [← higherHoradam_zero_one, higherHoradam_eq_horadam hWs n, higherHoradam_zero, zero_mul,
    zero_div, LinearRecurrence.horadam_zero_one_eq_lucasU, neg_neg]

@[simp, grind =]
theorem higherGenFib_zero (α β : ℝ) (s : ℕ) : higherGenFib α β s 0 = 0 := by
  simp [higherGenFib_def]

/-- Normalized initial value `U_1(s) = 1` when `α^s ≠ β^s`. -/
theorem higherGenFib_one {α β : ℝ} {s : ℕ} (hαβs : α ^ s ≠ β ^ s) :
    higherGenFib α β s 1 = 1 := by
  rw [higherGenFib_def, mul_one]
  exact div_self (sub_ne_zero.mpr hαβs)

/-- Value `U_2(s) = α^s + β^s` when `α^s ≠ β^s`. -/
theorem higherGenFib_two {α β : ℝ} {s : ℕ} (hαβs : α ^ s ≠ β ^ s) :
    higherGenFib α β s 2 = α ^ s + β ^ s := by
  rw [higherGenFib_eq_lucasU hαβs 2, LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_one,
    LinearRecurrence.lucasU_zero]
  ring

/-- Second-order linear recurrence `U_{n + 2}(s) = (α^s + β^s) U_{n + 1}(s) - (α β)^s U_n(s)` for
higher-order generalized Fibonacci numbers. -/
theorem higherGenFib_add_two (α β : ℝ) (s n : ℕ) :
    higherGenFib α β s (n + 2) =
      (α ^ s + β ^ s) * higherGenFib α β s (n + 1) -
        (α * β) ^ s * higherGenFib α β s n := by
  simpa only [higherHoradam_zero_one] using higherHoradam_add_two 0 1 α β s n

/-- At order parameter `s = 1`, `U_n(1) = (α^n - β^n) / (α - β)`. -/
theorem higherGenFib_step_one (α β : ℝ) (n : ℕ) :
    higherGenFib α β 1 n = (α ^ n - β ^ n) / (α - β) := by
  rw [higherGenFib_def, one_mul, pow_one, pow_one]

/-- The `n`-th higher-order Fibonacci number `F_n(s)`, obtained at the golden-ratio roots
`α + β = 1`, `α β = -1`. -/
noncomputable def higherFib (s n : ℕ) : ℝ :=
  higherGenFib (LinearRecurrence.horadamRootPlus 1 1) (LinearRecurrence.horadamRootMinus 1 1) s n

/-- Definitional formula for `higherFib`. -/
theorem higherFib_def (s n : ℕ) :
    higherFib s n =
      higherGenFib (LinearRecurrence.horadamRootPlus 1 1) (LinearRecurrence.horadamRootMinus 1 1)
        s n := rfl

/-- For `1 ≤ s`, the higher-order Fibonacci number `F_n(s)` equals the ratio `F_{s n} / F_s` of
ordinary Fibonacci numbers `Nat.fib` (with nonzero denominator `F_s > 0`). -/
theorem higherFib_eq_fib_div_fib {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    higherFib s n = (Nat.fib (s * n) : ℝ) / (Nat.fib s : ℝ) := by
  have hfib : (Nat.fib s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hs).ne'
  have hΔ : (0 : ℝ) < 1 ^ 2 + 4 * 1 := by norm_num
  have hne := LinearRecurrence.horadamRootPlus_ne_horadamRootMinus hΔ
  rw [eq_div_iff hfib, higherFib_def, higherGenFib_eq_lucasU_div_lucasU hne s n,
    LinearRecurrence.horadamRootPlus_add_horadamRootMinus,
    LinearRecurrence.horadamRootPlus_mul_horadamRootMinus hΔ.le,
    LinearRecurrence.lucasU_one_neg_one_eq_fib, LinearRecurrence.lucasU_one_neg_one_eq_fib,
    div_mul_cancel₀ _ hfib]

/-- Any pair of roots `α, β : ℝ` satisfying `α + β = 1` and `α * β = -1` produces the
higher-order Fibonacci sequence `higherFib s n`. -/
theorem higherGenFib_eq_higherFib_of_add_mul {α β : ℝ} (hadd : α + β = 1) (hmul : α * β = -1)
    (s n : ℕ) : higherGenFib α β s n = higherFib s n := by
  have hαβ : α ≠ β := fun h ↦ by nlinarith
  have hΔ : (0 : ℝ) < 1 ^ 2 + 4 * 1 := by norm_num
  have hne := LinearRecurrence.horadamRootPlus_ne_horadamRootMinus hΔ
  rw [higherGenFib_eq_lucasU_div_lucasU hαβ s n, higherFib_def,
    higherGenFib_eq_lucasU_div_lucasU hne s n, hadd, hmul,
    LinearRecurrence.horadamRootPlus_add_horadamRootMinus,
    LinearRecurrence.horadamRootPlus_mul_horadamRootMinus hΔ.le]

/-! #### Scalar Cassini, Catalan, d'Ocagne, summation, and basis identities -/

/-- Catalan identity for higher-order Horadam numbers (`m ≤ n`). -/
theorem higherHoradam_catalan (W₀ W₁ α β : ℝ) (s : ℕ) {m n : ℕ} (hm : m ≤ n) :
    higherHoradam W₀ W₁ α β s n ^ 2 -
        higherHoradam W₀ W₁ α β s (n - m) * higherHoradam W₀ W₁ α β s (n + m) =
      horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * (n - m)) *
        ((α ^ (s * m) - β ^ (s * m)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
  have h1 : s * (m + k) = s * k + s * m := by ring
  have h2 : s * (m + k + m) = s * k + s * m + s * m := by ring
  rw [hsub, higherHoradam_def, higherHoradam_def, higherHoradam_def, h1, h2, pow_add, pow_add,
    pow_add, pow_add, pow_add, pow_add, mul_pow]
  ring

/-- Cassini identity for higher-order Horadam numbers (`1 ≤ n`). -/
theorem higherHoradam_cassini (W₀ W₁ α β : ℝ) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    higherHoradam W₀ W₁ α β s n ^ 2 -
        higherHoradam W₀ W₁ α β s (n - 1) * higherHoradam W₀ W₁ α β s (n + 1) =
      horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * (n - 1)) *
        ((α ^ s - β ^ s) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) ^ 2 := by
  simpa only [mul_one] using higherHoradam_catalan W₀ W₁ α β s hn

/-- d'Ocagne identity for higher-order Horadam numbers (`m ≤ n`). -/
theorem higherHoradam_dOcagne (W₀ W₁ α β : ℝ) (s : ℕ) {m n : ℕ} (hm : m ≤ n) :
    higherHoradam W₀ W₁ α β s (m + 1) * higherHoradam W₀ W₁ α β s n -
        higherHoradam W₀ W₁ α β s m * higherHoradam W₀ W₁ α β s (n + 1) =
      horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * m) *
        (((α ^ s - β ^ s) * (α ^ (s * (n - m)) - β ^ (s * (n - m)))) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
  have hm1 : s * (m + 1) = s * m + s := by ring
  have hk : s * (m + k) = s * m + s * k := by ring
  have hk1 : s * (m + k + 1) = s * m + s * k + s := by ring
  rw [hsub, higherHoradam_def, higherHoradam_def, higherHoradam_def, higherHoradam_def, hm1, hk,
    hk1, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, mul_pow]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Catalan identity for higher-order generalized Fibonacci numbers (`m ≤ n`). -/
theorem higherGenFib_catalan (α β : ℝ) (s : ℕ) {m n : ℕ} (hm : m ≤ n) :
    higherGenFib α β s n ^ 2 - higherGenFib α β s (n - m) * higherGenFib α β s (n + m) =
      (α * β) ^ (s * (n - m)) * higherGenFib α β s m ^ 2 := by
  have h := higherHoradam_catalan 0 1 α β s hm
  simpa [higherHoradam_zero_one, higherGenFib_def, horadamCoeffA_def, horadamCoeffB_def] using h

/-- Cassini identity for higher-order generalized Fibonacci numbers (`1 ≤ n`, `α^s ≠ β^s`). -/
theorem higherGenFib_cassini {α β : ℝ} {s : ℕ} (hαβs : α ^ s ≠ β ^ s) {n : ℕ} (hn : 1 ≤ n) :
    higherGenFib α β s n ^ 2 - higherGenFib α β s (n - 1) * higherGenFib α β s (n + 1) =
      (α * β) ^ (s * (n - 1)) := by
  rw [higherGenFib_catalan α β s hn, higherGenFib_one hαβs, one_pow, mul_one]

/-- d'Ocagne identity for higher-order generalized Fibonacci numbers (`m ≤ n`, `α^s ≠ β^s`). -/
theorem higherGenFib_dOcagne {α β : ℝ} {s : ℕ} (hαβs : α ^ s ≠ β ^ s) {m n : ℕ} (hm : m ≤ n) :
    higherGenFib α β s (m + 1) * higherGenFib α β s n -
        higherGenFib α β s m * higherGenFib α β s (n + 1) =
      (α * β) ^ (s * m) * higherGenFib α β s (n - m) := by
  have h := higherHoradam_dOcagne 0 1 α β s hm
  simp only [higherHoradam_zero_one, horadamCoeffA_def, horadamCoeffB_def, zero_mul, sub_zero,
    one_mul] at h
  rw [h, higherGenFib_def, sq, ← div_mul_div_comm, div_self (sub_ne_zero.mpr hαβs), one_mul]

/-- Closed-form finite partial sum formula for higher-order Horadam numbers when
`(α β)^s - (α^s + β^s) + 1 ≠ 0`. -/
theorem sum_higherHoradam (W₀ W₁ α β : ℝ) (s n : ℕ)
    (hsum : (α * β) ^ s - (α ^ s + β ^ s) + 1 ≠ 0) :
    (∑ r ∈ Finset.range (n + 1), higherHoradam W₀ W₁ α β s r) =
      ((α * β) ^ s * higherHoradam W₀ W₁ α β s n - higherHoradam W₀ W₁ α β s (n + 1) +
        higherHoradam W₀ W₁ α β s 1 +
        (1 - (α ^ s + β ^ s)) * higherHoradam W₀ W₁ α β s 0) /
      ((α * β) ^ s - (α ^ s + β ^ s) + 1) := by
  rw [eq_div_iff hsum]
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, higherHoradam_add_two W₀ W₁ α β s n]; ring

/-- Expansion of `W_n(s)` as a linear combination of `U_{n + 1}(s)` and `U_n(s)` whenever
`A α^s - B β^s ≠ 0` and `α^s ≠ β^s`. -/
theorem higherHoradam_eq_higherGenFib_comb {W₀ W₁ α β : ℝ} {s : ℕ}
    (hWs : horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s ≠ 0)
    (hαβs : α ^ s ≠ β ^ s) (n : ℕ) :
    higherHoradam W₀ W₁ α β s n =
      higherHoradam W₀ W₁ α β s 0 * higherGenFib α β s (n + 1) +
        (1 - (α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 0) * higherGenFib α β s n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [higherGenFib_zero, higherGenFib_one hαβs]; ring
  | one =>
    rw [higherHoradam_one hWs, higherGenFib_one hαβs, higherGenFib_two hαβs]; ring
  | more n ih0 ih1 =>
    rw [higherHoradam_add_two, ih0, ih1, show n + 1 + 1 = n + 2 from rfl,
      higherGenFib_add_two α β s (n + 1), higherGenFib_add_two α β s n]
    ring

/-! ### Part 3: Higher-order Horadam 3-parameter generalized quaternions -/

/-- The `n`-th higher-order Horadam 3-parameter generalized quaternion
`QW_n(s) = W_n(s) 1 + W_{n + 1}(s) e₁ + W_{n + 2}(s) e₂ + W_{n + 3}(s) e₃`. -/
noncomputable def higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨higherHoradam W₀ W₁ α β s n, higherHoradam W₀ W₁ α β s (n + 1),
    higherHoradam W₀ W₁ α β s (n + 2), higherHoradam W₀ W₁ α β s (n + 3)⟩

/-- Definitional coordinate formula for `higherHoradamQuat`. -/
theorem higherHoradamQuat_def (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      ⟨higherHoradam W₀ W₁ α β s n, higherHoradam W₀ W₁ α β s (n + 1),
        higherHoradam W₀ W₁ α β s (n + 2), higherHoradam W₀ W₁ α β s (n + 3)⟩ := rfl

@[simp, grind =]
theorem re_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n).re = higherHoradam W₀ W₁ α β s n := rfl
@[simp, grind =]
theorem im₁_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n).im₁ = higherHoradam W₀ W₁ α β s (n + 1) := rfl
@[simp, grind =]
theorem im₂_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n).im₂ = higherHoradam W₀ W₁ α β s (n + 2) := rfl
@[simp, grind =]
theorem im₃_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n).im₃ = higherHoradam W₀ W₁ α β s (n + 3) := rfl

/-- Expansion of `higherHoradamQuat` in the `{1, e₁, e₂, e₃}` basis. -/
theorem higherHoradamQuat_eq_sum_e (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      (higherHoradam W₀ W₁ α β s n : ℍ₃[ℝ, l₁, l₂, l₃]) +
        higherHoradam W₀ W₁ α β s (n + 1) • ThreeParamQuaternion.e₁ +
        higherHoradam W₀ W₁ α β s (n + 2) • ThreeParamQuaternion.e₂ +
        higherHoradam W₀ W₁ α β s (n + 3) • ThreeParamQuaternion.e₃ :=
  ThreeParamQuaternion.eq_coe_add_smul _

/-- The `n`-th higher-order generalized Fibonacci 3-parameter generalized quaternion
`QU_n(s) = U_n(s) 1 + U_{n + 1}(s) e₁ + U_{n + 2}(s) e₂ + U_{n + 3}(s) e₃`. -/
noncomputable def higherGenFibQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨higherGenFib α β s n, higherGenFib α β s (n + 1),
    higherGenFib α β s (n + 2), higherGenFib α β s (n + 3)⟩

/-- Definitional coordinate formula for `higherGenFibQuat`. -/
theorem higherGenFibQuat_def (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherGenFibQuat α β l₁ l₂ l₃ s n =
      ⟨higherGenFib α β s n, higherGenFib α β s (n + 1),
        higherGenFib α β s (n + 2), higherGenFib α β s (n + 3)⟩ := rfl

@[simp, grind =]
theorem re_higherGenFibQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherGenFibQuat α β l₁ l₂ l₃ s n).re = higherGenFib α β s n := rfl
@[simp, grind =]
theorem im₁_higherGenFibQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherGenFibQuat α β l₁ l₂ l₃ s n).im₁ = higherGenFib α β s (n + 1) := rfl
@[simp, grind =]
theorem im₂_higherGenFibQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherGenFibQuat α β l₁ l₂ l₃ s n).im₂ = higherGenFib α β s (n + 2) := rfl
@[simp, grind =]
theorem im₃_higherGenFibQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherGenFibQuat α β l₁ l₂ l₃ s n).im₃ = higherGenFib α β s (n + 3) := rfl

/-- Expansion of `higherGenFibQuat` in the `{1, e₁, e₂, e₃}` basis. -/
theorem higherGenFibQuat_eq_sum_e (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherGenFibQuat α β l₁ l₂ l₃ s n =
      (higherGenFib α β s n : ℍ₃[ℝ, l₁, l₂, l₃]) +
        higherGenFib α β s (n + 1) • ThreeParamQuaternion.e₁ +
        higherGenFib α β s (n + 2) • ThreeParamQuaternion.e₂ +
        higherGenFib α β s (n + 3) • ThreeParamQuaternion.e₃ :=
  ThreeParamQuaternion.eq_coe_add_smul _

/-- Specializing `higherHoradamQuat` to `(W₀, W₁) = (0, 1)` yields `higherGenFibQuat`. -/
@[simp, grind =]
theorem higherHoradamQuat_zero_one (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat 0 1 α β l₁ l₂ l₃ s n = higherGenFibQuat α β l₁ l₂ l₃ s n := by
  ext <;> simp

/-- The `n`-th higher-order Fibonacci 3-parameter generalized quaternion
`QF_n(s) = F_n(s) 1 + F_{n + 1}(s) e₁ + F_{n + 2}(s) e₂ + F_{n + 3}(s) e₃`. -/
noncomputable def higherFibQuat (l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨higherFib s n, higherFib s (n + 1), higherFib s (n + 2), higherFib s (n + 3)⟩

/-- Definitional coordinate formula for `higherFibQuat`. -/
theorem higherFibQuat_def (l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherFibQuat l₁ l₂ l₃ s n =
      ⟨higherFib s n, higherFib s (n + 1), higherFib s (n + 2), higherFib s (n + 3)⟩ := rfl

@[simp, grind =]
theorem re_higherFibQuat (l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherFibQuat l₁ l₂ l₃ s n).re = higherFib s n := rfl
@[simp, grind =]
theorem im₁_higherFibQuat (l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherFibQuat l₁ l₂ l₃ s n).im₁ = higherFib s (n + 1) := rfl
@[simp, grind =]
theorem im₂_higherFibQuat (l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherFibQuat l₁ l₂ l₃ s n).im₂ = higherFib s (n + 2) := rfl
@[simp, grind =]
theorem im₃_higherFibQuat (l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherFibQuat l₁ l₂ l₃ s n).im₃ = higherFib s (n + 3) := rfl

/-- Any pair of roots `α, β : ℝ` satisfying `α + β = 1` and `α * β = -1` specializes
`higherGenFibQuat` to `higherFibQuat`. -/
theorem higherGenFibQuat_eq_higherFibQuat_of_add_mul {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    (hadd : α + β = 1) (hmul : α * β = -1) (s n : ℕ) :
    higherGenFibQuat α β l₁ l₂ l₃ s n = higherFibQuat l₁ l₂ l₃ s n := by
  ext <;> simp [higherGenFib_eq_higherFib_of_add_mul hadd hmul]

/-- Cubic norm-weight polynomial `1 + l₁ l₂ x + l₁ l₃ x² + l₂ l₃ x³` encoding the factors
`Φ_α(s)`, `Φ_{αβ}(s)`, and `Φ_β(s)` at `x = α^(2 s)`, `(α β)^s`, and `β^(2 s)`. -/
def phiNormFactor (l₁ l₂ l₃ x : ℝ) : ℝ :=
  1 + l₁ * l₂ * x + l₁ * l₃ * x ^ 2 + l₂ * l₃ * x ^ 3

/-- Definitional formula for `phiNormFactor`. -/
theorem phiNormFactor_def (l₁ l₂ l₃ x : ℝ) :
    phiNormFactor l₁ l₂ l₃ x = 1 + l₁ * l₂ * x + l₁ * l₃ * x ^ 2 + l₂ * l₃ * x ^ 3 := rfl

/-- Characteristic geometric quaternion `Θ_γ(s) = 1 + γ^s e₁ + γ^(2 s) e₂ + γ^(3 s) e₃` entering
the Binet formulas for higher-order Horadam 3-parameter generalized quaternions. -/
def thetaQuat (l₁ l₂ l₃ γ : ℝ) (s : ℕ) : ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨1, γ ^ s, γ ^ (2 * s), γ ^ (3 * s)⟩

/-- Definitional coordinate formula for `thetaQuat`. -/
theorem thetaQuat_def (l₁ l₂ l₃ γ : ℝ) (s : ℕ) :
    thetaQuat l₁ l₂ l₃ γ s = ⟨1, γ ^ s, γ ^ (2 * s), γ ^ (3 * s)⟩ := rfl

@[simp, grind =]
theorem re_thetaQuat (l₁ l₂ l₃ γ : ℝ) (s : ℕ) : (thetaQuat l₁ l₂ l₃ γ s).re = 1 := rfl
@[simp, grind =]
theorem im₁_thetaQuat (l₁ l₂ l₃ γ : ℝ) (s : ℕ) : (thetaQuat l₁ l₂ l₃ γ s).im₁ = γ ^ s := rfl
@[simp, grind =]
theorem im₂_thetaQuat (l₁ l₂ l₃ γ : ℝ) (s : ℕ) :
    (thetaQuat l₁ l₂ l₃ γ s).im₂ = γ ^ (2 * s) := rfl
@[simp, grind =]
theorem im₃_thetaQuat (l₁ l₂ l₃ γ : ℝ) (s : ℕ) :
    (thetaQuat l₁ l₂ l₃ γ s).im₃ = γ ^ (3 * s) := rfl

/-- Expansion of `thetaQuat` in the `{1, e₁, e₂, e₃}` basis. -/
theorem thetaQuat_eq_one_add_smul_e (l₁ l₂ l₃ γ : ℝ) (s : ℕ) :
    thetaQuat l₁ l₂ l₃ γ s =
      1 + γ ^ s • ThreeParamQuaternion.e₁ + γ ^ (2 * s) • ThreeParamQuaternion.e₂ +
        γ ^ (3 * s) • ThreeParamQuaternion.e₃ := by
  ext <;> simp

/-! #### Main Section 2 theorems: recurrence, quadratic norm, and Binet formulas -/

/-- Second-order linear recurrence
`QW_{n + 2}(s) = (α^s + β^s) • QW_{n + 1}(s) - (α β)^s • QW_n(s)` for higher-order Horadam
3-parameter generalized quaternions. -/
theorem higherHoradamQuat_add_two (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 2) =
      (α ^ s + β ^ s) • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) -
        (α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n := by
  ext
  · simp [higherHoradam_add_two W₀ W₁ α β s n]
  · simp [show n + 2 + 1 = n + 1 + 2 by omega, higherHoradam_add_two W₀ W₁ α β s (n + 1)]
  · simp [show n + 1 + 2 = n + 2 + 1 by omega, higherHoradam_add_two W₀ W₁ α β s (n + 2)]
  · simp [show n + 2 + 3 = n + 3 + 2 by omega, show n + 1 + 3 = n + 3 + 1 by omega,
      higherHoradam_add_two W₀ W₁ α β s (n + 3)]

/-- Closed-form quadratic norm `ThreeParamQuaternion.normForm` of the higher-order Horadam
3-parameter generalized quaternion `QW_n(s)`. -/
theorem normForm_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    ThreeParamQuaternion.normForm l₁ l₂ l₃ (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) =
      (horadamCoeffA W₀ W₁ β ^ 2 * α ^ (2 * s * n) * phiNormFactor l₁ l₂ l₃ (α ^ (2 * s)) -
          2 * horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * n) *
            phiNormFactor l₁ l₂ l₃ ((α * β) ^ s) +
          horadamCoeffB W₀ W₁ α ^ 2 * β ^ (2 * s * n) *
            phiNormFactor l₁ l₂ l₃ (β ^ (2 * s))) /
        (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2 := by
  simp only [ThreeParamQuaternion.normForm_apply, re_higherHoradamQuat, im₁_higherHoradamQuat,
    im₂_higherHoradamQuat, im₃_higherHoradamQuat, higherHoradam_def, phiNormFactor_def]
  have h1 : s * (n + 1) = s * n + s := by ring
  have h2 : s * (n + 2) = s * n + 2 * s := by ring
  have h3 : s * (n + 3) = s * n + 3 * s := by ring
  have h2n : 2 * s * n = s * n * 2 := by ring
  have h3s : 3 * s = 2 * s + s := by ring
  rw [h1, h2, h3, h2n, h3s, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add,
    pow_mul α (s * n) 2, pow_mul β (s * n) 2, mul_pow α β (s * n), mul_pow α β s]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Product `QW_n(s) * star (QW_n(s))` of a higher-order Horadam 3-parameter generalized quaternion
with its conjugate in closed scalar-coerced form. -/
theorem higherHoradamQuat_mul_star (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n *
        star (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) =
      (((horadamCoeffA W₀ W₁ β ^ 2 * α ^ (2 * s * n) * phiNormFactor l₁ l₂ l₃ (α ^ (2 * s)) -
            2 * horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * n) *
              phiNormFactor l₁ l₂ l₃ ((α * β) ^ s) +
            horadamCoeffB W₀ W₁ α ^ 2 * β ^ (2 * s * n) *
              phiNormFactor l₁ l₂ l₃ (β ^ (2 * s))) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2 : ℝ) :
        ℍ₃[ℝ, l₁, l₂, l₃]) := by
  rw [ThreeParamQuaternion.mul_star_self, normForm_higherHoradamQuat]

/-- Binet formula for higher-order Horadam 3-parameter generalized quaternions:
`QW_n(s) = (1 / (A α^s - B β^s)) • ((A α^(s n)) • Θ_α(s) - (B β^(s n)) • Θ_β(s))`. -/
theorem higherHoradamQuat_eq_binet (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      (1 / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        ((horadamCoeffA W₀ W₁ β * α ^ (s * n)) • thetaQuat l₁ l₂ l₃ α s -
          (horadamCoeffB W₀ W₁ α * β ^ (s * n)) • thetaQuat l₁ l₂ l₃ β s) := by
  have h1 : s * (n + 1) = s * n + s := by ring
  have h2 : s * (n + 2) = s * n + 2 * s := by ring
  have h3 : s * (n + 3) = s * n + 3 * s := by ring
  ext
  · simp only [re_higherHoradamQuat, ThreeParamQuaternion.re_smul, ThreeParamQuaternion.re_sub,
      re_thetaQuat, smul_eq_mul, higherHoradam_def]; ring
  · simp only [im₁_higherHoradamQuat, ThreeParamQuaternion.im₁_smul, ThreeParamQuaternion.im₁_sub,
      im₁_thetaQuat, smul_eq_mul, higherHoradam_def, h1, pow_add]; ring
  · simp only [im₂_higherHoradamQuat, ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₂_sub,
      im₂_thetaQuat, smul_eq_mul, higherHoradam_def, h2, pow_add]; ring
  · simp only [im₃_higherHoradamQuat, ThreeParamQuaternion.im₃_smul, ThreeParamQuaternion.im₃_sub,
      im₃_thetaQuat, smul_eq_mul, higherHoradam_def, h3, pow_add]; ring

/-- Binet formula for higher-order generalized Fibonacci 3-parameter generalized quaternions:
`QU_n(s) = (1 / (α^s - β^s)) • (α^(s n) • Θ_α(s) - β^(s n) • Θ_β(s))`. -/
theorem higherGenFibQuat_eq_binet (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherGenFibQuat α β l₁ l₂ l₃ s n =
      (1 / (α ^ s - β ^ s)) •
        (α ^ (s * n) • thetaQuat l₁ l₂ l₃ α s - β ^ (s * n) • thetaQuat l₁ l₂ l₃ β s) := by
  simpa [horadamCoeffA_def, horadamCoeffB_def] using
    higherHoradamQuat_eq_binet 0 1 α β l₁ l₂ l₃ s n

/-! ### Non-vacuity and benchmark witnesses -/

/-- Non-commutativity witness for `ℍ₃[ℝ, 2, 3, 5]`: `e₁ * e₂ ≠ e₂ * e₁`. -/
example :
    (ThreeParamQuaternion.e₁ : ℍ₃[ℝ, 2, 3, 5]) * ThreeParamQuaternion.e₂ ≠
      ThreeParamQuaternion.e₂ * ThreeParamQuaternion.e₁ := by
  intro h
  have him₃ := congrArg ThreeParamQuaternion.im₃ h
  norm_num at him₃

/-- Concrete evaluation witness: for `s = 2`, `n = 3`, `F_3(2) = F_6 / F_2 = 8 / 1 = 8`. -/
example : higherFib 2 3 = 8 := by
  rw [higherFib_eq_fib_div_fib (by omega) 3]
  have h6 : Nat.fib (2 * 3) = 8 := by decide
  have h2 : Nat.fib 2 = 1 := by decide
  rw [h6, h2]
  norm_num

/-- Division-free nondegeneracy witness for `W_1(s) = 1` and the `U`-basis expansion: at
`(W₀, W₁, α, β, s) = (1, 0, 2, 1, 1)`, `s ≥ 1`, `α ≠ 0`, `β ≠ 0`, `α ≠ β`, and `α^s ≠ β^s` all
hold, yet `A α^s - B β^s = 0`, so for every scalar `invDenW : ℝ` replacing `(A α^s - B β^s)⁻¹`,
the sequence `w k := invDenW * (A α^(s k) - B β^(s k))` has `w 1 = 0 ≠ 1` while
`w 0 * U_2(1) + (1 - (α^1 + β^1) * w 0) * U_1(1) = 1`. -/
theorem degenerate_ws_higherHoradam_counterexample :
    1 ≤ (1 : ℕ) ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 1 ∧ (2 : ℝ) ^ 1 ≠ (1 : ℝ) ^ 1 ∧
      horadamCoeffA 1 0 1 * (2 : ℝ) ^ 1 - horadamCoeffB 1 0 2 * (1 : ℝ) ^ 1 = 0 ∧
      ∀ invDenW : ℝ,
        let w : ℕ → ℝ := fun k ↦
          invDenW * (horadamCoeffA 1 0 1 * (2 : ℝ) ^ (1 * k) -
            horadamCoeffB 1 0 2 * (1 : ℝ) ^ (1 * k))
        w 1 ≠ 1 ∧
          w 1 ≠ w 0 * higherGenFib 2 1 1 2 +
            (1 - ((2 : ℝ) ^ 1 + (1 : ℝ) ^ 1) * w 0) * higherGenFib 2 1 1 1 := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_, fun invDenW ↦ ?_⟩
  · simp [horadamCoeffA_def, horadamCoeffB_def]
  · dsimp only
    rw [higherGenFib_def, higherGenFib_def, horadamCoeffA_def, horadamCoeffB_def]
    constructor
    · norm_num
    · linarith

end Papers.arxiv_2510_15931
