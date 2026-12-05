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

public import Papers.arxiv_2510_15931.Basic

/-!
# Quaternionic Identities, Summations, and Mixed Relations for Higher-Order Horadam Sequences

This module formalizes Sections 3 and 4 of Gamaliel Morales (`arXiv:2510.15931v1`) over the
canonical 3-parameter generalized quaternion algebra `ℍ₃[ℝ, l₁, l₂, l₃]`
(`PaperLib.Algebra.ThreeParamQuaternion.Basic`), proving multiplication formulas, commutator
identities, Catalan, Cassini, and d'Ocagne identities, finite summation formulas, and mixed
Horadam--generalized-Fibonacci identities for higher-order Horadam 3-parameter generalized
quaternions under standard Lean axioms.

In Section 4, we also isolate two boundary conditions omitted in the source paper: (1) the
summation formula requires the denominator `(α * β) ^ s - (α ^ s + β ^ s) + 1` to be nonzero
(failing for Mersenne parameters `α = 2, β = 1, s = 1`), and (2) the mixed identity and its
commutator require `α ^ s ≠ β ^ s` when formulated with `higherGenFibQuat` (failing for even order
`s = 2` with `α = 1, β = -1`). We provide division-free counterexamples for both, prove closed
forms for the resonant summations `β ^ s = 1, α ^ s ≠ 1` and `α ^ s = 1, β ^ s ≠ 1`, and prove
that replacing `higherGenFibQuat` by `higherLucasQuat` (built from `LinearRecurrence.lucasU`) makes
the mixed identities hold unconditionally.

## Main declarations

* `Papers.arxiv_2510_15931.thetaSkewQuat`, `Papers.arxiv_2510_15931.thetaCommutator`,
  `Papers.arxiv_2510_15931.thetaQuat_mul_thetaQuat`,
  `Papers.arxiv_2510_15931.thetaQuat_mul_thetaQuat_swap`,
  `Papers.arxiv_2510_15931.thetaCommutator_eq`: product and commutator formulas for `thetaQuat`.
* `Papers.arxiv_2510_15931.higherHoradamQuat_catalan`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_cassini`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_dOcagne`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_comm_succ`: Catalan, Cassini, d'Ocagne, and
  adjacent commutator identities for `higherHoradamQuat`, together with their `higherGenFibQuat`
  specializations.
* `Papers.arxiv_2510_15931.horadamSumSigma`, `Papers.arxiv_2510_15931.allOnesQuat`,
  `Papers.arxiv_2510_15931.horadamSumPhi`, `Papers.arxiv_2510_15931.sum_higherHoradamQuat`,
  `Papers.arxiv_2510_15931.sum_higherHoradamQuat_of_beta_pow_eq_one`,
  `Papers.arxiv_2510_15931.sum_higherHoradamQuat_of_alpha_pow_eq_one`,
  `Papers.arxiv_2510_15931.mersenne_sum_higherHoradamQuat_counterexample`: finite summation
  formulas, resonant cases, and Mersenne counterexample.
* `Papers.arxiv_2510_15931.higherHoradamQuat_mul_higherGenFibQuat_sub`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_mul_higherGenFibQuat_comm_sub`,
  `Papers.arxiv_2510_15931.even_order_higherGenFibQuat_comm_counterexample`: mixed `QW`--`QU`
  identities and even-order counterexample.
* `Papers.arxiv_2510_15931.higherLucasQuat`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_mul_higherLucasQuat_sub`,
  `Papers.arxiv_2510_15931.higherHoradamQuat_mul_higherLucasQuat_comm_sub`: unconditional mixed
  identities via `LinearRecurrence.lucasU`.

## Source correspondence

* `HIGHER_HORADAM.tex` (`arXiv:2510.15931v1`, Sections 3--4):
  * Unnumbered product formulas (lines 239--255): `thetaQuat_mul_thetaQuat`,
    `thetaQuat_mul_thetaQuat_swap`, `thetaSkewQuat`.
  * Equation `\label{c}`: `thetaCommutator`, `thetaCommutator_eq`, `thetaCommutator_eq_sum_e`.
  * Theorem 3.1: `higherHoradamQuat_catalan` (and `higherGenFibQuat_catalan`).
  * Corollary 3.2 (unlabelled): `higherHoradamQuat_cassini` (and `higherGenFibQuat_cassini`).
  * Theorem 3.3: `higherHoradamQuat_dOcagne` (and `higherGenFibQuat_dOcagne`).
  * Corollary 3.4 (unlabelled): `higherHoradamQuat_comm_succ` (and `higherGenFibQuat_comm_succ`).
  * Theorem 4.1: `horadamSumSigma`, `allOnesQuat`, `horadamSumPhi`,
    `sum_higherHoradamQuat` (with explicit `(α * β) ^ s - (α ^ s + β ^ s) + 1 ≠ 0` guard),
    `sum_higherHoradamQuat_of_beta_pow_eq_one`, and `sum_higherHoradamQuat_of_alpha_pow_eq_one`.
  * Theorem 4.2: `higherHoradamQuat_mul_higherGenFibQuat_sub` (with explicit
    `α ^ s ≠ β ^ s` guard) and unconditional repair `higherHoradamQuat_mul_higherLucasQuat_sub`.
  * Corollary 4.3 (unlabelled): `higherHoradamQuat_mul_higherGenFibQuat_comm_sub` (with explicit
    `α ^ s ≠ β ^ s` guard) and unconditional repair
    `higherHoradamQuat_mul_higherLucasQuat_comm_sub`.

## Formalization Notes

* Theorem 4.1 omits the condition `(α * β) ^ s - (α ^ s + β ^ s) + 1 ≠ 0`
  (equivalently `α ^ s ≠ 1 ∧ β ^ s ≠ 1`). For the Mersenne parameters `α = 2, β = 1, s = 1,
  W₀ = 0, W₁ = 1, l₁ = l₂ = l₃ = 1`, every standing assumption holds yet the denominator vanishes
  and the inner bracket is `0` (`mersenne_sum_higherHoradamQuat_counterexample`). The resonant cases
  `β ^ s = 1, α ^ s ≠ 1` and `α ^ s = 1, β ^ s ≠ 1` are treated in
  `sum_higherHoradamQuat_of_beta_pow_eq_one` and `sum_higherHoradamQuat_of_alpha_pow_eq_one`.
* Theorem 4.2 and Corollary 4.3 omit the condition `α ^ s ≠ β ^ s`. Even under
  `α ≠ β` and `A α ^ s - B β ^ s ≠ 0`, setting `s = 2, α = 1, β = -1, W₀ = 1, W₁ = 2` makes
  `α ^ s = β ^ s`, leaving `U_n(s)` indeterminate and falsifying the commutator formula for any
  scalar multiple of `α ^ (s * k) - β ^ (s * k)`
  (`even_order_higherGenFibQuat_comm_counterexample`). Replacing `higherGenFibQuat` by
  `higherLucasQuat` resolves the singularity unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2510_15931

open PaperLib
open scoped PaperLib.ThreeParamQuaternion

/-! ### Part 1: Products and commutator of Binet quaternions -/

/-- Pure imaginary skew quaternion
`l₃ * (α * β)^s e₁ - l₂ * (α^s + β^s) e₂ + l₁ e₃` appearing in products and commutators of
`thetaQuat l₁ l₂ l₃ α s` and `thetaQuat l₁ l₂ l₃ β s`. -/
def thetaSkewQuat (l₁ l₂ l₃ α β : ℝ) (s : ℕ) : ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨0, l₃ * (α * β) ^ s, -(l₂ * (α ^ s + β ^ s)), l₁⟩

/-- Definitional coordinate formula for `thetaSkewQuat`. -/
theorem thetaSkewQuat_def (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaSkewQuat l₁ l₂ l₃ α β s = ⟨0, l₃ * (α * β) ^ s, -(l₂ * (α ^ s + β ^ s)), l₁⟩ := rfl

@[simp, grind =]
theorem re_thetaSkewQuat (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaSkewQuat l₁ l₂ l₃ α β s).re = 0 := rfl

@[simp, grind =]
theorem im₁_thetaSkewQuat (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaSkewQuat l₁ l₂ l₃ α β s).im₁ = l₃ * (α * β) ^ s := rfl

@[simp, grind =]
theorem im₂_thetaSkewQuat (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaSkewQuat l₁ l₂ l₃ α β s).im₂ = -(l₂ * (α ^ s + β ^ s)) := rfl

@[simp, grind =]
theorem im₃_thetaSkewQuat (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaSkewQuat l₁ l₂ l₃ α β s).im₃ = l₁ := rfl

/-- Basis expansion of `thetaSkewQuat` in `{e₁, e₂, e₃}`. -/
theorem thetaSkewQuat_eq_sum_e (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaSkewQuat l₁ l₂ l₃ α β s =
      (l₃ * (α * β) ^ s) • ThreeParamQuaternion.e₁ -
        (l₂ * (α ^ s + β ^ s)) • ThreeParamQuaternion.e₂ +
        l₁ • ThreeParamQuaternion.e₃ := by
  ext <;> simp

/-- Symmetry of `thetaSkewQuat` under swapping `α` and `β`. -/
theorem thetaSkewQuat_swap (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaSkewQuat l₁ l₂ l₃ β α s = thetaSkewQuat l₁ l₂ l₃ α β s := by
  ext <;> simp [mul_comm, add_comm]

/-- Product formula for `thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s` separated into symmetric
and skew-symmetric parts. -/
theorem thetaQuat_mul_thetaQuat (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s =
      ((1 - l₁ * l₂ * (α * β) ^ s - l₁ * l₃ * (α * β) ^ (2 * s) -
          l₂ * l₃ * (α * β) ^ (3 * s) : ℝ) : ℍ₃[ℝ, l₁, l₂, l₃]) +
        (α ^ s + β ^ s) • ThreeParamQuaternion.e₁ +
        (α ^ (2 * s) + β ^ (2 * s)) • ThreeParamQuaternion.e₂ +
        (α ^ (3 * s) + β ^ (3 * s)) • ThreeParamQuaternion.e₃ -
        ((α * β) ^ s * (α ^ s - β ^ s)) • thetaSkewQuat l₁ l₂ l₃ α β s := by
  have h2 : 2 * s = s + s := by omega
  have h3 : 3 * s = s + s + s := by omega
  ext
  · simp only [ThreeParamQuaternion.re_mul, re_thetaQuat, im₁_thetaQuat, im₂_thetaQuat,
      im₃_thetaQuat, ThreeParamQuaternion.re_sub, ThreeParamQuaternion.re_add,
      ThreeParamQuaternion.re_coe, ThreeParamQuaternion.re_smul, ThreeParamQuaternion.re_e₁,
      ThreeParamQuaternion.re_e₂, ThreeParamQuaternion.re_e₃, re_thetaSkewQuat, smul_eq_mul,
      mul_zero, add_zero, sub_zero, h2, h3, pow_add, mul_pow]
    ring
  · simp only [ThreeParamQuaternion.im₁_mul, re_thetaQuat, im₁_thetaQuat, im₂_thetaQuat,
      im₃_thetaQuat, ThreeParamQuaternion.im₁_sub, ThreeParamQuaternion.im₁_add,
      ThreeParamQuaternion.im₁_coe, ThreeParamQuaternion.im₁_smul, ThreeParamQuaternion.im₁_e₁,
      ThreeParamQuaternion.im₁_e₂, ThreeParamQuaternion.im₁_e₃, im₁_thetaSkewQuat, smul_eq_mul,
      mul_zero, add_zero, zero_add, mul_one, h2, h3, pow_add, mul_pow]
    ring
  · simp only [ThreeParamQuaternion.im₂_mul, re_thetaQuat, im₁_thetaQuat, im₂_thetaQuat,
      im₃_thetaQuat, ThreeParamQuaternion.im₂_sub, ThreeParamQuaternion.im₂_add,
      ThreeParamQuaternion.im₂_coe, ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₂_e₁,
      ThreeParamQuaternion.im₂_e₂, ThreeParamQuaternion.im₂_e₃, im₂_thetaSkewQuat, smul_eq_mul,
      mul_zero, add_zero, zero_add, mul_one, h2, h3, pow_add, mul_pow]
    ring
  · simp only [ThreeParamQuaternion.im₃_mul, re_thetaQuat, im₁_thetaQuat, im₂_thetaQuat,
      im₃_thetaQuat, ThreeParamQuaternion.im₃_sub, ThreeParamQuaternion.im₃_add,
      ThreeParamQuaternion.im₃_coe, ThreeParamQuaternion.im₃_smul, ThreeParamQuaternion.im₃_e₁,
      ThreeParamQuaternion.im₃_e₂, ThreeParamQuaternion.im₃_e₃, im₃_thetaSkewQuat, smul_eq_mul,
      mul_zero, add_zero, zero_add, mul_one, h2, h3, pow_add, mul_pow]
    ring

/-- Swapped product formula for `thetaQuat l₁ l₂ l₃ β s * thetaQuat l₁ l₂ l₃ α s`. -/
theorem thetaQuat_mul_thetaQuat_swap (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaQuat l₁ l₂ l₃ β s * thetaQuat l₁ l₂ l₃ α s =
      ((1 - l₁ * l₂ * (α * β) ^ s - l₁ * l₃ * (α * β) ^ (2 * s) -
          l₂ * l₃ * (α * β) ^ (3 * s) : ℝ) : ℍ₃[ℝ, l₁, l₂, l₃]) +
        (α ^ s + β ^ s) • ThreeParamQuaternion.e₁ +
        (α ^ (2 * s) + β ^ (2 * s)) • ThreeParamQuaternion.e₂ +
        (α ^ (3 * s) + β ^ (3 * s)) • ThreeParamQuaternion.e₃ +
        ((α * β) ^ s * (α ^ s - β ^ s)) • thetaSkewQuat l₁ l₂ l₃ α β s := by
  rw [thetaQuat_mul_thetaQuat l₁ l₂ l₃ β α s, thetaSkewQuat_swap]
  have hmul : β * α = α * β := mul_comm β α
  have hadd1 : β ^ s + α ^ s = α ^ s + β ^ s := add_comm _ _
  have hadd2 : β ^ (2 * s) + α ^ (2 * s) = α ^ (2 * s) + β ^ (2 * s) := add_comm _ _
  have hadd3 : β ^ (3 * s) + α ^ (3 * s) = α ^ (3 * s) + β ^ (3 * s) := add_comm _ _
  have hneg : -((α * β) ^ s * (β ^ s - α ^ s)) = (α * β) ^ s * (α ^ s - β ^ s) := by ring
  rw [hmul, hadd1, hadd2, hadd3, sub_eq_add_neg, ← neg_smul, hneg]

/-- The quaternionic commutator `[Θ_β(s), Θ_α(s)] = Θ_β(s) * Θ_α(s) - Θ_α(s) * Θ_β(s)`. -/
def thetaCommutator (l₁ l₂ l₃ α β : ℝ) (s : ℕ) : ℍ₃[ℝ, l₁, l₂, l₃] :=
  thetaQuat l₁ l₂ l₃ β s * thetaQuat l₁ l₂ l₃ α s -
    thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s

/-- Definitional formula for `thetaCommutator`. -/
theorem thetaCommutator_def (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaCommutator l₁ l₂ l₃ α β s =
      thetaQuat l₁ l₂ l₃ β s * thetaQuat l₁ l₂ l₃ α s -
        thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s := rfl

/-- Closed form `[Θ_β(s), Θ_α(s)] = (2 * (α * β)^s * (α^s - β^s)) • thetaSkewQuat l₁ l₂ l₃ α β s`.
-/
theorem thetaCommutator_eq (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaCommutator l₁ l₂ l₃ α β s =
      (2 * (α * β) ^ s * (α ^ s - β ^ s)) • thetaSkewQuat l₁ l₂ l₃ α β s := by
  rw [thetaCommutator_def, thetaQuat_mul_thetaQuat_swap, thetaQuat_mul_thetaQuat]
  ext <;> simp <;> ring

/-- Expanded `{e₁, e₂, e₃}` basis form of `thetaCommutator`. -/
theorem thetaCommutator_eq_sum_e (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    thetaCommutator l₁ l₂ l₃ α β s =
      (2 * (α * β) ^ s * (α ^ s - β ^ s)) •
        ((l₃ * (α * β) ^ s) • ThreeParamQuaternion.e₁ -
          (l₂ * (α ^ s + β ^ s)) • ThreeParamQuaternion.e₂ +
          l₁ • ThreeParamQuaternion.e₃) := by
  rw [thetaCommutator_eq, thetaSkewQuat_eq_sum_e]

@[simp, grind =]
theorem re_thetaCommutator (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaCommutator l₁ l₂ l₃ α β s).re = 0 := by
  simp [thetaCommutator_eq]

@[simp, grind =]
theorem im₁_thetaCommutator (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaCommutator l₁ l₂ l₃ α β s).im₁ =
      2 * (α * β) ^ s * (α ^ s - β ^ s) * (l₃ * (α * β) ^ s) := by
  simp [thetaCommutator_eq]

@[simp, grind =]
theorem im₂_thetaCommutator (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaCommutator l₁ l₂ l₃ α β s).im₂ =
      -(2 * (α * β) ^ s * (α ^ s - β ^ s) * (l₂ * (α ^ s + β ^ s))) := by
  simp [thetaCommutator_eq]

@[simp, grind =]
theorem im₃_thetaCommutator (l₁ l₂ l₃ α β : ℝ) (s : ℕ) :
    (thetaCommutator l₁ l₂ l₃ α β s).im₃ = 2 * (α * β) ^ s * (α ^ s - β ^ s) * l₁ := by
  simp [thetaCommutator_eq]

/-! ### Part 2: Catalan, Cassini, d'Ocagne, and adjacent commutator identities -/

private lemma binet_prod_sub_prod {Q : Type*} [Ring Q] [Algebra ℝ Q] (x y : Q)
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c u v : ℝ}
    (haa : a₁ * a₂ = a₃ * a₄) (hbb : b₁ * b₂ = b₃ * b₄)
    (hab : a₃ * b₄ - a₁ * b₂ = -(c * v)) (hba : a₄ * b₃ - a₂ * b₁ = c * u) :
    (a₁ • x - b₁ • y) * (a₂ • x - b₂ • y) - (a₃ • x - b₃ • y) * (a₄ • x - b₄ • y) =
      c • ((u - v) • (x * y) + u • (y * x - x * y)) := by
  have hexp (p₁ q₁ p₂ q₂ : ℝ) :
      (p₁ • x - q₁ • y) * (p₂ • x - q₂ • y) =
        (p₁ * p₂) • (x * x) - (p₁ * q₂) • (x * y) -
          (q₁ * p₂) • (y * x) + (q₁ * q₂) • (y * y) := by
    simp only [sub_mul, mul_sub, smul_mul_smul_comm]
    abel
  rw [hexp a₁ b₁ a₂ b₂, hexp a₃ b₃ a₄ b₄, haa, hbb]
  have hxy : -((a₁ * b₂) • (x * y)) + (a₃ * b₄) • (x * y) = -((c * v) • (x * y)) := by
    rw [← neg_smul, ← add_smul, add_comm (-(a₁ * b₂)) (a₃ * b₄), ← sub_eq_add_neg, hab, neg_smul]
  have hyx : -((b₁ * a₂) • (y * x)) + (b₃ * a₄) • (y * x) = (c * u) • (y * x) := by
    rw [← neg_smul, ← add_smul, mul_comm b₁ a₂, mul_comm b₃ a₄, add_comm (-(a₂ * b₁)) (a₄ * b₃),
      ← sub_eq_add_neg, hba]
  have hmid :
      (a₃ * a₄) • (x * x) - (a₁ * b₂) • (x * y) - (b₁ * a₂) • (y * x) + (b₃ * b₄) • (y * y) -
          ((a₃ * a₄) • (x * x) - (a₃ * b₄) • (x * y) - (b₃ * a₄) • (y * x) + (b₃ * b₄) • (y * y)) =
        (-((a₁ * b₂) • (x * y)) + (a₃ * b₄) • (x * y)) +
          (-((b₁ * a₂) • (y * x)) + (b₃ * a₄) • (y * x)) := by
    abel
  rw [hmid, hxy, hyx]
  simp only [smul_add, smul_sub, smul_smul, sub_smul]
  abel

private lemma inv_smul_prod_sub_inv_smul_prod {Q : Type*} [Ring Q] [Algebra ℝ Q]
    (d₁ d₂ : ℝ) (p₁ q₁ p₂ q₂ : Q) :
    ((1 / d₁) • p₁) * ((1 / d₂) • q₁) - ((1 / d₂) • p₂) * ((1 / d₁) • q₂) =
      (1 / (d₁ * d₂)) • (p₁ * q₁ - p₂ * q₂) := by
  simp only [smul_mul_smul_comm, smul_sub]
  rw [one_div_mul_one_div d₁ d₂, one_div_mul_one_div d₂ d₁, mul_comm d₂ d₁]

/-- **Catalan identity for higher-order Horadam 3-parameter generalized quaternions** (`m ≤ n`).
-/
theorem higherHoradamQuat_catalan (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n ^ 2 -
        higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n - m) *
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + m) =
      ((horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * (n - m)) *
          (α ^ (s * m) - β ^ (s * m))) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2) •
        ((α ^ (s * m) - β ^ (s * m)) •
            (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          α ^ (s * m) • thetaCommutator l₁ l₂ l₃ α β s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
  have h1 : s * (m + k) = s * k + s * m := by ring
  have h2 : s * (m + k + m) = s * k + s * m + s * m := by ring
  set d := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set A := horadamCoeffA W₀ W₁ β
  set B := horadamCoeffB W₀ W₁ α
  rw [hsub, sq, higherHoradamQuat_eq_binet, higherHoradamQuat_eq_binet, higherHoradamQuat_eq_binet,
    inv_smul_prod_sub_inv_smul_prod d d]
  have hnum := binet_prod_sub_prod (thetaQuat l₁ l₂ l₃ α s) (thetaQuat l₁ l₂ l₃ β s)
    (a₁ := A * α ^ (s * (m + k))) (b₁ := B * β ^ (s * (m + k)))
    (a₂ := A * α ^ (s * (m + k))) (b₂ := B * β ^ (s * (m + k)))
    (a₃ := A * α ^ (s * k)) (b₃ := B * β ^ (s * k))
    (a₄ := A * α ^ (s * (m + k + m))) (b₄ := B * β ^ (s * (m + k + m)))
    (c := A * B * (α * β) ^ (s * k) * (α ^ (s * m) - β ^ (s * m)))
    (u := α ^ (s * m)) (v := β ^ (s * m))
    (by simp only [h1, h2, pow_add]; ring)
    (by simp only [h1, h2, pow_add]; ring)
    (by simp only [h1, h2, pow_add, mul_pow]; ring)
    (by simp only [h1, h2, pow_add, mul_pow]; ring)
  rw [hnum, ← thetaCommutator_def, smul_smul]
  congr 1
  rw [← sq]
  ring

/-- **Cassini identity for higher-order Horadam 3-parameter generalized quaternions** (`1 ≤ n`). -/
theorem higherHoradamQuat_cassini (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n ^ 2 -
        higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n - 1) *
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) =
      ((horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * (n - 1)) *
          (α ^ s - β ^ s)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2) •
        ((α ^ s - β ^ s) • (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          α ^ s • thetaCommutator l₁ l₂ l₃ α β s) := by
  simpa only [mul_one] using higherHoradamQuat_catalan W₀ W₁ α β l₁ l₂ l₃ s hn

/-- **d'Ocagne identity for higher-order Horadam 3-parameter generalized quaternions** (`m ≤ n`).
-/
theorem higherHoradamQuat_dOcagne (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (m + 1) *
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n -
        higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s m *
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) =
      ((horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * m) *
          (α ^ s - β ^ s)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2) •
        ((α ^ (s * (n - m)) - β ^ (s * (n - m))) •
            (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          α ^ (s * (n - m)) • thetaCommutator l₁ l₂ l₃ α β s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
  have hm1 : s * (m + 1) = s * m + s := by ring
  have hk : s * (m + k) = s * m + s * k := by ring
  have hk1 : s * (m + k + 1) = s * m + s * k + s := by ring
  set d := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set A := horadamCoeffA W₀ W₁ β
  set B := horadamCoeffB W₀ W₁ α
  rw [hsub, higherHoradamQuat_eq_binet, higherHoradamQuat_eq_binet, higherHoradamQuat_eq_binet,
    higherHoradamQuat_eq_binet, inv_smul_prod_sub_inv_smul_prod d d]
  have hnum := binet_prod_sub_prod (thetaQuat l₁ l₂ l₃ α s) (thetaQuat l₁ l₂ l₃ β s)
    (a₁ := A * α ^ (s * (m + 1))) (b₁ := B * β ^ (s * (m + 1)))
    (a₂ := A * α ^ (s * (m + k))) (b₂ := B * β ^ (s * (m + k)))
    (a₃ := A * α ^ (s * m)) (b₃ := B * β ^ (s * m))
    (a₄ := A * α ^ (s * (m + k + 1))) (b₄ := B * β ^ (s * (m + k + 1)))
    (c := A * B * (α * β) ^ (s * m) * (α ^ s - β ^ s))
    (u := α ^ (s * k)) (v := β ^ (s * k))
    (by simp only [hm1, hk, hk1, pow_add]; ring)
    (by simp only [hm1, hk, hk1, pow_add]; ring)
    (by simp only [hm1, hk, hk1, pow_add, mul_pow]; ring)
    (by simp only [hm1, hk, hk1, pow_add, mul_pow]; ring)
  rw [hnum, ← thetaCommutator_def, smul_smul]
  congr 1
  rw [← sq]
  ring

/-- **Adjacent commutator identity for higher-order Horadam 3-parameter generalized quaternions**.
-/
theorem higherHoradamQuat_comm_succ (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) *
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n -
        higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n *
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) =
      ((horadamCoeffA W₀ W₁ β * horadamCoeffB W₀ W₁ α * (α * β) ^ (s * n) *
          (α ^ s - β ^ s)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) ^ 2) •
        thetaCommutator l₁ l₂ l₃ α β s := by
  simpa using higherHoradamQuat_dOcagne W₀ W₁ α β l₁ l₂ l₃ s (le_refl n)

/-- **Catalan identity for higher-order generalized Fibonacci 3-parameter generalized quaternions**
(`m ≤ n`). -/
theorem higherGenFibQuat_catalan (α β l₁ l₂ l₃ : ℝ) (s : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    higherGenFibQuat α β l₁ l₂ l₃ s n ^ 2 -
        higherGenFibQuat α β l₁ l₂ l₃ s (n - m) *
          higherGenFibQuat α β l₁ l₂ l₃ s (n + m) =
      (α * β) ^ (s * (n - m)) •
        (higherGenFib α β s m ^ 2 • (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          (2 * α ^ (s * m) * (α * β) ^ s * higherGenFib α β s m) •
            thetaSkewQuat l₁ l₂ l₃ α β s) := by
  have h := higherHoradamQuat_catalan 0 1 α β l₁ l₂ l₃ s hmn
  simp only [higherHoradamQuat_zero_one, horadamCoeffA_def, horadamCoeffB_def, zero_mul, sub_zero,
    one_mul] at h
  rw [h, thetaCommutator_eq, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
    smul_smul]
  by_cases hαβs : α ^ s = β ^ s
  · have hpow : α ^ (s * m) = β ^ (s * m) := by rw [pow_mul, pow_mul, hαβs]
    simp [hαβs, hpow, higherGenFib_def]
  · have hne : α ^ s - β ^ s ≠ 0 := sub_ne_zero.mpr hαβs
    have hU : higherGenFib α β s m = (α ^ (s * m) - β ^ (s * m)) / (α ^ s - β ^ s) :=
      higherGenFib_def α β s m
    have h1 : (α * β) ^ (s * (n - m)) * (α ^ (s * m) - β ^ (s * m)) / (α ^ s - β ^ s) ^ 2 *
          (α ^ (s * m) - β ^ (s * m)) =
        (α * β) ^ (s * (n - m)) * higherGenFib α β s m ^ 2 := by
      rw [hU]; field_simp [hne]
    have h2 : (α * β) ^ (s * (n - m)) * (α ^ (s * m) - β ^ (s * m)) / (α ^ s - β ^ s) ^ 2 *
          α ^ (s * m) * (2 * (α * β) ^ s * (α ^ s - β ^ s)) =
        (α * β) ^ (s * (n - m)) * (2 * α ^ (s * m) * (α * β) ^ s * higherGenFib α β s m) := by
      rw [hU]; field_simp [hne]
    rw [h1, h2]

/-- **Cassini identity for higher-order generalized Fibonacci 3-parameter generalized quaternions**
(`1 ≤ n`, `α ^ s ≠ β ^ s`). -/
theorem higherGenFibQuat_cassini {α β : ℝ} (l₁ l₂ l₃ : ℝ) {s : ℕ} (hαβs : α ^ s ≠ β ^ s)
    {n : ℕ} (hn : 1 ≤ n) :
    higherGenFibQuat α β l₁ l₂ l₃ s n ^ 2 -
        higherGenFibQuat α β l₁ l₂ l₃ s (n - 1) *
          higherGenFibQuat α β l₁ l₂ l₃ s (n + 1) =
      (α * β) ^ (s * (n - 1)) •
        (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s +
          (2 * α ^ s * (α * β) ^ s) • thetaSkewQuat l₁ l₂ l₃ α β s) := by
  have h := higherGenFibQuat_catalan α β l₁ l₂ l₃ s hn
  simpa only [higherGenFib_one hαβs, one_pow, one_smul, mul_one] using h

/-- **d'Ocagne identity for higher-order generalized Fibonacci 3-parameter generalized quaternions**
(`m ≤ n`, `α ^ s ≠ β ^ s`). -/
theorem higherGenFibQuat_dOcagne {α β : ℝ} (l₁ l₂ l₃ : ℝ) {s : ℕ} (hαβs : α ^ s ≠ β ^ s)
    {m n : ℕ} (hmn : m ≤ n) :
    higherGenFibQuat α β l₁ l₂ l₃ s (m + 1) * higherGenFibQuat α β l₁ l₂ l₃ s n -
        higherGenFibQuat α β l₁ l₂ l₃ s m * higherGenFibQuat α β l₁ l₂ l₃ s (n + 1) =
      (α * β) ^ (s * m) •
        (higherGenFib α β s (n - m) • (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          (2 * α ^ (s * (n - m)) * (α * β) ^ s) • thetaSkewQuat l₁ l₂ l₃ α β s) := by
  have h := higherHoradamQuat_dOcagne 0 1 α β l₁ l₂ l₃ s hmn
  simp only [higherHoradamQuat_zero_one, horadamCoeffA_def, horadamCoeffB_def, zero_mul, sub_zero,
    one_mul] at h
  have hne : α ^ s - β ^ s ≠ 0 := sub_ne_zero.mpr hαβs
  rw [h, thetaCommutator_eq, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
    smul_smul, higherGenFib_def]
  have h1 : (α * β) ^ (s * m) * (α ^ s - β ^ s) / (α ^ s - β ^ s) ^ 2 *
        (α ^ (s * (n - m)) - β ^ (s * (n - m))) =
      (α * β) ^ (s * m) * ((α ^ (s * (n - m)) - β ^ (s * (n - m))) / (α ^ s - β ^ s)) := by
    field_simp [hne]
  have h2 : (α * β) ^ (s * m) * (α ^ s - β ^ s) / (α ^ s - β ^ s) ^ 2 * α ^ (s * (n - m)) *
        (2 * (α * β) ^ s * (α ^ s - β ^ s)) =
      (α * β) ^ (s * m) * (2 * α ^ (s * (n - m)) * (α * β) ^ s) := by
    field_simp [hne]
  rw [h1, h2]

/-- **Adjacent commutator identity for higher-order generalized Fibonacci 3-parameter generalized
quaternions** (`α ^ s ≠ β ^ s`). -/
theorem higherGenFibQuat_comm_succ {α β : ℝ} (l₁ l₂ l₃ : ℝ) {s : ℕ} (hαβs : α ^ s ≠ β ^ s)
    (n : ℕ) :
    higherGenFibQuat α β l₁ l₂ l₃ s (n + 1) * higherGenFibQuat α β l₁ l₂ l₃ s n -
        higherGenFibQuat α β l₁ l₂ l₃ s n * higherGenFibQuat α β l₁ l₂ l₃ s (n + 1) =
      (2 * (α * β) ^ (s * (n + 1))) • thetaSkewQuat l₁ l₂ l₃ α β s := by
  have h := higherGenFibQuat_dOcagne l₁ l₂ l₃ hαβs (le_refl n)
  rw [Nat.sub_self, higherGenFib_zero, zero_smul, zero_add, mul_zero, pow_zero, mul_one,
    smul_smul] at h
  have hexp : s * (n + 1) = s * n + s := by ring
  rwa [← mul_assoc, mul_comm ((α * β) ^ (s * n)) 2, mul_assoc 2, ← pow_add, ← hexp] at h

/-! ### Part 3: Summation formula, resonant cases, and Mersenne counterexample -/

/-- Auxiliary scalar `σ(s) = W₁(s) + (1 - (α^s + β^s)) * W₀(s)` in the finite summation formula
for `QW_n(s)`. -/
noncomputable def horadamSumSigma (W₀ W₁ α β : ℝ) (s : ℕ) : ℝ :=
  higherHoradam W₀ W₁ α β s 1 + (1 - (α ^ s + β ^ s)) * higherHoradam W₀ W₁ α β s 0

/-- Definitional formula for `horadamSumSigma`. -/
theorem horadamSumSigma_def (W₀ W₁ α β : ℝ) (s : ℕ) :
    horadamSumSigma W₀ W₁ α β s =
      higherHoradam W₀ W₁ α β s 1 + (1 - (α ^ s + β ^ s)) * higherHoradam W₀ W₁ α β s 0 := rfl

/-- All-ones 3-parameter generalized quaternion `Π = 1 + e₁ + e₂ + e₃`. -/
def allOnesQuat (l₁ l₂ l₃ : ℝ) : ℍ₃[ℝ, l₁, l₂, l₃] := ⟨1, 1, 1, 1⟩

/-- Definitional coordinate formula for `allOnesQuat`. -/
theorem allOnesQuat_def (l₁ l₂ l₃ : ℝ) : allOnesQuat l₁ l₂ l₃ = ⟨1, 1, 1, 1⟩ := rfl

@[simp, grind =] theorem re_allOnesQuat (l₁ l₂ l₃ : ℝ) : (allOnesQuat l₁ l₂ l₃).re = 1 := rfl
@[simp, grind =] theorem im₁_allOnesQuat (l₁ l₂ l₃ : ℝ) : (allOnesQuat l₁ l₂ l₃).im₁ = 1 := rfl
@[simp, grind =] theorem im₂_allOnesQuat (l₁ l₂ l₃ : ℝ) : (allOnesQuat l₁ l₂ l₃).im₂ = 1 := rfl
@[simp, grind =] theorem im₃_allOnesQuat (l₁ l₂ l₃ : ℝ) : (allOnesQuat l₁ l₂ l₃).im₃ = 1 := rfl

/-- Basis expansion of `allOnesQuat` in `{1, e₁, e₂, e₃}`. -/
theorem allOnesQuat_eq_sum_e (l₁ l₂ l₃ : ℝ) :
    allOnesQuat l₁ l₂ l₃ =
      1 + ThreeParamQuaternion.e₁ + ThreeParamQuaternion.e₂ + ThreeParamQuaternion.e₃ := by
  ext <;> simp

/-- Pure imaginary boundary offset quaternion
`Φ = W₀(s) e₁ + (W₀(s) + W₁(s)) e₂ + ((1 - (α β)^s) W₀(s) + (1 + α^s + β^s) W₁(s)) e₃`
appearing in the finite summation formula for `QW_n(s)`. -/
noncomputable def horadamSumPhi (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨0, higherHoradam W₀ W₁ α β s 0,
    higherHoradam W₀ W₁ α β s 0 + higherHoradam W₀ W₁ α β s 1,
    (1 - (α * β) ^ s) * higherHoradam W₀ W₁ α β s 0 +
      (1 + α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 1⟩

/-- Definitional coordinate formula for `horadamSumPhi`. -/
theorem horadamSumPhi_def (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s =
      ⟨0, higherHoradam W₀ W₁ α β s 0,
        higherHoradam W₀ W₁ α β s 0 + higherHoradam W₀ W₁ α β s 1,
        (1 - (α * β) ^ s) * higherHoradam W₀ W₁ α β s 0 +
          (1 + α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 1⟩ := rfl

@[simp, grind =]
theorem re_horadamSumPhi (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    (horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s).re = 0 := rfl

@[simp, grind =]
theorem im₁_horadamSumPhi (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    (horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s).im₁ = higherHoradam W₀ W₁ α β s 0 := rfl

@[simp, grind =]
theorem im₂_horadamSumPhi (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    (horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s).im₂ =
      higherHoradam W₀ W₁ α β s 0 + higherHoradam W₀ W₁ α β s 1 := rfl

@[simp, grind =]
theorem im₃_horadamSumPhi (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    (horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s).im₃ =
      (1 - (α * β) ^ s) * higherHoradam W₀ W₁ α β s 0 +
        (1 + α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 1 := rfl

/-- Basis expansion of `horadamSumPhi` in `{e₁, e₂, e₃}`. -/
theorem horadamSumPhi_eq_sum_e (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ) :
    horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s =
      higherHoradam W₀ W₁ α β s 0 • ThreeParamQuaternion.e₁ +
        (higherHoradam W₀ W₁ α β s 0 + higherHoradam W₀ W₁ α β s 1) • ThreeParamQuaternion.e₂ +
        ((1 - (α * β) ^ s) * higherHoradam W₀ W₁ α β s 0 +
          (1 + α ^ s + β ^ s) * higherHoradam W₀ W₁ α β s 1) • ThreeParamQuaternion.e₃ := by
  ext <;> simp

/-- Unconditional division-free summation identity for higher-order Horadam 3-parameter
generalized quaternions, valid for all parameters including `(α * β)^s - (α^s + β^s) + 1 = 0`. -/
theorem sum_higherHoradamQuat_smul (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    ((α * β) ^ s - (α ^ s + β ^ s) + 1) •
        (∑ r ∈ Finset.range (n + 1), higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s r) =
      ((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n -
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) +
          horadamSumSigma W₀ W₁ α β s • allOnesQuat l₁ l₂ l₃) -
        ((α * β) ^ s - (α ^ s + β ^ s) + 1) • horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have hw2 := higherHoradam_add_two W₀ W₁ α β s 0
    have hw3 := higherHoradam_add_two W₀ W₁ α β s 1
    have hw4 := higherHoradam_add_two W₀ W₁ α β s 2
    ext
    · simp only [ThreeParamQuaternion.re_smul, re_higherHoradamQuat, ThreeParamQuaternion.re_sub,
        ThreeParamQuaternion.re_add, re_allOnesQuat, re_horadamSumPhi, horadamSumSigma_def,
        smul_eq_mul]
      ring
    · simp only [ThreeParamQuaternion.im₁_smul, im₁_higherHoradamQuat, ThreeParamQuaternion.im₁_sub,
        ThreeParamQuaternion.im₁_add, im₁_allOnesQuat, im₁_horadamSumPhi, horadamSumSigma_def,
        smul_eq_mul]
      rw [hw2]
      ring
    · simp only [ThreeParamQuaternion.im₂_smul, im₂_higherHoradamQuat, ThreeParamQuaternion.im₂_sub,
        ThreeParamQuaternion.im₂_add, im₂_allOnesQuat, im₂_horadamSumPhi, horadamSumSigma_def,
        smul_eq_mul]
      rw [hw3, hw2]
      ring
    · simp only [ThreeParamQuaternion.im₃_smul, im₃_higherHoradamQuat, ThreeParamQuaternion.im₃_sub,
        ThreeParamQuaternion.im₃_add, im₃_allOnesQuat, im₃_horadamSumPhi, horadamSumSigma_def,
        smul_eq_mul]
      rw [hw4, hw3, hw2]
      ring
  | succ n ih =>
    rw [Finset.sum_range_succ, smul_add, ih, higherHoradamQuat_add_two W₀ W₁ α β l₁ l₂ l₃ s n]
    simp only [add_smul, sub_smul, one_smul]
    abel

/-- **Closed-form finite partial sum of `QW_r(s)`** when `(α * β)^s - (α^s + β^s) + 1 ≠ 0`. -/
theorem sum_higherHoradamQuat (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ)
    (hsum : (α * β) ^ s - (α ^ s + β ^ s) + 1 ≠ 0) :
    (∑ r ∈ Finset.range (n + 1), higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s r) =
      (1 / ((α * β) ^ s - (α ^ s + β ^ s) + 1)) •
        ((α * β) ^ s • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n -
          higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s (n + 1) +
          horadamSumSigma W₀ W₁ α β s • allOnesQuat l₁ l₂ l₃) -
        horadamSumPhi W₀ W₁ α β l₁ l₂ l₃ s := by
  have h := congrArg (((1 / ((α * β) ^ s - (α ^ s + β ^ s) + 1))) • ·)
    (sum_higherHoradamQuat_smul W₀ W₁ α β l₁ l₂ l₃ s n)
  simpa only [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hsum, one_smul] using h

/-- **Mersenne boundary counterexample for the summation formula**: for `(W₀, W₁, α, β, l₁, l₂,
l₃, s) = (0, 1, 2, 1, 1, 1, 1, 1)`, all standing assumptions of the paper hold, yet
`(2 * 1)^1 - (2^1 + 1^1) + 1 = 0` and the summation formula fails at `n = 0` for every real scalar
`invDen` replacing `1 / 0`. -/
theorem mersenne_sum_higherHoradamQuat_counterexample :
    (1 ≤ 1 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 1 ∧
        horadamCoeffA 0 1 1 * (2 : ℝ) ^ 1 - horadamCoeffB 0 1 2 * (1 : ℝ) ^ 1 ≠ 0 ∧
        (2 : ℝ) ^ 1 ≠ (1 : ℝ) ^ 1) ∧
      ((2 * 1 : ℝ) ^ 1 - ((2 : ℝ) ^ 1 + (1 : ℝ) ^ 1) + 1 = 0) ∧
      (∀ invDen : ℝ,
        (∑ r ∈ Finset.range (0 + 1), higherHoradamQuat 0 1 2 1 1 1 1 1 r) ≠
          invDen •
            ((2 * 1 : ℝ) ^ 1 • higherHoradamQuat 0 1 2 1 1 1 1 1 0 -
              higherHoradamQuat 0 1 2 1 1 1 1 1 1 +
              horadamSumSigma 0 1 2 1 1 • allOnesQuat 1 1 1) -
            horadamSumPhi 0 1 2 1 1 1 1 1) := by
  refine ⟨?_, by norm_num, ?_⟩
  · refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
    simp only [horadamCoeffA_def, horadamCoeffB_def]
    norm_num
  · intro invDen hEq
    have him₂ := congrArg ThreeParamQuaternion.im₂ hEq
    have hden : horadamCoeffA 0 1 1 * (2 : ℝ) ^ 1 - horadamCoeffB 0 1 2 * (1 : ℝ) ^ 1 ≠ 0 := by
      simp only [horadamCoeffA_def, horadamCoeffB_def]
      norm_num
    have hW0 : higherHoradam 0 1 2 1 1 0 = 0 := by simp [higherHoradam_zero]
    have hW1 : higherHoradam 0 1 2 1 1 1 = 1 := higherHoradam_one hden
    have hW2 : higherHoradam 0 1 2 1 1 2 = 3 := by
      rw [higherHoradam_add_two 0 1 2 1 1 0, hW1, hW0]; norm_num
    have hW3 : higherHoradam 0 1 2 1 1 3 = 7 := by
      rw [higherHoradam_add_two 0 1 2 1 1 1, hW2, hW1]; norm_num
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, ThreeParamQuaternion.im₂_sub,
      ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₂_add, im₂_higherHoradamQuat,
      im₂_allOnesQuat, im₂_horadamSumPhi, horadamSumSigma_def, smul_eq_mul] at him₂
    rw [hW0, hW1, hW2, hW3] at him₂
    norm_num at him₂

private lemma finset_range_sum_smul {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (f : ℕ → ℝ) (q : Q) (N : ℕ) :
    (∑ r ∈ Finset.range N, f r • q) = (∑ r ∈ Finset.range N, f r) • q := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, add_smul]

/-- **Resonant partial-sum formula** when `β^s = 1` and `α^s ≠ 1`: the `α`-part sums
geometrically while the `β`-part grows linearly as `n + 1`. -/
theorem sum_higherHoradamQuat_of_beta_pow_eq_one (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ)
    (hβ : β ^ s = 1) (hα : α ^ s ≠ 1) :
    (∑ r ∈ Finset.range (n + 1), higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s r) =
      (1 / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α)) •
        ((horadamCoeffA W₀ W₁ β * ((α ^ (s * (n + 1)) - 1) / (α ^ s - 1))) •
            thetaQuat l₁ l₂ l₃ α s -
          ((n + 1 : ℝ) * horadamCoeffB W₀ W₁ α) • allOnesQuat l₁ l₂ l₃) := by
  have hθβ : thetaQuat l₁ l₂ l₃ β s = allOnesQuat l₁ l₂ l₃ := by
    have h2 : 2 * s = s * 2 := by ring
    have h3 : 3 * s = s * 3 := by ring
    ext <;> simp [h2, h3, pow_mul, hβ]
  have hgeom : (∑ r ∈ Finset.range (n + 1), α ^ (s * r)) =
      (α ^ (s * (n + 1)) - 1) / (α ^ s - 1) := by
    have hpow : ∀ r, α ^ (s * r) = (α ^ s) ^ r := fun r ↦ by rw [pow_mul]
    simp_rw [hpow]
    rw [geom_sum_eq hα]
  have hterm : ∀ r, higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s r =
      (1 / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α)) •
        ((horadamCoeffA W₀ W₁ β * α ^ (s * r)) • thetaQuat l₁ l₂ l₃ α s -
          horadamCoeffB W₀ W₁ α • allOnesQuat l₁ l₂ l₃) := by
    intro r
    rw [higherHoradamQuat_eq_binet, hθβ, hβ, mul_one]
    have hβr : β ^ (s * r) = 1 := by rw [pow_mul, hβ, one_pow]
    rw [hβr, mul_one]
  simp_rw [hterm]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  have hsumα :
      (∑ r ∈ Finset.range (n + 1),
          (horadamCoeffA W₀ W₁ β * α ^ (s * r)) • thetaQuat l₁ l₂ l₃ α s) =
        (horadamCoeffA W₀ W₁ β * ((α ^ (s * (n + 1)) - 1) / (α ^ s - 1))) •
          thetaQuat l₁ l₂ l₃ α s := by
    rw [finset_range_sum_smul, ← Finset.mul_sum, hgeom]
  have hsumβ :
      (∑ _r ∈ Finset.range (n + 1), horadamCoeffB W₀ W₁ α • allOnesQuat l₁ l₂ l₃) =
        ((n + 1 : ℝ) * horadamCoeffB W₀ W₁ α) • allOnesQuat l₁ l₂ l₃ := by
    rw [finset_range_sum_smul (fun _ ↦ horadamCoeffB W₀ W₁ α), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hsumα, hsumβ]

/-- **Resonant partial-sum formula** when `α^s = 1` and `β^s ≠ 1`: the `α`-part grows linearly
as `n + 1` while the `β`-part sums geometrically. -/
theorem sum_higherHoradamQuat_of_alpha_pow_eq_one (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ)
    (hα : α ^ s = 1) (hβ : β ^ s ≠ 1) :
    (∑ r ∈ Finset.range (n + 1), higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s r) =
      (1 / (horadamCoeffA W₀ W₁ β - horadamCoeffB W₀ W₁ α * β ^ s)) •
        (((n + 1 : ℝ) * horadamCoeffA W₀ W₁ β) • allOnesQuat l₁ l₂ l₃ -
          (horadamCoeffB W₀ W₁ α * ((β ^ (s * (n + 1)) - 1) / (β ^ s - 1))) •
            thetaQuat l₁ l₂ l₃ β s) := by
  have hθα : thetaQuat l₁ l₂ l₃ α s = allOnesQuat l₁ l₂ l₃ := by
    have h2 : 2 * s = s * 2 := by ring
    have h3 : 3 * s = s * 3 := by ring
    ext <;> simp [h2, h3, pow_mul, hα]
  have hgeom : (∑ r ∈ Finset.range (n + 1), β ^ (s * r)) =
      (β ^ (s * (n + 1)) - 1) / (β ^ s - 1) := by
    have hpow : ∀ r, β ^ (s * r) = (β ^ s) ^ r := fun r ↦ by rw [pow_mul]
    simp_rw [hpow]
    rw [geom_sum_eq hβ]
  have hterm : ∀ r, higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s r =
      (1 / (horadamCoeffA W₀ W₁ β - horadamCoeffB W₀ W₁ α * β ^ s)) •
        (horadamCoeffA W₀ W₁ β • allOnesQuat l₁ l₂ l₃ -
          (horadamCoeffB W₀ W₁ α * β ^ (s * r)) • thetaQuat l₁ l₂ l₃ β s) := by
    intro r
    rw [higherHoradamQuat_eq_binet, hθα, hα, mul_one]
    have hαr : α ^ (s * r) = 1 := by rw [pow_mul, hα, one_pow]
    rw [hαr, mul_one]
  simp_rw [hterm]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  have hsumα :
      (∑ _r ∈ Finset.range (n + 1), horadamCoeffA W₀ W₁ β • allOnesQuat l₁ l₂ l₃) =
        ((n + 1 : ℝ) * horadamCoeffA W₀ W₁ β) • allOnesQuat l₁ l₂ l₃ := by
    rw [finset_range_sum_smul (fun _ ↦ horadamCoeffA W₀ W₁ β), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hsumβ :
      (∑ r ∈ Finset.range (n + 1),
          (horadamCoeffB W₀ W₁ α * β ^ (s * r)) • thetaQuat l₁ l₂ l₃ β s) =
        (horadamCoeffB W₀ W₁ α * ((β ^ (s * (n + 1)) - 1) / (β ^ s - 1))) •
          thetaQuat l₁ l₂ l₃ β s := by
    rw [finset_range_sum_smul, ← Finset.mul_sum, hgeom]
  rw [hsumα, hsumβ]

/-! ### Part 4: Mixed `QW`--`QU` identities, even-order counterexample, and Lucas repair -/

/-- **Mixed Horadam--generalized-Fibonacci identity** (`m ≤ n`, `α ^ s ≠ β ^ s`). -/
theorem higherHoradamQuat_mul_higherGenFibQuat_sub (W₀ W₁ : ℝ) {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    {s : ℕ} (hαβs : α ^ s ≠ β ^ s) {m n : ℕ} (hmn : m ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s m * higherGenFibQuat α β l₁ l₂ l₃ s n -
        higherGenFibQuat α β l₁ l₂ l₃ s m * higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      (((α - β) * W₀ * (α * β) ^ (s * m)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        (higherGenFib α β s (n - m) • (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          (2 * α ^ (s * (n - m + 1)) * β ^ s) • thetaSkewQuat l₁ l₂ l₃ α β s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
  have hk : s * (m + k) = s * m + s * k := by ring
  have hk1 : s * (k + 1) = s * k + s := by ring
  set dW := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
  set dU := α ^ s - β ^ s
  set A := horadamCoeffA W₀ W₁ β
  set B := horadamCoeffB W₀ W₁ α
  have hdU : dU ≠ 0 := sub_ne_zero.mpr hαβs
  rw [hsub, higherHoradamQuat_eq_binet, higherHoradamQuat_eq_binet, higherGenFibQuat_eq_binet,
    higherGenFibQuat_eq_binet, inv_smul_prod_sub_inv_smul_prod dW dU]
  have hnum := binet_prod_sub_prod (thetaQuat l₁ l₂ l₃ α s) (thetaQuat l₁ l₂ l₃ β s)
    (a₁ := A * α ^ (s * m)) (b₁ := B * β ^ (s * m))
    (a₂ := α ^ (s * (m + k))) (b₂ := β ^ (s * (m + k)))
    (a₃ := α ^ (s * m)) (b₃ := β ^ (s * m))
    (a₄ := A * α ^ (s * (m + k))) (b₄ := B * β ^ (s * (m + k)))
    (c := (α - β) * W₀ * (α * β) ^ (s * m))
    (u := α ^ (s * k)) (v := β ^ (s * k))
    (by ring) (by ring)
    (by
      dsimp only [A, B]
      rw [hk, pow_add, mul_pow, horadamCoeffA_def, horadamCoeffB_def]
      ring)
    (by
      dsimp only [A, B]
      rw [hk, pow_add, mul_pow, horadamCoeffA_def, horadamCoeffB_def]
      ring)
  rw [hnum, ← thetaCommutator_def, thetaCommutator_eq, smul_smul, smul_add, smul_smul, smul_smul,
    smul_add, smul_smul, smul_smul, smul_smul, higherGenFib_def]
  have h1 : 1 / (dW * dU) * ((α - β) * W₀ * (α * β) ^ (s * m)) * (α ^ (s * k) - β ^ (s * k)) =
      (α - β) * W₀ * (α * β) ^ (s * m) / dW * ((α ^ (s * k) - β ^ (s * k)) / dU) := by
    field_simp [hdU]
  have h2 : 1 / (dW * dU) * ((α - β) * W₀ * (α * β) ^ (s * m)) * α ^ (s * k) *
        (2 * (α * β) ^ s * dU) =
      (α - β) * W₀ * (α * β) ^ (s * m) / dW * (2 * α ^ (s * (k + 1)) * β ^ s) := by
    rw [hk1, pow_add, mul_pow]
    field_simp [hdU]
    ring
  rw [h1, h2]

/-- **Commutator of `QW_n(s)` and `QU_n(s)`** (`α ^ s ≠ β ^ s`). -/
theorem higherHoradamQuat_mul_higherGenFibQuat_comm_sub (W₀ W₁ : ℝ) {α β : ℝ} (l₁ l₂ l₃ : ℝ)
    {s : ℕ} (hαβs : α ^ s ≠ β ^ s) (n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n * higherGenFibQuat α β l₁ l₂ l₃ s n -
        higherGenFibQuat α β l₁ l₂ l₃ s n * higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      ((2 * (α - β) * W₀ * (α * β) ^ (s * (n + 1))) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        thetaSkewQuat l₁ l₂ l₃ α β s := by
  have h := higherHoradamQuat_mul_higherGenFibQuat_sub W₀ W₁ l₁ l₂ l₃ hαβs (le_refl n)
  rw [Nat.sub_self, higherGenFib_zero, zero_smul, zero_add, zero_add, mul_one, smul_smul] at h
  have hexp : s * (n + 1) = s * n + s := by ring
  rw [h, hexp, pow_add, mul_pow]
  congr 1
  ring

/-- **Even-order boundary counterexample for the mixed commutator identity**: for `(W₀, W₁, α, β,
l₁, l₂, l₃, s) = (1, 2, 1, -1, 1, 1, 1, 2)`, every standing assumption holds (`α ≠ β`,
`A α^s - B β^s ≠ 0`), yet `1^2 = (-1)^2` and the commutator vanishes at `n = 0` for every scalar
multiplier `invDenU` replacing `(1^2 - (-1)^2)⁻¹` while the right-hand side has `im₁ = 2 ≠ 0`. -/
theorem even_order_higherGenFibQuat_comm_counterexample :
    (1 ≤ 2 ∧ (1 : ℝ) ≠ 0 ∧ (-1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ -1 ∧
        horadamCoeffA 1 2 (-1) * (1 : ℝ) ^ 2 - horadamCoeffB 1 2 1 * (-1 : ℝ) ^ 2 ≠ 0) ∧
      ((1 : ℝ) ^ 2 = (-1 : ℝ) ^ 2) ∧
      (∀ invDenU : ℝ,
        let u : ℕ → ℝ := fun k ↦ invDenU * ((1 : ℝ) ^ (2 * k) - (-1 : ℝ) ^ (2 * k))
        let uQuat : ℕ → ℍ₃[ℝ, 1, 1, 1] :=
          fun k ↦ ⟨u k, u (k + 1), u (k + 2), u (k + 3)⟩
        higherHoradamQuat 1 2 1 (-1) 1 1 1 2 0 * uQuat 0 -
            uQuat 0 * higherHoradamQuat 1 2 1 (-1) 1 1 1 2 0 ≠
          ((2 * (1 - (-1 : ℝ)) * 1 * ((1 : ℝ) * (-1)) ^ (2 * (0 + 1))) /
              (horadamCoeffA 1 2 (-1) * (1 : ℝ) ^ 2 -
                horadamCoeffB 1 2 1 * (-1 : ℝ) ^ 2)) •
            thetaSkewQuat 1 1 1 1 (-1) 2) := by
  refine ⟨⟨by omega, by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, ?_⟩
  · simp [horadamCoeffA_def, horadamCoeffB_def]
  · intro invDenU u uQuat hEq
    have him₁ := congrArg ThreeParamQuaternion.im₁ hEq
    have hu0 : ∀ k, u k = 0 := fun k ↦ by
      simp only [u, one_pow, pow_mul, neg_one_sq, sub_self, mul_zero]
    have hq0 : uQuat 0 = 0 := by
      ext <;> simp [uQuat, hu0]
    rw [hq0, mul_zero, zero_mul, sub_zero] at hEq
    have him₁0 := congrArg ThreeParamQuaternion.im₁ hEq
    simp only [ThreeParamQuaternion.im₁_zero, ThreeParamQuaternion.im₁_smul, im₁_thetaSkewQuat,
      horadamCoeffA_def, horadamCoeffB_def, smul_eq_mul] at him₁0
    norm_num at him₁0

/-- The `n`-th higher-order Lucas 3-parameter generalized quaternion
`QU_n(s) = U_n(p, q) 1 + U_{n+1}(p, q) e₁ + U_{n+2}(p, q) e₂ + U_{n+3}(p, q) e₃` with
`p = α^s + β^s` and `q = (α β)^s`, extending `higherGenFibQuat` smoothly to the resonant regime
`α^s = β^s`. -/
noncomputable def higherLucasQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    ℍ₃[ℝ, l₁, l₂, l₃] :=
  ⟨LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n,
    LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 1),
    LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 2),
    LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 3)⟩

/-- Definitional coordinate formula for `higherLucasQuat`. -/
theorem higherLucasQuat_def (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherLucasQuat α β l₁ l₂ l₃ s n =
      ⟨LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n,
        LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 1),
        LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 2),
        LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 3)⟩ := rfl

@[simp, grind =]
theorem re_higherLucasQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherLucasQuat α β l₁ l₂ l₃ s n).re =
      LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n := rfl

@[simp, grind =]
theorem im₁_higherLucasQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherLucasQuat α β l₁ l₂ l₃ s n).im₁ =
      LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 1) := rfl

@[simp, grind =]
theorem im₂_higherLucasQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherLucasQuat α β l₁ l₂ l₃ s n).im₂ =
      LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 2) := rfl

@[simp, grind =]
theorem im₃_higherLucasQuat (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    (higherLucasQuat α β l₁ l₂ l₃ s n).im₃ =
      LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 3) := rfl

/-- Basis expansion of `higherLucasQuat` in `{1, e₁, e₂, e₃}`. -/
theorem higherLucasQuat_eq_sum_e (α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherLucasQuat α β l₁ l₂ l₃ s n =
      ((LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) n : ℝ) :
          ℍ₃[ℝ, l₁, l₂, l₃]) +
        LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 1) •
          ThreeParamQuaternion.e₁ +
        LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 2) •
          ThreeParamQuaternion.e₂ +
        LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n + 3) •
          ThreeParamQuaternion.e₃ :=
  ThreeParamQuaternion.eq_coe_add_smul _

/-- Whenever `α ^ s ≠ β ^ s`, `higherGenFibQuat` agrees with `higherLucasQuat`. -/
theorem higherGenFibQuat_eq_higherLucasQuat {α β : ℝ} (l₁ l₂ l₃ : ℝ) {s : ℕ}
    (hαβs : α ^ s ≠ β ^ s) (n : ℕ) :
    higherGenFibQuat α β l₁ l₂ l₃ s n = higherLucasQuat α β l₁ l₂ l₃ s n := by
  ext <;> simp [higherGenFib_eq_lucasU hαβs]

/-- **Unconditional mixed Horadam--Lucas identity** (`m ≤ n`, no `α ^ s ≠ β ^ s` hypothesis):
replacing `higherGenFibQuat` and `higherGenFib` by `higherLucasQuat` and `LinearRecurrence.lucasU`
removes the `α ^ s = β ^ s` singularity completely. -/
theorem higherHoradamQuat_mul_higherLucasQuat_sub (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s : ℕ)
    {m n : ℕ} (hmn : m ≤ n) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s m * higherLucasQuat α β l₁ l₂ l₃ s n -
        higherLucasQuat α β l₁ l₂ l₃ s m * higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      (((α - β) * W₀ * (α * β) ^ (s * m)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        (LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n - m) •
            (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
          (2 * α ^ (s * (n - m + 1)) * β ^ s) • thetaSkewQuat l₁ l₂ l₃ α β s) := by
  by_cases hαβs : α ^ s = β ^ s
  · set dW := horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s
    by_cases hdW : dW = 0
    · have hWzero : ∀ j, higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s j = 0 := fun j ↦ by
        rw [higherHoradamQuat_eq_binet]
        have hd0 : (1 : ℝ) / (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) =
            0 := by
          change 1 / dW = 0
          rw [hdW, div_zero]
        rw [hd0, zero_smul]
      rw [hWzero m, hWzero n, zero_mul, mul_zero, sub_zero]
      have hd0 : ((α - β) * W₀ * (α * β) ^ (s * m)) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s) = 0 := by
        change _ / dW = 0
        rw [hdW, div_zero]
      rw [hd0, zero_smul]
    · set ρ := α ^ s
      have hα : α ^ s = ρ := rfl
      have hβ : β ^ s = ρ := hαβs.symm
      have hρ : ρ ≠ 0 := by
        intro h0
        apply hdW
        dsimp only [dW]
        rw [hα, hβ, h0, mul_zero, mul_zero, sub_zero]
      have hsol : (LinearRecurrence.orderTwo (2 * ρ) (ρ ^ 2)).IsSolution
          (LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s)) := by
        have hpar : α ^ s + β ^ s = 2 * ρ := by rw [hα, hβ]; ring
        have hprod : (α * β) ^ s = ρ ^ 2 := by rw [mul_pow, hα, hβ]; ring
        rw [hpar, hprod]
        exact LinearRecurrence.isSolution_orderTwo_lucasU (2 * ρ) (ρ ^ 2)
      have hU : ∀ j, ρ * LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) j =
          (j : ℝ) * ρ ^ j := fun j ↦ by
        have h := LinearRecurrence.mul_eq_of_isSolution_orderTwo_sq hsol j
        simpa [LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one] using h
      have hW : ∀ j, dW * higherHoradam W₀ W₁ α β s j = W₀ * (α - β) * ρ ^ j := fun j ↦ by
        rw [higherHoradam_def]
        change dW * ((horadamCoeffA W₀ W₁ β * α ^ (s * j) -
            horadamCoeffB W₀ W₁ α * β ^ (s * j)) / dW) = _
        rw [mul_div_cancel₀ _ hdW, pow_mul, pow_mul, hα, hβ,
          ← horadamCoeffA_sub_horadamCoeffB W₀ W₁ α β]
        ring
      have hdWρ : dW * ρ ≠ 0 := mul_ne_zero hdW hρ
      apply smul_right_injective ℍ₃[ℝ, l₁, l₂, l₃] hdWρ
      dsimp only
      have hLHS :
          (dW * ρ) •
              (higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s m * higherLucasQuat α β l₁ l₂ l₃ s n -
                higherLucasQuat α β l₁ l₂ l₃ s m * higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) =
            (dW • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s m) *
                (ρ • higherLucasQuat α β l₁ l₂ l₃ s n) -
              (ρ • higherLucasQuat α β l₁ l₂ l₃ s m) *
                (dW • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n) := by
        simp only [smul_sub, smul_mul_smul_comm, mul_comm dW ρ]
      have hRHS :
          (dW * ρ) •
              ((((α - β) * W₀ * (α * β) ^ (s * m)) / dW) •
                (LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n - m) •
                    (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
                  (2 * α ^ (s * (n - m + 1)) * β ^ s) • thetaSkewQuat l₁ l₂ l₃ α β s)) =
            ((α - β) * W₀ * (α * β) ^ (s * m)) •
              ((ρ * LinearRecurrence.lucasU (α ^ s + β ^ s) ((α * β) ^ s) (n - m)) •
                  (thetaQuat l₁ l₂ l₃ α s * thetaQuat l₁ l₂ l₃ β s) +
                (ρ * (2 * α ^ (s * (n - m + 1)) * β ^ s)) • thetaSkewQuat l₁ l₂ l₃ α β s) := by
        simp only [smul_add, smul_smul]
        refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_) <;>
          field_simp [hdW]
      have h2s : 2 * s = s * 2 := by ring
      have h3s : 3 * s = s * 3 := by ring
      have hθ : thetaQuat l₁ l₂ l₃ α s = ⟨1, ρ, ρ ^ 2, ρ ^ 3⟩ := by
        ext
        · simp only [re_thetaQuat]
        · simp only [im₁_thetaQuat, hα]
        · simp only [im₂_thetaQuat, h2s, pow_mul, hα]
        · simp only [im₃_thetaQuat, h3s, pow_mul, hα]
      have hθβ : thetaQuat l₁ l₂ l₃ β s = ⟨1, ρ, ρ ^ 2, ρ ^ 3⟩ := by
        ext
        · simp only [re_thetaQuat]
        · simp only [im₁_thetaQuat, hβ]
        · simp only [im₂_thetaQuat, h2s, pow_mul, hβ]
        · simp only [im₃_thetaQuat, h3s, pow_mul, hβ]
      have hskew : thetaSkewQuat l₁ l₂ l₃ α β s = ⟨0, l₃ * ρ ^ 2, -(l₂ * (2 * ρ)), l₁⟩ := by
        ext
        · simp only [re_thetaSkewQuat]
        · simp only [im₁_thetaSkewQuat, mul_pow, hα, hβ]; ring
        · simp only [im₂_thetaSkewQuat, hα, hβ]; ring
        · simp only [im₃_thetaSkewQuat]
      have hWq : ∀ j, dW • higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s j =
          (W₀ * (α - β) * ρ ^ j) • (⟨1, ρ, ρ ^ 2, ρ ^ 3⟩ : ℍ₃[ℝ, l₁, l₂, l₃]) :=
        fun j ↦ by
          ext
          · simp only [ThreeParamQuaternion.re_smul, re_higherHoradamQuat, smul_eq_mul, hW, mul_one]
          · simp only [ThreeParamQuaternion.im₁_smul, im₁_higherHoradamQuat, smul_eq_mul, hW,
              pow_add, pow_one]; ring
          · simp only [ThreeParamQuaternion.im₂_smul, im₂_higherHoradamQuat, smul_eq_mul, hW,
              pow_add]; ring
          · simp only [ThreeParamQuaternion.im₃_smul, im₃_higherHoradamQuat, smul_eq_mul, hW,
              pow_add]; ring
      have hUq : ∀ j, ρ • higherLucasQuat α β l₁ l₂ l₃ s j =
          ((j : ℝ) * ρ ^ j) • (⟨1, ρ, ρ ^ 2, ρ ^ 3⟩ : ℍ₃[ℝ, l₁, l₂, l₃]) +
            ρ ^ j • (⟨0, ρ, 2 * ρ ^ 2, 3 * ρ ^ 3⟩ : ℍ₃[ℝ, l₁, l₂, l₃]) :=
        fun j ↦ by
          ext
          · simp only [ThreeParamQuaternion.re_smul, re_higherLucasQuat,
              ThreeParamQuaternion.re_add, smul_eq_mul, hU, mul_one, mul_zero, add_zero]
          · simp only [ThreeParamQuaternion.im₁_smul, im₁_higherLucasQuat,
              ThreeParamQuaternion.im₁_add, smul_eq_mul, hU, pow_add, pow_one]
            push_cast; ring
          · simp only [ThreeParamQuaternion.im₂_smul, im₂_higherLucasQuat,
              ThreeParamQuaternion.im₂_add, smul_eq_mul, hU, pow_add]
            push_cast; ring
          · simp only [ThreeParamQuaternion.im₃_smul, im₃_higherLucasQuat,
              ThreeParamQuaternion.im₃_add, smul_eq_mul, hU, pow_add]
            push_cast; ring
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hsub : m + k - m = k := Nat.add_sub_cancel_left m k
      have hk1 : s * (k + 1) = s * k + s := by ring
      rw [hLHS, hRHS, hU (m + k - m), hsub, hWq m, hWq (m + k), hUq m, hUq (m + k), hθ, hθβ,
        hskew, hk1]
      simp only [pow_add, pow_mul, mul_pow, hα, hβ]
      ext
      · simp only [ThreeParamQuaternion.re_sub, ThreeParamQuaternion.re_mul,
          ThreeParamQuaternion.re_smul, ThreeParamQuaternion.im₁_smul,
          ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₃_smul,
          ThreeParamQuaternion.re_add, ThreeParamQuaternion.im₁_add, ThreeParamQuaternion.im₂_add,
          ThreeParamQuaternion.im₃_add, smul_eq_mul]
        push_cast; ring
      · simp only [ThreeParamQuaternion.im₁_sub, ThreeParamQuaternion.im₁_mul,
          ThreeParamQuaternion.re_smul, ThreeParamQuaternion.im₁_smul,
          ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₃_smul,
          ThreeParamQuaternion.re_add, ThreeParamQuaternion.im₁_add, ThreeParamQuaternion.im₂_add,
          ThreeParamQuaternion.im₃_add, smul_eq_mul]
        push_cast; ring
      · simp only [ThreeParamQuaternion.im₂_sub, ThreeParamQuaternion.im₂_mul,
          ThreeParamQuaternion.re_smul, ThreeParamQuaternion.im₁_smul,
          ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₃_smul,
          ThreeParamQuaternion.re_add, ThreeParamQuaternion.im₁_add, ThreeParamQuaternion.im₂_add,
          ThreeParamQuaternion.im₃_add, smul_eq_mul]
        push_cast; ring
      · simp only [ThreeParamQuaternion.im₃_sub, ThreeParamQuaternion.im₃_mul,
          ThreeParamQuaternion.re_smul, ThreeParamQuaternion.im₁_smul,
          ThreeParamQuaternion.im₂_smul, ThreeParamQuaternion.im₃_smul,
          ThreeParamQuaternion.re_add, ThreeParamQuaternion.im₁_add, ThreeParamQuaternion.im₂_add,
          ThreeParamQuaternion.im₃_add, smul_eq_mul]
        push_cast; ring
  · rw [← higherGenFibQuat_eq_higherLucasQuat l₁ l₂ l₃ hαβs m,
      ← higherGenFibQuat_eq_higherLucasQuat l₁ l₂ l₃ hαβs n,
      ← higherGenFib_eq_lucasU hαβs (n - m)]
    exact higherHoradamQuat_mul_higherGenFibQuat_sub W₀ W₁ l₁ l₂ l₃ hαβs hmn

/-- **Unconditional mixed commutator identity** (no `α ^ s ≠ β ^ s` hypothesis): replacing
`higherGenFibQuat` by `higherLucasQuat` yields the commutator `[QW_n(s), QU_n(s)]` for all `α, β`.
-/
theorem higherHoradamQuat_mul_higherLucasQuat_comm_sub (W₀ W₁ α β l₁ l₂ l₃ : ℝ) (s n : ℕ) :
    higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n * higherLucasQuat α β l₁ l₂ l₃ s n -
        higherLucasQuat α β l₁ l₂ l₃ s n * higherHoradamQuat W₀ W₁ α β l₁ l₂ l₃ s n =
      ((2 * (α - β) * W₀ * (α * β) ^ (s * (n + 1))) /
          (horadamCoeffA W₀ W₁ β * α ^ s - horadamCoeffB W₀ W₁ α * β ^ s)) •
        thetaSkewQuat l₁ l₂ l₃ α β s := by
  have h := higherHoradamQuat_mul_higherLucasQuat_sub W₀ W₁ α β l₁ l₂ l₃ s (le_refl n)
  rw [Nat.sub_self, LinearRecurrence.lucasU_zero, zero_smul, zero_add, zero_add, mul_one,
    smul_smul] at h
  have hexp : s * (n + 1) = s * n + s := by ring
  rw [h, hexp, pow_add, mul_pow]
  congr 1
  ring

/-! ### Part 5: Non-vacuity and benchmark witnesses -/

/-- Non-vanishing commutator witness: for `l₁ = l₂ = l₃ = 1, α = 2, β = 1, s = 1`,
`[Θ_1(1), Θ_2(1)] ≠ 0`. -/
example : thetaCommutator 1 1 1 2 1 1 ≠ 0 := by
  intro h
  have hk := congrArg ThreeParamQuaternion.im₃ h
  simp only [im₃_thetaCommutator, ThreeParamQuaternion.im₃_zero] at hk
  norm_num at hk

/-- Concrete Cassini witness for generalized Fibonacci quaternions (`α = 2, β = 1, l₁ = l₂ = l₃ = 1,
s = 1, n = 1`): `QU_1(1)^2 - QU_0(1) * QU_2(1) = ⟨-13, 15, -13, 15⟩`. -/
example :
    higherGenFibQuat 2 1 1 1 1 1 1 ^ 2 -
        higherGenFibQuat 2 1 1 1 1 1 0 * higherGenFibQuat 2 1 1 1 1 1 2 =
      ⟨-13, 15, -13, 15⟩ := by
  rw [higherGenFibQuat_cassini (l₁ := 1) (l₂ := 1) (l₃ := 1) (by norm_num) (le_refl 1),
    thetaQuat_mul_thetaQuat]
  ext <;> simp [-ThreeParamQuaternion.coe_pow] <;> norm_num

/-- Concrete non-resonant partial-sum evaluation for Jacobsthal quaternions (`W₀ = 0, W₁ = 1,
α = 2, β = -1, l₁ = l₂ = l₃ = 1, s = 1, n = 1`): `QW_0(1) + QW_1(1) = ⟨1, 2, 4, 8⟩`. -/
example :
    (∑ r ∈ Finset.range 2, higherHoradamQuat 0 1 2 (-1) 1 1 1 1 r) = ⟨1, 2, 4, 8⟩ := by
  change (∑ r ∈ Finset.range (1 + 1), higherHoradamQuat 0 1 2 (-1) 1 1 1 1 r) = ⟨1, 2, 4, 8⟩
  rw [sum_higherHoradamQuat 0 1 2 (-1) 1 1 1 1 1 (by norm_num)]
  ext <;> simp [horadamSumSigma_def, higherGenFib_def] <;> norm_num

/-- Concrete resonant partial-sum evaluation on Mersenne parameters (`W₀ = 0, W₁ = 1, α = 2, β = 1,
s = 1, n = 1`): `QW_0(1) + QW_1(1) = ⟨1, 4, 10, 22⟩`. -/
example :
    (∑ r ∈ Finset.range 2, higherHoradamQuat 0 1 2 1 1 1 1 1 r) = ⟨1, 4, 10, 22⟩ := by
  change (∑ r ∈ Finset.range (1 + 1), higherHoradamQuat 0 1 2 1 1 1 1 1 r) = ⟨1, 4, 10, 22⟩
  rw [sum_higherHoradamQuat_of_beta_pow_eq_one 0 1 2 1 1 1 1 1 1 (by norm_num) (by norm_num)]
  ext <;> simp [horadamCoeffA_def, horadamCoeffB_def] <;> norm_num

/-- Symmetric concrete resonant partial-sum evaluation (`W₀ = 0, W₁ = 1, α = 1, β = 2, s = 1,
n = 1`): `QW_0(1) + QW_1(1) = ⟨1, 4, 10, 22⟩`. -/
example :
    (∑ r ∈ Finset.range 2, higherHoradamQuat 0 1 1 2 1 1 1 1 r) = ⟨1, 4, 10, 22⟩ := by
  change (∑ r ∈ Finset.range (1 + 1), higherHoradamQuat 0 1 1 2 1 1 1 1 r) = ⟨1, 4, 10, 22⟩
  rw [sum_higherHoradamQuat_of_alpha_pow_eq_one 0 1 1 2 1 1 1 1 1 (by norm_num) (by norm_num)]
  ext <;> simp [horadamCoeffA_def, horadamCoeffB_def] <;> norm_num

/-- Concrete even-order mixed commutator witness (`W₀ = 1, W₁ = 2, α = 1, β = -1, s = 2, n = 0`):
`QW_0(2) * QU_0(2) - QU_0(2) * QW_0(2) = ⟨0, 2, -4, 2⟩ ≠ 0` using `higherLucasQuat`. -/
example :
    higherHoradamQuat 1 2 1 (-1) 1 1 1 2 0 * higherLucasQuat 1 (-1) 1 1 1 2 0 -
        higherLucasQuat 1 (-1) 1 1 1 2 0 * higherHoradamQuat 1 2 1 (-1) 1 1 1 2 0 =
      ⟨0, 2, -4, 2⟩ := by
  rw [higherHoradamQuat_mul_higherLucasQuat_comm_sub]
  ext <;> simp [horadamCoeffA_def, horadamCoeffB_def]; norm_num

end Papers.arxiv_2510_15931
