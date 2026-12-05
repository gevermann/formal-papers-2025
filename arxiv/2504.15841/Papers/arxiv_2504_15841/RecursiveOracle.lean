module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szymon Pliś, Emil Zak, "Quantum Discrete
   Variable Representations", arXiv:2504.15841, https://arxiv.org/abs/2504.15841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Quantum DVR Oracle, Quantum Arithmetic, and Resource Analysis (Section 3 & Appendix C)

Formalizes the recursive Quantum DVR Oracle construction from Section 3 (`sec:DVRoracle-rec`,
`sec:DVRoracle-QROM`, `sec:DVRoracle-compare`) and the quantum arithmetic analysis from
Appendix C (`sec:appendixC`) of arXiv:2504.15841.

## Main definitions

- `gammaAscAux`, `gammaDescAux`: ascending and descending recurrence rescaling factors `γ_q`
  eliminating the `C_q` multiplier (`eq:gamma`, `main.tex:238-245`).
- `qHat`, `qCheck`: segment recursion column index maps (`main.tex:255-269`).
- `permUnitary`: permutation matrix unitary in `Matrix.unitaryGroup α ℂ` induced by any
  bijection `σ : Equiv.Perm α`.
- `recursiveOraclePerm`, `recursiveOracleUnitary`, `cleanDVROracleUnitary`: unitary
  implementation of the segmented recursive DVR oracle (`eq:DVRoracle-eq`, `eq:uinit`,
  `eq:uc-unitaries1`, `eq:uc-unitaries2`).
- `dvrXorOracle`: bit-level `Cslib.Quantum.xorQuery` realization on `Qubits (2 * n + m)`.
- `shiftAdderUnitary`, `shiftAddMultUnitary`: controlled-adder quantum multiplication circuit
  from Appendix C (`main.tex:648-655`).
- `costUc`, `costRec`, `costODVR`, `lksVolume`, `recVolume`: exact Toffoli-gate and quantum
  volume formulas from Section 3.1–3.3 and Table 1.

## Main results

- `gammaAscAux_eq_inv_prod`, `rescaledAsc_recurrence`: ascending product formula (`eq:gamma`)
  and rescaled recurrence (`eq:recursion'`, top).
- `gammaDescAux_eq_prod`, `rescaledDesc_recurrence`: descending recurrence and repaired product
  formula (`eq:recursion'`, bottom), plus `sourceNote_desc_scaling_product_counterexample`
  refuting the literal endpoint `C_i` in `main.tex:245`.
- `recursiveOracleUnitary_eval_ket` & `cleanDVROracleUnitary_eval_ket`: exact unitary
  correctness of the recursive quantum DVR oracle for every segment and column parity.
- `shiftAddMultUnitary_eval_ket`: exact correctness of quantum shift-and-add multiplication.
- `truncated_mult_not_unitary`: proof of the Appendix C unitarity/injectivity obstruction for
  truncated scaling `a ↦ ⌊x a⌋` when `0 ≤ x < 1` (`main.tex:658-662`).
- `costUc_eq`, `costODVR_repaired_eq`, `sourceNote_costODVR_expanded_counterexample`,
  `recVolume_lt_lksVolume_iff`: exact gate-count and quantum volume comparisons.
-/

public section

namespace Papers.arxiv_2504_15841

open BigOperators Matrix Cslib.Quantum

/-! ### Part 1: Rescaled Ascending and Descending Three-Term Recurrences -/

section RescaledRecurrence

/-- Ascending scaling factors `γ_{qMid - 1 + d}` (`eq:gamma`, `main.tex:238-244`), with initial
values `γ_{qMid - 1} = 1` (`d = 0`) and `γ_{qMid} = 1` (`d = 1`), and recurrence
`γ_{qMid - 1 + (d + 2)} = γ_{qMid - 1 + d} * C_{qMid - 1 + d}⁻¹`. -/
noncomputable def gammaAscAux (qMid : ℕ) (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | d + 2 => gammaAscAux qMid C d * (C (qMid - 1 + d))⁻¹

/-- Descending scaling factors `γ_{qMid - d}` (`main.tex:238, 245`), with initial values
`γ_{qMid} = 1` (`d = 0`) and `γ_{qMid - 1} = 1` (`d = 1`), and recurrence
`γ_{qMid - (d + 2)} = γ_{qMid - d} * C_{qMid - (d + 2)}`. -/
def gammaDescAux (qMid : ℕ) (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | d + 2 => gammaDescAux qMid C d * C (qMid - (d + 2))

/-- Base value `d = 0` of `gammaAscAux`. -/
@[simp]
theorem gammaAscAux_zero (qMid : ℕ) (C : ℕ → ℝ) : gammaAscAux qMid C 0 = 1 := by rfl

/-- Base value `d = 1` of `gammaAscAux`. -/
@[simp]
theorem gammaAscAux_one (qMid : ℕ) (C : ℕ → ℝ) : gammaAscAux qMid C 1 = 1 := by rfl

/-- Recurrence step of `gammaAscAux`. -/
@[simp]
theorem gammaAscAux_add_two (qMid : ℕ) (C : ℕ → ℝ) (d : ℕ) :
    gammaAscAux qMid C (d + 2) = gammaAscAux qMid C d * (C (qMid - 1 + d))⁻¹ := by rfl

/-- Base value `d = 0` of `gammaDescAux`. -/
@[simp]
theorem gammaDescAux_zero (qMid : ℕ) (C : ℕ → ℝ) : gammaDescAux qMid C 0 = 1 := by rfl

/-- Base value `d = 1` of `gammaDescAux`. -/
@[simp]
theorem gammaDescAux_one (qMid : ℕ) (C : ℕ → ℝ) : gammaDescAux qMid C 1 = 1 := by rfl

/-- Recurrence step of `gammaDescAux`. -/
@[simp]
theorem gammaDescAux_add_two (qMid : ℕ) (C : ℕ → ℝ) (d : ℕ) :
    gammaDescAux qMid C (d + 2) = gammaDescAux qMid C d * C (qMid - (d + 2)) := by rfl

/-- Nonvanishing of `gammaAscAux` when all `C_k ≠ 0`. -/
theorem gammaAscAux_ne_zero (qMid : ℕ) (C : ℕ → ℝ) (hC : ∀ k, C k ≠ 0) :
    ∀ d, gammaAscAux qMid C d ≠ 0
  | 0 => one_ne_zero
  | 1 => one_ne_zero
  | d + 2 => mul_ne_zero (gammaAscAux_ne_zero qMid C hC d) (inv_ne_zero (hC _))

/-- Nonvanishing of `gammaDescAux` when all `C_k ≠ 0`. -/
theorem gammaDescAux_ne_zero (qMid : ℕ) (C : ℕ → ℝ) (hC : ∀ k, C k ≠ 0) :
    ∀ d, gammaDescAux qMid C d ≠ 0
  | 0 => one_ne_zero
  | 1 => one_ne_zero
  | d + 2 => mul_ne_zero (gammaDescAux_ne_zero qMid C hC d) (hC _)

/-- Exact ascending product formula (`eq:gamma`, `main.tex:241`):
`γ_{qMid - 1 + d} = (∏_{j < d / 2} C_{qMid - 1 + (d % 2) + 2 j})⁻¹`. -/
theorem gammaAscAux_eq_inv_prod (qMid : ℕ) (C : ℕ → ℝ) :
    ∀ d, gammaAscAux qMid C d =
      (∏ j ∈ Finset.range (d / 2), C (qMid - 1 + d % 2 + 2 * j))⁻¹
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    rw [gammaAscAux_add_two, gammaAscAux_eq_inv_prod qMid C d]
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    have hmod : (d + 2) % 2 = d % 2 := by omega
    have hind : qMid - 1 + d % 2 + 2 * (d / 2) = qMid - 1 + d := by omega
    rw [hdiv, hmod, Finset.prod_range_succ, mul_inv, hind]

/-- Exact descending product formula (repairing the upper endpoint in `main.tex:245` from `C_i` to
`C_{i - 2}`): for `d ≤ qMid`, `γ_{qMid - d} = ∏_{j < d / 2} C_{qMid - d + 2 j}`. -/
theorem gammaDescAux_eq_prod (qMid : ℕ) (C : ℕ → ℝ) :
    ∀ d, d ≤ qMid →
      gammaDescAux qMid C d = ∏ j ∈ Finset.range (d / 2), C (qMid - d + 2 * j)
  | 0, _ => by simp
  | 1, _ => by simp
  | d + 2, hd => by
    rw [gammaDescAux_add_two, gammaDescAux_eq_prod qMid C d (by omega)]
    have hdiv : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hdiv, Finset.prod_range_succ']
    simp only [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    omega

/-- Source note counterexample (`main.tex:245`): for `qMid = 4`, `q = 2` (`k = 1`, parity-matched
midpoint `i = 4`), and constant `C_n = 2`, the descending recurrence `γ_q = γ_{q+2} C_q` with
`γ_4 = 1` gives `γ_2 = 2`, whereas the expanded product `C_2 * C_4` ending at `C_i = C_4` equals
`4 ≠ 2`. -/
theorem sourceNote_desc_scaling_product_counterexample :
    let C : ℕ → ℝ := fun _ ↦ 2
    gammaDescAux 4 C 2 = 2 ∧ C 2 * C 4 = 4 ∧ gammaDescAux 4 C 2 ≠ C 2 * C 4 := by
  norm_num [gammaDescAux]

/-- Ascending rescaled recurrence (`eq:recursion'` top, `main.tex:234`):
if `T (q + 2) = (A q + B q * x) * T (q + 1) + C q * T q` and `C q ≠ 0`, then the rescaled sequence
`T'_d = γ_d T_{qMid - 1 + d}` satisfies `T'_{d + 2} = (A'_d + B'_d x) T'_{d + 1} + T'_d` with
`(A'_d, B'_d) = (γ_{d + 2} / γ_{d + 1}) (A_{qMid - 1 + d}, B_{qMid - 1 + d})`. -/
theorem rescaledAsc_recurrence (qMid : ℕ) (A B C T : ℕ → ℝ) (x : ℝ)
    (hC : ∀ k, C k ≠ 0)
    (hrec : ∀ q, T (q + 2) = (A q + B q * x) * T (q + 1) + C q * T q) (d : ℕ) :
    let γ := gammaAscAux qMid C
    let T' := fun k ↦ γ k * T (qMid - 1 + k)
    let A' := (γ (d + 2) / γ (d + 1)) * A (qMid - 1 + d)
    let B' := (γ (d + 2) / γ (d + 1)) * B (qMid - 1 + d)
    T' (d + 2) = (A' + B' * x) * T' (d + 1) + T' d := by
  intro γ T' A' B'
  have hγ1 : γ (d + 1) ≠ 0 := gammaAscAux_ne_zero qMid C hC (d + 1)
  have hCd : C (qMid - 1 + d) ≠ 0 := hC (qMid - 1 + d)
  have hidx1 : qMid - 1 + (d + 1) = (qMid - 1 + d) + 1 := by omega
  have hidx2 : qMid - 1 + (d + 2) = (qMid - 1 + d) + 2 := by omega
  simp only [T', A', B', hidx2, hidx1, hrec (qMid - 1 + d)]
  have hγ2 : γ (d + 2) = γ d * (C (qMid - 1 + d))⁻¹ := gammaAscAux_add_two qMid C d
  calc γ (d + 2) * ((A (qMid - 1 + d) + B (qMid - 1 + d) * x) * T (qMid - 1 + d + 1) +
        C (qMid - 1 + d) * T (qMid - 1 + d))
      = γ (d + 2) * (A (qMid - 1 + d) + B (qMid - 1 + d) * x) * T (qMid - 1 + d + 1) +
          (γ d * (C (qMid - 1 + d))⁻¹ * C (qMid - 1 + d)) * T (qMid - 1 + d) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hγ2]
    _ = (γ (d + 2) / γ (d + 1) * A (qMid - 1 + d) +
          γ (d + 2) / γ (d + 1) * B (qMid - 1 + d) * x) *
          (γ (d + 1) * T (qMid - 1 + d + 1)) + γ d * T (qMid - 1 + d) := by
        field_simp [hγ1, hCd]

/-- Descending rescaled recurrence (`eq:recursion'` bottom, `main.tex:235, 245`):
for `d + 2 ≤ qMid`, the rescaled sequence `T'_d = γ_d T_{qMid - d}` satisfies
`T'_{d + 2} = (A'_d + B'_d x) T'_{d + 1} + T'_d` with
`(A'_d, B'_d) = -(γ_d / γ_{d + 1}) (A_{qMid - (d + 2)}, B_{qMid - (d + 2)})`. -/
theorem rescaledDesc_recurrence (qMid : ℕ) (A B C T : ℕ → ℝ) (x : ℝ)
    (hC : ∀ k, C k ≠ 0)
    (hrec : ∀ q, T (q + 2) = (A q + B q * x) * T (q + 1) + C q * T q)
    {d : ℕ} (hd : d + 2 ≤ qMid) :
    let γ := gammaDescAux qMid C
    let T' := fun k ↦ γ k * T (qMid - k)
    let A' := -(γ d / γ (d + 1)) * A (qMid - (d + 2))
    let B' := -(γ d / γ (d + 1)) * B (qMid - (d + 2))
    T' (d + 2) = (A' + B' * x) * T' (d + 1) + T' d := by
  intro γ T' A' B'
  have hγ1 : γ (d + 1) ≠ 0 := gammaDescAux_ne_zero qMid C hC (d + 1)
  have hq1 : qMid - (d + 2) + 1 = qMid - (d + 1) := by omega
  have hq2 : qMid - (d + 2) + 2 = qMid - d := by omega
  have hr := hrec (qMid - (d + 2))
  rw [hq1, hq2] at hr
  have hsolve : C (qMid - (d + 2)) * T (qMid - (d + 2)) =
      T (qMid - d) - (A (qMid - (d + 2)) + B (qMid - (d + 2)) * x) * T (qMid - (d + 1)) := by
    linarith
  simp only [T', A', B']
  have hγ2 : γ (d + 2) = γ d * C (qMid - (d + 2)) := gammaDescAux_add_two qMid C d
  rw [hγ2, mul_assoc, hsolve]
  field_simp [hγ1]
  ring

end RescaledRecurrence

/-! ### Part 2: Permutation Unitaries & Recursive Quantum DVR Oracle Circuit -/

section QuantumDVROracle

/-- Unitary matrix in `Matrix.unitaryGroup α ℂ` induced by a bijection `σ : Equiv.Perm α`. -/
def permUnitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Matrix.unitaryGroup α ℂ :=
  ⟨Matrix.of fun y x ↦ if y = σ x then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ k : α,
        star (if k = σ i then (1 : ℂ) else 0) * (if k = σ j then (1 : ℂ) else 0) =
          if k = σ i then (if σ i = σ j then 1 else 0) else 0 := by
      intro k
      by_cases h1 : k = σ i
      · subst h1
        by_cases h2 : σ i = σ j <;> simp [h2]
      · simp [h1]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq', σ.injective.eq_iff]⟩

/-- Entry formula for `permUnitary σ`. -/
@[simp]
theorem permUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (y x : α) :
    (permUnitary σ : Matrix α α ℂ) y x = if y = σ x then (1 : ℂ) else 0 := by
  rfl

/-- Action of `permUnitary σ` on a computational basis ket `Cslib.Quantum.ket x`. -/
theorem permUnitary_eval_ket {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x : α) :
    Cslib.Quantum.unitaryEquiv (permUnitary σ) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (σ x) := by
  apply PiLp.ext
  intro y
  simp only [Cslib.Quantum.unitaryEquiv_apply, permUnitary, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Composition of permutation unitaries corresponds to composition of permutations. -/
theorem permUnitary_trans {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    permUnitary (σ.trans τ) = permUnitary τ * permUnitary σ := by
  apply Subtype.ext
  ext y x
  simp only [permUnitary, Submonoid.coe_mul, Matrix.mul_apply, Matrix.of_apply,
    Equiv.trans_apply]
  rw [Finset.sum_eq_single (σ x)]
  · simp only [ite_true, mul_one]
    rfl
  · intro z _ hzx
    simp [hzx]
  · intro hx
    exact absurd (Finset.mem_univ (σ x)) hx

/-- Inverse of a permutation unitary corresponds to the inverse permutation. -/
theorem permUnitary_symm {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    permUnitary σ.symm = star (permUnitary σ) := by
  apply Subtype.ext
  ext y x
  have hstar : ((star (permUnitary σ) : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) y x =
      star ((permUnitary σ : Matrix α α ℂ) x y) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  rw [hstar]
  simp only [permUnitary, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · simp
  · exact absurd (by rw [h1, σ.apply_symm_apply]) h2
  · exact absurd (by rw [h3, σ.symm_apply_apply]) h1
  · simp

/-- Ascending/descending column index map `q̂(v₀, w, c)` (`main.tex:255-261`). -/
def qHat (F : ℕ) (v₀ : Bool) (w c : ℕ) : ℕ :=
  if v₀ then w * F + F / 2 + 2 * c else w * F + F / 2 - 1 - 2 * c

/-- Ascending/descending column index map `q̌(v₀, w, c)` (`main.tex:263-269`). -/
def qCheck (F : ℕ) (v₀ : Bool) (w c : ℕ) : ℕ :=
  if v₀ then w * F + F / 2 + 2 * c + 1 else w * F + F / 2 - 2 - 2 * c

/-- Segment direction bit `v₀`: `true` iff `v ≥ F / 2` (ascending half of the segment). -/
def segDirBit (F v : ℕ) : Bool :=
  decide (F / 2 ≤ v)

/-- Distance `k` of `v` from the segment midpoint pair `{F/2 - 1, F/2}`:
`k = v - F/2` if `v ≥ F/2` (ascending), else `k = F/2 - 1 - v` (descending). -/
def segStepDist (F v : ℕ) : ℕ :=
  if F / 2 ≤ v then v - F / 2 else F / 2 - 1 - v

/-- Pair-iteration count `v' = ⌊k / 2⌋` controlling the loop `v' ≥ c` (`main.tex:284`). -/
def segPairIdx (F v : ℕ) : ℕ :=
  segStepDist F v / 2

/-- Least-significant bit `v_{f-1}` of `v` (`true` iff `v` is odd). -/
def segLsb (v : ℕ) : Bool :=
  decide (v % 2 = 1)

/-- Elementary reversible affine-update permutation on the `(g, u)` register pair:
updating `u ↦ u + coeff * g` (when `updateU = true`) or `g ↦ g + coeff * u`
(when `updateU = false`). -/
def affineUpdatePerm {R : Type*} [Ring R] (updateU : Bool) (coeff : R) :
    Equiv.Perm (R × R) :=
  if updateU then
    { toFun := fun s ↦ (s.1, s.2 + coeff * s.1)
      invFun := fun s ↦ (s.1, s.2 - coeff * s.1)
      left_inv := fun ⟨g, u⟩ ↦ by simp
      right_inv := fun ⟨g, u⟩ ↦ by simp }
  else
    { toFun := fun s ↦ (s.1 + coeff * s.2, s.2)
      invFun := fun s ↦ (s.1 - coeff * s.2, s.2)
      left_inv := fun ⟨g, u⟩ ↦ by simp
      right_inv := fun ⟨g, u⟩ ↦ by simp }

private theorem affineUpdatePerm_true {R : Type*} [Ring R] (coeff g u : R) :
    affineUpdatePerm true coeff (g, u) = (g, u + coeff * g) := by
  simp [affineUpdatePerm]

private theorem affineUpdatePerm_false {R : Type*} [Ring R] (coeff g u : R) :
    affineUpdatePerm false coeff (g, u) = (g + coeff * u, u) := by
  simp [affineUpdatePerm]

/-- Reversible conditional swap permutation on `(g, u)`. -/
def condSwapPerm {R : Type*} (b : Bool) : Equiv.Perm (R × R) :=
  if b then Equiv.prodComm R R else Equiv.refl (R × R)

private theorem condSwapPerm_true {R : Type*} (g u : R) :
    condSwapPerm true (g, u) = (u, g) := by
  simp [condSwapPerm]

private theorem condSwapPerm_false {R : Type*} (g u : R) :
    condSwapPerm false (g, u) = (g, u) := by
  simp [condSwapPerm]

/-- Reversible state of the segmented recursive DVR oracle (`p, q, x, g, u`), acting over any
commutative ring `R` (e.g. `ZMod (2 ^ m)` for finite `m`-bit registers or `ℝ` for exact
arithmetic). -/
abbrev OracleState (N : ℕ) (R : Type*) := Fin N × Fin N × R × R × R

/-- Segment initialization permutation `U_init` (`eq:uinit`, `main.tex:141`):
loads `x_p`, `T_{p, q̃ - 1}`, and `T_{p, q̃}` into the three arithmetic registers. -/
def uInitPerm {N : ℕ} {R : Type*} [AddGroup R] (F : ℕ)
    (xNode : Fin N → R) (T : Fin N → ℕ → R) : Equiv.Perm (OracleState N R) where
  toFun s :=
    let p := s.1
    let q := s.2.1
    let w := q.1 / F
    let qMid := w * F + F / 2
    (p, q, s.2.2.1 + xNode p, s.2.2.2.1 + T p (qMid - 1), s.2.2.2.2 + T p qMid)
  invFun s :=
    let p := s.1
    let q := s.2.1
    let w := q.1 / F
    let qMid := w * F + F / 2
    (p, q, s.2.2.1 - xNode p, s.2.2.2.1 - T p (qMid - 1), s.2.2.2.2 - T p qMid)
  left_inv := fun ⟨p, q, x, g, u⟩ ↦ by simp
  right_inv := fun ⟨p, q, x, g, u⟩ ↦ by simp

/-- Lift a `(q, x)`-controlled permutation of `(g, u)` to `OracleState N R`. -/
def liftRegPerm {N : ℕ} {R : Type*} (step : Fin N → R → Equiv.Perm (R × R)) :
    Equiv.Perm (OracleState N R) where
  toFun s :=
    let gu := step s.2.1 s.2.2.1 (s.2.2.2.1, s.2.2.2.2)
    (s.1, s.2.1, s.2.2.1, gu.1, gu.2)
  invFun s :=
    let gu := (step s.2.1 s.2.2.1).symm (s.2.2.2.1, s.2.2.2.2)
    (s.1, s.2.1, s.2.2.1, gu.1, gu.2)
  left_inv := fun ⟨p, q, x, g, u⟩ ↦ by simp
  right_inv := fun ⟨p, q, x, g, u⟩ ↦ by simp

/-- Initial direction-controlled SWAP (`main.tex:182, 189`): swaps `(g, u)` when `v₀ = true`. -/
def cSwapDirPerm {N : ℕ} {R : Type*} (F : ℕ) : Equiv.Perm (OracleState N R) :=
  liftRegPerm fun q _ ↦ condSwapPerm (segDirBit F (q.1 % F))

/-- First recursive step `U₁` (`main.tex:193`): computes the distance-1 scaled entry into `u`. -/
def uOnePerm {N : ℕ} {R : Type*} [Ring R] (F : ℕ)
    (A' B' : ℕ → R) : Equiv.Perm (OracleState N R) :=
  liftRegPerm fun q x ↦
    let v := q.1 % F
    let w := q.1 / F
    let q₁ := qCheck F (segDirBit F v) w 0
    affineUpdatePerm true (A' q₁ + B' q₁ * x)

/-- Even recursive iteration unitary `U_{2c}` (`eq:uc-unitaries1`, `main.tex:247-249`),
controlled on `v' ≥ c`. -/
def uEvenPerm {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R) (c : ℕ) :
    Equiv.Perm (OracleState N R) :=
  liftRegPerm fun q x ↦
    let v := q.1 % F
    let w := q.1 / F
    if c ≤ segPairIdx F v then
      let qh := qHat F (segDirBit F v) w c
      affineUpdatePerm false (A' qh + B' qh * x)
    else
      Equiv.refl (R × R)

/-- Odd recursive iteration unitary `U_{2c+1}` (`eq:uc-unitaries2`, `main.tex:251-253`), controlled
on `v' ≥ c`. -/
def uOddPerm {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R) (c : ℕ) :
    Equiv.Perm (OracleState N R) :=
  liftRegPerm fun q x ↦
    let v := q.1 % F
    let w := q.1 / F
    if c ≤ segPairIdx F v then
      let qc := qCheck F (segDirBit F v) w c
      affineUpdatePerm true (A' qc + B' qc * x)
    else
      Equiv.refl (R × R)

/-- Final parity-routing controlled SWAP (`main.tex:182, 194`): moves `T'_{p, q}` into register `g`
regardless of segment half `v₀` or column parity `v_{f-1}`. -/
def cSwapOutPerm {N : ℕ} {R : Type*} (F : ℕ) : Equiv.Perm (OracleState N R) :=
  liftRegPerm fun q _ ↦
    let v := q.1 % F
    condSwapPerm (segDirBit F v == segLsb v)

/-- Final scaling permutation multiplying register `g` by the unit `γ_q⁻¹`
(`main.tex:199, 284`). -/
def gammaInvScalePerm {N : ℕ} {R : Type*} [CommRing R] (γ : ℕ → Rˣ) :
    Equiv.Perm (OracleState N R) where
  toFun s := (s.1, s.2.1, s.2.2.1, (((γ s.2.1.1)⁻¹ : Rˣ) : R) * s.2.2.2.1, s.2.2.2.2)
  invFun s := (s.1, s.2.1, s.2.2.1, (γ s.2.1.1 : R) * s.2.2.2.1, s.2.2.2.2)
  left_inv := fun ⟨p, q, x, g, u⟩ ↦ by simp [← mul_assoc]
  right_inv := fun ⟨p, q, x, g, u⟩ ↦ by simp [← mul_assoc]

/-- Recursive loop permutation applying `U_{2c}` then `U_{2c+1}` for `c = 1, ..., L`. -/
def recLoopPerm {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R) :
    ℕ → Equiv.Perm (OracleState N R)
  | 0 => Equiv.refl _
  | L + 1 => (recLoopPerm F A' B' L).trans
      ((uEvenPerm F A' B' (L + 1)).trans (uOddPerm F A' B' (L + 1)))

/-- Full recursive DVR oracle permutation (`main.tex:181-269`):
`U_init → cSwapDir → U₁ → loop(c = 1 .. F/4 - 1) → cSwapOut → γ_q⁻¹`. -/
def recursiveOraclePerm {N : ℕ} {R : Type*} [CommRing R] (F : ℕ)
    (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ) :
    Equiv.Perm (OracleState N R) :=
  (uInitPerm F xNode T).trans <|
    (cSwapDirPerm F).trans <|
      (uOnePerm F A' B').trans <|
        (recLoopPerm F A' B' (F / 4 - 1)).trans <|
          (cSwapOutPerm F).trans (gammaInvScalePerm γ)

private theorem uEvenPerm_apply_of_le {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R)
    (c : ℕ) (p q : Fin N) (x g u : R) (hc : c ≤ segPairIdx F (q.1 % F)) :
    uEvenPerm F A' B' c (p, q, x, g, u) =
      (p, q, x,
        g + (A' (qHat F (segDirBit F (q.1 % F)) (q.1 / F) c) +
              B' (qHat F (segDirBit F (q.1 % F)) (q.1 / F) c) * x) * u,
        u) := by
  simp [uEvenPerm, liftRegPerm, hc, affineUpdatePerm_false]

private theorem uOddPerm_apply_of_le {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R)
    (c : ℕ) (p q : Fin N) (x g u : R) (hc : c ≤ segPairIdx F (q.1 % F)) :
    uOddPerm F A' B' c (p, q, x, g, u) =
      (p, q, x,
        g,
        u + (A' (qCheck F (segDirBit F (q.1 % F)) (q.1 / F) c) +
              B' (qCheck F (segDirBit F (q.1 % F)) (q.1 / F) c) * x) * g) := by
  simp [uOddPerm, liftRegPerm, hc, affineUpdatePerm_true]

private theorem uEvenPerm_apply_of_not_le {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R)
    (c : ℕ) (p q : Fin N) (x g u : R) (hc : ¬c ≤ segPairIdx F (q.1 % F)) :
    uEvenPerm F A' B' c (p, q, x, g, u) = (p, q, x, g, u) := by
  simp [uEvenPerm, liftRegPerm, hc]

private theorem uOddPerm_apply_of_not_le {N : ℕ} {R : Type*} [Ring R] (F : ℕ) (A' B' : ℕ → R)
    (c : ℕ) (p q : Fin N) (x g u : R) (hc : ¬c ≤ segPairIdx F (q.1 % F)) :
    uOddPerm F A' B' c (p, q, x, g, u) = (p, q, x, g, u) := by
  simp [uOddPerm, liftRegPerm, hc]

/-- Loop invariant for `recLoopPerm`: after `L` iterations `(c = 1, ..., L)` starting from
`(T'(q̂(0)), T'(q̌(0)))`, the registers hold `(T'(q̂(r)), T'(q̌(r)))` where `r = min L v'`. -/
private theorem recLoopPerm_invariant {N : ℕ} {R : Type*} [Ring R]
    (F : ℕ) (hF4 : 4 ∣ F) (hFpos : 0 < F)
    (xNode : Fin N → R) (A' B' : ℕ → R) (T' : Fin N → ℕ → R)
    (hAsc : ∀ p w k, 1 ≤ k → k < F / 2 →
      T' p (w * F + F / 2 + k) =
        (A' (w * F + F / 2 + k) + B' (w * F + F / 2 + k) * xNode p) *
          T' p (w * F + F / 2 + k - 1) +
        T' p (w * F + F / 2 + k - 2))
    (hDesc : ∀ p w k, 1 ≤ k → k < F / 2 →
      T' p (w * F + F / 2 - 1 - k) =
        (A' (w * F + F / 2 - 1 - k) + B' (w * F + F / 2 - 1 - k) * xNode p) *
          T' p (w * F + F / 2 - k) +
        T' p (w * F + F / 2 + 1 - k))
    (p q : Fin N) (L : ℕ) (hL : L ≤ F / 4 - 1) :
    recLoopPerm F A' B' L
        (p, q, xNode p,
          T' p (qHat F (segDirBit F (q.1 % F)) (q.1 / F) 0),
          T' p (qCheck F (segDirBit F (q.1 % F)) (q.1 / F) 0)) =
      (p, q, xNode p,
        T' p (qHat F (segDirBit F (q.1 % F)) (q.1 / F) (min L (segPairIdx F (q.1 % F)))),
        T' p (qCheck F (segDirBit F (q.1 % F)) (q.1 / F) (min L (segPairIdx F (q.1 % F))))) := by
  induction L with
  | zero =>
    simp [recLoopPerm]
  | succ L ih =>
    have hprev := ih (by omega)
    simp only [recLoopPerm, Equiv.trans_apply]
    rw [hprev]
    set v := q.1 % F
    set w := q.1 / F
    set v₀ := segDirBit F v
    by_cases hcond : L + 1 ≤ segPairIdx F v
    · have hminL : min L (segPairIdx F v) = L := by omega
      have hminS : min (L + 1) (segPairIdx F v) = L + 1 := by omega
      rw [hminL, hminS, uEvenPerm_apply_of_le F A' B' (L + 1) p q (xNode p) _ _ hcond,
        uOddPerm_apply_of_le F A' B' (L + 1) p q (xNode p) _ _ hcond]
      have h2L2 : 2 * (L + 1) < F / 2 := by omega
      have h2L3 : 2 * (L + 1) + 1 < F / 2 := by omega
      cases hv₀ : v₀
      · have hv₀' : segDirBit F (q.1 % F) = false := hv₀
        have hstepE :
            T' p (qHat F false w L) +
              (A' (qHat F false w (L + 1)) + B' (qHat F false w (L + 1)) * xNode p) *
                T' p (qCheck F false w L) =
              T' p (qHat F false w (L + 1)) := by
          have hd := hDesc p w (2 * (L + 1)) (by omega) h2L2
          have h1 : w * F + F / 2 - 1 - 2 * (L + 1) = qHat F false w (L + 1) := by simp [qHat]
          have h2 : w * F + F / 2 - 2 * (L + 1) = qCheck F false w L := by simp [qCheck]; omega
          have h3 : w * F + F / 2 + 1 - 2 * (L + 1) = qHat F false w L := by simp [qHat]; omega
          rw [h1, h2, h3] at hd
          rw [hd, add_comm]
        have hstepO :
            T' p (qCheck F false w L) +
              (A' (qCheck F false w (L + 1)) + B' (qCheck F false w (L + 1)) * xNode p) *
                T' p (qHat F false w (L + 1)) =
              T' p (qCheck F false w (L + 1)) := by
          have hd := hDesc p w (2 * (L + 1) + 1) (by omega) h2L3
          have h1 : w * F + F / 2 - 1 - (2 * (L + 1) + 1) = qCheck F false w (L + 1) := by
            simp [qCheck]; omega
          have h2 : w * F + F / 2 - (2 * (L + 1) + 1) = qHat F false w (L + 1) := by
            simp [qHat]; omega
          have h3 : w * F + F / 2 + 1 - (2 * (L + 1) + 1) = qCheck F false w L := by
            simp [qCheck]; omega
          rw [h1, h2, h3] at hd
          rw [hd, add_comm]
        rw [hv₀']
        change (p, q, xNode p,
          T' p (qHat F false w L) +
            (A' (qHat F false w (L + 1)) + B' (qHat F false w (L + 1)) * xNode p) *
              T' p (qCheck F false w L),
          T' p (qCheck F false w L) +
            (A' (qCheck F false w (L + 1)) + B' (qCheck F false w (L + 1)) * xNode p) *
              (T' p (qHat F false w L) +
                (A' (qHat F false w (L + 1)) + B' (qHat F false w (L + 1)) * xNode p) *
                  T' p (qCheck F false w L))) = _
        rw [hstepE, hstepO]
      · have hv₀' : segDirBit F (q.1 % F) = true := hv₀
        have hstepE :
            T' p (qHat F true w L) +
              (A' (qHat F true w (L + 1)) + B' (qHat F true w (L + 1)) * xNode p) *
                T' p (qCheck F true w L) =
              T' p (qHat F true w (L + 1)) := by
          have ha := hAsc p w (2 * (L + 1)) (by omega) h2L2
          have h1 : w * F + F / 2 + 2 * (L + 1) = qHat F true w (L + 1) := by simp [qHat]
          have h2 : w * F + F / 2 + 2 * (L + 1) - 1 = qCheck F true w L := by simp [qCheck]; omega
          have h3 : w * F + F / 2 + 2 * (L + 1) - 2 = qHat F true w L := by simp [qHat]; omega
          rw [h2, h3, h1] at ha
          rw [ha, add_comm]
        have hstepO :
            T' p (qCheck F true w L) +
              (A' (qCheck F true w (L + 1)) + B' (qCheck F true w (L + 1)) * xNode p) *
                T' p (qHat F true w (L + 1)) =
              T' p (qCheck F true w (L + 1)) := by
          have ha := hAsc p w (2 * (L + 1) + 1) (by omega) h2L3
          have h1 : w * F + F / 2 + (2 * (L + 1) + 1) = qCheck F true w (L + 1) := by
            simp [qCheck]; omega
          have h2 : w * F + F / 2 + (2 * (L + 1) + 1) - 1 = qHat F true w (L + 1) := by
            simp [qHat]
          have h3 : w * F + F / 2 + (2 * (L + 1) + 1) - 2 = qCheck F true w L := by
            simp [qCheck]; omega
          rw [h2, h3, h1] at ha
          rw [ha, add_comm]
        rw [hv₀']
        change (p, q, xNode p,
          T' p (qHat F true w L) +
            (A' (qHat F true w (L + 1)) + B' (qHat F true w (L + 1)) * xNode p) *
              T' p (qCheck F true w L),
          T' p (qCheck F true w L) +
            (A' (qCheck F true w (L + 1)) + B' (qCheck F true w (L + 1)) * xNode p) *
              (T' p (qHat F true w L) +
                (A' (qHat F true w (L + 1)) + B' (qHat F true w (L + 1)) * xNode p) *
                  T' p (qCheck F true w L))) = _
        rw [hstepE, hstepO]
    · have hminEq : min L (segPairIdx F v) = min (L + 1) (segPairIdx F v) := by omega
      rw [hminEq, uEvenPerm_apply_of_not_le F A' B' (L + 1) p q (xNode p) _ _ hcond,
        uOddPerm_apply_of_not_le F A' B' (L + 1) p q (xNode p) _ _ hcond]

/-- Exact algebraic correctness of `recursiveOraclePerm` (`main.tex:181-269`): starting from
`(p, q, 0, 0, 0)`, the recursive oracle circuit computes `(p, q, x_p, T p q.1, companion)` in
register `g` for every row `p`, column `q`, and segmentation parameter `F` with `4 ∣ F`, `0 < F`.
-/
theorem recursiveOraclePerm_correct {N : ℕ} {R : Type*} [CommRing R]
    (F : ℕ) (hF4 : 4 ∣ F) (hFpos : 0 < F)
    (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ)
    (hγInit : ∀ w, (γ (w * F + F / 2 - 1) : R) = 1 ∧ (γ (w * F + F / 2) : R) = 1)
    (hAsc : ∀ p w k, 1 ≤ k → k < F / 2 →
      (γ (w * F + F / 2 + k) : R) * T p (w * F + F / 2 + k) =
        (A' (w * F + F / 2 + k) + B' (w * F + F / 2 + k) * xNode p) *
          ((γ (w * F + F / 2 + k - 1) : R) * T p (w * F + F / 2 + k - 1)) +
        (γ (w * F + F / 2 + k - 2) : R) * T p (w * F + F / 2 + k - 2))
    (hDesc : ∀ p w k, 1 ≤ k → k < F / 2 →
      (γ (w * F + F / 2 - 1 - k) : R) * T p (w * F + F / 2 - 1 - k) =
        (A' (w * F + F / 2 - 1 - k) + B' (w * F + F / 2 - 1 - k) * xNode p) *
          ((γ (w * F + F / 2 - k) : R) * T p (w * F + F / 2 - k)) +
        (γ (w * F + F / 2 + 1 - k) : R) * T p (w * F + F / 2 + 1 - k))
    (p q : Fin N) :
    let out := recursiveOraclePerm F xNode T A' B' γ (p, q, 0, 0, 0)
    out.1 = p ∧ out.2.1 = q ∧ out.2.2.1 = xNode p ∧ out.2.2.2.1 = T p q.1 := by
  set T' : Fin N → ℕ → R := fun p k ↦ (γ k : R) * T p k
  set w := q.1 / F
  set v := q.1 % F
  set v₀ := segDirBit F v
  have hv_lt : v < F := Nat.mod_lt q.1 hFpos
  have hqwv : w * F + v = q.1 := by
    rw [mul_comm]
    exact Nat.div_add_mod q.1 F
  have hT'Init : T' p (w * F + F / 2 - 1) = T p (w * F + F / 2 - 1) ∧
      T' p (w * F + F / 2) = T p (w * F + F / 2) := by
    simp [T', (hγInit w).1, (hγInit w).2]
  have hInitSwapOne :
      uOnePerm F A' B' (cSwapDirPerm F (uInitPerm F xNode T (p, q, 0, 0, 0))) =
        (p, q, xNode p, T' p (qHat F v₀ w 0), T' p (qCheck F v₀ w 0)) := by
    simp only [uInitPerm, cSwapDirPerm, uOnePerm, liftRegPerm, Equiv.coe_fn_mk, zero_add]
    change (p, q, xNode p,
      (affineUpdatePerm true
          (A' (qCheck F v₀ w 0) + B' (qCheck F v₀ w 0) * xNode p)
          (condSwapPerm v₀ (T p (w * F + F / 2 - 1), T p (w * F + F / 2)))).1,
      (affineUpdatePerm true
          (A' (qCheck F v₀ w 0) + B' (qCheck F v₀ w 0) * xNode p)
          (condSwapPerm v₀ (T p (w * F + F / 2 - 1), T p (w * F + F / 2)))).2) =
      (p, q, xNode p, T' p (qHat F v₀ w 0), T' p (qCheck F v₀ w 0))
    cases hv₀ : v₀
    · rw [condSwapPerm_false, affineUpdatePerm_true]
      have h1 : T' p (w * F + F / 2 - 2) =
          (A' (w * F + F / 2 - 2) + B' (w * F + F / 2 - 2) * xNode p) *
            T' p (w * F + F / 2 - 1) + T' p (w * F + F / 2) := by
        have hd := hDesc p w 1 (by omega) (by omega)
        have ha : w * F + F / 2 - 1 - 1 = w * F + F / 2 - 2 := by omega
        have hb : w * F + F / 2 + 1 - 1 = w * F + F / 2 := by omega
        rw [ha, hb] at hd
        exact hd
      simp only [qHat, qCheck, Bool.false_eq_true, ite_false, mul_zero, Nat.sub_zero]
      rw [← hT'Init.1, ← hT'Init.2]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
      dsimp only
      rw [h1, add_comm]
    · rw [condSwapPerm_true, affineUpdatePerm_true]
      have h1 : T' p (w * F + F / 2 + 1) =
          (A' (w * F + F / 2 + 1) + B' (w * F + F / 2 + 1) * xNode p) *
            T' p (w * F + F / 2) + T' p (w * F + F / 2 - 1) := by
        have ha := hAsc p w 1 (by omega) (by omega)
        have h1' : w * F + F / 2 + 1 - 1 = w * F + F / 2 := by omega
        have h2' : w * F + F / 2 + 1 - 2 = w * F + F / 2 - 1 := by omega
        rw [h1', h2'] at ha
        exact ha
      simp only [qHat, qCheck, ite_true, mul_zero, add_zero]
      rw [← hT'Init.1, ← hT'Init.2]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
      dsimp only
      rw [h1, add_comm]
  have hloop := recLoopPerm_invariant F hF4 hFpos xNode A' B' T' hAsc hDesc p q
    (F / 4 - 1) le_rfl
  have hpair_le : segPairIdx F v ≤ F / 4 - 1 := by
    simp only [segPairIdx, segStepDist]
    split_ifs <;> omega
  have hmin : min (F / 4 - 1) (segPairIdx F v) = segPairIdx F v := Nat.min_eq_right hpair_le
  rw [hmin] at hloop
  have hselect :
      (cSwapOutPerm F
        (p, q, xNode p, T' p (qHat F v₀ w (segPairIdx F v)),
          T' p (qCheck F v₀ w (segPairIdx F v)))).2.2.2.1 = T' p q.1 := by
    simp only [cSwapOutPerm, liftRegPerm, Equiv.coe_fn_mk]
    have hFmod : F % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp hF4
    have hF2even : (F / 2) % 2 = 0 := by omega
    by_cases hhalf : F / 2 ≤ v
    · have hv₀_true : v₀ = true := by simp [v₀, segDirBit, hhalf]
      by_cases hodd : v % 2 = 1
      · have hlsb : segLsb v = true := by simp [segLsb, hodd]
        have hcond : (segDirBit F v == segLsb v) = true := by simp [segDirBit, hhalf, hlsb]
        rw [hcond, condSwapPerm_true]
        dsimp only
        congr 1
        simp only [hv₀_true, qCheck, ite_true, segPairIdx, segStepDist, hhalf]
        have hv_eq : F / 2 + 2 * ((v - F / 2) / 2) + 1 = v := by omega
        linarith
      · have hlsb : segLsb v = false := by simp [segLsb, hodd]
        have hcond : (segDirBit F v == segLsb v) = false := by simp [segDirBit, hhalf, hlsb]
        rw [hcond, condSwapPerm_false]
        dsimp only
        congr 1
        simp only [hv₀_true, qHat, ite_true, segPairIdx, segStepDist, hhalf]
        have hv_eq : F / 2 + 2 * ((v - F / 2) / 2) = v := by omega
        linarith
    · have hv₀_false : v₀ = false := by simp [v₀, segDirBit, hhalf]
      by_cases hodd : v % 2 = 1
      · have hlsb : segLsb v = true := by simp [segLsb, hodd]
        have hcond : (segDirBit F v == segLsb v) = false := by simp [segDirBit, hhalf, hlsb]
        rw [hcond, condSwapPerm_false]
        dsimp only
        congr 1
        simp only [hv₀_false, qHat, Bool.false_eq_true, ite_false, segPairIdx, segStepDist, hhalf]
        have hv_eq : F / 2 - 1 - 2 * ((F / 2 - 1 - v) / 2) = v := by omega
        have hstep : w * F + F / 2 - 1 - 2 * ((F / 2 - 1 - v) / 2) =
            w * F + (F / 2 - 1 - 2 * ((F / 2 - 1 - v) / 2)) := by omega
        rw [hstep, hv_eq, hqwv]
      · have hlsb : segLsb v = false := by simp [segLsb, hodd]
        have hcond : (segDirBit F v == segLsb v) = true := by simp [segDirBit, hhalf, hlsb]
        rw [hcond, condSwapPerm_true]
        dsimp only
        congr 1
        simp only [hv₀_false, qCheck, Bool.false_eq_true, ite_false, segPairIdx, segStepDist, hhalf]
        have hv_eq : F / 2 - 2 - 2 * ((F / 2 - 1 - v) / 2) = v := by omega
        have hstep : w * F + F / 2 - 2 - 2 * ((F / 2 - 1 - v) / 2) =
            w * F + (F / 2 - 2 - 2 * ((F / 2 - 1 - v) / 2)) := by omega
        rw [hstep, hv_eq, hqwv]
  simp only [recursiveOraclePerm, Equiv.trans_apply]
  rw [hInitSwapOne, hloop]
  have h1 : (cSwapOutPerm F (p, q, xNode p, T' p (qHat F v₀ w (segPairIdx F v)),
      T' p (qCheck F v₀ w (segPairIdx F v)))).1 = p := rfl
  have h2 : (cSwapOutPerm F (p, q, xNode p, T' p (qHat F v₀ w (segPairIdx F v)),
      T' p (qCheck F v₀ w (segPairIdx F v)))).2.1 = q := rfl
  have h3 : (cSwapOutPerm F (p, q, xNode p, T' p (qHat F v₀ w (segPairIdx F v)),
      T' p (qCheck F v₀ w (segPairIdx F v)))).2.2.1 = xNode p := rfl
  simp only [gammaInvScalePerm, Equiv.coe_fn_mk]
  rw [h1, h2, h3, hselect]
  simp only [T', true_and]
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The unitary operator on `EuclideanSpace ℂ (OracleState N R)` implementing the recursive DVR
oracle over a finite commutative ring `R` (e.g. `ZMod (2 ^ m)`). -/
def recursiveOracleUnitary {N : ℕ} {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (F : ℕ) (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ) :
    Matrix.unitaryGroup (OracleState N R) ℂ :=
  permUnitary (recursiveOraclePerm F xNode T A' B' γ)

/-- Unitary correctness of `recursiveOracleUnitary` on computational basis states `ket`:
for every `(p, q)`, `U |p, q, 0, 0, 0⟩ = |p, q, x_p, T_{p, q}, companion⟩`. -/
theorem recursiveOracleUnitary_eval_ket {N : ℕ} {R : Type*}
    [CommRing R] [Fintype R] [DecidableEq R]
    (F : ℕ) (hF4 : 4 ∣ F) (hFpos : 0 < F)
    (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ)
    (hγInit : ∀ w, (γ (w * F + F / 2 - 1) : R) = 1 ∧ (γ (w * F + F / 2) : R) = 1)
    (hAsc : ∀ p w k, 1 ≤ k → k < F / 2 →
      (γ (w * F + F / 2 + k) : R) * T p (w * F + F / 2 + k) =
        (A' (w * F + F / 2 + k) + B' (w * F + F / 2 + k) * xNode p) *
          ((γ (w * F + F / 2 + k - 1) : R) * T p (w * F + F / 2 + k - 1)) +
        (γ (w * F + F / 2 + k - 2) : R) * T p (w * F + F / 2 + k - 2))
    (hDesc : ∀ p w k, 1 ≤ k → k < F / 2 →
      (γ (w * F + F / 2 - 1 - k) : R) * T p (w * F + F / 2 - 1 - k) =
        (A' (w * F + F / 2 - 1 - k) + B' (w * F + F / 2 - 1 - k) * xNode p) *
          ((γ (w * F + F / 2 - k) : R) * T p (w * F + F / 2 - k)) +
        (γ (w * F + F / 2 + 1 - k) : R) * T p (w * F + F / 2 + 1 - k))
    (p q : Fin N) :
    ∃ companion : R,
      Cslib.Quantum.unitaryEquiv
          (recursiveOracleUnitary F xNode T A' B' γ)
          (Cslib.Quantum.ket (p, q, (0 : R), (0 : R), (0 : R))) =
        Cslib.Quantum.ket (p, q, xNode p, T p q.1, companion) := by
  have h := recursiveOraclePerm_correct F hF4 hFpos xNode T A' B' γ hγInit hAsc hDesc p q
  refine ⟨(recursiveOraclePerm F xNode T A' B' γ (p, q, 0, 0, 0)).2.2.2.2, ?_⟩
  rw [recursiveOracleUnitary, permUnitary_eval_ket]
  congr 1
  rcases h with ⟨h1, h2, h3, h4⟩
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 rfl)))

/-- Clean Bennett-uncomputed DVR oracle permutation (`eq:DVRoracle-eq`, `main.tex:132`):
runs `recursiveOraclePerm`, copies register `g` additively into a dedicated output register `out`,
and applies `(recursiveOraclePerm)⁻¹` to restore all workspace registers to `0`. -/
def cleanDVROraclePerm {N : ℕ} {R : Type*} [CommRing R]
    (F : ℕ) (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ) :
    Equiv.Perm (OracleState N R × R) :=
  let compute := (recursiveOraclePerm F xNode T A' B' γ).prodCongr (Equiv.refl R)
  let copyOut : Equiv.Perm (OracleState N R × R) :=
    { toFun := fun s ↦ (s.1, s.2 + s.1.2.2.2.1)
      invFun := fun s ↦ (s.1, s.2 - s.1.2.2.2.1)
      left_inv := fun ⟨s, r⟩ ↦ by simp
      right_inv := fun ⟨s, r⟩ ↦ by simp }
  compute.trans (copyOut.trans compute.symm)

/-- Unitary operator implementing the clean DVR oracle `𝒯 |p, q, 0⟩ = |p, q, T_{pq}⟩`
with restored zero ancillas (`eq:DVRoracle-eq`, `main.tex:132`). -/
def cleanDVROracleUnitary {N : ℕ} {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (F : ℕ) (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ) :
    Matrix.unitaryGroup (OracleState N R × R) ℂ :=
  permUnitary (cleanDVROraclePerm F xNode T A' B' γ)

/-- Exact correctness of the uncomputed clean DVR oracle (`eq:DVRoracle-eq`, `main.tex:132`):
`𝒯 |p, q, 0, 0, 0⟩|0⟩ = |p, q, 0, 0, 0⟩|T_{pq}⟩`. -/
theorem cleanDVROracleUnitary_eval_ket {N : ℕ} {R : Type*}
    [CommRing R] [Fintype R] [DecidableEq R]
    (F : ℕ) (hF4 : 4 ∣ F) (hFpos : 0 < F)
    (xNode : Fin N → R) (T : Fin N → ℕ → R) (A' B' : ℕ → R) (γ : ℕ → Rˣ)
    (hγInit : ∀ w, (γ (w * F + F / 2 - 1) : R) = 1 ∧ (γ (w * F + F / 2) : R) = 1)
    (hAsc : ∀ p w k, 1 ≤ k → k < F / 2 →
      (γ (w * F + F / 2 + k) : R) * T p (w * F + F / 2 + k) =
        (A' (w * F + F / 2 + k) + B' (w * F + F / 2 + k) * xNode p) *
          ((γ (w * F + F / 2 + k - 1) : R) * T p (w * F + F / 2 + k - 1)) +
        (γ (w * F + F / 2 + k - 2) : R) * T p (w * F + F / 2 + k - 2))
    (hDesc : ∀ p w k, 1 ≤ k → k < F / 2 →
      (γ (w * F + F / 2 - 1 - k) : R) * T p (w * F + F / 2 - 1 - k) =
        (A' (w * F + F / 2 - 1 - k) + B' (w * F + F / 2 - 1 - k) * xNode p) *
          ((γ (w * F + F / 2 - k) : R) * T p (w * F + F / 2 - k)) +
        (γ (w * F + F / 2 + 1 - k) : R) * T p (w * F + F / 2 + 1 - k))
    (p q : Fin N) :
    Cslib.Quantum.unitaryEquiv
        (cleanDVROracleUnitary F xNode T A' B' γ)
        (Cslib.Quantum.ket ((p, q, (0 : R), (0 : R), (0 : R)), (0 : R))) =
      Cslib.Quantum.ket ((p, q, (0 : R), (0 : R), (0 : R)), T p q.1) := by
  have h := recursiveOraclePerm_correct F hF4 hFpos xNode T A' B' γ hγInit hAsc hDesc p q
  rw [cleanDVROracleUnitary, permUnitary_eval_ket]
  congr 1
  simp only [cleanDVROraclePerm, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.symm_apply_apply, zero_add]
  exact Prod.ext rfl h.2.2.2

/-- Bit-level `Cslib.Quantum.xorQuery` realization of the DVR oracle (`eq:DVRoracle-eq`,
`main.tex:132, 288`) on `2n + m` non-ancilla qubits (`n` row qubits, `n` column qubits,
`m` output qubits). -/
noncomputable def dvrXorOracle (n m : ℕ)
    (Tbits : (Fin (n + n) → Bool) → Fin m → Bool) :
    Cslib.Quantum.PlacedGate (n + n + m) :=
  Cslib.Quantum.xorQuery Tbits (Function.Embedding.refl (Fin (n + n + m)))

/-- The bit-level DVR oracle is involutive (`𝒯² = I`) on `Qubits (n + n + m)`. -/
theorem dvrXorOracle_eval_twice (n m : ℕ)
    (Tbits : (Fin (n + n) → Bool) → Fin m → Bool) (ψ : Cslib.Quantum.Qubits (n + n + m)) :
    (dvrXorOracle n m Tbits).eval ((dvrXorOracle n m Tbits).eval ψ) = ψ :=
  Cslib.Quantum.xorQuery_eval_twice Tbits (Function.Embedding.refl _) ψ

end QuantumDVROracle

/-! ### Part 3: Appendix C — Quantum Shift-and-Add Multiplication & Truncation Obstruction -/

section AppendixC

/-- Controlled shift-adder `A_i` from Appendix C (`main.tex:649-655`):
`A_i |a⟩|b⟩|c⟩ = |a⟩|b⟩|c + 2^i b⟩` if bit `i` of `a` is `1`, and `|a⟩|b⟩|c⟩` otherwise. -/
def shiftAdderPerm (m m' m'' : ℕ) (i : Fin m) :
    Equiv.Perm (Fin (2 ^ m) × Fin (2 ^ m') × ZMod (2 ^ m'')) where
  toFun s :=
    (s.1, s.2.1,
      if s.1.1.testBit i.1 then s.2.2 + ((2 ^ i.1 * s.2.1.1 : ℕ) : ZMod (2 ^ m'')) else s.2.2)
  invFun s :=
    (s.1, s.2.1,
      if s.1.1.testBit i.1 then s.2.2 - ((2 ^ i.1 * s.2.1.1 : ℕ) : ZMod (2 ^ m'')) else s.2.2)
  left_inv := fun ⟨a, b, c⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨a, b, c⟩ ↦ by dsimp only; split_ifs <;> simp

/-- Unitary matrix for the `i`-th controlled adder `A_i` (`main.tex:649-655`). -/
def shiftAdderUnitary (m m' m'' : ℕ) (i : Fin m) :
    Matrix.unitaryGroup (Fin (2 ^ m) × Fin (2 ^ m') × ZMod (2 ^ m'')) ℂ :=
  permUnitary (shiftAdderPerm m m' m'' i)

/-- Sequential composition `A_{k-1} ⋯ A_0` of the first `k` controlled adders. -/
def shiftAddLoopPerm (m m' m'' : ℕ) :
    ∀ k : ℕ, k ≤ m → Equiv.Perm (Fin (2 ^ m) × Fin (2 ^ m') × ZMod (2 ^ m''))
  | 0, _ => Equiv.refl _
  | k + 1, hk =>
    (shiftAddLoopPerm m m' m'' k (by omega)).trans (shiftAdderPerm m m' m'' ⟨k, hk⟩)

/-- Full `m`-step quantum shift-and-add multiplier unitary (`main.tex:648-655`). -/
def shiftAddMultUnitary (m m' m'' : ℕ) :
    Matrix.unitaryGroup (Fin (2 ^ m) × Fin (2 ^ m') × ZMod (2 ^ m'')) ℂ :=
  permUnitary (shiftAddLoopPerm m m' m'' m le_rfl)

private theorem sum_testBit_two_pow : ∀ (k a : ℕ), a < 2 ^ k →
    ∑ i ∈ Finset.range k, (if a.testBit i then 2 ^ i else 0) = a
  | 0, a, ha => by
    have : a = 0 := by omega
    simp [this]
  | k + 1, a, ha => by
    rw [Finset.sum_range_succ']
    have hdiv : a / 2 < 2 ^ k := by omega
    have ih := sum_testBit_two_pow k (a / 2) hdiv
    have hbit : ∀ i, a.testBit (i + 1) = (a / 2).testBit i := by
      intro i
      rw [Nat.testBit_succ]
    simp_rw [hbit, pow_succ', show ∀ i, (if (a / 2).testBit i then 2 * 2 ^ i else 0) =
      2 * (if (a / 2).testBit i then 2 ^ i else 0) by intro i; split_ifs <;> ring,
      ← Finset.mul_sum, ih, pow_zero]
    rw [Nat.testBit_zero]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private theorem shiftAddLoopPerm_apply (m m' m'' : ℕ)
    (a : Fin (2 ^ m)) (b : Fin (2 ^ m')) (c : ZMod (2 ^ m'')) :
    ∀ (k : ℕ) (hk : k ≤ m),
      shiftAddLoopPerm m m' m'' k hk (a, b, c) =
        (a, b, c + ((∑ i ∈ Finset.range k, if a.1.testBit i then 2 ^ i else 0) * b.1 : ℕ))
  | 0, _ => by simp [shiftAddLoopPerm]
  | k + 1, hk => by
    simp only [shiftAddLoopPerm, Equiv.trans_apply, shiftAddLoopPerm_apply m m' m'' a b c k
      (by omega), shiftAdderPerm, Equiv.coe_fn_mk, Finset.sum_range_succ]
    by_cases hbit : a.1.testBit k = true
    · simp only [hbit, ite_true, add_mul, Nat.cast_add, add_assoc]
    · simp [hbit]

/-- Exact correctness of quantum shift-and-add multiplication (`main.tex:648-655`):
composing `A_{m-1} ⋯ A_0` maps `|a⟩|b⟩|c⟩` to `|a⟩|b⟩|c + a * b mod 2^{m''}⟩`. -/
theorem shiftAddMultUnitary_eval_ket (m m' m'' : ℕ)
    (a : Fin (2 ^ m)) (b : Fin (2 ^ m')) (c : ZMod (2 ^ m'')) :
    Cslib.Quantum.unitaryEquiv (shiftAddMultUnitary m m' m'') (Cslib.Quantum.ket (a, b, c)) =
      Cslib.Quantum.ket (a, b, c + ((a.1 * b.1 : ℕ) : ZMod (2 ^ m''))) := by
  rw [shiftAddMultUnitary, permUnitary_eval_ket, shiftAddLoopPerm_apply]
  rw [sum_testBit_two_pow m a.1 a.2]

/-- Unitarity / injectivity obstruction for truncated quantum multiplication (`main.tex:658-662`):
for any `m' ≥ 1` and scaling factor `x < 1` (e.g. `x = 2^{-m}` with `m ≥ 1`), the truncated map
`a ↦ ⌊x * a⌋₊` on `Fin (2 ^ m')` is not injective (colliding on `0` and `1`), so no unitary
operator `U ∈ U(2^{m'}, ℂ)` maps `|a⟩ ↦ |⌊x * a⌋₊⟩` for all `a : Fin (2 ^ m')`. -/
theorem truncated_mult_not_unitary {m' : ℕ} (hm' : 1 ≤ m') {x : ℝ} (hx1 : x < 1) :
    ¬∃ U : Matrix.unitaryGroup (Fin (2 ^ m')) ℂ,
      ∀ a : Fin (2 ^ m'),
        ∃ hlt : ⌊x * (a.1 : ℝ)⌋₊ < 2 ^ m',
          Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket a) =
            Cslib.Quantum.ket ⟨⌊x * (a.1 : ℝ)⌋₊, hlt⟩ := by
  rintro ⟨U, hU⟩
  have h2 : 1 < 2 ^ m' := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) hm'
  let a₀ : Fin (2 ^ m') := ⟨0, by omega⟩
  let a₁ : Fin (2 ^ m') := ⟨1, h2⟩
  obtain ⟨h0lt, h0⟩ := hU a₀
  obtain ⟨h1lt, h1⟩ := hU a₁
  have hfl0 : ⌊x * (a₀.1 : ℝ)⌋₊ = 0 := by simp [a₀]
  have hfl1 : ⌊x * (a₁.1 : ℝ)⌋₊ = 0 := by
    simp only [a₁, Nat.cast_one, mul_one]
    exact Nat.floor_eq_zero.mpr hx1
  have hketEq : Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket a₀) =
      Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket a₁) := by
    rw [h0, h1]
    congr 1
    exact Fin.ext (hfl0.trans hfl1.symm)
  have haEq : Cslib.Quantum.ket a₀ = Cslib.Quantum.ket a₁ :=
    (Cslib.Quantum.unitaryEquiv U).injective hketEq
  have hval := congrArg (fun v : EuclideanSpace ℂ (Fin (2 ^ m')) ↦ v.ofLp a₀) haEq
  have hne : a₀ ≠ a₁ := by
    intro h
    have := congrArg Fin.val h
    simp [a₀, a₁] at this
  simp only [Cslib.Quantum.ket_apply, ite_true, hne, ite_false] at hval
  exact one_ne_zero hval

end AppendixC

/-! ### Part 4: Gate Counts, Resource Analysis, and Quantum Volume Comparison (Sec. 3.1–3.3) -/

section ResourceAnalysis

/-- Toffoli cost of one arithmetic iteration `U_c` (`eq:cost_artihmetic`, `main.tex:275-277`). -/
noncomputable def costUc (N F m : ℝ) : ℝ :=
  2 * (N / F) + 2 * (N / F) + 2 * (2 * m ^ 2) + 2 * (4 * m) + 2 * (2 * m ^ 2) + 2 * m

/-- Closed form of `C(U_c) = 4 N / F + 8 m² + 10 m` (`eq:cost_artihmetic`, `main.tex:276`). -/
theorem costUc_eq (N F m : ℝ) :
    costUc N F m = 4 * (N / F) + 8 * m ^ 2 + 10 * m := by
  simp only [costUc]
  ring

/-- Toffoli cost of the recursive block `C_rec` (`eq:cost_recursive`, `main.tex:281`):
`(F / 4 - 1) * (2 C(U_c) + 2 (f - 2))`. -/
noncomputable def costRec (N F f m : ℝ) : ℝ :=
  (F / 4 - 1) * (2 * costUc N F m + 2 * (f - 2))

/-- Exact total Toffoli cost `C_{ODVR}` (`eq:cost_recursive`, `main.tex:292`) combining
SELECT initialization `N² / F + N`, `C(U_1) = C(U_c)`, `C_rec`, `C(MUL(A, γ_q⁻¹)) = N + 2m²`,
and `C(SWAPS) = 3m`. -/
noncomputable def costODVR (N F f m : ℝ) : ℝ :=
  (N ^ 2 / F + N) + costUc N F m + costRec N F f m + (N + 2 * m ^ 2) + 3 * m

/-- Exact expanded form of `costODVR` (repairing the inner coefficient of `F/4 - 1` in
`eq:DVRoracle-cost`, `main.tex:297`, from `16m² + 8m + 4 N/F + 2(f - 2)` to
`16m² + 20m + 8 N/F + 2(f - 2)`). -/
theorem costODVR_repaired_eq (N F f m : ℝ) :
    costODVR N F f m =
      N ^ 2 / F + N + 4 * (N / F) + 8 * m ^ 2 + 10 * m +
        (F / 4 - 1) * (16 * m ^ 2 + 20 * m + 8 * (N / F) + 2 * (f - 2)) +
        3 * m + N + 2 * m ^ 2 := by
  simp only [costODVR, costRec, costUc_eq]
  ring

/-- Source note counterexample (`eq:DVRoracle-cost`, `main.tex:297`): substituting `C(U_c)` from
`eq:cost_artihmetic` (`main.tex:276`) and `C_rec` from `eq:cost_recursive` (`main.tex:281`) into
`main.tex:292` yields a strictly larger value than the expanded RHS printed in `main.tex:297`
(for example at `N = 16, F = 8, f = 3, m = 2`: `260 ≠ 228`). -/
theorem sourceNote_costODVR_expanded_counterexample :
    let printedRhs : ℝ → ℝ → ℝ → ℝ → ℝ := fun N F f m ↦
      N ^ 2 / F + N + 4 * (N / F) + 8 * m ^ 2 + 10 * m +
        (F / 4 - 1) * (16 * m ^ 2 + 8 * m + 4 * (N / F) + 2 * (f - 2)) +
        3 * m + N + 2 * m ^ 2
    costODVR 16 8 3 2 = 260 ∧ printedRhs 16 8 3 2 = 228 ∧
      costODVR 16 8 3 2 ≠ printedRhs 16 8 3 2 := by
  simp only [costODVR, costRec, costUc]
  norm_num

/-- Dominant T-count of the SELECT-based recursive DVR oracle (`eq:cost_recursive_gates_asymptotic`,
Table 1, `main.tex:302, 344`). -/
noncomputable def recDomTCount (N F m : ℝ) : ℝ :=
  4 * F * m ^ 2 + N ^ 2 / F

/-- Dominant quantum volume of the SELECT-based recursive DVR oracle (`Table 1`, `main.tex:344`):
`9 m * (4 F m² + N² / F) = 36 F m³ + 9 m N² / F`. -/
noncomputable def recVolume (N F m : ℝ) : ℝ :=
  36 * F * m ^ 3 + 9 * m * (N ^ 2 / F)

/-- Quantum volume of direct SELSWAP (LKS) QROM (`Table 1`, `main.tex:343`): `N² m`. -/
def lksVolume (N m : ℝ) : ℝ :=
  N ^ 2 * m

/-- Optimal segmentation `F = N / m` gives dominant T-count `5 N m` and quantum volume `45 N m²`
(`main.tex:353`). -/
theorem recDomTCount_opt {N m : ℝ} (hN : N ≠ 0) (hm : m ≠ 0) :
    recDomTCount N (N / m) m = 5 * N * m := by
  simp only [recDomTCount]
  field_simp [hN, hm]
  ring

/-- Quantum volume of the recursive method at `F = N / m` equals `45 N m²` (`main.tex:353`). -/
theorem recVolume_opt {N m : ℝ} (hN : N ≠ 0) (hm : m ≠ 0) :
    recVolume N (N / m) m = 45 * N * m ^ 2 := by
  simp only [recVolume]
  field_simp [hN, hm]
  ring

/-- Exact quantum-volume advantage threshold comparing the SELECT-based recursive method at
`F = N / m` against LKS SELSWAP QROM (`main.tex:353-354`): `recVolume < lksVolume ↔ 45 m < N`. -/
theorem recVolume_lt_lksVolume_iff {N m : ℝ} (hN : 0 < N) (hm : 0 < m) :
    recVolume N (N / m) m < lksVolume N m ↔ 45 * m < N := by
  rw [recVolume_opt hN.ne' hm.ne', lksVolume]
  have hNm : 0 < N * m := mul_pos hN hm
  have h1 : 45 * N * m ^ 2 = (45 * m) * (N * m) := by ring
  have h2 : N ^ 2 * m = N * (N * m) := by ring
  rw [h1, h2]
  exact mul_lt_mul_iff_left₀ hNm

end ResourceAnalysis

end Papers.arxiv_2504_15841
