module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2503_23386.FactorApproximants

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hard-Disk Equation of State, Virial Expansions, and Newton Log-Cumulants

Formalization of the thermodynamic virial expansion and Newton logarithmic cumulant bridge in
Section 3 ("Bridging the Regular and Critical Regions for Statistical Systems", Equations
`\label{B1}`–`\label{B4}` and the Maclaurin training foundation for `\label{B5}`) of
V. I. Yukalov, E. P. Yukalova, and D. Sornette, *Self-Similar Bridge between Regular and
Critical Regions* (`arXiv:2503.23386v1`).

## Main declarations

- `compressibilityFactor`, `compressibilityFactor_def`, `compressibilityFactor_apply`,
  `compressibilityFactor_pos`, `compressibilityFactor_ideal_gas`: thermodynamic compressibility
  factor `Z = P / (ρ * kB * T)`, positivity, and ideal-gas limit.
- `virialCompressibilityPartial`, `virialCompressibilityPartial_def`,
  `virialCompressibilityPartial_apply`, `virialCompressibilityPartial_zero`,
  `virialCompressibilityPartial_succ`, `virialCompressibilitySeries`,
  `virialCompressibilitySeries_def`, `virialCompressibilitySeries_apply`,
  `tendsto_virialCompressibilityPartial`: partial and infinite virial density expansions and
  convergence of partial sums.
- `packingFraction`, `packingFraction_def`, `packingFraction_apply`, `hardDiskB2`,
  `hardDiskB2_def`, `hardDiskB2_apply`, `packingFraction_hardDiskB2`,
  `hardDisk_closePacking_fraction`: dimensionless hard-disk packing fraction
  `x = (π / 4) * ρ * σ ^ 2` and closest-packing benchmark `π / (2 * √3) ∈ (0.906, 0.908)`.
- `reducedVirialCoeff`, `reducedVirialCoeff_def`, `reducedVirialCoeff_apply`,
  `reducedVirialCoeff_one`, `reducedVirialExpansion`, `reducedVirialExpansion_def`,
  `reducedVirialExpansion_apply`, `virialCompressibility_eq_reducedVirialExpansion`,
  `reducedVirialExpansion_eq_truncatedExpansion`: reduced virial coefficients `b_n`, reduced virial
  expansion `Z_k(x)`, equivalence with `virialCompressibilityPartial`, and embedding into
  `truncatedExpansion`.
- `hardDiskB`, `hardDiskB_def`, `logCumulant`, `logCumulant_zero`, `logCumulant_succ`,
  `sum_logCumulant_eq`, `iteratedDeriv_factorApproximant_eq_logCumulant`,
  `iteratedDeriv_factorApproximant_eq_reducedVirialExpansion`,
  `trainingCondition_factorApproximant_of_moments`, `logCumulant_hardDiskB_1`–`9`: hard-disk
  reduced virial coefficients `b_1, ..., b_9`, Newton logarithmic cumulants, and Maclaurin
  derivative matching between factor approximants and reduced virial expansions via power-sum
  moments.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 3):
  - Equation `\label{B1}`: `compressibilityFactor`, `compressibilityFactor_pos`,
    `compressibilityFactor_ideal_gas`.
  - Equation `\label{B2}`: `virialCompressibilityPartial`, `virialCompressibilitySeries`,
    `tendsto_virialCompressibilityPartial`.
  - Equation `\label{B3}` and close-packing benchmark: `packingFraction`, `hardDiskB2`,
    `packingFraction_hardDiskB2`, `hardDisk_closePacking_fraction`.
  - Equation `\label{B4}` and reduced virial coefficients: `reducedVirialCoeff`,
    `reducedVirialExpansion`, `virialCompressibility_eq_reducedVirialExpansion`,
    `reducedVirialExpansion_eq_truncatedExpansion`, `hardDiskB`.
  - Newton logarithmic cumulants and Maclaurin training equations for `\label{B5}`:
    `logCumulant`, `sum_logCumulant_eq`, `iteratedDeriv_factorApproximant_eq_logCumulant`,
    `iteratedDeriv_factorApproximant_eq_reducedVirialExpansion`,
    `trainingCondition_factorApproximant_of_moments`, `logCumulant_hardDiskB_1`–`9`.

## Formalization Notes

None in Equations `\label{B1}`–`\label{B4}`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_23386

/-! ### Thermodynamic Equation of State and Virial Expansions -/

/-- Thermodynamic compressibility factor `Z = P / (ρ * kB * T)`. -/
noncomputable def compressibilityFactor (P ρ kB T : ℝ) : ℝ := P / (ρ * kB * T)

/-- Definitional identity for `compressibilityFactor`. -/
theorem compressibilityFactor_def (P ρ kB T : ℝ) :
    compressibilityFactor P ρ kB T = P / (ρ * kB * T) := rfl

/-- Evaluation formula for `compressibilityFactor`. -/
@[simp] theorem compressibilityFactor_apply (P ρ kB T : ℝ) :
    compressibilityFactor P ρ kB T = P / (ρ * kB * T) := rfl

/-- Positivity of `compressibilityFactor` when pressure, density, Boltzmann constant, and
temperature are strictly positive. -/
theorem compressibilityFactor_pos {P ρ kB T : ℝ} (hP : 0 < P) (hρ : 0 < ρ) (hkB : 0 < kB)
    (hT : 0 < T) : 0 < compressibilityFactor P ρ kB T :=
  div_pos hP (mul_pos (mul_pos hρ hkB) hT)

/-- Ideal-gas limit: `compressibilityFactor P ρ kB T = 1` when `P = ρ * kB * T` and
`ρ, kB, T` are nonzero. -/
theorem compressibilityFactor_ideal_gas {P ρ kB T : ℝ} (hρ : ρ ≠ 0) (hkB : kB ≠ 0)
    (hT : T ≠ 0) (hP : P = ρ * kB * T) : compressibilityFactor P ρ kB T = 1 := by
  rw [compressibilityFactor_apply, hP]; exact div_self (mul_ne_zero (mul_ne_zero hρ hkB) hT)

/-- Partial virial density expansion of order `k` for the compressibility factor. -/
noncomputable def virialCompressibilityPartial (B : ℕ → ℝ) (k : ℕ) (ρ : ℝ) : ℝ :=
  1 + ρ⁻¹ * ∑ n ∈ Finset.Icc 2 (k + 1), B n * ρ ^ n

/-- Definitional identity for `virialCompressibilityPartial`. -/
theorem virialCompressibilityPartial_def (B : ℕ → ℝ) (k : ℕ) (ρ : ℝ) :
    virialCompressibilityPartial B k ρ = 1 + ρ⁻¹ * ∑ n ∈ Finset.Icc 2 (k + 1), B n * ρ ^ n := rfl

/-- Evaluation formula for `virialCompressibilityPartial`. -/
@[simp] theorem virialCompressibilityPartial_apply (B : ℕ → ℝ) (k : ℕ) (ρ : ℝ) :
    virialCompressibilityPartial B k ρ = 1 + ρ⁻¹ * ∑ n ∈ Finset.Icc 2 (k + 1), B n * ρ ^ n := rfl

/-- At order `k = 0`, `virialCompressibilityPartial` reduces to the ideal-gas value `1`. -/
theorem virialCompressibilityPartial_zero (B : ℕ → ℝ) (ρ : ℝ) :
    virialCompressibilityPartial B 0 ρ = 1 := by simp

/-- Recursive step of `virialCompressibilityPartial` from order `k` to `k + 1`. -/
theorem virialCompressibilityPartial_succ (B : ℕ → ℝ) (k : ℕ) (ρ : ℝ) :
    virialCompressibilityPartial B (k + 1) ρ =
      virialCompressibilityPartial B k ρ + B (k + 2) * ρ ^ (k + 1) := by
  rw [virialCompressibilityPartial_apply, virialCompressibilityPartial_apply,
    Finset.sum_Icc_succ_top (by omega)]
  by_cases hρ : ρ = 0
  · subst hρ; simp [pow_succ]
  · rw [mul_add, ← add_assoc]; congr 1; rw [pow_succ']; field_simp

/-- Infinite virial density series for the compressibility factor. -/
noncomputable def virialCompressibilitySeries (B : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  1 + ρ⁻¹ * ∑' n : ℕ, B (n + 2) * ρ ^ (n + 2)

/-- Definitional identity for `virialCompressibilitySeries`. -/
theorem virialCompressibilitySeries_def (B : ℕ → ℝ) (ρ : ℝ) :
    virialCompressibilitySeries B ρ = 1 + ρ⁻¹ * ∑' n : ℕ, B (n + 2) * ρ ^ (n + 2) := rfl

/-- Evaluation formula for `virialCompressibilitySeries`. -/
@[simp] theorem virialCompressibilitySeries_apply (B : ℕ → ℝ) (ρ : ℝ) :
    virialCompressibilitySeries B ρ = 1 + ρ⁻¹ * ∑' n : ℕ, B (n + 2) * ρ ^ (n + 2) := rfl

private lemma sum_Icc_two_eq_sum_range (f : ℕ → ℝ) (k : ℕ) :
    ∑ n ∈ Finset.Icc 2 (k + 1), f n = ∑ n ∈ Finset.range k, f (n + 2) := by induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Convergence of the partial virial expansions to the infinite virial series whenever the
virial power series is summable. -/
theorem tendsto_virialCompressibilityPartial {B : ℕ → ℝ} {ρ : ℝ}
    (hs : Summable (fun n : ℕ ↦ B (n + 2) * ρ ^ (n + 2))) :
    Filter.Tendsto (fun k ↦ virialCompressibilityPartial B k ρ)
      Filter.atTop (𝓝 (virialCompressibilitySeries B ρ)) := by
  simp_rw [virialCompressibilityPartial_apply, sum_Icc_two_eq_sum_range,
    virialCompressibilitySeries_apply]
  exact tendsto_const_nhds.add (hs.hasSum.tendsto_sum_nat.const_mul ρ⁻¹)

/-- Dimensionless packing fraction `x = (1 / 2) * ρ * B₂`. -/
noncomputable def packingFraction (ρ B₂ : ℝ) : ℝ := (1 / 2) * ρ * B₂

/-- Definitional identity for `packingFraction`. -/
theorem packingFraction_def (ρ B₂ : ℝ) : packingFraction ρ B₂ = (1 / 2) * ρ * B₂ := rfl

/-- Evaluation formula for `packingFraction`. -/
@[simp] theorem packingFraction_apply (ρ B₂ : ℝ) :
    packingFraction ρ B₂ = (1 / 2) * ρ * B₂ := rfl

/-- Second virial coefficient `B₂ = (π / 2) * σ ^ 2` for hard disks of diameter `σ`. -/
noncomputable def hardDiskB2 (σ : ℝ) : ℝ := (Real.pi / 2) * σ ^ 2

/-- Definitional identity for `hardDiskB2`. -/
theorem hardDiskB2_def (σ : ℝ) : hardDiskB2 σ = (Real.pi / 2) * σ ^ 2 := rfl

/-- Evaluation formula for `hardDiskB2`. -/
@[simp] theorem hardDiskB2_apply (σ : ℝ) : hardDiskB2 σ = (Real.pi / 2) * σ ^ 2 := rfl

/-- Hard-disk packing fraction formula `packingFraction ρ (hardDiskB2 σ) = (π / 4) * ρ * σ ^ 2`. -/
theorem packingFraction_hardDiskB2 (ρ σ : ℝ) :
    packingFraction ρ (hardDiskB2 σ) = (Real.pi / 4) * ρ * σ ^ 2 := by
  rw [packingFraction_apply, hardDiskB2_apply]; ring

/-- Reduced virial coefficient `b_n = 2 ^ n * B (n + 1) / B 2 ^ n`. -/
noncomputable def reducedVirialCoeff (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 ^ n * B (n + 1) / B 2 ^ n

/-- Definitional identity for `reducedVirialCoeff`. -/
theorem reducedVirialCoeff_def (B : ℕ → ℝ) (n : ℕ) :
    reducedVirialCoeff B n = 2 ^ n * B (n + 1) / B 2 ^ n := rfl

/-- Evaluation formula for `reducedVirialCoeff`. -/
@[simp] theorem reducedVirialCoeff_apply (B : ℕ → ℝ) (n : ℕ) :
    reducedVirialCoeff B n = 2 ^ n * B (n + 1) / B 2 ^ n := rfl

/-- Normalization of the first reduced virial coefficient: `b_1 = 2` whenever `B 2 ≠ 0`. -/
theorem reducedVirialCoeff_one {B : ℕ → ℝ} (hB₂ : B 2 ≠ 0) :
    reducedVirialCoeff B 1 = 2 := by rw [reducedVirialCoeff_apply]; field_simp

/-- Order-`k` reduced virial expansion `Z_k(x) = 1 + ∑_{n=1}^k b_n * x ^ n`. -/
noncomputable def reducedVirialExpansion (b : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.Icc 1 k, b n * x ^ n

/-- Definitional identity for `reducedVirialExpansion`. -/
theorem reducedVirialExpansion_def (b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    reducedVirialExpansion b k x = 1 + ∑ n ∈ Finset.Icc 1 k, b n * x ^ n := rfl

/-- Evaluation formula for `reducedVirialExpansion`. -/
@[simp] theorem reducedVirialExpansion_apply (b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    reducedVirialExpansion b k x = 1 + ∑ n ∈ Finset.Icc 1 k, b n * x ^ n := rfl

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 k, f n = ∑ n ∈ Finset.range k, f (n + 1) := by induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Equivalence between the density virial expansion `virialCompressibilityPartial` and the
reduced packing-fraction expansion `reducedVirialExpansion`. -/
theorem virialCompressibility_eq_reducedVirialExpansion {B : ℕ → ℝ} {k : ℕ} {ρ : ℝ}
    (hB₂ : B 2 ≠ 0) (hρ : ρ ≠ 0) :
    virialCompressibilityPartial B k ρ =
      reducedVirialExpansion (reducedVirialCoeff B) k (packingFraction ρ (B 2)) := by
  rw [virialCompressibilityPartial_apply, reducedVirialExpansion_apply,
    sum_Icc_two_eq_sum_range, sum_Icc_one_eq_sum_range, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [reducedVirialCoeff_apply, packingFraction_apply]
  have hBpow : B 2 ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hB₂
  have h2pow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp; rw [div_pow, mul_pow]; field_simp; ring

/-- Connection between `reducedVirialExpansion` and `truncatedExpansion` with constant term `1`. -/
theorem reducedVirialExpansion_eq_truncatedExpansion (b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    reducedVirialExpansion b k x = truncatedExpansion k (fun n ↦ if n = 0 then 1 else b n) x := by
  rw [reducedVirialExpansion_apply, truncatedExpansion_eq_sum, Finset.sum_range_succ',
    sum_Icc_one_eq_sum_range]; simp [add_comm]

/-- Closest-packing fraction benchmark for hard disks: when `ρ_c * σ ^ 2 = 2 / √3`, the packing
fraction equals `π / (2 * √3)` and satisfies `0.906 < π / (2 * √3) < 0.908`. -/
theorem hardDisk_closePacking_fraction {σ ρ_c : ℝ} (hρ : ρ_c * σ ^ 2 = 2 / Real.sqrt 3) :
    (Real.pi / 4) * ρ_c * σ ^ 2 = Real.pi / (2 * Real.sqrt 3) ∧
      (906 / 1000 < Real.pi / (2 * Real.sqrt 3) ∧ Real.pi / (2 * Real.sqrt 3) < 908 / 1000) := by
  have hsq_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq_hi : Real.sqrt 3 < 17321 / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hden_pos : (0 : ℝ) < 2 * Real.sqrt 3 := by positivity
  refine ⟨by rw [mul_assoc, hρ]; ring, ?_, ?_⟩
  · have h2 : (31415 / 10000 : ℝ) / (2 * (17321 / 10000)) < Real.pi / (2 * Real.sqrt 3) := by
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]; nlinarith
    linarith
  · have h1 : Real.pi / (2 * Real.sqrt 3) < (31416 / 10000) / (2 * (1732 / 1000)) := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith
    linarith

/-! ### Hard-Disk Reduced Virial Coefficients and Newton Log-Cumulants -/

/-- Reduced virial coefficients `b_1, ..., b_9` for hard disks. -/
noncomputable def hardDiskB : ℕ → ℝ
  | 1 => 2 | 2 => 31280 / 10000 | 3 => 42579 / 10000 | 4 => 53369 / 10000
  | 5 => 63630 / 10000 | 6 => 73519 / 10000 | 7 => 83191 / 10000 | 8 => 92721 / 10000
  | 9 => 102163 / 10000 | _ => 0

/-- First reduced virial coefficient `hardDiskB 1 = 2`. -/
@[simp] theorem hardDiskB_one : hardDiskB 1 = 2 := rfl

/-- Second reduced virial coefficient `hardDiskB 2 = 31280 / 10000`. -/
@[simp] theorem hardDiskB_two : hardDiskB 2 = 31280 / 10000 := rfl

/-- Third reduced virial coefficient `hardDiskB 3 = 42579 / 10000`. -/
@[simp] theorem hardDiskB_three : hardDiskB 3 = 42579 / 10000 := rfl

/-- Fourth reduced virial coefficient `hardDiskB 4 = 53369 / 10000`. -/
@[simp] theorem hardDiskB_four : hardDiskB 4 = 53369 / 10000 := rfl

/-- Fifth reduced virial coefficient `hardDiskB 5 = 63630 / 10000`. -/
@[simp] theorem hardDiskB_five : hardDiskB 5 = 63630 / 10000 := rfl

/-- Sixth reduced virial coefficient `hardDiskB 6 = 73519 / 10000`. -/
@[simp] theorem hardDiskB_six : hardDiskB 6 = 73519 / 10000 := rfl

/-- Seventh reduced virial coefficient `hardDiskB 7 = 83191 / 10000`. -/
@[simp] theorem hardDiskB_seven : hardDiskB 7 = 83191 / 10000 := rfl

/-- Eighth reduced virial coefficient `hardDiskB 8 = 92721 / 10000`. -/
@[simp] theorem hardDiskB_eight : hardDiskB 8 = 92721 / 10000 := rfl

/-- Ninth reduced virial coefficient `hardDiskB 9 = 102163 / 10000`. -/
@[simp] theorem hardDiskB_nine : hardDiskB 9 = 102163 / 10000 := rfl

/-- Newton logarithmic cumulants `c_m` defined recursively from a sequence of reduced virial
coefficients `b`. -/
noncomputable def logCumulant (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * b (m + 1) - ∑ r ∈ Finset.Icc 1 m,
        if _ : 1 ≤ r then b r * (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r) else 0)

/-- At index `0`, `logCumulant b 0 = 0`. -/
@[simp] theorem logCumulant_zero (b : ℕ → ℝ) : logCumulant b 0 = 0 := by simp [logCumulant]

/-- Recursive step of `logCumulant`. -/
theorem logCumulant_succ (b : ℕ → ℝ) (m : ℕ) :
    logCumulant b (m + 1) = (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) * b (m + 1) -
        ∑ r ∈ Finset.Icc 1 m, b r * (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r)) := by
  rw [logCumulant]; congr 2
  exact Finset.sum_congr rfl fun r hr ↦ dite_eq_left (Finset.mem_Icc.mp hr).1

/-- Newton recurrence identity connecting reduced virial coefficients `b` and logarithmic
cumulants `logCumulant b`. -/
theorem sum_logCumulant_eq (b : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ Finset.Icc 1 m, b r * (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r)) +
        (-1 : ℝ) ^ m * logCumulant b (m + 1) = ((m + 1 : ℕ) : ℝ) * b (m + 1) := by
  rw [logCumulant_succ]; have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  linear_combination (((m + 1 : ℕ) : ℝ) * b (m + 1) -
      ∑ r ∈ Finset.Icc 1 m, b r * (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r)) * hsign

private theorem sum_range_logCumulant_eq (b : ℕ → ℝ) (m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (if r = 0 then (1 : ℝ) else b r) * (-1 : ℝ) ^ (m - r) *
          logCumulant b (m + 1 - r)) = ((m + 1 : ℕ) : ℝ) * b (m + 1) := by
  rw [Finset.sum_range_succ']; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_zero, one_mul]
  rw [← sum_Icc_one_eq_sum_range (fun r ↦ b r * (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r)) m]
  exact sum_logCumulant_eq b m

private lemma hasDerivAt_factorApproximant_one (N : ℕ) (A n : ℕ → ℝ) {x : ℝ}
    (hx : ∀ j < N, 0 < 1 + A j * x) :
    HasDerivAt (factorApproximant N 1 A n)
      ((∑ j ∈ Finset.range N, n j * A j * (1 + A j * x)⁻¹) * factorApproximant N 1 A n x) x := by
  have hprod :
      HasDerivAt (fun y : ℝ ↦ ∏ j ∈ Finset.range N, (1 + A j * y) ^ (n j))
        ((∑ j ∈ Finset.range N, n j * A j * (1 + A j * x)⁻¹) *
          ∏ j ∈ Finset.range N, (1 + A j * x) ^ (n j)) x := by induction N with
    | zero => simp [hasDerivAt_const]
    | succ N ih =>
      have hN : 0 < 1 + A N * x := hx N (Nat.lt_succ_self N)
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + A N * y) (A N) x := by
        simpa using (hasDerivAt_id x).const_mul (A N) |>.const_add 1
      have hfac : HasDerivAt (fun y : ℝ ↦ (1 + A N * y) ^ (n N))
          (A N * n N * (1 + A N * x) ^ (n N - 1)) x := hlin.rpow_const (Or.inl hN.ne')
      have hmul := (ih fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)).mul hfac
      simp_rw [Finset.prod_range_succ, Finset.sum_range_succ]
      convert hmul using 1; rw [Real.rpow_sub_one hN.ne']; ring
  have hfun : factorApproximant N 1 A n =
      fun y : ℝ ↦ ∏ j ∈ Finset.range N, (1 + A j * y) ^ (n j) := by
    ext y; rw [factorApproximant_apply, one_mul]
  rw [hfun]; exact hprod

private lemma iteratedDeriv_inv_one_add (A : ℝ) (r : ℕ) :
    ∀ x : ℝ, 1 + A * x ≠ 0 → iteratedDeriv r (fun y : ℝ ↦ (1 + A * y)⁻¹) x =
        (-1 : ℝ) ^ r * (r.factorial : ℝ) * A ^ r / (1 + A * x) ^ (r + 1) := by induction r with
  | zero =>
    intro x _
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add,
      pow_one]; rw [inv_eq_one_div]
  | succ r ih =>
    intro x hx; have hV_open : IsOpen {y : ℝ | 1 + A * y ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
    have heq : iteratedDeriv r (fun y : ℝ ↦ (1 + A * y)⁻¹) =ᶠ[𝓝 x]
        fun y : ℝ ↦ ((-1 : ℝ) ^ r * (r.factorial : ℝ) * A ^ r) * ((1 + A * y) ^ (r + 1))⁻¹ := by
      filter_upwards [hV_open.mem_nhds hx] with y hy; rw [ih y hy, div_eq_mul_inv]
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + A * y) A x := by
      simpa using (hasDerivAt_id x).const_mul A |>.const_add 1
    have hpow : HasDerivAt (fun y : ℝ ↦ (1 + A * y) ^ (r + 1))
        (((r + 1 : ℕ) : ℝ) * (1 + A * x) ^ r * A) x := by
      convert hlin.pow (r + 1) using 1; rw [Nat.add_sub_cancel]
    have hinv :
        HasDerivAt
          (fun y : ℝ ↦ (-1 : ℝ) ^ r * (r.factorial : ℝ) * A ^ r * ((1 + A * y) ^ (r + 1))⁻¹)
          ((-1 : ℝ) ^ r * (r.factorial : ℝ) * A ^ r *
            (-(((r + 1 : ℕ) : ℝ) * (1 + A * x) ^ r * A) / ((1 + A * x) ^ (r + 1)) ^ 2)) x :=
      (hpow.inv (pow_ne_zero (r + 1) hx)).const_mul ((-1 : ℝ) ^ r * (r.factorial : ℝ) * A ^ r)
    rw [hinv.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]; field_simp [hx]; ring

private lemma contDiffAt_sum_range {N : ℕ} {f : ℕ → ℝ → ℝ} {x : ℝ}
    (hf : ∀ j < N, ContDiffAt ℝ ⊤ (f j) x) :
    ContDiffAt ℝ ⊤ (fun y ↦ ∑ j ∈ Finset.range N, f j y) x := by induction N with
  | zero => simpa using contDiffAt_const
  | succ N ih =>
    simpa [Finset.sum_range_succ] using
      (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf N (Nat.lt_succ_self N))

private lemma iteratedDeriv_logDeriv_zero (N r : ℕ) (A n : ℕ → ℝ) :
    iteratedDeriv r (fun x : ℝ ↦ ∑ j ∈ Finset.range N, n j * A j * (1 + A j * x)⁻¹) 0 =
      (-1 : ℝ) ^ r * (r.factorial : ℝ) * ∑ j ∈ Finset.range N, n j * A j ^ (r + 1) := by
  have hcd : ∀ j ∈ Finset.range N,
      ContDiffAt ℝ ⊤ (fun x : ℝ ↦ n j * A j * (1 + A j * x)⁻¹) 0 := fun j _ ↦
    contDiffAt_const.mul ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv (by simp))
  rw [iteratedDeriv_fun_sum (fun j hj ↦ (hcd j hj).of_le le_top), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_one_add (A j) r 0 (by norm_num)]
  simp only [mul_zero, add_zero, one_pow, pow_succ']; ring

/-- Maclaurin derivative matching between a factor approximant `factorApproximant N 1 A n` and
a reduced virial expansion whose logarithmic cumulants match the power-sum moments
`∑ j ∈ Finset.range N, n j * A j ^ m = logCumulant b m` for `1 ≤ m ≤ k`. -/
theorem iteratedDeriv_factorApproximant_eq_logCumulant {N k : ℕ} {b A n : ℕ → ℝ}
    (hmom : ∀ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range N, n j * A j ^ m = logCumulant b m) :
    ∀ m ≤ k, iteratedDeriv m (factorApproximant N 1 A n) 0 =
      (m.factorial : ℝ) * (if m = 0 then 1 else b m) := by
  let L : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range N, n j * A j * (1 + A j * x)⁻¹
  have hU_open : IsOpen {x : ℝ | ∀ j < N, 0 < 1 + A j * x} := by
    rw [show {x : ℝ | ∀ j < N, 0 < 1 + A j * x} = ⋂ j ∈ Finset.range N,
      {x : ℝ | 0 < 1 + A j * x} by ext x; simp]
    exact isOpen_biInter_finset fun _ _ ↦
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hderiv_eq : deriv (factorApproximant N 1 A n) =ᶠ[𝓝 0] L * factorApproximant N 1 A n := by
    filter_upwards [hU_open.mem_nhds (fun _ _ ↦ by norm_num)] with _ hx
    exact (hasDerivAt_factorApproximant_one N A n hx).deriv
  have hL_cd : ContDiffAt ℝ ⊤ L 0 := contDiffAt_sum_range fun _ _ ↦ contDiffAt_const.mul
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv (by simp))
  have hf_cd : ContDiffAt ℝ ⊤ (factorApproximant N 1 A n) 0 :=
    contDiffAt_factorApproximant_zero N 1 A n
  intro m hmk; induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq m]
      change iteratedDeriv m (fun x ↦ L x * factorApproximant N 1 A n x) 0 = _
      rw [iteratedDeriv_fun_mul (hL_cd.of_le le_top) (hf_cd.of_le le_top)]
      have hterm : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * iteratedDeriv i L 0 *
          iteratedDeriv (m - i) (factorApproximant N 1 A n) 0) = (m.factorial : ℝ) *
          ∑ i ∈ Finset.range (m + 1), (if m - i = 0 then (1 : ℝ) else b (m - i)) *
          (-1 : ℝ) ^ i * logCumulant b (i + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hLi : iteratedDeriv i L 0 =
            (-1 : ℝ) ^ i * (i.factorial : ℝ) * logCumulant b (i + 1) := by
          rw [iteratedDeriv_logDeriv_zero, hmom (i + 1)
            (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, le_trans (Nat.succ_le_succ him) hmk⟩)]
        have hch : (m.choose i : ℝ) * (i.factorial : ℝ) * ((m - i).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
        rw [hLi, ih (m - i) (by omega) (by omega), ← hch]; ring
      rw [hterm]; have hreflect : (∑ i ∈ Finset.range (m + 1), (if m - i = 0 then (1 : ℝ) else
          b (m - i)) * (-1 : ℝ) ^ i * logCumulant b (i + 1)) = ∑ r ∈ Finset.range (m + 1),
          (if r = 0 then (1 : ℝ) else b r) * (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r) := by
        rw [← Finset.sum_range_reflect (fun r ↦ (if r = 0 then (1 : ℝ) else b r) *
          (-1 : ℝ) ^ (m - r) * logCumulant b (m + 1 - r)) (m + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show m + 1 - 1 - i = m - i by omega, Nat.sub_sub_self him,
          show m + 1 - (m - i) = i + 1 by omega]
      rw [hreflect, sum_range_logCumulant_eq, Nat.factorial_succ, Nat.cast_mul]
      simp only [Nat.succ_ne_zero, ↓reduceIte]; ring

/-- Pointwise Maclaurin agreement up to order `k` between `factorApproximant N 1 A n` and
`reducedVirialExpansion b k` under the power-sum moment conditions. -/
theorem iteratedDeriv_factorApproximant_eq_reducedVirialExpansion {N k : ℕ} {b A n : ℕ → ℝ}
    (hmom : ∀ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range N, n j * A j ^ m = logCumulant b m) :
    ∀ m ≤ k, iteratedDeriv m (factorApproximant N 1 A n) 0 =
      iteratedDeriv m (reducedVirialExpansion b k) 0 := by
  intro m hmk; have hfun : reducedVirialExpansion b k =
      truncatedExpansion k (fun r ↦ if r = 0 then 1 else b r) := by
    ext x; exact reducedVirialExpansion_eq_truncatedExpansion b k x
  rw [hfun, iteratedDeriv_truncatedExpansion_zero]; simp only [hmk, ↓reduceIte]
  exact iteratedDeriv_factorApproximant_eq_logCumulant hmom m hmk

/-- Limiting Maclaurin training condition for `factorApproximant N 1 A n` under the power-sum
moment conditions. -/
theorem trainingCondition_factorApproximant_of_moments {N k : ℕ} {b A n : ℕ → ℝ}
    (hmom : ∀ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.range N, n j * A j ^ m = logCumulant b m) :
    ∀ m ≤ k, Filter.Tendsto
      (fun x ↦ iteratedDeriv m (factorApproximant N 1 A n) x / (m.factorial : ℝ))
      (𝓝 0) (𝓝 (if m = 0 then 1 else b m)) := by
  intro m hmk; rw [trainingCondition_iff, iteratedDeriv_factorApproximant_eq_logCumulant hmom m hmk]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m); field_simp

/-- First hard-disk Newton logarithmic cumulant `c₁ = 2`. -/
theorem logCumulant_hardDiskB_1 : logCumulant hardDiskB 1 = 2 := by
  simp [logCumulant_succ]

/-- Second hard-disk Newton logarithmic cumulant `c₂ = -282 / 125`. -/
theorem logCumulant_hardDiskB_2 : logCumulant hardDiskB 2 = -282 / 125 := by
  simp only [logCumulant_succ, Finset.Icc_self, Finset.sum_singleton, hardDiskB_one]
  norm_num

/-- Third hard-disk Newton logarithmic cumulant `c₃ = 20057 / 10000`. -/
theorem logCumulant_hardDiskB_3 : logCumulant hardDiskB 3 = 20057 / 10000 := by
  rw [logCumulant_succ, Finset.sum_Icc_succ_top (by omega)]
  simp [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2]; norm_num

/-- Fourth hard-disk Newton logarithmic cumulant `c₄ = -110227 / 62500`. -/
theorem logCumulant_hardDiskB_4 : logCumulant hardDiskB 4 = -110227 / 62500 := by
  rw [logCumulant_succ]; iterate 2 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  norm_num [logCumulant_hardDiskB_1, logCumulant_hardDiskB_2, logCumulant_hardDiskB_3,
    hardDiskB_one, hardDiskB_two, hardDiskB_three, hardDiskB_four]

/-- Fifth hard-disk Newton logarithmic cumulant `c₅ = 433571 / 250000`. -/
theorem logCumulant_hardDiskB_5 : logCumulant hardDiskB 5 = 433571 / 250000 := by
  rw [logCumulant_succ]; iterate 3 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [logCumulant_hardDiskB_1,
    logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4,
    hardDiskB_one, hardDiskB_two, hardDiskB_three, hardDiskB_four, hardDiskB_five]

/-- Sixth hard-disk Newton logarithmic cumulant `c₆ = -910037337 / 500000000`. -/
theorem logCumulant_hardDiskB_6 : logCumulant hardDiskB 6 = -910037337 / 500000000 := by
  rw [logCumulant_succ]; iterate 4 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [logCumulant_hardDiskB_1,
    logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4,
    logCumulant_hardDiskB_5, hardDiskB_one, hardDiskB_two, hardDiskB_three, hardDiskB_four,
    hardDiskB_five, hardDiskB_six]

/-- Seventh hard-disk Newton logarithmic cumulant `c₇ = 4740983193 / 2500000000`. -/
theorem logCumulant_hardDiskB_7 : logCumulant hardDiskB 7 = 4740983193 / 2500000000 := by
  rw [logCumulant_succ]; iterate 5 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [logCumulant_hardDiskB_1,
    logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4,
    logCumulant_hardDiskB_5, logCumulant_hardDiskB_6, hardDiskB_one, hardDiskB_two,
    hardDiskB_three, hardDiskB_four, hardDiskB_five, hardDiskB_six, hardDiskB_seven]

/-- Eighth hard-disk Newton logarithmic cumulant `c₈ = -29808264077 / 15625000000`. -/
theorem logCumulant_hardDiskB_8 : logCumulant hardDiskB 8 = -29808264077 / 15625000000 := by
  rw [logCumulant_succ]; iterate 6 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [logCumulant_hardDiskB_1,
    logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4,
    logCumulant_hardDiskB_5, logCumulant_hardDiskB_6, logCumulant_hardDiskB_7,
    hardDiskB_one, hardDiskB_two, hardDiskB_three, hardDiskB_four, hardDiskB_five,
    hardDiskB_six, hardDiskB_seven, hardDiskB_eight]

/-- Ninth hard-disk Newton logarithmic cumulant `c₉ = 9570709735189 / 5000000000000`. -/
theorem logCumulant_hardDiskB_9 :
    logCumulant hardDiskB 9 = 9570709735189 / 5000000000000 := by
  rw [logCumulant_succ]; iterate 7 rw [Finset.sum_Icc_succ_top (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton]; norm_num [logCumulant_hardDiskB_1,
    logCumulant_hardDiskB_2, logCumulant_hardDiskB_3, logCumulant_hardDiskB_4,
    logCumulant_hardDiskB_5, logCumulant_hardDiskB_6, logCumulant_hardDiskB_7,
    logCumulant_hardDiskB_8, hardDiskB_one, hardDiskB_two, hardDiskB_three, hardDiskB_four,
    hardDiskB_five, hardDiskB_six, hardDiskB_seven, hardDiskB_eight, hardDiskB_nine]

end Papers.arxiv_2503_23386
