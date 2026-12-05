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
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2503_23386.FactorApproximants
public import Papers.arxiv_2503_23386.FactorApproximantsCritical
public import Papers.arxiv_2503_23386.HardDiskVirialBridge

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Hard-Disk Factor Approximants (`k = 2, 3, 4, 5`)

Formalization of the explicit real-parameter self-similar factor approximants for orders
`k = 2, 3, 4, 5` in Section 3 (Equation `\label{B5}` and Table 1) of V. I. Yukalov, E. P.
Yukalova, and D. Sornette, *Self-Similar Bridge between Regular and Critical Regions*
(`arXiv:2503.23386v1`).

## Main declarations

- `hardDisk_k2_factorApproximant`: closed-form second-order (`k = 2`) hard-disk factor
  approximant, Maclaurin derivative agreement up to order 2, critical point
  `x_c = 125 / 141 ∈ (0.8865, 0.8875)`, critical exponent `α = 250 / 141 ∈ (1.7725, 1.7735)`,
  and critical-point asymptotic limit.
- `hardDisk_k3_factorApproximant`: closed-form third-order (`k = 3`) hard-disk factor approximant
  with `A₀ = 1` and `A₁ = -42617 / 42560`, exact exponents `n₀, n₁`, moment matching, Maclaurin
  agreement up to order 3, critical point `x_c = 42560 / 42617 ∈ (0.9985, 0.9995)`, critical
  exponent `α ∈ (2.1235, 2.1245)`, and critical-point asymptotic limit.
- `k4Sqrt`, `k4Sqrt_def`, `k4Sqrt_apply`, `hardDiskK4A`, `hardDiskK4A_def`, `hardDiskK4A_apply`,
  `hardDiskK4N`, `hardDiskK4N_def`, `hardDiskK4N_apply`, `hardDisk_k4_real_moments`: closed-form
  fourth-order (`k = 4`) hard-disk factor approximant via quadratic Hankel roots, exact moment
  matching `m = 1, ..., 4`, Maclaurin agreement up to order 4, critical point `x_c ∈ (1.1375,
  1.1385)`, critical exponent `α ∈ (2.9565, 2.9575)`, and critical-point limit.
- `k5Sqrt`, `k5Sqrt_def`, `k5Sqrt_apply`, `hardDiskK5A`, `hardDiskK5A_def`, `hardDiskK5A_apply`,
  `hardDiskK5N`, `hardDiskK5N_def`, `hardDiskK5N_apply`, `hardDisk_k5_real_moments`: closed-form
  fifth-order (`k = 5`) hard-disk factor approximant with `A₀ = 1` and quadratic Hankel roots
  `A₁, A₂`, exact moment matching `m = 1, ..., 5`, Maclaurin agreement up to order 5, critical
  point `x_c ∈ (1.0915, 1.0925)`, critical exponent `α ∈ (2.5905, 2.5915)`, and critical-point
  limit.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 3):
  - Equation `\label{B5}` and Table 1 closed-form extrapolations (`k = 2, 3, 4, 5`):
    `hardDisk_k2_factorApproximant`, `hardDisk_k3_factorApproximant`, `hardDiskK4A`,
    `hardDiskK4N`, `hardDisk_k4_real_moments`, `hardDiskK5A`, `hardDiskK5N`,
    `hardDisk_k5_real_moments`.

## Formalization Notes

In Equation `\label{B5}`, the critical amplitude `C_k` inherits the missing scale factor `x_c ^ α`
from Section 2 (`repairedCriticalAmplitude`), so `Z_k^*(x)` approaches `C_k * (x_c - x) ^ (-α)`
with `C_k = x_c ^ α * ∏_{j ≠ m} (1 + A_j * x_c) ^ n_j`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_23386

/-- Closed-form second-order (`k = 2`) hard-disk factor approximant: exact Maclaurin derivative
agreement up to order 2, critical point `x_c = 125 / 141 ∈ (0.8865, 0.8875)`, critical exponent
`α = 250 / 141 ∈ (1.7725, 1.7735)`, and critical-point asymptotic limit. -/
theorem hardDisk_k2_factorApproximant :
    let A : ℕ → ℝ := fun _ ↦ -141 / 125; let n : ℕ → ℝ := fun _ ↦ -250 / 141
    iteratedDeriv 0 (factorApproximantOrder 2 1 A n) 0 = 1 ∧
    iteratedDeriv 1 (factorApproximantOrder 2 1 A n) 0 = hardDiskB 1 ∧
    iteratedDeriv 2 (factorApproximantOrder 2 1 A n) 0 / 2 = hardDiskB 2 ∧
    (∀ m ≤ 2, iteratedDeriv m (factorApproximantOrder 2 1 A n) 0 =
      iteratedDeriv m (reducedVirialExpansion hardDiskB 2) 0) ∧
    criticalPoint (A 0) = 125 / 141 ∧
    (8865 / 10000 < criticalPoint (A 0) ∧ criticalPoint (A 0) < 8875 / 10000) ∧
    criticalExponent (n 0) = 250 / 141 ∧
    (17725 / 10000 < criticalExponent (n 0) ∧ criticalExponent (n 0) < 17735 / 10000) ∧
    Filter.Tendsto (fun x ↦ (criticalPoint (A 0) - x) ^ (criticalExponent (n 0)) *
        factorApproximantOrder 2 1 A n x)
      (𝓝[<] criticalPoint (A 0)) (𝓝 (repairedCriticalAmplitude 1 0 1 A n)) := by
  intro A n; have hord : factorApproximantOrder 2 1 A n = factorApproximant 1 1 A n := by
    ext x; rw [factorApproximantOrder_apply, factorCount_two_mul 1]
  have hmom : ∀ m ∈ Finset.Icc 1 2, ∑ j ∈ Finset.range 1, n j * A j ^ m = logCumulant hardDiskB
    m := by
    intro m hm; rw [Finset.mem_Icc] at hm; rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · simp [A, n, logCumulant_hardDiskB_1]; norm_num
    · simp [A, n, logCumulant_hardDiskB_2]; norm_num
  have hder := iteratedDeriv_factorApproximant_eq_logCumulant hmom
  have hxc : criticalPoint (A 0) = 125 / 141 := by rw [criticalPoint_apply]; norm_num [A]
  have hα : criticalExponent (n 0) = 250 / 141 := by rw [criticalExponent_apply]; norm_num [n]
  have hlim := tendsto_critical_amplitude (N := 1) (m := 0) (a₀ := 1) (A := A) (n := n) Nat.one_pos
    (by norm_num [A]) (by norm_num [n]) (fun _ hj hne ↦ absurd (Nat.lt_one_iff.mp
      (Finset.mem_range.mp hj)) hne)
  rw [hord]; refine ⟨by simp, by simpa [hardDiskB_one] using hder 1 (by omega), ?_,
    iteratedDeriv_factorApproximant_eq_reducedVirialExpansion hmom, hxc, ?_, hα, ?_, hlim⟩
  · have h2 := hder 2 (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.factorial_two, Nat.cast_ofNat] at h2
    rw [h2, hardDiskB_two]; norm_num
  · rw [hxc]; constructor <;> norm_num
  · rw [hα]; constructor <;> norm_num

/-- Closed-form third-order (`k = 3`) hard-disk factor approximant with `A₀ = 1`,
`A₁ = -42617 / 42560`, exact exponents `n₀ = -14186 / 112075` and
`n₁ = -106774528 / 50276845`, moment matching, Maclaurin agreement up to order 3, critical point
and exponent bounds, and critical-point limit. -/
theorem hardDisk_k3_factorApproximant :
    let A : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -42617 / 42560 else 0
    let n : ℕ → ℝ :=
      fun j ↦ if j = 0 then -14186 / 112075 else if j = 1 then -106774528 / 50276845 else 0
    (∀ m ∈ Finset.Icc 1 3, n 0 * (A 0) ^ m + n 1 * (A 1) ^ m = logCumulant hardDiskB m) ∧
    (∀ m ≤ 3, iteratedDeriv m (factorApproximantOrder 3 1 A n) 0 =
      iteratedDeriv m (reducedVirialExpansion hardDiskB 3) 0) ∧
    criticalPoint (A 1) = 42560 / 42617 ∧
    (9985 / 10000 < criticalPoint (A 1) ∧ criticalPoint (A 1) < 9995 / 10000) ∧
    criticalExponent (n 1) = 106774528 / 50276845 ∧
    (21235 / 10000 < criticalExponent (n 1) ∧ criticalExponent (n 1) < 21245 / 10000) ∧
    Filter.Tendsto (fun x ↦ (criticalPoint (A 1) - x) ^ (criticalExponent (n 1)) *
        factorApproximantOrder 3 1 A n x)
      (𝓝[<] criticalPoint (A 1)) (𝓝 (repairedCriticalAmplitude 2 1 1 A n)) := by
  intro A n; have hord : factorApproximantOrder 3 1 A n = factorApproximant 2 1 A n := by
    ext x; rw [factorApproximantOrder_apply, factorCount_two_mul_add_one 1]
  have hmom2 : ∀ m ∈ Finset.Icc 1 3, n 0 * A 0 ^ m + n 1 * A 1 ^ m = logCumulant hardDiskB m := by
    intro m hm; rw [Finset.mem_Icc] at hm
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
    · rw [logCumulant_hardDiskB_1]; norm_num [A, n]
    · rw [logCumulant_hardDiskB_2]; norm_num [A, n]
    · rw [logCumulant_hardDiskB_3]; norm_num [A, n]
  have hmom : ∀ m ∈ Finset.Icc 1 3, ∑ j ∈ Finset.range 2, n j * A j ^ m = logCumulant hardDiskB m :=
    fun m hm ↦ by rw [Finset.sum_range_succ, Finset.sum_range_one]; exact hmom2 m hm
  have hxc : criticalPoint (A 1) = 42560 / 42617 := by rw [criticalPoint_apply]; norm_num [A]
  have hα : criticalExponent (n 1) = 106774528 / 50276845 := by
     rw [criticalExponent_apply]; norm_num [n]
  have hlim := tendsto_critical_amplitude (N := 2) (m := 1) (a₀ := 1) (A := A) (n := n) (by omega)
    (by norm_num [A]) (by norm_num [n]) (fun j hj _ ↦ by
      rw [Finset.mem_range] at hj; rcases (by omega : j = 0) with rfl; norm_num [A])
  rw [hord]
  refine ⟨hmom2, iteratedDeriv_factorApproximant_eq_reducedVirialExpansion hmom,
    hxc, ?_, hα, ?_, hlim⟩
  · rw [hxc]; constructor <;> norm_num
  · rw [hα]; constructor <;> norm_num

private lemma quad_root_sq_eq (b c d s : ℝ) {p q : ℝ} (hs : s ^ 2 = d)
    (hp : p = b / c) (hq : q = (d - b ^ 2) / (4 * c ^ 2)) :
    ((b + s) / (2 * c)) ^ 2 = p * ((b + s) / (2 * c)) + q := by
  subst hp hq; rw [div_pow, add_sq, hs]; ring

private lemma div_bounds_of_pos {num den dlo dhi : ℝ} (nlo nhi blo bhi : ℝ)
    (hden : 0 < den) (hdl : dlo < den) (hdh : den < dhi) (hdlo : 0 < dlo) (hblo : 0 ≤ blo)
    (hnlo : nlo < num) (hnhi : num < nhi) (hbl : blo * dhi ≤ nlo) (hbh : nhi ≤ bhi * dlo) :
    blo < num / den ∧ num / den < bhi := by
  have hbhi : 0 ≤ bhi := by
    have h1 : 0 ≤ blo * dhi := mul_nonneg hblo (le_trans hdlo.le (le_trans hdl.le hdh.le))
    nlinarith only [h1, hbl, hnlo, hnhi, hbh, hdlo]
  refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_iff₀ hden).mpr ?_⟩
  · exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hdh.le hblo).trans hbl) hnlo
  · exact lt_of_lt_of_le hnhi (hbh.trans (mul_le_mul_of_nonneg_left hdl.le hbhi))

private lemma inv_bounds_of_neg {x lo hi blo bhi : ℝ}
    (hhi_neg : hi < 0) (hlo : lo < x) (hhi : x < hi) (hbl : blo ≤ (-lo)⁻¹) (hbh : (-hi)⁻¹ ≤ bhi) :
    blo < (-x)⁻¹ ∧ (-x)⁻¹ < bhi := by
  have hx_neg : x < 0 := lt_trans hhi hhi_neg
  have hlo_neg : lo < 0 := lt_trans hlo hx_neg
  exact ⟨lt_of_le_of_lt hbl ((inv_lt_inv₀ (neg_pos.mpr hlo_neg) (neg_pos.mpr hx_neg)).mpr
      (neg_lt_neg hlo)),
    lt_of_lt_of_le ((inv_lt_inv₀ (neg_pos.mpr hx_neg) (neg_pos.mpr hhi_neg)).mpr
      (neg_lt_neg hhi)) hbh⟩

/-- Square root of the quadratic Hankel discriminant at order `k = 4`. -/
noncomputable def k4Sqrt : ℝ := Real.sqrt (12579763413677 / 15625000000000)

/-- Definitional identity for `k4Sqrt`. -/
theorem k4Sqrt_def : k4Sqrt = Real.sqrt (12579763413677 / 15625000000000) := rfl

/-- Evaluation formula for `k4Sqrt`. -/
@[simp] theorem k4Sqrt_apply : k4Sqrt = Real.sqrt (12579763413677 / 15625000000000) := rfl

private lemma k4Sqrt_sq : k4Sqrt ^ 2 = 12579763413677 / 15625000000000 :=
  Real.sq_sqrt (by norm_num)

private lemma k4Sqrt_bounds : (897276 / 1000000 : ℝ) < k4Sqrt ∧ k4Sqrt < 897277 / 1000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [k4Sqrt_apply, Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Real scale parameters `A_j` for the fourth-order (`k = 4`) hard-disk factor approximant. -/
noncomputable def hardDiskK4A (j : ℕ) : ℝ :=
  if j = 0 then (623497 / 625000 + k4Sqrt) / (2 * (-134767 / 125000))
  else if j = 1 then (623497 / 625000 - k4Sqrt) / (2 * (-134767 / 125000)) else 0

/-- Definitional identity for `hardDiskK4A`. -/
theorem hardDiskK4A_def (j : ℕ) :
    hardDiskK4A j =
      if j = 0 then (623497 / 625000 + k4Sqrt) / (2 * (-134767 / 125000))
      else if j = 1 then (623497 / 625000 - k4Sqrt) / (2 * (-134767 / 125000)) else 0 := rfl

/-- Evaluation formula for `hardDiskK4A`. -/
@[simp] theorem hardDiskK4A_apply (j : ℕ) :
    hardDiskK4A j =
      if j = 0 then (623497 / 625000 + k4Sqrt) / (2 * (-134767 / 125000))
      else if j = 1 then (623497 / 625000 - k4Sqrt) / (2 * (-134767 / 125000)) else 0 := rfl

/-- Real exponents `n_j` for the fourth-order (`k = 4`) hard-disk factor approximant. -/
noncomputable def hardDiskK4N (j : ℕ) : ℝ :=
  if j = 0 then
    (2 * hardDiskK4A 1 - (-282 / 125)) / (hardDiskK4A 0 * (hardDiskK4A 1 - hardDiskK4A 0))
  else if j = 1 then
    ((-282 / 125) - 2 * hardDiskK4A 0) / (hardDiskK4A 1 * (hardDiskK4A 1 - hardDiskK4A 0)) else 0

/-- Definitional identity for `hardDiskK4N`. -/
theorem hardDiskK4N_def (j : ℕ) :
    hardDiskK4N j =
      if j = 0 then
        (2 * hardDiskK4A 1 - (-282 / 125)) / (hardDiskK4A 0 * (hardDiskK4A 1 - hardDiskK4A 0))
      else if j = 1 then
        ((-282 / 125) - 2 * hardDiskK4A 0) / (hardDiskK4A 1 * (hardDiskK4A 1 - hardDiskK4A 0))
      else 0 := rfl

/-- Evaluation formula for `hardDiskK4N`. -/
@[simp] theorem hardDiskK4N_apply (j : ℕ) :
    hardDiskK4N j =
      if j = 0 then
        (2 * hardDiskK4A 1 - (-282 / 125)) / (hardDiskK4A 0 * (hardDiskK4A 1 - hardDiskK4A 0))
      else if j = 1 then
        ((-282 / 125) - 2 * hardDiskK4A 0) / (hardDiskK4A 1 * (hardDiskK4A 1 - hardDiskK4A 0))
      else 0 := rfl

/-- Closed-form fourth-order (`k = 4`) hard-disk factor approximant via quadratic Hankel roots:
exact real-root construction using `Real.sqrt`, moment equations `m = 1, ..., 4`, Maclaurin
agreement up to order 4, critical point and exponent bounds, and critical-point limit. -/
theorem hardDisk_k4_real_moments :
    (∀ m ∈ Finset.Icc 1 4, ∑ j ∈ Finset.range (factorCount 4), hardDiskK4N j * hardDiskK4A j ^ m =
        logCumulant hardDiskB m) ∧
    (∀ m ≤ 4, iteratedDeriv m (factorApproximantOrder 4 1 hardDiskK4A hardDiskK4N) 0 =
      iteratedDeriv m (reducedVirialExpansion hardDiskB 4) 0) ∧
    hardDiskK4A 0 < 0 ∧ hardDiskK4N 0 < 0 ∧
    (∀ j ∈ Finset.range (factorCount 4), j ≠ 0 → hardDiskK4A 0 < hardDiskK4A j) ∧
    (11375 / 10000 < criticalPoint (hardDiskK4A 0) ∧
      criticalPoint (hardDiskK4A 0) < 11385 / 10000) ∧
    (29565 / 10000 < criticalExponent (hardDiskK4N 0) ∧
      criticalExponent (hardDiskK4N 0) < 29575 / 10000) ∧
    Filter.Tendsto
      (fun x ↦ (criticalPoint (hardDiskK4A 0) - x) ^ (criticalExponent (hardDiskK4N 0)) *
        factorApproximantOrder 4 1 hardDiskK4A hardDiskK4N x)
      (𝓝[<] criticalPoint (hardDiskK4A 0))
      (𝓝 (repairedCriticalAmplitude (factorCount 4) 0 1 hardDiskK4A hardDiskK4N)) := by
  have hN : factorCount 4 = 2 := factorCount_two_mul 2
  have hord : factorApproximantOrder 4 1 hardDiskK4A hardDiskK4N =
      factorApproximant 2 1 hardDiskK4A hardDiskK4N := by
    ext x; rw [factorApproximantOrder_apply, hN]
  obtain ⟨hs_lo, hs_hi⟩ := k4Sqrt_bounds
  obtain ⟨A₀, hA₀_eq⟩ : ∃ x : ℝ, x = hardDiskK4A 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁_eq⟩ : ∃ x : ℝ, x = hardDiskK4A 1 := ⟨_, rfl⟩
  have hA0_def : A₀ = (623497 / 625000 + k4Sqrt) / (2 * (-134767 / 125000)) := by
    rw [hA₀_eq, hardDiskK4A_apply]; simp
  have hA1_def : A₁ = (623497 / 625000 - k4Sqrt) / (2 * (-134767 / 125000)) := by
    rw [hA₁_eq, hardDiskK4A_apply]; simp
  have hA0_bounds : (-878773 / 1000000 : ℝ) < A₀ ∧ A₀ < -878771 / 1000000 :=
    ⟨by rw [hA0_def, lt_div_iff_of_neg (by norm_num)]; linarith only [hs_hi],
     by rw [hA0_def, div_lt_iff_of_neg (by norm_num)]; linarith only [hs_lo]⟩
  have hA1_bounds : (-46525 / 1000000 : ℝ) < A₁ ∧ A₁ < -46523 / 1000000 :=
    ⟨by rw [hA1_def, lt_div_iff_of_neg (by norm_num)]; linarith only [hs_lo],
     by rw [hA1_def, div_lt_iff_of_neg (by norm_num)]; linarith only [hs_hi]⟩
  have hA0_neg : A₀ < 0 := by linarith only [hA0_bounds.2]
  have hA0_lt_A1 : A₀ < A₁ := by linarith only [hA0_bounds.2, hA1_bounds.1]
  have hne : A₀ ≠ 0 ∧ A₁ ≠ 0 ∧ A₁ - A₀ ≠ 0 :=
    ⟨hA0_neg.ne, (by linarith only [hA1_bounds.2] : A₁ < 0).ne, (sub_pos.mpr hA0_lt_A1).ne'⟩
  have hA0_quad : A₀ ^ 2 = (-623497 / 673835) * A₀ + (-22039349 / 539068000) := by
    rw [hA0_def]; exact quad_root_sq_eq _ _ _ k4Sqrt k4Sqrt_sq (by norm_num) (by norm_num)
  have hA1_quad : A₁ ^ 2 = (-623497 / 673835) * A₁ + (-22039349 / 539068000) := by
    rw [hA1_def, sub_eq_add_neg]
    exact quad_root_sq_eq _ _ _ (-k4Sqrt) (by rw [neg_sq, k4Sqrt_sq]) (by norm_num) (by norm_num)
  have hn0_eq : hardDiskK4N 0 = (2 * A₁ - (-282 / 125)) / (A₀ * (A₁ - A₀)) := by
    rw [hardDiskK4N_apply, ← hA₀_eq, ← hA₁_eq]; simp
  have hn1_eq : hardDiskK4N 1 = ((-282 / 125) - 2 * A₀) / (A₁ * (A₁ - A₀)) := by
    rw [hardDiskK4N_apply, ← hA₀_eq, ← hA₁_eq]; simp
  have hS1 : hardDiskK4N 0 * A₀ + hardDiskK4N 1 * A₁ = 2 := by
    rw [hn0_eq, hn1_eq]; field_simp [hne.1, hne.2.1, hne.2.2]; ring
  have hS2 : hardDiskK4N 0 * A₀ ^ 2 + hardDiskK4N 1 * A₁ ^ 2 = -282 / 125 := by
    rw [hn0_eq, hn1_eq]; field_simp [hne.1, hne.2.1, hne.2.2]; ring
  have hS3 : hardDiskK4N 0 * A₀ ^ 3 + hardDiskK4N 1 * A₁ ^ 3 = 20057 / 10000 := by
    rw [show A₀ ^ 3 = A₀ * A₀ ^ 2 by ring, show A₁ ^ 3 = A₁ * A₁ ^ 2 by ring, hA0_quad, hA1_quad]
    linear_combination (-623497 / 673835 : ℝ) * hS2 + (-22039349 / 539068000 : ℝ) * hS1
  have hS4 : hardDiskK4N 0 * A₀ ^ 4 + hardDiskK4N 1 * A₁ ^ 4 = -110227 / 62500 := by
    rw [show A₀ ^ 4 = (-623497 / 673835) * A₀ ^ 3 + (-22039349 / 539068000) * A₀ ^ 2 by
        linear_combination A₀ ^ 2 * hA0_quad, show A₁ ^ 4 = (-623497 / 673835) * A₁ ^ 3 +
        (-22039349 / 539068000) * A₁ ^ 2 by linear_combination A₁ ^ 2 * hA1_quad]
    linear_combination (-623497 / 673835 : ℝ) * hS3 + (-22039349 / 539068000 : ℝ) * hS2
  have hmom2 : ∀ m ∈ Finset.Icc 1 4,
      ∑ j ∈ Finset.range 2, hardDiskK4N j * hardDiskK4A j ^ m = logCumulant hardDiskB m := by
    intro m hm; rw [Finset.mem_Icc] at hm
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← hA₀_eq, ← hA₁_eq]
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl
    · simpa [logCumulant_hardDiskB_1] using hS1
    · simpa [logCumulant_hardDiskB_2] using hS2
    · simpa [logCumulant_hardDiskB_3] using hS3
    · simpa [logCumulant_hardDiskB_4] using hS4
  have hden_bounds : (878771 / 1000000 : ℝ) * (-46525 / 1000000 - (-878771 / 1000000)) <
      (-A₀) * (A₁ - A₀) ∧ (-A₀) * (A₁ - A₀) < (878773 / 1000000) *
      (-46523 / 1000000 - (-878773 / 1000000)) := by
    constructor <;> nlinarith only [hA0_bounds.1, hA0_bounds.2, hA1_bounds.1, hA1_bounds.2]
  have hneg_n0_bounds :
      (295744 / 100000 : ℝ) < -hardDiskK4N 0 ∧ -hardDiskK4N 0 < 295747 / 100000 := by
    rw [show -hardDiskK4N 0 = (2 * A₁ - (-282 / 125)) / ((-A₀) * (A₁ - A₀)) by
      rw [hn0_eq]; field_simp [hne.1, hne.2.2]]
    exact div_bounds_of_pos (2 * (-46525 / 1000000) - (-282 / 125))
      (2 * (-46523 / 1000000) - (-282 / 125)) (295744 / 100000) (295747 / 100000)
      (mul_pos (by linarith only [hA0_neg]) (by linarith only [hA0_lt_A1]))
      hden_bounds.1 hden_bounds.2 (by norm_num) (by norm_num) (by linarith only [hA1_bounds.1])
      (by linarith only [hA1_bounds.2]) (by norm_num) (by norm_num)
  have hn0_neg : hardDiskK4N 0 < 0 := by linarith only [hneg_n0_bounds.1]
  have hxc_bounds : (11375 / 10000 : ℝ) < criticalPoint (hardDiskK4A 0) ∧
      criticalPoint (hardDiskK4A 0) < 11385 / 10000 := by
    rw [show criticalPoint (hardDiskK4A 0) = (-A₀)⁻¹ by
      rw [criticalPoint_apply, ← hA₀_eq, abs_of_neg hA0_neg]]
    exact inv_bounds_of_neg (by norm_num) hA0_bounds.1 hA0_bounds.2 (by norm_num) (by norm_num)
  have hα_bounds : (29565 / 10000 : ℝ) < criticalExponent (hardDiskK4N 0) ∧
      criticalExponent (hardDiskK4N 0) < 29575 / 10000 := by
    rw [show criticalExponent (hardDiskK4N 0) = -hardDiskK4N 0 by
      rw [criticalExponent_apply, abs_of_neg hn0_neg]]
    constructor <;> linarith only [hneg_n0_bounds.1, hneg_n0_bounds.2]
  have hlim := tendsto_critical_amplitude (N := factorCount 4) (m := 0) (a₀ := 1)
    (A := hardDiskK4A) (n := hardDiskK4N) (by omega) (by rw [← hA₀_eq]; exact hA0_neg) hn0_neg
    (fun j hj _ ↦ by
      rw [hN, Finset.mem_range] at hj; have hj1 : j = 1 := by omega
      subst hj1; rw [← hA₀_eq, ← hA₁_eq]; exact hA0_lt_A1)
  rw [hord]; refine ⟨by simpa [hN] using hmom2,
    iteratedDeriv_factorApproximant_eq_reducedVirialExpansion hmom2,
    by rw [← hA₀_eq]; exact hA0_neg, hn0_neg, fun j hj _ ↦ ?_, hxc_bounds, hα_bounds, hlim⟩
  rw [hN, Finset.mem_range] at hj; have hj1 : j = 1 := by omega
  subst hj1; rw [← hA₀_eq, ← hA₁_eq]; exact hA0_lt_A1

/-- Square root of the quadratic Hankel discriminant at order `k = 5`. -/
noncomputable def k5Sqrt : ℝ := Real.sqrt (228537122644711794261 / 31250000000000000000)

/-- Definitional identity for `k5Sqrt`. -/
theorem k5Sqrt_def : k5Sqrt = Real.sqrt (228537122644711794261 / 31250000000000000000) := rfl

/-- Evaluation formula for `k5Sqrt`. -/
@[simp] theorem k5Sqrt_apply :
    k5Sqrt = Real.sqrt (228537122644711794261 / 31250000000000000000) := rfl

private lemma k5Sqrt_sq : k5Sqrt ^ 2 = 228537122644711794261 / 31250000000000000000 :=
  Real.sq_sqrt (by norm_num)

private lemma k5Sqrt_bounds : (2704290 / 1000000 : ℝ) < k5Sqrt ∧ k5Sqrt < 2704291 / 1000000 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [k5Sqrt_apply, Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Real scale parameters `A_j` for the fifth-order (`k = 5`) hard-disk factor approximant. -/
noncomputable def hardDiskK5A (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j = 1 then (2941579221 / 2500000000 + k5Sqrt) / (2 * (-1059904949 / 500000000))
  else if j = 2 then (2941579221 / 2500000000 - k5Sqrt) / (2 * (-1059904949 / 500000000)) else 0

/-- Definitional identity for `hardDiskK5A`. -/
theorem hardDiskK5A_def (j : ℕ) :
    hardDiskK5A j =
      if j = 0 then 1
      else if j = 1 then (2941579221 / 2500000000 + k5Sqrt) / (2 * (-1059904949 / 500000000))
      else if j = 2 then (2941579221 / 2500000000 - k5Sqrt) / (2 * (-1059904949 / 500000000))
      else 0 := rfl

/-- Evaluation formula for `hardDiskK5A`. -/
@[simp] theorem hardDiskK5A_apply (j : ℕ) :
    hardDiskK5A j =
      if j = 0 then 1
      else if j = 1 then (2941579221 / 2500000000 + k5Sqrt) / (2 * (-1059904949 / 500000000))
      else if j = 2 then (2941579221 / 2500000000 - k5Sqrt) / (2 * (-1059904949 / 500000000))
      else 0 := rfl

/-- Real exponents `n_j` for the fifth-order (`k = 5`) hard-disk factor approximant. -/
noncomputable def hardDiskK5N (j : ℕ) : ℝ :=
  let d1 : ℝ := -532 / 125; let d2 : ℝ := 42617 / 10000
  let n1 : ℝ := (d1 * hardDiskK5A 2 - d2) /
    (hardDiskK5A 1 * (hardDiskK5A 1 - 1) * (hardDiskK5A 2 - hardDiskK5A 1))
  let n2 : ℝ := (d2 - d1 * hardDiskK5A 1) /
    (hardDiskK5A 2 * (hardDiskK5A 2 - 1) * (hardDiskK5A 2 - hardDiskK5A 1))
  if j = 0 then 2 - n1 * hardDiskK5A 1 - n2 * hardDiskK5A 2
  else if j = 1 then n1 else if j = 2 then n2 else 0

/-- Definitional identity for `hardDiskK5N`. -/
theorem hardDiskK5N_def (j : ℕ) :
    hardDiskK5N j =
      let d1 : ℝ := -532 / 125; let d2 : ℝ := 42617 / 10000
      let n1 : ℝ := (d1 * hardDiskK5A 2 - d2) /
        (hardDiskK5A 1 * (hardDiskK5A 1 - 1) * (hardDiskK5A 2 - hardDiskK5A 1))
      let n2 : ℝ := (d2 - d1 * hardDiskK5A 1) /
        (hardDiskK5A 2 * (hardDiskK5A 2 - 1) * (hardDiskK5A 2 - hardDiskK5A 1))
      if j = 0 then 2 - n1 * hardDiskK5A 1 - n2 * hardDiskK5A 2
      else if j = 1 then n1 else if j = 2 then n2 else 0 := rfl

/-- Evaluation formula for `hardDiskK5N`. -/
@[simp] theorem hardDiskK5N_apply (j : ℕ) :
    hardDiskK5N j =
      let d1 : ℝ := -532 / 125; let d2 : ℝ := 42617 / 10000
      let n1 : ℝ := (d1 * hardDiskK5A 2 - d2) /
        (hardDiskK5A 1 * (hardDiskK5A 1 - 1) * (hardDiskK5A 2 - hardDiskK5A 1))
      let n2 : ℝ := (d2 - d1 * hardDiskK5A 1) /
        (hardDiskK5A 2 * (hardDiskK5A 2 - 1) * (hardDiskK5A 2 - hardDiskK5A 1))
      if j = 0 then 2 - n1 * hardDiskK5A 1 - n2 * hardDiskK5A 2
      else if j = 1 then n1 else if j = 2 then n2 else 0 := rfl

/-- Closed-form fifth-order (`k = 5`) hard-disk factor approximant with `A₀ = 1` and quadratic
Hankel roots `A₁, A₂` via `Real.sqrt`: moment equations `m = 1, ..., 5`, Maclaurin agreement up
to order 5, critical point and exponent bounds, and critical-point limit. -/
theorem hardDisk_k5_real_moments :
    (∀ m ∈ Finset.Icc 1 5, ∑ j ∈ Finset.range (factorCount 5), hardDiskK5N j * hardDiskK5A j ^ m =
        logCumulant hardDiskB m) ∧
    (∀ m ≤ 5, iteratedDeriv m (factorApproximantOrder 5 1 hardDiskK5A hardDiskK5N) 0 =
      iteratedDeriv m (reducedVirialExpansion hardDiskB 5) 0) ∧
    hardDiskK5A 1 < 0 ∧ hardDiskK5N 1 < 0 ∧
    (∀ j ∈ Finset.range (factorCount 5), j ≠ 1 → hardDiskK5A 1 < hardDiskK5A j) ∧
    (10915 / 10000 < criticalPoint (hardDiskK5A 1) ∧
      criticalPoint (hardDiskK5A 1) < 10925 / 10000) ∧
    (25905 / 10000 < criticalExponent (hardDiskK5N 1) ∧
      criticalExponent (hardDiskK5N 1) < 25915 / 10000) ∧
    Filter.Tendsto
      (fun x ↦ (criticalPoint (hardDiskK5A 1) - x) ^ (criticalExponent (hardDiskK5N 1)) *
        factorApproximantOrder 5 1 hardDiskK5A hardDiskK5N x)
      (𝓝[<] criticalPoint (hardDiskK5A 1))
      (𝓝 (repairedCriticalAmplitude (factorCount 5) 1 1 hardDiskK5A hardDiskK5N)) := by
  have hN : factorCount 5 = 3 := factorCount_two_mul_add_one 2
  have hord : factorApproximantOrder 5 1 hardDiskK5A hardDiskK5N =
      factorApproximant 3 1 hardDiskK5A hardDiskK5N := by
    ext x; rw [factorApproximantOrder_apply, hN]
  obtain ⟨hs_lo, hs_hi⟩ := k5Sqrt_bounds
  obtain ⟨A₁, hA₁_eq⟩ : ∃ x : ℝ, x = hardDiskK5A 1 := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂_eq⟩ : ∃ x : ℝ, x = hardDiskK5A 2 := ⟨_, rfl⟩
  have hA0_def : hardDiskK5A 0 = 1 := by rw [hardDiskK5A_apply]; simp
  have hA1_def : A₁ =
      (2941579221 / 2500000000 + k5Sqrt) / (2 * (-1059904949 / 500000000)) := by
    rw [hA₁_eq, hardDiskK5A_apply]; simp
  have hA2_def : A₂ = (2941579221 / 2500000000 - k5Sqrt) / (2 * (-1059904949 / 500000000)) := by
    rw [hA₂_eq, hardDiskK5A_apply]; simp
  have hA1_bounds : (-915395 / 1000000 : ℝ) < A₁ ∧ A₁ < -915393 / 1000000 :=
    ⟨by rw [hA1_def, lt_div_iff_of_neg (by norm_num)]; linarith only [hs_hi],
     by rw [hA1_def, div_lt_iff_of_neg (by norm_num)]; linarith only [hs_lo]⟩
  have hA2_bounds : (360329 / 1000000 : ℝ) < A₂ ∧ A₂ < 360330 / 1000000 :=
    ⟨by rw [hA2_def, lt_div_iff_of_neg (by norm_num)]; linarith only [hs_lo],
     by rw [hA2_def, div_lt_iff_of_neg (by norm_num)]; linarith only [hs_hi]⟩
  have hA1_neg : A₁ < 0 := by linarith only [hA1_bounds.2]
  have hA1_lt_A2 : A₁ < A₂ := by linarith only [hA1_bounds.2, hA2_bounds.1]
  have hA2_lt_1 : A₂ < 1 := by linarith only [hA2_bounds.2]
  have hne : A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₁ - 1 ≠ 0 ∧ A₂ - 1 ≠ 0 ∧ A₂ - A₁ ≠ 0 :=
    ⟨hA1_neg.ne, (by linarith only [hA2_bounds.1] : 0 < A₂).ne',
     by linarith only [hA1_bounds.2], by linarith only [hA2_bounds.2], (sub_pos.mpr hA1_lt_A2).ne'⟩
  have hA1_quad : A₁ ^ 2 = (-154819959 / 278922355) * A₁ + (43700305686 / 132488118625) := by
    rw [hA1_def]; exact quad_root_sq_eq _ _ _ k5Sqrt k5Sqrt_sq (by norm_num) (by norm_num)
  have hA2_quad : A₂ ^ 2 = (-154819959 / 278922355) * A₂ + (43700305686 / 132488118625) := by
    rw [hA2_def, sub_eq_add_neg]
    exact quad_root_sq_eq _ _ _ (-k5Sqrt) (by rw [neg_sq, k5Sqrt_sq]) (by norm_num) (by norm_num)
  have hn1_eq : hardDiskK5N 1 =
      ((-532 / 125) * A₂ - 42617 / 10000) / (A₁ * (A₁ - 1) * (A₂ - A₁)) := by
    rw [hardDiskK5N_apply, ← hA₁_eq, ← hA₂_eq]; simp
  have hn2_eq : hardDiskK5N 2 =
      (42617 / 10000 - (-532 / 125) * A₁) / (A₂ * (A₂ - 1) * (A₂ - A₁)) := by
    rw [hardDiskK5N_apply, ← hA₁_eq, ← hA₂_eq]; simp
  have hn0_eq : hardDiskK5N 0 = 2 - hardDiskK5N 1 * A₁ - hardDiskK5N 2 * A₂ := by
    rw [hA₁_eq, hA₂_eq]; rfl
  have hS1 : hardDiskK5N 0 * 1 + hardDiskK5N 1 * A₁ + hardDiskK5N 2 * A₂ = 2 := by rw [hn0_eq]; ring
  have hS2 :
      hardDiskK5N 0 * 1 ^ 2 + hardDiskK5N 1 * A₁ ^ 2 + hardDiskK5N 2 * A₂ ^ 2 = -282 / 125 := by
    rw [hn0_eq, hn1_eq, hn2_eq]
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; ring
  have hS3 :
      hardDiskK5N 0 * 1 ^ 3 + hardDiskK5N 1 * A₁ ^ 3 + hardDiskK5N 2 * A₂ ^ 3 = 20057 / 10000 := by
    rw [hn0_eq, hn1_eq, hn2_eq]
    field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; ring
  have hD1 : hardDiskK5N 1 * A₁ * (A₁ - 1) + hardDiskK5N 2 * A₂ * (A₂ - 1) = (-282 / 125) - 2 := by
    linear_combination hS2 - hS1
  have hD2 : hardDiskK5N 1 * A₁ ^ 2 * (A₁ - 1) + hardDiskK5N 2 * A₂ ^ 2 * (A₂ - 1) =
      (20057 / 10000) - (-282 / 125) := by linear_combination hS3 - hS2
  have hD3 : hardDiskK5N 1 * A₁ ^ 3 * (A₁ - 1) + hardDiskK5N 2 * A₂ ^ 3 * (A₂ - 1) =
      (-110227 / 62500) - (20057 / 10000) := by
    rw [show A₁ ^ 3 = A₁ * A₁ ^ 2 by ring, show A₂ ^ 3 = A₂ * A₂ ^ 2 by ring, hA1_quad, hA2_quad]
    linear_combination (-154819959 / 278922355 : ℝ) * hD2 + (43700305686 / 132488118625 : ℝ) * hD1
  have hS4 : hardDiskK5N 0 * 1 ^ 4 + hardDiskK5N 1 * A₁ ^ 4 + hardDiskK5N 2 * A₂ ^ 4 =
      -110227 / 62500 := by linear_combination hS3 + hD3
  have hD4 : hardDiskK5N 1 * A₁ ^ 4 * (A₁ - 1) + hardDiskK5N 2 * A₂ ^ 4 * (A₂ - 1) =
      (433571 / 250000) - (-110227 / 62500) := by
    rw [show A₁ ^ 4 = (-154819959 / 278922355) * A₁ ^ 3 +
        (43700305686 / 132488118625) * A₁ ^ 2 by linear_combination A₁ ^ 2 * hA1_quad,
      show A₂ ^ 4 = (-154819959 / 278922355) * A₂ ^ 3 +
        (43700305686 / 132488118625) * A₂ ^ 2 by linear_combination A₂ ^ 2 * hA2_quad]
    linear_combination (-154819959 / 278922355 : ℝ) * hD3 + (43700305686 / 132488118625 : ℝ) * hD2
  have hS5 : hardDiskK5N 0 * 1 ^ 5 + hardDiskK5N 1 * A₁ ^ 5 + hardDiskK5N 2 * A₂ ^ 5 =
      433571 / 250000 := by linear_combination hS4 + hD4
  have hmom3 : ∀ m ∈ Finset.Icc 1 5,
      ∑ j ∈ Finset.range 3, hardDiskK5N j * hardDiskK5A j ^ m = logCumulant hardDiskB m := by
    intro m hm; rw [Finset.mem_Icc] at hm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hA0_def,
      ← hA₁_eq, ← hA₂_eq]
    rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl | rfl | rfl
    · simpa [logCumulant_hardDiskB_1] using hS1
    · simpa [logCumulant_hardDiskB_2] using hS2
    · simpa [logCumulant_hardDiskB_3] using hS3
    · simpa [logCumulant_hardDiskB_4] using hS4
    · simpa [logCumulant_hardDiskB_5] using hS5
  have hden_bounds : (915393 / 1000000 : ℝ) * (1 - (-915393 / 1000000)) *
      (360329 / 1000000 - (-915393 / 1000000)) < (-A₁) * (1 - A₁) * (A₂ - A₁) ∧
      (-A₁) * (1 - A₁) * (A₂ - A₁) < (915395 / 1000000) * (1 - (-915395 / 1000000)) *
      (360330 / 1000000 - (-915395 / 1000000)) := by
    have h12 : (915393 / 1000000 : ℝ) * (1 - (-915393 / 1000000)) < (-A₁) * (1 - A₁) ∧
        (-A₁) * (1 - A₁) < (915395 / 1000000) * (1 - (-915395 / 1000000)) := by
      constructor <;> nlinarith only [hA1_bounds.1, hA1_bounds.2]
    constructor <;>
      nlinarith only [h12.1, h12.2, hA1_bounds.1, hA1_bounds.2, hA2_bounds.1, hA2_bounds.2]
  have hneg_n1_bounds :
      (259089 / 100000 : ℝ) < -hardDiskK5N 1 ∧ -hardDiskK5N 1 < 259091 / 100000 := by
    have h1A1 : (1 : ℝ) - A₁ ≠ 0 := by linarith only [hA1_bounds.2]
    rw [show -hardDiskK5N 1 =
      (42617 / 10000 - (-532 / 125) * A₂) / ((-A₁) * (1 - A₁) * (A₂ - A₁)) by
      rw [hn1_eq]; field_simp [hne.1, hne.2.2.1, hne.2.2.2.2, h1A1]; ring]
    exact div_bounds_of_pos (42617 / 10000 - (-532 / 125) * (360329 / 1000000))
      (42617 / 10000 - (-532 / 125) * (360330 / 1000000)) (259089 / 100000) (259091 / 100000)
      (mul_pos (mul_pos (by linarith only [hA1_neg]) (by linarith only [hA1_neg]))
        (by linarith only [hA1_lt_A2])) hden_bounds.1 hden_bounds.2 (by norm_num) (by norm_num)
      (by linarith only [hA2_bounds.1]) (by linarith only [hA2_bounds.2])
      (by norm_num) (by norm_num)
  have hn1_neg : hardDiskK5N 1 < 0 := by linarith only [hneg_n1_bounds.1]
  have hmin : ∀ j ∈ Finset.range (factorCount 5), j ≠ 1 → hardDiskK5A 1 < hardDiskK5A j := by
    intro j hj _; rw [hN, Finset.mem_range] at hj; rcases (by omega : j = 0 ∨ j = 2) with rfl | rfl
    · rw [hA0_def, ← hA₁_eq]; exact lt_trans hA1_lt_A2 hA2_lt_1
    · rw [← hA₁_eq, ← hA₂_eq]; exact hA1_lt_A2
  have hxc_bounds : (10915 / 10000 : ℝ) < criticalPoint (hardDiskK5A 1) ∧
      criticalPoint (hardDiskK5A 1) < 10925 / 10000 := by
    rw [show criticalPoint (hardDiskK5A 1) = (-A₁)⁻¹ by
      rw [criticalPoint_apply, ← hA₁_eq, abs_of_neg hA1_neg]]
    exact inv_bounds_of_neg (by norm_num) hA1_bounds.1 hA1_bounds.2 (by norm_num) (by norm_num)
  have hα_bounds : (25905 / 10000 : ℝ) < criticalExponent (hardDiskK5N 1) ∧
      criticalExponent (hardDiskK5N 1) < 25915 / 10000 := by
    rw [show criticalExponent (hardDiskK5N 1) = -hardDiskK5N 1 by
      rw [criticalExponent_apply, abs_of_neg hn1_neg]]
    constructor <;> linarith only [hneg_n1_bounds.1, hneg_n1_bounds.2]
  have hlim := tendsto_critical_amplitude (N := factorCount 5) (m := 1) (a₀ := 1)
    (A := hardDiskK5A) (n := hardDiskK5N) (by omega) (by rw [← hA₁_eq]; exact hA1_neg) hn1_neg hmin
  rw [hord]; exact ⟨by simpa [hN] using hmom3,
    iteratedDeriv_factorApproximant_eq_reducedVirialExpansion hmom3,
    by rw [← hA₁_eq]; exact hA1_neg, hn1_neg, hmin, hxc_bounds, hα_bounds, hlim⟩

end Papers.arxiv_2503_23386
