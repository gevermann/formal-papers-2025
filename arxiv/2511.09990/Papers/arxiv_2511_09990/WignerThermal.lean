module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.Weyl
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Thermal Wigner Characteristic Function on Symmetric Bosonic Fock Space

First-principles formalization of Section 4 (Eq. (18)) of Duttatreya, Mohanty, and Dey
(`arXiv:2511.09990v1`, `NH_open.tex`, lines 183–191) on the canonical symmetric bosonic Fock
space `SymmetricFock.SymFock ℂ` and multi-mode `EuclideanSpace ℂ (Fin M)`, under standard Lean
axioms.

## Main declarations

* `fockKet`: Single-mode Fock number states $|n\rangle$ in `SymFock ℂ`, with orthonormality
  (`inner_fockKet_self`, `norm_fockKet`, `inner_fockKet_ne`) and coherent-vector expansion
  (`inner_fockKet_expVec`, `hasSum_expVec_fockKet`).
* `inner_fockKet_weylOp_fockKet`: Exact Laguerre diagonal matrix elements
  $\langle n | \mathfrak{D}(\mu) | n \rangle$ of the Weyl displacement operator `weylOp μ`.
* `hasSum_choose_pow`, `thermalExpectation`, `tsum_thermal_laguerre`,
  `thermalExpectation_weylOp`: Negative binomial identity and exact single-mode thermal Wigner
  characteristic expectation
  $\langle \mathfrak{D}(\mu) \rangle_{\rho_E(T)} = \exp(-|\mu|^2 \coth(\beta\omega / 2) / 2)$.
* `inner_expVec_weylOp_expVec_pi`, `weylOp_add_self`, `weylOp_two_smul`,
  `multiModeThermalWigner`, `multiModeThermalWigner_eq_exp`: Multi-mode factorization on
  `EuclideanSpace ℂ (Fin M)`, displacement doubling $W(f)^2 = W(2f)$, and the multi-mode
  thermal Wigner characteristic product identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open Filter Set PaperLib.SymmetricFock SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Single-Mode Fock Number States -/

/-- Single-mode Fock number state $|n\rangle$ in `SymFock ℂ`, supported in the $n$-particle
symmetric sector on `symPow n (1 : ℂ)`. -/
def fockKet (n : ℕ) : SymFock ℂ :=
  sectorIncl n (symPow n (1 : ℂ))

/-- Definitional unfolding of `fockKet`. -/
theorem fockKet_def (n : ℕ) : fockKet n = sectorIncl n (symPow n (1 : ℂ)) := by
  rfl

/-- Coordinate value of `fockKet n` in its own $n$-particle sector. -/
@[simp]
theorem fockKet_apply_same (n : ℕ) : fockKet n n = symPow n (1 : ℂ) := by
  rw [fockKet_def, sectorIncl_apply_same]

/-- Coordinate value of `fockKet n` vanishes in every sector `m ≠ n`. -/
theorem fockKet_apply_of_ne {n m : ℕ} (h : m ≠ n) : fockKet n m = 0 := by
  rw [fockKet_def, sectorIncl_apply_of_ne h]

/-- The $0$-particle Fock number state `fockKet 0` coincides with `SymmetricFock.vacuum`. -/
theorem fockKet_zero : fockKet 0 = (vacuum : SymFock ℂ) := by
  rw [fockKet_def, vacuum_def, symPow_zero_eq_const (1 : ℂ) 0]

/-- Normalization `⟪fockKet n, fockKet n⟫_ℂ = 1`. -/
@[grind =]
theorem inner_fockKet_self (n : ℕ) : ⟪fockKet n, fockKet n⟫_ℂ = 1 := by
  rw [fockKet_def, inner_sectorIncl_left, sectorIncl_apply_same, inner_symPow]
  simp

/-- Unit norm `‖fockKet n‖ = 1`. -/
@[simp]
theorem norm_fockKet (n : ℕ) : ‖fockKet n‖ = 1 := by
  rw [fockKet_def, norm_sectorIncl, norm_symPow]
  simp

/-- Mutual orthogonality `⟪fockKet m, fockKet n⟫_ℂ = 0` for `m ≠ n`. -/
theorem inner_fockKet_ne {m n : ℕ} (h : m ≠ n) : ⟪fockKet m, fockKet n⟫_ℂ = 0 := by
  rw [fockKet_def, inner_sectorIncl_left]
  have h0 : fockKet n m = 0 := fockKet_apply_of_ne h
  rw [h0, inner_zero_right]

/-- Overlap of a Fock number state `fockKet n` with a coherent vector `expVec z`. -/
theorem inner_fockKet_expVec (n : ℕ) (z : ℂ) :
    ⟪fockKet n, expVec z⟫_ℂ = ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) * z ^ n := by
  rw [fockKet_def, inner_sectorIncl_left, expVec_apply, inner_smul_right, inner_symPow]
  simp

/-- Fock-basis expansion of the coherent vector `expVec z` in `SymFock ℂ`. -/
theorem hasSum_expVec_fockKet (z : ℂ) :
    HasSum (fun m : ℕ ↦ (((Real.sqrt (m.factorial : ℝ))⁻¹ : ℂ) * z ^ m) • fockKet m)
      (expVec z) := by
  have hs := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) (expVec z)
  refine hs.congr_fun fun m ↦ ?_
  change (((Real.sqrt (m.factorial : ℝ))⁻¹ : ℂ) * z ^ m) • fockKet m = sectorIncl m (expVec z m)
  rw [expVec_apply, show z = z • (1 : ℂ) from by simp, symPow_smul, smul_smul, map_smul,
    fockKet_def, smul_eq_mul, mul_one]
  congr 1
  push_cast
  ring

/-! ### 2. Exact Laguerre Diagonal Matrix Element -/

private theorem eq_zero_of_summable_norm_of_hasSum_real_pow {a : ℕ → ℂ}
    (ha_sum : Summable (fun k : ℕ ↦ ‖a k‖))
    (hsum : ∀ t : ℝ, HasSum (fun k : ℕ ↦ a k * (t : ℂ) ^ k) 0) (m : ℕ) : a m = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have htsum : ∀ t : ℝ, t ≠ 0 → ∑' j : ℕ, a (j + m) * (t : ℂ) ^ j = 0 := fun t ht ↦ by
      have hsplit := (hasSum_nat_add_iff' m).mpr (hsum t)
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), zero_mul],
        sub_zero] at hsplit
      have hpow_ne : ((t : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht)
      have hmul := hsplit.mul_right (((t : ℂ) ^ m)⁻¹)
      rw [zero_mul] at hmul
      refine (hmul.congr_fun fun j ↦ ?_).tsum_eq
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hpow_ne, mul_one]
    have htail_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m)‖) :=
      ((summable_nat_add_iff (m + 1)).mpr ha_sum).congr fun j ↦
        congrArg (fun k ↦ ‖a k‖) (by omega)
    let C : ℝ := ∑' j : ℕ, ‖a (j + 1 + m)‖
    have hle : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖a m‖ ≤ t * C := fun t ht0 ht1 ↦ by
      have h0 := htsum t ht0.ne'
      have hsum_j : Summable (fun j : ℕ ↦ a (j + m) * (t : ℂ) ^ j) :=
        Summable.of_norm_bounded ((summable_nat_add_iff m).mpr ha_sum) fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
      rw [hsum_j.tsum_eq_zero_add] at h0
      simp only [Nat.zero_add, pow_zero, mul_one] at h0
      have ham : a m = -∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1) :=
        eq_neg_of_add_eq_zero_left h0
      have hbound : ∀ j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ ≤ t * ‖a (j + 1 + m)‖ :=
        fun j ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ',
            mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le
      have hshift_sum : Summable (fun j : ℕ ↦ ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound (htail_sum.mul_left t)
      calc
        ‖a m‖ = ‖∑' j : ℕ, a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := by rw [ham, norm_neg]
        _ ≤ ∑' j : ℕ, ‖a (j + 1 + m) * (t : ℂ) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hshift_sum
        _ ≤ ∑' j : ℕ, t * ‖a (j + 1 + m)‖ :=
          Summable.tsum_le_tsum hbound hshift_sum (htail_sum.mul_left t)
        _ = t * C := tsum_mul_left
    have htend : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) * C) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).mul_const C
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto' tendsto_const_nhds htend
      fun k : ℕ ↦ hle (((k : ℝ) + 1)⁻¹) (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]))

/-- Generating-function matrix element `⟪fockKet n, weylOp μ (expVec z)⟫_ℂ`. -/
theorem inner_fockKet_weylOp_expVec (n : ℕ) (μ z : ℂ) :
    ⟪fockKet n, weylOp μ (expVec z)⟫_ℂ =
      Complex.exp (-(((‖μ‖ ^ 2 : ℝ) : ℂ) / 2) - star μ * z) *
        ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) * (z + μ) ^ n := by
  rw [weylOp_expVec, inner_smul_right, inner_fockKet_expVec]
  have hinn : ⟪μ, z⟫_ℂ = star μ * z := by simp [mul_comm]
  rw [hinn]; ring

/-- Exact Laguerre diagonal matrix element of the Weyl displacement operator `weylOp μ`:
$$\langle n | \mathfrak{D}(\mu) | n \rangle = \exp(-|\mu|^2 / 2)
  \sum_{k=0}^n \binom{n}{k} \frac{(-|\mu|^2)^{n-k}}{(n-k)!}.$$ -/
theorem inner_fockKet_weylOp_fockKet (n : ℕ) (μ : ℂ) :
    ⟪fockKet n, weylOp μ (fockKet n)⟫_ℂ =
      Complex.exp (-(((‖μ‖ ^ 2 : ℝ) : ℂ) / 2)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((-((‖μ‖ ^ 2 : ℝ) : ℂ)) ^ (n - k) / ((n - k).factorial : ℂ)) := by
  let a : ℕ → ℂ := fun m ↦
    ((Real.sqrt (m.factorial : ℝ))⁻¹ : ℂ) * ⟪fockKet n, weylOp μ (fockKet m)⟫_ℂ
  let c : ℕ → ℂ := fun k ↦ if k ≤ n then (n.choose k : ℂ) * μ ^ (n - k) else 0
  let d : ℕ → ℂ := fun j ↦ (-star μ) ^ j / (j.factorial : ℂ)
  let pref : ℂ := Complex.exp (-(((‖μ‖ ^ 2 : ℝ) : ℂ) / 2)) * ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ)
  let b : ℕ → ℂ := fun m ↦ pref * ∑ k ∈ Finset.range (m + 1), c k * d (m - k)
  let L : SymFock ℂ →L[ℂ] ℂ :=
    (innerSL ℂ (fockKet n)).comp (weylOp μ).toContinuousLinearEquiv.toContinuousLinearMap
  have hhasA : ∀ z : ℂ, HasSum (fun m : ℕ ↦ a m * z ^ m)
      (pref * ((z + μ) ^ n * Complex.exp (-star μ * z))) := fun z ↦ by
    have hs := L.hasSum (hasSum_expVec_fockKet z)
    have hRHS : L (expVec z) = pref * ((z + μ) ^ n * Complex.exp (-star μ * z)) := by
      dsimp [L]; rw [inner_fockKet_weylOp_expVec]; dsimp [pref]
      rw [sub_eq_add_neg, Complex.exp_add]; ring
    rw [hRHS] at hs
    refine hs.congr_fun fun m ↦ ?_
    dsimp [a, L]; rw [map_smul, inner_smul_right]; ring
  have hhasB : ∀ z : ℂ, HasSum (fun m : ℕ ↦ b m * z ^ m)
      (pref * ((z + μ) ^ n * Complex.exp (-star μ * z))) := fun z ↦ by
    have hpoly : HasSum (fun k : ℕ ↦ c k * z ^ k) ((z + μ) ^ n) := by
      have hfin : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = (z + μ) ^ n := by
        rw [add_pow]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp [c]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h)]; ring
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hkn : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [c, hkn]
    have hexp : HasSum (fun j : ℕ ↦ d j * z ^ j) (Complex.exp (-star μ * z)) := by
      have he := NormedSpace.expSeries_div_hasSum_exp (-star μ * z)
      rw [← Complex.exp_eq_exp_ℂ] at he
      refine he.congr_fun fun j ↦ ?_; dsimp [d]; rw [mul_pow, div_mul_eq_mul_div]
    have hnorm1 : Summable (fun k : ℕ ↦ ‖c k * z ^ k‖) := by
      refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
      have hkn : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [c, hkn]
    have hnorm2 : Summable (fun j : ℕ ↦ ‖d j * z ^ j‖) := by
      refine (NormedSpace.expSeries_div_hasSum_exp ‖-star μ * z‖).summable.congr fun j ↦ ?_
      dsimp [d]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, mul_pow,
        div_mul_eq_mul_div]
    have hmul := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [hpoly.tsum_eq, hexp.tsum_eq] at hmul
    refine (hmul.mul_left pref).congr_fun fun m ↦ ?_
    dsimp [b]; rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc
      (c k * d (m - k)) * z ^ m
        = (c k * d (m - k)) * (z ^ k * z ^ (m - k)) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
      _ = (c k * z ^ k) * (d (m - k) * z ^ (m - k)) := by ring
  have hdiff_zero : ∀ t : ℝ, HasSum (fun m : ℕ ↦ (a m - b m) * (t : ℂ) ^ m) 0 := fun t ↦ by
    have hsub := (hhasA (t : ℂ)).sub (hhasB (t : ℂ)); rw [sub_self] at hsub
    exact hsub.congr_fun fun m ↦ by ring
  have hdiff_two : Summable (fun m : ℕ ↦ (a m - b m) * (2 : ℂ) ^ m) :=
    (((hhasA 2).summable).sub ((hhasB 2).summable)).congr fun m ↦ by ring
  have hnorm_diff : Summable (fun m : ℕ ↦ ‖a m - b m‖) := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hdiff_two.tendsto_atTop_zero 1 zero_lt_one)
    refine (summable_nat_add_iff M).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))).comp_injective (add_left_injective M)))
    have hlt : ‖(a (m + M) - b (m + M)) * (2 : ℂ) ^ (m + M)‖ < 1 := by
      simpa [dist_zero_right] using hM (m + M) (Nat.le_add_left M m)
    rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hlt
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + M) := by positivity
    calc
      ‖a (m + M) - b (m + M)‖
        = (‖a (m + M) - b (m + M)‖ * (2 : ℝ) ^ (m + M)) * ((2 : ℝ) ^ (m + M))⁻¹ := by
          rw [mul_inv_cancel_right₀ hpow_pos.ne']
      _ ≤ 1 * ((2 : ℝ) ^ (m + M))⁻¹ := mul_le_mul_of_nonneg_right hlt.le (by positivity)
      _ = (1 / 2 : ℝ) ^ (m + M) := by rw [one_mul, one_div, inv_pow]
  have heq : a n = b n :=
    sub_eq_zero.mp (eq_zero_of_summable_norm_of_hasSum_real_pow hnorm_diff hdiff_zero n)
  have hsqrt_ne : ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
  dsimp [a, b, pref] at heq
  have heq' : ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) * ⟪fockKet n, weylOp μ (fockKet n)⟫_ℂ =
      ((Real.sqrt (n.factorial : ℝ))⁻¹ : ℂ) * (Complex.exp (-(((‖μ‖ ^ 2 : ℝ) : ℂ) / 2)) *
        ∑ k ∈ Finset.range (n + 1), c k * d (n - k)) := by rw [heq]; ring
  rw [mul_left_cancel₀ hsqrt_ne heq']; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp [c, d]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), mul_assoc, mul_div_assoc', ← mul_pow]
  have hmu : μ * -(starRingEnd ℂ) μ = -((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmu]

/-! ### 3. Negative Binomial Identity and Single-Mode Thermal Expectation -/

/-- Negative binomial power series for `0 ≤ r < 1`:
$$\sum_{k=0}^\infty \binom{k + j}{j} r^k = (1 - r)^{-(j + 1)}.$$ -/
theorem hasSum_choose_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + j).choose j : ℂ) * (r : ℂ) ^ k) ((1 - (r : ℂ))⁻¹ ^ (j + 1)) := by
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hgeom : HasSum (fun l : ℕ ↦ (r : ℂ) ^ l) (1 - (r : ℂ))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hr_norm
  have hgeom_norm : Summable (fun l : ℕ ↦ ‖(r : ℂ) ^ l‖) := by
    simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0] using
      summable_geometric_of_lt_one hr0 hr1
  induction j with
  | zero => simpa using hgeom
  | succ j ih =>
    have hih_norm : Summable (fun i : ℕ ↦ ‖((i + j).choose j : ℂ) * (r : ℂ) ^ i‖) := by
      refine (Complex.reCLM.summable ih.summable).congr fun i ↦ ?_
      rw [Complex.reCLM_apply, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg hr0, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hmul := hasSum_sum_range_mul_of_summable_norm hih_norm hgeom_norm
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    symm
    calc
      ∑ i ∈ Finset.range (k + 1), (((i + j).choose j : ℂ) * (r : ℂ) ^ i) * (r : ℂ) ^ (k - i)
        = ∑ i ∈ Finset.range (k + 1), ((i + j).choose j : ℂ) * (r : ℂ) ^ k := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hik]
      _ = ((∑ i ∈ Finset.range (k + 1), (i + j).choose j : ℕ) : ℂ) * (r : ℂ) ^ k := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ = ((k + (j + 1)).choose (j + 1) : ℂ) * (r : ℂ) ^ k := by
          rw [Nat.sum_range_add_choose k j, add_assoc]

/-- Normalized thermal expectation value
$\langle T \rangle_{\rho_E} = (1 - e^{-\beta\omega}) \sum_{n=0}^\infty
  e^{-n\beta\omega} \langle n | T | n \rangle$
for a bounded operator `T` on the single-mode Fock space `SymFock ℂ`. -/
def thermalExpectation (β ω : ℝ) (T : SymFock ℂ →L[ℂ] SymFock ℂ) : ℂ :=
  ((1 - Real.exp (-β * ω) : ℝ) : ℂ) *
    ∑' n : ℕ, ((Real.exp (-β * ω) : ℝ) : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ

/-- Definitional unfolding of `thermalExpectation`. -/
theorem thermalExpectation_def (β ω : ℝ) (T : SymFock ℂ →L[ℂ] SymFock ℂ) :
    thermalExpectation β ω T =
      ((1 - Real.exp (-β * ω) : ℝ) : ℂ) *
        ∑' n : ℕ, ((Real.exp (-β * ω) : ℝ) : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ := by
  rfl

/-- Thermal expectation of the zero operator vanishes. -/
@[simp]
theorem thermalExpectation_zero (β ω : ℝ) : thermalExpectation β ω 0 = 0 := by
  simp [thermalExpectation_def]

/-- Scalar homogeneity of `thermalExpectation`. -/
@[simp]
theorem thermalExpectation_smul (β ω : ℝ) (c : ℂ) (T : SymFock ℂ →L[ℂ] SymFock ℂ) :
    thermalExpectation β ω (c • T) = c * thermalExpectation β ω T := by
  rw [thermalExpectation_def, thermalExpectation_def]
  simp only [smul_apply, inner_smul_right, mul_left_comm _ c, tsum_mul_left]

/-- Summability of the thermal diagonal series for any bounded operator when `0 < β * ω`. -/
theorem summable_thermal_diag {β ω : ℝ} (hbw : 0 < β * ω)
    (T : SymFock ℂ →L[ℂ] SymFock ℂ) :
    Summable fun n : ℕ ↦ ((Real.exp (-β * ω) : ℝ) : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ := by
  have hneg : -β * ω < 0 := by linarith
  have hr0 : 0 ≤ Real.exp (-β * ω) := (Real.exp_pos _).le
  have hr1 : Real.exp (-β * ω) < 1 := Real.exp_lt_one_iff.mpr hneg
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hr0 hr1).mul_right ‖T‖) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 n)
  calc
    ‖⟪fockKet n, T (fockKet n)⟫_ℂ‖ ≤ ‖fockKet n‖ * ‖T (fockKet n)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * ‖fockKet n‖) := mul_le_mul (norm_fockKet n).le (T.le_opNorm _)
      (norm_nonneg _) zero_le_one
    _ = ‖T‖ := by rw [norm_fockKet, one_mul, mul_one]

/-- Additivity of `thermalExpectation` for `0 < β * ω`. -/
theorem thermalExpectation_add {β ω : ℝ} (hbw : 0 < β * ω)
    (S T : SymFock ℂ →L[ℂ] SymFock ℂ) :
    thermalExpectation β ω (S + T) = thermalExpectation β ω S + thermalExpectation β ω T := by
  rw [thermalExpectation_def, thermalExpectation_def, thermalExpectation_def]
  have hsum : (fun n : ℕ ↦
      ((Real.exp (-β * ω) : ℝ) : ℂ) ^ n * ⟪fockKet n, (S + T) (fockKet n)⟫_ℂ) =
      fun n : ℕ ↦ ((Real.exp (-β * ω) : ℝ) : ℂ) ^ n * ⟪fockKet n, S (fockKet n)⟫_ℂ +
        ((Real.exp (-β * ω) : ℝ) : ℂ) ^ n * ⟪fockKet n, T (fockKet n)⟫_ℂ := by
    ext n; simp [mul_add]
  rw [hsum, (summable_thermal_diag hbw S).tsum_add (summable_thermal_diag hbw T), mul_add]

/-- Normalization of the thermal state (`Tr(ρ_E(T)) = 1`) for `0 < β * ω`. -/
theorem thermalExpectation_id {β ω : ℝ} (hbw : 0 < β * ω) :
    thermalExpectation β ω (ContinuousLinearMap.id ℂ (SymFock ℂ)) = 1 := by
  rw [thermalExpectation_def]
  have hneg : -β * ω < 0 := by linarith
  have hr0 : 0 ≤ Real.exp (-β * ω) := (Real.exp_pos _).le
  have hr1 : Real.exp (-β * ω) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hnorm : ‖((Real.exp (-β * ω) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq
  have hne : (1 - ((Real.exp (-β * ω) : ℝ) : ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hr1.ne')
  simp only [ContinuousLinearMap.id_apply, inner_fockKet_self, mul_one, hgeom]
  rw [Complex.ofReal_sub, Complex.ofReal_one, mul_inv_cancel₀ hne]

/-- Exact evaluation of the thermal Laguerre series for `0 ≤ r < 1`. -/
theorem tsum_thermal_laguerre {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (μ : ℂ) :
    ((1 - (r : ℂ)) : ℂ) * ∑' n : ℕ, (r : ℂ) ^ n * ⟪fockKet n, weylOp μ (fockKet n)⟫_ℂ =
      Complex.exp (-(((‖μ‖ ^ 2 : ℝ) : ℂ) / 2)) *
        Complex.exp (-((r : ℂ) * ((‖μ‖ ^ 2 : ℝ) : ℂ) / (1 - (r : ℂ)))) := by
  let x : ℝ := ‖μ‖ ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_ne : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1r_pos.ne'
  let F : ℕ × ℕ → ℂ := fun p ↦
    (((p.2 + p.1).choose p.1 : ℂ) * (r : ℂ) ^ (p.2 + p.1)) *
      ((-((x : ℝ) : ℂ)) ^ p.1 / (p.1.factorial : ℂ))
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ =
      (((p.2 + p.1).choose p.1 : ℝ) * r ^ (p.2 + p.1)) * (x ^ p.1 / (p.1.factorial : ℝ)) :=
    fun p ↦ by
      dsimp [F]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr0, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg hx0]
  have hrow_has : ∀ j : ℕ, HasSum (fun k : ℕ ↦ ‖F (j, k)‖)
      ((1 - r)⁻¹ * ((r * x / (1 - r)) ^ j / (j.factorial : ℝ))) := fun j ↦ by
    have hcj := (Complex.reCLM.hasSum (hasSum_choose_pow hr0 hr1 j)).congr_fun fun k ↦ by
      rw [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hlim : (((1 - (r : ℂ))⁻¹ ^ (j + 1)).re : ℝ) = (1 - r)⁻¹ ^ (j + 1) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [Complex.reCLM_apply, hlim] at hcj
    have hscaled := hcj.mul_right (r ^ j * (x ^ j / (j.factorial : ℝ)))
    rw [show (1 - r)⁻¹ ^ (j + 1) * (r ^ j * (x ^ j / (j.factorial : ℝ))) =
        (1 - r)⁻¹ * ((r * x / (1 - r)) ^ j / (j.factorial : ℝ)) by
      rw [pow_succ', div_pow, mul_pow]; ring] at hscaled
    refine hscaled.congr_fun fun k ↦ ?_
    rw [hF_norm (j, k), pow_add]
    ring
  have hF_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun j ↦ (hrow_has j).summable, ?_⟩
    have hexp : Summable (fun j : ℕ ↦ (1 - r)⁻¹ * ((r * x / (1 - r)) ^ j / (j.factorial : ℝ))) :=
      (NormedSpace.expSeries_div_hasSum_exp (r * x / (1 - r))).summable.mul_left (1 - r)⁻¹
    exact hexp.congr fun j ↦ ((hrow_has j).tsum_eq).symm
  have hF_sum : Summable F := hF_norm_sum.of_norm
  have hrow_sum : ∀ j : ℕ, Summable (fun k : ℕ ↦ F (j, k)) := fun j ↦
    ((hrow_has j).summable.congr fun k ↦ rfl).of_norm
  have hprod_eval : (1 - (r : ℂ)) * ∑' p : ℕ × ℕ, F p =
      Complex.exp (-((r : ℂ) * ((x : ℝ) : ℂ) / (1 - (r : ℂ)))) := by
    rw [hF_sum.tsum_prod' hrow_sum]
    have hinner : ∀ j : ℕ, ∑' k : ℕ, F (j, k) =
        ((r : ℂ) ^ j * ((-((x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ))) *
          ((1 - (r : ℂ))⁻¹ ^ (j + 1)) := fun j ↦ by
      have hterm : (fun k : ℕ ↦ F (j, k)) = fun k : ℕ ↦
          ((r : ℂ) ^ j * ((-((x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ))) *
            (((k + j).choose j : ℂ) * (r : ℂ) ^ k) := by
        ext k
        dsimp [F]
        rw [pow_add]
        ring
      rw [hterm, tsum_mul_left, (hasSum_choose_pow hr0 hr1 j).tsum_eq]
    simp_rw [hinner]
    rw [← tsum_mul_left]
    have houter : (fun j : ℕ ↦ (1 - (r : ℂ)) *
        (((r : ℂ) ^ j * ((-((x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ))) *
          ((1 - (r : ℂ))⁻¹ ^ (j + 1)))) =
        fun j : ℕ ↦ (-((r : ℂ) * ((x : ℝ) : ℂ) / (1 - (r : ℂ)))) ^ j / (j.factorial : ℂ) := by
      ext j
      rw [show -((r : ℂ) * ((x : ℝ) : ℂ) / (1 - (r : ℂ))) =
          ((r : ℂ) * (-((x : ℝ) : ℂ))) / (1 - (r : ℂ)) by ring,
        div_pow, mul_pow, pow_succ', inv_pow]
      field_simp [h1r_ne]
    rw [houter, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by
        refine Sigma.ext (show j + (n - j) = n by omega) ?_
        exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
      right_inv := fun ⟨j, k⟩ ↦ by simp }
  have hsig_sum : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ F (e s)) :=
    (e.summable_iff).mpr hF_sum
  have hsig_eq : ∑' p : ℕ × ℕ, F p =
      ∑' n : ℕ, (r : ℂ) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((-((x : ℝ) : ℂ)) ^ (n - k) / ((n - k).factorial : ℂ)) := by
    rw [← e.tsum_eq F, hsig_sum.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    change (∑ j : Fin (n + 1), F (j.1, n - j.1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ F (j, n - j)) (n + 1)]
    have hsub : ∑ j ∈ Finset.range (n + 1), F (j, n - j) =
        (r : ℂ) ^ n * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * ((-((x : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [F]; rw [Nat.sub_add_cancel hjle]; ring
    rw [hsub]; congr 1
    rw [← Finset.sum_range_reflect (fun k ↦
      (n.choose k : ℂ) * ((-((x : ℝ) : ℂ)) ^ (n - k) / ((n - k).factorial : ℂ))) (n + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hjle, Nat.choose_symm hjle]
  have hdiag : (fun n : ℕ ↦ (r : ℂ) ^ n * ⟪fockKet n, weylOp μ (fockKet n)⟫_ℂ) =
      fun n : ℕ ↦ Complex.exp (-(((‖μ‖ ^ 2 : ℝ) : ℂ) / 2)) *
        ((r : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * ((-((x : ℝ) : ℂ)) ^ (n - k) / ((n - k).factorial : ℂ))) := by
    ext n; rw [inner_fockKet_weylOp_fockKet]; dsimp [x]; ring
  rw [hdiag, tsum_mul_left, mul_left_comm, ← hsig_eq, hprod_eval]

/-- **Single-mode thermal Wigner characteristic expectation** (Eq. (18)): for `0 < β * ω`,
$$\langle \mathfrak{D}(\mu) \rangle_{\rho_E(T)}
  = \exp\left(-\frac{|\mu|^2}{2} \coth\left(\frac{\beta\omega}{2}\right)\right).$$ -/
theorem thermalExpectation_weylOp {β ω : ℝ} (hbw : 0 < β * ω) (μ : ℂ) :
    thermalExpectation β ω (weylOp μ).toContinuousLinearEquiv.toContinuousLinearMap =
      Complex.exp (-((‖μ‖ ^ 2 / 2 * Real.coth (β * ω / 2) : ℝ) : ℂ)) := by
  let r : ℝ := Real.exp (-β * ω)
  have hneg : -β * ω < 0 := by linarith
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr hneg
  have h1r_ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  rw [thermalExpectation_def, Complex.ofReal_sub, Complex.ofReal_one]
  change ((1 - (r : ℂ)) : ℂ) * ∑' n : ℕ, (r : ℂ) ^ n * ⟪fockKet n, weylOp μ (fockKet n)⟫_ℂ = _
  rw [tsum_thermal_laguerre hr0 hr1 μ, ← Complex.exp_add]
  congr 1
  have hcoth : Real.coth (β * ω / 2) = (1 + r) / (1 - r) := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hexp_pos : Real.exp (β * ω / 2) ≠ 0 := Real.exp_ne_zero _
    have h1 : Real.exp (-(β * ω / 2)) = Real.exp (β * ω / 2) * r := by
      dsimp [r]; rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (β * ω / 2) - Real.exp (-(β * ω / 2)) =
        Real.exp (β * ω / 2) * (1 - r) := by rw [h1]; ring
    have h3 : Real.exp (β * ω / 2) + Real.exp (-(β * ω / 2)) =
        Real.exp (β * ω / 2) * (1 + r) := by rw [h1]; ring
    rw [div_div_div_cancel_right₀ two_ne_zero, h2, h3, mul_div_mul_left _ _ hexp_pos]
  have hreal : -(‖μ‖ ^ 2 / 2) - r * ‖μ‖ ^ 2 / (1 - r) =
      -(‖μ‖ ^ 2 / 2 * Real.coth (β * ω / 2)) := by rw [hcoth]; field_simp [h1r_ne]; ring
  rw [← sub_eq_add_neg]
  exact_mod_cast hreal

/-! ### 4. Multi-Mode Factorization on `EuclideanSpace ℂ (Fin M)` -/

/-- Multi-mode coherent-state factorization of the Weyl matrix element on
`EuclideanSpace ℂ (Fin M)`. -/
theorem inner_expVec_weylOp_expVec_pi {M : ℕ} (u v f : EuclideanSpace ℂ (Fin M)) :
    ⟪expVec u, weylOp f (expVec v)⟫_ℂ =
      ∏ i : Fin M, ⟪expVec (u i), weylOp (f i) (expVec (v i))⟫_ℂ := by
  simp only [weylOp_expVec, inner_smul_right, inner_expVec, ← Complex.exp_add]
  rw [← Complex.exp_sum]
  congr 1
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum,
    Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- Composition of a Weyl displacement operator with itself doubles the argument (`f + f`). -/
theorem weylOp_add_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) (Ψ : SymFock H) : weylOp f (weylOp f Ψ) = weylOp (f + f) Ψ := by
  rw [weylOp_comp_apply]
  have him : (⟪f, f⟫_ℂ).im = 0 := by
    have hre : ⟪f, f⟫_ℂ = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hre, Complex.ofReal_im]
  rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]

/-- Composition of a Weyl displacement operator with itself equals `weylOp ((2 : ℂ) • f)`. -/
theorem weylOp_two_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f : H) (Ψ : SymFock H) : weylOp f (weylOp f Ψ) = weylOp ((2 : ℂ) • f) Ψ := by
  rw [weylOp_add_self, two_smul]

/-- Multi-mode thermal Wigner characteristic function
$\prod_i \langle \mathfrak{D}(\mu_i) \rangle$. -/
def multiModeThermalWigner {M : ℕ} (β : ℝ) (ω : Fin M → ℝ) (μ : Fin M → ℂ) : ℂ :=
  ∏ i : Fin M, thermalExpectation β (ω i)
    (weylOp (μ i)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `multiModeThermalWigner`. -/
theorem multiModeThermalWigner_def {M : ℕ} (β : ℝ) (ω : Fin M → ℝ) (μ : Fin M → ℂ) :
    multiModeThermalWigner β ω μ =
      ∏ i : Fin M, thermalExpectation β (ω i)
        (weylOp (μ i)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- **Multi-mode thermal Wigner characteristic identity** (Eq. (18)):
$$\prod_{i=0}^{M-1} \langle \mathfrak{D}(\mu_i) \rangle_{\rho_{E,i}(T)}
  = \exp\left(-\sum_{i=0}^{M-1}
      \frac{|\mu_i|^2}{2} \coth\left(\frac{\beta\omega_i}{2}\right)\right).$$
-/
theorem multiModeThermalWigner_eq_exp {M : ℕ} {β : ℝ} {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (μ : Fin M → ℂ) :
    multiModeThermalWigner β ω μ =
      Complex.exp (-((∑ i : Fin M, ‖μ i‖ ^ 2 / 2 * Real.coth (β * ω i / 2) : ℝ) : ℂ)) := by
  rw [multiModeThermalWigner_def]
  have hfac : ∀ i : Fin M,
      thermalExpectation β (ω i)
        (weylOp (μ i)).toContinuousLinearEquiv.toContinuousLinearMap =
        Complex.exp (-((‖μ i‖ ^ 2 / 2 * Real.coth (β * ω i / 2) : ℝ) : ℂ)) := fun i ↦
    thermalExpectation_weylOp (mul_pos hβ (hω i)) (μ i)
  simp_rw [hfac]
  rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Complex.ofReal_sum]

/-- Multi-mode thermal Wigner characteristic function at zero displacement equals `1`. -/
theorem multiModeThermalWigner_zero {M : ℕ} {β : ℝ} {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) : multiModeThermalWigner β ω 0 = 1 := by
  rw [multiModeThermalWigner_eq_exp hβ hω]
  simp

end Papers.arxiv_2511_09990

end
