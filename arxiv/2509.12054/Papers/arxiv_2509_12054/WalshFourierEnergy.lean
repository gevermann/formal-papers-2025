module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valentin Skvortsov,
"Analogues of s-potential and s-energy of mass distribution on Cantor dyadic group and their
relation to Hausdorff dimension", arXiv:2509.12054 (v1), https://arxiv.org/abs/2509.12054.
Original paper copyright (c) 2025 Valentin Skvortsov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.12054/README.md.
-/

public import Papers.arxiv_2509_12054.PotentialDimension
public import Papers.arxiv_2509_12054.WalshKernel

/-!
# Walsh–Fourier Representation of `s`-Energy and Weighted Fourier Dimension Bounds

This module formalizes in Lean 4 (with standard axioms) Subsection 4.2 (`\label{Fourier}`,
`\label{222}`, Theorem 2, Theorem 3, and Remark 1) of Valentin Skvortsov, *Analogues of
`s`-potential and `s`-energy of mass distribution on Cantor dyadic group and their relation to
Hausdorff dimension* (`arXiv:2509.12054v1`), together with the Dirac point-mass counterexample
when non-atomicity is omitted and a concrete Haar probability measure witness.

We prove the finite Walsh polynomial expansion and multiplier identity for the truncated
`s`-potential `truncRieszPotential`, isolate the diagonal atomic contribution in
`sum_walshCoeff_truncRieszKernel_mul_sq_eq`, pass to the monotone limit (`\label{222}`) via the
kernel coefficient limits from `Papers.«arxiv-2509.12054».WalshKernel` to obtain the
Walsh–Fourier–Stieltjes series representation `rieszEnergy_eq_tsum_walshCoeff` (Theorem 2,
`\label{Fourier}`) for atomless finite Borel measures, exhibit the Dirac counterexample
`rieszEnergy_dirac_ne_tsum_walshCoeff`, deduce the Walsh–Fourier Hausdorff dimension lower bound
`ofReal_le_dimH_of_summable_walshCoeff` (Theorem 3), and establish the weighted series criterion
`ofReal_le_dimH_of_summable_rpow_measureWalshCoeff` (Remark 1) together with the Haar witness
`nonvacuity_walshFourier_haar`.

All declarations live strictly in `namespace Papers.«arxiv-2509.12054»`.

## Main declarations

* `Papers.«arxiv-2509.12054».toReal_truncRieszPotential_eq_sum_walsh`,
  `Papers.«arxiv-2509.12054».walshCoeff_toReal_truncRieszPotential`: finite Walsh expansion and
  convolution multiplier identity for `truncRieszPotential` under atomless finite Borel measures.
* `Papers.«arxiv-2509.12054».sum_walshCoeff_truncRieszKernel_mul_sq_eq`,
  `Papers.«arxiv-2509.12054».toReal_truncRieszEnergy_eq_sum_walsh`,
  `Papers.«arxiv-2509.12054».truncRieszEnergy_eq_sum_walsh`: finite Walsh–Fourier–Stieltjes
  quadratic energy identities isolating the diagonal atomic term.
* `Papers.«arxiv-2509.12054».rieszEnergy_eq_tsum_walshCoeff`,
  `Papers.«arxiv-2509.12054».rieszEnergy_ne_top_iff_summable_walshCoeff`,
  `Papers.«arxiv-2509.12054».toReal_rieszEnergy_eq_tsum_walshCoeff`: Walsh–Fourier–Stieltjes
  series representation of `rieszEnergy s μ` for `0 < s < 1` and atomless finite `μ` (Theorem 2,
  `\label{Fourier}`).
* `Papers.«arxiv-2509.12054».rieszEnergy_dirac`,
  `Papers.«arxiv-2509.12054».tsum_walshCoeff_dirac_eq_top`,
  `Papers.«arxiv-2509.12054».rieszEnergy_dirac_ne_tsum_walshCoeff`: Dirac point-mass
  counterexample showing non-atomicity (`[NullSingletonClass μ]`) cannot be omitted.
* `Papers.«arxiv-2509.12054».ofReal_le_dimH_of_summable_walshCoeff`: Walsh–Fourier Hausdorff
  dimension lower bound `ENNReal.ofReal s ≤ dimH E` (Theorem 3).
* `Papers.«arxiv-2509.12054».rieszEnergy_ne_top_of_summable_rpow_measureWalshCoeff`,
  `Papers.«arxiv-2509.12054».ofReal_le_dimH_of_summable_rpow_measureWalshCoeff`: weighted
  `((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2` finiteness and Hausdorff
  dimension criterion (Remark 1).
* `Papers.«arxiv-2509.12054».nonvacuity_walshFourier_haar`: joint-hypothesis non-vacuity witness
  instantiating Theorem 2, Theorem 3, and Remark 1 for `s = 1 / 2`, `μ = haar`, `E = Set.univ`.

## Source correspondence

* `Potential_for_Arxiv.tex` (`arXiv:2509.12054v1`):
  - Subsection 4.2, Theorem 2 (`lines 263–283`, `\label{Fourier}`, `\label{222}`):
    `walshCoeff_toReal_truncRieszPotential`, `toReal_truncRieszPotential_eq_sum_walsh`,
    `toReal_truncRieszEnergy_eq_sum_walsh`, `truncRieszEnergy_eq_sum_walsh`,
    `rieszEnergy_eq_tsum_walshCoeff`, `rieszEnergy_ne_top_iff_summable_walshCoeff`,
    `toReal_rieszEnergy_eq_tsum_walshCoeff`.
  - Subsection 4.2, Theorem 3 (`lines 285–287`): `ofReal_le_dimH_of_summable_walshCoeff`.
  - Subsection 4.2, Remark 1 (`lines 288–290`):
    `rieszEnergy_ne_top_of_summable_rpow_measureWalshCoeff`,
    `ofReal_le_dimH_of_summable_rpow_measureWalshCoeff`.

## Formalization notes

* In Theorem 2 (`lines 263–267`, `\label{Fourier}`) and `lines 279–281`, non-atomicity of `μ`
  (`[NullSingletonClass μ]`) is required: for any Dirac measure `Measure.dirac a`,
  `rieszEnergy s (Measure.dirac a) = 0` whereas
  `∑' k, ENNReal.ofReal (walshCoeff (rieszKernel s) k * measureWalshCoeff (Measure.dirac a) k ^ 2)`
  equals `⊤` (`rieszEnergy_dirac_ne_tsum_walshCoeff`), reflecting the diagonal atomic term
  isolated in `sum_walshCoeff_truncRieszKernel_mul_sq_eq`.
-/

public section

namespace Papers.arxiv_2509_12054

open Asymptotics CantorDyadicGroup Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Walsh–Fourier Expansion of `s`-Energy (`\label{Fourier}`, `\label{222}`) -/

/-- Pointwise finite Walsh expansion of `(truncRieszPotential s n μ x).toReal` for any atomless
finite Borel measure `μ`. -/
theorem toReal_truncRieszPotential_eq_sum_walsh (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (x : CantorDyadicGroup) :
    (truncRieszPotential s n μ x).toReal =
      ∑ k ∈ Finset.range (2 ^ n),
        walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k * walsh k x := by
  have hae :
      (fun y ↦ truncRieszKernel s n (x - y)) =ᵐ[μ] fun y ↦ walshPolyKernel s n (x - y) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    exact (walshPolyKernel_eq_truncRieszKernel_of_ne_zero s n
      (sub_ne_zero.mpr (Ne.symm hy))).symm
  rw [toReal_truncRieszPotential, integral_congr_ae hae,
    (isCosetConst_walshPolyKernel s n).integral_sub_eq_sum_walsh x]
  simp_rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]

/-- Convolution multiplier identity for the truncated `s`-potential of an atomless finite Borel
measure `μ`. -/
theorem walshCoeff_toReal_truncRieszPotential (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ] (k : ℕ) :
    walshCoeff (fun x ↦ (truncRieszPotential s n μ x).toReal) k =
      walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k := by
  have hfun : (fun x ↦ (truncRieszPotential s n μ x).toReal) =
      fun x ↦ ∫ y, walshPolyKernel s n (x - y) ∂μ := funext fun x ↦ by
    rw [toReal_truncRieszPotential_eq_sum_walsh,
      (isCosetConst_walshPolyKernel s n).integral_sub_eq_sum_walsh x]
    simp_rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]
  rw [hfun, (isCosetConst_walshPolyKernel s n).walshCoeff_conv_measure k,
    walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]

/-- For an arbitrary finite Borel measure `μ`, the finite Walsh quadratic form of
`truncRieszKernel s n` equals `(truncRieszEnergy s n μ).toReal` plus the diagonal atomic term
`2 ^ (n * s) * ∫ x, μ.real {x} ∂μ`. -/
theorem sum_walshCoeff_truncRieszKernel_mul_sq_eq (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] :
    ∑ k ∈ Finset.range (2 ^ n), walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2 =
      (truncRieszEnergy s n μ).toReal + (2 : ℝ) ^ ((n : ℝ) * s) * ∫ x, μ.real {x} ∂μ := by
  simp_rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]
  rw [← (isCosetConst_walshPolyKernel s n).double_integral_sub_eq_sum_walsh,
    double_integral_walshPolyKernel_eq]

/-- For an atomless finite Borel measure `μ`, `(truncRieszEnergy s n μ).toReal` equals the finite
Walsh–Fourier–Stieltjes sum of order `2 ^ n`. -/
theorem toReal_truncRieszEnergy_eq_sum_walsh (s : ℝ) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    (truncRieszEnergy s n μ).toReal =
      ∑ k ∈ Finset.range (2 ^ n),
        walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2 := by
  rw [← double_integral_walshPolyKernel_of_nullSingleton,
    (isCosetConst_walshPolyKernel s n).double_integral_sub_eq_sum_walsh]
  simp_rw [walshCoeff_truncRieszKernel_eq_walshCoeff_walshPolyKernel]

/-- `ℝ≥0∞`-valued Walsh–Fourier–Stieltjes expansion of `truncRieszEnergy s n μ` for `0 ≤ s` and an
atomless finite Borel measure `μ`. -/
theorem truncRieszEnergy_eq_sum_walsh {s : ℝ} (hs0 : 0 ≤ s) (n : ℕ)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    truncRieszEnergy s n μ =
      ∑ k ∈ Finset.range (2 ^ n),
        ENNReal.ofReal (walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2) := by
  have hne : truncRieszEnergy s n μ ≠ ⊤ := by
    rw [truncRieszEnergy_eq_ofReal_integral]; exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hne, toReal_truncRieszEnergy_eq_sum_walsh,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (walshCoeff_truncRieszKernel_nonneg hs0 n k) (sq_nonneg _)]

/-- For `0 < s < 1` and any atomless finite Borel measure `μ` on `CantorDyadicGroup`, the `s`-energy
`rieszEnergy s μ` equals `∑' k, ENNReal.ofReal (walshCoeff (rieszKernel s) k * μ̂(k) ^ 2)` in
`ℝ≥0∞` (including when both sides equal `⊤`). -/
theorem rieszEnergy_eq_tsum_walshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    rieszEnergy s μ =
      ∑' k : ℕ, ENNReal.ofReal (walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2) := by
  have hsup : rieszEnergy s μ = ⨆ n : ℕ, truncRieszEnergy s n μ :=
    tendsto_nhds_unique (tendsto_truncRieszEnergy hs0.le μ)
      (tendsto_atTop_iSup (monotone_truncRieszEnergy hs0.le μ))
  have htrunc_tsum : ∀ n : ℕ, truncRieszEnergy s n μ = ∑' k : ℕ, ENNReal.ofReal
      (walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2) := fun n ↦ by
    rw [truncRieszEnergy_eq_sum_walsh hs0.le n μ]
    refine (tsum_eq_sum fun k hk ↦ ?_).symm
    have hge : 2 ^ n ≤ k := not_lt.mp (mt Finset.mem_range.mpr hk)
    simp [walshCoeff_truncRieszKernel_eq_zero s hge]
  apply le_antisymm
  · rw [hsup]
    refine iSup_le fun n ↦ ?_
    rw [htrunc_tsum n]
    exact tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right
        (walshCoeff_truncRieszKernel_le_rieszKernel hs0 hs1 n k) (sq_nonneg _))
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ ?_
    have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ F, ENNReal.ofReal
        (walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2)) atTop
        (𝓝 (∑ k ∈ F, ENNReal.ofReal
          (walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2))) :=
      tendsto_finsetSum F fun k _ ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_walshCoeff_truncRieszKernel hs0 hs1 k).mul_const _)
    refine le_of_tendsto' htend fun n ↦ ?_
    calc
      (∑ k ∈ F, ENNReal.ofReal
          (walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2)) ≤
          ∑' k : ℕ, ENNReal.ofReal
            (walshCoeff (truncRieszKernel s n) k * measureWalshCoeff μ k ^ 2) :=
        sum_le_tsum F
      _ = truncRieszEnergy s n μ := (htrunc_tsum n).symm
      _ ≤ rieszEnergy s μ := hsup ▸ le_iSup (fun m ↦ truncRieszEnergy s m μ) n

/-- For `0 < s < 1` and an atomless finite Borel measure `μ`, `rieszEnergy s μ` is finite if and
only if the real series `∑ k, walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2` is
summable. -/
theorem rieszEnergy_ne_top_iff_summable_walshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    rieszEnergy s μ ≠ ⊤ ↔
      Summable (fun k : ℕ ↦ walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2 :=
    fun k ↦ mul_nonneg (walshCoeff_rieszKernel_pos hs0 hs1 k).le (sq_nonneg _)
  rw [rieszEnergy_eq_tsum_walshCoeff hs0 hs1 μ]
  constructor
  · intro hne
    have hnn : Summable (fun k : ℕ ↦
        Real.toNNReal (walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    exact (NNReal.summable_coe.mpr hnn).congr fun k ↦ Real.coe_toNNReal _ (hnonneg k)
  · intro hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    exact ENNReal.ofReal_ne_top

/-- Real-valued Walsh–Fourier–Stieltjes series representation of `(rieszEnergy s μ).toReal`
when `0 < s < 1`, `μ` is an atomless finite Borel measure, and `rieszEnergy s μ ≠ ⊤`. -/
theorem toReal_rieszEnergy_eq_tsum_walshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hI : rieszEnergy s μ ≠ ⊤) :
    (rieszEnergy s μ).toReal =
      ∑' k : ℕ, walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2 := by
  have hnonneg : ∀ k : ℕ, 0 ≤ walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2 :=
    fun k ↦ mul_nonneg (walshCoeff_rieszKernel_pos hs0 hs1 k).le (sq_nonneg _)
  have hsum := (rieszEnergy_ne_top_iff_summable_walshCoeff hs0 hs1 μ).mp hI
  rw [rieszEnergy_eq_tsum_walshCoeff hs0 hs1 μ, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

/-! ### 2. Dirac Counterexample, Theorem 3, Remark 1, and Haar Witness -/

/-- Because `rieszKernel s 0 = 0`, every Dirac point mass `Measure.dirac a` has zero `s`-energy. -/
theorem rieszEnergy_dirac (s : ℝ) (a : CantorDyadicGroup) :
    rieszEnergy s (Measure.dirac a) = 0 := by
  rw [rieszEnergy_def, lintegral_dirac' a (measurable_rieszPotential s (Measure.dirac a)),
    rieszPotential_def,
    lintegral_dirac' a (f := fun y ↦ ENNReal.ofReal (rieszKernel s (a - y))) (by fun_prop),
    sub_self, rieszKernel_zero, ENNReal.ofReal_zero]

/-- For `0 < s < 1` and any `a : CantorDyadicGroup`, the Walsh–Fourier–Stieltjes series of
`Measure.dirac a` evaluates to `⊤`. -/
theorem tsum_walshCoeff_dirac_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a : CantorDyadicGroup) :
    (∑' k : ℕ, ENNReal.ofReal
      (walshCoeff (rieszKernel s) k * measureWalshCoeff (Measure.dirac a) k ^ 2)) = ⊤ := by
  simp only [measureWalshCoeff_dirac, walsh_sq, mul_one]
  by_contra hne
  have hbound : ∀ n : ℕ, ((2 : ℝ) ^ s) ^ n ≤
      (∑' k : ℕ, ENNReal.ofReal (walshCoeff (rieszKernel s) k)).toReal := fun n ↦ by
    have hpow : ((2 : ℝ) ^ s) ^ n = (2 : ℝ) ^ ((n : ℝ) * s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    rw [hpow]
    have hle : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)) ≤
        ∑' k : ℕ, ENNReal.ofReal (walshCoeff (rieszKernel s) k) := by
      calc
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * s)) =
            ∑ k ∈ Finset.range (2 ^ n),
              ENNReal.ofReal (walshCoeff (truncRieszKernel s n) k) := by
          rw [← sum_walshCoeff_truncRieszKernel s n,
            ENNReal.ofReal_sum_of_nonneg fun k _ ↦ walshCoeff_truncRieszKernel_nonneg hs0.le n k]
        _ ≤ ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (walshCoeff (rieszKernel s) k) :=
          Finset.sum_le_sum fun k _ ↦
            ENNReal.ofReal_le_ofReal (walshCoeff_truncRieszKernel_le_rieszKernel hs0 hs1 n k)
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (walshCoeff (rieszKernel s) k) :=
          sum_le_tsum _
    simpa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * s))] using
      ENNReal.toReal_mono hne hle
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ s) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hs0)
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop
    ((∑' k : ℕ, ENNReal.ofReal (walshCoeff (rieszKernel s) k)).toReal)).exists
  exact not_lt_of_ge (hbound n) hn

/-- Counterexample showing that `[NullSingletonClass μ]` cannot be omitted in
`rieszEnergy_eq_tsum_walshCoeff`: for `Measure.dirac a` and `0 < s < 1`, the `s`-energy is `0`
whereas the Walsh–Fourier–Stieltjes series equals `⊤`. -/
theorem rieszEnergy_dirac_ne_tsum_walshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a : CantorDyadicGroup) :
    rieszEnergy s (Measure.dirac a) ≠
      ∑' k : ℕ, ENNReal.ofReal
        (walshCoeff (rieszKernel s) k * measureWalshCoeff (Measure.dirac a) k ^ 2) := by
  rw [rieszEnergy_dirac, tsum_walshCoeff_dirac_eq_top hs0 hs1 a]
  exact ENNReal.zero_ne_top

/-- Counterexample showing that Theorem 2 (`\label{Fourier}`) fails for arbitrary finite
probability measures without `[NullSingletonClass μ]`. -/
theorem not_forall_rieszEnergy_eq_tsum_walshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ¬ (∀ (μ : Measure CantorDyadicGroup) [IsProbabilityMeasure μ],
      rieszEnergy s μ =
        ∑' k : ℕ, ENNReal.ofReal (walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2)) :=
  fun h ↦ rieszEnergy_dirac_ne_tsum_walshCoeff hs0 hs1 0 (h (Measure.dirac 0))

/-- Walsh–Fourier Hausdorff dimension lower bound (Theorem 3): if `0 < s < 1` and
`E ⊆ CantorDyadicGroup` carries an atomless finite Borel measure `μ` with `μ E ≠ 0` such that
`∑ k, walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2` converges, then
`ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_summable_walshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {E : Set CantorDyadicGroup} (hμE : μ E ≠ 0)
    (hsum : Summable (fun k : ℕ ↦ walshCoeff (rieszKernel s) k * measureWalshCoeff μ k ^ 2)) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_rieszEnergy_ne_top hs0 hs1 hμE
    ((rieszEnergy_ne_top_iff_summable_walshCoeff hs0 hs1 μ).mpr hsum)

/-- Remark 1 finiteness criterion: for `0 < s < 1` and an atomless finite Borel measure `μ`,
summability of `∑ k, ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2` implies
`rieszEnergy s μ ≠ ⊤`. -/
theorem rieszEnergy_ne_top_of_summable_rpow_measureWalshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hsum : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2)) :
    rieszEnergy s μ ≠ ⊤ :=
  (rieszEnergy_ne_top_iff_summable_walshCoeff hs0 hs1 μ).mpr
    ((summable_walshCoeff_rieszKernel_iff_rpow hs0 hs1 μ).mpr hsum)

/-- Weighted Walsh–Fourier Hausdorff dimension lower bound (Remark 1): if `0 < s < 1` and
`E ⊆ CantorDyadicGroup` carries an atomless finite Borel measure `μ` with `μ E ≠ 0` and
`Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2)`, then
`ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_summable_rpow_measureWalshCoeff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {E : Set CantorDyadicGroup} (hμE : μ E ≠ 0)
    (hsum : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ (s - 1) * measureWalshCoeff μ (k + 1) ^ 2)) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_rieszEnergy_ne_top hs0 hs1 hμE
    (rieszEnergy_ne_top_of_summable_rpow_measureWalshCoeff hs0 hs1 hsum)

/-- Joint-hypothesis non-vacuity witness instantiating Theorem 2, Theorem 3, and Remark 1 for
`s = 1 / 2`, `μ = haar`, and `E = Set.univ`. -/
theorem nonvacuity_walshFourier_haar :
    rieszEnergy (1 / 2) haar =
      ∑' k : ℕ, ENNReal.ofReal
        (walshCoeff (rieszKernel (1 / 2)) k * measureWalshCoeff haar k ^ 2) ∧
    Summable (fun k : ℕ ↦
      walshCoeff (rieszKernel (1 / 2)) k * measureWalshCoeff haar k ^ 2) ∧
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) * measureWalshCoeff haar (k + 1) ^ 2) ∧
    rieszEnergy (1 / 2) haar ≠ ⊤ ∧
    ENNReal.ofReal (1 / 2) ≤ dimH (Set.univ : Set CantorDyadicGroup) := by
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hμE : haar (Set.univ : Set CantorDyadicGroup) ≠ 0 := by simp
  have hsum_rpow : Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) * measureWalshCoeff haar (k + 1) ^ 2) := by
    have hzero : (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ ((1 / 2 : ℝ) - 1) * measureWalshCoeff haar (k + 1) ^ 2) =
        fun _ ↦ 0 := funext fun k ↦ by simp [measureWalshCoeff_haar]
    rw [hzero]
    exact summable_zero
  have hsum_walsh : Summable (fun k : ℕ ↦
      walshCoeff (rieszKernel (1 / 2)) k * measureWalshCoeff haar k ^ 2) :=
    (summable_walshCoeff_rieszKernel_iff_rpow hs0 hs1 haar).mpr hsum_rpow
  exact ⟨rieszEnergy_eq_tsum_walshCoeff hs0 hs1 haar, hsum_walsh, hsum_rpow,
    rieszEnergy_ne_top_of_summable_rpow_measureWalshCoeff hs0 hs1 hsum_rpow,
    ofReal_le_dimH_of_summable_walshCoeff hs0 hs1 hμE hsum_walsh⟩

end Papers.arxiv_2509_12054
