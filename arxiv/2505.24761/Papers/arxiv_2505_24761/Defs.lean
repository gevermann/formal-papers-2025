module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On Strong Markushevich bases
   $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a
   subspace of $H^2 (\mathbb{D})$", arXiv:2505.24761, https://arxiv.org/abs/2505.24761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.Complex.WeightedHardy.DiskBridges
public import PaperLib.Analysis.Fourier.LuxemburgKorevaar.Distance
public import PaperLib.Analysis.InnerProductSpace.SpectralSynthesis

import PaperLib.Analysis.Approximation.MuntzSzasz
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Core Definitions and Canonical Carriers for Muntz Systems and $H^2(\mathbb{D}, \Lambda)$

Defines the canonical Hilbert-space carriers for Muntz power systems $\{t^{\lambda_n}\}$ in
$L^2((0, 1), \mathbb{C})$, the Luxemburg--Korevaar exponent condition, the open and closed-slit
unit disks, and the lacunary Hardy subspace $H^2(\mathbb{D}, \Lambda) \subset H^2(\mathbb{D})$,
together with the quadratic-exponent example $f(z) = \sum_{n=1}^\infty n^{-1} z^{n^2}$.

## Main declarations

* `unitOpenMeasure`, `muntzPowerFun`, `muntzUnitLp`, `muntzSubSpanClosure`, `muntzSpanClosure`,
  `muntzSpanVec`: Muntz power system and closed span in `L²((0, 1), ℂ)`.
* `isMuntzExpCondition_iff_strictMono_iInf_pos`, `IsNatLKCondition`,
  `IsNatLKCondition.isMuntzExpCondition`: equivalences for the Luxemburg--Korevaar exponent
  condition on real and positive-integer sequences.
* `openSlitDiskOfRadius`, `paperSlitDiskOfRadius`, `openSlitDisk`, `paperSlitDisk`: open slit
  disk `𝔻 \ (-1, 0]` and the slit disk `𝔻 \ (-1, 0)`.
* `hardyLambdaSubmodule`, `tauCetiHardyLambdaSubmodule`, `hardyLambdaSubmoduleEquiv`,
  `mem_hardyLambdaSubmodule_iff_exists_hasSum`, `exampleHardySq`: lacunary Hardy space
  $H^2(\mathbb{D}, \Lambda)$ and concrete quadratic-exponent witness.

## Source correspondence

* `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`):
  - Eq. `\ref{LKcondition}` (L61-66): `MeasureTheory.IsMuntzExpCondition`,
    `isMuntzExpCondition_iff_strictMono_iInf_pos`, `muntzUnitLp`, `muntzSpanClosure`.
  - Slit disk $\mathbb{D}^*$ (L70-71, L120): `openSlitDisk`, `paperSlitDisk`.
  - Definition & Example (L238-252): `IsNatLKCondition`, `hardyLambdaSubmodule`,
    `mem_hardyLambdaSubmodule_iff_exists_hasSum`, `exampleHardySq`,
    `exampleHardySq_mem_hardyLambdaSubmodule`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for slit-disk endpoint notes.
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2505_24761

/-! ### 1. Muntz Power System in $L^2((0, 1), \mathbb{C})$ -/

section MuntzPowerLp

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
abbrev unitOpenMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- `unitOpenMeasure` is a finite measure of total mass `1`. -/
theorem isFiniteMeasure_unitOpenMeasure : IsFiniteMeasure unitOpenMeasure :=
  ⟨by
    rw [unitOpenMeasure, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top⟩

/-- `unitOpenMeasure` coincides with Lebesgue measure restricted to `[0, 1]`. -/
theorem unitOpenMeasure_eq_Icc :
    unitOpenMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- Complex-valued real power function `t ↦ ((t ^ lam : ℝ) : ℂ)` for Muntz systems on `(0, 1)`. -/
def muntzPowerFun (lam t : ℝ) : ℂ := ((t ^ lam : ℝ) : ℂ)

/-- Definitional unfolding of `muntzPowerFun`. -/
theorem muntzPowerFun_def (lam t : ℝ) :
    muntzPowerFun lam t = ((t ^ lam : ℝ) : ℂ) := by rfl

/-- Evaluation lemma for `muntzPowerFun`. -/
@[simp, grind =]
theorem muntzPowerFun_apply (lam t : ℝ) :
    muntzPowerFun lam t = ((t ^ lam : ℝ) : ℂ) := by rfl

/-- On `[0, ∞)`, `muntzPowerFun lam t` equals the complex power `(t : ℂ) ^ (lam : ℂ)`. -/
theorem muntzPowerFun_eq_cpow_of_nonneg (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    muntzPowerFun lam t = (t : ℂ) ^ (lam : ℂ) := by
  rw [muntzPowerFun_apply, Complex.ofReal_cpow ht]

/-- For `lam > -1 / 2`, `muntzPowerFun lam` lies in `L²((0, 1), ℂ)`. -/
theorem memLp_muntzPowerFun {lam : ℝ} (hlam : -1 / 2 < lam) :
    MemLp (muntzPowerFun lam) 2 unitOpenMeasure := by
  have hreal : MemLp (fun t : ℝ ↦ t ^ lam) 2 unitIntervalMeasure :=
    MeasureTheory.memLp_rpow_two_restrict_Icc hlam
  change MemLp (fun t : ℝ ↦ t ^ lam) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) at hreal
  rw [← unitOpenMeasure_eq_Icc] at hreal
  exact hreal.ofReal

/-- The Muntz power vector `e_lam(t) = t^lam` in `L²((0, 1), ℂ)` for `lam > -1 / 2`. -/
def muntzUnitLp (lam : ℝ) (hlam : -1 / 2 < lam) : Lp ℂ 2 unitOpenMeasure :=
  (memLp_muntzPowerFun hlam).toLp (muntzPowerFun lam)

/-- Definitional unfolding of `muntzUnitLp`. -/
theorem muntzUnitLp_def (lam : ℝ) (hlam : -1 / 2 < lam) :
    muntzUnitLp lam hlam = (memLp_muntzPowerFun hlam).toLp (muntzPowerFun lam) := by rfl

/-- Almost-everywhere evaluation of `muntzUnitLp lam hlam` on `(0, 1)`. -/
theorem coeFn_muntzUnitLp_ae (lam : ℝ) (hlam : -1 / 2 < lam) :
    (muntzUnitLp lam hlam : ℝ → ℂ) =ᵐ[unitOpenMeasure] muntzPowerFun lam :=
  MemLp.coeFn_toLp (memLp_muntzPowerFun hlam)

/-- Exact inner product of two Muntz power vectors in `L²((0, 1), ℂ)`. -/
@[simp, grind =]
theorem inner_muntzUnitLp {α β : ℝ} (hα : -1 / 2 < α) (hβ : -1 / 2 < β) :
    ⟪muntzUnitLp α hα, muntzUnitLp β hβ⟫_ℂ = (((1 / (α + β + 1) : ℝ)) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪muntzUnitLp α hα t, muntzUnitLp β hβ t⟫_ℂ) =ᵐ[unitOpenMeasure]
      fun t : ℝ ↦ ((t ^ (α + β) : ℝ) : ℂ) := by
    filter_upwards [coeFn_muntzUnitLp_ae α hα, coeFn_muntzUnitLp_ae β hβ,
      ae_restrict_mem measurableSet_Ioo] with t htα htβ ht
    rw [htα, htβ, muntzPowerFun_apply, muntzPowerFun_apply, RCLike.inner_apply,
      Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm, ← Real.rpow_add ht.1]
  rw [integral_congr_ae hae, integral_complex_ofReal, unitOpenMeasure,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

/-- Exact squared `L²((0, 1), ℂ)` norm of `muntzUnitLp lam hlam`. -/
theorem norm_muntzUnitLp_sq {lam : ℝ} (hlam : -1 / 2 < lam) :
    ‖muntzUnitLp lam hlam‖ ^ 2 = 1 / (2 * lam + 1) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_muntzUnitLp hlam hlam, RCLike.re_to_complex,
    Complex.ofReal_re]
  congr 1; ring

/-- For `0 ≤ lam`, `‖muntzUnitLp lam hlam‖ ≤ 1`. -/
theorem norm_muntzUnitLp_le_one {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : -1 / 2 < lam) :
    ‖muntzUnitLp lam hlam‖ ≤ 1 := by
  have hsq : ‖muntzUnitLp lam hlam‖ ^ 2 ≤ 1 ^ 2 := by
    rw [norm_muntzUnitLp_sq hlam, one_pow, div_le_one (by linarith)]
    linarith
  nlinarith [norm_nonneg (muntzUnitLp lam hlam)]

/-- Every `muntzUnitLp lam hlam` is nonzero in `L²((0, 1), ℂ)`. -/
theorem muntzUnitLp_ne_zero {lam : ℝ} (hlam : -1 / 2 < lam) :
    muntzUnitLp lam hlam ≠ 0 := by
  intro h0
  have hsq : ‖muntzUnitLp lam hlam‖ ^ 2 = 0 := by simp [h0]
  rw [norm_muntzUnitLp_sq hlam] at hsq
  have hpos : (0 : ℝ) < 1 / (2 * lam + 1) := div_pos zero_lt_one (by linarith)
  linarith

/-- Closed complex linear span in `L²((0, 1), ℂ)` of `{t^(Λ k) : k ∈ S}`. -/
def muntzSubSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (S : Set ℕ) :
    Submodule ℂ (Lp ℂ 2 unitOpenMeasure) :=
  (Submodule.span ℂ ((fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛ k)) '' S)).topologicalClosure

/-- Definitional unfolding of `muntzSubSpanClosure`. -/
theorem muntzSubSpanClosure_def (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (S : Set ℕ) :
    muntzSubSpanClosure Λ hΛ S =
      (Submodule.span ℂ ((fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛ k)) '' S)).topologicalClosure := by
  rfl

/-- Closed complex linear span `overline{M_Λ}` in `L²((0, 1), ℂ)`. -/
def muntzSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) :
    Submodule ℂ (Lp ℂ 2 unitOpenMeasure) :=
  muntzSubSpanClosure Λ hΛ Set.univ

/-- Definitional unfolding of `muntzSpanClosure`. -/
theorem muntzSpanClosure_def (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) :
    muntzSpanClosure Λ hΛ = muntzSubSpanClosure Λ hΛ Set.univ := by rfl

/-- Unfolding `muntzSpanClosure` as the topological closure of the full range span. -/
theorem muntzSpanClosure_eq_range (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) :
    muntzSpanClosure Λ hΛ =
      (Submodule.span ℂ (Set.range fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛ k))).topologicalClosure := by
  rw [muntzSpanClosure_def, muntzSubSpanClosure_def, Set.image_univ]

/-- Subset monotonicity of `muntzSubSpanClosure`. -/
theorem muntzSubSpanClosure_mono {Λ : ℕ → ℝ} {hΛ : ∀ k, -1 / 2 < Λ k} {S T : Set ℕ}
    (hST : S ⊆ T) :
    muntzSubSpanClosure Λ hΛ S ≤ muntzSubSpanClosure Λ hΛ T := by
  rw [muntzSubSpanClosure_def, muntzSubSpanClosure_def]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono hST))

/-- `muntzSubSpanClosure` is closed in `L²((0, 1), ℂ)`. -/
theorem isClosed_muntzSubSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (S : Set ℕ) :
    IsClosed (muntzSubSpanClosure Λ hΛ S : Set (Lp ℂ 2 unitOpenMeasure)) := by
  rw [muntzSubSpanClosure_def]
  exact Submodule.isClosed_topologicalClosure _

/-- `muntzSpanClosure` is closed in `L²((0, 1), ℂ)`. -/
theorem isClosed_muntzSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) :
    IsClosed (muntzSpanClosure Λ hΛ : Set (Lp ℂ 2 unitOpenMeasure)) :=
  isClosed_muntzSubSpanClosure Λ hΛ Set.univ

/-- `muntzUnitLp (Λ k)` belongs to `muntzSubSpanClosure Λ hΛ S` for `k ∈ S`. -/
theorem muntzUnitLp_mem_muntzSubSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k)
    {S : Set ℕ} {k : ℕ} (hk : k ∈ S) :
    muntzUnitLp (Λ k) (hΛ k) ∈ muntzSubSpanClosure Λ hΛ S := by
  rw [muntzSubSpanClosure_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- `muntzUnitLp (Λ k)` belongs to `muntzSpanClosure Λ hΛ`. -/
theorem muntzUnitLp_mem_muntzSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (k : ℕ) :
    muntzUnitLp (Λ k) (hΛ k) ∈ muntzSpanClosure Λ hΛ := by
  rw [muntzSpanClosure_def]
  exact muntzUnitLp_mem_muntzSubSpanClosure Λ hΛ (Set.mem_univ k)

/-- The `k`-th Muntz power vector viewed in the Hilbert subspace `muntzSpanClosure`. -/
def muntzSpanVec (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (k : ℕ) :
    ↥(muntzSpanClosure Λ hΛ) :=
  ⟨muntzUnitLp (Λ k) (hΛ k), muntzUnitLp_mem_muntzSpanClosure Λ hΛ k⟩

/-- Coercion of `muntzSpanVec` to the ambient `L²((0, 1), ℂ)` space. -/
@[simp]
theorem coe_muntzSpanVec (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (k : ℕ) :
    (muntzSpanVec Λ hΛ k : Lp ℂ 2 unitOpenMeasure) = muntzUnitLp (Λ k) (hΛ k) := by rfl

/-- Every `muntzSpanVec Λ hΛ k` is nonzero. -/
theorem muntzSpanVec_ne_zero (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) (k : ℕ) :
    muntzSpanVec Λ hΛ k ≠ 0 := by
  intro h0
  exact muntzUnitLp_ne_zero (hΛ k) (congrArg Subtype.val h0)

/-- The Muntz family `muntzSpanVec Λ hΛ` is complete in `muntzSpanClosure Λ hΛ`. -/
theorem isCompleteFamily_muntzSpanVec (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) :
    InnerProductSpace.IsCompleteFamily ℂ (muntzSpanVec Λ hΛ) := by
  have : CompleteSpace ↥(muntzSpanClosure Λ hΛ) :=
    (isClosed_muntzSpanClosure Λ hΛ).completeSpace_coe
  rw [InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero]
  intro x hx
  have hx_orth : (x : Lp ℂ 2 unitOpenMeasure) ∈ (muntzSpanClosure Λ hΛ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [muntzSpanClosure_eq_range] at hy
    have hclosed :
        IsClosed {z : Lp ℂ 2 unitOpenMeasure | ⟪z, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (Submodule.span ℂ (Set.range fun k : ℕ ↦ muntzUnitLp (Λ k) (hΛ k)) :
        Set (Lp ℂ 2 unitOpenMeasure)) ⊆
        {z : Lp ℂ 2 unitOpenMeasure | ⟪z, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0} := by
      intro z hz
      change ⟪z, (x : Lp ℂ 2 unitOpenMeasure)⟫_ℂ = 0
      induction hz using Submodule.span_induction with
      | mem u hu =>
          rcases hu with ⟨k, rfl⟩
          exact hx k
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    exact closure_minimal hsub hclosed hy
  exact Subtype.ext
    (inner_self_eq_zero.mp ((Submodule.mem_orthogonal (muntzSpanClosure Λ hΛ) _).mp hx_orth _ x.2))

/-- Separability of the closed Muntz subspace `muntzSpanClosure Λ hΛ`. -/
theorem separableSpace_muntzSpanClosure (Λ : ℕ → ℝ) (hΛ : ∀ k, -1 / 2 < Λ k) :
    TopologicalSpace.SeparableSpace ↥(muntzSpanClosure Λ hΛ) := by
  classical
  let v := muntzSpanVec Λ hΛ
  let φ : ((N : ℕ) × (Fin N → ℚ × ℚ)) → ↥(muntzSpanClosure Λ hΛ) := fun ⟨N, g⟩ ↦
    ∑ i : Fin N, ((((g i).1 : ℝ) : ℂ) + (((g i).2 : ℝ) : ℂ) * Complex.I) • v i.1
  refine ⟨⟨Set.range φ, Set.countable_range φ, Metric.dense_iff.mpr fun x r hr ↦ ?_⟩⟩
  have hdense : Dense (Submodule.span ℂ (Set.range v) : Set ↥(muntzSpanClosure Λ hΛ)) :=
    InnerProductSpace.isCompleteFamily_iff.mp (isCompleteFamily_muntzSpanVec Λ hΛ)
  obtain ⟨y, hy_dist, hy_mem⟩ := Metric.dense_iff.mp hdense x (r / 2) (half_pos hr)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_mem
  let N : ℕ := c.support.sup id + 1
  have hsub : c.support ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hy_eq : y = ∑ i : Fin N, c i.1 • v i.1 := by
    rw [← hc, Finsupp.sum, Finset.sum_subset hsub (fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, zero_smul])]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ c k • v k) N).symm
  let M : ℝ := (∑ i : Fin N, ‖v i.1‖) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hrat : ∀ z : ℂ, ∃ p : ℚ × ℚ,
      ‖z - (((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I)‖ < r / (2 * M) := by
    intro z
    have hδ : 0 < r / (4 * M) := by positivity
    obtain ⟨q₁, hq₁⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.re (r / (4 * M)) hδ
    obtain ⟨q₂, hq₂⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast z.im (r / (4 * M)) hδ
    refine ⟨(q₁, q₂), ?_⟩
    have hdecomp : z - (((q₁ : ℝ) : ℂ) + ((q₂ : ℝ) : ℂ) * Complex.I) =
        (((z.re - (q₁ : ℝ)) : ℝ) : ℂ) + (((z.im - (q₂ : ℝ)) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖(((z.re - (q₁ : ℝ)) : ℝ) : ℂ) + (((z.im - (q₂ : ℝ)) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((z.re - (q₁ : ℝ)) : ℝ) : ℂ)‖ + ‖(((z.im - (q₂ : ℝ)) : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |z.re - (q₁ : ℝ)| + |z.im - (q₂ : ℝ)| := by
          rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
          simp only [Real.norm_eq_abs]
      _ < r / (4 * M) + r / (4 * M) := by
          rw [Real.dist_eq] at hq₁ hq₂
          exact add_lt_add hq₁ hq₂
      _ = r / (2 * M) := by ring
  choose p hp using hrat
  let g : Fin N → ℚ × ℚ := fun i ↦ p (c i.1)
  have hsub_eq : y - φ ⟨N, g⟩ = ∑ i : Fin N,
      (c i.1 - ((((p (c i.1)).1 : ℝ) : ℂ) + (((p (c i.1)).2 : ℝ) : ℂ) * Complex.I)) • v i.1 := by
    rw [hy_eq]
    dsimp only [φ, g]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
  have hdist_yg : dist y (φ ⟨N, g⟩) < r / 2 := by
    rw [dist_eq_norm, hsub_eq]
    calc ‖∑ i : Fin N,
            (c i.1 - ((((p (c i.1)).1 : ℝ) : ℂ) + (((p (c i.1)).2 : ℝ) : ℂ) * Complex.I)) •
              v i.1‖
        ≤ ∑ i : Fin N,
            ‖(c i.1 - ((((p (c i.1)).1 : ℝ) : ℂ) + (((p (c i.1)).2 : ℝ) : ℂ) * Complex.I)) •
              v i.1‖ := norm_sum_le _ _
      _ = ∑ i : Fin N,
            ‖c i.1 - ((((p (c i.1)).1 : ℝ) : ℂ) + (((p (c i.1)).2 : ℝ) : ℂ) * Complex.I)‖ *
              ‖v i.1‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
      _ ≤ ∑ i : Fin N, (r / (2 * M)) * ‖v i.1‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hp (c i.1)).le (norm_nonneg _)
      _ = (r / (2 * M)) * ∑ i : Fin N, ‖v i.1‖ := (Finset.mul_sum _ _ _).symm
      _ < (r / (2 * M)) * M := by
          gcongr
          linarith
      _ = r / 2 := by field_simp
  refine ⟨φ ⟨N, g⟩, ?_, ⟨⟨N, g⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm] at hy_dist ⊢
  calc dist x (φ ⟨N, g⟩) ≤ dist x y + dist y (φ ⟨N, g⟩) := dist_triangle x y (φ ⟨N, g⟩)
    _ < r / 2 + r / 2 := add_lt_add hy_dist hdist_yg
    _ = r := add_halves r

end MuntzPowerLp

/-! ### 2. Luxemburg--Korevaar Exponent Condition -/

section ExponentCondition

/-- Equivalence between the paper's Luxemburg--Korevaar condition (strictly increasing positive
sequence with positive infimum gap and summable reciprocals) and
`MeasureTheory.IsMuntzExpCondition`. -/
theorem isMuntzExpCondition_iff_strictMono_iInf_pos (Λ : ℕ → ℝ) :
    MeasureTheory.IsMuntzExpCondition Λ ↔
      StrictMono Λ ∧ (∀ k : ℕ, 0 < Λ k) ∧ 0 < (⨅ k : ℕ, Λ (k + 1) - Λ k) ∧
        Summable (fun k : ℕ ↦ (Λ k)⁻¹) := by
  constructor
  · intro hΛ
    obtain ⟨c, hc, hsep⟩ := hΛ.exists_sep
    have hbdd : BddBelow (Set.range fun k : ℕ ↦ Λ (k + 1) - Λ k) :=
      ⟨c, by rintro _ ⟨k, rfl⟩; exact hsep k⟩
    refine ⟨hΛ.strictMono, hΛ.pos, ?_, hΛ.summable_inv⟩
    exact lt_of_lt_of_le hc (le_ciInf fun k ↦ hsep k)
  · rintro ⟨_, hpos, hinf, hsum⟩
    have hbdd : BddBelow (Set.range fun k : ℕ ↦ Λ (k + 1) - Λ k) := by
      refine ⟨0, by rintro _ ⟨k, rfl⟩; linarith [‹StrictMono Λ› (Nat.lt_succ_self k)]⟩
    refine ⟨hpos, ⟨⨅ k : ℕ, Λ (k + 1) - Λ k, hinf, fun k ↦ ciInf_le hbdd k⟩, hsum⟩

/-- The Luxemburg--Korevaar condition for a strictly increasing positive-integer sequence
`Λ : ℕ → ℕ`: positivity `0 < Λ k`, strict monotonicity `StrictMono Λ`, and reciprocal summability
`∑' k, ((Λ k : ℝ))⁻¹ < ∞` (uniform gap `1 ≤ Λ (k + 1) - Λ k` holds automatically in `ℕ`). -/
def IsNatLKCondition (Λ : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, 0 < Λ k) ∧ StrictMono Λ ∧ Summable (fun k : ℕ ↦ ((Λ k : ℝ))⁻¹)

/-- Definitional unfolding of `IsNatLKCondition`. -/
theorem isNatLKCondition_def (Λ : ℕ → ℕ) :
    IsNatLKCondition Λ =
      ((∀ k : ℕ, 0 < Λ k) ∧ StrictMono Λ ∧ Summable (fun k : ℕ ↦ ((Λ k : ℝ))⁻¹)) := by rfl

/-- Characterization of `IsNatLKCondition`. -/
@[simp, grind =]
theorem isNatLKCondition_iff (Λ : ℕ → ℕ) :
    IsNatLKCondition Λ ↔
      (∀ k : ℕ, 0 < Λ k) ∧ StrictMono Λ ∧ Summable (fun k : ℕ ↦ ((Λ k : ℝ))⁻¹) := Iff.rfl

/-- Positivity projection from `IsNatLKCondition`. -/
theorem IsNatLKCondition.pos {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ) (k : ℕ) : 0 < Λ k :=
  hΛ.1 k

/-- Strict monotonicity projection from `IsNatLKCondition`. -/
theorem IsNatLKCondition.strictMono {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ) : StrictMono Λ :=
  hΛ.2.1

/-- Reciprocal summability projection from `IsNatLKCondition`. -/
theorem IsNatLKCondition.summable_inv {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ) :
    Summable (fun k : ℕ ↦ ((Λ k : ℝ))⁻¹) := hΛ.2.2

/-- Every natural-number sequence satisfying `IsNatLKCondition` induces a real sequence
satisfying `MeasureTheory.IsMuntzExpCondition`. -/
theorem IsNatLKCondition.isMuntzExpCondition {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ) :
    MeasureTheory.IsMuntzExpCondition (fun k : ℕ ↦ (Λ k : ℝ)) := by
  refine ⟨fun k ↦ Nat.cast_pos.mpr (hΛ.pos k), ⟨1, zero_lt_one, fun k ↦ ?_⟩, hΛ.summable_inv⟩
  have hk : Λ k + 1 ≤ Λ (k + 1) := hΛ.strictMono (Nat.lt_succ_self k)
  have hk' : (Λ k : ℝ) + 1 ≤ (Λ (k + 1) : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hk
  linarith

/-- Equivalence between `IsNatLKCondition Λ` and `MeasureTheory.IsMuntzExpCondition` for
natural-number sequences. -/
theorem isNatLKCondition_iff_isMuntzExpCondition (Λ : ℕ → ℕ) :
    IsNatLKCondition Λ ↔ MeasureTheory.IsMuntzExpCondition (fun k : ℕ ↦ (Λ k : ℝ)) :=
  ⟨IsNatLKCondition.isMuntzExpCondition, fun h ↦
    ⟨fun k ↦ Nat.cast_pos.mp (h.pos k),
      fun _ _ hmn ↦ Nat.cast_lt.mp (h.strictMono hmn), h.summable_inv⟩⟩

end ExponentCondition

/-! ### 3. Slit Unit Disks -/

section SlitDisks

/-- The open slit disk `B(0, R) \ (-R, 0]` where `Complex.log` is analytic. -/
def openSlitDiskOfRadius (R : ℝ) : Set ℂ :=
  Complex.slitPlane ∩ Metric.ball (0 : ℂ) R

/-- Definitional unfolding of `openSlitDiskOfRadius`. -/
theorem openSlitDiskOfRadius_def (R : ℝ) :
    openSlitDiskOfRadius R = Complex.slitPlane ∩ Metric.ball (0 : ℂ) R := by rfl

/-- Membership characterization for `openSlitDiskOfRadius`. -/
@[simp, grind =]
theorem mem_openSlitDiskOfRadius_iff {R : ℝ} {z : ℂ} :
    z ∈ openSlitDiskOfRadius R ↔ z ∈ Complex.slitPlane ∧ ‖z‖ < R := by
  simp [openSlitDiskOfRadius_def, Metric.mem_ball, dist_zero_right]

/-- The slit disk `B(0, R) \ (-R, 0)` (including `0`, omitting the negative open segment). -/
def paperSlitDiskOfRadius (R : ℝ) : Set ℂ :=
  Metric.ball (0 : ℂ) R \ {z : ℂ | z.im = 0 ∧ -R < z.re ∧ z.re < 0}

/-- Definitional unfolding of `paperSlitDiskOfRadius`. -/
theorem paperSlitDiskOfRadius_def (R : ℝ) :
    paperSlitDiskOfRadius R =
      Metric.ball (0 : ℂ) R \ {z : ℂ | z.im = 0 ∧ -R < z.re ∧ z.re < 0} := by rfl

/-- Membership characterization for `paperSlitDiskOfRadius`. -/
@[simp, grind =]
theorem mem_paperSlitDiskOfRadius_iff {R : ℝ} {z : ℂ} :
    z ∈ paperSlitDiskOfRadius R ↔ ‖z‖ < R ∧ ¬ (z.im = 0 ∧ -R < z.re ∧ z.re < 0) := by
  simp [paperSlitDiskOfRadius_def, Metric.mem_ball, dist_zero_right]

/-- The open slit unit disk `𝔻 \ (-1, 0]`. -/
abbrev openSlitDisk : Set ℂ := openSlitDiskOfRadius 1

/-- The slit unit disk `𝔻 \ (-1, 0)` as written in the paper. -/
abbrev paperSlitDisk : Set ℂ := paperSlitDiskOfRadius 1

/-- `openSlitDiskOfRadius R` is open in `ℂ`. -/
theorem isOpen_openSlitDiskOfRadius (R : ℝ) : IsOpen (openSlitDiskOfRadius R) := by
  rw [openSlitDiskOfRadius_def]
  exact Complex.isOpen_slitPlane.inter Metric.isOpen_ball

/-- `openSlitDiskOfRadius R` is contained in `paperSlitDiskOfRadius R`. -/
theorem openSlitDiskOfRadius_subset_paperSlitDiskOfRadius (R : ℝ) :
    openSlitDiskOfRadius R ⊆ paperSlitDiskOfRadius R := by
  intro z hz
  rw [mem_openSlitDiskOfRadius_iff] at hz
  rw [mem_paperSlitDiskOfRadius_iff]
  refine ⟨hz.2, fun hneg ↦ ?_⟩
  rcases hz.1 with hre | him
  · linarith [hneg.2.2]
  · exact him hneg.1

/-- `openSlitDiskOfRadius R` is preconnected for every `R : ℝ`. -/
theorem isPreconnected_openSlitDiskOfRadius (R : ℝ) :
    IsPreconnected (openSlitDiskOfRadius R) := by
  by_cases hR : 0 < R
  · let U₁ : Set ℂ := {z ∈ Metric.ball (0 : ℂ) R | 0 < z.re}
    let U₂ : Set ℂ := {z ∈ Metric.ball (0 : ℂ) R | 0 < z.im}
    let U₃ : Set ℂ := {z ∈ Metric.ball (0 : ℂ) R | z.im < 0}
    have hconv₁ : Convex ℝ U₁ :=
      (convex_ball (0 : ℂ) R).inter (convex_halfSpace_gt Complex.reLm.isLinear 0)
    have hconv₂ : Convex ℝ U₂ :=
      (convex_ball (0 : ℂ) R).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
    have hconv₃ : Convex ℝ U₃ :=
      (convex_ball (0 : ℂ) R).inter (convex_halfSpace_lt Complex.imLm.isLinear 0)
    have h12 : (U₁ ∩ U₂).Nonempty := by
      refine ⟨⟨R / 4, R / 4⟩, ⟨⟨?_, by dsimp; linarith⟩, ⟨?_, by dsimp; linarith⟩⟩⟩
      all_goals
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖(⟨R / 4, R / 4⟩ : ℂ)‖ < R := by
          have hnorm : ‖(⟨R / 4, R / 4⟩ : ℂ)‖ ≤ |R / 4| + |R / 4| := by
            calc ‖(⟨R / 4, R / 4⟩ : ℂ)‖ = ‖((R / 4 : ℝ) : ℂ) + ((R / 4 : ℝ) : ℂ) * Complex.I‖ := by
                  congr 1; apply Complex.ext <;> simp
              _ ≤ ‖((R / 4 : ℝ) : ℂ)‖ + ‖((R / 4 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |R / 4| + |R / 4| := by simp [abs_div]
          rw [abs_of_pos (by linarith)] at hnorm
          linarith
        exact hsq
    have h13 : (U₁ ∩ U₃).Nonempty := by
      refine ⟨⟨R / 4, -(R / 4)⟩, ⟨⟨?_, by dsimp; linarith⟩, ⟨?_, by dsimp; linarith⟩⟩⟩
      all_goals
        rw [Metric.mem_ball, dist_zero_right]
        have hnorm : ‖(⟨R / 4, -(R / 4)⟩ : ℂ)‖ ≤ |R / 4| + |-(R / 4)| := by
          calc ‖(⟨R / 4, -(R / 4)⟩ : ℂ)‖ =
                ‖((R / 4 : ℝ) : ℂ) + ((-(R / 4) : ℝ) : ℂ) * Complex.I‖ := by
                  congr 1; apply Complex.ext <;> simp
            _ ≤ ‖((R / 4 : ℝ) : ℂ)‖ + ‖((-(R / 4) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |R / 4| + |-(R / 4)| := by simp [abs_div]
        rw [abs_neg, abs_of_pos (by linarith)] at hnorm
        linarith
    have hunion : openSlitDiskOfRadius R = U₁ ∪ U₂ ∪ U₃ := by
      ext z
      simp only [mem_openSlitDiskOfRadius_iff, Complex.mem_slitPlane_iff, mem_union,
        Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, U₁, U₂, U₃]
      constructor
      · rintro ⟨hsp, hnorm⟩
        rcases hsp with hre | him
        · exact Or.inl (Or.inl ⟨hnorm, hre⟩)
        · rcases lt_trichotomy z.im 0 with hlt | heq | hgt
          · exact Or.inr ⟨hnorm, hlt⟩
          · exact (him heq).elim
          · exact Or.inl (Or.inr ⟨hnorm, hgt⟩)
      · rintro ((⟨hnorm, hre⟩ | ⟨hnorm, him⟩) | ⟨hnorm, him⟩)
        · exact ⟨Or.inl hre, hnorm⟩
        · exact ⟨Or.inr him.ne', hnorm⟩
        · exact ⟨Or.inr him.ne, hnorm⟩
    rw [hunion]
    refine (hconv₁.isPreconnected.union' h12 hconv₂.isPreconnected).union' ?_ hconv₃.isPreconnected
    exact h13.mono (Set.inter_subset_inter_left U₃ Set.subset_union_left)
  · have hmt : openSlitDiskOfRadius R = ∅ := by
      ext z
      simp only [mem_openSlitDiskOfRadius_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      linarith [norm_nonneg z]
    rw [hmt]
    exact isPreconnected_empty

/-- Every `t ∈ (0, 1)` embeds into `openSlitDisk`. -/
theorem ofReal_mem_openSlitDisk {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ openSlitDisk := by
  rw [mem_openSlitDiskOfRadius_iff]
  refine ⟨Or.inl (by simp [ht.1]), ?_⟩
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2

/-- Every `t ∈ [0, 1)` embeds into `paperSlitDisk`. -/
theorem ofReal_mem_paperSlitDisk {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (t : ℂ) ∈ paperSlitDisk := by
  rw [mem_paperSlitDiskOfRadius_iff]
  refine ⟨?_, fun h ↦ by simp only [Complex.ofReal_re] at h; linarith [ht.1, h.2.2]⟩
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2

end SlitDisks

/-! ### 4. The Lacunary Hardy Subspace $H^2(\mathbb{D}, \Lambda)$ -/

section HardyLambda

/-- The lacunary Hardy subspace `H²(𝔻, Λ) ⊂ Complex.DiskHardySpace 2` consisting of functions
whose Taylor (equivalently boundary Fourier) coefficients vanish at all `k ∉ Set.range Λ`. -/
def hardyLambdaSubmodule (Λ : ℕ → ℕ) : Submodule ℂ (Complex.DiskHardySpace 2) where
  carrier := {f : Complex.DiskHardySpace 2 |
    ∀ k : ℕ, k ∉ Set.range Λ → Complex.DiskHardySpace.taylorCoeffCLM 2 k f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg k hk := by rw [map_add, hf k hk, hg k hk, add_zero]
  smul_mem' c f hf k hk := by rw [map_smul, hf k hk, smul_zero]

/-- Membership characterization for `hardyLambdaSubmodule Λ`. -/
@[simp, grind =]
theorem mem_hardyLambdaSubmodule_iff (Λ : ℕ → ℕ) (f : Complex.DiskHardySpace 2) :
    f ∈ hardyLambdaSubmodule Λ ↔
      ∀ k : ℕ, k ∉ Set.range Λ → Complex.DiskHardySpace.taylorCoeffCLM 2 k f = 0 := Iff.rfl

/-- Definitional unfolding of `hardyLambdaSubmodule Λ`. -/
theorem hardyLambdaSubmodule_def (Λ : ℕ → ℕ) :
    (hardyLambdaSubmodule Λ : Set (Complex.DiskHardySpace 2)) =
      {f : Complex.DiskHardySpace 2 |
        ∀ k : ℕ, k ∉ Set.range Λ → Complex.DiskHardySpace.taylorCoeffCLM 2 k f = 0} := by rfl

/-- `hardyLambdaSubmodule Λ` is closed in `Complex.DiskHardySpace 2`. -/
theorem isClosed_hardyLambdaSubmodule (Λ : ℕ → ℕ) :
    IsClosed (hardyLambdaSubmodule Λ : Set (Complex.DiskHardySpace 2)) := by
  have heq : (hardyLambdaSubmodule Λ : Set (Complex.DiskHardySpace 2)) =
      ⋂ k : {k : ℕ // k ∉ Set.range Λ},
        ((Complex.DiskHardySpace.taylorCoeffCLM 2 k.1).ker : Set (Complex.DiskHardySpace 2)) := by
    ext f
    simp only [mem_hardyLambdaSubmodule_iff, SetLike.mem_coe, mem_iInter, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, Subtype.forall]
  rw [heq]
  exact isClosed_iInter fun k ↦ (Complex.DiskHardySpace.taylorCoeffCLM 2 k.1).isClosed_ker

/-- The lacunary Hardy subspace `H²(𝔻, Λ)` inside the boundary Hardy Hilbert space
`TauCeti.HardySpace`. -/
def tauCetiHardyLambdaSubmodule (Λ : ℕ → ℕ) : Submodule ℂ TauCeti.HardySpace where
  carrier := {f : TauCeti.HardySpace | ∀ k : ℕ, k ∉ Set.range Λ → TauCeti.hardyBasis.repr f k = 0}
  zero_mem' _ _ := by simp
  add_mem' hf hg k hk := by simp [hf k hk, hg k hk]
  smul_mem' c f hf k hk := by simp [hf k hk]

/-- Membership characterization for `tauCetiHardyLambdaSubmodule Λ`. -/
@[simp, grind =]
theorem mem_tauCetiHardyLambdaSubmodule_iff (Λ : ℕ → ℕ) (f : TauCeti.HardySpace) :
    f ∈ tauCetiHardyLambdaSubmodule Λ ↔
      ∀ k : ℕ, k ∉ Set.range Λ → TauCeti.hardyBasis.repr f k = 0 := Iff.rfl

/-- Canonical linear isometric equivalence `DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace`. -/
def diskHardyTwoToTauCetiEquiv : Complex.DiskHardySpace 2 ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  Complex.WeightedHardySpace.diskHardyTwoEquiv.trans
    Complex.WeightedHardySpace.hardySpaceIso

/-- Coefficient compatibility for `diskHardyTwoToTauCetiEquiv`. -/
theorem hardyBasis_repr_diskHardyTwoToTauCetiEquiv (f : Complex.DiskHardySpace 2) (k : ℕ) :
    TauCeti.hardyBasis.repr (diskHardyTwoToTauCetiEquiv f) k =
      Complex.DiskHardySpace.taylorCoeffCLM 2 k f := by
  rw [diskHardyTwoToTauCetiEquiv, LinearIsometryEquiv.trans_apply,
    Complex.WeightedHardySpace.hardyBasis_repr_hardySpaceIso,
    Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv]

/-- Disk-function compatibility for `diskHardyTwoToTauCetiEquiv`. -/
theorem diskFunction_diskHardyTwoToTauCetiEquiv (f : Complex.DiskHardySpace 2) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (diskHardyTwoToTauCetiEquiv f).diskFunction z = f z := by
  rw [TauCeti.HardySpace.diskFunction_def]
  simp_rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_diskHardyTwoToTauCetiEquiv]
  exact (Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq

/-- `diskHardyTwoToTauCetiEquiv` restricts to a linear isometric equivalence between
`hardyLambdaSubmodule Λ` and `tauCetiHardyLambdaSubmodule Λ`. -/
def hardyLambdaSubmoduleEquiv (Λ : ℕ → ℕ) :
    ↥(hardyLambdaSubmodule Λ) ≃ₗᵢ[ℂ] ↥(tauCetiHardyLambdaSubmodule Λ) where
  toFun f := ⟨diskHardyTwoToTauCetiEquiv f.1, fun k hk ↦ by
    rw [hardyBasis_repr_diskHardyTwoToTauCetiEquiv]
    exact f.2 k hk⟩
  invFun g := ⟨diskHardyTwoToTauCetiEquiv.symm g.1, fun k hk ↦ by
    have heq := hardyBasis_repr_diskHardyTwoToTauCetiEquiv (diskHardyTwoToTauCetiEquiv.symm g.1) k
    rw [diskHardyTwoToTauCetiEquiv.apply_symm_apply] at heq
    exact heq.symm.trans (g.2 k hk)⟩
  left_inv f := Subtype.ext (diskHardyTwoToTauCetiEquiv.symm_apply_apply f.1)
  right_inv g := Subtype.ext (diskHardyTwoToTauCetiEquiv.apply_symm_apply g.1)
  map_add' f₁ f₂ := Subtype.ext (diskHardyTwoToTauCetiEquiv.map_add f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (diskHardyTwoToTauCetiEquiv.map_smul c f.1)
  norm_map' f := diskHardyTwoToTauCetiEquiv.norm_map f.1

/-- Series characterization of `hardyLambdaSubmodule Λ` for injective (e.g. strictly increasing)
sequences `Λ : ℕ → ℕ`: `f ∈ H²(𝔻, Λ)` iff `f(z) = ∑' n, c n * z ^ Λ n` on `𝔻` with `c ∈ ℓ²`. -/
theorem mem_hardyLambdaSubmodule_iff_exists_hasSum {Λ : ℕ → ℕ} (hΛ : Function.Injective Λ)
    (f : Complex.DiskHardySpace 2) :
    f ∈ hardyLambdaSubmodule Λ ↔
      ∃ c : ℕ → ℂ, Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ (Λ n)) (f z) := by
  constructor
  · intro hf
    let c : ℕ → ℂ := fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f
    have hparse := Complex.WeightedHardySpace.parseval_diskHardySpace_two f
    have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) :=
      hparse.summable.comp_injective hΛ
    refine ⟨c, hc_sum, fun z hz ↦ ?_⟩
    have hfull := Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz
    have hcomp : ((fun k : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 k f * z ^ k) ∘ Λ) =
        fun n : ℕ ↦ c n * z ^ (Λ n) := rfl
    rw [← hcomp]
    refine (Function.Injective.hasSum_iff hΛ ?_).mpr hfull
    intro k hk
    rw [hf k hk, zero_mul]
  · rintro ⟨c, hc_sq, hc_sum⟩ k hk
    classical
    let a : ℕ → ℂ := fun m ↦ if hm : ∃ n, Λ n = m then c hm.choose else 0
    have ha_not : ∀ m, m ∉ Set.range Λ → a m = 0 := fun m hm ↦ by
      have hneg : ¬ ∃ n, Λ n = m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn⟩
      exact dite_eq_right hneg
    have ha_sq : Summable (fun m : ℕ ↦ ‖a m‖ ^ 2 * (1 : ℝ)) := by
      simp_rw [mul_one]
      have hcomp : (fun m : ℕ ↦ ‖a m‖ ^ 2) ∘ Λ = fun n : ℕ ↦ ‖c n‖ ^ 2 := by
        ext n
        dsimp only [Function.comp_apply, a]
        have hex : ∃ n', Λ n' = Λ n := ⟨n, rfl⟩
        rw [dite_eq_left hex, hΛ hex.choose_spec]
      refine (Function.Injective.summable_iff hΛ ?_).mp (by rw [hcomp]; exact hc_sq)
      intro m hm
      rw [ha_not m hm]
      simp
    let w : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) :=
      Complex.WeightedHardySpace.ofCoeff a ha_sq
    let g : Complex.DiskHardySpace 2 := Complex.WeightedHardySpace.diskHardyTwoEquiv.symm w
    have hfg : f = g := Complex.DiskHardySpace.ext fun z hz ↦ by
      have hgw : g z = w z :=
        (Complex.WeightedHardySpace.diskHardyTwoEquiv_apply_fun g z).symm.trans
          (congrArg (fun u ↦ u z)
            (Complex.WeightedHardySpace.diskHardyTwoEquiv.apply_symm_apply w))
      rw [hgw, Complex.WeightedHardySpace.ofCoeff_apply_of_mem a ha_sq hz]
      have hcomp : (fun m : ℕ ↦ a m * z ^ m) ∘ Λ = fun n : ℕ ↦ c n * z ^ (Λ n) := by
        ext n
        dsimp only [Function.comp_apply, a]
        have hex : ∃ n', Λ n' = Λ n := ⟨n, rfl⟩
        rw [dite_eq_left hex, hΛ hex.choose_spec]
      have hhasSum_full : HasSum (fun m : ℕ ↦ a m * z ^ m) (f z) := by
        refine (Function.Injective.hasSum_iff hΛ ?_).mp (by rw [hcomp]; exact hc_sum z hz)
        intro m hm
        rw [ha_not m hm, zero_mul]
      exact hhasSum_full.tsum_eq.symm
    have hcoeff : Complex.DiskHardySpace.taylorCoeffCLM 2 k g = a k := by
      have h1 := Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv g k
      rw [Complex.WeightedHardySpace.diskHardyTwoEquiv.apply_symm_apply] at h1
      rw [← h1, Complex.WeightedHardySpace.coeff_ofCoeff]
    rw [hfg, hcoeff, ha_not k hk]

/-- The quadratic exponent sequence `n ↦ (n + 1) ^ 2` (paper Example, `Λ = {n²}_{n=1}^∞`). -/
def sqExponentSeq (n : ℕ) : ℕ := (n + 1) ^ 2

/-- Evaluation lemma for `sqExponentSeq`. -/
@[simp, grind =]
theorem sqExponentSeq_apply (n : ℕ) : sqExponentSeq n = (n + 1) ^ 2 := by rfl

/-- `sqExponentSeq` satisfies `IsNatLKCondition`. -/
theorem isNatLKCondition_sqExponentSeq : IsNatLKCondition sqExponentSeq := by
  refine ⟨fun n ↦ Nat.pow_pos (Nat.succ_pos n), fun m n hmn ↦ ?_, ?_⟩
  · exact Nat.pow_lt_pow_left (Nat.add_lt_add_right hmn 1) (by norm_num)
  · have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun n ↦ ?_) |>.summable
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [sqExponentSeq_apply, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private def exampleHardySqCoeff (m : ℕ) : ℂ :=
  by classical exact if hm : ∃ n : ℕ, sqExponentSeq n = m then ((hm.choose + 1 : ℂ))⁻¹ else 0

private lemma exampleHardySqCoeff_eq_zero_of_notMem {m : ℕ} (hm : m ∉ Set.range sqExponentSeq) :
    exampleHardySqCoeff m = 0 := by
  classical
  have hneg : ¬ ∃ n : ℕ, sqExponentSeq n = m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn⟩
  exact dite_eq_right hneg

private lemma summable_exampleHardySqCoeff_sq :
    Summable (fun m : ℕ ↦ ‖exampleHardySqCoeff m‖ ^ 2 * (1 : ℝ)) := by
  classical
  simp_rw [mul_one]
  have hinj : Function.Injective sqExponentSeq :=
    isNatLKCondition_sqExponentSeq.strictMono.injective
  have hc_sq : Summable (fun n : ℕ ↦ ‖((n + 1 : ℂ))⁻¹‖ ^ 2) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun n ↦ ?_) |>.summable
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hnorm : ‖((n + 1 : ℂ))‖ = (n : ℝ) + 1 := by
      have heq : ((n + 1 : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_of_nonneg hpos]
    rw [norm_inv, hnorm, Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hcomp : (fun m : ℕ ↦ ‖exampleHardySqCoeff m‖ ^ 2) ∘ sqExponentSeq =
      fun n : ℕ ↦ ‖((n + 1 : ℂ))⁻¹‖ ^ 2 := by
    ext n
    dsimp only [Function.comp_apply, exampleHardySqCoeff]
    have hex : ∃ n', sqExponentSeq n' = sqExponentSeq n := ⟨n, rfl⟩
    rw [dite_eq_left hex, hinj hex.choose_spec]
  refine (Function.Injective.summable_iff hinj ?_).mp (by rw [hcomp]; exact hc_sq)
  intro m hm
  rw [exampleHardySqCoeff_eq_zero_of_notMem hm]
  simp

/-- Concrete Hardy-space example from the paper: `f(z) = ∑' n, (n + 1)⁻¹ z ^ ((n + 1) ^ 2)`
viewed in `Complex.DiskHardySpace 2`. -/
def exampleHardySq : Complex.DiskHardySpace 2 :=
  Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
    (Complex.WeightedHardySpace.ofCoeff exampleHardySqCoeff summable_exampleHardySqCoeff_sq)

private lemma exampleHardySq_def_eq :
    exampleHardySq =
      Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
        (Complex.WeightedHardySpace.ofCoeff exampleHardySqCoeff summable_exampleHardySqCoeff_sq) :=
  by rfl

/-- The concrete example `exampleHardySq` belongs to `hardyLambdaSubmodule sqExponentSeq`. -/
theorem exampleHardySq_mem_hardyLambdaSubmodule :
    exampleHardySq ∈ hardyLambdaSubmodule sqExponentSeq := by
  intro k hk
  rw [exampleHardySq_def_eq]
  have h1 := Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv
    (Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
      (Complex.WeightedHardySpace.ofCoeff exampleHardySqCoeff summable_exampleHardySqCoeff_sq)) k
  rw [Complex.WeightedHardySpace.diskHardyTwoEquiv.apply_symm_apply,
    Complex.WeightedHardySpace.coeff_ofCoeff] at h1
  rw [← h1, exampleHardySqCoeff_eq_zero_of_notMem hk]

/-- Series expansion of `exampleHardySq` on the open unit disk. -/
theorem hasSum_exampleHardySq {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹ * z ^ ((n + 1) ^ 2)) (exampleHardySq z) := by
  have hinj : Function.Injective sqExponentSeq :=
    isNatLKCondition_sqExponentSeq.strictMono.injective
  have hfull := Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow exampleHardySq hz
  have hcomp : ((fun k : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 k exampleHardySq * z ^ k) ∘
      sqExponentSeq) = fun n : ℕ ↦ ((n + 1 : ℂ))⁻¹ * z ^ ((n + 1) ^ 2) := by
    ext n
    dsimp only [Function.comp_apply]
    rw [exampleHardySq_def_eq]
    have h1 := Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv
      (Complex.WeightedHardySpace.diskHardyTwoEquiv.symm
        (Complex.WeightedHardySpace.ofCoeff exampleHardySqCoeff summable_exampleHardySqCoeff_sq))
      (sqExponentSeq n)
    rw [Complex.WeightedHardySpace.diskHardyTwoEquiv.apply_symm_apply,
      Complex.WeightedHardySpace.coeff_ofCoeff] at h1
    rw [← h1]
    classical
    have hex : ∃ n', sqExponentSeq n' = sqExponentSeq n := ⟨n, rfl⟩
    dsimp only [exampleHardySqCoeff]
    rw [dite_eq_left hex, hinj hex.choose_spec, sqExponentSeq_apply]
  rw [← hcomp]
  refine (Function.Injective.hasSum_iff hinj ?_).mpr hfull
  intro k hk
  rw [exampleHardySq_mem_hardyLambdaSubmodule k hk, zero_mul]

end HardyLambda

end Papers.arxiv_2505_24761
