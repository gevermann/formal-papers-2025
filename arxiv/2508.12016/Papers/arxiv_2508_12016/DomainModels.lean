module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Chen, "A Law of Emergence: Maximum
   Causal Power at the Mesoscale", arXiv:2508.12016 (v1), https://arxiv.org/abs/2508.12016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Analysis.GibbsMeasuresAs.Specification
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_12016.NoiseAndChannel

import PaperLib.InformationTheory.Entropy.GibbsBoltzmann

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.Quantile.Finite

/-!
# 2D Ising Model, Block MaxEnt Optimality, Metropolis Kernel, and Onsager Critical Temperature

This module formalizes the 2D Ising validation system from Section 4.1, Appendix B.1, and Appendix C
of `arXiv:2508.12016v1` wired into canonical `PaperLib` carriers:

1. **Binary Spin MaxEnt Intervention & Block MaxEnt Optimality**:
   - Spin probabilities `isingSpinPosProb`, `isingSpinNegProb`, mean/variance identities, unique
     characterization `eq_isingSpinProb_iff`, and canonical i.i.d. block measure
     `isingBlockMeasure`.
   - Discrete block MaxEnt distribution `isingBlockMaxEntPMF` (`isingBlockMaxEntPMF_toMeasure`)
     and global Shannon-entropy optimality/uniqueness `isMaxEnt_isingBlockMaxEntPMF` via
     `InformationTheory.boltzmannPMF` and
     `InformationTheory.pmfShannonEntropyReal_eq_logPartitionFn_add_mul_energy_iff`.
2. **2D Periodic Nearest-Neighbor Hamiltonian, Metropolis Kernel & Onsager $T_c$**:
   - Coupling matrix `ising2DCoupling`, Hamiltonian `isingHamiltonian_ising2DCoupling`,
     $\mathbb{Z}_2$ spin-flip symmetry, `isingGibbsMeasure_eq_gibbsMeasure_count`,
     `singleSpinFlipKernel`, `isingMetropolisKernel` (reversibility, invariance, detailed balance),
     and Onsager critical temperature `ising2DCriticalTemp` ($2.269 < T_c(1) < 2.270$).
3. **Torus Block Partition & Macroscopic Readout Discretization**:
   - Torus block equivalence `torusBlockEquiv`, threshold discretization `discretizeBlockMean`,
     and lattice readout `isingLatticeCoarseGrain`.

## Main declarations

- `Papers.«arxiv-2508.12016».isingSpinPosProb`, `Papers.«arxiv-2508.12016».isingSpinNegProb`,
  `Papers.«arxiv-2508.12016».isingSpinMean_eq_target`,
  `Papers.«arxiv-2508.12016».isingSpinVariance_eq`,
  `Papers.«arxiv-2508.12016».eq_isingSpinProb_iff`,
  `Papers.«arxiv-2508.12016».isingSpinPosProbUnit`,
  `Papers.«arxiv-2508.12016».isingBlockMeasure`,
  `Papers.«arxiv-2508.12016».integral_isingBlockSpinRV`,
  `Papers.«arxiv-2508.12016».variance_isingBlockSpinRV`,
  `Papers.«arxiv-2508.12016».variance_isingBlockAvgRV_eq`,
  `Papers.«arxiv-2508.12016».integral_blockAvgRV_isingBlockMeasure`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_isingBlockMeasure`,
  `Papers.«arxiv-2508.12016».isingBlockMaxEntPMF`,
  `Papers.«arxiv-2508.12016».isingBlockMaxEntPMF_toMeasure`,
  `Papers.«arxiv-2508.12016».isMaxEnt_isingBlockMaxEntPMF`
- `Papers.«arxiv-2508.12016».ising2DCoupling`, `Papers.«arxiv-2508.12016».ising2DCoupling_symm`,
  `Papers.«arxiv-2508.12016».isFerromagnetic_ising2DCoupling`,
  `Papers.«arxiv-2508.12016».isingHamiltonian_ising2DCoupling`,
  `Papers.«arxiv-2508.12016».isingHamiltonian_ising2DCoupling_flipConfig`,
  `Papers.«arxiv-2508.12016».isingGibbsMeasure_eq_gibbsMeasure_count`,
  `Papers.«arxiv-2508.12016».singleSpinFlipKernel`,
  `Papers.«arxiv-2508.12016».isReversible_singleSpinFlipKernel_count`,
  `Papers.«arxiv-2508.12016».isingMetropolisKernel`,
  `Papers.«arxiv-2508.12016».isReversible_isingMetropolisKernel`,
  `Papers.«arxiv-2508.12016».invariant_isingMetropolisKernel`,
  `Papers.«arxiv-2508.12016».invariant_isingMetropolisKernel_pow`,
  `Papers.«arxiv-2508.12016».metropolisAcceptProb`,
  `Papers.«arxiv-2508.12016».metropolis_detailed_balance`,
  `Papers.«arxiv-2508.12016».metropolis_detailed_balance_ising`,
  `Papers.«arxiv-2508.12016».ising2DCriticalTemp`,
  `Papers.«arxiv-2508.12016».ising2DCriticalTemp_pos`,
  `Papers.«arxiv-2508.12016».exp_two_div_ising2DCriticalTemp_one`,
  `Papers.«arxiv-2508.12016».ising2DCriticalTemp_unit_bounds`
- `Papers.«arxiv-2508.12016».discretizeBlockMean`, `Papers.«arxiv-2508.12016».torusBlockEquiv`,
  `Papers.«arxiv-2508.12016».isingLatticeCoarseGrain`,
  `Papers.«arxiv-2508.12016».isingLatticeCoarseGrain_flipConfig`,
  `Papers.«arxiv-2508.12016».isingMetropolisKernel_apply_singleton_of_ne`,
  `Papers.«arxiv-2508.12016».discretizeBlockMeanFin3`, `Papers.«arxiv-2508.12016».fin3ToSign`,
  `Papers.«arxiv-2508.12016».discretizeBlockMean_eq_fin3ToSign`,
  `Papers.«arxiv-2508.12016».isingLatticeCoarseGrainFin3`,
  `Papers.«arxiv-2508.12016».isingLatticeCoarseGrain_eq_comp_fin3`,
  `Papers.«arxiv-2508.12016».effectiveInfoENNReal_isingLatticeCoarseGrain_eq_fin3`,
  `Papers.«arxiv-2508.12016».effectiveInfoBits_isingMetropolis_le`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits_isingMetropolis_le`,
  `Papers.«arxiv-2508.12016».isingLatticeBlockMeasure`,
  `Papers.«arxiv-2508.12016».map_block_isingLatticeBlockMeasure`,
  `Papers.«arxiv-2508.12016».integral_blockAvgRV_isingLatticeBlockMeasure`,
  `Papers.«arxiv-2508.12016».variance_blockAvgRV_isingLatticeBlockMeasure`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits_isingLatticeBlockMeasure_mem_Icc`,
  `Papers.«arxiv-2508.12016».isingTargetMixtureMeasure`,
  `Papers.«arxiv-2508.12016».perBlockEffectiveInfoBits_isingTargetMixtureMeasure_mem_Icc`,
  `Papers.«arxiv-2508.12016».isingPooledBlockJointLaw`,
  `Papers.«arxiv-2508.12016».isProbabilityMeasure_isingPooledBlockJointLaw`,
  `Papers.«arxiv-2508.12016».mutualInfoBits_isingPooledBlockJointLaw_mem_Icc`,
  `Papers.«arxiv-2508.12016».ising2DCriticalTemp_appendixC_bounds`,
  `Papers.«arxiv-2508.12016».appendixB1_ising_system_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.12016v1`):
- Section 4.1 (lines 165–195), Appendix B.1 (lines 316–348), and Appendix C (lines 359–370).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2508_12016

/-! ### Section 4.1 & Appendix B.1: 2D Ising Model, Metropolis Kernel, and Torus Coarse-Graining -/

section IsingModel

/-- Probability $p(\sigma = +1) = (1 + m) / 2$ assigned to spin $+1$ under the Ising block MaxEnt
intervention with target magnetization $m$. -/
def isingSpinPosProb (m : ℝ) : ℝ :=
  (1 + m) / 2

/-- Definitional unfolding of `isingSpinPosProb`. -/
theorem isingSpinPosProb_def (m : ℝ) :
    isingSpinPosProb m = (1 + m) / 2 := by
  rfl

@[simp, grind =]
theorem isingSpinPosProb_apply (m : ℝ) :
    isingSpinPosProb m = (1 + m) / 2 := by
  rfl

/-- Probability $p(\sigma = -1) = (1 - m) / 2$ assigned to spin $-1$ under the Ising block MaxEnt
intervention with target magnetization $m$. -/
def isingSpinNegProb (m : ℝ) : ℝ :=
  (1 - m) / 2

/-- Definitional unfolding of `isingSpinNegProb`. -/
theorem isingSpinNegProb_def (m : ℝ) :
    isingSpinNegProb m = (1 - m) / 2 := by
  rfl

@[simp, grind =]
theorem isingSpinNegProb_apply (m : ℝ) :
    isingSpinNegProb m = (1 - m) / 2 := by
  rfl

/-- The binary Ising spin probabilities $p_+$ and $p_-$ sum to $1$. -/
theorem isingSpinPosProb_add_isingSpinNegProb (m : ℝ) :
    isingSpinPosProb m + isingSpinNegProb m = 1 := by
  rw [isingSpinPosProb_def, isingSpinNegProb_def]
  ring

/-- For target magnetization $m \in [-1, 1]$, both `isingSpinPosProb m` and `isingSpinNegProb m`
are nonnegative. -/
theorem isingSpinProb_nonneg {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    0 ≤ isingSpinPosProb m ∧ 0 ≤ isingSpinNegProb m := by
  rw [isingSpinPosProb_def, isingSpinNegProb_def]
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Expected single-spin magnetization $(+1) p_+ + (-1) p_- = m$. -/
theorem isingSpinMean_eq_target (m : ℝ) :
    (1 : ℝ) * isingSpinPosProb m + (-1 : ℝ) * isingSpinNegProb m = m := by
  rw [isingSpinPosProb_def, isingSpinNegProb_def]
  ring

/-- Single-spin variance $(+1 - m)^2 p_+ + (-1 - m)^2 p_- = 1 - m^2$. -/
theorem isingSpinVariance_eq (m : ℝ) :
    (1 - m) ^ 2 * isingSpinPosProb m + (-1 - m) ^ 2 * isingSpinNegProb m = 1 - m ^ 2 := by
  rw [isingSpinPosProb_def, isingSpinNegProb_def]
  ring

/-- **Unique determination of the binary Ising MaxEnt spin distribution**: a pair of probabilities
$(p_+, p_-)$ on $\{+1, -1\}$ satisfies normalization $p_+ + p_- = 1$ and mean constraint
$p_+ - p_- = m$ if and only if $p_+ = (1 + m)/2$ and $p_- = (1 - m)/2$. -/
theorem eq_isingSpinProb_iff (p_pos p_neg m : ℝ) :
    (p_pos + p_neg = 1 ∧ p_pos - p_neg = m) ↔
      p_pos = isingSpinPosProb m ∧ p_neg = isingSpinNegProb m := by
  rw [isingSpinPosProb_def, isingSpinNegProb_def]
  constructor
  · rintro ⟨hsum, hdiff⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by ring⟩

/-- Unit-interval spin-up probability `isingSpinPosProb m ∈ [0, 1]` for target magnetization
$m \in [-1, 1]$. -/
def isingSpinPosProbUnit {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) : unitInterval :=
  ⟨isingSpinPosProb m, by rw [isingSpinPosProb_def]; linarith [hm.1],
    by rw [isingSpinPosProb_def]; linarith [hm.2]⟩

@[simp, grind =]
theorem coe_isingSpinPosProbUnit {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    (isingSpinPosProbUnit hm : ℝ) = isingSpinPosProb m := by
  rfl

/-- Canonical i.i.d. MaxEnt spin distribution on a $b \times b$ 2D Ising block
`LatticeBlock 2 b → Bool` with target magnetization $m \in [-1, 1]$, built from
`ProbabilityTheory.bernoulliHomMeasure` with spin-up probability $p_+ = (1 + m)/2$. -/
def isingBlockMeasure (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    Measure (LatticeBlock 2 b → Bool) :=
  bernoulliHomMeasure (LatticeBlock 2 b) (isingSpinPosProbUnit hm)

/-- Definitional unfolding of `isingBlockMeasure`. -/
theorem isingBlockMeasure_def (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    isingBlockMeasure b hm = bernoulliHomMeasure (LatticeBlock 2 b) (isingSpinPosProbUnit hm) := by
  rfl

/-- `isingBlockMeasure b hm` is a probability measure. -/
instance instIsProbabilityMeasure_isingBlockMeasure (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (isingBlockMeasure b hm) := by
  rw [isingBlockMeasure_def]
  infer_instance

private lemma memLp_isingBlockSpinRV (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (i : LatticeBlock 2 b) :
    MemLp (fun ω : LatticeBlock 2 b → Bool ↦ isingSpin (ω i)) 2 (isingBlockMeasure b hm) := by
  have hmeas : Measurable (fun ω : LatticeBlock 2 b → Bool ↦ isingSpin (ω i)) :=
    (measurable_of_countable isingSpin).comp (measurable_pi_apply i)
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_isingSpin]

/-- Under the i.i.d. Ising block MaxEnt measure `isingBlockMeasure b hm`, every site spin
`isingSpin (ω i)` has expected value equal to the target magnetization $m$. -/
theorem integral_isingBlockSpinRV (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (i : LatticeBlock 2 b) :
    ∫ ω, isingSpin (ω i) ∂isingBlockMeasure b hm = m := by
  set S : Set (LatticeBlock 2 b → Bool) := {ω | ω i = true}
  have hS_meas : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hfun : (fun ω : LatticeBlock 2 b → Bool ↦ isingSpin (ω i)) =
      fun ω ↦ S.indicator (fun _ ↦ (2 : ℝ)) ω - 1 := by
    funext ω
    cases h : ω i
    · simp [S, h, isingSpin_false]
    · simp [S, h, isingSpin_true]; norm_num
  rw [hfun, integral_sub ((integrable_const (2 : ℝ)).indicator hS_meas) (integrable_const 1),
    integral_indicator_const _ hS_meas, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul,
    one_mul, isingBlockMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_eval_true, coe_isingSpinPosProbUnit, isingSpinPosProb_def]
  ring

/-- Under the i.i.d. Ising block MaxEnt measure `isingBlockMeasure b hm`, every site spin
`isingSpin (ω i)` has variance $1 - m^2$. -/
theorem variance_isingBlockSpinRV (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (i : LatticeBlock 2 b) :
    variance (fun ω ↦ isingSpin (ω i)) (isingBlockMeasure b hm) = 1 - m ^ 2 := by
  rw [variance_eq_sub (memLp_isingBlockSpinRV b hm i)]
  have hsq : (fun ω : LatticeBlock 2 b → Bool ↦ isingSpin (ω i) ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext ω
    exact isingSpin_sq (ω i)
  rw [Pi.pow_def, hsq, integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_isingBlockSpinRV b hm i]

/-- For pairwise independent spins $z_i$ on a 2D block of linear size $b > 0$ (`LatticeBlock 2 b`)
initialized under the MaxEnt intervention with target magnetization $m \in [-1, 1]$ and site
variance $\mathrm{Var}(z_i) = 1 - m^2$, the block-average magnetization has variance
$(1 - m^2) / b^2$. -/
theorem variance_isingBlockAvgRV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : ℕ} (hb : 0 < b) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    {z : LatticeBlock 2 b → Ω → ℝ} (hz : ∀ i : LatticeBlock 2 b, MemLp (z i) 2 P)
    (hindep : Pairwise fun i j ↦ z i ⟂ᵢ[P] z j)
    (hvar : ∀ i : LatticeBlock 2 b, variance (z i) P = 1 - m ^ 2) :
    variance (blockAvgRV z) P = (1 - m ^ 2) / (b : ℝ) ^ 2 := by
  have h1m2 : 0 ≤ 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  have hsq : Real.sqrt (1 - m ^ 2) ^ 2 = 1 - m ^ 2 := Real.sq_sqrt h1m2
  have hvar' : ∀ i : LatticeBlock 2 b, variance (z i) P = Real.sqrt (1 - m ^ 2) ^ 2 :=
    fun i ↦ (hvar i).trans hsq.symm
  rw [variance_blockAvgRV_eq_div hb hz hindep hvar', hsq]

/-- Under the canonical i.i.d. Ising block MaxEnt measure `isingBlockMeasure b hm` ($b > 0$), the
block-average magnetization has expected value $m$. -/
theorem integral_blockAvgRV_isingBlockMeasure {b : ℕ} (hb : 0 < b) {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) :
    ∫ ω, blockAvgRV (fun (i : LatticeBlock 2 b) (ω : LatticeBlock 2 b → Bool) ↦
      isingSpin (ω i)) ω ∂isingBlockMeasure b hm = m :=
  integral_blockAvgRV_eq_target hb
    (fun i ↦ (memLp_isingBlockSpinRV b hm i).integrable one_le_two)
    (fun i ↦ integral_isingBlockSpinRV b hm i)

/-- Under the canonical i.i.d. Ising block MaxEnt measure `isingBlockMeasure b hm` ($b > 0$), the
block-average magnetization has exact variance $(1 - m^2) / b^2$. -/
theorem variance_blockAvgRV_isingBlockMeasure {b : ℕ} (hb : 0 < b) {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) :
    variance (blockAvgRV (fun (i : LatticeBlock 2 b) (ω : LatticeBlock 2 b → Bool) ↦
      isingSpin (ω i))) (isingBlockMeasure b hm) = (1 - m ^ 2) / (b : ℝ) ^ 2 := by
  have hindep : Pairwise fun i j : LatticeBlock 2 b ↦
      (fun ω : LatticeBlock 2 b → Bool ↦ isingSpin (ω i)) ⟂ᵢ[isingBlockMeasure b hm]
        (fun ω : LatticeBlock 2 b → Bool ↦ isingSpin (ω j)) := fun i j hij ↦ by
    have hcoord := (iIndepFun_eval_bernoulliProdMeasure
      (fun _ : LatticeBlock 2 b ↦ isingSpinPosProbUnit hm)).indepFun hij
    exact hcoord.comp (measurable_of_countable isingSpin) (measurable_of_countable isingSpin)
  exact variance_isingBlockAvgRV_eq hb hm
    (fun i ↦ memLp_isingBlockSpinRV b hm i) hindep (fun i ↦ variance_isingBlockSpinRV b hm i)

/-- Symmetric nearest-neighbor coupling matrix for the periodic $L \times L$ 2D Ising lattice
`ZMod L × ZMod L` with coupling constant $J$, entering the canonical
`ProbabilityTheory.isingHamiltonian (ising2DCoupling J) 0`. -/
def ising2DCoupling {L : ℕ} (J : ℝ) :
    Matrix (ZMod L × ZMod L) (ZMod L × ZMod L) ℝ :=
  Matrix.of fun p q ↦
    J * ((if q = (p.1 + 1, p.2) then (1 : ℝ) else 0) +
      (if q = (p.1 - 1, p.2) then 1 else 0) +
      (if q = (p.1, p.2 + 1) then 1 else 0) +
      (if q = (p.1, p.2 - 1) then 1 else 0))

/-- Definitional unfolding of `ising2DCoupling`. -/
theorem ising2DCoupling_def {L : ℕ} (J : ℝ) (p q : ZMod L × ZMod L) :
    ising2DCoupling J p q =
      J * ((if q = (p.1 + 1, p.2) then (1 : ℝ) else 0) +
        (if q = (p.1 - 1, p.2) then 1 else 0) +
        (if q = (p.1, p.2 + 1) then 1 else 0) +
        (if q = (p.1, p.2 - 1) then 1 else 0)) := by
  rfl

/-- The periodic 2D nearest-neighbor coupling matrix `ising2DCoupling J` is symmetric. -/
theorem ising2DCoupling_symm {L : ℕ} (J : ℝ) (p q : ZMod L × ZMod L) :
    ising2DCoupling J p q = ising2DCoupling J q p := by
  rw [ising2DCoupling_def, ising2DCoupling_def]
  have h1 : (q = (p.1 + 1, p.2)) ↔ (p = (q.1 - 1, q.2)) :=
    ⟨fun h ↦ by subst h; exact Prod.ext (by ring) rfl,
     fun h ↦ by subst h; exact Prod.ext (by ring) rfl⟩
  have h2 : (q = (p.1 - 1, p.2)) ↔ (p = (q.1 + 1, q.2)) :=
    ⟨fun h ↦ by subst h; exact Prod.ext (by ring) rfl,
     fun h ↦ by subst h; exact Prod.ext (by ring) rfl⟩
  have h3 : (q = (p.1, p.2 + 1)) ↔ (p = (q.1, q.2 - 1)) :=
    ⟨fun h ↦ by subst h; exact Prod.ext rfl (by ring),
     fun h ↦ by subst h; exact Prod.ext rfl (by ring)⟩
  have h4 : (q = (p.1, p.2 - 1)) ↔ (p = (q.1, q.2 + 1)) :=
    ⟨fun h ↦ by subst h; exact Prod.ext rfl (by ring),
     fun h ↦ by subst h; exact Prod.ext rfl (by ring)⟩
  simp only [h1, h2, h3, h4]
  ring

/-- For nonnegative coupling $J \ge 0$, `ising2DCoupling J` is ferromagnetic in the sense of
`ProbabilityTheory.IsFerromagnetic`. -/
theorem isFerromagnetic_ising2DCoupling (L : ℕ) {J : ℝ} (hJ : 0 ≤ J) :
    IsFerromagnetic (ising2DCoupling (L := L) J) := by
  rw [isFerromagnetic_iff]
  intro p q _
  rw [ising2DCoupling_def]
  refine mul_nonneg hJ ?_
  have h01 : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ ↦ by
    split_ifs <;> norm_num
  linarith [h01 (q = (p.1 + 1, p.2)), h01 (q = (p.1 - 1, p.2)),
    h01 (q = (p.1, p.2 + 1)), h01 (q = (p.1, p.2 - 1))]

/-- Evaluation of the canonical `ProbabilityTheory.isingHamiltonian` on `ising2DCoupling J` with
zero external field recovers the periodic 2D nearest-neighbor Ising Hamiltonian
$H(\omega) = -J \sum_{(x, y) \in (\mathbb{Z}/L\mathbb{Z})^2}
(\sigma_{x, y} \sigma_{x+1, y} + \sigma_{x, y} \sigma_{x, y+1})$. -/
theorem isingHamiltonian_ising2DCoupling {L : ℕ} [NeZero L] (J : ℝ)
    (ω : ZMod L × ZMod L → Bool) :
    isingHamiltonian (ising2DCoupling J) 0 ω =
      -J * ∑ p : ZMod L × ZMod L,
        (isingSpin (ω p) * isingSpin (ω (p.1 + 1, p.2)) +
          isingSpin (ω p) * isingSpin (ω (p.1, p.2 + 1))) := by
  rw [isingHamiltonian_def]
  have hfield : (∑ i : ZMod L × ZMod L, (0 : ZMod L × ZMod L → ℝ) i * isingSpin (ω i)) = 0 := by
    simp
  rw [hfield, sub_zero]
  have hinner : ∀ p : ZMod L × ZMod L,
      (∑ q : ZMod L × ZMod L, ising2DCoupling J p q * isingSpin (ω p) * isingSpin (ω q)) =
        J * (isingSpin (ω p) * isingSpin (ω (p.1 + 1, p.2)) +
          isingSpin (ω p) * isingSpin (ω (p.1 - 1, p.2)) +
          isingSpin (ω p) * isingSpin (ω (p.1, p.2 + 1)) +
          isingSpin (ω p) * isingSpin (ω (p.1, p.2 - 1))) := fun p ↦ by
    have hsplit : ∀ q : ZMod L × ZMod L,
        ising2DCoupling J p q * isingSpin (ω p) * isingSpin (ω q) =
          (if q = (p.1 + 1, p.2) then J * isingSpin (ω p) * isingSpin (ω q) else 0) +
          (if q = (p.1 - 1, p.2) then J * isingSpin (ω p) * isingSpin (ω q) else 0) +
          (if q = (p.1, p.2 + 1) then J * isingSpin (ω p) * isingSpin (ω q) else 0) +
          (if q = (p.1, p.2 - 1) then J * isingSpin (ω p) * isingSpin (ω q) else 0) := fun q ↦ by
      rw [ising2DCoupling_def]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hshift₁ :
      (∑ p : ZMod L × ZMod L, isingSpin (ω p) * isingSpin (ω (p.1 - 1, p.2))) =
        ∑ p : ZMod L × ZMod L, isingSpin (ω p) * isingSpin (ω (p.1 + 1, p.2)) := by
    let e : (ZMod L × ZMod L) ≃ (ZMod L × ZMod L) :=
      Equiv.prodCongr (Equiv.addRight (1 : ZMod L)) (Equiv.refl (ZMod L))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, y⟩
    simp [e, mul_comm]
  have hshift₂ :
      (∑ p : ZMod L × ZMod L, isingSpin (ω p) * isingSpin (ω (p.1, p.2 - 1))) =
        ∑ p : ZMod L × ZMod L, isingSpin (ω p) * isingSpin (ω (p.1, p.2 + 1)) := by
    let e : (ZMod L × ZMod L) ≃ (ZMod L × ZMod L) :=
      Equiv.prodCongr (Equiv.refl (ZMod L)) (Equiv.addRight (1 : ZMod L))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, y⟩
    simp [e, mul_comm]
  rw [hshift₁, hshift₂]
  ring

/-- Global $\mathbb{Z}_2$ spin-flip symmetry of the 2D Ising Hamiltonian under
`ProbabilityTheory.flipConfig`: $H(\mathrm{flipConfig}\,\omega) = H(\omega)$. -/
theorem isingHamiltonian_ising2DCoupling_flipConfig {L : ℕ} [NeZero L] (J : ℝ)
    (ω : ZMod L × ZMod L → Bool) :
    isingHamiltonian (ising2DCoupling J) 0 (flipConfig ω) =
      isingHamiltonian (ising2DCoupling J) 0 ω :=
  isingHamiltonian_zero_flipConfig (ising2DCoupling J) ω

/-- Agreement of `ProbabilityTheory.isingGibbsMeasure` with the canonical Gibbs measure
`MeasureTheory.gibbsMeasure Measure.count` on any finite vertex set $V$. -/
theorem isingGibbsMeasure_eq_gibbsMeasure_count {V : Type*} [Fintype V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGibbsMeasure β J h =
      MeasureTheory.gibbsMeasure Measure.count β (isingHamiltonian J h) := by
  classical
  have hZ : gibbsPartition Measure.count β (isingHamiltonian J h) = isingPartition β J h := by
    rw [gibbsPartition_def, integral_count, isingPartition_def]
    refine Finset.sum_congr (Finset.ext fun ω ↦ by simp) fun ω _ ↦ ?_
    rw [isingBoltzmannWeight_def, neg_mul]
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [isingGibbsMeasure_singleton, gibbsMeasure_apply, lintegral_singleton,
    Measure.count_singleton ω, mul_one, hZ, isingBoltzmannWeight_def, neg_mul]

/-- Uniform single-site spin-flip proposal Markov kernel on spin configurations `V → Bool`:
picks a site $v \in V$ uniformly at random and flips its spin $\omega(v) \mapsto \neg \omega(v)$. -/
def singleSpinFlipKernel (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    Kernel (V → Bool) (V → Bool) :=
  Kernel.ofPMF fun ω ↦ (PMF.uniformFintype V).map fun v ↦ Function.update ω v (!ω v)

/-- Definitional unfolding of `singleSpinFlipKernel`. -/
theorem singleSpinFlipKernel_def (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    singleSpinFlipKernel V =
      Kernel.ofPMF fun ω ↦ (PMF.uniformFintype V).map fun v ↦ Function.update ω v (!ω v) := by
  rfl

/-- `singleSpinFlipKernel V` is a Markov kernel. -/
instance instIsMarkovKernel_singleSpinFlipKernel (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] : IsMarkovKernel (singleSpinFlipKernel V) := by
  rw [singleSpinFlipKernel_def]
  infer_instance

private lemma update_not_eq_iff {V : Type*} [DecidableEq V] (ω₁ ω₂ : V → Bool) (v : V) :
    ω₂ = Function.update ω₁ v (!ω₁ v) ↔ ω₁ = Function.update ω₂ v (!ω₂ v) := by
  constructor <;> rintro rfl <;> funext w <;> by_cases hw : w = v <;> simp [hw]

/-- The uniform single-site spin-flip proposal kernel `singleSpinFlipKernel V` is reversible
with respect to the counting measure `Measure.count` on `V → Bool`. -/
theorem isReversible_singleSpinFlipKernel_count (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] :
    (singleSpinFlipKernel V).IsReversible Measure.count := by
  rw [singleSpinFlipKernel_def, Kernel.isReversible_iff_singleton]
  intro ω₁ ω₂
  rw [Measure.count_singleton ω₁, Measure.count_singleton ω₂, one_mul, one_mul,
    Kernel.ofPMF_apply_singleton, Kernel.ofPMF_apply_singleton,
    PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun v ↦ ?_
  by_cases h₁ : ω₂ = Function.update ω₁ v (!ω₁ v)
  · have h₂ : ω₁ = Function.update ω₂ v (!ω₂ v) := (update_not_eq_iff ω₁ ω₂ v).mp h₁
    conv_lhs => simp only [h₁, ite_true]
    conv_rhs => simp only [h₂, ite_true]
  · have h₂ : ω₁ ≠ Function.update ω₂ v (!ω₂ v) :=
      fun hc ↦ h₁ ((update_not_eq_iff ω₁ ω₂ v).mpr hc)
    conv_lhs => simp only [h₁, ite_false]
    conv_rhs => simp only [h₂, ite_false]

/-- Canonical single-spin-flip Metropolis Markov kernel on the periodic $L \times L$ 2D Ising
lattice at inverse temperature $\beta = T^{-1}$, constructed from `singleSpinFlipKernel` via
`ProbabilityTheory.Kernel.metropolis`. -/
def isingMetropolisKernel (L : ℕ) [NeZero L] (J T : ℝ) :
    Kernel (ZMod L × ZMod L → Bool) (ZMod L × ZMod L → Bool) :=
  ProbabilityTheory.Kernel.metropolis
    (singleSpinFlipKernel (ZMod L × ZMod L)) T⁻¹ (isingHamiltonian (ising2DCoupling J) 0)

/-- Definitional unfolding of `isingMetropolisKernel`. -/
theorem isingMetropolisKernel_def (L : ℕ) [NeZero L] (J T : ℝ) :
    isingMetropolisKernel L J T =
      ProbabilityTheory.Kernel.metropolis
        (singleSpinFlipKernel (ZMod L × ZMod L)) T⁻¹ (isingHamiltonian (ising2DCoupling J) 0) := by
  rfl

/-- `isingMetropolisKernel L J T` is a Markov kernel. -/
instance instIsMarkovKernel_isingMetropolisKernel (L : ℕ) [NeZero L] (J T : ℝ) :
    IsMarkovKernel (isingMetropolisKernel L J T) := by
  rw [isingMetropolisKernel_def]
  infer_instance

/-- Reversibility of `isingMetropolisKernel L J T` with respect to the 2D Ising Gibbs measure
`isingGibbsMeasure T⁻¹ (ising2DCoupling J) 0`. -/
theorem isReversible_isingMetropolisKernel {L : ℕ} [NeZero L] (J T : ℝ) :
    (isingMetropolisKernel L J T).IsReversible
      (isingGibbsMeasure T⁻¹ (ising2DCoupling J) 0) := by
  rw [isingMetropolisKernel_def, isingGibbsMeasure_eq_gibbsMeasure_count]
  exact ProbabilityTheory.Kernel.isReversible_metropolis_gibbsMeasure
    (isReversible_singleSpinFlipKernel_count (ZMod L × ZMod L))
    T⁻¹ (isingHamiltonian (ising2DCoupling J) 0)

/-- Stationarity of the 2D Ising Gibbs measure under one single-spin-flip Metropolis step
`isingMetropolisKernel L J T`. -/
theorem invariant_isingMetropolisKernel {L : ℕ} [NeZero L] (J T : ℝ) :
    (isingMetropolisKernel L J T).Invariant
      (isingGibbsMeasure T⁻¹ (ising2DCoupling J) 0) :=
  (isReversible_isingMetropolisKernel J T).invariant

/-- Stationarity of the 2D Ising Gibbs measure under $n$ steps of `isingMetropolisKernel L J T`
(in particular $n = L^2$ for one full Metropolis sweep in Appendix B.1). -/
theorem invariant_isingMetropolisKernel_pow {L : ℕ} [NeZero L] (J T : ℝ) (n : ℕ) :
    (isingMetropolisKernel L J T ^ n).Invariant
      (isingGibbsMeasure T⁻¹ (ising2DCoupling J) 0) :=
  (invariant_isingMetropolisKernel J T).pow n

/-- The Metropolis single-spin-flip acceptance probability
$a(\Delta H, T) = \min(1, \exp(-\Delta H / T))$ at temperature $T$ ($k_B = 1$). -/
def metropolisAcceptProb (dH T : ℝ) : ℝ :=
  min 1 (Real.exp (-dH / T))

/-- Definitional unfolding of `metropolisAcceptProb`. -/
theorem metropolisAcceptProb_def (dH T : ℝ) :
    metropolisAcceptProb dH T = min 1 (Real.exp (-dH / T)) := by
  rfl

/-- `metropolisAcceptProb dH T` always lies in $(0, 1]$. -/
theorem metropolisAcceptProb_mem_Ioc (dH T : ℝ) :
    metropolisAcceptProb dH T ∈ Ioc 0 1 := by
  rw [metropolisAcceptProb_def]
  exact ⟨lt_min one_pos (Real.exp_pos _), min_le_left 1 _⟩

/-- Energy-lowering or energy-neutral spin flips ($\Delta H \le 0$ at $T > 0$) are accepted with
probability $1$. -/
theorem metropolisAcceptProb_of_nonpos {dH T : ℝ} (hdH : dH ≤ 0) (hT : 0 < T) :
    metropolisAcceptProb dH T = 1 := by
  rw [metropolisAcceptProb_def, min_eq_left_iff, Real.one_le_exp_iff]
  exact div_nonneg (neg_nonneg.mpr hdH) hT.le

/-- **Metropolis Detailed Balance**: for any microstate energies $E_1, E_2 \in \mathbb{R}$ and
temperature $T \in \mathbb{R}$,
$\exp(-E_1 / T)\,a(E_2 - E_1, T) = \exp(-E_2 / T)\,a(E_1 - E_2, T)$. -/
theorem metropolis_detailed_balance (E₁ E₂ T : ℝ) :
    Real.exp (-E₁ / T) * metropolisAcceptProb (E₂ - E₁) T =
      Real.exp (-E₂ / T) * metropolisAcceptProb (E₁ - E₂) T := by
  rw [metropolisAcceptProb_def, metropolisAcceptProb_def,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
  have h1 : -E₁ / T + -(E₂ - E₁) / T = -E₂ / T := by ring
  have h2 : -E₂ / T + -(E₁ - E₂) / T = -E₁ / T := by ring
  rw [h1, h2, min_comm]

/-- **2D Ising Metropolis Detailed Balance**: the canonical Boltzmann weights
`isingBoltzmannWeight T⁻¹ (ising2DCoupling J) 0` satisfy detailed balance with
`metropolisAcceptProb` between any two spin configurations $\omega_1, \omega_2$ on the periodic
$L \times L$ lattice. -/
theorem metropolis_detailed_balance_ising {L : ℕ} [NeZero L] (J T : ℝ)
    (ω₁ ω₂ : ZMod L × ZMod L → Bool) :
    isingBoltzmannWeight T⁻¹ (ising2DCoupling J) 0 ω₁ *
        metropolisAcceptProb
          (isingHamiltonian (ising2DCoupling J) 0 ω₂ -
            isingHamiltonian (ising2DCoupling J) 0 ω₁) T =
      isingBoltzmannWeight T⁻¹ (ising2DCoupling J) 0 ω₂ *
        metropolisAcceptProb
          (isingHamiltonian (ising2DCoupling J) 0 ω₁ -
            isingHamiltonian (ising2DCoupling J) 0 ω₂) T := by
  rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def]
  have h1 : -T⁻¹ * isingHamiltonian (ising2DCoupling J) 0 ω₁ =
      -isingHamiltonian (ising2DCoupling J) 0 ω₁ / T := by ring
  have h2 : -T⁻¹ * isingHamiltonian (ising2DCoupling J) 0 ω₂ =
      -isingHamiltonian (ising2DCoupling J) 0 ω₂ / T := by ring
  rw [h1, h2]
  exact metropolis_detailed_balance
    (isingHamiltonian (ising2DCoupling J) 0 ω₁)
    (isingHamiltonian (ising2DCoupling J) 0 ω₂) T

/-- Symmetric three-level threshold discretization of block magnetizations at $\pm \theta$
($\theta = 0.33$ in Appendix B.1), returning $-1, 0$, or $+1$. -/
def discretizeBlockMean (θ x : ℝ) : ℤ :=
  if x < -θ then -1 else if θ < x then 1 else 0

/-- Definitional unfolding of `discretizeBlockMean`. -/
theorem discretizeBlockMean_def (θ x : ℝ) :
    discretizeBlockMean θ x = if x < -θ then -1 else if θ < x then 1 else 0 := by
  rfl

/-- At $x = 0$ with threshold $\theta \ge 0$, `discretizeBlockMean θ 0 = 0`. -/
@[simp, grind =]
theorem discretizeBlockMean_zero {θ : ℝ} (hθ : 0 ≤ θ) :
    discretizeBlockMean θ 0 = 0 := by
  rw [discretizeBlockMean_def]
  split_ifs <;> first | decide | (exfalso; linarith)

/-- Odd reflection symmetry of symmetric threshold discretization for $\theta \ge 0$:
$\mathrm{discretizeBlockMean}(\theta, -x) = -\mathrm{discretizeBlockMean}(\theta, x)$. -/
theorem discretizeBlockMean_neg {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) :
    discretizeBlockMean θ (-x) = -discretizeBlockMean θ x := by
  rw [discretizeBlockMean_def, discretizeBlockMean_def]
  split_ifs <;> first | decide | (exfalso; linarith)

/-- For $\theta \ge 0$, `discretizeBlockMean θ` is monotone on $\mathbb{R}$. -/
theorem monotone_discretizeBlockMean {θ : ℝ} (hθ : 0 ≤ θ) :
    Monotone (discretizeBlockMean θ) := by
  intro x y hxy
  rw [discretizeBlockMean_def, discretizeBlockMean_def]
  split_ifs <;> first | decide | (exfalso; linarith)

private def zmodBlockEquiv (K b : ℕ) [NeZero K] [NeZero b] : ZMod K × Fin b ≃ ZMod (K * b) where
  toFun p := ((p.1.val * b + p.2.val : ℕ) : ZMod (K * b))
  invFun x :=
    (((x.val / b : ℕ) : ZMod K), ⟨x.val % b, Nat.mod_lt x.val (NeZero.pos b)⟩)
  left_inv p := by
    rcases p with ⟨u, i⟩
    have hb : 0 < b := NeZero.pos b
    have hu : u.val < K := ZMod.val_lt u
    have hlt : u.val * b + i.val < K * b := by
      calc u.val * b + i.val < u.val * b + b := Nat.add_lt_add_left i.isLt _
        _ = (u.val + 1) * b := by ring
        _ ≤ K * b := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hu)
    have hval : (((u.val * b + i.val : ℕ) : ZMod (K * b))).val = u.val * b + i.val :=
      ZMod.val_natCast_of_lt hlt
    ext
    · dsimp only
      rw [hval, mul_comm u.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt i.isLt, add_zero,
        ZMod.natCast_zmod_val]
    · dsimp only
      rw [hval, mul_comm u.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  right_inv x := by
    have hx : x.val < K * b := ZMod.val_lt x
    have hdiv : x.val / b < K := Nat.div_lt_of_lt_mul (mul_comm K b ▸ hx)
    have hval : (((x.val / b : ℕ) : ZMod K)).val = x.val / b := ZMod.val_natCast_of_lt hdiv
    dsimp only
    rw [hval, Nat.div_add_mod', ZMod.natCast_zmod_val]

/-- Exact block partition equivalence between `(ZMod K × ZMod K) × LatticeBlock 2 b` and the
periodic $(K b) \times (K b)$ torus `ZMod (K * b) × ZMod (K * b)` (`num_blocks = (L / b)^2`). -/
def torusBlockEquiv (K b : ℕ) [NeZero K] [NeZero b] :
    (ZMod K × ZMod K) × LatticeBlock 2 b ≃ ZMod (K * b) × ZMod (K * b) :=
  ((Equiv.refl (ZMod K × ZMod K)).prodCongr (finTwoArrowEquiv (Fin b)))
    |>.trans (Equiv.prodProdProdComm (ZMod K) (ZMod K) (Fin b) (Fin b))
    |>.trans ((zmodBlockEquiv K b).prodCongr (zmodBlockEquiv K b))

/-- Macroscopic block-discretized readout on a periodic $(K b) \times (K b)$ Ising lattice:
averages spins over each $b \times b$ block `u : ZMod K × ZMod K` via `torusBlockEquiv K b` and
applies `discretizeBlockMean θ`. -/
def isingLatticeCoarseGrain (K b : ℕ) [NeZero K] [NeZero b] (θ : ℝ)
    (ω : ZMod (K * b) × ZMod (K * b) → Bool) (u : ZMod K × ZMod K) : ℤ :=
  discretizeBlockMean θ (blockMean fun i : LatticeBlock 2 b ↦
    isingSpin (ω (torusBlockEquiv K b (u, i))))

/-- Global $\mathbb{Z}_2$ spin-flip oddness of the discretized Ising torus readout for
$\theta \ge 0$. -/
theorem isingLatticeCoarseGrain_flipConfig (K b : ℕ) [NeZero K] [NeZero b] {θ : ℝ}
    (hθ : 0 ≤ θ) (ω : ZMod (K * b) × ZMod (K * b) → Bool) (u : ZMod K × ZMod K) :
    isingLatticeCoarseGrain K b θ (flipConfig ω) u =
      -isingLatticeCoarseGrain K b θ ω u := by
  have hneg :
      (blockMean fun i : LatticeBlock 2 b ↦
        isingSpin (flipConfig ω (torusBlockEquiv K b (u, i)))) =
      -(blockMean fun i : LatticeBlock 2 b ↦
        isingSpin (ω (torusBlockEquiv K b (u, i)))) := by
    simp only [isingSpin_flipConfig, blockMean_def, Finset.sum_neg_distrib, mul_neg]
  rw [isingLatticeCoarseGrain, hneg, discretizeBlockMean_neg hθ, isingLatticeCoarseGrain]

end IsingModel

/-! ### Ising Block MaxEnt Optimality and Uniqueness -/

section IsingBlockMaxEnt

private lemma isingBlockMaxEntWeight_eq_measure_singleton (b : ℕ) {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) (ω : LatticeBlock 2 b → Bool) :
    (∏ i : LatticeBlock 2 b,
      if ω i then ENNReal.ofReal (isingSpinPosProb m)
      else ENNReal.ofReal (isingSpinNegProb m)) =
      isingBlockMeasure b hm {ω} := by
  rw [isingBlockMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases ω i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hneg : isingSpinNegProb m =
        ((unitInterval.toNNReal (unitInterval.symm (isingSpinPosProbUnit hm)) : ℝ≥0) : ℝ) := by
      change isingSpinNegProb m = 1 - (isingSpinPosProbUnit hm : ℝ)
      rw [coe_isingSpinPosProbUnit, isingSpinPosProb_def, isingSpinNegProb_def]; ring
    rw [hneg, ENNReal.ofReal_coe_nnreal]
  · simp only [↓reduceIte]
    change ENNReal.ofReal ((unitInterval.toNNReal (isingSpinPosProbUnit hm) : ℝ≥0) : ℝ) = _
    rw [ENNReal.ofReal_coe_nnreal]

/-- Canonical discrete i.i.d. MaxEnt spin probability mass function on a $b \times b$ 2D Ising
block `LatticeBlock 2 b → Bool` with target magnetization $m \in [-1, 1]$. -/
def isingBlockMaxEntPMF (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    PMF (LatticeBlock 2 b → Bool) :=
  PMF.ofFintype
    (fun ω ↦ ∏ i : LatticeBlock 2 b,
      if ω i then ENNReal.ofReal (isingSpinPosProb m)
      else ENNReal.ofReal (isingSpinNegProb m))
    (by
      simp_rw [isingBlockMaxEntWeight_eq_measure_singleton b hm]
      rw [sum_measure_singleton (s := Finset.univ), Finset.coe_univ, measure_univ])

/-- Definitional unfolding of `isingBlockMaxEntPMF`. -/
theorem isingBlockMaxEntPMF_def (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    (isingBlockMaxEntPMF b hm : (LatticeBlock 2 b → Bool) → ℝ≥0∞) =
      fun ω ↦ ∏ i : LatticeBlock 2 b,
        if ω i then ENNReal.ofReal (isingSpinPosProb m)
        else ENNReal.ofReal (isingSpinNegProb m) := by
  rfl

/-- Pointwise extended-real probability mass of `isingBlockMaxEntPMF b hm`. -/
@[simp, grind =]
theorem isingBlockMaxEntPMF_apply (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (ω : LatticeBlock 2 b → Bool) :
    isingBlockMaxEntPMF b hm ω =
      ∏ i : LatticeBlock 2 b,
        if ω i then ENNReal.ofReal (isingSpinPosProb m)
        else ENNReal.ofReal (isingSpinNegProb m) := by
  rfl

/-- The measure induced by `isingBlockMaxEntPMF b hm` coincides with `isingBlockMeasure b hm`. -/
@[simp]
theorem isingBlockMaxEntPMF_toMeasure (b : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    (isingBlockMaxEntPMF b hm).toMeasure = isingBlockMeasure b hm := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    isingBlockMaxEntPMF_apply, isingBlockMaxEntWeight_eq_measure_singleton b hm ω]

private lemma expected_blockMean_isingBlockMaxEntPMF {b : ℕ} (hb : 0 < b) {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) :
    (∑ ω : LatticeBlock 2 b → Bool,
      (isingBlockMaxEntPMF b hm ω).toReal * blockMean (fun i ↦ isingSpin (ω i))) = m := by
  have hint := integral_blockAvgRV_isingBlockMeasure hb hm
  rw [← isingBlockMaxEntPMF_toMeasure b hm, PMF.integral_eq_sum] at hint
  simpa only [smul_eq_mul, blockAvgRV_def] using hint

private lemma eq_pure_of_expected_blockMean_eq_spin {b : ℕ} (hb : 0 < b) (s₀ : Bool)
    (q : PMF (LatticeBlock 2 b → Bool))
    (hq : ∑ ω : LatticeBlock 2 b → Bool,
      (q ω).toReal * blockMean (fun i ↦ isingSpin (ω i)) = isingSpin s₀) :
    q = PMF.pure (fun _ ↦ s₀) := by
  have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hb) 2
  have hle : ∀ ω : LatticeBlock 2 b → Bool,
      isingSpin s₀ * blockMean (fun i ↦ isingSpin (ω i)) ≤ 1 := fun ω ↦ by
    rw [blockMean_def, mul_left_comm, inv_mul_le_one₀ hb2, Finset.mul_sum]
    calc ∑ i : LatticeBlock 2 b, isingSpin s₀ * isingSpin (ω i)
        ≤ ∑ _ : LatticeBlock 2 b, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by cases s₀ <;> cases ω i <;> norm_num
      _ = (b : ℝ) ^ 2 := by simp
  have hzero : (∑ ω : LatticeBlock 2 b → Bool,
      (q ω).toReal * (1 - isingSpin s₀ * blockMean (fun i ↦ isingSpin (ω i)))) = 0 := by
    simp_rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ (isingSpin s₀), mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one q, hq, ← sq,
      isingSpin_sq, sub_self]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle ω))] at hzero
  have hother : ∀ η : LatticeBlock 2 b → Bool, η ≠ (fun _ ↦ s₀) → (q η).toReal = 0 := by
    intro η hne
    rcases mul_eq_zero.mp (hzero η (Finset.mem_univ η)) with hq0 | hbm
    · exact hq0
    · exfalso; apply hne; ext i
      have h1 : ∑ j : LatticeBlock 2 b, isingSpin s₀ * isingSpin (η j) = (b : ℝ) ^ 2 := by
        have hbm' := (sub_eq_zero.mp hbm).symm
        rw [blockMean_def, mul_left_comm, Finset.mul_sum] at hbm'
        have hbm'' := congr_arg ((b : ℝ) ^ 2 * ·) hbm'
        rwa [← mul_assoc, mul_inv_cancel₀ hb2.ne', one_mul, mul_one] at hbm''
      have hsum : (∑ j : LatticeBlock 2 b, (1 - isingSpin s₀ * isingSpin (η j))) = 0 := by
        simp [Finset.sum_sub_distrib, h1]
      rw [Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ by cases s₀ <;> cases η j <;> norm_num] at hsum
      have hi := hsum i (Finset.mem_univ i)
      cases s₀ <;> cases hη : η i <;> simp_all
  have htop : (q (fun _ ↦ s₀)).toReal = 1 := by
    rw [← PMF.sum_toReal_eq_one q, Finset.sum_eq_single (fun _ ↦ s₀)]
    · intro η _ hne; exact hother η hne
    · simp
  ext ω
  by_cases hω : ω = fun _ ↦ s₀
  · subst hω
    rw [PMF.pure_apply_self, ← ENNReal.ofReal_toReal (PMF.apply_ne_top q _), htop,
      ENNReal.ofReal_one]
  · rw [PMF.pure_apply_of_ne (fun _ ↦ s₀) ω hω,
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top q ω), hother ω hω, ENNReal.ofReal_zero]

/-- **Ising Block MaxEnt Optimality & Uniqueness**: on a $b \times b$ 2D Ising block ($b > 0$) with
target magnetization $m \in [-1, 1]$, among all distributions `p : PMF (LatticeBlock 2 b → Bool)`
having expected block magnetization $m$, `isingBlockMaxEntPMF b hm` uniquely maximizes discrete
Shannon entropy `pmfShannonEntropyReal`. -/
theorem isMaxEnt_isingBlockMaxEntPMF {b : ℕ} (hb : 0 < b) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (p : PMF (LatticeBlock 2 b → Bool))
    (hp : ∑ ω : LatticeBlock 2 b → Bool,
      (p ω).toReal * blockMean (fun i ↦ isingSpin (ω i)) = m) :
    pmfShannonEntropyReal p ≤ pmfShannonEntropyReal (isingBlockMaxEntPMF b hm) ∧
      (pmfShannonEntropyReal p = pmfShannonEntropyReal (isingBlockMaxEntPMF b hm) ↔
        p = isingBlockMaxEntPMF b hm) := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm_gt
  · have hp_pure := eq_pure_of_expected_blockMean_eq_spin hb false p hp
    have hmax_pure := eq_pure_of_expected_blockMean_eq_spin hb false (isingBlockMaxEntPMF b hm)
      (expected_blockMean_isingBlockMaxEntPMF hb hm)
    rw [hp_pure, hmax_pure]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
  rcases eq_or_lt_of_le hm.2 with rfl | hm_lt
  · have hp_pure := eq_pure_of_expected_blockMean_eq_spin hb true p hp
    have hmax_pure := eq_pure_of_expected_blockMean_eq_spin hb true (isingBlockMaxEntPMF b hm)
      (expected_blockMean_isingBlockMaxEntPMF hb hm)
    rw [hp_pure, hmax_pure]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
  set pPos : ℝ := isingSpinPosProb m
  set pNeg : ℝ := isingSpinNegProb m
  have hpPos : 0 < pPos := by simp only [pPos, isingSpinPosProb_def]; linarith
  have hpNeg : 0 < pNeg := by simp only [pNeg, isingSpinNegProb_def]; linarith
  set h : ℝ := (1 / 2 : ℝ) * Real.log (pPos / pNeg)
  set c : ℝ := Real.sqrt (pPos * pNeg)
  have hexp_h : Real.exp h = Real.sqrt (pPos / pNeg) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hpPos hpNeg)]; congr 1; ring
  have htrue : c * Real.exp (h * isingSpin true) = pPos := by
    rw [isingSpin_true, mul_one, hexp_h, ← Real.sqrt_mul (mul_nonneg hpPos.le hpNeg.le)]
    have hmul : (pPos * pNeg) * (pPos / pNeg) = pPos ^ 2 := by
      have hpNeg_ne : pNeg ≠ 0 := hpNeg.ne'; field_simp [hpNeg_ne]
    rw [hmul, Real.sqrt_sq hpPos.le]
  have hfalse : c * Real.exp (h * isingSpin false) = pNeg := by
    rw [isingSpin_false, mul_neg, mul_one, Real.exp_neg, hexp_h, ← Real.sqrt_inv, inv_div,
      ← Real.sqrt_mul (mul_nonneg hpPos.le hpNeg.le)]
    have hmul : (pPos * pNeg) * (pNeg / pPos) = pNeg ^ 2 := by
      have hpPos_ne : pPos ≠ 0 := hpPos.ne'; field_simp [hpPos_ne]
    rw [hmul, Real.sqrt_sq hpNeg.le]
  let E : (LatticeBlock 2 b → Bool) → ℝ := fun ω ↦ -blockMean (fun i ↦ isingSpin (ω i))
  let β : ℝ := (b : ℝ) ^ 2 * h
  have hprod_eq : ∀ ω : LatticeBlock 2 b → Bool,
      (isingBlockMaxEntPMF b hm ω).toReal = c ^ (b ^ 2) * Real.exp (-β * E ω) := fun ω ↦ by
    rw [isingBlockMaxEntPMF_apply, ENNReal.toReal_prod]
    have hsite : ∀ i : LatticeBlock 2 b,
        (if ω i then ENNReal.ofReal pPos else ENNReal.ofReal pNeg).toReal =
          c * Real.exp (h * isingSpin (ω i)) := fun i ↦ by
      cases hωi : ω i
      · simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_ofReal hpNeg.le, hfalse]
      · simp only [↓reduceIte, ENNReal.toReal_ofReal hpPos.le, htrue]
    rw [Finset.prod_congr rfl fun i _ ↦ hsite i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, card_latticeBlock, ← Real.exp_sum]
    congr 2; rw [← Finset.mul_sum]
    have hb2_ne : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hb.ne')
    have hsum_spin : ∑ i : LatticeBlock 2 b, isingSpin (ω i) =
        (b : ℝ) ^ 2 * blockMean (fun i ↦ isingSpin (ω i)) := by
      rw [blockMean_def]; field_simp [hb2_ne]
    rw [hsum_spin]; simp only [β, E]; ring
  have hc_eq : c ^ (b ^ 2) = (partitionFn E β)⁻¹ := by
    have hsum1 : ∑ ω : LatticeBlock 2 b → Bool, (isingBlockMaxEntPMF b hm ω).toReal = 1 :=
      PMF.sum_toReal_eq_one (isingBlockMaxEntPMF b hm)
    simp_rw [hprod_eq, ← Finset.mul_sum, ← partitionFn_def] at hsum1
    exact eq_inv_of_mul_eq_one_left hsum1
  have hboltz : isingBlockMaxEntPMF b hm = boltzmannPMF E β := by
    ext ω
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (isingBlockMaxEntPMF b hm) ω),
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (boltzmannPMF E β) ω),
      hprod_eq ω, hc_eq, boltzmannPMF_toReal_apply, inv_mul_eq_div]
  have hpE : (∑ ω : LatticeBlock 2 b → Bool, (p ω).toReal * E ω) = -m := by
    simp only [E, mul_neg, Finset.sum_neg_distrib, hp]
  have hmaxE : (∑ ω : LatticeBlock 2 b → Bool,
      (isingBlockMaxEntPMF b hm ω).toReal * E ω) = -m := by
    simp only [E, mul_neg, Finset.sum_neg_distrib, expected_blockMean_isingBlockMaxEntPMF hb hm]
  have hent_max : pmfShannonEntropyReal (isingBlockMaxEntPMF b hm) =
      logPartitionFn E β + β * (-m) := by
    rw [← hmaxE]
    exact (pmfShannonEntropyReal_eq_logPartitionFn_add_mul_energy_iff
      (isingBlockMaxEntPMF b hm) E β).2 hboltz
  refine ⟨?_, ?_⟩
  · rw [hent_max, ← hpE]; exact pmfShannonEntropyReal_le_logPartitionFn_add_mul_energy p E β
  · rw [hent_max, ← hpE, hboltz]
    exact pmfShannonEntropyReal_eq_logPartitionFn_add_mul_energy_iff p E β

end IsingBlockMaxEnt

/-! ### Onsager 2D Ising Critical Temperature -/

section OnsagerCriticalTemp

/-- Onsager's exact critical temperature $T_c(J) = 2 J / \log(1 + \sqrt{2})$ for the 2D
nearest-neighbor square-lattice Ising model with ferromagnetic coupling $J$ ($k_B = 1$). -/
def ising2DCriticalTemp (J : ℝ) : ℝ :=
  2 * J / Real.log (1 + Real.sqrt 2)

/-- Definitional unfolding of `ising2DCriticalTemp`. -/
theorem ising2DCriticalTemp_def (J : ℝ) :
    ising2DCriticalTemp J = 2 * J / Real.log (1 + Real.sqrt 2) := by
  rfl

@[simp, grind =]
theorem ising2DCriticalTemp_apply (J : ℝ) :
    ising2DCriticalTemp J = 2 * J / Real.log (1 + Real.sqrt 2) := by
  rfl

private lemma log_one_add_sqrt_two_pos : 0 < Real.log (1 + Real.sqrt 2) :=
  Real.log_pos (by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith)

/-- For positive coupling $J > 0$, Onsager's critical temperature `ising2DCriticalTemp J` is
strictly positive. -/
theorem ising2DCriticalTemp_pos {J : ℝ} (hJ : 0 < J) : 0 < ising2DCriticalTemp J := by
  rw [ising2DCriticalTemp_def]; exact div_pos (by linarith) log_one_add_sqrt_two_pos

/-- Exact exponential characterization $\exp(2 / T_c(1)) = 1 + \sqrt{2}$ of the unit-coupling
2D Ising critical temperature. -/
theorem exp_two_div_ising2DCriticalTemp_one :
    Real.exp (2 / ising2DCriticalTemp 1) = 1 + Real.sqrt 2 := by
  have harg : 2 / ising2DCriticalTemp 1 = Real.log (1 + Real.sqrt 2) := by
    rw [ising2DCriticalTemp_def, mul_one, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num)]
  rw [harg, Real.exp_log (by positivity)]

/-- Rigorous numerical enclosure $2.269 < T_c(1) < 2.270$ for the unit-coupling 2D Ising critical
temperature $T_c(1) = 2 / \log(1 + \sqrt{2})$, matching $T = 2.2 \approx T_c$ in Appendix B.1 and
$T = 2.0 < T_c < 2.5$ in Appendix C. -/
theorem ising2DCriticalTemp_unit_bounds :
    (2.269 : ℝ) < ising2DCriticalTemp 1 ∧ ising2DCriticalTemp 1 < (2.270 : ℝ) := by
  have hlog_pos : 0 < Real.log (1 + Real.sqrt 2) := log_one_add_sqrt_two_pos
  have h1_pos : 0 < 1 + Real.sqrt 2 := by positivity
  have hsqrt_gt : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hexp_lower : Real.exp (200 / 227 : ℝ) < 1 + Real.sqrt 2 := by
    have hbd := Real.exp_bound' (x := (200 / 227 : ℝ))
      (by norm_num) (by norm_num) (by norm_num : 0 < 8)
    have hpoly :
        (∑ m ∈ Finset.range 8, (200 / 227 : ℝ) ^ m / m.factorial) +
          (200 / 227 : ℝ) ^ 8 * ((8 : ℕ) + 1) / ((8 : ℕ).factorial * (8 : ℕ)) <
        (2.4142 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp_upper : 1 + Real.sqrt 2 < Real.exp (2000 / 2269 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2000 / 2269 : ℝ)) (by norm_num) 9
    have hpoly : (2.4143 : ℝ) <
        ∑ i ∈ Finset.range 9, (2000 / 2269 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hlog_gt : (200 / 227 : ℝ) < Real.log (1 + Real.sqrt 2) :=
    (Real.lt_log_iff_exp_lt h1_pos).mpr hexp_lower
  have hlog_lt : Real.log (1 + Real.sqrt 2) < (2000 / 2269 : ℝ) :=
    (Real.log_lt_iff_lt_exp h1_pos).mpr hexp_upper
  rw [ising2DCriticalTemp_def, mul_one]
  refine ⟨(lt_div_iff₀ hlog_pos).mpr (by nlinarith), (div_lt_iff₀ hlog_pos).mpr (by nlinarith)⟩

end OnsagerCriticalTemp

/-! ### Metropolis Transition Bridge, Three-Level Fin 3 Readout, and Torus-Wide MaxEnt Measure -/

section AppendixB1IsingBridge

/-- Direct transition-probability formula for the single-spin-flip 2D Ising Metropolis kernel
`isingMetropolisKernel L J T` between any two distinct spin configurations $\omega_1 \ne \omega_2$:
the transition weight equals the uniform proposal probability times
`ENNReal.ofReal (metropolisAcceptProb (H(ω₂) - H(ω₁)) T)`. -/
theorem isingMetropolisKernel_apply_singleton_of_ne {L : ℕ} [NeZero L] (J T : ℝ)
    {ω₁ ω₂ : ZMod L × ZMod L → Bool} (hne : ω₂ ≠ ω₁) :
    isingMetropolisKernel L J T ω₁ {ω₂} =
      singleSpinFlipKernel (ZMod L × ZMod L) ω₁ {ω₂} *
        ENNReal.ofReal
          (metropolisAcceptProb
            (isingHamiltonian (ising2DCoupling J) 0 ω₂ -
              isingHamiltonian (ising2DCoupling J) 0 ω₁) T) := by
  rw [isingMetropolisKernel_def,
    ProbabilityTheory.Kernel.metropolis_apply_singleton_of_ne
      (singleSpinFlipKernel (ZMod L × ZMod L)) T⁻¹
      (isingHamiltonian (ising2DCoupling J) 0) hne,
    metropolisAcceptProb_def]
  congr 3
  ring

/-- Three-level `Fin 3` threshold discretization of block magnetizations at $\pm \theta$,
encoding `0` ($< -\theta$), `1` ($[-\theta, \theta]$), and `2` ($> \theta$). -/
def discretizeBlockMeanFin3 (θ x : ℝ) : Fin 3 :=
  if x < -θ then 0 else if θ < x then 2 else 1

/-- Definitional unfolding of `discretizeBlockMeanFin3`. -/
theorem discretizeBlockMeanFin3_def (θ x : ℝ) :
    discretizeBlockMeanFin3 θ x = if x < -θ then 0 else if θ < x then 2 else 1 := by
  rfl

/-- Pointwise evaluation of `discretizeBlockMeanFin3`. -/
@[simp, grind =]
theorem discretizeBlockMeanFin3_apply (θ x : ℝ) :
    discretizeBlockMeanFin3 θ x = if x < -θ then 0 else if θ < x then 2 else 1 := by
  rfl

/-- Canonical injective encoding `fin3ToSign : Fin 3 → ℤ` mapping `0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`. -/
def fin3ToSign : Fin 3 → ℤ :=
  ![(-1 : ℤ), 0, 1]

/-- Definitional unfolding of `fin3ToSign`. -/
theorem fin3ToSign_def : fin3ToSign = ![(-1 : ℤ), 0, 1] := by
  rfl

@[simp, grind =]
theorem fin3ToSign_zero : fin3ToSign 0 = -1 := by
  rw [fin3ToSign_def]
  rfl

@[simp, grind =]
theorem fin3ToSign_one : fin3ToSign 1 = 0 := by
  rw [fin3ToSign_def]
  rfl

@[simp, grind =]
theorem fin3ToSign_two : fin3ToSign 2 = 1 := by
  rw [fin3ToSign_def]
  rfl

/-- `fin3ToSign` is injective from `Fin 3` into `ℤ`. -/
theorem fin3ToSign_injective : Function.Injective fin3ToSign := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [fin3ToSign_def]

/-- Exact correspondence between the `ℤ`-valued threshold discretization `discretizeBlockMean` and
the `Fin 3`-valued discretization `discretizeBlockMeanFin3` via `fin3ToSign`. -/
theorem discretizeBlockMean_eq_fin3ToSign (θ x : ℝ) :
    discretizeBlockMean θ x = fin3ToSign (discretizeBlockMeanFin3 θ x) := by
  rw [discretizeBlockMean_def, discretizeBlockMeanFin3_def]
  split_ifs <;> simp

/-- Three-level (`Fin 3`-valued) macroscopic block-discretized readout on a periodic
$(K b) \times (K b)$ Ising lattice: averages spins over each $b \times b$ block
`u : ZMod K × ZMod K` via `torusBlockEquiv K b` and applies `discretizeBlockMeanFin3 θ`. -/
def isingLatticeCoarseGrainFin3 (K b : ℕ) [NeZero K] [NeZero b] (θ : ℝ)
    (ω : ZMod (K * b) × ZMod (K * b) → Bool) (u : ZMod K × ZMod K) : Fin 3 :=
  discretizeBlockMeanFin3 θ (blockMean fun i : LatticeBlock 2 b ↦
    isingSpin (ω (torusBlockEquiv K b (u, i))))

/-- Definitional unfolding of `isingLatticeCoarseGrainFin3`. -/
theorem isingLatticeCoarseGrainFin3_def (K b : ℕ) [NeZero K] [NeZero b] (θ : ℝ)
    (ω : ZMod (K * b) × ZMod (K * b) → Bool) (u : ZMod K × ZMod K) :
    isingLatticeCoarseGrainFin3 K b θ ω u =
      discretizeBlockMeanFin3 θ (blockMean fun i : LatticeBlock 2 b ↦
        isingSpin (ω (torusBlockEquiv K b (u, i)))) := by
  rfl

/-- Pointwise evaluation of `isingLatticeCoarseGrainFin3`. -/
@[simp, grind =]
theorem isingLatticeCoarseGrainFin3_apply (K b : ℕ) [NeZero K] [NeZero b] (θ : ℝ)
    (ω : ZMod (K * b) × ZMod (K * b) → Bool) (u : ZMod K × ZMod K) :
    isingLatticeCoarseGrainFin3 K b θ ω u =
      discretizeBlockMeanFin3 θ (blockMean fun i : LatticeBlock 2 b ↦
        isingSpin (ω (torusBlockEquiv K b (u, i)))) := by
  rfl

/-- Exact factorization of the `ℤ`-valued lattice readout `isingLatticeCoarseGrain` through
`isingLatticeCoarseGrainFin3` via coordinatewise composition with `fin3ToSign`. -/
theorem isingLatticeCoarseGrain_eq_comp_fin3 (K b : ℕ) [NeZero K] [NeZero b] (θ : ℝ) :
    isingLatticeCoarseGrain K b θ =
      fun ω u ↦ fin3ToSign (isingLatticeCoarseGrainFin3 K b θ ω u) := by
  funext ω u
  exact discretizeBlockMean_eq_fin3ToSign θ _

private lemma postcomp_fin3ToSign_injective (K : ℕ) :
    Function.Injective (fun (f : ZMod K × ZMod K → Fin 3) u ↦ fin3ToSign (f u)) := by
  intro f g hfg
  funext u
  exact fin3ToSign_injective (congrFun hfg u)

/-- Mutual information is invariant under pushing forward both marginals by measurable maps whose
left-inverse is measurable (in particular, injective maps on discrete countable spaces). -/
private lemma mutualInfo_map_prodMap_of_leftInverse
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {f : α → γ} {g : β → δ} {f' : γ → α} {g' : δ → β}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hlf : Function.LeftInverse f' f) (hlg : Function.LeftInverse g' g) :
    mutualInfo (ρ.map (Prod.map f g)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ hf hg) ?_
  have hinv := mutualInfo_map_prodMap_le (ρ.map (Prod.map f g)) hf' hg'
  have hcomp : Prod.map f' g' ∘ Prod.map f g = id := by
    ext ⟨a, b⟩ <;> simp [hlf a, hlg b]
  rwa [Measure.map_map (hf'.prodMap hg') (hf.prodMap hg), hcomp, Measure.map_id] at hinv

/-- Effective information (`effectiveInfoENNReal`) is identical for the `ℤ`-valued readout
`isingLatticeCoarseGrain K b θ` and its `Fin 3`-valued representation
`isingLatticeCoarseGrainFin3 K b θ`. -/
theorem effectiveInfoENNReal_isingLatticeCoarseGrain_eq_fin3 (K b : ℕ) [NeZero K] [NeZero b]
    (J T θ : ℝ) (dt : ℕ) (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool))
    [IsProbabilityMeasure μ_do] :
    effectiveInfoENNReal (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrain K b θ) μ_do =
      effectiveInfoENNReal (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) μ_do := by
  let emb : (ZMod K × ZMod K → Fin 3) → (ZMod K × ZMod K → ℤ) :=
    fun f u ↦ fin3ToSign (f u)
  have hemb_inj : Function.Injective emb := postcomp_fin3ToSign_injective K
  have : Nonempty (ZMod K × ZMod K → Fin 3) := ⟨fun _ ↦ 0⟩
  let inv : (ZMod K × ZMod K → ℤ) → (ZMod K × ZMod K → Fin 3) := Function.invFun emb
  have hleft : Function.LeftInverse inv emb := Function.leftInverse_invFun hemb_inj
  have hT_eq : isingLatticeCoarseGrain K b θ = emb ∘ isingLatticeCoarseGrainFin3 K b θ := by
    funext ω u
    exact (isingLatticeCoarseGrain_eq_comp_fin3 K b θ) ▸ rfl
  have h_fin3_meas : Measurable (isingLatticeCoarseGrainFin3 K b θ) := Measurable.of_discrete
  have hemb_meas : Measurable emb := Measurable.of_discrete
  have hinv_meas : Measurable inv := Measurable.of_discrete
  have hjoint :
      macroJointLaw (isingMetropolisKernel (K * b) J T) dt (isingLatticeCoarseGrain K b θ) μ_do =
        (macroJointLaw (isingMetropolisKernel (K * b) J T) dt
          (isingLatticeCoarseGrainFin3 K b θ) μ_do).map (Prod.map emb emb) := by
    rw [macroJointLaw_def, macroJointLaw_def, hT_eq,
      Measure.map_map (hemb_meas.prodMap hemb_meas) (h_fin3_meas.prodMap h_fin3_meas),
      Prod.map_comp_map]
  have : IsProbabilityMeasure
      (macroJointLaw (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) μ_do) :=
    isProbabilityMeasure_macroJointLaw (isingMetropolisKernel (K * b) J T) dt h_fin3_meas μ_do
  rw [effectiveInfoENNReal_def, effectiveInfoENNReal_def, hjoint]
  exact mutualInfo_map_prodMap_of_leftInverse _ hemb_meas hemb_meas hinv_meas hinv_meas hleft hleft

/-- **Upper bound on 2D Ising effective information (bits)**: under any intervention probability
measure `μ_do`, the effective information of the three-level coarse-graining
`isingLatticeCoarseGrainFin3 K b θ` on a $(K b) \times (K b)$ torus is at most
$K^2 \log_2 3$. -/
theorem effectiveInfoBits_isingMetropolis_le (K b : ℕ) [NeZero K] [NeZero b]
    (J T θ : ℝ) (dt : ℕ) (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool))
    [IsProbabilityMeasure μ_do] :
    effectiveInfoBits (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) μ_do ≤
      (K ^ 2 : ℝ) * Real.logb 2 3 := by
  have hle := effectiveInfoBits_le_logb_two_card (isingMetropolisKernel (K * b) J T) dt
    (Measurable.of_discrete : Measurable (isingLatticeCoarseGrainFin3 K b θ)) μ_do
  have hcard : Fintype.card (ZMod K × ZMod K → Fin 3) = 3 ^ (K ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, ← sq]
  rw [hcard, Nat.cast_pow, Real.logb_pow, Nat.cast_pow] at hle
  exact hle

/-- **Upper bound on 2D Ising per-block effective information (bits)**: normalizing by
`numBlocks = K ^ 2` gives $\bar{\mathrm{EI}}_\ell \le \log_2 3$. -/
theorem perBlockEffectiveInfoBits_isingMetropolis_le (K b : ℕ) [NeZero K] [NeZero b]
    (J T θ : ℝ) (dt : ℕ) (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool))
    [IsProbabilityMeasure μ_do] :
    perBlockEffectiveInfoBits (K ^ 2) (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) μ_do ≤
      Real.logb 2 3 := by
  have hK2 : 0 < K ^ 2 := pow_pos (NeZero.pos K) 2
  have hK2_ne : (K ^ 2 : ℝ) ≠ 0 := by exact_mod_cast hK2.ne'
  have hle := effectiveInfoBits_isingMetropolis_le K b J T θ dt μ_do
  have hper := (perBlockEffectiveInfoBits_le_iff_of_pos hK2
    (isingMetropolisKernel (K * b) J T) dt (isingLatticeCoarseGrainFin3 K b θ) μ_do
    ((K ^ 2 : ℝ) * Real.logb 2 3)).mpr hle
  rwa [Nat.cast_pow, mul_div_cancel_left₀ _ hK2_ne] at hper

private def latticeOfBlocks (K b : ℕ) [NeZero K] [NeZero b]
    (f : ZMod K × ZMod K → LatticeBlock 2 b → Bool) :
    ZMod (K * b) × ZMod (K * b) → Bool :=
  fun x ↦ f (torusBlockEquiv K b |>.symm x).1 (torusBlockEquiv K b |>.symm x).2

private def blockOfLattice (K b : ℕ) [NeZero K] [NeZero b]
    (ω : ZMod (K * b) × ZMod (K * b) → Bool) (u : ZMod K × ZMod K) :
    LatticeBlock 2 b → Bool :=
  fun i ↦ ω (torusBlockEquiv K b (u, i))

private lemma blockOfLattice_comp_latticeOfBlocks (K b : ℕ) [NeZero K] [NeZero b]
    (u : ZMod K × ZMod K) :
    (fun ω ↦ blockOfLattice K b ω u) ∘ latticeOfBlocks K b = Function.eval u := by
  funext f i
  simp only [Function.comp_apply, blockOfLattice, latticeOfBlocks, Equiv.symm_apply_apply]

/-- **Torus-wide Ising block MaxEnt intervention measure** (`initialize_spins_maxent(L, b, m)`
from Appendix B.1): independent copies of `isingBlockMeasure b hm` across all $K^2$ blocks
`u : ZMod K × ZMod K`, pushed forward onto the periodic $(K b) \times (K b)$ torus
`ZMod (K * b) × ZMod (K * b) → Bool` via `torusBlockEquiv K b`. -/
def isingLatticeBlockMeasure (K b : ℕ) [NeZero K] [NeZero b] {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    Measure (ZMod (K * b) × ZMod (K * b) → Bool) :=
  (Measure.pi fun _ : ZMod K × ZMod K ↦ isingBlockMeasure b hm).map (latticeOfBlocks K b)

/-- Definitional unfolding of `isingLatticeBlockMeasure`. -/
theorem isingLatticeBlockMeasure_def (K b : ℕ) [NeZero K] [NeZero b] {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) :
    isingLatticeBlockMeasure K b hm =
      (Measure.pi fun _ : ZMod K × ZMod K ↦ isingBlockMeasure b hm).map
        (fun f x ↦ f (torusBlockEquiv K b |>.symm x).1 (torusBlockEquiv K b |>.symm x).2) := by
  rfl

/-- `isingLatticeBlockMeasure K b hm` is a probability measure on the torus spin space. -/
instance instIsProbabilityMeasure_isingLatticeBlockMeasure (K b : ℕ) [NeZero K] [NeZero b]
    {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (isingLatticeBlockMeasure K b hm) := by
  rw [isingLatticeBlockMeasure_def]
  exact ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

/-- Pulling back any block `u : ZMod K × ZMod K` of the torus-wide MaxEnt intervention
`isingLatticeBlockMeasure K b hm` to `LatticeBlock 2 b → Bool` yields `isingBlockMeasure b hm`. -/
theorem map_block_isingLatticeBlockMeasure (K b : ℕ) [NeZero K] [NeZero b] {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) (u : ZMod K × ZMod K) :
    (isingLatticeBlockMeasure K b hm).map
        (fun ω : ZMod (K * b) × ZMod (K * b) → Bool ↦
          fun i : LatticeBlock 2 b ↦ ω (torusBlockEquiv K b (u, i))) =
      isingBlockMeasure b hm := by
  change (Measure.map (latticeOfBlocks K b)
      (Measure.pi fun _ : ZMod K × ZMod K ↦ isingBlockMeasure b hm)).map
      (fun ω ↦ blockOfLattice K b ω u) = isingBlockMeasure b hm
  rw [Measure.map_map (Measurable.of_discrete : Measurable (fun ω ↦ blockOfLattice K b ω u))
      (Measurable.of_discrete : Measurable (latticeOfBlocks K b)),
    blockOfLattice_comp_latticeOfBlocks K b u]
  exact (measurePreserving_eval (fun _ : ZMod K × ZMod K ↦ isingBlockMeasure b hm) u).map_eq

/-- Under the torus-wide MaxEnt intervention `isingLatticeBlockMeasure K b hm`, every block `u`
has expected block magnetization equal to the target $m$. -/
theorem integral_blockAvgRV_isingLatticeBlockMeasure (K b : ℕ) [NeZero K] [NeZero b] {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) (u : ZMod K × ZMod K) :
    ∫ ω : ZMod (K * b) × ZMod (K * b) → Bool,
      blockAvgRV (fun (i : LatticeBlock 2 b) (ω : ZMod (K * b) × ZMod (K * b) → Bool) ↦
        isingSpin (ω (torusBlockEquiv K b (u, i)))) ω ∂isingLatticeBlockMeasure K b hm = m := by
  have hb : 0 < b := NeZero.pos b
  let blockProj : (ZMod (K * b) × ZMod (K * b) → Bool) → (LatticeBlock 2 b → Bool) :=
    fun ω i ↦ ω (torusBlockEquiv K b (u, i))
  let blockMeanSpin : (LatticeBlock 2 b → Bool) → ℝ :=
    blockAvgRV (fun (i : LatticeBlock 2 b) (η : LatticeBlock 2 b → Bool) ↦ isingSpin (η i))
  have hcomp : (fun ω : ZMod (K * b) × ZMod (K * b) → Bool ↦
      blockAvgRV (fun (i : LatticeBlock 2 b) (ω : ZMod (K * b) × ZMod (K * b) → Bool) ↦
        isingSpin (ω (torusBlockEquiv K b (u, i)))) ω) =
      fun ω ↦ blockMeanSpin (blockProj ω) := by
    funext ω
    simp only [blockAvgRV_def, blockMeanSpin, blockProj]
  rw [hcomp, ← integral_map (Measurable.of_discrete : Measurable blockProj).aemeasurable
      (Measurable.of_discrete : Measurable blockMeanSpin).aestronglyMeasurable,
    map_block_isingLatticeBlockMeasure K b hm u]
  exact integral_blockAvgRV_isingBlockMeasure hb hm

/-- Under the torus-wide MaxEnt intervention `isingLatticeBlockMeasure K b hm`, every block `u`'s
block-average magnetization has exact variance $(1 - m^2) / b^2$. -/
theorem variance_blockAvgRV_isingLatticeBlockMeasure (K b : ℕ) [NeZero K] [NeZero b] {m : ℝ}
    (hm : m ∈ Icc (-1 : ℝ) 1) (u : ZMod K × ZMod K) :
    variance (blockAvgRV (fun (i : LatticeBlock 2 b)
      (ω : ZMod (K * b) × ZMod (K * b) → Bool) ↦
        isingSpin (ω (torusBlockEquiv K b (u, i))))) (isingLatticeBlockMeasure K b hm) =
      (1 - m ^ 2) / (b : ℝ) ^ 2 := by
  have hb : 0 < b := NeZero.pos b
  let blockProj : (ZMod (K * b) × ZMod (K * b) → Bool) → (LatticeBlock 2 b → Bool) :=
    fun ω i ↦ ω (torusBlockEquiv K b (u, i))
  let blockMeanSpin : (LatticeBlock 2 b → Bool) → ℝ :=
    blockAvgRV (fun (i : LatticeBlock 2 b) (η : LatticeBlock 2 b → Bool) ↦ isingSpin (η i))
  have hcomp : blockAvgRV (fun (i : LatticeBlock 2 b)
      (ω : ZMod (K * b) × ZMod (K * b) → Bool) ↦
        isingSpin (ω (torusBlockEquiv K b (u, i)))) = blockMeanSpin ∘ blockProj := by
    funext ω
    simp only [Function.comp_apply, blockAvgRV_def, blockMeanSpin, blockProj]
  rw [hcomp, ← variance_map (Measurable.of_discrete : Measurable blockMeanSpin).aemeasurable
      (Measurable.of_discrete : Measurable blockProj).aemeasurable,
    map_block_isingLatticeBlockMeasure K b hm u]
  exact variance_blockAvgRV_isingBlockMeasure hb hm

/-- Under the torus-wide MaxEnt intervention `isingLatticeBlockMeasure K b hm`, the single-sweep
(or arbitrary-horizon `dt`) 2D Ising Metropolis per-block effective information with three-level
readout `isingLatticeCoarseGrainFin3 K b θ` satisfies `0 ≤ bar(EI) ≤ log₂ 3`. -/
theorem perBlockEffectiveInfoBits_isingLatticeBlockMeasure_mem_Icc
    (K b : ℕ) [NeZero K] [NeZero b] (J T θ : ℝ) (dt : ℕ) {m : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1) :
    perBlockEffectiveInfoBits (K ^ 2) (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) (isingLatticeBlockMeasure K b hm) ∈
      Icc 0 (Real.logb 2 3) :=
  ⟨perBlockEffectiveInfoBits_nonneg _ _ _ _ _,
    perBlockEffectiveInfoBits_isingMetropolis_le K b J T θ dt (isingLatticeBlockMeasure K b hm)⟩

/-- Equal-weight mixture of torus-wide Ising block MaxEnt interventions across a nonempty finite
family `targets : Fin n → Icc (-1 : ℝ) 1` (e.g. $m \in \{-0.8, 0, +0.8\}$ in Appendix B.1). -/
def isingTargetMixtureMeasure (K b : ℕ) [NeZero K] [NeZero b] {n : ℕ} (_hn : 0 < n)
    (targets : Fin n → Icc (-1 : ℝ) 1) :
    Measure (ZMod (K * b) × ZMod (K * b) → Bool) :=
  (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, isingLatticeBlockMeasure K b (targets k).2

/-- Definitional unfolding of `isingTargetMixtureMeasure`. -/
theorem isingTargetMixtureMeasure_def (K b : ℕ) [NeZero K] [NeZero b] {n : ℕ} (_hn : 0 < n)
    (targets : Fin n → Icc (-1 : ℝ) 1) :
    isingTargetMixtureMeasure K b _hn targets =
      (n : ℝ≥0∞)⁻¹ • ∑ k : Fin n, isingLatticeBlockMeasure K b (targets k).2 := by rfl

/-- `isingTargetMixtureMeasure K b hn targets` is a probability measure on the torus spin space. -/
instance instIsProbabilityMeasure_isingTargetMixtureMeasure (K b : ℕ) [NeZero K] [NeZero b]
    {n : ℕ} (hn : 0 < n) (targets : Fin n → Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (isingTargetMixtureMeasure K b hn targets) := by
  refine ⟨?_⟩
  rw [isingTargetMixtureMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [measure_univ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)

/-- Under `isingTargetMixtureMeasure`, 2D Ising Metropolis per-block effective information lies
in $[0, \log_2 3]$. -/
theorem perBlockEffectiveInfoBits_isingTargetMixtureMeasure_mem_Icc
    (K b : ℕ) [NeZero K] [NeZero b] (J T θ : ℝ) (dt : ℕ)
    {n : ℕ} (hn : 0 < n) (targets : Fin n → Icc (-1 : ℝ) 1) :
    perBlockEffectiveInfoBits (K ^ 2) (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) (isingTargetMixtureMeasure K b hn targets) ∈
      Icc 0 (Real.logb 2 3) :=
  ⟨perBlockEffectiveInfoBits_nonneg _ _ _ _ _,
    perBlockEffectiveInfoBits_isingMetropolis_le K b J T θ dt _⟩

/-- Pooled $3 \times 3$ per-block joint transition law on `Fin 3 × Fin 3` averaging single-block
marginals of `macroJointLaw` uniformly over all $K^2$ torus blocks (`counts / sum(counts)` in
Appendix B.1). -/
def isingPooledBlockJointLaw (K b : ℕ) [NeZero K] [NeZero b] (J T θ : ℝ) (dt : ℕ)
    (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool)) : Measure (Fin 3 × Fin 3) :=
  ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ u : ZMod K × ZMod K,
      (macroJointLaw (isingMetropolisKernel (K * b) J T) dt
        (isingLatticeCoarseGrainFin3 K b θ) μ_do).map
        (Prod.map (Function.eval u) (Function.eval u))

/-- Definitional unfolding of `isingPooledBlockJointLaw`. -/
theorem isingPooledBlockJointLaw_def (K b : ℕ) [NeZero K] [NeZero b] (J T θ : ℝ) (dt : ℕ)
    (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool)) :
    isingPooledBlockJointLaw K b J T θ dt μ_do =
      ((K ^ 2 : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ u : ZMod K × ZMod K,
          (macroJointLaw (isingMetropolisKernel (K * b) J T) dt
            (isingLatticeCoarseGrainFin3 K b θ) μ_do).map
            (Prod.map (Function.eval u) (Function.eval u)) := by rfl

/-- For any intervention probability measure `μ_do`, `isingPooledBlockJointLaw` is a probability
measure on `Fin 3 × Fin 3`. -/
theorem isProbabilityMeasure_isingPooledBlockJointLaw (K b : ℕ) [NeZero K] [NeZero b]
    (J T θ : ℝ) (dt : ℕ) (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool))
    [IsProbabilityMeasure μ_do] :
    IsProbabilityMeasure (isingPooledBlockJointLaw K b J T θ dt μ_do) := by
  let _ : IsProbabilityMeasure (macroJointLaw (isingMetropolisKernel (K * b) J T) dt
      (isingLatticeCoarseGrainFin3 K b θ) μ_do) :=
    isProbabilityMeasure_macroJointLaw _ dt Measurable.of_discrete μ_do
  have hK2 : 0 < K ^ 2 := pow_pos (NeZero.pos K) 2
  refine ⟨?_⟩
  rw [isingPooledBlockJointLaw_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ u : ZMod K × ZMod K,
      ((macroJointLaw (isingMetropolisKernel (K * b) J T) dt
          (isingLatticeCoarseGrainFin3 K b θ) μ_do).map
        (Prod.map (Function.eval u) (Function.eval u))) Set.univ = 1 := fun u ↦ by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ← sq, nsmul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hK2.ne') (ENNReal.natCast_ne_top (K ^ 2))

/-- Mutual information (in bits) of `isingPooledBlockJointLaw K b J T θ dt μ_do` lies in
$[0, \log_2 3]$. -/
theorem mutualInfoBits_isingPooledBlockJointLaw_mem_Icc (K b : ℕ) [NeZero K] [NeZero b]
    (J T θ : ℝ) (dt : ℕ) (μ_do : Measure (ZMod (K * b) × ZMod (K * b) → Bool))
    [IsProbabilityMeasure μ_do] :
    0 ≤ (mutualInfo (isingPooledBlockJointLaw K b J T θ dt μ_do)).toReal / Real.log 2 ∧
      (mutualInfo (isingPooledBlockJointLaw K b J T θ dt μ_do)).toReal / Real.log 2 ≤
        Real.logb 2 3 := by
  let ρ : Measure (Fin 3 × Fin 3) := isingPooledBlockJointLaw K b J T θ dt μ_do
  let _ : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_isingPooledBlockJointLaw K b J T θ dt μ_do
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨div_nonneg ENNReal.toReal_nonneg hlog2, ?_⟩
  rw [Real.logb]
  refine div_le_div_of_nonneg_right ?_ hlog2
  have hmi : (mutualInfo ρ).toReal = shannonEntropyReal ρ.fst - condEntropyReal ρ := by
    rw [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_snd_add_condEntropyReal ρ]; ring
  have hle_fst : (mutualInfo ρ).toReal ≤ shannonEntropyReal ρ.fst := by
    rw [hmi]; linarith [condEntropyReal_nonneg ρ]
  exact hle_fst.trans (by simpa [Fintype.card_fin] using shannonEntropyReal_le_log_card ρ.fst)

/-- Appendix B.1 / C temperatures vs. Onsager's critical temperature: $2.0 < 2.2 < T_c(1) < 2.5$. -/
theorem ising2DCriticalTemp_appendixC_bounds :
    (2.0 : ℝ) < 2.2 ∧ (2.2 : ℝ) < ising2DCriticalTemp 1 ∧ ising2DCriticalTemp 1 < (2.5 : ℝ) := by
  rcases ising2DCriticalTemp_unit_bounds with ⟨hlo, hhi⟩
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- Concrete Appendix B.1 2D Ising validation witness at $L = 64$ ($K = 4$, $b = 16$,
$\Delta t = 64^2$, $J = 1$, $T = 2.2$, $\theta = 0.33$) with targets $m \in \{-0.8, 0, +0.8\}$. -/
theorem appendixB1_ising_system_witness :
    let targets : Fin 3 → Icc (-1 : ℝ) 1 :=
      ![⟨(-0.8 : ℝ), by norm_num⟩, ⟨(0 : ℝ), by norm_num⟩, ⟨(0.8 : ℝ), by norm_num⟩]
    let μ_do := isingTargetMixtureMeasure 4 16 (by norm_num : 0 < 3) targets
    4 * 16 = 64 ∧
      perBlockEffectiveInfoBits (4 ^ 2) (isingMetropolisKernel (4 * 16) 1 (2.2 : ℝ)) (64 ^ 2)
          (isingLatticeCoarseGrainFin3 4 16 (0.33 : ℝ)) μ_do ∈ Icc 0 (Real.logb 2 3) ∧
        0 ≤ (mutualInfo (isingPooledBlockJointLaw 4 16 1 (2.2 : ℝ) (0.33 : ℝ) (64 ^ 2)
          μ_do)).toReal / Real.log 2 ∧
          (mutualInfo (isingPooledBlockJointLaw 4 16 1 (2.2 : ℝ) (0.33 : ℝ) (64 ^ 2)
            μ_do)).toReal / Real.log 2 ≤ Real.logb 2 3 := by
  intro targets μ_do
  exact ⟨by norm_num,
    perBlockEffectiveInfoBits_isingTargetMixtureMeasure_mem_Icc 4 16 1 2.2 0.33 (64 ^ 2)
      (by norm_num : 0 < 3) targets,
    mutualInfoBits_isingPooledBlockJointLaw_mem_Icc 4 16 1 2.2 0.33 (64 ^ 2) μ_do⟩

end AppendixB1IsingBridge

end Papers.arxiv_2508_12016
