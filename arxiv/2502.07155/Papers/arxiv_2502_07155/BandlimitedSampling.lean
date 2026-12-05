module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts,
   "Nonequispaced fast Fourier transforms for bandlimited functions", arXiv:2502.07155,
   https://arxiv.org/abs/2502.07155. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Papers.arxiv_2502_07155.ClassicalNFFT
public import Papers.arxiv_2502_07155.WindowFunctions

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Paley–Wiener Bandlimited Spaces and Regularized Shannon Sampling

This module formalizes the Paley–Wiener space $\mathcal{B}_{M/2}(\mathbb{R}^d)$, its
$L_2(\mathbb{R}^d) \cap C_0(\mathbb{R}^d) \cap C^\infty(\mathbb{R}^d)$ regularity embedding,
inverse Fourier representations, the multivariate Whittaker–Kotelnikov–Shannon sampling theorem
with uniform convergence, and the spatially regularized Shannon sampling formula $R_{\varphi,m} f$
from Sections 1 and 3 of Kircheis and Potts (`arXiv:2502.07155`).

## Main declarations

* `Papers.arxiv_2502_07155.IsBandlimited`,
  `Papers.arxiv_2502_07155.bandlimitedSubmodule`,
  `Papers.arxiv_2502_07155.exists_ne_zero_isBandlimited_integrable`: Paley–Wiener space
  $\mathcal{B}_{M/2}(\mathbb{R}^d)$ and non-vacuity.
* `Papers.arxiv_2502_07155.IsBandlimited.tendsto_cocompact`,
  `Papers.arxiv_2502_07155.IsBandlimited.contDiff`,
  `Papers.arxiv_2502_07155.IsBandlimited.eq_integral_closedCube`,
  `Papers.arxiv_2502_07155.IsBandlimited.eq_integral_halfOpenCube`,
  `Papers.arxiv_2502_07155.IsBandlimited.eq_integral_fourier_halfOpenCube`,
  `Papers.arxiv_2502_07155.IsBandlimited.fourier_intVec_eq_zero_of_notMem_freqIndexSet`:
  $C_0(\mathbb{R}^d) \cap C^\infty(\mathbb{R}^d)$ regularity and Fourier integral representations.
* `Papers.arxiv_2502_07155.hasSum_norm_sq_samples`,
  `Papers.arxiv_2502_07155.hasSum_mvSinc_sq`,
  `Papers.arxiv_2502_07155.summable_norm_shannonSampling`,
  `Papers.arxiv_2502_07155.hasSum_shannonSampling`,
  `Papers.arxiv_2502_07155.shannonSampling_tsum_eq`,
  `Papers.arxiv_2502_07155.tendstoUniformly_shannonSampling`: Parseval identities and the
  multivariate Whittaker–Kotelnikov–Shannon sampling theorem with uniform convergence.
* `Papers.arxiv_2502_07155.regShannonApprox`,
  `Papers.arxiv_2502_07155.regShannonApprox_eq_sum_nonperiodicIndexSet`,
  `Papers.arxiv_2502_07155.regShannonApprox_gridPoint`,
  `Papers.arxiv_2502_07155.regShannonApprox_eq_sum_freqIndexSet_of_mem_closedCube`,
  `Papers.arxiv_2502_07155.regShannonApprox_eq_sum_freqIndexSet_of_mem_halfOpenCube`:
  spatially regularized Shannon sampling formula $R_{\varphi,m} f$, localized finite reduction,
  grid interpolation, and truncated-domain sum representations.

## Source correspondence

* Section 1 (`doc.tex` lines 240--251): `IsBandlimited.eq_integral_halfOpenCube`,
  `IsBandlimited.eq_integral_fourier_halfOpenCube`.
* Section 3 (`\label{sec:shannon}`, `doc.tex` lines 425--486, 552--571): `IsBandlimited`,
  `bandlimitedSubmodule`, `IsBandlimited.tendsto_cocompact`, `IsBandlimited.contDiff`,
  `IsBandlimited.eq_integral_closedCube`, `hasSum_norm_sq_samples`, `hasSum_mvSinc_sq`,
  `summable_norm_shannonSampling`, `hasSum_shannonSampling`, `shannonSampling_tsum_eq`,
  `tendstoUniformly_shannonSampling`, `regShannonApprox`,
  `regShannonApprox_eq_sum_nonperiodicIndexSet`, `regShannonApprox_gridPoint`.
* Section 4 (`\label{sec:fast_algorithm_FT}`, `doc.tex` lines 703, 730--766):
  `IsBandlimited.continuous_fourier`, `IsBandlimited.tendsto_fourier_cocompact`,
  `IsBandlimited.fourier_eq_zero_of_notMem_closedCube`,
  `IsBandlimited.fourier_intVec_eq_zero_of_notMem_freqIndexSet`,
  `regShannonApprox_eq_sum_freqIndexSet_of_mem_halfOpenCube`,
  `regShannonApprox_eq_sum_freqIndexSet_of_mem_closedCube`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2502_07155

/-! ### 1. Paley–Wiener Space, Regularity Embedding, and Fourier Inversion -/

/-- A function $f : \mathbb{R}^d \to \mathbb{C}$ belongs to $\mathcal{B}_{M/2}(\mathbb{R}^d)$ if
$f$ is continuous, belongs to $L_2(\mathbb{R}^d)$, and its $L_2$ Fourier transform vanishes almost
everywhere outside $[-M/2, M/2]^d$. -/
def IsBandlimited (d M : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  Continuous f ∧ ∃ hf : MeasureTheory.MemLp f 2 MeasureTheory.volume,
    MeasureTheory.Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) (hf.toLp f)

theorem isBandlimited_def (d M : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsBandlimited d M f = (Continuous f ∧ ∃ hf : MeasureTheory.MemLp f 2 MeasureTheory.volume,
      MeasureTheory.Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) (hf.toLp f)) := by rfl

theorem isBandlimited_iff {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    IsBandlimited d M f ↔ Continuous f ∧ ∃ hf : MeasureTheory.MemLp f 2 MeasureTheory.volume,
      MeasureTheory.Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) (hf.toLp f) := Iff.rfl

theorem IsBandlimited.continuous {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : Continuous f := hf.1

theorem IsBandlimited.memLp {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : MemLp f 2 volume := hf.2.choose

theorem IsBandlimited.isPaleyWienerOn {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) :
    Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) (hf.memLp.toLp f) := hf.2.choose_spec

theorem isBandlimited_iff_of_memLp {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : MemLp f 2 volume) : IsBandlimited d M f ↔
      Continuous f ∧ Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) (hf.toLp f) :=
  ⟨fun h ↦ ⟨h.continuous, (Lp.ext (hf.coeFn_toLp.trans h.memLp.coeFn_toLp.symm)) ▸
    h.isPaleyWienerOn⟩, fun ⟨hc, hpw⟩ ↦ ⟨hc, hf, hpw⟩⟩

/-- Measurability of the closed coordinate cube `[-r, r]^d`. -/
theorem measurableSet_closedCube (d : ℕ) (r : ℝ) : MeasurableSet (closedCube d r) :=
  (isCompact_closedCube d r).isClosed.measurableSet

private lemma closedCube_mono {d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    closedCube d r₁ ⊆ closedCube d r₂ := fun _ hx ↦ mem_closedCube_iff.mpr fun i ↦
  ⟨by linarith [(mem_closedCube_iff.mp hx i).1], by linarith [(mem_closedCube_iff.mp hx i).2]⟩

@[simp]
theorem isBandlimited_zero (d M : ℕ) : IsBandlimited d M (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
  ⟨continuous_zero, MemLp.zero, by rw [MemLp.toLp_zero]; exact Lp.isPaleyWienerOn_zero _⟩

theorem IsBandlimited.add {d M : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hg : IsBandlimited d M g) : IsBandlimited d M (f + g) :=
  (isBandlimited_iff_of_memLp (hf.memLp.add hg.memLp)).mpr ⟨hf.continuous.add hg.continuous, by
    rw [MemLp.toLp_add hf.memLp hg.memLp]; exact hf.isPaleyWienerOn.add hg.isPaleyWienerOn⟩

theorem IsBandlimited.smul {d M : ℕ} (c : ℂ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : IsBandlimited d M (c • f) :=
  (isBandlimited_iff_of_memLp (hf.memLp.const_smul c)).mpr ⟨continuous_const.smul hf.continuous, by
    rw [MemLp.toLp_const_smul]; exact hf.isPaleyWienerOn.smul c⟩

theorem IsBandlimited.neg {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : IsBandlimited d M (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1 : ℂ)

theorem IsBandlimited.sub {d M : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hg : IsBandlimited d M g) : IsBandlimited d M (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem IsBandlimited.mono {d M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M₁ f) : IsBandlimited d M₂ f :=
  ⟨hf.continuous, hf.memLp, hf.isPaleyWienerOn.mono
    (closedCube_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hM) zero_le_two))⟩

/-- The Paley–Wiener space $\mathcal{B}_{M/2}(\mathbb{R}^d)$ as a complex submodule. -/
def bandlimitedSubmodule (d M : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin d) → ℂ) where
  carrier := {f | IsBandlimited d M f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isBandlimited_zero d M
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_bandlimitedSubmodule_iff {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ} :
    f ∈ bandlimitedSubmodule d M ↔ IsBandlimited d M f := Iff.rfl

theorem bandlimitedSubmodule_mono {d M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    bandlimitedSubmodule d M₁ ≤ bandlimitedSubmodule d M₂ := fun _ hf ↦ hf.mono hM

/-- For $g \in L_2(\mathbb{R}^d)$ Paley–Wiener on $[-M/2, M/2]^d$, $\mathcal{F} g \in
L_1(\mathbb{R}^d)$. -/
theorem integrable_fourier_of_isPaleyWienerOn_closedCube {d M : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) g) :
    Integrable (⇑(𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) volume := by
  let K := closedCube d ((M : ℝ) / 2)
  let Fg : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 g
  have : Fact (volume K < ⊤) := ⟨(isCompact_closedCube d ((M : ℝ) / 2)).measure_lt_top⟩
  refine ((integrable_indicator_iff (measurableSet_closedCube d ((M : ℝ) / 2))).mpr
    (((Lp.memLp Fg).restrict K).integrable one_le_two)).congr ?_
  filter_upwards [Lp.isPaleyWienerOn_iff.mp hg] with v hv
  by_cases hmem : v ∈ K
  · exact Set.indicator_of_mem hmem (⇑Fg)
  · rw [Set.indicator_of_notMem hmem, hv hmem]

/-- Every $L_2$ Paley–Wiener element $g$ agrees almost everywhere with
$\mathcal{F}^{-1}(\mathcal{F} g)$. -/
theorem ae_eq_fourierInv_fourier_of_isPaleyWienerOn_closedCube {d M : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) g) :
    (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x ↦ 𝓕⁻ (⇑(𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x := by
  let Fg : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 g
  have hint := integrable_fourier_of_isPaleyWienerOn_closedCube hg
  have hdist : 𝓕 (g : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
      ((hint.toL1 ⇑Fg : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]; ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hint.coeFn_toL1.symm.mono fun v hv ↦ by dsimp only; rw [hv])
  have hinv_eq : ∀ x : EuclideanSpace ℝ (Fin d), 𝓕⁻ (⇑(hint.toL1 ⇑Fg)) x = 𝓕⁻ (⇑Fg) x := fun x ↦ by
    rw [Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hint.coeFn_toL1.mono fun v hv ↦ by dsimp only; rw [hv])
  exact (Lp.ae_eq_fourierInv_of_fourier_eq hdist).mono fun x hx ↦ hx.trans (hinv_eq x)

/-- $\mathcal{F}^{-1}(\mathcal{F} g)$ belongs to $\mathcal{B}_{M/2}(\mathbb{R}^d)$ for every
$L_2$ Paley–Wiener class $g$ on $[-M/2, M/2]^d$. -/
theorem isBandlimited_fourierInv_fourier {d M : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) g) :
    IsBandlimited d M
      (fun x ↦ 𝓕⁻ (⇑(𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x) := by
  let fn : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ 𝓕⁻ (⇑(𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x
  have hae := ae_eq_fourierInv_fourier_of_isPaleyWienerOn_closedCube hg
  have hmem : MemLp fn 2 volume := (Lp.memLp g).ae_eq hae
  refine (isBandlimited_iff_of_memLp hmem).mpr
    ⟨(integrable_fourier_of_isPaleyWienerOn_closedCube hg).continuous_fourierInv, ?_⟩
  rw [show hmem.toLp fn = g from Lp.ext (hmem.coeFn_toLp.trans hae.symm)]; exact hg

/-- Unique continuous representative of every $L_2$ Paley–Wiener class. -/
theorem ae_eq_iff_eq_fourierInv_fourier {d M : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : Lp.IsPaleyWienerOn (closedCube d ((M : ℝ) / 2)) g)
    {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh : IsBandlimited d M h) :
    ((h : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] g) ↔
      h = fun x ↦ 𝓕⁻ (⇑(𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x :=
  ⟨fun hhg ↦ (hh.continuous.ae_eq_iff_eq volume
    (isBandlimited_fourierInv_fourier hg).continuous).mp
    (hhg.trans (ae_eq_fourierInv_fourier_of_isPaleyWienerOn_closedCube hg)),
    fun heq ↦ heq ▸ (ae_eq_fourierInv_fourier_of_isPaleyWienerOn_closedCube hg).symm⟩

theorem IsBandlimited.eq_fourierInv_fourier {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : f = fun x ↦
      𝓕⁻ (⇑(𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x :=
  (ae_eq_iff_eq_fourierInv_fourier hf.isPaleyWienerOn hf).mp hf.memLp.coeFn_toLp.symm

theorem IsBandlimited.apply_eq_fourierInv_fourier {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (x : EuclideanSpace ℝ (Fin d)) : f x =
      𝓕⁻ (⇑(𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x :=
  congr_fun hf.eq_fourierInv_fourier x

/-- Non-vacuity of $\mathcal{B}_{M/2}(\mathbb{R}^d) \cap L_1(\mathbb{R}^d)$ for $M > 0$. -/
theorem exists_ne_zero_isBandlimited_integrable (d : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℂ,
      IsBandlimited d M f ∧ Integrable f volume ∧ 𝓕 f 0 = 1 ∧ f ≠ 0 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | ∀ i : Fin d, v i ∈ Set.Ioo (-(M : ℝ) / 2) ((M : ℝ) / 2)}
  have hM2 : (0 : ℝ) < (M : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hM)
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin d, (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ⁻¹'
        Set.Ioo (-(M : ℝ) / 2) ((M : ℝ) / 2) from by ext v; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  obtain ⟨φ, _, hφ0, _, hsupp⟩ := MeasureTheory.exists_schwartz_fourier_one_on_compact
    isCompact_singleton hU_open (singleton_subset_iff.mpr fun i ↦
      ⟨by rw [PiLp.zero_apply, neg_div]; exact neg_lt_zero.mpr hM2,
       by rw [PiLp.zero_apply]; exact hM2⟩)
  have hpw1 := IsPaleyWienerOne.of_tsupport_fourier_subset (φ.integrable (μ := volume))
    (hsupp.trans fun v hv ↦ mem_closedCube_iff.mpr fun i ↦
      ⟨by simpa [neg_div] using (hv i).1.le, (hv i).2.le⟩)
  have hmem : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := φ.memLp 2 (μ := volume)
  have hF0 : 𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) 0 = 1 := hφ0 0 (mem_singleton 0)
  refine ⟨(φ : EuclideanSpace ℝ (Fin d) → ℂ),
    (isBandlimited_iff_of_memLp hmem).mpr ⟨φ.continuous, hpw1.isPaleyWienerOn_toLp hmem⟩,
    φ.integrable (μ := volume), hF0, fun hzero ↦ ?_⟩
  rw [hzero] at hF0; simp [Real.fourier_eq] at hF0

/-- Every $f \in \mathcal{B}_{M/2}(\mathbb{R}^d)$ vanishes at infinity
($f \in C_0(\mathbb{R}^d)$). -/
theorem IsBandlimited.tendsto_cocompact {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  set h : EuclideanSpace ℝ (Fin d) → ℂ :=
    ⇑(𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
  rw [show f = fun x ↦ 𝓕 h (-x) from funext fun x ↦ by
    rw [hf.apply_eq_fourierInv_fourier x, Real.fourierInv_eq_fourier_neg]]
  exact (tendsto_integral_exp_inner_smul_cocompact h).comp
    (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).toCocompactMap.cocompact_tendsto'

private lemma norm_le_of_mem_closedCube {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ closedCube d r) : ‖v‖ ≤ Real.sqrt (d : ℝ) * r := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖v i‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := calc
    ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _ : Fin d, r ^ 2 := by
      gcongr with i; rw [Real.norm_eq_abs]; exact abs_le.mpr (mem_closedCube_iff.mp hv i)
    _ = (d : ℝ) * r ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2) ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (d : ℝ) * r := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

/-- Every $f \in \mathcal{B}_{M/2}(\mathbb{R}^d)$ is $C^\infty(\mathbb{R}^d)$. -/
theorem IsBandlimited.contDiff {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) : ContDiff ℝ (⊤ : ℕ∞) f := by
  set h : EuclideanSpace ℝ (Fin d) → ℂ :=
    ⇑(𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hh_int := integrable_fourier_of_isPaleyWienerOn_closedCube hf.isPaleyWienerOn
  have hpow_int : ∀ (n : ℕ), (n : ℕ∞) ≤ ⊤ →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ n * ‖h v‖) volume := fun n _ ↦ by
    refine (hh_int.norm.const_mul ((Real.sqrt (d : ℝ) * ((M : ℝ) / 2)) ^ n)).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hh_int.norm.aestronglyMeasurable) ?_
    filter_upwards [Lp.isPaleyWienerOn_iff.mp hf.isPaleyWienerOn] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) n) (norm_nonneg (h v)))]
    by_cases hmem : v ∈ closedCube d ((M : ℝ) / 2)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg v) (norm_le_of_mem_closedCube (by positivity) hmem) n)
        (norm_nonneg (h v))
    · simp [h, hv hmem]
  rw [show f = (𝓕 h) ∘ Neg.neg from funext fun x ↦ by
    rw [Function.comp_apply, hf.apply_eq_fourierInv_fourier x, Real.fourierInv_eq_fourier_neg]]
  exact (Real.contDiff_fourier hpow_int).comp contDiff_neg

private lemma fourierInv_apply_eq_integral_exp {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    𝓕⁻ g x = ∫ v : EuclideanSpace ℝ (Fin d),
      g v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) := by
  rw [Real.fourierInv_eq]; refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only; rw [Circle.smul_def, smul_eq_mul, mul_comm, Real.fourierChar_apply]
  congr 2; push_cast; ring

theorem IsBandlimited.eq_integral_closedCube {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (x : EuclideanSpace ℝ (Fin d)) :
    f x = ∫ v in closedCube d ((M : ℝ) / 2),
      (𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) v *
        Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) := by
  rw [hf.apply_eq_fourierInv_fourier x, fourierInv_apply_eq_integral_exp,
    ← integral_indicator (measurableSet_closedCube d ((M : ℝ) / 2))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.isPaleyWienerOn_iff.mp hf.isPaleyWienerOn] with v hv
  by_cases hmem : v ∈ closedCube d ((M : ℝ) / 2)
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem, hv hmem, zero_mul]

theorem IsBandlimited.eq_integral_halfOpenCube {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (x : EuclideanSpace ℝ (Fin d)) :
    f x = ∫ v in halfOpenCube d ((M : ℝ) / 2),
      (𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) v *
        Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) :=
  (hf.eq_integral_closedCube x).trans
    (setIntegral_congr_set (halfOpenCube_ae_eq_closedCube d ((M : ℝ) / 2))).symm

theorem IsBandlimited.coeFn_fourier_toLp_ae_eq {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) :
    ⇑(𝓕 (hf.memLp.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =ᵐ[volume] 𝓕 f :=
  hf₁.coeFn_fourier_toLp hf.memLp

theorem IsBandlimited.isPaleyWienerOne {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) :
    IsPaleyWienerOne (closedCube d ((M : ℝ) / 2)) f := by
  rw [isPaleyWienerOne_iff]; refine ⟨hf₁, ?_⟩
  filter_upwards [hf.coeFn_fourier_toLp_ae_eq hf₁,
    Lp.isPaleyWienerOn_iff.mp hf.isPaleyWienerOn] with v h1 h2 hnot
  exact h1.symm.trans (h2 hnot)

theorem IsBandlimited.continuous_fourier {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (_ : IsBandlimited d M f) (hf₁ : Integrable f volume) : Continuous (𝓕 f) :=
  hf₁.continuous_fourier

theorem IsBandlimited.tendsto_fourier_cocompact {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (_ : IsBandlimited d M f) (_ : Integrable f volume) :
    Tendsto (𝓕 f) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
  tendsto_integral_exp_inner_smul_cocompact f

theorem IsBandlimited.tsupport_fourier_subset_closedCube {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) :
    tsupport (𝓕 f) ⊆ closedCube d ((M : ℝ) / 2) :=
  (hf.isPaleyWienerOne hf₁).tsupport_fourier_subset_closure.trans
    (by rw [(isCompact_closedCube d ((M : ℝ) / 2)).isClosed.closure_eq])

theorem IsBandlimited.fourier_eq_zero_of_notMem_closedCube {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsBandlimited d M f) (hf₁ : Integrable f volume)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∉ closedCube d ((M : ℝ) / 2)) : 𝓕 f v = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hv (hf.tsupport_fourier_subset_closedCube hf₁ hm)

theorem IsBandlimited.fourier_eq_zero_of_notMem_interior_closedCube {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsBandlimited d M f) (hf₁ : Integrable f volume)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∉ interior (closedCube d ((M : ℝ) / 2))) : 𝓕 f v = 0 :=
  ((isPaleyWienerOne_iff_forall_notMem_interior_of_convex (convex_closedCube d ((M : ℝ) / 2))).mp
    (hf.isPaleyWienerOne hf₁)).2 v hv

theorem IsBandlimited.integrable_fourier {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) : Integrable (𝓕 f) volume :=
  (integrable_fourier_of_isPaleyWienerOn_closedCube hf.isPaleyWienerOn).congr
    (hf.coeFn_fourier_toLp_ae_eq hf₁)

theorem IsBandlimited.eq_integral_fourier_closedCube {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) (x : EuclideanSpace ℝ (Fin d)) :
    f x = ∫ v in closedCube d ((M : ℝ) / 2),
      𝓕 f v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) :=
  (hf.eq_integral_closedCube x).trans <| integral_congr_ae
    ((ae_restrict_of_ae (hf.coeFn_fourier_toLp_ae_eq hf₁)).mono fun _ hv ↦ by dsimp only; rw [hv])

theorem IsBandlimited.eq_integral_fourier_halfOpenCube {d M : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hf₁ : Integrable f volume) (x : EuclideanSpace ℝ (Fin d)) :
    f x = ∫ v in halfOpenCube d ((M : ℝ) / 2),
      𝓕 f v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) :=
  (hf.eq_integral_fourier_closedCube hf₁ x).trans
    (setIntegral_congr_set (halfOpenCube_ae_eq_closedCube d ((M : ℝ) / 2))).symm

/-- For $f \in \mathcal{B}_{M/2}(\mathbb{R}^d) \cap L_1(\mathbb{R}^d)$, $\hat{f}(\boldsymbol{k}) =
0$ at every $\boldsymbol{k} \in \mathbb{Z}^d \setminus \mathcal{I}_{\boldsymbol{M}}$. -/
theorem IsBandlimited.fourier_intVec_eq_zero_of_notMem_freqIndexSet {d M : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : IsBandlimited d M f) (hf₁ : Integrable f volume)
    {k : Fin d → ℤ} (hk : k ∉ freqIndexSet d M) : 𝓕 f (intVec k) = 0 := by
  refine hf.fourier_eq_zero_of_notMem_interior_closedCube hf₁ fun hint ↦ hk ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  rw [mem_freqIndexSet_iff]; intro i
  have hlo : -(M : ℝ) / 2 ≤ (k i : ℝ) := by
    simpa [neg_div] using (mem_closedCube_iff.mp (interior_subset hint) i).1
  let e : EuclideanSpace ℝ (Fin d) := PiLp.single 2 i (r / 2)
  have he_cube := mem_closedCube_iff.mp (hr_sub (by
    rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single,
      Real.norm_of_nonneg (half_pos hr_pos).le]
    exact half_lt_self hr_pos : intVec k + e ∈ Metric.ball (intVec k) r)) i
  simp only [PiLp.add_apply, intVec_apply, e, PiLp.single_apply, ite_true] at he_cube
  exact ⟨hlo, by linarith [half_pos hr_pos, he_cube.2]⟩

/-! ### 2. Whittaker–Kotelnikov–Shannon Sampling Theorem -/

private def lpCastMeasure {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private lemma mFourierCoeff_lpCastMeasure {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (u : Lp ℂ 2 μ₁) (n : d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h u) n = UnitAddTorus.mFourierCoeff u n := by
  subst h; rfl

private lemma integral_conj_mul_lpCastMeasure {d : Type*}
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (u v : Lp ℂ 2 μ₁) :
    (∫ t, conj ((lpCastMeasure h u) t) * (lpCastMeasure h v) t ∂μ₂) =
      ∫ t, conj (u t) * v t ∂μ₁ := by subst h; rfl

private lemma hasSum_prod_mFourierCoeff_vol {d : Type*} [Fintype d]
    (u v : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n ↦ conj (UnitAddTorus.mFourierCoeff u n) * UnitAddTorus.mFourierCoeff v n)
      (∫ t, conj (u t) * v t) := by
  let hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d)
  let e := lpCastMeasure hvol
  have hL : (fun n ↦ conj (UnitAddTorus.mFourierCoeff (e u) n) *
      UnitAddTorus.mFourierCoeff (e v) n) =
      fun n ↦ conj (UnitAddTorus.mFourierCoeff u n) * UnitAddTorus.mFourierCoeff v n :=
    funext fun n ↦ by rw [mFourierCoeff_lpCastMeasure, mFourierCoeff_lpCastMeasure]
  exact hL ▸ (integral_conj_mul_lpCastMeasure hvol u v) ▸
    UnitAddTorus.hasSum_prod_mFourierCoeff (e u) (e v)

/-- Parseval identity for multivariate Fourier coefficients on `UnitAddTorus d` with respect to
`volume`. -/
theorem hasSum_sq_mFourierCoeff_vol {d : Type*} [Fintype d]
    (u : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    HasSum (fun n ↦ ‖UnitAddTorus.mFourierCoeff u n‖ ^ 2) (∫ t, ‖u t‖ ^ 2) := by
  have h := RCLike.hasSum_re ℂ (hasSum_prod_mFourierCoeff_vol u u)
  have hre : ∀ z : ℂ, RCLike.re (conj z * z) = ‖z‖ ^ 2 := fun z ↦ by
    rw [RCLike.re_to_complex, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hint : Integrable (fun t : UnitAddTorus d ↦ conj (u t) * u t) volume :=
    (L2.integrable_inner u u).congr (.of_forall fun t ↦ RCLike.inner_apply' (𝕜 := ℂ) (u t) (u t))
  rw [show (fun n ↦ RCLike.re (conj (UnitAddTorus.mFourierCoeff u n) *
      UnitAddTorus.mFourierCoeff u n)) = fun n ↦ ‖UnitAddTorus.mFourierCoeff u n‖ ^ 2 from
      funext fun n ↦ hre _,
    show RCLike.re (∫ t, conj (u t) * u t) = ∫ t, ‖u t‖ ^ 2 from by
      rw [← integral_re hint]; exact integral_congr_ae (.of_forall fun t ↦ hre (u t))] at h
  exact h

private def iocCube (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioc (-r) r}

private lemma measurableSet_iocCube (d : ℕ) (r : ℝ) : MeasurableSet (iocCube d r) := by
  rw [show iocCube d r = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-r) r) from by
    ext w; simp [iocCube]]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
    (PiLp.continuous_ofLp 2 _).measurable

private lemma iocCube_ae_eq_closedCube (d : ℕ) (r : ℝ) :
    (iocCube d r : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] closedCube d r := by
  rw [ae_eq_set]
  refine ⟨by rw [show iocCube d r \ closedCube d r = ∅ from sdiff_eq_empty.mpr fun _ hx ↦
    mem_closedCube_iff.mpr fun i ↦ Set.Ioc_subset_Icc_self (hx i), measure_empty], ?_⟩
  refine measure_mono_null (fun x ⟨hxc, hxo⟩ ↦ ⟨⟨fun i ↦ (mem_closedCube_iff.mp hxc i).1,
    fun i ↦ (mem_closedCube_iff.mp hxc i).2⟩, fun h ↦ hxo fun i ↦ h i (Set.mem_univ i)⟩ :
    closedCube d r \ iocCube d r ⊆ WithLp.ofLp ⁻¹' (Set.Icc (fun _ : Fin d ↦ -r) (fun _ : Fin d ↦ r)
      \ (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-r) r))) ?_
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (measurableSet_Icc.diff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)).nullMeasurableSet]
  exact (ae_eq_set.mp Measure.univ_pi_Ioc_ae_eq_Icc).2

private lemma smul_iocCube_half {d : ℕ} {R : ℝ} (hR : 0 < R) :
    R • iocCube d (1 / 2 : ℝ) = iocCube d (R / 2) := by
  ext v; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']; refine forall_congr' fun i ↦ ?_
  simp only [Set.mem_Ioc, PiLp.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hm1 := mul_lt_mul_of_pos_left h1 hR; have hm2 := mul_le_mul_of_nonneg_left h2 hR.le
    rw [mul_inv_cancel_left₀ hR.ne'] at hm1 hm2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have hm1 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hR)
    have hm2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hR.le)
    exact ⟨by linarith [show R⁻¹ * (-(R / 2)) = -(1 / 2) by field_simp],
      by linarith [show R⁻¹ * (R / 2) = 1 / 2 by field_simp]⟩

/-- Scaled fundamental-domain map from `UnitAddTorus (Fin d)` onto `[-L/2, L/2)^d`. -/
def torusScaleMap {d : ℕ} (L : ℕ) (t : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (L : ℝ) • WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ -(1 / 2 : ℝ)) t).1

private lemma measurable_torusScaleMap {d : ℕ} (L : ℕ) : Measurable (torusScaleMap (d := d) L) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ -(1 / 2 : ℝ))).measurable)).const_smul
    (L : ℝ)

/-- Evaluating `torusScaleMap L` on the canonical fundamental domain `(-1/2, 1/2]^d`. -/
theorem torusScaleMap_coe_of_mem_Ioc {d : ℕ} (L : ℕ) {u : Fin d → ℝ}
    (hu : ∀ i : Fin d, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    torusScaleMap L (fun i ↦ (u i : UnitAddCircle)) = (L : ℝ) • WithLp.toLp 2 u := by
  let a : Fin d → ℝ := fun _ ↦ -(1 / 2 : ℝ)
  let y : {x : Fin d → ℝ // ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)} :=
    ⟨u, fun i ↦ ⟨(hu i).1, by dsimp [a]; linarith [(hu i).2]⟩⟩
  change (L : ℝ) • WithLp.toLp 2
    (UnitAddTorus.measurableEquivPiIoc a ((UnitAddTorus.measurableEquivPiIoc a).symm y)).1 = _
  rw [MeasurableEquiv.apply_symm_apply]

private lemma torusScaleMap_indicator_eq {d : ℕ} {α : Type*} [Zero α] (L : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → α) :
    (fun u : Fin d → ℝ ↦
      ({u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}).indicator
        (fun w ↦ Ψ ((L : ℝ) • WithLp.toLp 2 w)) u) =
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (iocCube d (1 / 2 : ℝ)).indicator (fun z ↦ Ψ ((L : ℝ) • z)) w) ∘ WithLp.toLp 2 := by
  ext u
  have hmem : u ∈ {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} ↔
      WithLp.toLp 2 u ∈ iocCube d (1 / 2 : ℝ) := forall_congr' fun i ↦ by
    simp only [Set.mem_Ioc]; constructor <;> intro h <;> exact ⟨h.1, by linarith [h.2]⟩
  by_cases hu : u ∈ {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  · rw [Set.indicator_of_mem hu, Function.comp_apply, Set.indicator_of_mem (hmem.mp hu)]
  · rw [Set.indicator_of_notMem hu, Function.comp_apply, Set.indicator_of_notMem (mt hmem.mpr hu)]

private lemma torus_integral_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (f : UnitAddTorus (Fin d) → E) (a : Fin d → ℝ) :
    (∫ x : UnitAddTorus (Fin d), f x) =
      ∫ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)},
        f (fun i ↦ x i) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact UnitAddTorus.integral_preimage f a

private lemma torus_lintegral_preimage {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ≥0∞) (a : Fin d → ℝ) :
    (∫⁻ x : UnitAddTorus (Fin d), f x) =
      ∫⁻ x : Fin d → ℝ in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (a i) (a i + 1)},
        f (fun i ↦ x i) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact UnitAddTorus.lintegral_preimage f a

/-- Change-of-variables formula relating integration over `UnitAddTorus (Fin d)` via
`torusScaleMap L` to integration over `closedCube d (L / 2)`. -/
theorem integral_torus_comp_torusScaleMap {d L : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hL : 0 < L) (Ψ : EuclideanSpace ℝ (Fin d) → E) :
    (∫ t : UnitAddTorus (Fin d), Ψ (torusScaleMap L t)) =
      ((L : ℝ) ^ d)⁻¹ • ∫ v in closedCube d ((L : ℝ) / 2), Ψ v := by
  let S := {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hce : (∫ u : Fin d → ℝ in S, Ψ (torusScaleMap L fun i ↦ ↑(u i))) =
      ∫ u : Fin d → ℝ in S, Ψ ((L : ℝ) • WithLp.toLp 2 u) :=
    setIntegral_congr_fun hS_meas fun u hu ↦ by
      rw [torusScaleMap_coe_of_mem_Ioc L fun i ↦ ⟨(hu i).1, by linarith [(hu i).2]⟩]
  rw [torus_integral_preimage (fun t ↦ Ψ (torusScaleMap L t)) (fun _ ↦ -(1 / 2 : ℝ)), hce,
    ← integral_indicator hS_meas, torusScaleMap_indicator_eq L Ψ]
  change (∫ u : Fin d → ℝ,
      (iocCube d (1 / 2 : ℝ)).indicator (fun z ↦ Ψ ((L : ℝ) • z))
        (MeasurableEquiv.toLp 2 (Fin d → ℝ) u)) = _
  rw [(PiLp.volume_preserving_toLp (Fin d)).integral_comp'
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (iocCube d (1 / 2 : ℝ)).indicator (fun z ↦ Ψ ((L : ℝ) • z)) w),
    integral_indicator (measurableSet_iocCube d (1 / 2)),
    Measure.setIntegral_comp_smul_of_pos volume Ψ (iocCube d (1 / 2 : ℝ)) hLpos,
    finrank_euclideanSpace_fin, smul_iocCube_half hLpos,
    setIntegral_congr_set (iocCube_ae_eq_closedCube d ((L : ℝ) / 2))]

/-- Lower-Lebesgue change-of-variables formula for `torusScaleMap L`. -/
theorem lintegral_torus_comp_torusScaleMap {d L : ℕ} (hL : 0 < L)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    (∫⁻ t : UnitAddTorus (Fin d), Ψ (torusScaleMap L t)) =
      ENNReal.ofReal (((L : ℝ) ^ d)⁻¹) * ∫⁻ v in closedCube d ((L : ℝ) / 2), Ψ v := by
  let S := {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smul (Units.mk0 (L : ℝ) hLpos.ne')).toMeasurableEquiv
  have hce : (∫⁻ u : Fin d → ℝ in S, Ψ (torusScaleMap L fun i ↦ ↑(u i))) =
      ∫⁻ u : Fin d → ℝ in S, Ψ ((L : ℝ) • WithLp.toLp 2 u) :=
    setLIntegral_congr_fun hS_meas fun u hu ↦ by
      rw [torusScaleMap_coe_of_mem_Ioc L fun i ↦ ⟨(hu i).1, by linarith [(hu i).2]⟩]
  rw [torus_lintegral_preimage (fun t ↦ Ψ (torusScaleMap L t)) (fun _ ↦ -(1 / 2 : ℝ)), hce,
    ← lintegral_indicator hS_meas, torusScaleMap_indicator_eq L Ψ]
  change (∫⁻ u : Fin d → ℝ,
      (iocCube d (1 / 2 : ℝ)).indicator (fun z ↦ Ψ ((L : ℝ) • z)) (WithLp.toLp 2 u)) = _
  rw [(PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding,
    lintegral_indicator (measurableSet_iocCube d (1 / 2))]
  have hcov : (∫⁻ w in iocCube d (1 / 2 : ℝ), Ψ (e w)) =
      ∫⁻ v in e.symm ⁻¹' iocCube d (1 / 2 : ℝ), Ψ v ∂Measure.map e volume := by
    rw [setLIntegral_map ((measurableSet_iocCube d (1 / 2)).preimage e.symm.measurable)
      hΨ e.measurable]
    congr 2; ext w; simp
  change (∫⁻ w in iocCube d (1 / 2 : ℝ), Ψ (e w)) = _; rw [hcov]
  change (∫⁻ v in e.symm ⁻¹' iocCube d (1 / 2 : ℝ),
    Ψ v ∂Measure.map (fun x ↦ (L : ℝ) • x) volume) = _
  rw [Measure.map_addHaar_smul volume hLpos.ne', Measure.restrict_smul, lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hLpos.le d)), smul_eq_mul,
    show e.symm ⁻¹' iocCube d (1 / 2 : ℝ) = iocCube d ((L : ℝ) / 2) from by
      rw [← smul_iocCube_half hLpos]; ext v; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hLpos.ne']; rfl,
    setLIntegral_congr (iocCube_ae_eq_closedCube d ((L : ℝ) / 2))]

/-- Pulling back an $L_2([-L/2, L/2]^d)$ function along `torusScaleMap L` yields an $L_2$ function
on `UnitAddTorus (Fin d)`. -/
theorem memLp_torus_comp_torusScaleMap {d L : ℕ} (hL : 0 < L)
    {Ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hΨ_sm : StronglyMeasurable Ψ)
    (hΨ_mem : MemLp Ψ 2 (volume.restrict (closedCube d ((L : ℝ) / 2)))) :
    MemLp (fun t : UnitAddTorus (Fin d) ↦ Ψ (torusScaleMap L t)) 2 volume := by
  have hsm : StronglyMeasurable (fun t : UnitAddTorus (Fin d) ↦ Ψ (torusScaleMap L t)) :=
    hΨ_sm.comp_measurable (measurable_torusScaleMap L)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hsm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [lintegral_torus_comp_torusScaleMap hL (fun v ↦ ‖Ψ v‖ₑ ^ (2 : ℝ))
    (hΨ_sm.measurable.eNorm.pow_const (2 : ℝ))]
  have hfin : (∫⁻ v in closedCube d ((L : ℝ) / 2), ‖Ψ v‖ₑ ^ (2 : ℝ)) < ⊤ := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (μ := volume.restrict (closedCube d ((L : ℝ) / 2)))
      two_ne_zero ENNReal.ofNat_ne_top hΨ_sm.aestronglyMeasurable.restrict
    simp only [ENNReal.toReal_ofNat, one_div] at heq
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mp
      (heq ▸ hΨ_mem.eLpNorm_lt_top)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)

private lemma mFourierCoeff_torus_comp_torusScaleMap {d L : ℕ} (hL : 0 < L)
    (Ψ : EuclideanSpace ℝ (Fin d) → ℂ) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t ↦ Ψ (torusScaleMap L t)) n =
      (((L : ℝ) ^ d : ℂ))⁻¹ * ∫ v in closedCube d ((L : ℝ) / 2),
        Ψ v * Complex.exp (-2 * Real.pi * Complex.I * (⟪v, gridPoint L n⟫_ℝ : ℂ)) := by
  let S := {u : Fin d → ℝ | ∀ i, u i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    torus_integral_preimage _ (fun _ ↦ -(1 / 2 : ℝ))]
  have hcongr : EqOn
      (fun u : Fin d → ℝ ↦ UnitAddTorus.mFourier (-n) (fun i ↦ (u i : UnitAddCircle)) •
        Ψ (torusScaleMap L (fun i ↦ (u i : UnitAddCircle))))
      (fun u : Fin d → ℝ ↦
        (fun v : EuclideanSpace ℝ (Fin d) ↦
          Ψ v * Complex.exp (-2 * Real.pi * Complex.I * (⟪v, gridPoint L n⟫_ℝ : ℂ)))
          (torusScaleMap L (fun i ↦ (u i : UnitAddCircle)))) S := fun u hu ↦ by
    dsimp only
    rw [torusScaleMap_coe_of_mem_Ioc L fun i ↦ ⟨(hu i).1, by linarith [(hu i).2]⟩,
      ← toTorus_def (WithLp.toLp 2 u), mFourier_toTorus, intVec_neg, smul_eq_mul, mul_comm]
    congr 2; rw [gridPoint_def, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (intVec n), inner_neg_left, ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
    push_cast; ring
  rw [setIntegral_congr_fun hS_meas hcongr, ← torus_integral_preimage
    (fun t ↦ (fun v : EuclideanSpace ℝ (Fin d) ↦
      Ψ v * Complex.exp (-2 * Real.pi * Complex.I * (⟪v, gridPoint L n⟫_ℝ : ℂ)))
      (torusScaleMap L t)) (fun _ ↦ -(1 / 2 : ℝ)),
    integral_torus_comp_torusScaleMap hL (fun v : EuclideanSpace ℝ (Fin d) ↦
      Ψ v * Complex.exp (-2 * Real.pi * Complex.I * (⟪v, gridPoint L n⟫_ℝ : ℂ))),
    ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow, smul_eq_mul]

private lemma integral_exp_Icc_half (α : ℝ) :
    (∫ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (u : ℂ))) =
      (Real.sinc (Real.pi * α) : ℂ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
  rcases eq_or_ne α 0 with rfl | hα
  · simp; norm_num
  · have hc : 2 * Real.pi * Complex.I * (α : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hα]
    rw [integral_exp_mul_complex hc, Complex.ofReal_neg,
      show 2 * Real.pi * Complex.I * (α : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        ((Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show 2 * Real.pi * Complex.I * (α : ℂ) * -((1 / 2 : ℝ) : ℂ) =
        (-((Real.pi * α : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hpiα : Real.pi * α ≠ 0 := mul_ne_zero Real.pi_ne_zero hα
    rw [Real.sinc_of_ne_zero hpiα, Complex.ofReal_div, Complex.ofReal_sin,
      show 2 * Real.pi * Complex.I * (α : ℂ) = 2 * Complex.I * ((Real.pi * α : ℝ) : ℂ) by
        push_cast; ring]
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hpiα]; ring

private lemma integral_closedCube_exp_sub_gridPoint {d L : ℕ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d → ℤ) :
    (((L : ℝ) ^ d : ℂ))⁻¹ * (∫ v in closedCube d ((L : ℝ) / 2),
      Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪v, gridPoint L ℓ⟫_ℝ : ℂ))) =
      (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦
    Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (⟪v, gridPoint L ℓ⟫_ℝ : ℂ))
  have hscale : ∫ w in closedCube d (1 / 2 : ℝ), Φ ((L : ℝ) • w) =
      (((L : ℝ) ^ d : ℂ))⁻¹ * (∫ v in closedCube d ((L : ℝ) / 2), Φ v) := by
    rw [← setIntegral_congr_set (iocCube_ae_eq_closedCube d (1 / 2 : ℝ)),
      Measure.setIntegral_comp_smul_of_pos volume Φ (iocCube d (1 / 2 : ℝ)) hLpos,
      finrank_euclideanSpace_fin, smul_iocCube_half hLpos,
      setIntegral_congr_set (iocCube_ae_eq_closedCube d ((L : ℝ) / 2)),
      ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow, smul_eq_mul]
  rw [← hscale, ← integral_indicator (measurableSet_closedCube d (1 / 2))]
  let g : (Fin d → ℝ) → ℂ := fun u ↦ ∏ i : Fin d, (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
    (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I *
      ((-((L : ℝ) * (x i - gridPoint L ℓ i)) : ℝ) : ℂ) * (t : ℂ))) (u i)
  have hind : (closedCube d (1 / 2 : ℝ)).indicator (fun w ↦ Φ ((L : ℝ) • w)) =
      fun w ↦ g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm w) := by
    ext w
    by_cases hw : w ∈ closedCube d (1 / 2 : ℝ)
    · rw [Set.indicator_of_mem hw]
      have hprod : g ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm w) = ∏ i : Fin d,
          Complex.exp (2 * Real.pi * Complex.I *
            ((-((L : ℝ) * (x i - gridPoint L ℓ i)) : ℝ) : ℂ) * (w i : ℂ)) :=
        Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (mem_closedCube_iff.mp hw i) _
      rw [hprod, ← Complex.exp_sum]; simp only [Φ, ← Complex.exp_add]; congr 1
      rw [show -2 * Real.pi * Complex.I * (⟪(L : ℝ) • w, x⟫_ℝ : ℂ) +
        2 * Real.pi * Complex.I * (⟪(L : ℝ) • w, gridPoint L ℓ⟫_ℝ : ℂ) =
        -2 * Real.pi * Complex.I * ((L : ℝ) : ℂ) * (⟪w, x - gridPoint L ℓ⟫_ℝ : ℂ) by
          rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]; push_cast; ring,
        PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; push_cast; ring
    · rw [Set.indicator_of_notMem hw]
      obtain ⟨i, hi⟩ := not_forall.mp (mt mem_closedCube_iff.mpr hw)
      have hi' : w i ∉ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := hi
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi' _)).symm
  rw [hind, (PiLp.volume_preserving_ofLp (Fin d)).integral_comp' g,
    MeasureTheory.integral_fintype_prod_volume_eq_prod, mvSinc_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Icc, integral_exp_Icc_half]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [show Real.pi * -((L : ℝ) * (x i - gridPoint L ℓ i)) =
    -((L : ℝ) * Real.pi * (x i - gridPoint L ℓ i)) by ring, Real.sinc_neg]

private lemma memLp_exp_neg_inner_torus {d L : ℕ} (hL : 0 < L) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun t : UnitAddTorus (Fin d) ↦
      Complex.exp (-2 * Real.pi * Complex.I * (⟪torusScaleMap L t, x⟫_ℝ : ℂ))) 2 volume := by
  let E_fn : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun v ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ))
  have hE_cont : Continuous E_fn := by fun_prop
  have : Fact (volume (closedCube d ((L : ℝ) / 2)) < ⊤) :=
    ⟨(isCompact_closedCube d ((L : ℝ) / 2)).measure_lt_top⟩
  exact memLp_torus_comp_torusScaleMap hL hE_cont.stronglyMeasurable
    ((memLp_top_of_bound hE_cont.aestronglyMeasurable 1 (.of_forall fun v ↦ by
      change ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ))‖ ≤ 1
      rw [show -2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪v, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top)

private lemma mFourierCoeff_exp_neg_inner_torus {d L : ℕ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff ((memLp_exp_neg_inner_torus hL x).toLp _) n =
      (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L (-n))) : ℂ) := by
  let E_fn : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun v ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ))
  have h1 : UnitAddTorus.mFourierCoeff ((memLp_exp_neg_inner_torus hL x).toLp _) n =
      UnitAddTorus.mFourierCoeff (fun t ↦ E_fn (torusScaleMap L t)) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae ((memLp_exp_neg_inner_torus hL x).coeFn_toLp.mono fun t ht ↦ by
      dsimp only; rw [ht])
  rw [h1, mFourierCoeff_torus_comp_torusScaleMap hL E_fn n]
  simp_rw [show ∀ v : EuclideanSpace ℝ (Fin d),
    Complex.exp (-2 * Real.pi * Complex.I * (⟪v, gridPoint L n⟫_ℝ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪v, gridPoint L (-n)⟫_ℝ : ℂ)) from
    fun v ↦ by congr 1; simp [gridPoint_def, inner_neg_right]]
  exact integral_closedCube_exp_sub_gridPoint hL x (-n)

/-- Multivariate Fourier coefficients of the rescaled Fourier transform of
$f \in \mathcal{B}_{L/2}(\mathbb{R}^d)$ on `UnitAddTorus (Fin d)`. -/
theorem mFourierCoeff_fourier_torus {d L : ℕ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hfL : IsBandlimited d L f) (n : Fin d → ℤ) :
    let Ff : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 (hfL.memLp.toLp f)
    let hT := memLp_torus_comp_torusScaleMap hL (Lp.stronglyMeasurable Ff)
      ((Lp.memLp Ff).restrict _)
    UnitAddTorus.mFourierCoeff (hT.toLp _) n = (((L : ℝ) ^ d : ℂ))⁻¹ * f (gridPoint L (-n)) := by
  intro Ff hT
  have h1 : UnitAddTorus.mFourierCoeff (hT.toLp _) n =
      UnitAddTorus.mFourierCoeff (fun t ↦ (⇑Ff) (torusScaleMap L t)) n := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hT.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  rw [h1, mFourierCoeff_torus_comp_torusScaleMap hL (⇑Ff) n,
    hfL.eq_integral_closedCube (gridPoint L (-n))]
  congr 1; refine setIntegral_congr_fun (measurableSet_closedCube d ((L : ℝ) / 2)) fun v _ ↦ ?_
  congr 2; simp [gridPoint_def, inner_neg_right]

/-- Parseval identity for multivariate $\mathrm{sinc}$ translates. -/
theorem hasSum_mvSinc_sq {d L : ℕ} (hL : 0 < L) (x : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun ℓ : Fin d → ℤ ↦ (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))) ^ 2) 1 := by
  let hTE := memLp_exp_neg_inner_torus hL x; let F_lp := hTE.toLp _
  have hparseval := hasSum_sq_mFourierCoeff_vol F_lp
  have hint1 : (∫ t : UnitAddTorus (Fin d), ‖F_lp t‖ ^ 2) = 1 := by
    have hae : (fun t : UnitAddTorus (Fin d) ↦ ‖F_lp t‖ ^ 2) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hTE.coeFn_toLp] with t ht
      rw [ht, show -2 * Real.pi * Complex.I * (⟪torusScaleMap L t, x⟫_ℝ : ℂ) =
        ((-2 * Real.pi * ⟪torusScaleMap L t, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [hint1] at hparseval
  refine ((Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr hparseval).congr_fun fun ℓ ↦ ?_
  change _ = ‖UnitAddTorus.mFourierCoeff ((memLp_exp_neg_inner_torus hL x).toLp _) (-ℓ)‖ ^ 2
  rw [mFourierCoeff_exp_neg_inner_torus hL x (-ℓ), neg_neg, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- Squared $L_2$ norm as the integral of pointwise squared norms. -/
theorem lp_norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

/-- Parseval sample energy identity for $f \in \mathcal{B}_{M/2}(\mathbb{R}^d)$ and
$0 < L, M \le L$. -/
theorem hasSum_norm_sq_samples {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hL : 0 < L) (hML : M ≤ L) :
    HasSum (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖ ^ 2)
      ((L : ℝ) ^ d * ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2) := by
  have hfL : IsBandlimited d L f := hf.mono hML
  let Ff : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 (hfL.memLp.toLp f)
  let hT_mem := memLp_torus_comp_torusScaleMap hL (Lp.stronglyMeasurable Ff)
    ((Lp.memLp Ff).restrict _)
  let G_lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hT_mem.toLp _
  have hparseval := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr (hasSum_sq_mFourierCoeff_vol G_lp)
  have hLpos : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hL) d
  refine ((hparseval.mul_left (((L : ℝ) ^ d) ^ 2)).congr_fun fun ℓ ↦ ?_).trans_eq ?_
  · change _ = ((L : ℝ) ^ d) ^ 2 * ‖UnitAddTorus.mFourierCoeff G_lp (-ℓ)‖ ^ 2
    rw [mFourierCoeff_fourier_torus hL hfL (-ℓ), neg_neg, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_natCast, mul_pow, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul]
  · have hG_int : (∫ t : UnitAddTorus (Fin d), ‖G_lp t‖ ^ 2) =
        ((L : ℝ) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
      have haeG : (fun t : UnitAddTorus (Fin d) ↦ ‖G_lp t‖ ^ 2) =ᵐ[volume]
          fun t ↦ ‖(⇑Ff) (torusScaleMap L t)‖ ^ 2 :=
        hT_mem.coeFn_toLp.mono fun t ht ↦ by simp [G_lp, ht]
      rw [integral_congr_ae haeG,
        integral_torus_comp_torusScaleMap hL (fun v ↦ ‖(⇑Ff) v‖ ^ 2), smul_eq_mul]
      congr 1; rw [← integral_indicator (measurableSet_closedCube d ((L : ℝ) / 2))]
      have hae_ind : (closedCube d ((L : ℝ) / 2)).indicator (fun v ↦ ‖(⇑Ff) v‖ ^ 2) =ᵐ[volume]
          fun v ↦ ‖(⇑Ff) v‖ ^ 2 := by
        filter_upwards [Lp.isPaleyWienerOn_iff.mp hfL.isPaleyWienerOn] with v hv
        by_cases hm : v ∈ closedCube d ((L : ℝ) / 2)
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, show Ff v = 0 from hv hm, norm_zero,
            zero_pow two_ne_zero]
      rw [integral_congr_ae hae_ind, ← lp_norm_sq_eq_integral_norm_sq Ff,
        show ‖Ff‖ = ‖hfL.memLp.toLp f‖ from Lp.norm_fourier_eq _,
        lp_norm_sq_eq_integral_norm_sq (hfL.memLp.toLp f)]
      exact integral_congr_ae (hfL.memLp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hG_int]; field_simp [hLpos.ne']

theorem summable_norm_sq_samples {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hL : 0 < L) (hML : M ≤ L) :
    Summable (fun ℓ : Fin d → ℤ ↦ ‖f (gridPoint L ℓ)‖ ^ 2) :=
  (hasSum_norm_sq_samples hf hL hML).summable

theorem summable_norm_shannonSampling {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hL : 0 < L) (hML : M ≤ L) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun ℓ : Fin d → ℤ ↦
      ‖f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_)
    (((summable_norm_sq_samples hf hL hML).add (hasSum_mvSinc_sq hL x).summable).div_const 2)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : 0 ≤ (‖f (gridPoint L ℓ)‖ -
      |mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))|) ^ 2 := sq_nonneg _
  have habs : |mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))| ^ 2 =
      (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))) ^ 2 := sq_abs _
  linarith

/-- **Multivariate Whittaker–Kotelnikov–Shannon sampling theorem** (`HasSum` form). -/
theorem hasSum_shannonSampling {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hL : 0 < L) (hML : M ≤ L) (x : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun ℓ : Fin d → ℤ ↦
      f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ)) (f x) := by
  have hfL : IsBandlimited d L f := hf.mono hML
  let Ff : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := 𝓕 (hfL.memLp.toLp f)
  let hTE_mem := memLp_exp_neg_inner_torus hL x
  let hTF_mem := memLp_torus_comp_torusScaleMap hL (Lp.stronglyMeasurable Ff)
    ((Lp.memLp Ff).restrict _)
  let F_lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hTE_mem.toLp _
  let G_lp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hTF_mem.toLp _
  have hprod := (Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr (hasSum_prod_mFourierCoeff_vol F_lp G_lp)
  have hLne : (((L : ℝ) ^ d : ℂ)) ≠ 0 := by exact_mod_cast (pow_pos (Nat.cast_pos.mpr hL) d).ne'
  refine ((hprod.mul_left (((L : ℝ) ^ d : ℂ))).congr_fun fun ℓ ↦ ?_).trans_eq ?_
  · change _ = ((L : ℝ) ^ d : ℂ) * ((starRingEnd ℂ) (UnitAddTorus.mFourierCoeff F_lp (-ℓ)) *
      UnitAddTorus.mFourierCoeff G_lp (-ℓ))
    rw [mFourierCoeff_exp_neg_inner_torus hL x (-ℓ), mFourierCoeff_fourier_torus hL hfL (-ℓ),
      neg_neg, Complex.conj_ofReal]
    calc f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ)
        = (((L : ℝ) ^ d : ℂ) * (((L : ℝ) ^ d : ℂ))⁻¹) *
            (f (gridPoint L ℓ) *
              (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ)) := by
          rw [mul_inv_cancel₀ hLne, one_mul]
      _ = ((L : ℝ) ^ d : ℂ) * ((mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ) *
            ((((L : ℝ) ^ d : ℂ))⁻¹ * f (gridPoint L ℓ))) := by ring
  · have hae : (fun t : UnitAddTorus (Fin d) ↦ (starRingEnd ℂ) (F_lp t) * G_lp t) =ᵐ[volume]
        fun t ↦ (⇑Ff) (torusScaleMap L t) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪torusScaleMap L t, x⟫_ℝ : ℂ)) := by
      filter_upwards [hTE_mem.coeFn_toLp, hTF_mem.coeFn_toLp] with t htE htF
      rw [htE, htF, mul_comm]; congr 1; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [integral_congr_ae hae,
      integral_torus_comp_torusScaleMap hL (fun v ↦
        (⇑Ff) v * Complex.exp (2 * Real.pi * Complex.I * (⟪v, x⟫_ℝ : ℂ))),
      ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_pow, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hLne, one_mul, ← hfL.eq_integral_closedCube x]

/-- **Multivariate Whittaker–Kotelnikov–Shannon sampling theorem** (`tsum` form). -/
theorem shannonSampling_tsum_eq {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hL : 0 < L) (hML : M ≤ L) (x : EuclideanSpace ℝ (Fin d)) :
    f x = ∑' ℓ : Fin d → ℤ,
      f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ) :=
  (hasSum_shannonSampling hf hL hML x).tsum_eq.symm

/-- **Uniform convergence of the Whittaker–Kotelnikov–Shannon sampling series** on
$\mathbb{R}^d$. -/
theorem tendstoUniformly_shannonSampling {d M L : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : IsBandlimited d M f) (hL : 0 < L) (hML : M ≤ L) :
    TendstoUniformly
      (fun (s : Finset (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d)) ↦
        ∑ ℓ ∈ s, f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ))
      f atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hsq := hasSum_norm_sq_samples hf hL hML
  let E : ℝ := (L : ℝ) ^ d * ∫ y : EuclideanSpace ℝ (Fin d), ‖f y‖ ^ 2
  have hδ : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp hsq ((ε / 2) ^ 2) hδ
  refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs x ↦ ?_⟩
  let g : (Fin d → ℤ) → ℂ := fun ℓ ↦
    f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ)
  have hg_sum : Summable g := (summable_norm_shannonSampling hf hL hML x).of_norm
  have htot : (∑ ℓ ∈ s, g ℓ) + ∑' ℓ : {ℓ : Fin d → ℤ // ℓ ∉ s}, g ℓ.1 = f x := by
    simpa [shannonSampling_tsum_eq hf hL hML x] using hg_sum.sum_add_tsum_subtype_compl s
  rw [dist_comm, dist_eq_norm,
    show (∑ ℓ ∈ s, g ℓ) - f x = -(∑' ℓ : {ℓ : Fin d → ℤ // ℓ ∉ s}, g ℓ.1) by
      linear_combination htot, norm_neg]
  have htail_le : ∑' ℓ : {ℓ : Fin d → ℤ // ℓ ∉ s}, ‖g ℓ.1‖ ≤ ε / 2 := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    let u : Finset (Fin d → ℤ) := t.image Subtype.val
    have hdisj : Disjoint s u := Finset.disjoint_left.mpr fun ℓ hℓs hℓu ↦ by
      obtain ⟨⟨_, hnot⟩, _, rfl⟩ := Finset.mem_image.mp hℓu; exact hnot hℓs
    rw [← Finset.sum_image (f := fun ℓ : Fin d → ℤ ↦ ‖g ℓ‖)
      (g := Subtype.val) fun a _ b _ hab ↦ Subtype.ext hab]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun ℓ ↦ ‖f (gridPoint L ℓ)‖)
      (fun ℓ ↦ |mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))|)
    have hLHS : ∑ ℓ ∈ u, ‖g ℓ‖ = ∑ ℓ ∈ u,
        ‖f (gridPoint L ℓ)‖ * |mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))| :=
      Finset.sum_congr rfl fun ℓ _ ↦ by simp [g, Complex.norm_real, Real.norm_eq_abs]
    have hsinc_le : ∑ ℓ ∈ u, |mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ))| ^ 2 ≤ 1 := by
      simp_rw [sq_abs]; exact sum_le_hasSum u (fun _ _ ↦ sq_nonneg _) (hasSum_mvSinc_sq hL x)
    have hE_le : ∑ ℓ ∈ s ∪ u, ‖f (gridPoint L ℓ)‖ ^ 2 ≤ E :=
      sum_le_hasSum (s ∪ u) (fun _ _ ↦ sq_nonneg _) hsq
    rw [Finset.sum_union hdisj] at hE_le
    have hdist_s := hs₀ s hs; rw [Real.dist_eq, abs_lt] at hdist_s
    have hsq_le : (∑ ℓ ∈ u, ‖g ℓ‖) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [hLHS]; exact hcs.trans ((mul_le_mul (by linarith) hsinc_le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hδ.le).trans_eq (mul_one _))
    exact le_of_sq_le_sq hsq_le (half_pos hε).le
  have hnt := norm_tsum_le_tsum_norm (hg_sum.norm.subtype fun ℓ ↦ ℓ ∉ s)
  linarith

/-! ### 3. Regularized Shannon Sampling Formula -/

/-- Spatially regularized Shannon sampling formula $R_{\varphi,m} f$. -/
def regShannonApprox {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' ℓ : Fin d → ℤ, f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ) *
    (mvWindow φ (x - gridPoint L ℓ) : ℂ)

theorem regShannonApprox_def {d : ℕ} (L : ℕ) (φ : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regShannonApprox L φ f x = ∑' ℓ : Fin d → ℤ,
      f (gridPoint L ℓ) * (mvSinc (((L : ℝ) * Real.pi) • (x - gridPoint L ℓ)) : ℂ) *
        (mvWindow φ (x - gridPoint L ℓ) : ℂ) := by rfl

theorem regShannonApprox_eq_tsum_regSinc {d : ℕ} (L : ℕ) (φ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    regShannonApprox L φ f x =
      ∑' ℓ : Fin d → ℤ, f (gridPoint L ℓ) * (regSinc L φ (x - gridPoint L ℓ) : ℂ) := by
  rw [regShannonApprox_def]; congr 1 with ℓ; rw [regSinc_def, Complex.ofReal_mul, mul_assoc]

private lemma regSinc_sub_gridPoint_eq_zero_of_notMem_nonperiodicIndexSet {d m L : ℕ}
    {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ) (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} {ℓ : Fin d → ℤ} (hℓ : ℓ ∉ nonperiodicIndexSet L m x) :
    regSinc L φ (x - gridPoint L ℓ) = 0 := by
  rw [mem_nonperiodicIndexSet_iff, not_forall] at hℓ; obtain ⟨i, hi⟩ := hℓ
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine regSinc_eq_zero_of_abs_gt hφ (i := i) ?_
  rw [PiLp.sub_apply, gridPoint_apply, div_lt_iff₀ hLpos]
  by_cases h1 : -(m : ℝ) + (L : ℝ) * x i ≤ (ℓ i : ℝ)
  · have h2 : (m : ℝ) + (L : ℝ) * x i < (ℓ i : ℝ) := lt_of_not_ge fun hle ↦ hi ⟨h1, hle⟩
    rw [abs_of_neg (sub_neg.mpr ((lt_div_iff₀ hLpos).mpr (by linarith)))]
    linarith [mul_div_cancel₀ (ℓ i : ℝ) hLpos.ne']
  · push Not at h1
    have hdiff : 0 < x i - (ℓ i : ℝ) / (L : ℝ) := by rw [sub_pos, div_lt_iff₀ hLpos]; linarith
    rw [abs_of_pos hdiff]; linarith [mul_div_cancel₀ (ℓ i : ℝ) hLpos.ne']

/-- Reduction of $R_{\varphi,m} f$ to the finite localized sum over `nonperiodicIndexSet L m x`. -/
theorem regShannonApprox_eq_sum_nonperiodicIndexSet {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regShannonApprox L φ f x = ∑ ℓ ∈ nonperiodicIndexSet L m x,
      f (gridPoint L ℓ) * (regSinc L φ (x - gridPoint L ℓ) : ℂ) := by
  rw [regShannonApprox_eq_tsum_regSinc]
  exact tsum_eq_sum fun ℓ hℓ ↦ by
    rw [regSinc_sub_gridPoint_eq_zero_of_notMem_nonperiodicIndexSet hφ hL hℓ,
      Complex.ofReal_zero, mul_zero]

/-- Grid interpolation $(R_{\varphi,m} f)(\boldsymbol{k}/L) = f(\boldsymbol{k}/L)$. -/
theorem regShannonApprox_gridPoint {d m L : ℕ} {φ : ℝ → ℝ} (hφ : IsWindowFunction m L φ)
    (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ) :
    regShannonApprox L φ f (gridPoint L k) = f (gridPoint L k) := by
  rw [regShannonApprox_def, tsum_eq_single k]
  · simp [mvWindow_zero hφ]
  · intro ℓ hℓ
    have hLne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
    have harg : ((L : ℝ) * Real.pi) • (gridPoint L k - gridPoint L ℓ) =
        WithLp.toLp 2 (fun i : Fin d ↦ Real.pi * ((k i : ℝ) - (ℓ i : ℝ))) := by
      ext i; simp only [PiLp.smul_apply, PiLp.sub_apply, gridPoint_apply, smul_eq_mul]
      field_simp [hLne]
    rw [harg, mvSinc_pi_mul_sub_int]; simp [Ne.symm hℓ]

/-- Truncated-domain representation of $R_{\varphi,m} f$ over $\mathcal{I}_{\boldsymbol{L}}$ on
$[-1/2 + m/L, 1/2 - m/L]^d$. -/
theorem regShannonApprox_eq_sum_freqIndexSet_of_mem_closedCube {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    regShannonApprox L φ f x = ∑ ℓ ∈ freqIndexSet d L,
      f (gridPoint L ℓ) * (regSinc L φ (x - gridPoint L ℓ) : ℂ) := by
  rw [regShannonApprox_eq_tsum_regSinc]; refine tsum_eq_sum fun ℓ hℓ ↦ ?_
  have hzero : regSinc L φ (x - gridPoint L ℓ) = 0 := by
    by_contra hne; apply hℓ; rw [mem_freqIndexSet_iff]; intro i
    have hlt : |x i - (ℓ i : ℝ) / (L : ℝ)| < (m : ℝ) / (L : ℝ) := by
      by_contra! hge
      exact hne (regSinc_eq_zero_of_abs_ge hφ hL (i := i) (by simpa [gridPoint_apply] using hge))
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hLm : (L : ℝ) * ((m : ℝ) / (L : ℝ)) = (m : ℝ) := mul_div_cancel₀ _ hLpos.ne'
    have hℓL : (L : ℝ) * ((ℓ i : ℝ) / (L : ℝ)) = (ℓ i : ℝ) := mul_div_cancel₀ _ hLpos.ne'
    obtain ⟨habs1, habs2⟩ := abs_lt.mp hlt; obtain ⟨hx1, hx2⟩ := mem_closedCube_iff.mp hx i
    have hm1 := mul_lt_mul_of_pos_left habs1 hLpos; have hm2 := mul_lt_mul_of_pos_left habs2 hLpos
    have hx1' := mul_le_mul_of_nonneg_left hx1 hLpos.le
    have hx2' := mul_le_mul_of_nonneg_left hx2 hLpos.le
    exact ⟨by linarith, by linarith⟩
  rw [hzero, Complex.ofReal_zero, mul_zero]

theorem regShannonApprox_eq_sum_freqIndexSet_of_mem_halfOpenCube {d m L : ℕ} {φ : ℝ → ℝ}
    (hφ : IsWindowFunction m L φ) (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube d (1 / 2 - (m : ℝ) / (L : ℝ))) :
    regShannonApprox L φ f x = ∑ ℓ ∈ freqIndexSet d L,
      f (gridPoint L ℓ) * (regSinc L φ (x - gridPoint L ℓ) : ℂ) :=
  regShannonApprox_eq_sum_freqIndexSet_of_mem_closedCube hφ hL f
    (halfOpenCube_subset_closedCube d _ hx)

end Papers.arxiv_2502_07155
