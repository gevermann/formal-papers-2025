module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RetardedLayerPotential.OutgoingWaves
public import PaperLib.Analysis.PDE.WaveKirchhoff.Kernel
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2511_20824.KaiserBesselWindow

import PaperLib.Analysis.Fourier.RadialBessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Wave Kernel, Local/History Potential Splitting, and Spectral Representation

This module formalizes the three-dimensional free-space wave potential representation, the
spatially and temporally truncated wave Green's measure, the windowed Fourier projection (WFP)
decomposition into a direct local part and a smooth compactly supported history part, the sparse
precomputed local evaluation matrix, and the exact three-dimensional spatial Fourier transform of
the history potential, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_20824.waveSinKernel`, `Papers.arxiv_2511_20824.contDiff_waveSinKernel`,
  `Papers.arxiv_2511_20824.hasDerivAt_waveSinKernel`,
  `Papers.arxiv_2511_20824.waveSinKernel_add`,
  `Papers.arxiv_2511_20824.cos_mul_add_eq_waveSinKernel`,
  `Papers.arxiv_2511_20824.waveSinKernel_ofReal_eq_cexp`: unconditional 1D wave sine propagator.
* `Papers.arxiv_2511_20824.retardedPotential`,
  `Papers.arxiv_2511_20824.satisfiesClassicalWaveEq_retardedPotential`,
  `Papers.arxiv_2511_20824.waveEq_retardedPotential_off_sources`,
  `Papers.arxiv_2511_20824.retardedPotential_causal_ivp`: retarded potential and wave PDE.
* `Papers.arxiv_2511_20824.truncatedWaveKernelMeasure`,
  `Papers.arxiv_2511_20824.integral_cexp_pos_waveFundSolMeasure`,
  `Papers.arxiv_2511_20824.integral_cexp_pos_truncatedWaveKernelMeasure`,
  `Papers.arxiv_2511_20824.truncatedWaveKernelMeasure_restrict_doubleBox`,
  `Papers.arxiv_2511_20824.integral_radial_truncation_waveFundSolMeasure`: truncated wave kernel.
* `Papers.arxiv_2511_20824.sourceSpatialFT`, `Papers.arxiv_2511_20824.neighborSet`,
  `Papers.arxiv_2511_20824.localPotential`, `Papers.arxiv_2511_20824.localWeightMatrix`,
  `Papers.arxiv_2511_20824.localPotential_eq_sum_univ_localWeightMatrix`,
  `Papers.arxiv_2511_20824.volume_real_ball_div_compBox`: source FT and sparse local matrix $Q$.
* `Papers.arxiv_2511_20824.historyKernelRatio`, `Papers.arxiv_2511_20824.historyPotential`,
  `Papers.arxiv_2511_20824.continuous_historyPotential`,
  `Papers.arxiv_2511_20824.tsupport_historyPotential_subset`,
  `Papers.arxiv_2511_20824.localPotential_add_historyPotential_eq_retardedPotential`: continuity,
  compact support in $[-A - 1, A + 1]^3$, and exact splitting $u_l + u_h = u$.
* `Papers.arxiv_2511_20824.historyFourierCoeff`,
  `Papers.arxiv_2511_20824.spatialFourier_historyPotential_eq_historyFourierCoeff`,
  `Papers.arxiv_2511_20824.spatialFourier_kbHistoryPotential_eq`: exact 3D spatial Fourier FT.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`):
  - `\label{eq:freeSpace}`, `\label{eq:mainSolnRep2b}`: `retardedPotential`,
    `satisfiesClassicalWaveEq_retardedPotential`, `waveEq_retardedPotential_off_sources`.
  - `\label{eq:fourierdef}`, `\label{eq:spectralGreens}`: `waveSinKernel`,
    `sourceSpatialFT`, `integral_cexp_pos_waveFundSolMeasure`.
  - `\label{Gmatch}`,
    `\label{eq:uexactFtrunc}`: `truncatedWaveKernelMeasure`,
    `integral_radial_truncation_waveFundSolMeasure`,
    `truncatedWaveKernelMeasure_restrict_doubleBox`.
  - `\label{sec:split}`,
    `\label{eq:alphak}`: `neighborSet`, `localPotential`, `historyKernelRatio`, `historyPotential`,
    `localPotential_add_historyPotential_eq_retardedPotential`, `historyFourierCoeff`,
    `spatialFourier_historyPotential_eq_historyFourierCoeff`.
  - `\label{sec:history}`,
    `\label{sec:alphaDecayProof}`: `historySupportBox`, `tsupport_historyPotential_subset`,
    `localWeightMatrix`, `localPotential_eq_sum_univ_localWeightMatrix`,
    `volume_real_ball_div_compBox`, `historyFourierCoeff_eq_cexp_forwardFourier1D`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric PaperLib Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2511_20824

/-! ### Unconditional one-dimensional wave sine propagator -/

/-- Unconditional 1D wave sine propagator $K(\kappa, s) = s\,\mathrm{sinc}(\kappa s)$, equal to
$\sin(\kappa s) / \kappa$ for $\kappa \ne 0$ and continuously extended by $s$ at $\kappa = 0$. -/
def waveSinKernel (κ s : ℝ) : ℝ := s * Real.sinc (κ * s)

/-- Definitional unfolding of `waveSinKernel`. -/
theorem waveSinKernel_def (κ s : ℝ) : waveSinKernel κ s = s * Real.sinc (κ * s) := by rfl

/-- At zero wavenumber $\kappa = 0$, `waveSinKernel 0 s` equals $s$. -/
@[simp, grind =]
theorem waveSinKernel_zero_left (s : ℝ) : waveSinKernel 0 s = s := by simp [waveSinKernel]

/-- At zero elapsed time $s = 0$, `waveSinKernel κ 0` vanishes. -/
@[simp, grind =]
theorem waveSinKernel_zero_right (κ : ℝ) : waveSinKernel κ 0 = 0 := by simp [waveSinKernel]

/-- Away from $\kappa = 0$, `waveSinKernel κ s` equals $\sin(\kappa s) / \kappa$. -/
theorem waveSinKernel_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) :
    waveSinKernel κ s = Real.sin (κ * s) / κ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · rw [waveSinKernel_def, Real.sinc_of_ne_zero (mul_ne_zero hκ hs)]; field_simp [hκ, hs]

/-- Compatibility of `waveSinKernel ‖k‖ s` with `MeasureTheory.waveFundSolFourier s k`. -/
theorem waveSinKernel_eq_waveFundSolFourier (k : Space3) (s : ℝ) :
    waveSinKernel ‖k‖ s = MeasureTheory.waveFundSolFourier s k := by
  rw [waveSinKernel_def, MeasureTheory.waveFundSolFourier_eq_mul_sinc, mul_comm ‖k‖ s]

/-- `waveSinKernel` is even in the wavenumber $\kappa$. -/
@[simp, grind =]
theorem waveSinKernel_neg_left (κ s : ℝ) : waveSinKernel (-κ) s = waveSinKernel κ s := by
  simp [waveSinKernel_def, neg_mul]

/-- `waveSinKernel` is odd in the time argument $s$. -/
@[simp, grind =]
theorem waveSinKernel_neg_right (κ s : ℝ) : waveSinKernel κ (-s) = -waveSinKernel κ s := by
  simp [waveSinKernel_def, mul_neg]

/-- Uniform short-time bound $|K(\kappa, s)| \le |s|$ for all $\kappa, s \in \mathbb{R}$. -/
theorem abs_waveSinKernel_le_abs (κ s : ℝ) : |waveSinKernel κ s| ≤ |s| := by
  rw [waveSinKernel_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sinc_le_one (κ * s))

/-- Frequency decay bound $|K(\kappa, s)| \le |\kappa|^{-1}$ for $\kappa \ne 0$. -/
theorem abs_waveSinKernel_le_inv {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) : |waveSinKernel κ s| ≤ |κ|⁻¹ := by
  rw [waveSinKernel_of_ne_zero hκ s, abs_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg κ)) (Real.abs_sin_le_one (κ * s))

/-- Joint $C^\infty$ smoothness of $(\kappa, s) \mapsto \mathrm{waveSinKernel}\,\kappa\,s$. -/
@[fun_prop]
theorem contDiff_waveSinKernel : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ waveSinKernel p.1 p.2) :=
  contDiff_snd.mul ((Real.contDiff_sinc.of_le le_top).comp (contDiff_fst.mul contDiff_snd))

/-- Joint continuity of $(\kappa, s) \mapsto \mathrm{waveSinKernel}\,\kappa\,s$. -/
@[fun_prop]
theorem continuous_waveSinKernel : Continuous (fun p : ℝ × ℝ ↦ waveSinKernel p.1 p.2) :=
  contDiff_waveSinKernel.continuous

/-- Continuity of $s \mapsto \mathrm{waveSinKernel}\,\kappa\,s$ for fixed $\kappa$. -/
@[fun_prop]
theorem continuous_waveSinKernel_right (κ : ℝ) : Continuous (waveSinKernel κ) :=
  continuous_waveSinKernel.comp (continuous_const.prodMk continuous_id)

/-- Unconditional time derivative $\partial_s (s\,\mathrm{sinc}(\kappa s)) = \cos(\kappa s)$ for all
$\kappa \in \mathbb{R}$ including $\kappa = 0$. -/
theorem hasDerivAt_waveSinKernel (κ s : ℝ) : HasDerivAt (waveSinKernel κ) (Real.cos (κ * s)) s := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · rw [show waveSinKernel 0 = id from funext waveSinKernel_zero_left]
    simpa using hasDerivAt_id s
  · rw [funext (waveSinKernel_of_ne_zero hκ)]
    have hd := ((Real.hasDerivAt_sin (κ * s)).comp s
      (((hasDerivAt_id s).const_mul κ).congr_deriv (mul_one κ))).div_const κ
    exact hd.congr_deriv (mul_div_cancel_right₀ (Real.cos (κ * s)) hκ)

/-- Pointwise `deriv` formula $\partial_s (\mathrm{waveSinKernel}\,\kappa)(s) = \cos(\kappa s)$. -/
@[simp, grind =]
theorem deriv_waveSinKernel (κ s : ℝ) : deriv (waveSinKernel κ) s = Real.cos (κ * s) :=
  (hasDerivAt_waveSinKernel κ s).deriv

/-- Unconditional time derivative $\partial_s (\cos(\kappa s)) =
-\kappa^2\,s\,\mathrm{sinc}(\kappa s)$ for all $\kappa \in \mathbb{R}$. -/
theorem hasDerivAt_cos_mul_waveSinKernel (κ s : ℝ) :
    HasDerivAt (fun τ ↦ Real.cos (κ * τ)) (-κ ^ 2 * waveSinKernel κ s) s := by
  have hd := (Real.hasDerivAt_cos (κ * s)).comp s
    (((hasDerivAt_id s).const_mul κ).congr_deriv (mul_one κ))
  refine hd.congr_deriv ?_
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · rw [waveSinKernel_of_ne_zero hκ s]; field_simp [hκ]

/-- Pointwise `deriv` formula $\partial_s (\tau \mapsto \cos(\kappa \tau))(s) =
-\kappa^2\,\mathrm{waveSinKernel}\,\kappa\,s$. -/
theorem deriv_cos_mul_eq_waveSinKernel (κ s : ℝ) :
    deriv (fun τ : ℝ ↦ Real.cos (κ * τ)) s = -κ ^ 2 * waveSinKernel κ s :=
  (hasDerivAt_cos_mul_waveSinKernel κ s).deriv

/-- Harmonic-oscillator second derivative $\partial_s^2 (\mathrm{waveSinKernel}\,\kappa)(s) =
-\kappa^2\,\mathrm{waveSinKernel}\,\kappa\,s$. -/
theorem iteratedDeriv_two_waveSinKernel (κ s : ℝ) :
    iteratedDeriv 2 (waveSinKernel κ) s = -κ ^ 2 * waveSinKernel κ s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_waveSinKernel κ),
    deriv_cos_mul_eq_waveSinKernel]

/-- Unconditional sine-propagator addition law
$K(\kappa, s + u) = K(\kappa, s)\cos(\kappa u) + \cos(\kappa s) K(\kappa, u)$. -/
theorem waveSinKernel_add (κ s u : ℝ) :
    waveSinKernel κ (s + u) =
      waveSinKernel κ s * Real.cos (κ * u) + Real.cos (κ * s) * waveSinKernel κ u := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · simp only [waveSinKernel_of_ne_zero hκ]; rw [mul_add, Real.sin_add]; ring

/-- Unconditional cosine-propagator addition law
$\cos(\kappa(s + u)) = \cos(\kappa s)\cos(\kappa u) - \kappa^2 K(\kappa, s) K(\kappa, u)$. -/
theorem cos_mul_add_eq_waveSinKernel (κ s u : ℝ) :
    Real.cos (κ * (s + u)) =
      Real.cos (κ * s) * Real.cos (κ * u) - κ ^ 2 * waveSinKernel κ s * waveSinKernel κ u := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · rw [mul_add, Real.cos_add, waveSinKernel_of_ne_zero hκ s, waveSinKernel_of_ne_zero hκ u]
    field_simp [hκ]

/-- Complex-exponential formula $K(\kappa, s) = (e^{i\kappa s} - e^{-i\kappa s}) / (2i\kappa)$ for
$\kappa \ne 0$. -/
theorem waveSinKernel_ofReal_eq_cexp {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) :
    (waveSinKernel κ s : ℂ) =
      (Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (κ : ℂ) * (s : ℂ))) / (2 * Complex.I * (κ : ℂ)) := by
  rw [waveSinKernel_of_ne_zero hκ s]
  have hpos : Complex.exp (Complex.I * (κ : ℂ) * (s : ℂ)) =
      (Real.cos (κ * s) : ℂ) + (Real.sin (κ * s) : ℂ) * Complex.I := by
    rw [show Complex.I * (κ : ℂ) * (s : ℂ) = ((κ * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hneg : Complex.exp (-Complex.I * (κ : ℂ) * (s : ℂ)) =
      (Real.cos (κ * s) : ℂ) - (Real.sin (κ * s) : ℂ) * Complex.I := by
    rw [show -Complex.I * (κ : ℂ) * (s : ℂ) = ((-(κ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hpos, hneg]
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  push_cast; field_simp [Complex.I_ne_zero, hκC]; ring

/-! ### Free-space wave equation, retarded point-source potential, and truncated wave kernel -/

/-- Exact free-space retarded potential $u(x, t) = \sum_{j=1}^M
\frac{\sigma_j(t - \|x - y_j\|)}{4\pi \|x - y_j\|}$ generated by $M$ point sources. -/
def retardedPotential (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) : ℝ :=
  ∑ j : Fin M, σ j (t - ‖x - y j‖) / (4 * Real.pi * ‖x - y j‖)

/-- Definitional unfolding of `retardedPotential`. -/
theorem retardedPotential_def (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (x : Space3)
    (t : ℝ) :
    retardedPotential M y σ x t = ∑ j : Fin M, σ j (t - ‖x - y j‖) / (4 * Real.pi * ‖x - y j‖) := by
  rfl

/-- Identification of `retardedPotential` with the sum of `TauCeti.outgoingSphericalWave 1`. -/
theorem retardedPotential_eq_sum_outgoingSphericalWave (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    retardedPotential M y σ x t =
      ∑ j : Fin M, TauCeti.outgoingSphericalWave 1 (y j) (σ j) x t := by
  simp [retardedPotential_def, TauCeti.outgoingSphericalWave_def]

/-- The source-complement domain $\{x \in \mathbb{R}^3 \mid \forall j,\, x \ne y_j\}$ is open. -/
theorem isOpen_offSources (M : ℕ) (y : Fin M → Space3) :
    IsOpen {x : Space3 | ∀ j : Fin M, x ≠ y j} := by
  have heq : {x : Space3 | ∀ j : Fin M, x ≠ y j} = ⋂ j : Fin M, {y j}ᶜ := by ext x; simp
  rw [heq]; exact isOpen_iInter_of_finite fun _ ↦ isOpen_compl_singleton

private lemma iteratedDeriv_two_add_at {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    iteratedDeriv 2 (fun s ↦ f s + g s) t = iteratedDeriv 2 f t + iteratedDeriv 2 g t := by
  rw [show (fun s ↦ f s + g s) = f + g from rfl,
    ← InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    ← InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    ← InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  exact hf.laplacian_add hg

private lemma iteratedDeriv_two_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) t) :
    iteratedDeriv 2 (fun τ ↦ ∑ j ∈ s, f j τ) t = ∑ j ∈ s, iteratedDeriv 2 (f j) t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ContDiffAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun τ ↦ ∑ j ∈ insert a s, f j τ) = fun τ ↦ f a τ + ∑ j ∈ s, f j τ from
      funext fun _ ↦ Finset.sum_insert ha, iteratedDeriv_two_add_at hfa hfs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Space3 → ℝ} {x : Space3}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x) :
    Δ (fun z ↦ ∑ j ∈ s, f j z) x = ∑ j ∈ s, Δ (f j) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [InnerProductSpace.laplacian_const]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ContDiffAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun z ↦ ∑ j ∈ insert a s, f j z) = f a + fun z ↦ ∑ j ∈ s, f j z from
      funext fun _ ↦ Finset.sum_insert ha, hfa.laplacian_add hfs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]

/-- **Classical homogeneous 3D wave equation away from point sources.** Whenever every $\sigma_j$
is $C^2$ on $\mathbb{R}$, `retardedPotential M y σ` satisfies the classical unit-speed wave
equation on $\{x \in \mathbb{R}^3 \mid \forall j,\, x \ne y_j\}$. -/
theorem satisfiesClassicalWaveEq_retardedPotential {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, ContDiff ℝ 2 (σ j)) :
    TauCeti.SatisfiesClassicalWaveEq 1 (retardedPotential M y σ)
      {x : Space3 | ∀ j : Fin M, x ≠ y j} := by
  have hwave : ∀ j : Fin M,
      TauCeti.SatisfiesClassicalWaveEq 1 (TauCeti.outgoingSphericalWave 1 (y j) (σ j)) ({y j}ᶜ) :=
    fun j ↦ TauCeti.satisfiesClassicalWaveEq_outgoingSphericalWave zero_lt_one (y j) (hσ j)
  rw [TauCeti.satisfiesClassicalWaveEq_iff]
  refine ⟨zero_lt_one, ?_, fun x hx t ↦ ?_⟩
  · have hunc : Function.uncurry (retardedPotential M y σ) = fun p : Space3 × ℝ ↦
        ∑ j : Fin M, Function.uncurry (TauCeti.outgoingSphericalWave 1 (y j) (σ j)) p := by
      ext ⟨z, s⟩; exact retardedPotential_eq_sum_outgoingSphericalWave M y σ z s
    rw [hunc]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hsub : {x : Space3 | ∀ i : Fin M, x ≠ y i} ⊆ {y j}ᶜ :=
      fun _ hz ↦ mem_compl_singleton_iff.mpr (hz j)
    exact (TauCeti.satisfiesClassicalWaveEq_iff.mp ((hwave j).mono hsub)).2.1
  · have ht_cd : ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ContDiffAt ℝ 2 (TauCeti.outgoingSphericalWave 1 (y j) (σ j) x) t :=
      fun j _ ↦ (hwave j).contDiffAt_time isOpen_compl_singleton
        (mem_compl_singleton_iff.mpr (hx j)) t
    have hx_cd : ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ContDiffAt ℝ 2 (fun z ↦ TauCeti.outgoingSphericalWave 1 (y j) (σ j) z t) x :=
      fun j _ ↦ (hwave j).contDiffAt_space isOpen_compl_singleton
        (mem_compl_singleton_iff.mpr (hx j)) t
    rw [TauCeti.acousticWaveOp_def,
      funext (retardedPotential_eq_sum_outgoingSphericalWave M y σ x),
      iteratedDeriv_two_finset_sum Finset.univ ht_cd,
      funext fun z ↦ retardedPotential_eq_sum_outgoingSphericalWave M y σ z t,
      laplacian_finset_sum Finset.univ hx_cd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simpa [TauCeti.acousticWaveOp_def] using
      (TauCeti.satisfiesClassicalWaveEq_iff.mp (hwave j)).2.2 x
        (mem_compl_singleton_iff.mpr (hx j)) t

/-- Pointwise homogeneous wave equation $\partial_t^2 u(x, t) - \Delta_x u(x, t) = 0$ away from
sources $y_j$. -/
theorem waveEq_retardedPotential_off_sources {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, ContDiff ℝ 2 (σ j)) {x : Space3}
    (hx : ∀ j : Fin M, x ≠ y j) (t : ℝ) :
    iteratedDeriv 2 (retardedPotential M y σ x) t -
      Δ (fun z ↦ retardedPotential M y σ z t) x = 0 := by
  simpa [TauCeti.acousticWaveOp_def] using
    (TauCeti.satisfiesClassicalWaveEq_iff.mp
      (satisfiesClassicalWaveEq_retardedPotential y hσ)).2.2 x hx t

/-- Causal vanishing of `retardedPotential` for $t \le 0$ for causal source signatures. -/
theorem retardedPotential_eq_zero_of_nonpos {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (x : Space3) {t : ℝ} (ht : t ≤ 0) :
    retardedPotential M y σ x t = 0 := by
  rw [retardedPotential_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hσ0 j (t - ‖x - y j‖) (by linarith [norm_nonneg (x - y j)]), zero_div]

/-- Homogeneous initial displacement $u(x, 0) = 0$ for causal source signatures. -/
theorem retardedPotential_zero_time {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0) (x : Space3) :
    retardedPotential M y σ x 0 = 0 :=
  retardedPotential_eq_zero_of_nonpos y hσ0 x le_rfl

/-- Homogeneous initial velocity $\partial_t u(x, 0) = 0$ away from all point sources. -/
theorem deriv_retardedPotential_zero {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    {x : Space3} (hx : ∀ j : Fin M, x ≠ y j) :
    deriv (retardedPotential M y σ x) 0 = 0 := by
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin M, t < ‖x - y j‖ :=
    eventually_all.mpr fun j ↦ Iio_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hx j)))
  have hev : retardedPotential M y σ x =ᶠ[𝓝 0] fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hall] with t ht
    rw [retardedPotential_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hσ0 j (t - ‖x - y j‖) (by linarith [ht j]), zero_div]
  rw [hev.deriv_eq, deriv_const]

/-- **Combined free-space causal initial-value properties of `retardedPotential`.** -/
theorem retardedPotential_causal_ivp {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, ContDiff ℝ 2 (σ j))
    (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0) :
    TauCeti.SatisfiesClassicalWaveEq 1 (retardedPotential M y σ)
        {x : Space3 | ∀ j : Fin M, x ≠ y j} ∧
      (∀ x : Space3, ∀ t ≤ 0, retardedPotential M y σ x t = 0) ∧
      (∀ x : Space3, (∀ j : Fin M, x ≠ y j) →
        retardedPotential M y σ x 0 = 0 ∧ deriv (retardedPotential M y σ x) 0 = 0) :=
  ⟨satisfiesClassicalWaveEq_retardedPotential y hσ,
    fun x _ ht ↦ retardedPotential_eq_zero_of_nonpos y hσ0 x ht,
    fun x hx ↦ ⟨retardedPotential_zero_time y hσ0 x, deriv_retardedPotential_zero y hσ0 hx⟩⟩

/-- Spatially/temporally truncated three-dimensional wave Green's measure
$\mathcal{G}_A(\cdot, t) = \phi(A - t)\,G(\cdot, t)$. -/
def truncatedWaveKernelMeasure (φ : ℝ → ℝ) (A t : ℝ) : Measure Space3 :=
  ENNReal.ofReal (φ (A - t)) • MeasureTheory.waveFundSolMeasure t

/-- Definitional unfolding of `truncatedWaveKernelMeasure`. -/
theorem truncatedWaveKernelMeasure_def (φ : ℝ → ℝ) (A t : ℝ) :
    truncatedWaveKernelMeasure φ A t =
      ENNReal.ofReal (φ (A - t)) • MeasureTheory.waveFundSolMeasure t := by rfl

/-- For $t \le 0$, `truncatedWaveKernelMeasure φ A t` is the zero measure. -/
theorem truncatedWaveKernelMeasure_of_nonpos_time (φ : ℝ → ℝ) (A : ℝ) {t : ℝ} (ht : t ≤ 0) :
    truncatedWaveKernelMeasure φ A t = 0 := by
  simp [truncatedWaveKernelMeasure_def, MeasureTheory.waveFundSolMeasure_of_nonpos ht]

/-- Whenever $\phi(A - t) \le 0$, `truncatedWaveKernelMeasure φ A t` is the zero measure. -/
theorem truncatedWaveKernelMeasure_of_nonpos_window {φ : ℝ → ℝ} {A t : ℝ} (hφ : φ (A - t) ≤ 0) :
    truncatedWaveKernelMeasure φ A t = 0 := by
  simp [truncatedWaveKernelMeasure_def, ENNReal.ofReal_of_nonpos hφ]

/-- Total mass of `truncatedWaveKernelMeasure φ A t` on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem truncatedWaveKernelMeasure_univ (φ : ℝ → ℝ) (A t : ℝ) :
    truncatedWaveKernelMeasure φ A t Set.univ =
      ENNReal.ofReal (φ (A - t)) * ENNReal.ofReal t := by
  simp [truncatedWaveKernelMeasure_def]

/-- Finite-measure instance for `truncatedWaveKernelMeasure`. -/
instance isFiniteMeasure_truncatedWaveKernelMeasure (φ : ℝ → ℝ) (A t : ℝ) :
    IsFiniteMeasure (truncatedWaveKernelMeasure φ A t) where
  measure_univ_lt_top := by
    rw [truncatedWaveKernelMeasure_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **Spatial Fourier transform of `waveFundSolMeasure` (`+i` convention).** For $t \ge 0$ and all
$k \in \mathbb{R}^3$,
$\int_{\mathbb{R}^3} e^{i \langle k, z \rangle}\,dG_t(z) = t\,\mathrm{sinc}(\|k\| t)$. -/
theorem integral_cexp_pos_waveFundSolMeasure {t : ℝ} (ht : 0 ≤ t) (k : Space3) :
    ∫ z : Space3, Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))
      ∂(MeasureTheory.waveFundSolMeasure t) = (waveSinKernel ‖k‖ t : ℂ) := by
  have hneg := MeasureTheory.integral_cexp_waveFundSolMeasure ht (-k)
  rw [← waveSinKernel_eq_waveFundSolFourier (-k) t, norm_neg] at hneg
  refine Eq.trans ?_ hneg
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [inner_neg_left, Complex.ofReal_neg]
  congr 1; ring

/-- **Spatial Fourier transform of `truncatedWaveKernelMeasure` (`+i` convention).** For $t \ge 0$,
$\phi(A - t) \ge 0$, and all $k \in \mathbb{R}^3$,
$\int_{\mathbb{R}^3} e^{i \langle k, z \rangle}\,d\mathcal{G}_A(z, t) =
\phi(A - t)\,t\,\mathrm{sinc}(\|k\| t)$. -/
theorem integral_cexp_pos_truncatedWaveKernelMeasure {φ : ℝ → ℝ} {A t : ℝ}
    (ht : 0 ≤ t) (hφ : 0 ≤ φ (A - t)) (k : Space3) :
    ∫ z : Space3, Complex.exp (Complex.I * (⟪k, z⟫_ℝ : ℂ))
      ∂(truncatedWaveKernelMeasure φ A t) =
      ((φ (A - t) * waveSinKernel ‖k‖ t : ℝ) : ℂ) := by
  rw [truncatedWaveKernelMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hφ,
    integral_cexp_pos_waveFundSolMeasure ht k, Complex.real_smul, Complex.ofReal_mul]

/-- **Radial-to-temporal truncation identity on `waveFundSolMeasure` (strong Huygens).** Because
`waveFundSolMeasure t` ($t \ge 0$) is supported on the sphere $\|z\| = t$, multiplying any
integrand by the radial cutoff $\phi(A - \|z\|)$ coincides with multiplying by $\phi(A - t)$. -/
theorem integral_radial_truncation_waveFundSolMeasure (φ : ℝ → ℝ) (A : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : Space3 → ℝ) :
    ∫ z : Space3, φ (A - ‖z‖) * f z ∂(MeasureTheory.waveFundSolMeasure t) =
      φ (A - t) * ∫ z : Space3, f z ∂(MeasureTheory.waveFundSolMeasure t) := by
  have hae : (fun z : Space3 ↦ φ (A - ‖z‖) * f z) =ᵐ[MeasureTheory.waveFundSolMeasure t]
      fun z : Space3 ↦ φ (A - t) * f z := by
    filter_upwards [MeasureTheory.ae_mem_sphere_waveFundSolMeasure ht] with z hz
    rw [mem_sphere_zero_iff_norm.mp hz]
  rw [integral_congr_ae hae, integral_const_mul]

/-- Integration against `truncatedWaveKernelMeasure φ A t` agrees with radially weighting by
$\phi(A - \|z\|)$ against `waveFundSolMeasure t` when $t \ge 0$ and $\phi(A - t) \ge 0$. -/
theorem integral_truncatedWaveKernelMeasure_eq_radial {φ : ℝ → ℝ} {A t : ℝ}
    (ht : 0 ≤ t) (hφ : 0 ≤ φ (A - t)) (f : Space3 → ℝ) :
    ∫ z : Space3, f z ∂(truncatedWaveKernelMeasure φ A t) =
      ∫ z : Space3, φ (A - ‖z‖) * f z ∂(MeasureTheory.waveFundSolMeasure t) := by
  rw [truncatedWaveKernelMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hφ, smul_eq_mul,
    integral_radial_truncation_waveFundSolMeasure φ A ht f]

/-- **Exact kernel agreement on `doubleBox = [-2, 2]^3` for general blending windows.** Whenever
$\phi(r) = 1$ for all $r \ge \delta$ and $A \ge 2\sqrt{3} + \delta$, the truncated wave kernel
measure agrees with `waveFundSolMeasure t` upon restriction to $[-2, 2]^3$ for every
$t \in \mathbb{R}$. -/
theorem truncatedWaveKernelMeasure_restrict_doubleBox_of_eq_one {φ : ℝ → ℝ} {δ A : ℝ}
    (hφ1 : ∀ r : ℝ, δ ≤ r → φ r = 1) (hA : truncationHorizon δ ≤ A) (t : ℝ) :
    (truncatedWaveKernelMeasure φ A t).restrict doubleBox =
      (MeasureTheory.waveFundSolMeasure t).restrict doubleBox := by
  rcases le_or_gt t 0 with ht | ht
  · rw [truncatedWaveKernelMeasure_of_nonpos_time φ A ht,
      MeasureTheory.waveFundSolMeasure_of_nonpos ht]
  · rcases le_or_gt t (2 * Real.sqrt 3) with ht_le | ht_gt
    · have hge : δ ≤ A - t := by rw [truncationHorizon_def] at hA; linarith
      rw [truncatedWaveKernelMeasure_def, hφ1 (A - t) hge, ENNReal.ofReal_one, one_smul]
    · have hsub : doubleBox ⊆ (Metric.sphere (0 : Space3) t)ᶜ := fun z hz ↦ by
        rw [mem_compl_iff, mem_sphere_zero_iff_norm]
        exact ne_of_lt ((norm_le_two_sqrt_three_of_mem_doubleBox hz).trans_lt ht_gt)
      have hzero : MeasureTheory.waveFundSolMeasure t doubleBox = 0 :=
        measure_mono_null hsub (MeasureTheory.waveFundSolMeasure_compl_sphere_eq_zero ht.le)
      rw [truncatedWaveKernelMeasure_def, Measure.restrict_smul,
        Measure.restrict_eq_zero.mpr hzero, smul_zero]

/-- **Exact Kaiser–Bessel truncated kernel agreement on `doubleBox = [-2, 2]^3`.** For $b > 0$,
$\delta > 0$, $A \ge 2\sqrt{3} + \delta$, and all $t \in \mathbb{R}$,
`truncatedWaveKernelMeasure (kbWindow b δ) A t` agrees with `waveFundSolMeasure t` on
$[-2, 2]^3$. -/
theorem truncatedWaveKernelMeasure_restrict_doubleBox {b δ A : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hA : truncationHorizon δ ≤ A) (t : ℝ) :
    (truncatedWaveKernelMeasure (kbWindow b δ) A t).restrict doubleBox =
      (MeasureTheory.waveFundSolMeasure t).restrict doubleBox :=
  truncatedWaveKernelMeasure_restrict_doubleBox_of_eq_one
    (fun _ hr ↦ kbWindow_of_ge hδ hb.ne' hr) hA t

/-! ### Source spatial Fourier transform -/

private lemma continuous_sum_aux {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Continuous (f j)) : Continuous (fun x ↦ ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_sum_aux {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Integrable (f j) μ) : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_aux {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {μ : Measure X} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, Integrable (f j) μ) : ∫ x, (∑ j ∈ s, f j x) ∂μ = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := integrable_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha, integral_add hfa hfs,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert ha]

private lemma memLp_sum_aux {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ j ∈ s, MemLp (f j) p μ) : MemLp (fun x ↦ ∑ j ∈ s, f j x) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ j ∈ insert a s, f j x) = f a + fun x ↦ ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Spatial Fourier transform $S(k, t) = \sum_{j=1}^M \sigma_j(t) e^{i \langle k, y_j \rangle}$
of the point-source distribution. -/
def sourceSpatialFT (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) : ℂ :=
  ∑ j : Fin M, (σ j t : ℂ) * Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ))

/-- Definitional unfolding of `sourceSpatialFT`. -/
theorem sourceSpatialFT_def (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3)
    (t : ℝ) :
    sourceSpatialFT M y σ k t =
      ∑ j : Fin M, (σ j t : ℂ) * Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) := by rfl

/-- Triangle-inequality bound $\|S(k, t)\| \le \sum_{j=1}^M |\sigma_j(t)|$, uniform in $k$. -/
theorem norm_sourceSpatialFT_le (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (k : Space3) (t : ℝ) : ‖sourceSpatialFT M y σ k t‖ ≤ ∑ j : Fin M, |σ j t| := by
  rw [sourceSpatialFT_def]
  refine (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I ⟪k, y j⟫_ℝ
  rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Causal vanishing $S(k, t) = 0$ for $t \le 0$ for causal source signatures. -/
theorem sourceSpatialFT_eq_zero_of_nonpos {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t : ℝ} (ht : t ≤ 0) : sourceSpatialFT M y σ k t = 0 := by
  simp [sourceSpatialFT_def, hσ0 _ t ht]

/-- Continuity of $t \mapsto S(k, t)$ when every $\sigma_j$ is continuous. -/
theorem continuous_sourceSpatialFT {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) (k : Space3) :
    Continuous (sourceSpatialFT M y σ k) := by
  rw [funext (sourceSpatialFT_def M y σ k)]
  exact continuous_sum_aux Finset.univ fun j _ ↦
    (Complex.continuous_ofReal.comp (hσ j)).mul continuous_const

/-- Joint continuity of $(k, t) \mapsto S(k, t)$ when every $\sigma_j$ is continuous. -/
theorem continuous_uncurry_sourceSpatialFT {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) :
    Continuous (fun p : Space3 × ℝ ↦ sourceSpatialFT M y σ p.1 p.2) := by
  refine continuous_sum_aux Finset.univ fun j _ ↦ ?_
  exact (Complex.continuous_ofReal.comp ((hσ j).comp continuous_snd)).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.inner continuous_const))))

/-- Temporal $L^1(\mathbb{R})$ integrability of $t \mapsto S(k, t)$ for integrable $\sigma_j$. -/
theorem integrable_sourceSpatialFT {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Integrable (σ j) volume) (k : Space3) :
    Integrable (sourceSpatialFT M y σ k) volume := by
  rw [funext (sourceSpatialFT_def M y σ k)]
  exact integrable_sum_aux Finset.univ fun j _ ↦ (hσ j).ofReal.mul_const _

/-- Temporal $L^2(\mathbb{R})$ membership of $t \mapsto S(k, t)$ when $\sigma_j \in L^2$. -/
theorem memLp_two_sourceSpatialFT {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, MemLp (σ j) 2 volume) (k : Space3) :
    MemLp (sourceSpatialFT M y σ k) 2 volume := by
  rw [funext (sourceSpatialFT_def M y σ k)]
  exact memLp_sum_aux Finset.univ fun j _ ↦ ((hσ j).ofReal (K := ℂ)).mul_const _

/-- Temporal 1D forward Fourier transform of `sourceSpatialFT`. -/
theorem forwardFourier1D_sourceSpatialFT {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Integrable (σ j) volume) (k : Space3) (ξ : ℝ) :
    forwardFourier1D (sourceSpatialFT M y σ k) ξ =
      ∑ j : Fin M, forwardFourier1D (fun t ↦ (σ j t : ℂ)) ξ *
        Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) := by
  rw [forwardFourier1D_def]
  have hfn : (fun t : ℝ ↦ sourceSpatialFT M y σ k t * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ∑ j : Fin M, ((σ j t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) *
        Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) := by
    ext t; rw [sourceSpatialFT_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun t : ℝ ↦ ((σ j t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) *
        Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ))) volume := fun j _ ↦ by
    have hb : Integrable (fun t : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) * (σ j t : ℂ)) volume := by
      refine Integrable.bdd_mul (c := 1) (hσ j).ofReal
        (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
      rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    exact (hb.congr (ae_of_all _ fun t ↦ mul_comm _ _)).mul_const _
  rw [hfn, integral_sum_aux Finset.univ hint]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, forwardFourier1D_def]

/-- Uniform bound $\|\widehat{S}(k, \xi)\| \le \sum_{j=1}^M \|\widehat{\sigma}_j(\xi)\|$. -/
theorem norm_forwardFourier1D_sourceSpatialFT_le {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Integrable (σ j) volume) (k : Space3) (ξ : ℝ) :
    ‖forwardFourier1D (sourceSpatialFT M y σ k) ξ‖ ≤
      ∑ j : Fin M, ‖forwardFourier1D (fun t ↦ (σ j t : ℂ)) ξ‖ := by
  rw [forwardFourier1D_sourceSpatialFT y hσ k ξ]
  refine (norm_sum_le Finset.univ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I ⟪k, y j⟫_ℝ
  rw [norm_mul, hexp, mul_one]

/-! ### Neighbor set, local potential, and sparse local evaluation matrix -/

/-- Neighbor source index set $\mathcal{N}_\delta(x) = \{j \mid 0 < \|x - y_j\| < \delta\}$,
excluding self-interactions $x = y_j$. -/
def neighborSet (M : ℕ) (y : Fin M → Space3) (δ : ℝ) (x : Space3) : Finset (Fin M) :=
  let _ : DecidablePred (fun j : Fin M ↦ 0 < ‖x - y j‖ ∧ ‖x - y j‖ < δ) := Classical.decPred _
  Finset.univ.filter fun j ↦ 0 < ‖x - y j‖ ∧ ‖x - y j‖ < δ

/-- Definitional unfolding of `neighborSet`. -/
theorem neighborSet_def (M : ℕ) (y : Fin M → Space3) (δ : ℝ) (x : Space3) :
    neighborSet M y δ x = @Finset.filter (Fin M) (fun j ↦ 0 < ‖x - y j‖ ∧ ‖x - y j‖ < δ)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `neighborSet`. -/
@[simp, grind =]
theorem mem_neighborSet_iff {M : ℕ} {y : Fin M → Space3} {δ : ℝ} {x : Space3} {j : Fin M} :
    j ∈ neighborSet M y δ x ↔ 0 < ‖x - y j‖ ∧ ‖x - y j‖ < δ := by
  rw [neighborSet_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) Finset.univ j |>.trans (by simp)

/-- Every index $j \in \mathcal{N}_\delta(x)$ satisfies $x \ne y_j$. -/
theorem ne_of_mem_neighborSet {M : ℕ} {y : Fin M → Space3} {δ : ℝ} {x : Space3} {j : Fin M}
    (hj : j ∈ neighborSet M y δ x) : x ≠ y j :=
  sub_ne_zero.mp (norm_pos_iff.mp (mem_neighborSet_iff.mp hj).1)

/-- For $\delta \le 0$, `neighborSet M y δ x` is empty. -/
theorem neighborSet_of_nonpos {M : ℕ} (y : Fin M → Space3) {δ : ℝ} (hδ : δ ≤ 0) (x : Space3) :
    neighborSet M y δ x = ∅ := by
  ext j; simp only [mem_neighborSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro hpos hlt; linarith

/-- Local part $u_l(x, t) = \sum_{j \in \mathcal{N}_\delta(x)}
\frac{\sigma_j(t - \|x - y_j\|)[1 - \phi(\|x - y_j\|)]}{4\pi \|x - y_j\|}$ of the potential. -/
def localPotential (φ : ℝ → ℝ) (δ : ℝ) (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (x : Space3) (t : ℝ) : ℝ :=
  ∑ j ∈ neighborSet M y δ x,
    σ j (t - ‖x - y j‖) * (1 - φ ‖x - y j‖) / (4 * Real.pi * ‖x - y j‖)

/-- Definitional unfolding of `localPotential`. -/
theorem localPotential_def (φ : ℝ → ℝ) (δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    localPotential φ δ M y σ x t =
      ∑ j ∈ neighborSet M y δ x,
        σ j (t - ‖x - y j‖) * (1 - φ ‖x - y j‖) / (4 * Real.pi * ‖x - y j‖) := by rfl

/-- Causal vanishing of `localPotential` for $t \le 0$ for causal source signatures. -/
theorem localPotential_eq_zero_of_nonpos_time (φ : ℝ → ℝ) (δ : ℝ) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (x : Space3) {t : ℝ} (ht : t ≤ 0) : localPotential φ δ M y σ x t = 0 := by
  rw [localPotential_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hσ0 j (t - ‖x - y j‖) (by linarith [norm_nonneg (x - y j)]), zero_mul, zero_div]

/-- Whenever $\phi(r) = 1$ for $r \ge \delta$, `localPotential` agrees with the sum over `Fin M`. -/
theorem localPotential_eq_sum_univ {φ : ℝ → ℝ} {δ : ℝ} (hφ1 : ∀ r : ℝ, δ ≤ r → φ r = 1)
    (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    localPotential φ δ M y σ x t =
      ∑ j : Fin M, σ j (t - ‖x - y j‖) * (1 - φ ‖x - y j‖) / (4 * Real.pi * ‖x - y j‖) := by
  rw [localPotential_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborSet_iff] at hj
  rcases (norm_nonneg (x - y j)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · simp [hφ1 _ (not_lt.mp fun hlt ↦ hj ⟨hpos, hlt⟩)]

/-- Precomputed sparse local weight matrix $Q \in \mathbb{R}^{N_x \times M}$ with entries
$Q_{ij} = \frac{1 - \phi(\|x_i - y_j\|)}{4\pi \|x_i - y_j\|}$ on $\mathcal{N}_\delta(x_i)$. -/
def localWeightMatrix (φ : ℝ → ℝ) (δ : ℝ) {Nx M : ℕ} (xTarget : Fin Nx → Space3)
    (y : Fin M → Space3) : Matrix (Fin Nx) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if j ∈ neighborSet M y δ (xTarget i) then
      (1 - φ ‖xTarget i - y j‖) / (4 * Real.pi * ‖xTarget i - y j‖)
    else 0

/-- Definitional unfolding of `localWeightMatrix`. -/
theorem localWeightMatrix_def (φ : ℝ → ℝ) (δ : ℝ) {Nx M : ℕ} (xTarget : Fin Nx → Space3)
    (y : Fin M → Space3) :
    localWeightMatrix φ δ xTarget y = Matrix.of fun i j ↦
      if j ∈ neighborSet M y δ (xTarget i) then
        (1 - φ ‖xTarget i - y j‖) / (4 * Real.pi * ‖xTarget i - y j‖)
      else 0 := by rfl

/-- Entrywise evaluation of `localWeightMatrix`. -/
@[simp, grind =]
theorem localWeightMatrix_apply (φ : ℝ → ℝ) (δ : ℝ) {Nx M : ℕ} (xTarget : Fin Nx → Space3)
    (y : Fin M → Space3) (i : Fin Nx) (j : Fin M) :
    localWeightMatrix φ δ xTarget y i j =
      if j ∈ neighborSet M y δ (xTarget i) then
        (1 - φ ‖xTarget i - y j‖) / (4 * Real.pi * ‖xTarget i - y j‖)
      else 0 := by rfl

/-- Formula for `localWeightMatrix` on a neighboring source $j \in \mathcal{N}_\delta(x_i)$. -/
theorem localWeightMatrix_of_mem_neighborSet (φ : ℝ → ℝ) {δ : ℝ} {Nx M : ℕ}
    {xTarget : Fin Nx → Space3} {y : Fin M → Space3} {i : Fin Nx} {j : Fin M}
    (hj : j ∈ neighborSet M y δ (xTarget i)) :
    localWeightMatrix φ δ xTarget y i j =
      (1 - φ ‖xTarget i - y j‖) / (4 * Real.pi * ‖xTarget i - y j‖) := by
  simp [localWeightMatrix_apply, hj]

/-- `localWeightMatrix` vanishes outside `neighborSet M y δ (xTarget i)`. -/
theorem localWeightMatrix_eq_zero_of_notMem (φ : ℝ → ℝ) {δ : ℝ} {Nx M : ℕ}
    {xTarget : Fin Nx → Space3} {y : Fin M → Space3} {i : Fin Nx} {j : Fin M}
    (hj : j ∉ neighborSet M y δ (xTarget i)) : localWeightMatrix φ δ xTarget y i j = 0 := by
  simp [localWeightMatrix_apply, hj]

/-- Sparse neighbor-sum evaluation $u_l(x_i, t) = \sum_{j \in \mathcal{N}_\delta(x_i)}
\sigma_j(t - r_{ij})\,Q_{ij}$ at target $x_i$. -/
theorem localPotential_eq_sum_neighborSet_localWeightMatrix (φ : ℝ → ℝ) (δ : ℝ) {Nx M : ℕ}
    (xTarget : Fin Nx → Space3) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (i : Fin Nx) (t : ℝ) :
    localPotential φ δ M y σ (xTarget i) t =
      ∑ j ∈ neighborSet M y δ (xTarget i),
        σ j (t - ‖xTarget i - y j‖) * localWeightMatrix φ δ xTarget y i j := by
  rw [localPotential_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [localWeightMatrix_of_mem_neighborSet φ hj, mul_div_assoc]

/-- Full-row dot-product evaluation $u_l(x_i, t) = \sum_{j=1}^M \sigma_j(t - r_{ij})\,Q_{ij}$. -/
theorem localPotential_eq_sum_univ_localWeightMatrix (φ : ℝ → ℝ) (δ : ℝ) {Nx M : ℕ}
    (xTarget : Fin Nx → Space3) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (i : Fin Nx) (t : ℝ) :
    localPotential φ δ M y σ (xTarget i) t =
      ∑ j : Fin M, σ j (t - ‖xTarget i - y j‖) * localWeightMatrix φ δ xTarget y i j := by
  rw [localPotential_eq_sum_neighborSet_localWeightMatrix]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [localWeightMatrix_eq_zero_of_notMem φ hj, mul_zero]

/-- Row sparsity bound: row $i$ of `localWeightMatrix` has at most $|\mathcal{N}_\delta(x_i)|$
nonzero entries. -/
theorem card_filter_localWeightMatrix_ne_zero_le (φ : ℝ → ℝ) (δ : ℝ) {Nx M : ℕ}
    (xTarget : Fin Nx → Space3) (y : Fin M → Space3) (i : Fin Nx) :
    (Finset.univ.filter fun j : Fin M ↦ localWeightMatrix φ δ xTarget y i j ≠ 0).card ≤
      (neighborSet M y δ (xTarget i)).card := by
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  by_contra hnot; exact hj.2 (localWeightMatrix_eq_zero_of_notMem φ hnot)

/-- Euclidean volume of an open ball of radius $\delta \ge 0$ in $\mathbb{R}^3$. -/
theorem volume_real_ball_Space3 (x : Space3) {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureTheory.volume.real (Metric.ball x δ) = 4 * Real.pi * δ ^ 3 / 3 := by
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three x δ,
    ← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (pow_nonneg hδ 3),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Quasi-uniform ball-to-box volume ratio $\mathrm{vol}(B(x, \delta)) / \mathrm{vol}(B) =
(4\pi \delta^3 / 3) / 8$ for $\delta \ge 0$ on $B = [-1, 1]^3$. -/
theorem volume_real_ball_div_compBox (x : Space3) {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureTheory.volume.real (Metric.ball x δ) / MeasureTheory.volume.real compBox =
      (4 * Real.pi * δ ^ 3 / 3) / 8 := by
  rw [volume_real_ball_Space3 x hδ, volume_real_compBox]

/-! ### Smoothly extended radial history kernel, global continuity, compact support, and split -/

/-- Radially truncated history kernel $\frac{\phi(r)\,\phi(A - r)}{4\pi r}$, continuously extended
at $r = 0$ by $\frac{\phi'_+(0)\,\phi(A)}{4\pi}$ via the right derivative on $[0, \infty)$. -/
def historyKernelRatio (φ : ℝ → ℝ) (A r : ℝ) : ℝ :=
  if r = 0 then derivWithin φ (Set.Ici 0) 0 * φ A / (4 * Real.pi)
  else φ r * φ (A - r) / (4 * Real.pi * r)

/-- Definitional unfolding of `historyKernelRatio`. -/
theorem historyKernelRatio_def (φ : ℝ → ℝ) (A r : ℝ) :
    historyKernelRatio φ A r =
      if r = 0 then derivWithin φ (Set.Ici 0) 0 * φ A / (4 * Real.pi)
      else φ r * φ (A - r) / (4 * Real.pi * r) := by rfl

/-- Origin value of `historyKernelRatio`. -/
@[simp, grind =]
theorem historyKernelRatio_zero (φ : ℝ → ℝ) (A : ℝ) :
    historyKernelRatio φ A 0 = derivWithin φ (Set.Ici 0) 0 * φ A / (4 * Real.pi) := by
  simp [historyKernelRatio]

/-- Away from $r = 0$, `historyKernelRatio φ A r` equals $\phi(r)\,\phi(A - r) / (4\pi r)$. -/
theorem historyKernelRatio_of_ne_zero (φ : ℝ → ℝ) (A : ℝ) {r : ℝ} (hr : r ≠ 0) :
    historyKernelRatio φ A r = φ r * φ (A - r) / (4 * Real.pi * r) := by
  simp [historyKernelRatio, hr]

/-- For $A > 0$ and causal window $\phi$, `historyKernelRatio φ A r` vanishes for $r \ge A$. -/
theorem historyKernelRatio_eq_zero_of_ge {φ : ℝ → ℝ} {A r : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) (hr : A ≤ r) : historyKernelRatio φ A r = 0 := by
  rw [historyKernelRatio_of_ne_zero φ A (hA.trans_le hr).ne', hφ0 (A - r) (by linarith),
    mul_zero, zero_div]

/-- Right-hand derivative of `kbWindow b δ` at $0$ on $[0, \infty)$ for $\delta > 0$. -/
theorem hasDerivWithinAt_kbWindow_zero {b δ : ℝ} (hδ : 0 < δ) :
    HasDerivWithinAt (kbWindow b δ) (kbWindowDeriv b δ 0) (Set.Ici 0) 0 := by
  let g : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, kbWindowSmoothCore b δ τ
  have hcont : Continuous (kbWindowSmoothCore b δ) := (contDiff_kbWindowSmoothCore b δ).continuous
  have hg_deriv : HasDerivAt g (kbWindowSmoothCore b δ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hev : kbWindow b δ =ᶠ[𝓝[Set.Ici 0] 0] g := by
    filter_upwards [Ico_mem_nhdsGE hδ] with t ht
    simp only [kbWindow_def, g]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hτ
    exact kbWindowDeriv_eq_smoothCore_on_Icc hδ
      ⟨(Set.mem_Icc.mp hτ).1, (Set.mem_Icc.mp hτ).2.trans ht.2.le⟩
  rw [kbWindowDeriv_eq_smoothCore_on_Icc hδ ⟨le_rfl, hδ.le⟩]
  exact hg_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [kbWindow_def, g])

/-- Evaluation of `derivWithin (kbWindow b δ) (Set.Ici 0) 0` for $\delta > 0$. -/
@[simp, grind =]
theorem derivWithin_kbWindow_zero {b δ : ℝ} (hδ : 0 < δ) :
    derivWithin (kbWindow b δ) (Set.Ici 0) 0 = kbWindowDeriv b δ 0 :=
  (hasDerivWithinAt_kbWindow_zero hδ).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Closed form $\phi'_+(0) = b / (\delta \sinh b)$ of the right derivative of `kbWindow` at $0$. -/
theorem derivWithin_kbWindow_zero_eq_div {b δ : ℝ} (hδ : 0 < δ) :
    derivWithin (kbWindow b δ) (Set.Ici 0) 0 = b / (δ * Real.sinh b) := by
  rw [derivWithin_kbWindow_zero hδ, kbWindowDeriv_zero_left hδ]

/-- Continuity of `historyKernelRatio φ A` on $[0, \infty)$ when $\phi$ is continuous with
$\phi(0) = 0$ and a right derivative at $0$. -/
theorem continuousOn_historyKernelRatio {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ0 : φ 0 = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0) (A : ℝ) :
    ContinuousOn (historyKernelRatio φ A) (Set.Ici 0) := by
  classical
  have hupd : historyKernelRatio φ A =
      Function.update (fun r : ℝ ↦ slope φ 0 r * φ (A - r) / (4 * Real.pi)) 0
        (derivWithin φ (Set.Ici 0) 0 * φ A / (4 * Real.pi)) := by
    ext r; rcases eq_or_ne r 0 with rfl | hr
    · simp [historyKernelRatio]
    · simp only [historyKernelRatio_of_ne_zero φ A hr, Function.update_of_ne hr,
        slope_def_field, hφ0, sub_zero]
      field_simp [hr, Real.pi_ne_zero]
  intro r _; rcases eq_or_ne r 0 with rfl | hr_ne
  · rw [hupd, continuousWithinAt_update_same]
    have hca : ContinuousAt (fun s : ℝ ↦ φ (A - s)) 0 :=
      (by fun_prop : Continuous fun s : ℝ ↦ φ (A - s)).continuousAt
    exact ((hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv).mul
      (by simpa using hca.tendsto.mono_left nhdsWithin_le_nhds)).div_const (4 * Real.pi)
  · have hca : ContinuousAt (fun s : ℝ ↦ φ s * φ (A - s) / (4 * Real.pi * s)) r :=
      ((hφ_cont.mul (hφ_cont.comp (continuous_const.sub continuous_id))).continuousAt).div
        (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by positivity) hr_ne)
    exact (hca.congr ((eventually_ne_nhds hr_ne).mono
      fun _ hs ↦ (historyKernelRatio_of_ne_zero φ A hs).symm)).continuousWithinAt

/-- Continuity of `historyKernelRatio (kbWindow b δ) A` on $[0, \infty)$ for $\delta > 0$. -/
theorem continuousOn_kbHistoryKernelRatio (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ContinuousOn (historyKernelRatio (kbWindow b δ) A) (Set.Ici 0) :=
  continuousOn_historyKernelRatio (continuous_kbWindow b δ) (kbWindow_of_nonpos le_rfl)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) A

/-- History part $u_h(x, t) = \sum_{j=1}^M \sigma_j(t - \|x - y_j\|)\,K_A(\|x - y_j\|)$ of the
windowed potential decomposition, continuous across all source points $x = y_j$. -/
def historyPotential (φ : ℝ → ℝ) (A : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) : ℝ :=
  ∑ j : Fin M, σ j (t - ‖x - y j‖) * historyKernelRatio φ A ‖x - y j‖

/-- Definitional unfolding of `historyPotential`. -/
theorem historyPotential_def (φ : ℝ → ℝ) (A : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (x : Space3) (t : ℝ) :
    historyPotential φ A M y σ x t =
      ∑ j : Fin M, σ j (t - ‖x - y j‖) * historyKernelRatio φ A ‖x - y j‖ := by rfl

/-- Causal vanishing of `historyPotential` for $t \le 0$ for causal source signatures. -/
theorem historyPotential_eq_zero_of_nonpos_time (φ : ℝ → ℝ) (A : ℝ) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (x : Space3) {t : ℝ} (ht : t ≤ 0) : historyPotential φ A M y σ x t = 0 := by
  rw [historyPotential_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hσ0 j (t - ‖x - y j‖) (by linarith [norm_nonneg (x - y j)]), zero_mul]

/-- Joint space-time continuity of `(x, t) ↦ historyPotential φ A M y σ x t`. -/
theorem continuous_uncurry_historyPotential {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ0 : φ 0 = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0) (A : ℝ)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) :
    Continuous (fun p : Space3 × ℝ ↦ historyPotential φ A M y σ p.1 p.2) := by
  have hk := continuousOn_historyKernelRatio hφ_cont hφ0 hφ_deriv A
  refine continuous_sum_aux Finset.univ fun j _ ↦ ?_
  have hnorm : Continuous fun p : Space3 × ℝ ↦ ‖p.1 - y j‖ :=
    continuous_norm.comp (continuous_fst.sub continuous_const)
  exact ((hσ j).comp (continuous_snd.sub hnorm)).mul
    (hk.comp_continuous hnorm fun p ↦ norm_nonneg (p.1 - y j))

/-- Global spatial continuity of `x ↦ historyPotential φ A M y σ x t` on $\mathbb{R}^3$. -/
theorem continuous_historyPotential {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ0 : φ 0 = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0) (A : ℝ)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (t : ℝ) : Continuous (fun x : Space3 ↦ historyPotential φ A M y σ x t) :=
  (continuous_uncurry_historyPotential hφ_cont hφ0 hφ_deriv A y hσ).comp
    (continuous_id.prodMk continuous_const)

/-- Global spatial continuity of the Kaiser–Bessel history potential on $\mathbb{R}^3$. -/
theorem continuous_kbHistoryPotential (b : ℝ) {δ : ℝ} (hδ : 0 < δ) (A : ℝ)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (t : ℝ) : Continuous (fun x : Space3 ↦ historyPotential (kbWindow b δ) A M y σ x t) :=
  continuous_historyPotential (continuous_kbWindow b δ) (kbWindow_of_nonpos le_rfl)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) A y hσ t

/-- Closed cubical support box $[-A - 1, A + 1]^3 \subset \mathbb{R}^3$ of `historyPotential`. -/
def historySupportBox (A : ℝ) : Set Space3 :=
  {x : Space3 | ∀ i : Fin 3, x i ∈ Set.Icc (-(A + 1)) (A + 1)}

/-- Definitional unfolding of `historySupportBox`. -/
theorem historySupportBox_def (A : ℝ) :
    historySupportBox A = {x : Space3 | ∀ i : Fin 3, x i ∈ Set.Icc (-(A + 1)) (A + 1)} := by rfl

/-- Membership characterization for `historySupportBox`. -/
@[simp, grind =]
theorem mem_historySupportBox_iff {A : ℝ} {x : Space3} :
    x ∈ historySupportBox A ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-(A + 1)) (A + 1) := by rfl

/-- Open interior cubical box $(-A - 1, A + 1)^3 = \{x \in \mathbb{R}^3 \mid \forall i,\,
|x_i| < A + 1\}$. -/
def historySupportOpenBox (A : ℝ) : Set Space3 := {x : Space3 | ∀ i : Fin 3, |x i| < A + 1}

/-- Definitional unfolding of `historySupportOpenBox`. -/
theorem historySupportOpenBox_def (A : ℝ) :
    historySupportOpenBox A = {x : Space3 | ∀ i : Fin 3, |x i| < A + 1} := by rfl

/-- Membership characterization for `historySupportOpenBox`. -/
@[simp, grind =]
theorem mem_historySupportOpenBox_iff {A : ℝ} {x : Space3} :
    x ∈ historySupportOpenBox A ↔ ∀ i : Fin 3, |x i| < A + 1 := by rfl

/-- `historySupportOpenBox A` is open in $\mathbb{R}^3$. -/
theorem isOpen_historySupportOpenBox (A : ℝ) : IsOpen (historySupportOpenBox A) := by
  have heq : historySupportOpenBox A = ⋂ i : Fin 3, {x : Space3 | |x i| < A + 1} := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const

/-- `historySupportOpenBox A` is contained in `historySupportBox A`. -/
theorem historySupportOpenBox_subset_historySupportBox (A : ℝ) :
    historySupportOpenBox A ⊆ historySupportBox A :=
  fun _ hx i ↦ abs_le.mp ((mem_historySupportOpenBox_iff.mp hx) i).le

/-- `historySupportBox A` is compact in $\mathbb{R}^3$. -/
theorem isCompact_historySupportBox (A : ℝ) : IsCompact (historySupportBox A) := by
  have heq : historySupportBox A = (WithLp.toLp 2 : (Fin 3 → ℝ) → Space3) ''
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-(A + 1)) (A + 1)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ (mem_historySupportBox_iff.mp hx) i, rfl⟩,
      fun ⟨z, hz, hzx⟩ ↦ mem_historySupportBox_iff.mpr fun i ↦ hzx ▸ hz i (Set.mem_univ i)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ : Fin 3 ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- `historySupportBox A` is closed in $\mathbb{R}^3$. -/
theorem isClosed_historySupportBox (A : ℝ) : IsClosed (historySupportBox A) :=
  (isCompact_historySupportBox A).isClosed

/-- **Exterior coordinate vanishing of `historyPotential`.** For $A > 0$, causal $\phi$, and
$y_j \in [-1, 1]^3$, `historyPotential` vanishes whenever $\exists i,\, A + 1 \le |x_i|$. -/
theorem historyPotential_eq_zero_of_coord_ge {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    (σ : Fin M → ℝ → ℝ) {x : Space3} (hx : ∃ i : Fin 3, A + 1 ≤ |x i|) (t : ℝ) :
    historyPotential φ A M y σ x t = 0 := by
  obtain ⟨i, hi⟩ := hx; rw [historyPotential_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hyi : |y j i| ≤ 1 := abs_le.mpr ((mem_compBox_iff.mp (hy j)) i)
  have hcoord_le : |x i - y j i| ≤ ‖x - y j‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y j) i
  have htri := abs_sub_abs_le_abs_sub (x i) (y j i)
  rw [historyKernelRatio_eq_zero_of_ge hA hφ0 (by linarith), mul_zero]

/-- Strict support of `historyPotential` lies inside `historySupportOpenBox A`. -/
theorem support_historyPotential_subset_openBox {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    (σ : Fin M → ℝ → ℝ) (t : ℝ) :
    Function.support (fun x : Space3 ↦ historyPotential φ A M y σ x t) ⊆
      historySupportOpenBox A := by
  intro x hx; rw [Function.mem_support] at hx; rw [mem_historySupportOpenBox_iff]
  by_contra hnot; push Not at hnot
  exact hx (historyPotential_eq_zero_of_coord_ge hA hφ0 hy σ hnot t)

/-- Topological support `tsupport` of `historyPotential` lies in `historySupportBox A`. -/
theorem tsupport_historyPotential_subset {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    (σ : Fin M → ℝ → ℝ) (t : ℝ) :
    tsupport (fun x : Space3 ↦ historyPotential φ A M y σ x t) ⊆ historySupportBox A :=
  closure_minimal
    ((support_historyPotential_subset_openBox hA hφ0 hy σ t).trans
      (historySupportOpenBox_subset_historySupportBox A))
    (isClosed_historySupportBox A)

/-- Compact spatial support of `historyPotential` for arbitrary $y_j \in \mathbb{R}^3$. -/
theorem hasCompactSupport_historyPotential {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (t : ℝ) :
    HasCompactSupport (fun x : Space3 ↦ historyPotential φ A M y σ x t) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Metric.closedBall (0 : Space3) (A + ∑ j : Fin M, ‖y j‖))
    (isCompact_closedBall (0 : Space3) _) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [mem_closedBall_zero_iff]
  by_contra hgt; push Not at hgt; refine hx ?_
  rw [historyPotential_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hyj := Finset.single_le_sum (fun i _ ↦ norm_nonneg (y i)) (Finset.mem_univ j)
  have htri := norm_sub_norm_le x (y j)
  rw [historyKernelRatio_eq_zero_of_ge hA hφ0 (by linarith), mul_zero]

/-- Spatial $L^1(\mathbb{R}^3)$ integrability of continuous `historyPotential`. -/
theorem integrable_historyPotential {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) {t : ℝ}
    (hcont : Continuous (fun x : Space3 ↦ historyPotential φ A M y σ x t)) :
    Integrable (fun x : Space3 ↦ historyPotential φ A M y σ x t) volume :=
  hcont.integrable_of_hasCompactSupport (hasCompactSupport_historyPotential hA hφ0 M y σ t)

/-- Spatial $L^2(\mathbb{R}^3)$ membership of continuous `historyPotential`. -/
theorem memLp_two_historyPotential {φ : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) {t : ℝ}
    (hcont : Continuous (fun x : Space3 ↦ historyPotential φ A M y σ x t)) :
    MemLp (fun x : Space3 ↦ historyPotential φ A M y σ x t) 2 volume :=
  hcont.memLp_of_hasCompactSupport (hasCompactSupport_historyPotential hA hφ0 M y σ t)

/-- Spatial $L^1(\mathbb{R}^3)$ integrability of the Kaiser–Bessel history potential. -/
theorem integrable_kbHistoryPotential (b : ℝ) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (t : ℝ) : Integrable (fun x : Space3 ↦ historyPotential (kbWindow b δ) A M y σ x t) volume :=
  integrable_historyPotential hA (fun _ hs ↦ kbWindow_of_nonpos hs) y σ
    (continuous_kbHistoryPotential b hδ A y hσ t)

/-- Spatial $L^2(\mathbb{R}^3)$ membership of the Kaiser–Bessel history potential. -/
theorem memLp_two_kbHistoryPotential (b : ℝ) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (t : ℝ) : MemLp (fun x : Space3 ↦ historyPotential (kbWindow b δ) A M y σ x t) 2 volume :=
  memLp_two_historyPotential hA (fun _ hs ↦ kbWindow_of_nonpos hs) y σ
    (continuous_kbHistoryPotential b hδ A y hσ t)

/-- **Exact windowed potential decomposition $u_l + u_h = u$ on `compBox = [-1, 1]^3`.** -/
theorem localPotential_add_historyPotential_eq_retardedPotential {φ : ℝ → ℝ} {δ A : ℝ}
    (hφ1 : ∀ r : ℝ, δ ≤ r → φ r = 1) (hA : truncationHorizon δ ≤ A)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    (σ : Fin M → ℝ → ℝ) {x : Space3} (hx : x ∈ compBox) (hne : ∀ j : Fin M, x ≠ y j) (t : ℝ) :
    localPotential φ δ M y σ x t + historyPotential φ A M y σ x t =
      retardedPotential M y σ x t := by
  rw [localPotential_eq_sum_univ hφ1, historyPotential_def, retardedPotential_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr_ne : ‖x - y j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne j))
  have hr_le := norm_sub_le_two_sqrt_three_of_mem_compBox hx (hy j)
  have hge : δ ≤ A - ‖x - y j‖ := by rw [truncationHorizon_def] at hA; linarith
  rw [historyKernelRatio_of_ne_zero φ A hr_ne, hφ1 (A - ‖x - y j‖) hge, mul_one]; ring

/-- **Exact Kaiser–Bessel potential splitting $u_l + u_h = u$ on `compBox = [-1, 1]^3`.** -/
theorem kbLocalPotential_add_kbHistoryPotential_eq_retardedPotential {b δ A : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) (hA : truncationHorizon δ ≤ A)
    {M : ℕ} {y : Fin M → Space3} (hy : ∀ j : Fin M, y j ∈ compBox)
    (σ : Fin M → ℝ → ℝ) {x : Space3} (hx : x ∈ compBox) (hne : ∀ j : Fin M, x ≠ y j) (t : ℝ) :
    localPotential (kbWindow b δ) δ M y σ x t +
        historyPotential (kbWindow b δ) A M y σ x t =
      retardedPotential M y σ x t :=
  localPotential_add_historyPotential_eq_retardedPotential
    (fun _ hr ↦ kbWindow_of_ge hδ hb.ne' hr) hA hy σ hx hne t

/-! ### History Fourier coefficients and exact 3D spatial Fourier transform -/

/-- Spectral history coefficient
$\alpha(k, t) = \int_{t - A}^t (t - \tau)\,\mathrm{sinc}(\|k\|(t - \tau))\,S(k, \tau)\,
\phi(t - \tau)\,\phi(A - t + \tau)\,d\tau$. -/
def historyFourierCoeff (φ : ℝ → ℝ) (A : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) : ℂ :=
  ∫ τ in (t - A)..t,
    (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
      (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)

/-- Definitional unfolding of `historyFourierCoeff`. -/
theorem historyFourierCoeff_def (φ : ℝ → ℝ) (A : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    historyFourierCoeff φ A M y σ k t =
      ∫ τ in (t - A)..t,
        (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
          (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ) := by rfl

/-- Causal vanishing $\alpha(k, t) = 0$ for $t \le 0$ when $A \ge 0$ and all source signatures
vanish on $(-\infty, 0]$. -/
theorem historyFourierCoeff_eq_zero_of_nonpos_time (φ : ℝ → ℝ) {A : ℝ} (hA : 0 ≤ A) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t : ℝ} (ht : t ≤ 0) :
    historyFourierCoeff φ A M y σ k t = 0 := by
  rw [historyFourierCoeff_def]
  have hcongr : ∫ τ in (t - A)..t,
        (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
          (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ) =
      ∫ _ in (t - A)..t, (0 : ℂ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by linarith : t - A ≤ t)] at hτ
    simp [sourceSpatialFT_eq_zero_of_nonpos y hσ0 k ((Set.mem_Icc.mp hτ).2.trans ht)]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Change-of-variables representation $r = t - \tau$:
$\alpha(k, t) = \int_0^A K(\|k\|, r)\,S(k, t - r)\,\phi(r)\,\phi(A - r)\,dr$. -/
theorem historyFourierCoeff_eq_integral_zero_to_A (φ : ℝ → ℝ) (A : ℝ) (M : ℕ)
    (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    historyFourierCoeff φ A M y σ k t =
      ∫ r in (0 : ℝ)..A,
        (waveSinKernel ‖k‖ r : ℂ) * sourceSpatialFT M y σ k (t - r) *
          (φ r : ℂ) * (φ (A - r) : ℂ) := by
  rw [historyFourierCoeff_def]
  let G : ℝ → ℂ := fun r ↦
    (waveSinKernel ‖k‖ r : ℂ) * sourceSpatialFT M y σ k (t - r) * (φ r : ℂ) * (φ (A - r) : ℂ)
  have hsub := intervalIntegral.integral_comp_sub_left G t (a := t - A) (b := t)
  simp only [sub_self, sub_sub_cancel] at hsub
  refine Eq.trans ?_ hsub
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  dsimp only [G]
  rw [show t - (t - τ) = τ by ring, show A - (t - τ) = A - t + τ by ring]

/-- Equivalence of the finite-horizon integral $[t - A, t]$ with $[0, t]$ when $t \ge 0$,
$\phi(s) = 0$ for $s \le 0$, and $\sigma_j(s) = 0$ for $s \le 0$. -/
theorem historyFourierCoeff_eq_integral_zero_to_t {φ : ℝ → ℝ} (A : ℝ) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hφ0 : ∀ s ≤ 0, φ s = 0) (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t : ℝ} (ht : 0 ≤ t) :
    historyFourierCoeff φ A M y σ k t =
      ∫ τ in (0 : ℝ)..t,
        (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
          (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ) := by
  let F : ℝ → ℂ := fun τ ↦
    (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
      (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)
  have hF_nonpos : ∀ τ ≤ 0, F τ = 0 := fun τ hτ ↦ by
    simp [F, sourceSpatialFT_eq_zero_of_nonpos y hσ0 k hτ]
  have hF_le_sub : ∀ τ ≤ t - A, F τ = 0 := fun τ hτ ↦ by
    simp [F, hφ0 (A - t + τ) (by linarith)]
  rw [historyFourierCoeff_def]
  change ∫ τ in (t - A)..t, F τ = ∫ τ in (0 : ℝ)..t, F τ
  rcases le_or_gt (t - A) t with hle | hgt
  · rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le ht,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext τ
    by_cases h1 : τ ∈ Set.Ioc (t - A) t <;> by_cases h2 : τ ∈ Set.Ioc 0 t
    · simp [h1, h2]
    · simp [h1, h2, hF_nonpos τ (not_lt.mp fun hpos ↦ h2 ⟨hpos, (Set.mem_Ioc.mp h1).2⟩)]
    · simp [h1, h2, hF_le_sub τ (not_lt.mp fun hpos ↦ h1 ⟨hpos, (Set.mem_Ioc.mp h2).2⟩)]
    · simp [h1, h2]
  · rw [intervalIntegral.integral_of_ge hgt.le, intervalIntegral.integral_of_le ht,
      setIntegral_eq_zero_of_forall_eq_zero
        (fun τ hτ ↦ hF_le_sub τ (Set.mem_Ioc.mp hτ).2),
      setIntegral_eq_zero_of_forall_eq_zero
        (fun τ hτ ↦ hF_le_sub τ ((Set.mem_Ioc.mp hτ).2.trans hgt.le)), neg_zero]

/-- Equivalence of `historyFourierCoeff` with the whole-line integral over $\mathbb{R}$ when
$A \ge 0$ and $\phi(s) = 0$ for $s \le 0$. -/
theorem historyFourierCoeff_eq_integral_univ {φ : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hφ0 : ∀ s ≤ 0, φ s = 0) (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ)
    (k : Space3) (t : ℝ) :
    historyFourierCoeff φ A M y σ k t =
      ∫ τ : ℝ,
        (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
          (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ) := by
  rw [historyFourierCoeff_def, intervalIntegral.integral_of_le (by linarith : t - A ≤ t)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hτ
  rcases hτ with hle | hgt
  · simp [hφ0 (A - t + τ) (by linarith)]
  · simp [hφ0 (t - τ) (by linarith)]

private lemma continuous_historyChi {φ : ℝ → ℝ} (A : ℝ) (hφ_cont : Continuous φ)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (k : Space3) (t : ℝ) :
    Continuous (fun τ : ℝ ↦
      sourceSpatialFT M y σ k τ * (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) :=
  ((continuous_sourceSpatialFT y hσ k).mul
    (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_const.sub continuous_id)))).mul
    (Complex.continuous_ofReal.comp
      (hφ_cont.comp ((continuous_const.sub continuous_const).add continuous_id)))

private lemma hasCompactSupport_historyChi {φ : ℝ → ℝ} (A : ℝ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (M : ℕ) (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    HasCompactSupport (fun τ : ℝ ↦
      sourceSpatialFT M y σ k τ * (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (t - A) t) isCompact_Icc fun τ hτ ↦ by
    rw [Function.mem_support] at hτ
    exact ⟨by by_contra hlt; exact hτ (by simp [hφ0 (A - t + τ) (by linarith)]),
      by by_contra hgt; exact hτ (by simp [hφ0 (t - τ) (by linarith)])⟩

/-- Whole-line Bochner integrability of the `historyFourierCoeff` integrand when $\phi$ and all
$\sigma_j$ are continuous and $\phi(s) = 0$ for $s \le 0$. -/
theorem integrable_historyFourierIntegrand {φ : ℝ → ℝ} (A : ℝ)
    (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j)) (k : Space3) (t : ℝ) :
    Integrable (fun τ : ℝ ↦
      (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
        (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) volume := by
  have hfn : (fun τ : ℝ ↦ (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
        (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) =
      fun τ : ℝ ↦ (waveSinKernel ‖k‖ (t - τ) : ℂ) *
        (sourceSpatialFT M y σ k τ * (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) := by
    ext τ; ring
  rw [hfn]
  have hcont : Continuous (fun τ : ℝ ↦ (waveSinKernel ‖k‖ (t - τ) : ℂ) *
      (sourceSpatialFT M y σ k τ * (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ))) :=
    (Complex.continuous_ofReal.comp
      ((continuous_waveSinKernel_right ‖k‖).comp (continuous_const.sub continuous_id))).mul
      (continuous_historyChi A hφ_cont y hσ k t)
  exact hcont.integrable_of_hasCompactSupport
    (hasCompactSupport_historyChi A hφ0 M y σ k t).mul_left

/-- Complex-exponential decomposition of `historyFourierCoeff` for $k \ne 0$ in terms of the 1D
forward Fourier transforms of $\tau \mapsto S(k, \tau)\,\phi(t - \tau)\,\phi(A - t + \tau)$ at
frequencies $\mp \|k\|$. -/
theorem historyFourierCoeff_eq_cexp_forwardFourier1D {φ : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0) {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    {k : Space3} (hk : k ≠ 0) (t : ℝ) :
    let χ : ℝ → ℂ := fun τ ↦
      sourceSpatialFT M y σ k τ * (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)
    historyFourierCoeff φ A M y σ k t =
      (Complex.exp (Complex.I * (‖k‖ : ℂ) * (t : ℂ)) * forwardFourier1D χ (-‖k‖) -
        Complex.exp (-Complex.I * (‖k‖ : ℂ) * (t : ℂ)) * forwardFourier1D χ ‖k‖) /
        (2 * Complex.I * (‖k‖ : ℂ)) := by
  intro χ
  have hκ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hχ_cont : Continuous χ := continuous_historyChi A hφ_cont y hσ k t
  have hχ_supp : HasCompactSupport χ := hasCompactSupport_historyChi A hφ0 M y σ k t
  have hint_neg : Integrable (fun τ : ℝ ↦
      Complex.exp (Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
        (χ τ * Complex.exp (Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ)))) volume :=
    ((hχ_cont.mul (by fun_prop)).integrable_of_hasCompactSupport hχ_supp.mul_right).const_mul _
  have hint_pos : Integrable (fun τ : ℝ ↦
      Complex.exp (-Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
        (χ τ * Complex.exp (Complex.I * (‖k‖ : ℂ) * (τ : ℂ)))) volume :=
    ((hχ_cont.mul (by fun_prop)).integrable_of_hasCompactSupport hχ_supp.mul_right).const_mul _
  rw [historyFourierCoeff_eq_integral_univ hA hφ0 M y σ k t]
  have hrew : (fun τ : ℝ ↦
        (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k τ *
          (φ (t - τ) : ℂ) * (φ (A - t + τ) : ℂ)) =
      fun τ : ℝ ↦
        (Complex.exp (Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
            (χ τ * Complex.exp (Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ))) -
          Complex.exp (-Complex.I * (‖k‖ : ℂ) * (t : ℂ)) *
            (χ τ * Complex.exp (Complex.I * (‖k‖ : ℂ) * (τ : ℂ)))) /
          (2 * Complex.I * (‖k‖ : ℂ)) := by
    ext τ; rw [waveSinKernel_ofReal_eq_cexp hκ (t - τ)]
    have he1 : Complex.I * (‖k‖ : ℂ) * ((t - τ : ℝ) : ℂ) =
        Complex.I * (‖k‖ : ℂ) * (t : ℂ) + Complex.I * ((-‖k‖ : ℝ) : ℂ) * (τ : ℂ) := by
      push_cast; ring
    have he2 : -Complex.I * (‖k‖ : ℂ) * ((t - τ : ℝ) : ℂ) =
        -Complex.I * (‖k‖ : ℂ) * (t : ℂ) + Complex.I * (‖k‖ : ℂ) * (τ : ℂ) := by
      push_cast; ring
    rw [he1, he2, Complex.exp_add, Complex.exp_add]; dsimp only [χ]; ring
  rw [hrew, integral_div, integral_sub hint_neg hint_pos, integral_const_mul, integral_const_mul,
    forwardFourier1D_def, forwardFourier1D_def]

private lemma toSphere_real_univ_Space3 :
    (volume : Measure Space3).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three 0 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

private lemma integrable_singleSource_fourier {φ : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    (y₀ : Space3) {s : ℝ → ℝ} (hs : Continuous s) (k : Space3) (t : ℝ) :
    Integrable (fun x : Space3 ↦
      ((s (t - ‖x - y₀‖) * historyKernelRatio φ A ‖x - y₀‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) volume := by
  have hk_cont := continuousOn_historyKernelRatio hφ_cont (hφ0 0 le_rfl) hφ_deriv A
  have hnorm : Continuous fun x : Space3 ↦ ‖x - y₀‖ :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hcont : Continuous fun x : Space3 ↦
      ((s (t - ‖x - y₀‖) * historyKernelRatio φ A ‖x - y₀‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (((hs.comp (continuous_const.sub hnorm))).mul
        (hk_cont.comp_continuous hnorm fun x ↦ norm_nonneg (x - y₀)))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall y₀ A)
      (isCompact_closedBall y₀ A) fun x hx ↦ ?_)
  rw [Function.mem_support] at hx; rw [mem_closedBall, dist_eq_norm]
  by_contra hgt; push Not at hgt
  exact hx (by simp [historyKernelRatio_eq_zero_of_ge hA hφ0 hgt.le])

private lemma spatialFourier_singleSource_historyKernel {φ : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    (y₀ : Space3) {s : ℝ → ℝ} (hs : Continuous s) (k : Space3) (t : ℝ) :
    ∫ x : Space3,
        ((s (t - ‖x - y₀‖) * historyKernelRatio φ A ‖x - y₀‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      ∫ r in (0 : ℝ)..A,
        (waveSinKernel ‖k‖ r : ℂ) * (s (t - r) : ℂ) *
          Complex.exp (Complex.I * (⟪k, y₀⟫_ℝ : ℂ)) * (φ r : ℂ) * (φ (A - r) : ℂ) := by
  let g : ℝ → ℂ := fun r ↦ ((s (t - r) * historyKernelRatio φ A r : ℝ) : ℂ)
  have hg_int : Integrable (fun z : Space3 ↦ g ‖z‖) volume := by
    simpa [g] using integrable_singleSource_fourier hA hφ_cont hφ0 hφ_deriv 0 hs 0 t
  have hshift : ∫ x : Space3,
        ((s (t - ‖x - y₀‖) * historyKernelRatio φ A ‖x - y₀‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      Complex.exp (Complex.I * (⟪k, y₀⟫_ℝ : ℂ)) *
        ∫ z : Space3, Complex.exp (Complex.I * (⟪z, k⟫_ℝ : ℂ)) * g ‖z‖ := by
    have hsub := integral_sub_right_eq_self (μ := (volume : Measure Space3))
      (fun z : Space3 ↦ g ‖z‖ * Complex.exp (Complex.I * (⟪k, z + y₀⟫_ℝ : ℂ))) y₀
    have hcongr1 : (∫ x : Space3,
          ((s (t - ‖x - y₀‖) * historyKernelRatio φ A ‖x - y₀‖ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
        ∫ x : Space3, g ‖x - y₀‖ * Complex.exp (Complex.I * (⟪k, x - y₀ + y₀⟫_ℝ : ℂ)) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp [g, sub_add_cancel])
    rw [hcongr1, hsub, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [inner_add_right, real_inner_comm z k]
    have hexp : Complex.exp (Complex.I * ((⟪z, k⟫_ℝ + ⟪k, y₀⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (⟪k, y₀⟫_ℝ : ℂ)) *
          Complex.exp (Complex.I * (⟪z, k⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hshift]
  let H : ℝ → ℂ := fun r ↦
    (waveSinKernel ‖k‖ r : ℂ) * (s (t - r) : ℂ) * (φ r : ℂ) * (φ (A - r) : ℂ)
  have hIoi_to_Ioc : ∫ r in Set.Ioi (0 : ℝ), H r = ∫ r in (0 : ℝ)..A, H r := by
    rw [intervalIntegral.integral_of_le hA.le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases hr0 : 0 < r
    · by_cases hrA : r ≤ A
      · simp [Set.mem_Ioi.mpr hr0, show r ∈ Set.Ioc 0 A from ⟨hr0, hrA⟩]
      · have hnot : r ∉ Set.Ioc 0 A := fun h ↦ hrA (Set.mem_Ioc.mp h).2
        have hzero : H r = 0 := by simp [H, hφ0 (A - r) (by linarith)]
        simp [Set.mem_Ioi.mpr hr0, hnot, hzero]
    · have hnot1 : r ∉ Set.Ioi (0 : ℝ) := hr0
      have hnot2 : r ∉ Set.Ioc 0 A := fun h ↦ hr0 (Set.mem_Ioc.mp h).1
      simp [hnot1, hnot2]
  suffices hrad : ∫ z : Space3, Complex.exp (Complex.I * (⟪z, k⟫_ℝ : ℂ)) * g ‖z‖ =
      ∫ r in Set.Ioi (0 : ℝ), H r by
    rw [hrad, hIoi_to_Ioc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [H]; ring
  by_cases hk : k = 0
  · subst hk
    have h0 : ∫ z : Space3, Complex.exp (Complex.I * (⟪z, (0 : Space3)⟫_ℝ : ℂ)) * g ‖z‖ =
        ∫ z : Space3, g ‖z‖ := integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
    have : Nontrivial Space3 := ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
      have := congrArg (fun v : Space3 ↦ v 0) h; simp at this⟩⟩
    rw [h0, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hg_int,
      finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hsphere : ∫ u : Metric.sphere (0 : Space3) 1, g ‖r • (u : Space3)‖
          ∂(volume : Measure Space3).toSphere = ((4 * Real.pi : ℝ) : ℂ) * g r := by
      have hconst : (fun u : Metric.sphere (0 : Space3) 1 ↦ g ‖r • (u : Space3)‖) =
          fun _ ↦ g r := funext fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
      rw [hconst, integral_const, toSphere_real_univ_Space3, Complex.real_smul]
    rw [hsphere, Complex.real_smul]; dsimp only [g, H]
    rw [norm_zero, waveSinKernel_zero_left, historyKernelRatio_of_ne_zero φ A hr.ne']
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hrC, hpiC]
  · rw [MeasureTheory.fourierPhys_pos_radial_finThree hg_int hk, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hκ : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    dsimp only [g, H]
    rw [historyKernelRatio_of_ne_zero φ A hr.ne', waveSinKernel_of_ne_zero hκ r, mul_comm ‖k‖ r]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hκC : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hrC, hκC, hpiC]

/-- **Exact three-dimensional spatial Fourier transform of `historyPotential`.** Suppose $A > 0$,
$\phi$ is continuous on $\mathbb{R}$ with $\phi(s) = 0$ for all $s \le 0$ and a right derivative at
$0$, and every source signature $\sigma_j$ is continuous on $\mathbb{R}$. Then for all
$k \in \mathbb{R}^3$ and $t \in \mathbb{R}$ (and arbitrary source locations $y_j \in \mathbb{R}^3$),
$\int_{\mathbb{R}^3} u_h(x, t) e^{i \langle k, x \rangle}\,dx = \alpha(k, t)$. -/
theorem spatialFourier_historyPotential_eq_historyFourierCoeff {φ : ℝ → ℝ} {A : ℝ}
    (hA : 0 < A) (hφ_cont : Continuous φ) (hφ0 : ∀ s ≤ 0, φ s = 0)
    (hφ_deriv : HasDerivWithinAt φ (derivWithin φ (Set.Ici 0) 0) (Set.Ici 0) 0)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (k : Space3) (t : ℝ) :
    ∫ x : Space3,
        (historyPotential φ A M y σ x t : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      historyFourierCoeff φ A M y σ k t := by
  have hterm_int : ∀ j ∈ (Finset.univ : Finset (Fin M)), Integrable
      (fun x : Space3 ↦
        ((σ j (t - ‖x - y j‖) * historyKernelRatio φ A ‖x - y j‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) volume :=
    fun j _ ↦ integrable_singleSource_fourier hA hφ_cont hφ0 hφ_deriv (y j) (hσ j) k t
  have hfn : (fun x : Space3 ↦
        (historyPotential φ A M y σ x t : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
      fun x : Space3 ↦ ∑ j : Fin M,
        ((σ j (t - ‖x - y j‖) * historyKernelRatio φ A ‖x - y j‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
    ext x; rw [historyPotential_def, Complex.ofReal_sum, Finset.sum_mul]
  rw [hfn, integral_sum_aux Finset.univ hterm_int]
  simp_rw [fun j ↦ spatialFourier_singleSource_historyKernel hA hφ_cont hφ0 hφ_deriv (y j)
    (hσ j) k t, intervalIntegral.integral_of_le hA.le]
  have hr_int : ∀ j ∈ (Finset.univ : Finset (Fin M)), Integrable
      (fun r : ℝ ↦ (waveSinKernel ‖k‖ r : ℂ) * (σ j (t - r) : ℂ) *
        Complex.exp (Complex.I * (⟪k, y j⟫_ℝ : ℂ)) * (φ r : ℂ) * (φ (A - r) : ℂ))
      (volume.restrict (Set.Ioc 0 A)) := fun j _ ↦
    (Continuous.intervalIntegrable
      (((((Complex.continuous_ofReal.comp (continuous_waveSinKernel_right ‖k‖)).mul
        (Complex.continuous_ofReal.comp ((hσ j).comp (continuous_const.sub continuous_id)))).mul
        continuous_const).mul (Complex.continuous_ofReal.comp hφ_cont)).mul
        (Complex.continuous_ofReal.comp (hφ_cont.comp (continuous_const.sub continuous_id))))
      0 A).1
  rw [← integral_sum_aux Finset.univ hr_int, ← intervalIntegral.integral_of_le hA.le,
    historyFourierCoeff_eq_integral_zero_to_A]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [sourceSpatialFT_def]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact 3D spatial Fourier transform of the Kaiser–Bessel history potential.** For any shape
parameter $b \in \mathbb{R}$, blending width $\delta > 0$, truncation horizon $A > 0$, and
continuous source signatures $\sigma_j$,
$\int_{\mathbb{R}^3} u_h(x, t) e^{i \langle k, x \rangle}\,dx = \alpha(k, t)$ holds for all
$k \in \mathbb{R}^3$ and $t \in \mathbb{R}$. -/
theorem spatialFourier_kbHistoryPotential_eq (b : ℝ) {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (k : Space3) (t : ℝ) :
    ∫ x : Space3,
        (historyPotential (kbWindow b δ) A M y σ x t : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) =
      historyFourierCoeff (kbWindow b δ) A M y σ k t :=
  spatialFourier_historyPotential_eq_historyFourierCoeff hA (continuous_kbWindow b δ)
    (fun _ hs ↦ kbWindow_of_nonpos hs)
    ((derivWithin_kbWindow_zero hδ).symm ▸ hasDerivWithinAt_kbWindow_zero hδ) y hσ k t

end Papers.arxiv_2511_20824
