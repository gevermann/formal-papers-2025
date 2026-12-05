module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Seokho Kim, Wonjae Shin, H.
   Vincent Poor, "Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
   Rainbow Beamforming Approach", arXiv:2512.18600 (v1), https://arxiv.org/abs/2512.18600.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18600/README.md.
-/

public import Papers.arxiv_2512_18600.RainbowBeamforming
public import Papers.arxiv_2512_18600.ResourceAllocation
public import Papers.arxiv_2512_18600.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Passband-to-Baseband JPTA Model, Grid Lipschitz Bound, Rician Limit & KKT Optimality

This module completes the theoretical derivations across Sections II–IV of Juha Park, Seokho Kim,
Wonjae Shin, and H. Vincent Poor, *Embracing Beam-Squint Effects for Wideband LEO Satellite
Communications: A 3D Rainbow Beamforming Approach* (`arXiv:2512.18600v1`):

1. **Passband-to-Baseband JPTA Signal & Post-Beamforming Noise Variance (Section II-C)**:
   Passband signal after phase shifter and true time delay `passbandJPTASignal` with exact
   baseband phase-shift identity `passbandJPTASignal_eq_baseband`, received post-beamforming
   signal `receivedPostBFSignal` and interference-free reduction under exclusive subcarrier
   allocation `receivedPostBFSignal_exclusive`, isotropic proper complex Gaussian noise covariance
   `noiseCovMatrix`, and exact post-beamforming noise power `postBFNoise_secondMoment_eq` and
   `jptaPostBFNoise_secondMoment_eq` equal to $N_{\mathrm{rx}}\sigma^2$ via
   `TauCeti.Probability.properComplexGaussianMeasure`.
2. **1D Line-Search Lipschitz & Grid-Search Approximation Bound (Section III-B)**:
   Global Lipschitz continuity `elemSubcarrierSum_norm_sub_le` of the antenna-element subcarrier
   sum magnitude $\tau \mapsto \lvert S(\boldsymbol{\alpha}, \tau)\rvert$ and grid-search
   approximation bound `gridSearch_approx_bound` over $G$ uniform grid points on $[0, \tau^{\max}]$.
3. **Rician Ergodic Rate Bridge, Deterministic LOS Limit & KKT Optimality (Sections IV-A & IV-C)**:
   Direct bridge `ricianErgodicRate_le_upperBound` from `IsRicianGain` and `channelVec` to the
   Jensen rate upper bound $\log_2(1 + p_k^{(m)}\gamma_k^{(m)})$, exact mean-square distance
   `ricianGain_meanSq_sub_los_eq` ($\mathbb{E}[\lvert g - g_{\mathrm{LOS}}\rvert^2] =
   \eta / (\kappa + 1)$) and asymptotic vanishing `ricianGain_meanSq_sub_los_tendsto_zero` as
   $\kappa \to \infty$, and the subcarrier and power KKT argmax optimality conditions
   `mem_optimalUserSet_iff_rate_max`, `isJSPAKKTPoint_subcarrier_argmax`,
   `isJSPAKKTPoint_power_argmax`, and `isJSPAKKTPoint_power_argmax_iff_subcarrier_argmax`.

## Main declarations

- `Papers.arxiv_2512_18600.passbandJPTASignal`,
  `Papers.arxiv_2512_18600.passbandJPTASignal_eq_baseband`: passband-to-baseband JPTA phase
  identity.
- `Papers.arxiv_2512_18600.receivedPostBFSignal`,
  `Papers.arxiv_2512_18600.receivedPostBFSignal_exclusive`: post-beamforming received signal and
  interference cancellation under exclusive subcarrier allocation.
- `Papers.arxiv_2512_18600.noiseCovMatrix`,
  `Papers.arxiv_2512_18600.postBFNoise_secondMoment_eq`,
  `Papers.arxiv_2512_18600.jptaPostBFNoise_secondMoment_eq`: post-beamforming noise variance
  $N_{\mathrm{rx}}\sigma^2$.
- `Papers.arxiv_2512_18600.elemSubcarrierSum_norm_sub_le`,
  `Papers.arxiv_2512_18600.gridSearch_approx_bound`: Lipschitz continuity and 1D grid-search
  approximation guarantee.
- `Papers.arxiv_2512_18600.ricianErgodicRate_le_upperBound`,
  `Papers.arxiv_2512_18600.ricianGain_meanSq_sub_los_eq`,
  `Papers.arxiv_2512_18600.ricianGain_meanSq_sub_los_tendsto_zero`: Rician ergodic rate upper
  bound and $\kappa \to \infty$ deterministic LOS limit.
- `Papers.arxiv_2512_18600.mem_optimalUserSet_iff_rate_max`,
  `Papers.arxiv_2512_18600.isJSPAKKTPoint_subcarrier_argmax`,
  `Papers.arxiv_2512_18600.isJSPAKKTPoint_power_argmax`,
  `Papers.arxiv_2512_18600.isJSPAKKTPoint_power_argmax_iff_subcarrier_argmax`: KKT argmax
  conditions for subcarrier and power allocation.

## Source correspondence

- Passband-to-baseband phase-time cascade (`Arxiv.tex` lines 179–189), post-beamforming signal
  (`Arxiv.tex` line 193), and noise power denominator (`\label{Throughput model}`, `Arxiv.tex`
  line 200) correspond to Section II-C; 1D grid-search approximation corresponds to Section III-B
  Remark 2 (`Arxiv.tex` lines 303–305); Rician ergodic rate upper bound and $\kappa_k \to \infty$
  limit correspond to Section IV-A (`Arxiv.tex` lines 331–344); KKT argmax conditions correspond to
  Section IV-C (`\label{Optimality condition 1}`, and
  `\label{optimality condition 3}`) of `arXiv:2512.18600v1`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18600

open scoped ComplexConjugate ComplexOrder InnerProductSpace

/-! ### 1. Passband-to-Baseband JPTA Signal and Post-Beamforming Noise Variance -/

/-- Passband signal at subcarrier frequency `fm` and time `t` after passing through a phase
shifter with phase `phi` and a true time delay with delay `tau`:
`\Re\{r e^{j\phi} e^{j 2\pi f_m (t - \tau)}\}`. -/
noncomputable def passbandJPTASignal (r : ℂ) (fm phi tau t : ℝ) : ℝ :=
  Complex.re (r * Complex.exp (Complex.I * (phi : ℂ)) *
    Complex.exp (Complex.I * ((2 * Real.pi * fm * (t - tau) : ℝ) : ℂ)))

/-- Definitional unfolding of `passbandJPTASignal`. -/
lemma passbandJPTASignal_def (r : ℂ) (fm phi tau t : ℝ) :
    passbandJPTASignal r fm phi tau t =
      Complex.re (r * Complex.exp (Complex.I * (phi : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * fm * (t - tau) : ℝ) : ℂ))) :=
  rfl

@[simp, grind =]
lemma passbandJPTASignal_apply (r : ℂ) (fm phi tau t : ℝ) :
    passbandJPTASignal r fm phi tau t =
      Complex.re (r * Complex.exp (Complex.I * (phi : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * fm * (t - tau) : ℝ) : ℂ))) :=
  rfl

/-- **Passband-to-baseband JPTA identity**: cascading a phase shift `phi` and time delay `tau`
multiplies the baseband symbol `r` by the frequency-dependent weight
`exp(j(phi - 2 * pi * fm * tau))`. -/
theorem passbandJPTASignal_eq_baseband (r : ℂ) (fm phi tau t : ℝ) :
    passbandJPTASignal r fm phi tau t =
      Complex.re ((r * Complex.exp (Complex.I * ((phi - 2 * Real.pi * fm * tau : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((2 * Real.pi * fm * t : ℝ) : ℂ))) := by
  rw [passbandJPTASignal_def, mul_assoc r, ← Complex.exp_add, mul_assoc r, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Satellite received baseband signal `y^{(m)}` at subcarrier `m` after JPTA beamforming. -/
noncomputable def receivedPostBFSignal (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (s : Fin K → Fin M → ℂ)
    (z : EuclideanSpace ℂ (Fin Nx × Fin Ny)) (m : Fin M) : ℂ :=
  ⟪jptaBeamformer Nx Ny fc df M T Phi m,
    (∑ k : Fin K,
      (((b k m * Real.sqrt (p k m) : ℝ) : ℂ) * s k m) •
        channelVec Nx Ny fc df M (g k m) (u k) (v k) m) + z⟫_ℂ

/-- Definitional unfolding of `receivedPostBFSignal`. -/
lemma receivedPostBFSignal_def (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (s : Fin K → Fin M → ℂ)
    (z : EuclideanSpace ℂ (Fin Nx × Fin Ny)) (m : Fin M) :
    receivedPostBFSignal Nx Ny fc df M K T Phi g u v b p s z m =
      ⟪jptaBeamformer Nx Ny fc df M T Phi m,
        (∑ k : Fin K,
          (((b k m * Real.sqrt (p k m) : ℝ) : ℂ) * s k m) •
            channelVec Nx Ny fc df M (g k m) (u k) (v k) m) + z⟫_ℂ :=
  rfl

@[simp, grind =]
lemma receivedPostBFSignal_apply (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (s : Fin K → Fin M → ℂ)
    (z : EuclideanSpace ℂ (Fin Nx × Fin Ny)) (m : Fin M) :
    receivedPostBFSignal Nx Ny fc df M K T Phi g u v b p s z m =
      ⟪jptaBeamformer Nx Ny fc df M T Phi m,
        (∑ k : Fin K,
          (((b k m * Real.sqrt (p k m) : ℝ) : ℂ) * s k m) •
            channelVec Nx Ny fc df M (g k m) (u k) (v k) m) + z⟫_ℂ :=
  rfl

/-- **Interference-free post-beamforming signal under exclusive subcarrier allocation**: when
subcarrier `m` is exclusively allocated to user `k₀ m`, all multi-user interference terms vanish.
-/
theorem receivedPostBFSignal_exclusive (Nx Ny : ℕ) (fc df : ℝ) (M K : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (g : Fin K → Fin M → ℂ) (u v : Fin K → ℝ)
    (b p : Fin K → Fin M → ℝ) (s : Fin K → Fin M → ℂ)
    (z : EuclideanSpace ℂ (Fin Nx × Fin Ny)) (k₀ : Fin M → Fin K)
    (hb_one : ∀ m, b (k₀ m) m = 1) (hb_zero : ∀ m k, k ≠ k₀ m → b k m = 0) (m : Fin M) :
    receivedPostBFSignal Nx Ny fc df M K T Phi g u v b p s z m =
      ((Real.sqrt (p (k₀ m) m) : ℂ) * s (k₀ m) m) *
        ⟪jptaBeamformer Nx Ny fc df M T Phi m,
          channelVec Nx Ny fc df M (g (k₀ m) m) (u (k₀ m)) (v (k₀ m)) m⟫_ℂ +
      ⟪jptaBeamformer Nx Ny fc df M T Phi m, z⟫_ℂ := by
  rw [receivedPostBFSignal_def, inner_add_right]
  congr 1
  have hsum : (∑ k : Fin K,
      (((b k m * Real.sqrt (p k m) : ℝ) : ℂ) * s k m) •
        channelVec Nx Ny fc df M (g k m) (u k) (v k) m) =
      ((Real.sqrt (p (k₀ m) m) : ℂ) * s (k₀ m) m) •
        channelVec Nx Ny fc df M (g (k₀ m) m) (u (k₀ m)) (v (k₀ m)) m := by
    rw [Finset.sum_eq_single (k₀ m)]
    · rw [hb_one m, one_mul]
    · intro k _ hk
      rw [hb_zero m k hk, zero_mul, Complex.ofReal_zero, zero_mul, zero_smul]
    · intro hmem
      exact (hmem (Finset.mem_univ (k₀ m))).elim
  rw [hsum, inner_smul_right]

/-- Isotropic complex Gaussian noise covariance matrix `\sigma^2 \mathbf{I}_{N_{\mathrm{rx}}}`
indexed by URA antenna elements `Fin Nx × Fin Ny`. -/
noncomputable def noiseCovMatrix (Nx Ny : ℕ) (σsq : ℝ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℂ :=
  (σsq : ℂ) • (1 : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℂ)

/-- Definitional unfolding of `noiseCovMatrix`. -/
lemma noiseCovMatrix_def (Nx Ny : ℕ) (σsq : ℝ) :
    noiseCovMatrix Nx Ny σsq =
      (σsq : ℂ) • (1 : Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℂ) :=
  rfl

@[simp, grind =]
lemma noiseCovMatrix_apply (Nx Ny : ℕ) (σsq : ℝ) (i j : Fin Nx × Fin Ny) :
    noiseCovMatrix Nx Ny σsq i j = if i = j then (σsq : ℂ) else 0 := by
  rw [noiseCovMatrix_def, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- `noiseCovMatrix Nx Ny σsq` is positive semidefinite whenever `0 ≤ σsq`. -/
theorem noiseCovMatrix_posSemidef (Nx Ny : ℕ) {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (noiseCovMatrix Nx Ny σsq).PosSemidef := by
  rw [noiseCovMatrix_def]
  exact Matrix.PosSemidef.one.smul (by simp [hσ])

private lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {s : Finset ι} {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {s : Finset ι} {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Post-beamforming noise second moment**: for any beamforming vector
`w : EuclideanSpace ℂ (Fin Nx × Fin Ny)` and `z ~ \mathcal{CN}(0, \sigma^2 I)` (`0 ≤ σsq`),
the expected post-beamforming noise power `\mathbb{E}[\lvert\langle w, z\rangle\rvert^2]` equals
`\sigma^2 \lVert w\rVert^2`. -/
theorem postBFNoise_secondMoment_eq {Nx Ny : ℕ} (w : EuclideanSpace ℂ (Fin Nx × Fin Ny))
    {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (∫ z : (Fin Nx × Fin Ny) → ℂ, ‖⟪w, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (noiseCovMatrix Nx Ny σsq)) =
      σsq * ‖w‖ ^ 2 := by
  set μ := TauCeti.Probability.properComplexGaussianMeasure
    (0 : (Fin Nx × Fin Ny) → ℂ) (noiseCovMatrix Nx Ny σsq)
  have hC : (noiseCovMatrix Nx Ny σsq).PosSemidef := noiseCovMatrix_posSemidef Nx Ny hσ
  have hexpand : ∀ z : (Fin Nx × Fin Ny) → ℂ,
      ((‖⟪w, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ∑ ij : Fin Nx × Fin Ny, ∑ ij' : Fin Nx × Fin Ny,
          (starRingEnd ℂ (w ij) * w ij') *
            ((z ij - 0) * star (z ij' - 0)) := by
    intro z
    have hnorm : ((‖⟪w, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ⟪w, WithLp.toLp 2 z⟫_ℂ * starRingEnd ℂ ⟪w, WithLp.toLp 2 z⟫_ℂ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, PiLp.inner_apply, map_sum]
    simp only [RCLike.inner_apply, map_mul, starRingEnd_self_apply, Finset.sum_mul,
      Finset.mul_sum, sub_zero, Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun ij' _ ↦ ?_
    change (z ij * starRingEnd ℂ (w ij)) * (starRingEnd ℂ (z ij') * w ij') =
      (starRingEnd ℂ (w ij) * w ij') * (z ij * starRingEnd ℂ (z ij'))
    ring
  have hint_pair : ∀ ij ij' : Fin Nx × Fin Ny,
      MeasureTheory.Integrable
        (fun z : (Fin Nx × Fin Ny) → ℂ ↦
          (starRingEnd ℂ (w ij) * w ij') * ((z ij - 0) * star (z ij' - 0))) μ :=
    fun ij ij' ↦
      (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0
        (noiseCovMatrix Nx Ny σsq) ij ij').const_mul _
  have hint_inner : ∀ ij : Fin Nx × Fin Ny,
      MeasureTheory.Integrable
        (fun z : (Fin Nx × Fin Ny) → ℂ ↦
          ∑ ij' : Fin Nx × Fin Ny,
            (starRingEnd ℂ (w ij) * w ij') * ((z ij - 0) * star (z ij' - 0))) μ :=
    fun ij ↦ integrable_finset_sum_aux fun ij' _ ↦ hint_pair ij ij'
  have hint_all : MeasureTheory.Integrable
      (fun z : (Fin Nx × Fin Ny) → ℂ ↦ ((‖⟪w, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) μ := by
    simp_rw [hexpand]
    exact integrable_finset_sum_aux fun ij _ ↦ hint_inner ij
  have hcomplex : (∫ z : (Fin Nx × Fin Ny) → ℂ, ((‖⟪w, WithLp.toLp 2 z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((σsq * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [integral_finset_sum_aux fun ij _ ↦ hint_inner ij]
    have hinner_eq : ∀ ij : Fin Nx × Fin Ny,
        (∫ z : (Fin Nx × Fin Ny) → ℂ,
          ∑ ij' : Fin Nx × Fin Ny,
            (starRingEnd ℂ (w ij) * w ij') * ((z ij - 0) * star (z ij' - 0)) ∂μ) =
          (σsq : ℂ) * ((‖w ij‖ ^ 2 : ℝ) : ℂ) := by
      intro ij
      rw [integral_finset_sum_aux fun ij' _ ↦ hint_pair ij ij']
      have hterm : ∀ ij' : Fin Nx × Fin Ny,
          (∫ z : (Fin Nx × Fin Ny) → ℂ,
            (starRingEnd ℂ (w ij) * w ij') * ((z ij - 0) * star (z ij' - 0)) ∂μ) =
            starRingEnd ℂ (w ij) * w ij' * noiseCovMatrix Nx Ny σsq ij ij' := by
        intro ij'
        rw [MeasureTheory.integral_const_mul]
        exact congrArg (starRingEnd ℂ (w ij) * w ij' * ·)
          (TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC ij ij')
      simp_rw [hterm, noiseCovMatrix_apply]
      rw [Finset.sum_eq_single ij]
      · simp only [↓reduceIte]
        have hij : starRingEnd ℂ (w ij) * w ij = ((‖w ij‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          starRingEnd ℂ (w ij) * w ij * (σsq : ℂ)
            = ((‖w ij‖ ^ 2 : ℝ) : ℂ) * (σsq : ℂ) := by rw [hij]
          _ = (σsq : ℂ) * ((‖w ij‖ ^ 2 : ℝ) : ℂ) := mul_comm _ _
      · intro ij' _ hne
        simp [hne.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ ij)).elim
    simp_rw [hinner_eq, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    push_cast
    ring
  have hre := congrArg Complex.re hcomplex
  rw [← RCLike.re_eq_complex_re, ← integral_re hint_all] at hre
  exact hre

/-- **JPTA post-beamforming noise variance `N_{\mathrm{rx}}\sigma^2`**: for
`w = jptaBeamformer Nx Ny fc df M T Phi m` and `0 ≤ σsq`, the expected post-beamforming noise
power equals `(Nx * Ny : ℝ) * σsq`. -/
theorem jptaPostBFNoise_secondMoment_eq (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (m : Fin M) {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (∫ z : (Fin Nx × Fin Ny) → ℂ,
      ‖⟪jptaBeamformer Nx Ny fc df M T Phi m, WithLp.toLp 2 z⟫_ℂ‖ ^ 2
      ∂TauCeti.Probability.properComplexGaussianMeasure 0 (noiseCovMatrix Nx Ny σsq)) =
      ((Nx * Ny : ℕ) : ℝ) * σsq := by
  rw [postBFNoise_secondMoment_eq _ hσ, norm_sq_jptaBeamformer, mul_comm]

/-! ### 2. 1D Line-Search Lipschitz & Grid Approximation Bound (Section III-B) -/

private lemma norm_exp_I_mul_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) Set.univ t := by
    intro t _
    have hinner : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    exact (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t hinner |>.hasDerivWithinAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖Complex.exp (Complex.I * (t : ℂ)) * Complex.I‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, mul_one, mul_comm (Complex.I : ℂ),
      Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hmv

/-- **Lipschitz continuity of the element-wise subcarrier sum magnitude**: the 1D objective
`\tau \mapsto \lVert S(\boldsymbol{\alpha}, \tau)\rVert` is globally Lipschitz with constant
`\sum_{m=1}^M 2\pi \lvert f_m\rvert`. -/
theorem elemSubcarrierSum_norm_sub_le (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (τ₁ τ₂ : ℝ) :
    |‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ₁‖ -
      ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ₂‖| ≤
      (∑ m : Fin M, 2 * Real.pi * |subcarrierFreq fc df M m|) * |τ₁ - τ₂| := by
  calc
    |‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ₁‖ -
        ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ₂‖|
      ≤ ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ₁ -
          elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ₂‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖∑ m : Fin M,
          (Complex.exp (Complex.I *
              ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
                2 * Real.pi * subcarrierFreq fc df M m * τ₁ : ℝ) : ℂ)) -
            Complex.exp (Complex.I *
              ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
                2 * Real.pi * subcarrierFreq fc df M m * τ₂ : ℝ) : ℂ)))‖ := by
        rw [elemSubcarrierSum_def, elemSubcarrierSum_def, ← Finset.sum_sub_distrib]
    _ ≤ ∑ m : Fin M,
          ‖Complex.exp (Complex.I *
              ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
                2 * Real.pi * subcarrierFreq fc df M m * τ₁ : ℝ) : ℂ)) -
            Complex.exp (Complex.I *
              ((deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
                2 * Real.pi * subcarrierFreq fc df M m * τ₂ : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m : Fin M, (2 * Real.pi * |subcarrierFreq fc df M m|) * |τ₁ - τ₂| := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        refine (norm_exp_I_mul_sub_le _ _).trans_eq ?_
        have hdiff : (deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
              2 * Real.pi * subcarrierFreq fc df M m * τ₁) -
            (deltaPhase Nx Ny fc df M uDes vDes α nx ny m -
              2 * Real.pi * subcarrierFreq fc df M m * τ₂) =
            -(2 * Real.pi * subcarrierFreq fc df M m * (τ₁ - τ₂)) := by
          ring
        rw [hdiff, abs_neg, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    _ = (∑ m : Fin M, 2 * Real.pi * |subcarrierFreq fc df M m|) * |τ₁ - τ₂| :=
        (Finset.sum_mul _ _ _).symm

/-- **1D grid-search approximation guarantee**: for any grid size `G ≥ 1` and resolution `0 < Δτ`
covering `[0, τMax]` (`τMax ≤ G * Δτ`), the uniform grid `τ_i = min τMax (i * Δτ)` (`i : Fin G`)
approximates the continuous maximum of `\lVert S(\boldsymbol{\alpha}, \tau)\rVert` on `[0, τMax]`
within `(\sum_{m=1}^M 2\pi \lvert f_m\rvert) \Delta\tau`. -/
theorem gridSearch_approx_bound (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny)
    {τMax Δτ : ℝ} (hτMax : 0 ≤ τMax) (hΔτ : 0 < Δτ) {G : ℕ} (hG : 1 ≤ G)
    (hcov : τMax ≤ (G : ℝ) * Δτ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 τMax) :
    ∃ i : Fin G,
      min τMax ((i : ℝ) * Δτ) ∈ Set.Icc 0 τMax ∧
      ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖ -
        ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny (min τMax ((i : ℝ) * Δτ))‖ ≤
        (∑ m : Fin M, 2 * Real.pi * |subcarrierFreq fc df M m|) * Δτ := by
  let k : ℕ := min (G - 1) ⌊τ / Δτ⌋₊
  have hk_lt : k < G := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
  let i : Fin G := ⟨k, hk_lt⟩
  let τi : ℝ := min τMax ((i : ℝ) * Δτ)
  have hτi_mem : τi ∈ Set.Icc 0 τMax := by
    refine ⟨le_min hτMax (mul_nonneg (Nat.cast_nonneg k) hΔτ.le), min_le_left _ _⟩
  have hdist : |τ - τi| ≤ Δτ := by
    have hk_le_floor : (k : ℝ) ≤ τ / Δτ := by
      have h1 : k ≤ ⌊τ / Δτ⌋₊ := Nat.min_le_right _ _
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (div_nonneg hτ.1 hΔτ.le))
    have hk_mul_le : (k : ℝ) * Δτ ≤ τ := (le_div_iff₀ hΔτ).mp hk_le_floor
    have hτi_eq : τi = (k : ℝ) * Δτ := min_eq_right (hk_mul_le.trans hτ.2)
    rw [hτi_eq, abs_of_nonneg (sub_nonneg.mpr hk_mul_le)]
    by_cases hcap : ⌊τ / Δτ⌋₊ ≤ G - 1
    · have hk_eq : k = ⌊τ / Δτ⌋₊ := Nat.min_eq_right hcap
      have hlt_succ : τ / Δτ < (⌊τ / Δτ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (τ / Δτ)
      have hmul_lt : τ < ((k : ℝ) + 1) * Δτ := by
        rw [hk_eq]
        exact (div_lt_iff₀ hΔτ).mp hlt_succ
      linarith
    · push Not at hcap
      have hk_eq : k = G - 1 := Nat.min_eq_left (Nat.le_of_lt hcap)
      have hG_cast : ((G - 1 : ℕ) : ℝ) + 1 = (G : ℝ) := by
        rw [Nat.cast_sub hG]
        simp
      have hk_succ_ge : τMax ≤ ((k : ℝ) + 1) * Δτ := by
        rw [hk_eq, hG_cast]
        exact hcov
      linarith [hτ.2]
  have hlip := elemSubcarrierSum_norm_sub_le Nx Ny fc df M uDes vDes α nx ny τ τi
  have hsum_nn : 0 ≤ ∑ m : Fin M, 2 * Real.pi * |subcarrierFreq fc df M m| :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  refine ⟨i, hτi_mem, ?_⟩
  calc
    ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖ -
        ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τi‖
      ≤ |‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τ‖ -
          ‖elemSubcarrierSum Nx Ny fc df M uDes vDes α nx ny τi‖| := le_abs_self _
    _ ≤ (∑ m : Fin M, 2 * Real.pi * |subcarrierFreq fc df M m|) * |τ - τi| := hlip
    _ ≤ (∑ m : Fin M, 2 * Real.pi * |subcarrierFreq fc df M m|) * Δτ :=
        mul_le_mul_of_nonneg_left hdist hsum_nn

/-! ### 3. Rician Ergodic Rate Bridge, Deterministic LOS Limit & KKT Optimality -/

/-- **Rician ergodic achievable rate upper bound**: for a Rician fading channel vector
`\mathbf{h}_k^{(m)}(\omega) = g_k^{(m)}(\omega) \mathbf{a}^{(m)}(u_k, v_k)` with Rician factor
`0 ≤ κ` and average channel power `0 ≤ η`, the ergodic rate is bounded above by
`ergodicRateUpperBound p (avgChannelSNR η (beamGain ...) (Nx * Ny) σsq)`. -/
theorem ricianErgodicRate_le_upperBound {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ) (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ)
    (u v : ℝ) (m : Fin M) {p κ η σsq : ℝ}
    (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hσ : 0 ≤ σsq)
    {g : Ω → ℂ} (hg : IsRicianGain g κ η MeasureTheory.volume) :
    (∫ ω, Real.logb 2 (1 + p *
        ‖⟪jptaBeamformer Nx Ny fc df M T Phi m,
          channelVec Nx Ny fc df M (g ω) u v m⟫_ℂ‖ ^ 2 /
        (((Nx * Ny : ℕ) : ℝ) * σsq))) ≤
      ergodicRateUpperBound p
        (avgChannelSNR η (beamGain Nx Ny fc df M T Phi u v m) (Nx * Ny) σsq) := by
  have hLp_re : MeasureTheory.MemLp (fun ω ↦ (g ω).re) 2 MeasureTheory.volume :=
    hg.hasLaw_re.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hLp_im : MeasureTheory.MemLp (fun ω ↦ (g ω).im) 2 MeasureTheory.volume :=
    hg.hasLaw_im.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hint_g : MeasureTheory.Integrable (fun ω ↦ ‖g ω‖ ^ 2) MeasureTheory.volume := by
    have hnorm : (fun ω ↦ ‖g ω‖ ^ 2) = fun ω ↦ (g ω).re ^ 2 + (g ω).im ^ 2 := by
      ext ω
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hnorm]
    exact hLp_re.integrable_sq.add hLp_im.integrable_sq
  have hmom : (∫ ω, ‖g ω‖ ^ 2) = η := ricianGain_secondMoment_eq hg hκ hη
  have hinner : ∀ ω,
      ‖⟪jptaBeamformer Nx Ny fc df M T Phi m,
        channelVec Nx Ny fc df M (g ω) u v m⟫_ℂ‖ ^ 2 =
        ‖g ω‖ ^ 2 * beamGain Nx Ny fc df M T Phi u v m := by
    intro ω
    rw [channelVec_def, inner_smul_right, norm_mul, mul_pow, beamGain_def]
  simp_rw [hinner, ← mul_assoc]
  rw [← hmom]
  exact ergodicRate_le_upperBound Ω hp
    (beamGain_nonneg Nx Ny fc df M T Phi u v m) hσ (Nx * Ny) hint_g

/-- **Mean-square distance of a Rician channel gain to its deterministic LOS component**: for
`IsRicianGain g κ η volume` with `0 ≤ κ` and `0 ≤ η`, setting
`gLos = ⟨√(κ * η / (2 * (κ + 1))), √(κ * η / (2 * (κ + 1)))⟩` yields
`\mathbb{E}[\lVert g - g_{\mathrm{LOS}}\rVert^2] = \eta / (\kappa + 1)`. -/
theorem ricianGain_meanSq_sub_los_eq {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    {g : Ω → ℂ} {κ η : ℝ} (hg : IsRicianGain g κ η MeasureTheory.volume)
    (hκ : 0 ≤ κ) (hη : 0 ≤ η) :
    let m₀ : ℝ := √(κ * η / (2 * (κ + 1)))
    let gLos : ℂ := ⟨m₀, m₀⟩
    (∫ ω, ‖g ω - gLos‖ ^ 2) = η / (κ + 1) := by
  have hprob :
      MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω) :=
    hg.hasLaw_re.isProbabilityMeasure
  dsimp only
  set m₀ : ℝ := √(κ * η / (2 * (κ + 1)))
  set gLos : ℂ := ⟨m₀, m₀⟩
  set v : NNReal := (η / (2 * (κ + 1))).toNNReal
  have hre_var : ProbabilityTheory.variance (fun ω ↦ (g ω).re) MeasureTheory.volume = v := by
    rw [hg.hasLaw_re.variance_eq, ProbabilityTheory.variance_id_gaussianReal]
  have him_var : ProbabilityTheory.variance (fun ω ↦ (g ω).im) MeasureTheory.volume = v := by
    rw [hg.hasLaw_im.variance_eq, ProbabilityTheory.variance_id_gaussianReal]
  have hre_mean : (∫ ω, (g ω).re) = m₀ := by
    rw [hg.hasLaw_re.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  have him_mean : (∫ ω, (g ω).im) = m₀ := by
    rw [hg.hasLaw_im.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  have hLp_re : MeasureTheory.MemLp (fun ω ↦ (g ω).re) 2 MeasureTheory.volume :=
    hg.hasLaw_re.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hLp_im : MeasureTheory.MemLp (fun ω ↦ (g ω).im) 2 MeasureTheory.volume :=
    hg.hasLaw_im.memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
  have hint_re_sq : MeasureTheory.Integrable (fun ω ↦ (g ω).re ^ 2) MeasureTheory.volume :=
    hLp_re.integrable_sq
  have hint_im_sq : MeasureTheory.Integrable (fun ω ↦ (g ω).im ^ 2) MeasureTheory.volume :=
    hLp_im.integrable_sq
  have hint_re1 : MeasureTheory.Integrable (fun ω ↦ (g ω).re) MeasureTheory.volume :=
    hLp_re.integrable one_le_two
  have hint_im1 : MeasureTheory.Integrable (fun ω ↦ (g ω).im) MeasureTheory.volume :=
    hLp_im.integrable one_le_two
  have hint_re : MeasureTheory.Integrable (fun ω ↦ ((g ω).re - m₀) ^ 2) MeasureTheory.volume :=
    (hLp_re.sub (MeasureTheory.memLp_const m₀)).integrable_sq
  have hint_im : MeasureTheory.Integrable (fun ω ↦ ((g ω).im - m₀) ^ 2) MeasureTheory.volume :=
    (hLp_im.sub (MeasureTheory.memLp_const m₀)).integrable_sq
  have hre_mom2 : (∫ ω, (g ω).re ^ 2) = (v : ℝ) + m₀ ^ 2 := by
    have hv := ProbabilityTheory.variance_eq_sub hLp_re
    rw [hre_var, hre_mean] at hv
    dsimp only [Pi.pow_apply] at hv
    linarith
  have him_mom2 : (∫ ω, (g ω).im ^ 2) = (v : ℝ) + m₀ ^ 2 := by
    have hv := ProbabilityTheory.variance_eq_sub hLp_im
    rw [him_var, him_mean] at hv
    dsimp only [Pi.pow_apply] at hv
    linarith
  have h1 : (∫ ω, ((g ω).re - m₀) ^ 2) = (v : ℝ) := by
    have hexp : (fun ω ↦ ((g ω).re - m₀) ^ 2) =
        fun ω ↦ (g ω).re ^ 2 - 2 * m₀ * (g ω).re + m₀ ^ 2 := by
      ext ω; ring
    have hint_sub : MeasureTheory.Integrable
        (fun ω ↦ (g ω).re ^ 2 - 2 * m₀ * (g ω).re) MeasureTheory.volume :=
      hint_re_sq.sub (hint_re1.const_mul (2 * m₀))
    rw [hexp, MeasureTheory.integral_add hint_sub (MeasureTheory.integrable_const (m₀ ^ 2)),
      MeasureTheory.integral_sub hint_re_sq (hint_re1.const_mul (2 * m₀)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, hre_mom2, hre_mean]
    simp only [MeasureTheory.probReal_univ, one_smul]
    ring
  have h2 : (∫ ω, ((g ω).im - m₀) ^ 2) = (v : ℝ) := by
    have hexp : (fun ω ↦ ((g ω).im - m₀) ^ 2) =
        fun ω ↦ (g ω).im ^ 2 - 2 * m₀ * (g ω).im + m₀ ^ 2 := by
      ext ω; ring
    have hint_sub : MeasureTheory.Integrable
        (fun ω ↦ (g ω).im ^ 2 - 2 * m₀ * (g ω).im) MeasureTheory.volume :=
      hint_im_sq.sub (hint_im1.const_mul (2 * m₀))
    rw [hexp, MeasureTheory.integral_add hint_sub (MeasureTheory.integrable_const (m₀ ^ 2)),
      MeasureTheory.integral_sub hint_im_sq (hint_im1.const_mul (2 * m₀)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, him_mom2, him_mean]
    simp only [MeasureTheory.probReal_univ, one_smul]
    ring
  have hnorm : (fun ω ↦ ‖g ω - gLos‖ ^ 2) =
      fun ω ↦ ((g ω).re - m₀) ^ 2 + ((g ω).im - m₀) ^ 2 := by
    ext ω
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, gLos]
    ring
  rw [hnorm, MeasureTheory.integral_add hint_re hint_im, h1, h2]
  have hden : (0 : ℝ) < 2 * (κ + 1) := by linarith
  rw [Real.coe_toNNReal _ (div_nonneg hη hden.le)]
  field_simp
  ring

/-- **Deterministic LOS limit as `\kappa \to \infty`**: for any family `g κ` satisfying
`IsRicianGain (g κ) κ η volume` for `0 ≤ κ` (`0 ≤ η`), the mean-square fading deviation from
the deterministic LOS component converges to `0` as `κ → ∞`. -/
theorem ricianGain_meanSq_sub_los_tendsto_zero {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    {g : ℝ → Ω → ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hg : ∀ κ : ℝ, 0 ≤ κ → IsRicianGain (g κ) κ η MeasureTheory.volume) :
    Filter.Tendsto
      (fun κ : ℝ ↦
        let m₀ : ℝ := √(κ * η / (2 * (κ + 1)))
        ∫ ω, ‖g κ ω - (⟨m₀, m₀⟩ : ℂ)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun κ : ℝ ↦ η / (κ + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with κ hκ
  exact (ricianGain_meanSq_sub_los_eq (hg κ hκ) hκ hη).symm

/-- Equivalence between maximizing the per-subcarrier rate `\Delta f \log_2(1 + p_k^{(m)}
\gamma_k^{(m)})` and maximizing the received SNR product `p_k^{(m)} \gamma_k^{(m)}` when
`0 < df`, `0 ≤ p k m`, and `0 ≤ γ k m`. -/
theorem mem_optimalUserSet_iff_rate_max {K M : ℕ} {df : ℝ} (hdf : 0 < df)
    {p γ : Fin K → Fin M → ℝ} (hp : ∀ k m, 0 ≤ p k m) (hγ : ∀ k m, 0 ≤ γ k m)
    (m : Fin M) (k₀ : Fin K) :
    (∀ k : Fin K,
      df * Real.logb 2 (1 + p k m * γ k m) ≤
        df * Real.logb 2 (1 + p k₀ m * γ k₀ m)) ↔
      k₀ ∈ optimalUserSet p γ m := by
  rw [mem_optimalUserSet_iff]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have hlogb := (mul_le_mul_iff_of_pos_left hdf).mp (h k)
    simp only [Real.logb] at hlogb
    have hlog := (div_le_div_iff_of_pos_right hlog2).mp hlogb
    have hp_nn : 0 ≤ p k m * γ k m := mul_nonneg (hp k m) (hγ k m)
    have hp₀_nn : 0 ≤ p k₀ m * γ k₀ m := mul_nonneg (hp k₀ m) (hγ k₀ m)
    have h1 := (Real.log_le_log_iff (by linarith) (by linarith)).mp hlog
    linarith
  · have hp_nn : 0 ≤ p k m * γ k m := mul_nonneg (hp k m) (hγ k m)
    have hp₀_nn : 0 ≤ p k₀ m * γ k₀ m := mul_nonneg (hp k₀ m) (hγ k₀ m)
    have hlog : Real.log (1 + p k m * γ k m) ≤ Real.log (1 + p k₀ m * γ k₀ m) :=
      Real.log_le_log (by linarith) (by linarith [h k])
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hlog2.le) hdf.le

/-- **Subcarrier allocation KKT argmax condition**: at any KKT point with `0 < df` and
`0 ≤ γ k m`, any user `k₀` receiving a strictly positive subcarrier weight `0 < B k₀ m` belongs
to `optimalUserSet p γ m`, maximizing `p k m * γ k m` across all users `k`. -/
theorem isJSPAKKTPoint_subcarrier_argmax {K M : ℕ} {df : ℝ} (hdf : 0 < df)
    {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m) {P : Fin K → ℝ}
    {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    {k₀ : Fin K} {m : Fin M} (hB : 0 < B k₀ m) :
    k₀ ∈ optimalUserSet p γ m := by
  rw [← mem_optimalUserSet_iff_rate_max hdf hkkt.2.2.2.2.2.2.1.2.2.2 hγ m k₀]
  intro k
  have hcomb_eq := isJSPAKKTPoint_combined_B_eq hkkt k₀ m
  have hrate_eq : df * Real.logb 2 (1 + p k₀ m * γ k₀ m) = lam m := by
    rcases mul_eq_zero.1 hcomb_eq with h0 | h0
    · exact absurd h0 hB.ne'
    · linarith
  linarith [isJSPAKKTPoint_combined_B_le hkkt k m, hrate_eq]

/-- **Power allocation KKT argmax condition**: at any KKT point with `0 < df`, any subcarrier
`m₀` receiving strictly positive power `0 < p k m₀` maximizes the marginal rate ratio
`\gamma_k^{(m)} b_k^{(m)} / (1 + p_k^{(m)} \gamma_k^{(m)})` over all subcarriers `m`. -/
theorem isJSPAKKTPoint_power_argmax {K M : ℕ} {df : ℝ} (hdf : 0 < df)
    {γ : Fin K → Fin M → ℝ} {P : Fin K → ℝ}
    {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    {k : Fin K} {m₀ : Fin M} (hp : 0 < p k m₀) :
    ∀ m : Fin M,
      γ k m * B k m / (1 + p k m * γ k m) ≤
        γ k m₀ * B k m₀ / (1 + p k m₀ * γ k m₀) := by
  intro m
  have hcomb_eq := isJSPAKKTPoint_combined_p_eq hkkt k m₀
  have hratio_eq : df * γ k m₀ * B k m₀ / (Real.log 2 * (1 + p k m₀ * γ k m₀)) = μ k := by
    rcases mul_eq_zero.1 hcomb_eq with h0 | h0
    · exact absurd h0 hp.ne'
    · linarith
  have hratio_le : df * γ k m * B k m / (Real.log 2 * (1 + p k m * γ k m)) ≤
      df * γ k m₀ * B k m₀ / (Real.log 2 * (1 + p k m₀ * γ k m₀)) := by
    linarith [isJSPAKKTPoint_combined_p_le hkkt k m, hratio_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < df / Real.log 2 := div_pos hdf hlog2
  have hrew : ∀ m' : Fin M,
      df * γ k m' * B k m' / (Real.log 2 * (1 + p k m' * γ k m')) =
        (df / Real.log 2) * (γ k m' * B k m' / (1 + p k m' * γ k m')) := by
    intro m'
    rw [← div_div]
    ring
  rw [hrew m, hrew m₀] at hratio_le
  exact (mul_le_mul_iff_of_pos_left hc).mp hratio_le

/-- **Binary water-filling argmax reduction**: at any KKT point with `0 < df`, `0 < γ k m`,
`0 < μ k`, binary subcarrier indicators `B k m ∈ {0, 1}`, and strictly positive power on every
allocated subcarrier (`B k m = 1 → 0 < p k m`), maximizing the marginal rate ratio
`\gamma_k^{(m)} b_k^{(m)} / (1 + p_k^{(m)} \gamma_k^{(m)})` is equivalent to maximizing `B k m`. -/
theorem isJSPAKKTPoint_power_argmax_iff_subcarrier_argmax {K M : ℕ} {df : ℝ} (hdf : 0 < df)
    {γ : Fin K → Fin M → ℝ} {P : Fin K → ℝ}
    {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    (k : Fin K) (hγ : ∀ m, 0 < γ k m) (hμ : 0 < μ k)
    (hbin : ∀ m, B k m = 0 ∨ B k m = 1) (hp_act : ∀ m, B k m = 1 → 0 < p k m)
    (m₀ : Fin M) :
    (∀ m : Fin M,
      γ k m * B k m / (1 + p k m * γ k m) ≤
        γ k m₀ * B k m₀ / (1 + p k m₀ * γ k m₀)) ↔
      ∀ m : Fin M, B k m ≤ B k m₀ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΔ : 0 < df / (μ k * Real.log 2) := div_pos hdf (mul_pos hμ hlog2)
  have hratio : ∀ m : Fin M,
      γ k m * B k m / (1 + p k m * γ k m) = B k m / (df / (μ k * Real.log 2)) := by
    intro m
    rcases hbin m with h0 | h1
    · simp [h0]
    · exact (isJSPAKKTPoint_binary_waterFilling hdf hkkt k m (hγ m) hμ
        (Or.inr h1) (hp_act m h1)).2
  simp_rw [hratio, div_le_div_iff_of_pos_right hΔ]

end Papers.arxiv_2512_18600

end
