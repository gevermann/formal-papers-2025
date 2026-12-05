module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2506_02735.GeometryAndPlacement

/-!
# Spatially Non-Stationary Channel Model, Uplink SINR, and Closed-Form MRC Rate Expressions

This module formalizes Sections II-C, II-D, and III-A (along with the auxiliary vectors of
Appendix A) of Min Fu, Lipeng Zhu, and Rui Zhang, *Extremely Large-Scale Movable Antenna-Enabled
Multiuser Communications: Modeling and Optimization* (`arXiv:2506.02735v1`), including the
near-field LoS/NLoS UPA channel model, Dirichlet spatial correlation kernel, uplink signal
decomposition, instantaneous SINR, and closed-form maximum-ratio combining (MRC) rate
approximation expressions.

## Main declarations

* `Papers.arxiv_2506_02735.waveVec`, `Papers.arxiv_2506_02735.ulaResponse`,
  `Papers.arxiv_2506_02735.upaResponse`, `Papers.arxiv_2506_02735.dirichletRatio`,
  `Papers.arxiv_2506_02735.spatialCorrFactor`,
  `Papers.arxiv_2506_02735.normSq_upaResponse_inner_eq_spatialCorrFactor`:
  normalized wave vector $\bm{u}_k(\mathbf{r})$, 1D ULA and 2D UPA steering vectors, and the
  Dirichlet-kernel squared-inner-product identity for $[\bm{\bar{\varphi}}_{k,i}]_{\tilde{n}}$.
* `Papers.arxiv_2506_02735.losSubarrayChannel`, `Papers.arxiv_2506_02735.subarrayChannel`,
  `Papers.arxiv_2506_02735.selectedChannel`,
  `Papers.arxiv_2506_02735.selectedChannel_inner_eq_weighted_sum`:
  spatially non-stationary subarray channel and virtual-to-active mapping
  $(\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k$.
* `Papers.arxiv_2506_02735.uplinkReceivedSignal`,
  `Papers.arxiv_2506_02735.combinedUplinkSignal`,
  `Papers.arxiv_2506_02735.combinedUplinkSignal_eq_desired_add_interference_add_noise`,
  `Papers.arxiv_2506_02735.instSINR`:
  uplink received signal decomposition and instantaneous SINR $\gamma_k$.
* `Papers.arxiv_2506_02735.totalPathGain`, `Papers.arxiv_2506_02735.ricianRatio`,
  `Papers.arxiv_2506_02735.auxF`, `Papers.arxiv_2506_02735.auxFCorr`,
  `Papers.arxiv_2506_02735.auxG`, `Papers.arxiv_2506_02735.auxQ`,
  `Papers.arxiv_2506_02735.approxMRCSINR`, `Papers.arxiv_2506_02735.approxMRCRate`,
  `Papers.arxiv_2506_02735.approxWeightedSumRate`:
  closed-form approximate MRC SINR $\tilde{\gamma}_k^{\mathrm{MR}}$, rate
  $\tilde{R}_k^{\mathrm{MR}}$, and expected weighted sum rate.

## Source correspondence

* Section II-C (`\label{subsec:channel}`, Eq. (15)): `subarrayAperture`, `rayleighDistance`,
  `waveVec`, `ulaResponse`, `upaResponse`, `losSubarrayChannel`, `subarrayChannel`,
  `selectedChannel`.
* Section II-D (`\label{subsec:metric}`, Eq. (16), Eq. (17)):
  `uplinkReceivedSignal`, `combinedUplinkSignal`,
  `combinedUplinkSignal_eq_desired_add_interference_add_noise`, `instSINR`.
* Section III-A (`\label{subsec:MRCapprox}`, Eq. (25)) & Appendix A: `dirichletRatio`,
  `spatialCorrFactor`,
  `normSq_upaResponse_inner_eq_spatialCorrFactor`, `totalPathGain`, `ricianRatio`, `auxF`,
  `auxFCorr`, `auxG`, `auxQ`, `approxMRCSINR`, `approxMRCRate`, `approxWeightedSumRate`.

## Formalization note

* In Appendix A (`\label{Eq:proofA13}` vs. `\label{Eq:proofA21}` and `\label{Eq:fdefine}`),
  factoring $M \bm{1}_N^{\sf T}\bm{\Phi}(\bm{\bar{\beta}}_k^{\circ 2} \circ \bm{\bar{f}}_k)$ from
  $M \beta_{\mathrm{NLoS},k}^2 +
  2 M \xi_{\mathrm{LoS},k}\beta_{\mathrm{LoS},k}\beta_{\mathrm{NLoS},k}$
  corresponds to the unit-normalized factor $(2\kappa_k \xi_{\mathrm{LoS},k} + 1)/(\kappa_k
  \xi_{\mathrm{LoS},k} + 1)^2$ (`auxFCorr`), whereas `\label{Eq:fdefine}` includes an extra
  multiplicative factor of $M$ (`auxF`). Both `auxF` and `auxFCorr` are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix Kronecker

/-! ### Section II-C: Spatially non-stationary channel model and Dirichlet correlation factor -/

section ChannelModel

/-- Maximum physical dimension (diagonal aperture)
$D_{\mathrm{subarray}} = \sqrt{(M_{\mathrm{H}} - 1)^2 d_{\mathrm{H}}^2 +
(M_{\mathrm{V}} - 1)^2 d_{\mathrm{V}}^2}$ of an $M_{\mathrm{H}} \times M_{\mathrm{V}}$ uniform
planar subarray with inter-element spacings $d_{\mathrm{H}}$ and $d_{\mathrm{V}}$. -/
noncomputable def subarrayAperture (MH MV : ℕ) (dH dV : ℝ) : ℝ :=
  Real.sqrt (((MH : ℝ) - 1) ^ 2 * dH ^ 2 + ((MV : ℝ) - 1) ^ 2 * dV ^ 2)

theorem subarrayAperture_def (MH MV : ℕ) (dH dV : ℝ) :
    subarrayAperture MH MV dH dV =
      Real.sqrt (((MH : ℝ) - 1) ^ 2 * dH ^ 2 + ((MV : ℝ) - 1) ^ 2 * dV ^ 2) := rfl

/-- The subarray aperture $D_{\mathrm{subarray}}$ is always non-negative. -/
theorem subarrayAperture_nonneg (MH MV : ℕ) (dH dV : ℝ) :
    0 ≤ subarrayAperture MH MV dH dV :=
  Real.sqrt_nonneg _

/-- Rayleigh (far-field boundary) distance $2 D^2 / \lambda$ associated with an array aperture $D$
and carrier wavelength $\lambda$. -/
noncomputable def rayleighDistance (D lam : ℝ) : ℝ := 2 * D ^ 2 / lam

theorem rayleighDistance_def (D lam : ℝ) : rayleighDistance D lam = 2 * D ^ 2 / lam := rfl

/-- The Rayleigh distance $2 D^2 / \lambda$ is non-negative for any aperture $D$ and non-negative
wavelength $\lambda \ge 0$. -/
theorem rayleighDistance_nonneg (D : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ rayleighDistance D lam :=
  div_nonneg (by positivity) hlam

/-- Maximum physical aperture $D_{\mathrm{XL-MA}} = \max_{\tilde{n}, \tilde{n}'}
\|\mathbf{r}_{\tilde{n}} - \mathbf{r}_{\tilde{n}'}\|$ across all candidate positions of the
XL-MA region (`Section II-C`, Eq. (6)). -/
noncomputable def xlmaAperture {N₀ : ℕ} (r : Fin N₀ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N₀ × Fin N₀ ↦ ‖r p.1 - r p.2‖₊ : NNReal) : ℝ)

theorem xlmaAperture_def {N₀ : ℕ} (r : Fin N₀ → EuclideanSpace ℝ (Fin 3)) :
    xlmaAperture r =
      (((Finset.univ ×ˢ Finset.univ).sup fun p : Fin N₀ × Fin N₀ ↦
        ‖r p.1 - r p.2‖₊ : NNReal) : ℝ) := rfl

/-- The XL-MA array aperture $D_{\mathrm{XL-MA}}$ is always non-negative. -/
theorem xlmaAperture_nonneg {N₀ : ℕ} (r : Fin N₀ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ xlmaAperture r :=
  NNReal.coe_nonneg _

/-- The Euclidean separation $\|\mathbf{r}_{\tilde{n}} - \mathbf{r}_{\tilde{n}'}\|$ between any
two candidate positions is bounded above by $D_{\mathrm{XL-MA}}$. -/
theorem norm_sub_le_xlmaAperture {N₀ : ℕ} (r : Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (n n' : Fin N₀) : ‖r n - r n'‖ ≤ xlmaAperture r := by
  rw [xlmaAperture_def, ← coe_nnNorm, NNReal.coe_le_coe]
  let f : Fin N₀ × Fin N₀ → NNReal := fun p ↦ ‖r p.1 - r p.2‖₊
  have hmem : (n, n') ∈ (Finset.univ : Finset (Fin N₀)) ×ˢ (Finset.univ : Finset (Fin N₀)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ n, Finset.mem_univ n'⟩
  exact show f (n, n') ≤ ((Finset.univ : Finset (Fin N₀)) ×ˢ (Finset.univ : Finset (Fin N₀))).sup f
    from Finset.le_sup (f := f) hmem

/-- Subarray far-field condition $\|\mathbf{r}_{\tilde{n}} - \mathbf{t}_k\| >
2 D_{\mathrm{subarray}}^2 / \lambda$ (`Section II-C`, Eq. (5)). -/
def IsSubarrayFarField {K N₀ : ℕ} (MH MV : ℕ) (dH dV lam : ℝ)
    (r : Fin N₀ → EuclideanSpace ℝ (Fin 3)) (t : Fin K → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k n₀, rayleighDistance (subarrayAperture MH MV dH dV) lam < ‖r n₀ - t k‖

/-- Whole-array XL-MA near-field condition $\|\mathbf{r}_{\tilde{n}} - \mathbf{t}_k\| <
2 D_{\mathrm{XL-MA}}^2 / \lambda$ (`Section II-C`, Eq. (6)). -/
def IsXLMANearField {K N₀ : ℕ} (lam : ℝ)
    (r : Fin N₀ → EuclideanSpace ℝ (Fin 3)) (t : Fin K → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ k n₀, ‖r n₀ - t k‖ < rayleighDistance (xlmaAperture r) lam

/-- Normalized wave direction vector $\bm{u}_k(\mathbf{r}) = (\mathbf{t}_k - \mathbf{r}) /
\|\mathbf{t}_k - \mathbf{r}\| \in \mathbb{R}^3$ pointing from a subarray center $\mathbf{r}$ toward
a user grid center $\mathbf{t}_k$. -/
noncomputable def waveVec (r t : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖t - r‖)⁻¹ • (t - r)

theorem waveVec_def (r t : EuclideanSpace ℝ (Fin 3)) :
    waveVec r t = (‖t - r‖)⁻¹ • (t - r) := rfl

@[simp, grind =]
theorem waveVec_apply (r t : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    waveVec r t i = (‖t - r‖)⁻¹ * (t i - r i) := rfl

/-- Whenever the user position $\mathbf{t}$ and antenna position $\mathbf{r}$ are distinct, the
normalized wave vector $\bm{u}(\mathbf{r})$ has unit Euclidean norm. -/
theorem norm_waveVec_eq_one {r t : EuclideanSpace ℝ (Fin 3)} (h : t ≠ r) :
    ‖waveVec r t‖ = 1 := by
  rw [waveVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))

/-- One-dimensional uniform linear array (ULA) steering response vector
$\mathbf{a}_{M'}(u') = [e^{-\jmath \frac{2\pi}{\lambda} \Delta' m u'}]_{m=0}^{M'-1}
\in \mathbb{C}^{M'}$ with 0-indexed antenna elements `m : Fin M'`, carrier wavelength $\lambda$,
inter-element spacing $\Delta'$, and directional cosine $u'$. -/
noncomputable def ulaResponse (M' : ℕ) (lam delta u' : ℝ) : Fin M' → ℂ :=
  fun (m : Fin M') ↦ Complex.exp (-Complex.I * ((2 * Real.pi / lam) * delta * (m : ℝ) * u'))

theorem ulaResponse_def (M' : ℕ) (lam delta u' : ℝ) :
    ulaResponse M' lam delta u' =
      fun m : Fin M' ↦
        Complex.exp (-Complex.I * ((2 * Real.pi / lam) * delta * (m : ℝ) * u')) := rfl

@[simp, grind =]
theorem ulaResponse_apply (M' : ℕ) (lam delta u' : ℝ) (m : Fin M') :
    ulaResponse M' lam delta u' m =
      Complex.exp (-Complex.I * ((2 * Real.pi / lam) * delta * (m : ℝ) * u')) := rfl

/-- Every entry of the 1D ULA steering vector has unit complex modulus. -/
theorem norm_ulaResponse_apply (M' : ℕ) (lam delta u' : ℝ) (m : Fin M') :
    ‖ulaResponse M' lam delta u' m‖ = 1 := by
  rw [ulaResponse_apply]
  have hform :
      -Complex.I * ((2 * Real.pi / lam) * delta * (m : ℝ) * u') =
        ((-(2 * Real.pi / lam * delta * (m : ℝ) * u') : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hform]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every entry of the 1D ULA steering vector has unit complex squared norm. -/
theorem normSq_ulaResponse_apply (M' : ℕ) (lam delta u' : ℝ) (m : Fin M') :
    Complex.normSq (ulaResponse M' lam delta u' m) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_ulaResponse_apply, one_pow]

/-- The product of the conjugate of a 1D ULA steering entry with itself is $1$. -/
theorem star_mul_ulaResponse_self (M' : ℕ) (lam delta u' : ℝ) (m : Fin M') :
    star (ulaResponse M' lam delta u' m) * ulaResponse M' lam delta u' m = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_ulaResponse_apply,
    Complex.ofReal_one, one_pow]

/-- The conjugate dot product $\mathbf{a}_{M'}(u')^{\sf H} \mathbf{a}_{M'}(u')$ of a 1D ULA
steering vector with itself equals the number of antenna elements $M'$. -/
theorem ulaResponse_conj_dotProduct_self (M' : ℕ) (lam delta u' : ℝ) :
    ∑ m : Fin M', star (ulaResponse M' lam delta u' m) * ulaResponse M' lam delta u' m =
      (M' : ℂ) := by
  simp only [star_mul_ulaResponse_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Two-dimensional uniform planar array (UPA) steering response vector
$\mathbf{a}(\bm{u}) = \mathbf{a}_{M_{\mathrm{V}}}(u_z) \otimes \mathbf{a}_{M_{\mathrm{H}}}(u_y)$
indexed by the vertical-horizontal antenna pair `(mv, mh) : Fin MV × Fin MH`, where
$u_z = \bm{u}[2]$ and $u_y = \bm{u}[1]$. -/
noncomputable def upaResponse (MV MH : ℕ) (lam dV dH : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Fin MV × Fin MH → ℂ :=
  fun p ↦ ulaResponse MV lam dV (u 2) p.1 * ulaResponse MH lam dH (u 1) p.2

theorem upaResponse_def (MV MH : ℕ) (lam dV dH : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    upaResponse MV MH lam dV dH u =
      fun p : Fin MV × Fin MH ↦
        ulaResponse MV lam dV (u 2) p.1 * ulaResponse MH lam dH (u 1) p.2 := rfl

@[simp, grind =]
theorem upaResponse_apply (MV MH : ℕ) (lam dV dH : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (p : Fin MV × Fin MH) :
    upaResponse MV MH lam dV dH u p =
      ulaResponse MV lam dV (u 2) p.1 * ulaResponse MH lam dH (u 1) p.2 := rfl

/-- Every entry of the 2D UPA steering vector has unit complex modulus. -/
theorem norm_upaResponse_apply (MV MH : ℕ) (lam dV dH : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (p : Fin MV × Fin MH) :
    ‖upaResponse MV MH lam dV dH u p‖ = 1 := by
  rw [upaResponse_apply, norm_mul, norm_ulaResponse_apply, norm_ulaResponse_apply, mul_one]

/-- Every entry of the 2D UPA steering vector has unit complex squared norm. -/
theorem normSq_upaResponse_apply (MV MH : ℕ) (lam dV dH : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (p : Fin MV × Fin MH) :
    Complex.normSq (upaResponse MV MH lam dV dH u p) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_upaResponse_apply, one_pow]

/-- The conjugate inner product $\mathbf{a}(\bm{u}_k)^{\sf H} \mathbf{a}(\bm{u}_i)$ of two 2D UPA
steering vectors factors as the product of the vertical and horizontal 1D ULA inner products. -/
theorem upaResponse_conj_dotProduct_eq_mul (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) :
    (∑ p : Fin MV × Fin MH,
        star (upaResponse MV MH lam dV dH uk p) * upaResponse MV MH lam dV dH ui p) =
      (∑ mv : Fin MV, star (ulaResponse MV lam dV (uk 2) mv) * ulaResponse MV lam dV (ui 2) mv) *
      (∑ mh : Fin MH,
        star (ulaResponse MH lam dH (uk 1) mh) * ulaResponse MH lam dH (ui 1) mh) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun mv _ ↦ Finset.sum_congr rfl fun mh _ ↦ ?_
  simp only [upaResponse_apply, star_mul']; ring

/-- The conjugate inner product $\mathbf{a}(\bm{u})^{\sf H} \mathbf{a}(\bm{u})$ of a 2D UPA
steering vector with itself equals the total number of subarray elements
$M = M_{\mathrm{V}} M_{\mathrm{H}}$. -/
theorem upaResponse_conj_dotProduct_self (MV MH : ℕ) (lam dV dH : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ p : Fin MV × Fin MH,
        star (upaResponse MV MH lam dV dH u p) * upaResponse MV MH lam dV dH u p =
      ((MV * MH : ℕ) : ℂ) := by
  rw [upaResponse_conj_dotProduct_eq_mul, ulaResponse_conj_dotProduct_self,
    ulaResponse_conj_dotProduct_self, Nat.cast_mul]

/-- One-dimensional squared Dirichlet kernel
$\frac{\sin^2(M' \theta)}{\sin^2(\theta)}$ (continuously extended by $(M')^2$ when
$\sin \theta = 0$) appearing in the vertical and horizontal spatial correlation factors between
users $k$ and $i$. -/
noncomputable def dirichletRatio (M' : ℕ) (θ : ℝ) : ℝ :=
  if Real.sin θ = 0 then (M' : ℝ) ^ 2 else Real.sin ((M' : ℝ) * θ) ^ 2 / Real.sin θ ^ 2

theorem dirichletRatio_def (M' : ℕ) (θ : ℝ) :
    dirichletRatio M' θ =
      if Real.sin θ = 0 then (M' : ℝ) ^ 2 else Real.sin ((M' : ℝ) * θ) ^ 2 / Real.sin θ ^ 2 := rfl

/-- Off the removable singularity $\sin \theta = 0$, `dirichletRatio` equals
$\sin^2(M'\theta) / \sin^2(\theta)$. -/
theorem dirichletRatio_eq_div_of_sin_ne_zero (M' : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    dirichletRatio M' θ = Real.sin ((M' : ℝ) * θ) ^ 2 / Real.sin θ ^ 2 := by
  simp [dirichletRatio_def, hsin]

/-- At the removable singularity $\sin \theta = 0$, `dirichletRatio` takes its continuous limit
$(M')^2$. -/
theorem dirichletRatio_eq_sq_of_sin_eq_zero (M' : ℕ) {θ : ℝ} (hsin : Real.sin θ = 0) :
    dirichletRatio M' θ = (M' : ℝ) ^ 2 := by
  simp [dirichletRatio_def, hsin]

/-- The squared Dirichlet kernel is always non-negative. -/
theorem dirichletRatio_nonneg (M' : ℕ) (θ : ℝ) : 0 ≤ dirichletRatio M' θ := by
  rw [dirichletRatio_def]
  split_ifs
  · exact sq_nonneg _
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Two-dimensional UPA spatial correlation factor
$[\bm{\bar{\varphi}}_{k,i}]_{\tilde{n}} =
\frac{\sin^2(M_{\mathrm{V}} \pi \frac{d_{\mathrm{V}}}{\lambda}(u_{k,z} - u_{i,z}))}
{\sin^2(\pi \frac{d_{\mathrm{V}}}{\lambda}(u_{k,z} - u_{i,z}))}
\frac{\sin^2(M_{\mathrm{H}} \pi \frac{d_{\mathrm{H}}}{\lambda}(u_{k,y} - u_{i,y}))}
{\sin^2(\pi \frac{d_{\mathrm{H}}}{\lambda}(u_{k,y} - u_{i,y}))}$ (with removable singularities
filled by $M_{\mathrm{V}}^2$ and $M_{\mathrm{H}}^2$) between wave vectors $\bm{u}_k$ and
$\bm{u}_i$. -/
noncomputable def spatialCorrFactor (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dirichletRatio MV (Real.pi * (dV / lam) * (uk 2 - ui 2)) *
    dirichletRatio MH (Real.pi * (dH / lam) * (uk 1 - ui 1))

theorem spatialCorrFactor_def (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) :
    spatialCorrFactor MV MH lam dV dH uk ui =
      dirichletRatio MV (Real.pi * (dV / lam) * (uk 2 - ui 2)) *
        dirichletRatio MH (Real.pi * (dH / lam) * (uk 1 - ui 1)) := rfl

/-- The 2D spatial correlation factor $[\bm{\bar{\varphi}}_{k,i}]_{\tilde{n}}$ is non-negative. -/
theorem spatialCorrFactor_nonneg (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) : 0 ≤ spatialCorrFactor MV MH lam dV dH uk ui :=
  mul_nonneg (dirichletRatio_nonneg _ _) (dirichletRatio_nonneg _ _)

/-- The 2D spatial correlation factor is symmetric in the two wave vectors $\bm{u}_k$ and
$\bm{u}_i$. -/
theorem spatialCorrFactor_comm (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) :
    spatialCorrFactor MV MH lam dV dH uk ui = spatialCorrFactor MV MH lam dV dH ui uk := by
  have hdir : ∀ (M' : ℕ) (a : ℝ), dirichletRatio M' (-a) = dirichletRatio M' a := fun M' a ↦ by
    simp only [dirichletRatio_def, mul_neg, Real.sin_neg, neg_eq_zero, neg_sq]
  have h1 :
      Real.pi * (dV / lam) * (ui 2 - uk 2) = -(Real.pi * (dV / lam) * (uk 2 - ui 2)) := by ring
  have h2 :
      Real.pi * (dH / lam) * (ui 1 - uk 1) = -(Real.pi * (dH / lam) * (uk 1 - ui 1)) := by ring
  simp only [spatialCorrFactor_def, h1, h2, hdir]

private lemma normSq_exp_two_mul_I_sub_one (α : ℝ) :
    Complex.normSq (Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) - 1) = 4 * Real.sin α ^ 2 := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, add_zero, zero_add, Complex.one_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hcos : Real.cos (2 * α) = Real.cos α ^ 2 - Real.sin α ^ 2 := Real.cos_two_mul' α
  have hsin : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
  have hpyth : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  calc
    (Real.cos (2 * α) - 1) * (Real.cos (2 * α) - 1) + Real.sin (2 * α) * Real.sin (2 * α)
      = (Real.cos α ^ 2 - Real.sin α ^ 2 - (Real.sin α ^ 2 + Real.cos α ^ 2)) ^ 2 +
          (2 * Real.sin α * Real.cos α) ^ 2 := by rw [hcos, hsin, hpyth]; ring
    _ = 4 * Real.sin α ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
    _ = 4 * Real.sin α ^ 2 := by rw [hpyth, mul_one]

private lemma star_ulaResponse_mul_ulaResponse (M' : ℕ) (lam delta uk ui : ℝ) (m : Fin M') :
    star (ulaResponse M' lam delta uk m) * ulaResponse M' lam delta ui m =
      Complex.exp
        (((2 * (Real.pi * (delta / lam) * (uk - ui)) : ℝ) : ℂ) * Complex.I) ^ (m : ℕ) := by
  rw [ulaResponse_apply, ulaResponse_apply, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_div₀, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

/-- Polynomial-form Dirichlet-kernel identity for 1D ULA steering vectors: for all parameters
$M'$, $\lambda$, $\Delta'$, $u_k$, and $u_i$,
$|\mathbf{a}_{M'}(u_k)^{\sf H} \mathbf{a}_{M'}(u_i)|^2
\sin^2(\pi \frac{\Delta'}{\lambda}(u_k - u_i))
= \sin^2(M' \pi \frac{\Delta'}{\lambda}(u_k - u_i))$. -/
theorem normSq_ulaResponse_inner_mul_sin_sq (M' : ℕ) (lam delta uk ui : ℝ) :
    Complex.normSq
        (∑ m : Fin M', star (ulaResponse M' lam delta uk m) * ulaResponse M' lam delta ui m) *
      Real.sin (Real.pi * (delta / lam) * (uk - ui)) ^ 2 =
    Real.sin ((M' : ℝ) * (Real.pi * (delta / lam) * (uk - ui))) ^ 2 := by
  set θ : ℝ := Real.pi * (delta / lam) * (uk - ui)
  set z : ℂ := Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
  have hsum :
      (∑ m : Fin M', star (ulaResponse M' lam delta uk m) * ulaResponse M' lam delta ui m) =
        ∑ m ∈ Finset.range M', z ^ m := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ z ^ m) M']
    refine Finset.sum_congr rfl fun m _ ↦ star_ulaResponse_mul_ulaResponse M' lam delta uk ui m
  rw [hsum]
  have hgeom : (∑ m ∈ Finset.range M', z ^ m) * (z - 1) = z ^ M' - 1 := geom_sum_mul z M'
  have hnorm_geom :
      Complex.normSq (∑ m ∈ Finset.range M', z ^ m) * Complex.normSq (z - 1) =
        Complex.normSq (z ^ M' - 1) := by rw [← Complex.normSq_mul, hgeom]
  have hz1 : Complex.normSq (z - 1) = 4 * Real.sin θ ^ 2 := normSq_exp_two_mul_I_sub_one θ
  have hzM : z ^ M' = Complex.exp (((2 * ((M' : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hzM1 : Complex.normSq (z ^ M' - 1) = 4 * Real.sin ((M' : ℝ) * θ) ^ 2 := by
    rw [hzM]; exact normSq_exp_two_mul_I_sub_one ((M' : ℝ) * θ)
  rw [hz1, hzM1] at hnorm_geom
  linarith

/-- Unconditional closed-form Dirichlet-kernel expression for the squared inner product of two 1D
ULA steering vectors (including at the removable singularity $\sin(\pi \frac{\Delta'}{\lambda}
(u_k - u_i)) = 0$, where both sides equal $(M')^2$). -/
theorem normSq_ulaResponse_inner_eq_dirichletRatio (M' : ℕ) (lam delta uk ui : ℝ) :
    Complex.normSq
        (∑ m : Fin M', star (ulaResponse M' lam delta uk m) * ulaResponse M' lam delta ui m) =
      dirichletRatio M' (Real.pi * (delta / lam) * (uk - ui)) := by
  set θ : ℝ := Real.pi * (delta / lam) * (uk - ui)
  by_cases hsin : Real.sin θ = 0
  · rw [dirichletRatio_eq_sq_of_sin_eq_zero M' hsin]
    set z : ℂ := Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
    have hz_eq : z = 1 := by
      have hnorm0 : Complex.normSq (z - 1) = 0 := by
        rw [normSq_exp_two_mul_I_sub_one θ, hsin]; ring
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hnorm0)
    have hsum :
        (∑ m : Fin M', star (ulaResponse M' lam delta uk m) * ulaResponse M' lam delta ui m) =
          (M' : ℂ) := by
      calc (∑ m : Fin M', star (ulaResponse M' lam delta uk m) * ulaResponse M' lam delta ui m)
        _ = ∑ m : Fin M', z ^ (m : ℕ) :=
            Finset.sum_congr rfl fun m _ ↦ star_ulaResponse_mul_ulaResponse M' lam delta uk ui m
        _ = ∑ _m : Fin M', (1 : ℂ) := by simp [hz_eq]
        _ = (M' : ℂ) := by simp
    rw [hsum, Complex.normSq_natCast, sq]
  · rw [dirichletRatio_eq_div_of_sin_ne_zero M' hsin, eq_div_iff (pow_ne_zero 2 hsin)]
    exact normSq_ulaResponse_inner_mul_sin_sq M' lam delta uk ui

/-- Unconditional Dirichlet-kernel factorization of the squared inner product
$|\mathbf{a}(\bm{u}_k)^{\sf H} \mathbf{a}(\bm{u}_i)|^2$ of two 2D UPA steering vectors into the
spatial correlation factor $[\bm{\bar{\varphi}}_{k,i}]_{\tilde{n}}$. -/
theorem normSq_upaResponse_inner_eq_spatialCorrFactor (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) :
    Complex.normSq
        (∑ p : Fin MV × Fin MH,
          star (upaResponse MV MH lam dV dH uk p) * upaResponse MV MH lam dV dH ui p) =
      spatialCorrFactor MV MH lam dV dH uk ui := by
  rw [upaResponse_conj_dotProduct_eq_mul, Complex.normSq_mul,
    normSq_ulaResponse_inner_eq_dirichletRatio MV lam dV (uk 2) (ui 2),
    normSq_ulaResponse_inner_eq_dirichletRatio MH lam dH (uk 1) (ui 1),
    spatialCorrFactor_def]

/-- The 1D squared Dirichlet kernel is bounded above by $(M')^2$. -/
theorem dirichletRatio_le_sq (M' : ℕ) (θ : ℝ) : dirichletRatio M' θ ≤ (M' : ℝ) ^ 2 := by
  have hθ : Real.pi * ((1 : ℝ) / 1) * (θ / Real.pi - 0) = θ := by
    rw [div_one, mul_one, sub_zero, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [← hθ, ← normSq_ulaResponse_inner_eq_dirichletRatio M' 1 1 (θ / Real.pi) 0,
    Complex.normSq_eq_norm_sq]
  have hnorm :
      ‖∑ m : Fin M', star (ulaResponse M' 1 1 (θ / Real.pi) m) * ulaResponse M' 1 1 0 m‖ ≤
        (M' : ℝ) := by
    calc
      ‖∑ m : Fin M', star (ulaResponse M' 1 1 (θ / Real.pi) m) * ulaResponse M' 1 1 0 m‖
        ≤ ∑ m : Fin M', ‖star (ulaResponse M' 1 1 (θ / Real.pi) m) * ulaResponse M' 1 1 0 m‖ :=
          norm_sum_le _ _
      _ = ∑ _m : Fin M', (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, norm_star, norm_ulaResponse_apply, norm_ulaResponse_apply, mul_one]
      _ = (M' : ℝ) := by simp
  nlinarith [norm_nonneg
    (∑ m : Fin M', star (ulaResponse M' 1 1 (θ / Real.pi) m) * ulaResponse M' 1 1 0 m)]

/-- The 2D spatial correlation factor $[\bm{\bar{\varphi}}_{k,i}]_{\tilde{n}}$ is bounded above by
$M^2 = (M_{\mathrm{V}} M_{\mathrm{H}})^2$. -/
theorem spatialCorrFactor_le_sq (MV MH : ℕ) (lam dV dH : ℝ)
    (uk ui : EuclideanSpace ℝ (Fin 3)) :
    spatialCorrFactor MV MH lam dV dH uk ui ≤ ((MV * MH : ℕ) : ℝ) ^ 2 := by
  rw [spatialCorrFactor_def, Nat.cast_mul, mul_pow]
  exact mul_le_mul (dirichletRatio_le_sq MV _) (dirichletRatio_le_sq MH _)
    (dirichletRatio_nonneg MH _) (sq_nonneg _)

/-- Line-of-sight (LoS) channel vector
$\tilde{\bm{h}}_{\mathrm{LoS}, k}(\mathbf{r}) = \sqrt{\beta_{\mathrm{LoS}, k}(\mathbf{r})}
e^{-\jmath \psi} \mathbf{a}(\bm{u}_k(\mathbf{r}))
\in \mathbb{C}^{M_{\mathrm{V}} \times M_{\mathrm{H}}}$
between a user in grid $k$ and an MA subarray at position $\mathbf{r}$. -/
noncomputable def losSubarrayChannel (MV MH : ℕ) (lam dV dH βLoS ψ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : Fin MV × Fin MH → ℂ :=
  fun p ↦ (Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) *
    upaResponse MV MH lam dV dH u p

theorem losSubarrayChannel_def (MV MH : ℕ) (lam dV dH βLoS ψ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    losSubarrayChannel MV MH lam dV dH βLoS ψ u =
      fun p : Fin MV × Fin MH ↦ (Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) *
        upaResponse MV MH lam dV dH u p := rfl

@[simp, grind =]
theorem losSubarrayChannel_apply (MV MH : ℕ) (lam dV dH βLoS ψ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (p : Fin MV × Fin MH) :
    losSubarrayChannel MV MH lam dV dH βLoS ψ u p =
      (Real.sqrt βLoS : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ)) *
        upaResponse MV MH lam dV dH u p := rfl

/-- The squared Euclidean norm $\|\tilde{\bm{h}}_{\mathrm{LoS}, k}(\mathbf{r})\|^2$ of the LoS
subarray channel vector equals $M \beta_{\mathrm{LoS}, k}(\mathbf{r})$ where
$M = M_{\mathrm{V}} M_{\mathrm{H}}$ and $\beta_{\mathrm{LoS}, k}(\mathbf{r}) \ge 0$. -/
theorem sum_normSq_losSubarrayChannel (MV MH : ℕ) (lam dV dH : ℝ) {βLoS : ℝ}
    (hβ : 0 ≤ βLoS) (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    ∑ p : Fin MV × Fin MH, Complex.normSq (losSubarrayChannel MV MH lam dV dH βLoS ψ u p) =
      ((MV * MH : ℕ) : ℝ) * βLoS := by
  have hnorm_phase : Complex.normSq (Complex.exp (-Complex.I * (ψ : ℂ))) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have hform : -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hform, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hterm : ∀ p : Fin MV × Fin MH,
      Complex.normSq (losSubarrayChannel MV MH lam dV dH βLoS ψ u p) = βLoS := fun p ↦ by
    rw [losSubarrayChannel_apply, Complex.normSq_mul, Complex.normSq_mul, hnorm_phase,
      normSq_upaResponse_apply, mul_one, mul_one, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hβ]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]

/-- Combined subarray channel vector
$\tilde{\bm{h}}_k(\mathbf{r}) = \xi_{\mathrm{LoS}, k}(\mathbf{r})
\tilde{\bm{h}}_{\mathrm{LoS}, k}(\mathbf{r}) + \tilde{\bm{h}}_{\mathrm{NLoS}, k}(\mathbf{r})$
superimposing the LoS component weighted by $\xi_{\mathrm{LoS}, k}(\mathbf{r}) \in \{0, 1\}$ and
the NLoS Rayleigh component. -/
def subarrayChannel {idx : Type*} (ξLoS : ℝ) (hLoS hNLoS : idx → ℂ) : idx → ℂ :=
  fun m ↦ (ξLoS : ℂ) * hLoS m + hNLoS m

theorem subarrayChannel_def {idx : Type*} (ξLoS : ℝ) (hLoS hNLoS : idx → ℂ) :
    subarrayChannel ξLoS hLoS hNLoS = fun m ↦ (ξLoS : ℂ) * hLoS m + hNLoS m := rfl

@[simp, grind =]
theorem subarrayChannel_apply {idx : Type*} (ξLoS : ℝ) (hLoS hNLoS : idx → ℂ) (m : idx) :
    subarrayChannel ξLoS hLoS hNLoS m = (ξLoS : ℂ) * hLoS m + hNLoS m := rfl

/-- Active stacked channel $(\bm{\Phi} \otimes \mathbf{I}_M) \bm{\bar{h}}_k$ obtained from the
virtual channel $\bm{\bar{h}}_k : \mathrm{Fin}\, N_0 \to \mathrm{idx} \to \mathbb{C}$ across all
$N_0$ candidate positions via the placement matrix $\bm{\Phi} \in \mathbb{R}^{N \times N_0}$. -/
def selectedChannel {N N₀ : ℕ} {idx : Type*} (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (hBar : Fin N₀ → idx → ℂ) : Fin N → idx → ℂ :=
  fun n m ↦ ∑ n₀ : Fin N₀, (Φ n n₀ : ℂ) * hBar n₀ m

theorem selectedChannel_def {N N₀ : ℕ} {idx : Type*} (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (hBar : Fin N₀ → idx → ℂ) :
    selectedChannel Φ hBar = fun n m ↦ ∑ n₀ : Fin N₀, (Φ n n₀ : ℂ) * hBar n₀ m := rfl

@[simp, grind =]
theorem selectedChannel_apply {N N₀ : ℕ} {idx : Type*} (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (hBar : Fin N₀ → idx → ℂ) (n : Fin N) (m : idx) :
    selectedChannel Φ hBar n m = ∑ n₀ : Fin N₀, (Φ n n₀ : ℂ) * hBar n₀ m := rfl

/-- When the placement matrix $\bm{\Phi}$ is generated by a selection mapping
$\mu : \mathrm{Fin}\, N \to \mathrm{Fin}\, N_0$, the $n$-th subarray of the active channel
$(\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k$ selects the virtual channel at candidate position
$\mu(n)$, matching
$\bm{h}_k(\{\mathbf{r}_{\mu(n)}\}) = (\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k$. -/
theorem selectedChannel_placementMatrix {N N₀ : ℕ} {idx : Type*} (μ : Fin N → Fin N₀)
    (hBar : Fin N₀ → idx → ℂ) (n : Fin N) (m : idx) :
    selectedChannel (placementMatrix ℝ μ) hBar n m = hBar (μ n) m := by
  rw [selectedChannel_apply, Finset.sum_eq_single (μ n)]
  · simp [placementMatrix_apply]
  · intro n₀ _ hne; simp [placementMatrix_apply, hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ (μ n)))

/-- For any valid binary placement matrix $\bm{\Phi}$, the conjugate inner product
$\bm{h}_k^{\sf H} \bm{h}_i =
\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf T}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_i$
between the active channels of grids $k$ and $i$ reduces via
$\bm{\Phi}^{\sf T}\bm{\Phi} = \mathrm{diag}(\bm{1}_N^{\sf T}\bm{\Phi})$ to the selection-weighted
sum $\sum_{\tilde{n}=1}^{N_0} [\bm{1}_N^{\sf T}\bm{\Phi}]_{\tilde{n}}
\tilde{\bm{h}}_k(\mathbf{r}_{\tilde{n}})^{\sf H} \tilde{\bm{h}}_i(\mathbf{r}_{\tilde{n}})$. -/
theorem selectedChannel_inner_eq_weighted_sum {N N₀ : ℕ} {idx : Type*} [Fintype idx]
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    (hBarK hBarI : Fin N₀ → idx → ℂ) :
    (∑ n : Fin N, ∑ m : idx,
        star (selectedChannel Φ hBarK n m) * selectedChannel Φ hBarI n m) =
      ∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
        ∑ m : idx, star (hBarK n₀ m) * hBarI n₀ m := by
  have hgram := transpose_mul_self_eq_diagonal_selectionVec hΦ
  have hcol : ∀ n₀ n₀' : Fin N₀,
      (∑ n : Fin N, (Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) =
        if n₀ = n₀' then (selectionVec Φ n₀ : ℂ) else 0 := by
    intro n₀ n₀'
    have hentry : (Φᵀ * Φ) n₀ n₀' = Matrix.diagonal (selectionVec Φ) n₀ n₀' := by rw [hgram]
    rw [Matrix.mul_apply, Matrix.diagonal_apply] at hentry
    simp only [Matrix.transpose_apply] at hentry
    have hcast :
        (∑ n : Fin N, (Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) =
          ((∑ n : Fin N, Φ n n₀ * Φ n n₀' : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hentry]; split_ifs <;> simp
  calc
    (∑ n : Fin N, ∑ m : idx,
        star (selectedChannel Φ hBarK n m) * selectedChannel Φ hBarI n m)
      = ∑ m : idx, ∑ n : Fin N, ∑ n₀ : Fin N₀, ∑ n₀' : Fin N₀,
          ((Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) * (star (hBarK n₀ m) * hBarI n₀' m) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [selectedChannel_apply, star_sum, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun n₀ _ ↦ Finset.sum_congr rfl fun n₀' _ ↦ by ring
    _ = ∑ m : idx, ∑ n₀ : Fin N₀, ∑ n : Fin N, ∑ n₀' : Fin N₀,
          ((Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) * (star (hBarK n₀ m) * hBarI n₀' m) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m : idx, ∑ n₀ : Fin N₀, ∑ n₀' : Fin N₀, ∑ n : Fin N,
          ((Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) * (star (hBarK n₀ m) * hBarI n₀' m) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m : idx, ∑ n₀ : Fin N₀, ∑ n₀' : Fin N₀,
          (∑ n : Fin N, (Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) *
            (star (hBarK n₀ m) * hBarI n₀' m) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ m : idx, ∑ n₀ : Fin N₀,
          (selectionVec Φ n₀ : ℂ) * (star (hBarK n₀ m) * hBarI n₀ m) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n₀ _ ↦ ?_
        simp [hcol]
    _ = ∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          ∑ m : idx, star (hBarK n₀ m) * hBarI n₀ m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₀ _ ↦ (Finset.mul_sum _ _ _).symm

end ChannelModel

/-! ### Section II-D & III-A: Uplink signal, instantaneous SINR, and MRC rate approximations -/

section UplinkAndMRC

/-- Received uplink baseband signal vector
$\bm{y} = (\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{H}} \bm{A} \bm{P}^{1/2} \bm{s} + \bm{\omega}$
at the BS across the $N$ active subarrays and subarray elements `m : idx`. -/
noncomputable def uplinkReceivedSignal {K N : ℕ} {idx : Type*}
    (hAct : Fin K → Fin N → idx → ℂ) (α P : Fin K → ℝ) (s : Fin K → ℂ)
    (ω : Fin N → idx → ℂ) : Fin N → idx → ℂ :=
  fun n m ↦ (∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * hAct i n m) + ω n m

theorem uplinkReceivedSignal_def {K N : ℕ} {idx : Type*}
    (hAct : Fin K → Fin N → idx → ℂ) (α P : Fin K → ℝ) (s : Fin K → ℂ)
    (ω : Fin N → idx → ℂ) :
    uplinkReceivedSignal hAct α P s ω =
      fun n m ↦ (∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * hAct i n m) + ω n m :=
  rfl

@[simp, grind =]
theorem uplinkReceivedSignal_apply {K N : ℕ} {idx : Type*}
    (hAct : Fin K → Fin N → idx → ℂ) (α P : Fin K → ℝ) (s : Fin K → ℂ)
    (ω : Fin N → idx → ℂ) (n : Fin N) (m : idx) :
    uplinkReceivedSignal hAct α P s ω n m =
      (∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * hAct i n m) + ω n m := rfl

/-- Linearly combined uplink scalar observation $\bar{y}_k = \bm{v}_k^{\sf H} \bm{y}$ obtained by
applying a receive combining vector $\bm{v}_k$ to the received signal $\bm{y}$. -/
def combinedUplinkSignal {N : ℕ} {idx : Type*} [Fintype idx]
    (v : Fin N → idx → ℂ) (y : Fin N → idx → ℂ) : ℂ :=
  ∑ n : Fin N, ∑ m : idx, star (v n m) * y n m

theorem combinedUplinkSignal_def {N : ℕ} {idx : Type*} [Fintype idx]
    (v : Fin N → idx → ℂ) (y : Fin N → idx → ℂ) :
    combinedUplinkSignal v y = ∑ n : Fin N, ∑ m : idx, star (v n m) * y n m := rfl

/-- Conditioned on user $k$ being active ($\alpha_k = 1$), the combined uplink signal
$\bar{y}_k = \bm{v}_k^{\sf H} \bm{y}$ decomposes into the desired signal from user $k$, multiuser
interference from grids $i \ne k$, and combined receiver noise $\bm{v}_k^{\sf H} \bm{\omega}$. -/
theorem combinedUplinkSignal_eq_desired_add_interference_add_noise
    {K N : ℕ} {idx : Type*} [Fintype idx]
    (hAct : Fin K → Fin N → idx → ℂ) (α P : Fin K → ℝ) (s : Fin K → ℂ)
    (ω v : Fin N → idx → ℂ) (k : Fin K) (hαk : α k = 1) :
    combinedUplinkSignal v (uplinkReceivedSignal hAct α P s ω) =
      ((Real.sqrt (P k) : ℂ) * s k *
          ∑ n : Fin N, ∑ m : idx, star (v n m) * hAct k n m) +
        (∑ i ∈ Finset.univ.erase k,
          ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i *
            ∑ n : Fin N, ∑ m : idx, star (v n m) * hAct i n m) +
        (∑ n : Fin N, ∑ m : idx, star (v n m) * ω n m) := by
  simp only [combinedUplinkSignal_def, uplinkReceivedSignal_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  have hswap :
      (∑ n : Fin N, ∑ m : idx,
          star (v n m) * ∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * hAct i n m) =
        ∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i *
          ∑ n : Fin N, ∑ m : idx, star (v n m) * hAct i n m := by
    calc
      (∑ n : Fin N, ∑ m : idx,
          star (v n m) * ∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * hAct i n m)
        = ∑ n : Fin N, ∑ m : idx, ∑ i : Fin K,
            ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * (star (v n m) * hAct i n m) := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ n : Fin N, ∑ i : Fin K, ∑ m : idx,
            ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * (star (v n m) * hAct i n m) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin K, ∑ n : Fin N, ∑ m : idx,
            ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i * (star (v n m) * hAct i n m) :=
          Finset.sum_comm
      _ = ∑ i : Fin K, ((α i * Real.sqrt (P i) : ℝ) : ℂ) * s i *
            ∑ n : Fin N, ∑ m : idx, star (v n m) * hAct i n m := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hαk, one_mul]

/-- Instantaneous uplink signal-to-interference-plus-noise ratio (SINR)
$\gamma_k = \frac{\bar{P}_k |\bm{v}_k^{\sf H} \bm{h}_k|^2}
{\sum_{i \ne k} \bar{P}_i \alpha_i |\bm{v}_k^{\sf H} \bm{h}_i|^2 + \|\bm{v}_k\|^2}$ for an active
user in grid $k$ under receive combining vector $\bm{v}_k$ and transmit SNRs
$\bar{P}_i = P_i / \sigma^2$. -/
noncomputable def instSINR {K N : ℕ} {idx : Type*} [Fintype idx]
    (PBar α : Fin K → ℝ) (hAct : Fin K → Fin N → idx → ℂ)
    (v : Fin N → idx → ℂ) (k : Fin K) : ℝ :=
  (PBar k * Complex.normSq (∑ n : Fin N, ∑ m : idx, star (v n m) * hAct k n m)) /
    ((∑ i ∈ Finset.univ.erase k,
        PBar i * α i * Complex.normSq (∑ n : Fin N, ∑ m : idx, star (v n m) * hAct i n m)) +
      ∑ n : Fin N, ∑ m : idx, Complex.normSq (v n m))

theorem instSINR_def {K N : ℕ} {idx : Type*} [Fintype idx]
    (PBar α : Fin K → ℝ) (hAct : Fin K → Fin N → idx → ℂ) (v : Fin N → idx → ℂ) (k : Fin K) :
    instSINR PBar α hAct v k =
      (PBar k * Complex.normSq (∑ n : Fin N, ∑ m : idx, star (v n m) * hAct k n m)) /
        ((∑ i ∈ Finset.univ.erase k,
            PBar i * α i * Complex.normSq (∑ n : Fin N, ∑ m : idx, star (v n m) * hAct i n m)) +
          ∑ n : Fin N, ∑ m : idx, Complex.normSq (v n m)) := rfl

/-- The instantaneous SINR $\gamma_k$ is non-negative whenever transmit SNRs $\bar{P}_i$ and
activity indicators $\alpha_i$ are non-negative. -/
theorem instSINR_nonneg {K N : ℕ} {idx : Type*} [Fintype idx]
    {PBar α : Fin K → ℝ} (hP : ∀ i, 0 ≤ PBar i) (hα : ∀ i, 0 ≤ α i)
    (hAct : Fin K → Fin N → idx → ℂ) (v : Fin N → idx → ℂ) (k : Fin K) :
    0 ≤ instSINR PBar α hAct v k := by
  rw [instSINR_def]
  refine div_nonneg (mul_nonneg (hP k) (Complex.normSq_nonneg _)) (add_nonneg ?_ ?_)
  · exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hP i) (hα i)) (Complex.normSq_nonneg _)
  · exact Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _

/-- Instantaneous uplink SINR under maximum-ratio combining (MRC)
$\gamma_k^{\mathrm{MR}} = \frac{\bar{P}_k |\bm{\bar{h}}_k^{\sf H}
(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k|^2}
{\sum_{i \ne k} \bar{P}_i \alpha_i |\bm{\bar{h}}_k^{\sf H}
(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_i|^2 +
\bm{\bar{h}}_k^{\sf H}(\bm{\Phi}^{\sf H}\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k}$
(`Section III-A`, Eq. (20)). -/
noncomputable def mrcSINR {K N N₀ : ℕ} {idx : Type*} [Fintype idx]
    (PBar α : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (hBar : Fin K → Fin N₀ → idx → ℂ) (k : Fin K) : ℝ :=
  (PBar k * Complex.normSq (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
      ∑ m : idx, star (hBar k n₀ m) * hBar k n₀ m)) /
    ((∑ i ∈ Finset.univ.erase k, PBar i * α i *
        Complex.normSq (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          ∑ m : idx, star (hBar k n₀ m) * hBar i n₀ m)) +
      (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
        ∑ m : idx, star (hBar k n₀ m) * hBar k n₀ m).re)

theorem mrcSINR_def {K N N₀ : ℕ} {idx : Type*} [Fintype idx]
    (PBar α : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (hBar : Fin K → Fin N₀ → idx → ℂ) (k : Fin K) :
    mrcSINR PBar α Φ hBar k =
      (PBar k * Complex.normSq (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          ∑ m : idx, star (hBar k n₀ m) * hBar k n₀ m)) /
        ((∑ i ∈ Finset.univ.erase k, PBar i * α i *
            Complex.normSq (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
              ∑ m : idx, star (hBar k n₀ m) * hBar i n₀ m)) +
          (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
            ∑ m : idx, star (hBar k n₀ m) * hBar k n₀ m).re) := rfl

/-- Substituting the MRC combining vector
$\bm{v}_k = (\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k$ into the instantaneous SINR
`\eqref{Eq:SINR1}` simplifies to `mrcSINR` via
$(\bm{\Phi} \otimes \mathbf{I}_M)^{\sf H}(\bm{\Phi} \otimes \mathbf{I}_M) =
\mathrm{diag}(\bm{1}_N^{\sf T}\bm{\Phi}) \otimes \mathbf{I}_M$. -/
theorem instSINR_mrc_eq {K N N₀ : ℕ} {idx : Type*} [Fintype idx]
    (PBar α : Fin K → ℝ) {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    (hBar : Fin K → Fin N₀ → idx → ℂ) (k : Fin K) :
    instSINR PBar α (fun i ↦ selectedChannel Φ (hBar i))
        (selectedChannel Φ (hBar k)) k =
      mrcSINR PBar α Φ hBar k := by
  rw [instSINR_def, mrcSINR_def]
  have hnorm :
      (∑ n : Fin N, ∑ m : idx, Complex.normSq (selectedChannel Φ (hBar k) n m)) =
        (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          ∑ m : idx, star (hBar k n₀ m) * hBar k n₀ m).re := by
    have hre :
        (∑ n : Fin N, ∑ m : idx, Complex.normSq (selectedChannel Φ (hBar k) n m)) =
          (∑ n : Fin N, ∑ m : idx,
            star (selectedChannel Φ (hBar k) n m) * selectedChannel Φ (hBar k) n m).re := by
      simp only [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hre, selectedChannel_inner_eq_weighted_sum hΦ (hBar k) (hBar k)]
  rw [hnorm, selectedChannel_inner_eq_weighted_sum hΦ (hBar k) (hBar k)]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [selectedChannel_inner_eq_weighted_sum hΦ (hBar k) (hBar i)]

/-- Average total large-scale path gain
$[\bm{\bar{\beta}}_k]_{\tilde{n}} = \xi_{\mathrm{LoS}, k}(\mathbf{r}_{\tilde{n}})
\beta_{\mathrm{LoS}, k}(\mathbf{r}_{\tilde{n}}) + \beta_{\mathrm{NLoS}, k}(\mathbf{r}_{\tilde{n}})$
between user grid $k$ and candidate position $\mathbf{r}_{\tilde{n}}$. -/
def totalPathGain (ξLoS βLoS βNLoS : ℝ) : ℝ := ξLoS * βLoS + βNLoS

theorem totalPathGain_def (ξLoS βLoS βNLoS : ℝ) :
    totalPathGain ξLoS βLoS βNLoS = ξLoS * βLoS + βNLoS := rfl

/-- LoS-to-NLoS large-scale path gain ratio
$[\bm{\bar{\kappa}}_k]_{\tilde{n}} = \beta_{\mathrm{LoS}, k}(\mathbf{r}_{\tilde{n}}) /
\beta_{\mathrm{NLoS}, k}(\mathbf{r}_{\tilde{n}})$. -/
noncomputable def ricianRatio (βLoS βNLoS : ℝ) : ℝ := βLoS / βNLoS

theorem ricianRatio_def (βLoS βNLoS : ℝ) : ricianRatio βLoS βNLoS = βLoS / βNLoS := rfl

/-- Auxiliary scalar $[\bm{\bar{f}}_k]_{\tilde{n}} = M (2 \kappa_k \xi_{\mathrm{LoS}, k} + 1) /
(\kappa_k \xi_{\mathrm{LoS}, k} + 1)^2$ in the fourth-moment expansion of the subarray channel. -/
noncomputable def auxF (M : ℕ) (κ ξLoS : ℝ) : ℝ :=
  (M : ℝ) * (2 * κ * ξLoS + 1) / (κ * ξLoS + 1) ^ 2

theorem auxF_def (M : ℕ) (κ ξLoS : ℝ) :
    auxF M κ ξLoS = (M : ℝ) * (2 * κ * ξLoS + 1) / (κ * ξLoS + 1) ^ 2 := rfl

/-- Unit-normalized auxiliary scalar $(2 \kappa_k \xi_{\mathrm{LoS}, k} + 1) /
(\kappa_k \xi_{\mathrm{LoS}, k} + 1)^2$ matching the normalized fourth-moment channel gain
factorization. -/
noncomputable def auxFCorr (κ ξLoS : ℝ) : ℝ := (2 * κ * ξLoS + 1) / (κ * ξLoS + 1) ^ 2

theorem auxFCorr_def (κ ξLoS : ℝ) :
    auxFCorr κ ξLoS = (2 * κ * ξLoS + 1) / (κ * ξLoS + 1) ^ 2 := rfl

/-- Relation between `auxF` and `auxFCorr`: `auxF M κ ξLoS = (M : ℝ) * auxFCorr κ ξLoS`. -/
theorem auxF_eq_mul_auxFCorr (M : ℕ) (κ ξLoS : ℝ) :
    auxF M κ ξLoS = (M : ℝ) * auxFCorr κ ξLoS := by
  rw [auxF_def, auxFCorr_def, mul_div_assoc]

/-- Auxiliary LoS interference weight
$[\bm{\bar{g}}_{k,i}]_{\tilde{n}} =
\frac{\kappa_k \kappa_i \xi_{\mathrm{LoS}, k} \xi_{\mathrm{LoS}, i}}
{(\kappa_k \xi_{\mathrm{LoS}, k} + 1)(\kappa_i \xi_{\mathrm{LoS}, i} + 1)}$ weighting the spatial
correlation factor between grids $k$ and $i$. -/
noncomputable def auxG (κk κi ξk ξi : ℝ) : ℝ :=
  (κk * κi * ξk * ξi) / ((κk * ξk + 1) * (κi * ξi + 1))

theorem auxG_def (κk κi ξk ξi : ℝ) :
    auxG κk κi ξk ξi = (κk * κi * ξk * ξi) / ((κk * ξk + 1) * (κi * ξi + 1)) := rfl

/-- Auxiliary NLoS and cross-term interference weight
$[\bm{\bar{q}}_{k,i}]_{\tilde{n}} =
\frac{(1 + \kappa_k \xi_{\mathrm{LoS}, k} + \kappa_i \xi_{\mathrm{LoS}, i}) M}
{(\kappa_k \xi_{\mathrm{LoS}, k} + 1)(\kappa_i \xi_{\mathrm{LoS}, i} + 1)}$ between grids $k$ and
$i$. -/
noncomputable def auxQ (M : ℕ) (κk κi ξk ξi : ℝ) : ℝ :=
  (1 + κk * ξk + κi * ξi) * (M : ℝ) / ((κk * ξk + 1) * (κi * ξi + 1))

theorem auxQ_def (M : ℕ) (κk κi ξk ξi : ℝ) :
    auxQ M κk κi ξk ξi =
      (1 + κk * ξk + κi * ξi) * (M : ℝ) / ((κk * ξk + 1) * (κi * ξi + 1)) := rfl

/-- Closed-form approximate MRC SINR
$\tilde{\gamma}_k^{\mathrm{MR}}(\bm{\chi}) =
\frac{\bar{P}_k (M^2 (\bm{\chi}^{\sf T} \bm{\bar{\beta}}_k)^2 +
M \bm{\chi}^{\sf T}(\bm{\bar{\beta}}_k^{\circ 2} \circ \bm{\bar{f}}_k))}
{\bm{\chi}^{\sf T}(\sum_{i \ne k} \bar{P}_i \rho_i \bm{\bar{\beta}}_k \circ \bm{\bar{\beta}}_i
\circ (\bm{\bar{\varphi}}_{k,i} \circ \bm{\bar{g}}_{k,i} + \bm{\bar{q}}_{k,i}) +
M \bm{\bar{\beta}}_k)}$
for a user in grid $k$, parameterized by $\bm{\chi} = \bm{\Phi}^{\sf T}\bm{1}_N$. -/
noncomputable def approxMRCSINR {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ)
    (βBar fBar : Fin K → Fin N₀ → ℝ) (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)
    (χ : Fin N₀ → ℝ) (k : Fin K) : ℝ :=
  (PBar k * ((M : ℝ) ^ 2 * (∑ n₀ : Fin N₀, χ n₀ * βBar k n₀) ^ 2 +
      (M : ℝ) * ∑ n₀ : Fin N₀, χ n₀ * (βBar k n₀ ^ 2 * fBar k n₀))) /
    (∑ n₀ : Fin N₀, χ n₀ * ((∑ i ∈ Finset.univ.erase k, PBar i * ρ i * βBar k n₀ * βBar i n₀ *
        (φBar k i n₀ * gBar k i n₀ + qBar k i n₀)) + (M : ℝ) * βBar k n₀))

theorem approxMRCSINR_def {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ)
    (βBar fBar : Fin K → Fin N₀ → ℝ) (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)
    (χ : Fin N₀ → ℝ) (k : Fin K) :
    approxMRCSINR M PBar ρ βBar fBar φBar gBar qBar χ k =
      (PBar k * ((M : ℝ) ^ 2 * (∑ n₀ : Fin N₀, χ n₀ * βBar k n₀) ^ 2 +
          (M : ℝ) * ∑ n₀ : Fin N₀, χ n₀ * (βBar k n₀ ^ 2 * fBar k n₀))) /
        (∑ n₀ : Fin N₀, χ n₀ * ((∑ i ∈ Finset.univ.erase k, PBar i * ρ i * βBar k n₀ * βBar i n₀ *
            (φBar k i n₀ * gBar k i n₀ + qBar k i n₀)) + (M : ℝ) * βBar k n₀)) := rfl

/-- Closed-form approximate achievable uplink rate
$\tilde{R}_k^{\mathrm{MR}}(\bm{\chi}) = \log_2(1 + \tilde{\gamma}_k^{\mathrm{MR}}(\bm{\chi}))$
for a user in grid $k$ under maximum-ratio combining. -/
noncomputable def approxMRCRate {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ)
    (βBar fBar : Fin K → Fin N₀ → ℝ) (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)
    (χ : Fin N₀ → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + approxMRCSINR M PBar ρ βBar fBar φBar gBar qBar χ k)

theorem approxMRCRate_def {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ)
    (βBar fBar : Fin K → Fin N₀ → ℝ) (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)
    (χ : Fin N₀ → ℝ) (k : Fin K) :
    approxMRCRate M PBar ρ βBar fBar φBar gBar qBar χ k =
      Real.logb 2 (1 + approxMRCSINR M PBar ρ βBar fBar φBar gBar qBar χ k) := rfl

/-- Closed-form approximate expected weighted sum rate
$\sum_{k=1}^K \rho_k \tilde{R}_k^{\mathrm{MR}}(\bm{\chi})$ across all $K$ user grids under
maximum-ratio combining. -/
noncomputable def approxWeightedSumRate {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ)
    (βBar fBar : Fin K → Fin N₀ → ℝ) (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)
    (χ : Fin N₀ → ℝ) : ℝ :=
  ∑ k : Fin K, ρ k * approxMRCRate M PBar ρ βBar fBar φBar gBar qBar χ k

theorem approxWeightedSumRate_def {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ)
    (βBar fBar : Fin K → Fin N₀ → ℝ) (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)
    (χ : Fin N₀ → ℝ) :
    approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar χ =
      ∑ k : Fin K, ρ k * approxMRCRate M PBar ρ βBar fBar φBar gBar qBar χ k := rfl

/-- Matrix Kronecker product action $((\bm{\Phi} \otimes \mathbf{I}_M) \bm{\bar{h}})_{(n, m)}$
matches `selectedChannel Φ hBar n m`. -/
theorem selectedChannel_eq_kronecker_mulVec {N N₀ : ℕ} {idx : Type*} [Fintype idx]
    [DecidableEq idx] (Φ : Matrix (Fin N) (Fin N₀) ℝ) (hBar : Fin N₀ → idx → ℂ)
    (n : Fin N) (m : idx) :
    ((Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ)) *ᵥ Function.uncurry hBar) (n, m) =
      selectedChannel Φ hBar n m := by
  have h1 :
      ((Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ)) *ᵥ Function.uncurry hBar) (n, m) =
        ∑ x : Fin N₀, ∑ y : idx,
          (Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ)) (n, m) (x, y) *
            Function.uncurry hBar (x, y) := by
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product]
  rw [h1, selectedChannel_apply]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp [Matrix.kroneckerMap_apply]
  · intro m' _ hm'
    simp [Matrix.kroneckerMap_apply, hm'.symm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- Gram matrix identity for the stacked selection matrix:
$(\bm{\Phi} \otimes \mathbf{I}_M)^{\sf H} (\bm{\Phi} \otimes \mathbf{I}_M) =
\mathrm{diag}(\bm{\chi}) \otimes \mathbf{I}_M$ where $\bm{\chi} = \bm{\Phi}^{\sf T} \bm{1}_N$
(`Appendix A`, line 1081). -/
theorem kronecker_conjTranspose_mul_self_eq {N N₀ : ℕ} {idx : Type*} [Fintype idx]
    [DecidableEq idx] {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ) :
    (Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ))ᴴ *
        (Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ)) =
      Matrix.diagonal (fun n₀ ↦ (selectionVec Φ n₀ : ℂ)) ⊗ₖ (1 : Matrix idx idx ℂ) := by
  have hgram := transpose_mul_self_eq_diagonal_selectionVec hΦ
  ext ⟨n₀, m⟩ ⟨n₀', m'⟩
  have hentry : (Φᵀ * Φ) n₀ n₀' = Matrix.diagonal (selectionVec Φ) n₀ n₀' := by rw [hgram]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at hentry
  rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product]
  have hinner : ∀ n : Fin N,
      (∑ x : idx,
        (Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ))ᴴ (n₀, m) (n, x) *
          (Φ.map Complex.ofReal ⊗ₖ (1 : Matrix idx idx ℂ)) (n, x) (n₀', m')) =
        if m = m' then (Φ n n₀ : ℂ) * (Φ n n₀' : ℂ) else 0 := by
    intro n
    rw [Finset.sum_eq_single m]
    · by_cases hmm' : m = m'
      · subst hmm'
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hmm']
    · intro x _ hx
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hx]
    · intro hm
      exact False.elim (hm (Finset.mem_univ m))
  simp_rw [hinner]
  by_cases hmm' : m = m'
  · simp only [hmm', ite_true, mul_one]
    have hcast :
        (∑ n : Fin N, (Φ n n₀ : ℂ) * (Φ n n₀' : ℂ)) =
          ((∑ n : Fin N, Φ n n₀ * Φ n n₀' : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hentry]
    split_ifs <;> simp
  · simp [hmm']

/-- Free-space LoS path gain $\beta_{\mathrm{LoS}, k}(\mathbf{r}_{\tilde{n}}) = \beta_0
\|\mathbf{r}_{\tilde{n}} - \mathbf{t}_k\|^{-\alpha_{\mathrm{LoS}}}$ generalizing Section V
(`MA_Placement.tex`, line 805). -/
noncomputable def freeSpaceLoSPathGain (β0 αLoS : ℝ)
    (r t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  β0 * ‖r - t‖ ^ (-αLoS)

theorem freeSpaceLoSPathGain_def (β0 αLoS : ℝ) (r t : EuclideanSpace ℝ (Fin 3)) :
    freeSpaceLoSPathGain β0 αLoS r t = β0 * ‖r - t‖ ^ (-αLoS) := rfl

/-- Exact Friis free-space LoS path gain
$\beta_{\mathrm{LoS}, k}(\mathbf{r}_{\tilde{n}}) =
\left(\frac{\lambda}{4 \pi \|\mathbf{t}_k - \mathbf{r}_{\tilde{n}}\|}\right)^2$
(`Section V`, `MA_Placement.tex`, line 805). -/
noncomputable def friisLoSPathGain (lam : ℝ) (r t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (lam / (4 * Real.pi * ‖t - r‖)) ^ 2

theorem friisLoSPathGain_def (lam : ℝ) (r t : EuclideanSpace ℝ (Fin 3)) :
    friisLoSPathGain lam r t = (lam / (4 * Real.pi * ‖t - r‖)) ^ 2 := rfl

/-- The Friis free-space LoS path gain coincides with `freeSpaceLoSPathGain` at reference gain
$\beta_0 = (\lambda / (4\pi))^2$ and path-loss exponent $\alpha_{\mathrm{LoS}} = 2$. -/
theorem friisLoSPathGain_eq_freeSpaceLoSPathGain (lam : ℝ) (r t : EuclideanSpace ℝ (Fin 3)) :
    friisLoSPathGain lam r t = freeSpaceLoSPathGain ((lam / (4 * Real.pi)) ^ 2) 2 r t := by
  rw [friisLoSPathGain_def, freeSpaceLoSPathGain_def, norm_sub_rev,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
  ring

/-- Rician NLoS path gain $\beta_{\mathrm{NLoS}, k}(\mathbf{r}_{\tilde{n}}) = \beta_0
\|\mathbf{r}_{\tilde{n}} - \mathbf{t}_k\|^{-\alpha_{\mathrm{NLoS}}} / \kappa$ (`Section V`,
`MA_Placement.tex`, line 806). -/
noncomputable def ricianNLoSPathGain (β0 αNLoS κ : ℝ)
    (r t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  β0 * ‖r - t‖ ^ (-αNLoS) / κ

theorem ricianNLoSPathGain_def (β0 αNLoS κ : ℝ) (r t : EuclideanSpace ℝ (Fin 3)) :
    ricianNLoSPathGain β0 αNLoS κ r t = β0 * ‖r - t‖ ^ (-αNLoS) / κ := rfl

/-- When LoS and NLoS share path-loss exponent $\alpha$ and reference gain $\beta_0 > 0$, the ratio
`ricianRatio` recovers the Rician $K$-factor $\kappa$. -/
theorem ricianRatio_ricianNLoSPathGain_eq {β0 α κ : ℝ} (hβ0 : β0 ≠ 0) (hκ : κ ≠ 0)
    {r t : EuclideanSpace ℝ (Fin 3)} (hrt : r ≠ t) :
    ricianRatio (freeSpaceLoSPathGain β0 α r t) (ricianNLoSPathGain β0 α κ r t) = κ := by
  have hnorm : ‖r - t‖ ^ (-α) ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hrt)) (-α)).ne'
  rw [ricianRatio_def, freeSpaceLoSPathGain_def, ricianNLoSPathGain_def]
  field_simp

/-- Closed-form approximate MRC SINR `approxMRCSINR` is non-negative under physical system
assumptions. -/
theorem approxMRCSINR_nonneg {K N₀ : ℕ} (M : ℕ) {PBar ρ : Fin K → ℝ}
    {βBar fBar : Fin K → Fin N₀ → ℝ} {φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ}
    {χ : Fin N₀ → ℝ} (k : Fin K)
    (hP : ∀ i, 0 ≤ PBar i) (hρ : ∀ i, 0 ≤ ρ i) (hβ : ∀ j n₀, 0 ≤ βBar j n₀)
    (hf : ∀ j n₀, 0 ≤ fBar j n₀) (hφ : ∀ j i n₀, 0 ≤ φBar j i n₀)
    (hg : ∀ j i n₀, 0 ≤ gBar j i n₀) (hq : ∀ j i n₀, 0 ≤ qBar j i n₀)
    (hχ : ∀ n₀, 0 ≤ χ n₀) :
    0 ≤ approxMRCSINR M PBar ρ βBar fBar φBar gBar qBar χ k := by
  rw [approxMRCSINR_def]
  refine div_nonneg (mul_nonneg (hP k) (add_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun n₀ _ ↦
      mul_nonneg (hχ n₀) (mul_nonneg (sq_nonneg _) (hf k n₀)))))) ?_
  refine Finset.sum_nonneg fun n₀ _ ↦ mul_nonneg (hχ n₀) (add_nonneg ?_
    (mul_nonneg (Nat.cast_nonneg M) (hβ k n₀)))
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (hP i) (hρ i)) (hβ k n₀)) (hβ i n₀))
    (add_nonneg (mul_nonneg (hφ k i n₀) (hg k i n₀)) (hq k i n₀))

/-- Closed-form approximate MRC achievable rate `approxMRCRate` is non-negative under physical
system assumptions. -/
theorem approxMRCRate_nonneg {K N₀ : ℕ} (M : ℕ) {PBar ρ : Fin K → ℝ}
    {βBar fBar : Fin K → Fin N₀ → ℝ} {φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ}
    {χ : Fin N₀ → ℝ} (k : Fin K)
    (hP : ∀ i, 0 ≤ PBar i) (hρ : ∀ i, 0 ≤ ρ i) (hβ : ∀ j n₀, 0 ≤ βBar j n₀)
    (hf : ∀ j n₀, 0 ≤ fBar j n₀) (hφ : ∀ j i n₀, 0 ≤ φBar j i n₀)
    (hg : ∀ j i n₀, 0 ≤ gBar j i n₀) (hq : ∀ j i n₀, 0 ≤ qBar j i n₀)
    (hχ : ∀ n₀, 0 ≤ χ n₀) :
    0 ≤ approxMRCRate M PBar ρ βBar fBar φBar gBar qBar χ k :=
  Real.logb_nonneg (by norm_num) (by
    linarith [approxMRCSINR_nonneg M k hP hρ hβ hf hφ hg hq hχ])

/-- Non-vacuity witness showing that the subarray far-field condition `IsSubarrayFarField`
(`Section II-C`, Eq. (5)) and the whole-array XL-MA near-field condition `IsXLMANearField`
(`Section II-C`, Eq. (6)) hold simultaneously on a concrete geometric configuration. -/
theorem exists_subarrayFarField_and_xlmaNearField :
    ∃ (r : Fin (3 * 1) → EuclideanSpace ℝ (Fin 3))
      (t : Fin (1 * 2 * 1) → EuclideanSpace ℝ (Fin 3)),
      (∀ n₀, r n₀ ∈ maRegion (-3) 3 1 3) ∧
      (∀ k, t k ∈ ueRegion 10 20 (-4) 4 0 2) ∧
      IsSubarrayFarField 2 2 0.5 0.5 1 r t ∧
      IsXLMANearField 1 r t := by
  let r : Fin (3 * 1) → EuclideanSpace ℝ (Fin 3) := maCandidatePos (-3) 3 1 3
  let t : Fin (1 * 2 * 1) → EuclideanSpace ℝ (Fin 3) := ueGridCenter 10 20 (-4) 4 0 2
  have hr_mem : ∀ n₀, r n₀ ∈ maRegion (-3) 3 1 3 := fun n₀ ↦
    maCandidatePos_mem_maRegion (by norm_num) (by norm_num) n₀
  have ht_mem : ∀ k, t k ∈ ueRegion 10 20 (-4) 4 0 2 := fun k ↦
    ueGridCenter_mem_ueRegion (by norm_num) (by norm_num) (by norm_num) k
  have hdist_ge : ∀ n₀ k, 10 ≤ ‖r n₀ - t k‖ := fun n₀ k ↦ by
    rw [norm_sub_rev]
    exact dist_ma_ue_ge_xMin (hr_mem n₀) (ht_mem k)
  have hsubRay : rayleighDistance (subarrayAperture 2 2 0.5 0.5) 1 = 1 := by
    rw [rayleighDistance_def, subarrayAperture_def]
    have hsq : (((2 : ℕ) : ℝ) - 1) ^ 2 * 0.5 ^ 2 + (((2 : ℕ) : ℝ) - 1) ^ 2 * 0.5 ^ 2 = 1 / 2 := by
      norm_num
    rw [hsq, Real.sq_sqrt (by norm_num)]; norm_num
  have hfar : IsSubarrayFarField 2 2 0.5 0.5 1 r t := fun k n₀ ↦ by
    rw [hsubRay]; linarith [hdist_ge n₀ k]
  have hxlmaAp : 4 ≤ xlmaAperture r := by
    have h02 := norm_sub_le_xlmaAperture r (0 : Fin (3 * 1)) (2 : Fin (3 * 1))
    have hnorm02 : (4 : ℝ) ≤ ‖r 0 - r 2‖ := by
      have hy : r 0 1 - r 2 1 = -4 := by
        simp only [r, maCandidatePos_one, maLinearEquiv_def, maStepY_def, Equiv.trans_apply,
          Equiv.prodComm_apply, finCongr_apply, Prod.fst_swap, finProdFinEquiv_symm_apply]
        norm_num
      have habs : (4 : ℝ) ≤ |r 0 1 - r 2 1| := by rw [hy]; norm_num
      exact le_trans habs (by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (r 0 - r 2) (1 : Fin 3))
    exact le_trans hnorm02 h02
  have hxlmaRay : 32 ≤ rayleighDistance (xlmaAperture r) 1 := by
    rw [rayleighDistance_def]
    nlinarith
  have hnear : IsXLMANearField 1 r t := by
    intro k n₀
    have hlt32 : ‖r n₀ - t k‖ < 32 := by
      have hsq_lt : ‖r n₀ - t k‖ ^ 2 < 32 ^ 2 := by
        have h0 : r n₀ 0 - t k 0 = -15 := by
          have hk1 : (ueLinearEquiv 1 2 1 k).1 = 0 := Fin.eq_zero _
          simp only [r, t, maCandidatePos_zero, ueGridCenter_zero, hk1, ueStepX_def]
          norm_num
        have h1 : |r n₀ 1 - t k 1| ≤ 7 := by
          have hr1 := (mem_maRegion_iff _ _ _ _ _).mp (hr_mem n₀)
          have ht1 := (mem_ueRegion_iff _ _ _ _ _ _ _).mp (ht_mem k)
          exact abs_le.mpr ⟨by linarith [hr1.2.1, ht1.2.2.1], by linarith [hr1.2.2.1, ht1.2.1]⟩
        have h2 : |r n₀ 2 - t k 2| ≤ 3 := by
          have hr2 := (mem_maRegion_iff _ _ _ _ _).mp (hr_mem n₀)
          have ht2 := (mem_ueRegion_iff _ _ _ _ _ _ _).mp (ht_mem k)
          exact abs_le.mpr ⟨by linarith [hr2.2.2.1, ht2.2.2.2.2],
            by linarith [hr2.2.2.2, ht2.2.2.2.1]⟩
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hs1 : (r n₀ 1 - t k 1) ^ 2 ≤ 49 := by
          nlinarith [abs_nonneg (r n₀ 1 - t k 1), sq_abs (r n₀ 1 - t k 1)]
        have hs2 : (r n₀ 2 - t k 2) ^ 2 ≤ 9 := by
          nlinarith [abs_nonneg (r n₀ 2 - t k 2), sq_abs (r n₀ 2 - t k 2)]
        rw [h0]; norm_num; linarith
      nlinarith [norm_nonneg (r n₀ - t k)]
    exact lt_of_lt_of_le hlt32 hxlmaRay
  exact ⟨r, t, hr_mem, ht_mem, hfar, hnear⟩

end UplinkAndMRC

end Papers.arxiv_2506_02735
