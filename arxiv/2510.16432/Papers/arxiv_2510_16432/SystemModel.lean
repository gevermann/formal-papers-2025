module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Ahmet Hasim Gokceoglu, Li
   Wang, Gunnar Peters, Hyundong Shin, Hien Quoc Ngo, "Cluster-wise processing in
   fronthaul-aware cell-free massive MIMO systems", arXiv:2510.16432 (v1),
   https://arxiv.org/abs/2510.16432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16432.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cluster-Wise Cell-Free Massive MIMO Architecture, Uplink MMSE & Fronthaul

Formalizes Section II of Zahra Mobini, Ahmet Hasim Gokceoglu, Li Wang, Gunnar Peters,
Hyundong Shin, and Hien Quoc Ngo, "Cluster-wise processing in fronthaul-aware cell-free
massive MIMO systems", `arXiv:2510.16432v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16432.centralizedPartition_usersIn` /
  `distributedPartition_cluster_card` / `multiApClusterPartition_card_cluster_zero`: Canonical
  properties of the centralized (`S = 1`), distributed (`S = M`), and non-degenerate multi-AP
  cluster partitions (Remarks 1 and 2).
* `Papers.arxiv_2510_16432.exists_orthonormal_pilots_iff`: Existence of `K` mutually
  orthonormal uplink pilot sequences of length `τu` holds if and only if `K ≤ τu`.
* `Papers.arxiv_2510_16432.mmseChannelEst_component_second_moment` / `mmseChannelEst_mse_le`:
  Exact component variance `τu * Pu * β ^ 2 / (τu * Pu * β + 1)` and linear MMSE optimality
  over all complex scalar estimator weights.
* `Papers.arxiv_2510_16432.expected_apTransmitSignal_norm_sq` / `receivedSignal_decomp`:
  Expected AP transmit power identity and exact received-signal decomposition into desired signal,
  intra-cluster interference, inter-cluster interference, and additive noise.
* `Papers.arxiv_2510_16432.fronthaul_constraint_iff_sum_le_kMax` /
  `le_modulationRateUpperBound_iff`: Equivalence between the per-AP eCPRI fronthaul capacity
  bound and the integer-floor user-count bound `\sum_{k \in \mathcal{U}_s} a_{mk} \le K_{\max}`,
  and modulation-constrained spectral efficiency upper bound.

## Source correspondence

* Section II (`Final_Submission.tex` lines 323–351): `centralizedPartition_usersIn`,
  `centralizedPartition_usersOut`, `centralizedPartition_apsOut`,
  `distributedPartition_cluster_card`, `multiApClusterPartition_card_cluster_zero`,
  `channelVec_norm_sq`, `expected_channelVec_norm_sq`.
* Subsection II-A (`sec:uplinktraining`, lines 353–360): `exists_orthonormal_pilots_iff`,
  `mmseChannelEst_component_second_moment`, `mmseChannelEst_mse_le`.
* Subsection II-B (lines 363–424): `IsBinaryAssociation.nonneg`, `IsBinaryAssociation.sq_eq`,
  `expected_apTransmitSignal_norm_sq`, `receivedSignal_decomp`.
* Subsection II-C (`app:Fronthaul Requirements`, lines 426–470):
  `fronthaul_constraint_iff_sum_le_kMax`, `le_modulationRateUpperBound_iff`.

## Formalization Notes

None in Section II.
-/

public section

namespace Papers.arxiv_2510_16432

open MeasureTheory Complex
open scoped BigOperators InnerProductSpace

/-! ### Cluster-wise special cases (Remarks 1 and 2) -/

@[simp]
theorem centralizedPartition_usersIn (M K : ℕ) (s : Fin 1) :
    (centralizedPartition M K).usersIn s = Finset.univ := by
  ext k
  simp [Subsingleton.elim 0 s]

@[simp]
theorem centralizedPartition_usersOut (M K : ℕ) (s : Fin 1) :
    (centralizedPartition M K).usersOut s = ∅ := by
  ext k
  simp [ClusterPartition.mem_usersOut_iff, Subsingleton.elim 0 s]

@[simp]
theorem centralizedPartition_apsOut (M K : ℕ) (s : Fin 1) :
    (centralizedPartition M K).apsOut s = ∅ := by
  ext m
  simp

theorem distributedPartition_cluster_card (M K : ℕ) (assign : Fin K → Fin M) (m : Fin M) :
    ((distributedPartition M K assign).cluster m).card = 1 := by
  rw [distributedPartition_cluster, Finset.card_singleton]

/-- Both clusters in `multiApClusterPartition` contain multiple access points, witnessing
multi-AP coherent cluster service within each processing cluster. -/
theorem multiApClusterPartition_card_cluster_zero :
    (multiApClusterPartition.cluster 0).card = 2 := by
  rw [multiApClusterPartition_cluster_zero]
  decide

/-- Cluster `1` in `multiApClusterPartition` also contains two access points. -/
theorem multiApClusterPartition_card_cluster_one :
    (multiApClusterPartition.cluster 1).card = 2 := by
  rw [multiApClusterPartition_cluster_one]
  decide

/-! ### Channel model, orthogonal pilots & linear MMSE channel estimation -/

/-- Norm squared of `\mathbf{g}_{mk} = \sqrt{\beta_{mk}} \mathbf{h}_{mk}` for nonnegative
large-scale fading `\beta \ge 0`. -/
theorem channelVec_norm_sq {L : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : EuclideanSpace ℂ (Fin L)) :
    ‖channelVec β h‖ ^ 2 = β * ‖h‖ ^ 2 := by
  rw [channelVec_def, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg β), Real.sq_sqrt hβ]

/-- Expected squared norm `\mathbb{E}[\|\mathbf{g}_{mk}\|_2^2] = L \beta` when the small-scale
fading components of `\mathbf{h}` each have unit second moment. -/
theorem expected_channelVec_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : Ω → EuclideanSpace ℂ (Fin L))
    (hInt : ∀ ℓ : Fin L, Integrable (fun ω ↦ ‖h ω ℓ‖ ^ 2) μ)
    (hUnit : ∀ ℓ : Fin L, ∫ ω, ‖h ω ℓ‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖channelVec β (h ω)‖ ^ 2 ∂μ = (L : ℝ) * β := by
  have hnorm : ∀ ω, ‖channelVec β (h ω)‖ ^ 2 = β * ∑ ℓ : Fin L, ‖h ω ℓ‖ ^ 2 := by
    intro ω
    rw [channelVec_norm_sq hβ, EuclideanSpace.norm_sq_eq]
  simp_rw [hnorm]
  rw [integral_const_mul, integral_finsetSum _ (fun ℓ _ ↦ hInt ℓ)]
  simp [hUnit, mul_comm]

/-- `K` pairwise orthonormal pilot sequences in `\mathbb{C}^{\tau_{\mathrm{u}}}` exist if and only
if the pilot length `\tau_{\mathrm{u}}` satisfies `K \le \tau_{\mathrm{u}}`. -/
theorem exists_orthonormal_pilots_iff (K τu : ℕ) :
    (∃ φ : Fin K → EuclideanSpace ℂ (Fin τu), Orthonormal ℂ φ) ↔ K ≤ τu := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hli := hφ.linearIndependent
    have hcard := hli.fintype_card_le_finrank
    simpa [finrank_euclideanSpace_fin] using hcard
  · intro hK
    refine ⟨fun k ↦ EuclideanSpace.basisFun (Fin τu) ℂ ⟨k.val, lt_of_lt_of_le k.isLt hK⟩, ?_⟩
    exact (EuclideanSpace.basisFun (Fin τu) ℂ).orthonormal.comp
      (fun k : Fin K ↦ (⟨k.val, lt_of_lt_of_le k.isLt hK⟩ : Fin τu))
      (fun k₁ k₂ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))

private lemma complex_norm_sq_linear_comb (a b : ℂ) (α : ℝ) :
    ‖a + (α : ℂ) * b‖ ^ 2 =
      ‖a‖ ^ 2 + α ^ 2 * ‖b‖ ^ 2 + 2 * α * (a * star b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Each component of the MMSE channel estimate `\hat{\mathbf{g}}_{mk}` has exact second moment
`\gamma_{mk} = \tau_{\mathrm{u}} \varrho_{\mathrm{u}} \beta_{mk}^2 /
(\tau_{\mathrm{u}} \varrho_{\mathrm{u}} \beta_{mk} + 1)` under uncorrelated unit-variance
small-scale fading and pilot noise. -/
theorem mmseChannelEst_component_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {τu Pu β : ℝ} (hτP : 0 ≤ τu * Pu) (hβ : 0 ≤ β)
    (h w : Ω → EuclideanSpace ℂ (Fin L)) (ℓ : Fin L)
    (hhInt : Integrable (fun ω ↦ ‖h ω ℓ‖ ^ 2) μ)
    (hwInt : Integrable (fun ω ↦ ‖w ω ℓ‖ ^ 2) μ)
    (hcInt : Integrable (fun ω ↦ (h ω ℓ * star (w ω ℓ)).re) μ)
    (hhUnit : ∫ ω, ‖h ω ℓ‖ ^ 2 ∂μ = 1)
    (hwUnit : ∫ ω, ‖w ω ℓ‖ ^ 2 ∂μ = 1)
    (hUncorr : ∫ ω, (h ω ℓ * star (w ω ℓ)).re ∂μ = 0) :
    ∫ ω, ‖mmseChannelEst τu Pu β (channelVec β (h ω)) (w ω) ℓ‖ ^ 2 ∂μ =
      mmseEstVariance τu Pu β := by
  have hDenPos : 0 < τu * Pu * β + 1 := by nlinarith
  have hExpand : ∀ ω,
      ‖mmseChannelEst τu Pu β (channelVec β (h ω)) (w ω) ℓ‖ ^ 2 =
        (mmseGain τu Pu β) ^ 2 *
          ((τu * Pu * β) * ‖h ω ℓ‖ ^ 2 + ‖w ω ℓ‖ ^ 2 +
            2 * Real.sqrt (τu * Pu) * Real.sqrt β * (h ω ℓ * star (w ω ℓ)).re) := by
    intro ω
    rw [mmseChannelEst_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1
    have hrw : (Real.sqrt (τu * Pu) : ℂ) * channelVec β (h ω) ℓ + w ω ℓ =
        w ω ℓ + ((Real.sqrt (τu * Pu) * Real.sqrt β : ℝ) : ℂ) * h ω ℓ := by
      simp [channelVec_apply]
      ring
    rw [hrw, complex_norm_sq_linear_comb]
    have hsq : (Real.sqrt (τu * Pu) * Real.sqrt β) ^ 2 = τu * Pu * β := by
      rw [mul_pow, Real.sq_sqrt hτP, Real.sq_sqrt hβ]
    have hre : (w ω ℓ * star (h ω ℓ)).re = (h ω ℓ * star (w ω ℓ)).re := by
      have hconj : star (w ω ℓ * star (h ω ℓ)) = h ω ℓ * star (w ω ℓ) := by simp [mul_comm]
      rw [← hconj, Complex.star_def, Complex.conj_re]
    rw [hsq, hre]
    ring
  simp_rw [hExpand]
  rw [integral_const_mul]
  have h1 : Integrable (fun ω ↦ (τu * Pu * β) * ‖h ω ℓ‖ ^ 2) μ := hhInt.const_mul _
  have h2 : Integrable (fun ω ↦
      2 * Real.sqrt (τu * Pu) * Real.sqrt β * (h ω ℓ * star (w ω ℓ)).re) μ := hcInt.const_mul _
  rw [integral_add (f := fun ω ↦ (τu * Pu * β) * ‖h ω ℓ‖ ^ 2 + ‖w ω ℓ‖ ^ 2)
    (g := fun ω ↦ 2 * Real.sqrt (τu * Pu) * Real.sqrt β * (h ω ℓ * star (w ω ℓ)).re)
    (h1.fun_add hwInt) h2]
  rw [integral_add (f := fun ω ↦ (τu * Pu * β) * ‖h ω ℓ‖ ^ 2) (g := fun ω ↦ ‖w ω ℓ‖ ^ 2)
    h1 hwInt]
  rw [integral_const_mul, integral_const_mul, hhUnit, hwUnit, hUncorr]
  rw [mmseGain_def, mmseEstVariance_def]
  have hsqτP : Real.sqrt (τu * Pu) ^ 2 = τu * Pu := Real.sq_sqrt hτP
  field_simp [hDenPos.ne']
  rw [hsqτP]
  ring

/-- Linear MMSE optimality: for every complex scalar estimator weight `c`, the linear MMSE
channel estimate `\hat{\mathbf{g}}_{mk}` achieves componentwise mean-square error at most that of
`c \mathbf{y}_{p,mk}`. -/
theorem mmseChannelEst_mse_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ} {τu Pu β : ℝ} (hτP : 0 ≤ τu * Pu) (hβ : 0 ≤ β)
    (h w : Ω → EuclideanSpace ℂ (Fin L)) (ℓ : Fin L) (c : ℂ)
    (hhInt : Integrable (fun ω ↦ ‖h ω ℓ‖ ^ 2) μ)
    (hwInt : Integrable (fun ω ↦ ‖w ω ℓ‖ ^ 2) μ)
    (hcInt : Integrable (fun ω ↦ (h ω ℓ * star (w ω ℓ)).re) μ)
    (hcImInt : Integrable (fun ω ↦ (h ω ℓ * star (w ω ℓ)).im) μ)
    (hhUnit : ∫ ω, ‖h ω ℓ‖ ^ 2 ∂μ = 1)
    (hwUnit : ∫ ω, ‖w ω ℓ‖ ^ 2 ∂μ = 1)
    (hUncorrRe : ∫ ω, (h ω ℓ * star (w ω ℓ)).re ∂μ = 0)
    (hUncorrIm : ∫ ω, (h ω ℓ * star (w ω ℓ)).im ∂μ = 0) :
    ∫ ω, ‖mmseChannelEst τu Pu β (channelVec β (h ω)) (w ω) ℓ -
        channelVec β (h ω) ℓ‖ ^ 2 ∂μ ≤
      ∫ ω, ‖c * pilotObservation τu Pu (channelVec β (h ω)) (w ω) ℓ -
        channelVec β (h ω) ℓ‖ ^ 2 ∂μ := by
  set a := Real.sqrt (τu * Pu)
  set sβ := Real.sqrt β
  have ha2 : a ^ 2 = τu * Pu := Real.sq_sqrt hτP
  have hsβ2 : sβ ^ 2 = β := Real.sq_sqrt hβ
  have hDenPos : 0 < τu * Pu * β + 1 := by nlinarith
  have hMseFormula : ∀ z : ℂ,
      ∫ ω, ‖z * pilotObservation τu Pu (channelVec β (h ω)) (w ω) ℓ -
          channelVec β (h ω) ℓ‖ ^ 2 ∂μ =
        (τu * Pu * β + 1) * ((z.re - mmseGain τu Pu β) ^ 2 + z.im ^ 2) +
          (β - mmseEstVariance τu Pu β) := by
    intro z
    have hpt : ∀ ω,
        ‖z * pilotObservation τu Pu (channelVec β (h ω)) (w ω) ℓ -
            channelVec β (h ω) ℓ‖ ^ 2 =
          (‖z‖ ^ 2 * (a ^ 2 * sβ ^ 2) + sβ ^ 2 - 2 * z.re * a * sβ ^ 2) * ‖h ω ℓ‖ ^ 2 +
            ‖z‖ ^ 2 * ‖w ω ℓ‖ ^ 2 +
            2 * (‖z‖ ^ 2 * a * sβ - z.re * sβ) * (h ω ℓ * star (w ω ℓ)).re -
            2 * z.im * sβ * (h ω ℓ * star (w ω ℓ)).im := by
      intro ω
      simp only [pilotObservation_apply, channelVec_apply, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt]
    have hi1 : Integrable (fun ω ↦
        (‖z‖ ^ 2 * (a ^ 2 * sβ ^ 2) + sβ ^ 2 - 2 * z.re * a * sβ ^ 2) * ‖h ω ℓ‖ ^ 2) μ :=
      hhInt.const_mul _
    have hi2 : Integrable (fun ω ↦ ‖z‖ ^ 2 * ‖w ω ℓ‖ ^ 2) μ := hwInt.const_mul _
    have hi3 : Integrable (fun ω ↦
        2 * (‖z‖ ^ 2 * a * sβ - z.re * sβ) * (h ω ℓ * star (w ω ℓ)).re) μ := hcInt.const_mul _
    have hi4 : Integrable (fun ω ↦
        2 * z.im * sβ * (h ω ℓ * star (w ω ℓ)).im) μ := hcImInt.const_mul _
    rw [integral_sub
      (f := fun ω ↦ (‖z‖ ^ 2 * (a ^ 2 * sβ ^ 2) + sβ ^ 2 - 2 * z.re * a * sβ ^ 2) *
          ‖h ω ℓ‖ ^ 2 + ‖z‖ ^ 2 * ‖w ω ℓ‖ ^ 2 +
        2 * (‖z‖ ^ 2 * a * sβ - z.re * sβ) * (h ω ℓ * star (w ω ℓ)).re)
      (g := fun ω ↦ 2 * z.im * sβ * (h ω ℓ * star (w ω ℓ)).im)
      ((hi1.fun_add hi2).fun_add hi3) hi4]
    rw [integral_add
      (f := fun ω ↦ (‖z‖ ^ 2 * (a ^ 2 * sβ ^ 2) + sβ ^ 2 - 2 * z.re * a * sβ ^ 2) *
          ‖h ω ℓ‖ ^ 2 + ‖z‖ ^ 2 * ‖w ω ℓ‖ ^ 2)
      (g := fun ω ↦ 2 * (‖z‖ ^ 2 * a * sβ - z.re * sβ) * (h ω ℓ * star (w ω ℓ)).re)
      (hi1.fun_add hi2) hi3]
    rw [integral_add
      (f := fun ω ↦ (‖z‖ ^ 2 * (a ^ 2 * sβ ^ 2) + sβ ^ 2 - 2 * z.re * a * sβ ^ 2) *
          ‖h ω ℓ‖ ^ 2)
      (g := fun ω ↦ ‖z‖ ^ 2 * ‖w ω ℓ‖ ^ 2)
      hi1 hi2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hhUnit, hwUnit, hUncorrRe, hUncorrIm]
    have hznorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hznorm, ha2, hsβ2, mmseGain_def, mmseEstVariance_def]
    field_simp [hDenPos.ne']
    ring_nf
    rw [Real.sq_sqrt hτP]
    ring
  have hEstEq : ∀ ω,
      mmseChannelEst τu Pu β (channelVec β (h ω)) (w ω) ℓ =
        (mmseGain τu Pu β : ℂ) * pilotObservation τu Pu (channelVec β (h ω)) (w ω) ℓ := by
    intro ω
    simp [mmseChannelEst_apply, pilotObservation_apply]
  simp_rw [hEstEq]
  rw [hMseFormula (mmseGain τu Pu β : ℂ), hMseFormula c]
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_self, sq]
  have hnn : 0 ≤ (τu * Pu * β + 1) *
      ((c.re - mmseGain τu Pu β) * (c.re - mmseGain τu Pu β) + c.im * c.im) :=
    mul_nonneg hDenPos.le (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  linarith

/-! ### Downlink payload transmission & received signal decomposition -/

theorem IsBinaryAssociation.nonneg {M K : ℕ} {a : Fin M → Fin K → ℝ}
    (ha : IsBinaryAssociation a) (m : Fin M) (k : Fin K) : 0 ≤ a m k := by
  rw [isBinaryAssociation_iff] at ha
  rcases ha m k with h0 | h1 <;> linarith

theorem IsBinaryAssociation.sq_eq {M K : ℕ} {a : Fin M → Fin K → ℝ}
    (ha : IsBinaryAssociation a) (m : Fin M) (k : Fin K) : (a m k) ^ 2 = a m k := by
  rw [isBinaryAssociation_iff] at ha
  rcases ha m k with h0 | h1 <;> simp [*]

/-- Under mutually uncorrelated unit-variance information symbols (`\mathbb{E}[\overline{x_{k_1}}
x_{k_2}] = \delta_{k_1,k_2}`), the expected norm-squared `\mathbb{E}[\|\mathbf{s}_m\|_2^2]` of the
transmitted signal equals `apTransmitPower P s a η q m`. -/
theorem expected_apTransmitSignal_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    (a η : Fin M → Fin K → ℝ) (q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x : Ω → Fin K → ℂ) (m : Fin M)
    (hInt : ∀ k₁ k₂ : Fin K, Integrable (fun ω ↦ star (x ω k₁) * x ω k₂) μ)
    (hUnit : ∀ k ∈ P.usersIn s, ∫ ω, ‖x ω k‖ ^ 2 ∂μ = 1)
    (hUncorr : ∀ k₁ ∈ P.usersIn s, ∀ k₂ ∈ P.usersIn s, k₁ ≠ k₂ →
      ∫ ω, star (x ω k₁) * x ω k₂ ∂μ = 0) :
    ∫ ω, ‖apTransmitSignal P s a η q (x ω) m‖ ^ 2 ∂μ =
      apTransmitPower P s a η q m := by
  set v : Fin K → EuclideanSpace ℂ (Fin L) :=
    fun k ↦ ((a m k * Real.sqrt (η m k) : ℝ) : ℂ) • q m k
  have hSig : ∀ ω, apTransmitSignal P s a η q (x ω) m = ∑ k ∈ P.usersIn s, x ω k • v k := by
    intro ω
    rw [apTransmitSignal_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (((a m k * Real.sqrt (η m k) : ℝ) : ℂ)) (x ω k), mul_smul]
  have hNormSq : ∀ ω, ‖apTransmitSignal P s a η q (x ω) m‖ ^ 2 =
      ∑ k₁ ∈ P.usersIn s, ∑ k₂ ∈ P.usersIn s,
        ((star (x ω k₁) * x ω k₂) * ⟪v k₁, v k₂⟫_ℂ).re := by
    intro ω
    have hNorm :
        ‖∑ k ∈ P.usersIn s, x ω k • v k‖ ^ 2 =
          (⟪∑ k ∈ P.usersIn s, x ω k • v k, ∑ k ∈ P.usersIn s, x ω k • v k⟫_ℂ).re := by
      rw [@inner_self_eq_norm_sq_to_K ℂ]
      norm_cast
    rw [hSig ω, hNorm]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    congr 1
    rw [Complex.star_def]
    ring
  simp_rw [hNormSq]
  have hPairInt : ∀ k₁ k₂ : Fin K,
      Integrable (fun ω ↦ ((star (x ω k₁) * x ω k₂) * ⟪v k₁, v k₂⟫_ℂ).re) μ :=
    fun k₁ k₂ ↦ Complex.reCLM.integrable_comp ((hInt k₁ k₂).mul_const _)
  rw [integral_finsetSum _ (fun k₁ _ ↦
    integrable_finsetSum _ (fun k₂ _ ↦ hPairInt k₁ k₂))]
  rw [apTransmitPower_def]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  rw [integral_finsetSum _ (fun k₂ _ ↦ hPairInt k₁ k₂)]
  rw [Finset.sum_eq_single k₁]
  · have hSelf : ∀ ω, ((star (x ω k₁) * x ω k₁) * ⟪v k₁, v k₁⟫_ℂ).re =
        ‖x ω k₁‖ ^ 2 * ‖v k₁‖ ^ 2 := by
      intro ω
      have hx : star (x ω k₁) * x ω k₁ = ((‖x ω k₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hv : ⟪v k₁, v k₁⟫_ℂ = ((‖v k₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [@inner_self_eq_norm_sq_to_K ℂ]
        norm_cast
      rw [hx, hv, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hSelf]
    rw [integral_mul_const, hUnit k₁ hk₁, one_mul]
  · intro k₂ hk₂ hne
    have hRe : ∫ ω, ((star (x ω k₁) * x ω k₂) * ⟪v k₁, v k₂⟫_ℂ).re ∂μ =
        (∫ ω, (star (x ω k₁) * x ω k₂) * ⟪v k₁, v k₂⟫_ℂ ∂μ).re :=
      Complex.reCLM.integral_comp_comm ((hInt k₁ k₂).mul_const _)
    rw [hRe, integral_mul_const, hUncorr k₁ hk₁ k₂ hk₂ hne.symm, zero_mul, Complex.zero_re]
  · intro hk₁Abs
    exact (hk₁Abs hk₁).elim

/-- For every user `k \in \mathcal{U}_s` under cluster-consistent association, the observed
downlink signal decomposes into desired signal, intra-cluster interference, inter-cluster
interference, and additive noise. -/
theorem receivedSignal_decomp {M K S L : ℕ} (P : ClusterPartition M K S) (s : Fin S)
    {a : Fin M → Fin K → ℝ} (hCons : IsClusterConsistent P a)
    (η : Fin M → Fin K → ℝ)
    (g q : Fin M → Fin K → EuclideanSpace ℂ (Fin L))
    (x n : Fin K → ℂ) {k : Fin K} (hk : k ∈ P.usersIn s) :
    receivedSignal P a η g q x n k =
      desiredSignalTerm P s a η g q x k +
        intraClusterInterfTerm P s a η g q x k +
        interClusterInterfTerm P s a η g q x k + n k := by
  rw [isClusterConsistent_iff] at hCons
  rw [receivedSignal_def]
  congr 1
  rcases P.cluster_disjUnion_apsOut s with ⟨hMCov, hMDisj⟩
  rw [← hMCov, Finset.sum_union hMDisj]
  have hIn : ∑ m ∈ P.cluster s, ⟪g m k, apTransmitSignal P (P.apCluster m) a η q x m⟫_ℂ =
      desiredSignalTerm P s a η g q x k + intraClusterInterfTerm P s a η g q x k := by
    rw [desiredSignalTerm_def, intraClusterInterfTerm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hms : P.apCluster m = s := (P.apCluster_eq_iff m s).mpr hm
    rw [hms, apTransmitSignal_def, inner_sum]
    have hSplit := Finset.add_sum_erase (P.usersIn s)
      (fun k' ↦ ⟪g m k, (((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * x k') • q m k'⟫_ℂ) hk
    rw [← hSplit]
    congr 1
    · rw [inner_smul_right]
      ring
    · refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [inner_smul_right]
      ring
  have hOut : ∑ m ∈ P.apsOut s, ⟪g m k, apTransmitSignal P (P.apCluster m) a η q x m⟫_ℂ =
      interClusterInterfTerm P s a η g q x k := by
    rw [interClusterInterfTerm_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    set t := P.apCluster m
    have hmt : m ∈ P.cluster t := P.mem_cluster_apCluster m
    have hts : t ≠ s := by
      intro hEq
      rw [hEq] at hmt
      exact (P.mem_apsOut_iff s m).mp hm hmt
    have hSub : P.usersIn t ⊆ P.usersOut s := by
      intro k' hk'
      rw [P.mem_usersOut_iff]
      rw [P.mem_usersIn_iff] at hk'
      rw [hk']
      exact hts
    rw [apTransmitSignal_def, inner_sum]
    have hZero : ∀ k' ∈ P.usersOut s, k' ∉ P.usersIn t →
        ⟪g m k, (((a m k' * Real.sqrt (η m k') : ℝ) : ℂ) * x k') • q m k'⟫_ℂ = 0 := by
      intro k' _ hk't
      rw [hCons t m hmt k' hk't]
      simp
    rw [Finset.sum_subset hSub hZero]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [inner_smul_right]
    ring
  rw [hIn, hOut, add_assoc]

/-! ### Fronthaul requirements & integer-floor user-count reduction -/

/-- For binary user-AP associations `a_{mk} \in \{0, 1\}` and positive per-user fronthaul cost
`\alpha_1 \log_2(M_{\mathrm{mo}}) + \alpha_2 > 0`, the per-AP total fronthaul capacity bound
`\mathrm{FH}_{m,\mathrm{da}} + \mathrm{FH}_{m,\mathrm{pr}} \le \mathrm{FH}_{\mathrm{max}}` is
equivalent to `\sum_{k \in \mathcal{U}_s} a_{mk} \le K_{\mathrm{max}}`. -/
theorem fronthaul_constraint_iff_sum_le_kMax
    {M K S : ℕ} (P : ClusterPartition M K S) (s : Fin S) (L : ℕ)
    {Mmo Nsub No Nbits NGran εcp δda δpr FHmax : ℝ}
    (hε : εcp ≠ 0) (hδd : δda ≠ 0) (hδp : δpr ≠ 0)
    (hCostPos : 0 < fronthaulAlpha1 Nsub No εcp δda * Real.logb 2 Mmo +
      fronthaulAlpha2 L Nbits NGran εcp δpr)
    {a : Fin M → Fin K → ℝ} (ha : IsBinaryAssociation a) (m : Fin M) :
    fronthaulData P s Mmo Nsub No εcp δda a m +
        fronthaulPrecoding P s L Nbits NGran εcp δpr a m ≤ FHmax ↔
      ∑ k ∈ P.usersIn s, a m k ≤
        (fronthaulKMax FHmax (fronthaulAlpha1 Nsub No εcp δda) Mmo
          (fronthaulAlpha2 L Nbits NGran εcp δpr) : ℝ) := by
  rw [isBinaryAssociation_iff] at ha
  set D := fronthaulAlpha1 Nsub No εcp δda * Real.logb 2 Mmo +
    fronthaulAlpha2 L Nbits NGran εcp δpr
  have hLinear : fronthaulData P s Mmo Nsub No εcp δda a m +
      fronthaulPrecoding P s L Nbits NGran εcp δpr a m =
        D * ∑ k ∈ P.usersIn s, a m k := by
    simp only [fronthaulData_def, fronthaulPrecoding_def, D, fronthaulAlpha1_def,
      fronthaulAlpha2_def]
    field_simp [hε, hδd, hδp]
  have hIntSum : ∃ N : ℤ, ∑ k ∈ P.usersIn s, a m k = (N : ℝ) := by
    classical
    refine ⟨((P.usersIn s).filter fun k ↦ a m k = 1).card, ?_⟩
    have hsplit : ∑ k ∈ P.usersIn s, a m k =
        ∑ k ∈ (P.usersIn s).filter (fun k ↦ a m k = 1), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases ha m k with h0 | h1 <;> simp [*]
    rw [hsplit]
    simp
  rcases hIntSum with ⟨N, hN⟩
  rw [hLinear, hN, fronthaulKMax_def, ← le_div_iff₀' hCostPos, Int.cast_le, Int.le_floor]

/-- Equivalence `R_{\mathrm{mo}} \le \min(\bar{\mathcal{C}}, \log_2 M_{\mathrm{mo}})` with the
simultaneous AWGN and modulation-order spectral efficiency bounds. -/
theorem le_modulationRateUpperBound_iff {Rmo cBar Mmo : ℝ} :
    Rmo ≤ modulationRateUpperBound cBar Mmo ↔ Rmo ≤ cBar ∧ Rmo ≤ Real.logb 2 Mmo := by
  rw [modulationRateUpperBound_def, le_min_iff]

end Papers.arxiv_2510_16432

end
