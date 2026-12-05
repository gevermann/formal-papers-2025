module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Chao Xu,
   Jiancheng An, Chau Yuen, Lajos Hanzo, "Stacked Intelligent Metasurface-Based Transceiver
   Design for Near-Field Wideband Systems", arXiv:2502.11182 (v1),
   https://arxiv.org/abs/2502.11182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Papers.arxiv_2502_11182.ChannelStatistics

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digital Precoding, MMSE Optimality, and Iterative Waterfilling Power Allocation

Formalization of the downlink received signal model (Section II eq. (1) and Section III eq. (12)),
the interference-plus-phase-error covariance matrix $\mathbf{Q}_u^{(k)}$ (eq. (18)), the
subcarrier and average spectral efficiencies (eqs. (17), (19), (24)), the MMSE digital precoder
optimality via the generalized Rayleigh quotient (Section III.B eqs. (25)–(26)), and the iterative
waterfilling power allocation update (eqs. (27)–(29)) of Qingchao Li, Mohammed El-Hajjar, Chao Xu,
Jiancheng An, Chau Yuen, and Lajos Hanzo, *"Stacked Intelligent Metasurface-Based Transceiver Design
for Near-Field Wideband Systems"* (`arXiv:2502.11182v1`).

## Main declarations

* `Papers.arxiv_2502_11182.euclideanNormSq`, `Papers.arxiv_2502_11182.euclideanNormSq_def`,
  `Papers.arxiv_2502_11182.euclideanNorm`, `Papers.arxiv_2502_11182.euclideanNorm_def`,
  `Papers.arxiv_2502_11182.euclideanNormSq_eq_re_dotProduct`,
  `Papers.arxiv_2502_11182.euclideanNormSq_nonneg`,
  `Papers.arxiv_2502_11182.euclideanNormSq_eq_zero_iff`,
  `Papers.arxiv_2502_11182.euclideanNorm_pos_iff`,
  `Papers.arxiv_2502_11182.euclideanNorm_smul`: Euclidean vector norm on $\mathbb{C}^M$.
* `Papers.arxiv_2502_11182.receivedSignal`, `Papers.arxiv_2502_11182.receivedSignal_def`,
  `Papers.arxiv_2502_11182.receivedSignal_baseband`,
  `Papers.arxiv_2502_11182.receivedSignal_decomp`: received signal $y_u^{(k)}$ (eqs. (1), (12))
  and its four-term decomposition into deterministic desired signal, uncertain-channel desired
  signal, inter-user interference, and additive noise.
* `Papers.arxiv_2502_11182.interferenceCovMatrix`,
  `Papers.arxiv_2502_11182.interferenceCovMatrix_def`,
  `Papers.arxiv_2502_11182.interferenceCovMatrix_posSemidef`,
  `Papers.arxiv_2502_11182.interferenceCovMatrix_hermitian`,
  `Papers.arxiv_2502_11182.interferenceCovPlusNoise_posDef`,
  `Papers.arxiv_2502_11182.interferenceCovPlusNoise_inv_posDef`: interference-plus-error
  covariance matrix $\mathbf{Q}_u^{(k)}$ (eq. (18)), positive semidefiniteness, and positive
  definiteness and invertibility of $\mathbf{Q}_u^{(k)} + \sigma_w^2 \mathbf{I}_M$.
* `Papers.arxiv_2502_11182.userSubcarrierSinr`,
  `Papers.arxiv_2502_11182.userSubcarrierSinr_def`,
  `Papers.arxiv_2502_11182.userSubcarrierSinr_nonneg`,
  `Papers.arxiv_2502_11182.userSubcarrierRate`,
  `Papers.arxiv_2502_11182.userSubcarrierRate_def`,
  `Papers.arxiv_2502_11182.userSubcarrierRate_nonneg`,
  `Papers.arxiv_2502_11182.avgSpectralEfficiency`,
  `Papers.arxiv_2502_11182.avgSpectralEfficiency_def`: subcarrier SINR, user spectral efficiency
  $R_u^{(k)}$ (eq. (17)), and average spectral efficiency (eqs. (19), (24)).
* `Papers.arxiv_2502_11182.mmsePrecoderUnnorm`,
  `Papers.arxiv_2502_11182.mmsePrecoderUnnorm_def`,
  `Papers.arxiv_2502_11182.mmsePrecoder`, `Papers.arxiv_2502_11182.mmsePrecoder_def`,
  `Papers.arxiv_2502_11182.mmsePrecoder_unit_norm`,
  `Papers.arxiv_2502_11182.mmsePrecoder_sinr_eq`,
  `Papers.arxiv_2502_11182.generalizedRayleighQuotient_le`,
  `Papers.arxiv_2502_11182.mmsePrecoder_optimal`: MMSE digital beamforming vector (eq. (25)),
  closed-form achieved SINR (eq. (26)), and global optimality over unit-norm precoders.
* `Papers.arxiv_2502_11182.subcarrierChannelGain`,
  `Papers.arxiv_2502_11182.subcarrierChannelGain_def`,
  `Papers.arxiv_2502_11182.subcarrierChannelGain_nonneg`,
  `Papers.arxiv_2502_11182.userSubcarrierRate_mmsePrecoder_eq`,
  `Papers.arxiv_2502_11182.iterInterferenceCov`,
  `Papers.arxiv_2502_11182.iterInterferenceCov_def`,
  `Papers.arxiv_2502_11182.iterInterferenceCov_posSemidef`,
  `Papers.arxiv_2502_11182.waterLevelFormula`, `Papers.arxiv_2502_11182.waterLevelFormula_def`,
  `Papers.arxiv_2502_11182.iterWaterfillingStep`,
  `Papers.arxiv_2502_11182.iterWaterfillingStep_def`,
  `Papers.arxiv_2502_11182.iterWaterfillingStep_apply`,
  `Papers.arxiv_2502_11182.iterWaterfillingStep_nonneg`,
  `Papers.arxiv_2502_11182.iterWaterfillingStep_eq_waterfillingAlloc`,
  `Papers.arxiv_2502_11182.sum_iterWaterfillingStep_eq_one_of_pos`,
  `Papers.arxiv_2502_11182.sum_iterWaterfillingStep_ge_one`,
  `Papers.arxiv_2502_11182.one_lt_sum_iterWaterfillingStep_of_exists_lt`,
  `Papers.arxiv_2502_11182.iterWaterfillingStep_isMaxOn_sumRate`: iterative waterfilling power
  allocation (eqs. (27)–(29)), connection to `Optimization.waterfillingAlloc`, and active-set sum
  conservation.

## Formalization Notes

In Section III eq. (12), the inter-user interference sum writes $\sqrt{\rho_u^{(k)}}$ instead of
$\sqrt{\rho_{u'}^{(k)}}$; `receivedSignal` uses $\sqrt{\rho_{u'}^{(k)}}$ from Section II eq. (1)
and Section III eq. (18).
-/

@[expose] public section

open Filter Real Topology
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2502_11182

/-! ### Euclidean Norm on Complex Coordinate Vectors -/

section EuclideanNorm

/-- Squared Euclidean norm $\|\mathbf{v}\|_2^2 = \sum_{m=1}^M |v_m|^2$ of a complex vector. -/
noncomputable def euclideanNormSq {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, ‖v m‖ ^ 2

lemma euclideanNormSq_def {M : ℕ} (v : Fin M → ℂ) :
    euclideanNormSq v = ∑ m : Fin M, ‖v m‖ ^ 2 := rfl

/-- Euclidean norm $\|\mathbf{v}\|_2 = \sqrt{\sum_{m=1}^M |v_m|^2}$ of a complex vector. -/
noncomputable def euclideanNorm {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  Real.sqrt (euclideanNormSq v)

lemma euclideanNorm_def {M : ℕ} (v : Fin M → ℂ) :
    euclideanNorm v = Real.sqrt (euclideanNormSq v) := rfl

/-- Identity $\|\mathbf{v}\|_2^2 = \mathrm{Re}(\mathbf{v}^{\mathrm{H}} \mathbf{v})$. -/
theorem euclideanNormSq_eq_re_dotProduct {M : ℕ} (v : Fin M → ℂ) :
    euclideanNormSq v = Complex.re (star v ⬝ᵥ v) := by
  rw [euclideanNormSq_def, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Nonnegativity of `euclideanNormSq`. -/
theorem euclideanNormSq_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ euclideanNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `euclideanNormSq v = 0` if and only if `v = 0`. -/
theorem euclideanNormSq_eq_zero_iff {M : ℕ} (v : Fin M → ℂ) :
    euclideanNormSq v = 0 ↔ v = 0 := by
  rw [euclideanNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- `0 < euclideanNorm v` if and only if `v ≠ 0`. -/
theorem euclideanNorm_pos_iff {M : ℕ} (v : Fin M → ℂ) :
    0 < euclideanNorm v ↔ v ≠ 0 := by
  rw [euclideanNorm_def, Real.sqrt_pos]
  exact ⟨fun h hv0 ↦ h.ne' ((euclideanNormSq_eq_zero_iff v).mpr hv0),
    fun h ↦ lt_of_le_of_ne (euclideanNormSq_nonneg v)
      (Ne.symm ((euclideanNormSq_eq_zero_iff v).not.mpr h))⟩

/-- Homogeneity `euclideanNorm (c • v) = ‖c‖ * euclideanNorm v`. -/
theorem euclideanNorm_smul {M : ℕ} (c : ℂ) (v : Fin M → ℂ) :
    euclideanNorm (c • v) = ‖c‖ * euclideanNorm v := by
  have hsq : euclideanNormSq (c • v) = ‖c‖ ^ 2 * euclideanNormSq v := by
    simp only [euclideanNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
      ← Finset.mul_sum]
  rw [euclideanNorm_def, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    euclideanNorm_def]

end EuclideanNorm

/-! ### Received Signal Model and Decomposition (Eqs. (1) and (12)) -/

section ReceivedSignal

/-- Downlink complex baseband signal $y_u^{(k)}$ received at UE-$u$ on a subcarrier with baseband
channels $\mathbf{h}_{u'}^{(k)}$, RF mutual coupling matrix $\mathbf{S}^{(k)}$, user transmit
powers $\rho_{u'}^{(k)}$, digital precoding vectors $\mathbf{v}_{u'}^{(k)}$, data symbols
$s_{u'}^{(k)}$, and additive noise $w_u^{(k)}$ (eqs. (1) and (12)). -/
noncomputable def receivedSignal {U M : ℕ}
    (h : Fin U → Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin U → ℝ)
    (v : Fin U → Fin M → ℂ)
    (s w : Fin U → ℂ) (u : Fin U) : ℂ :=
  ∑ u' : Fin U, ((Real.sqrt (ρ u') : ℝ) : ℂ) * (star (h u) ⬝ᵥ (S *ᵥ v u')) * s u' + w u

lemma receivedSignal_def {U M : ℕ}
    (h : Fin U → Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin U → ℝ)
    (v : Fin U → Fin M → ℂ)
    (s w : Fin U → ℂ) (u : Fin U) :
    receivedSignal h S ρ v s w u =
      ∑ u' : Fin U, ((Real.sqrt (ρ u') : ℝ) : ℂ) * (star (h u) ⬝ᵥ (S *ᵥ v u')) * s u' + w u :=
  rfl

/-- Connection between `receivedSignal` expressed via `basebandChannelVec` and the cascaded
holographic beamformer $\mathbf{g}_u^{(k)\mathrm{H}} \mathbf{A}^{(k)} \mathbf{S}^{(k)}
\mathbf{v}_{u'}^{(k)}$ (eqs. (1) and (12)). -/
theorem receivedSignal_baseband {U L N M : ℕ}
    (F0 : Matrix (Fin N) (Fin M) ℂ)
    (F : Fin L → Matrix (Fin N) (Fin N) ℂ)
    (Θ : Fin (L + 1) → Matrix (Fin N) (Fin N) ℂ)
    (g : Fin U → Fin N → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin U → ℝ)
    (v : Fin U → Fin M → ℂ)
    (s w : Fin U → ℂ) (u : Fin U) :
    receivedSignal (fun i ↦ basebandChannelVec F0 F Θ (g i)) S ρ v s w u =
      ∑ u' : Fin U, ((Real.sqrt (ρ u') : ℝ) : ℂ) *
        (((star (g u)) ᵥ* holographicBeamformer F0 F Θ) ⬝ᵥ (S *ᵥ v u')) * s u' + w u := by
  simp only [receivedSignal_def, star_basebandChannelVec_eq_vecMul]

/-- Four-term decomposition of the received signal under $\mathbf{h}_u^{(k)} =
\overline{\mathbf{h}}_u^{(k)} + \widetilde{\mathbf{h}}_u^{(k)}$ into deterministic desired
signal, uncertain-channel desired signal, inter-user interference, and additive noise (eq. (12)). -/
theorem receivedSignal_decomp {U M : ℕ}
    (hBar hTilde : Fin U → Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin U → ℝ)
    (v : Fin U → Fin M → ℂ)
    (s w : Fin U → ℂ) (u : Fin U) :
    receivedSignal (fun i ↦ hBar i + hTilde i) S ρ v s w u =
      ((Real.sqrt (ρ u) : ℝ) : ℂ) * (star (hBar u) ⬝ᵥ (S *ᵥ v u)) * s u +
      ((Real.sqrt (ρ u) : ℝ) : ℂ) * (star (hTilde u) ⬝ᵥ (S *ᵥ v u)) * s u +
      ∑ u' ∈ Finset.univ.erase u,
        ((Real.sqrt (ρ u') : ℝ) : ℂ) * (star (hBar u + hTilde u) ⬝ᵥ (S *ᵥ v u')) * s u' +
      w u := by
  rw [receivedSignal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hsplit : star (hBar u + hTilde u) ⬝ᵥ (S *ᵥ v u) =
      star (hBar u) ⬝ᵥ (S *ᵥ v u) + star (hTilde u) ⬝ᵥ (S *ᵥ v u) := by
    rw [star_add, add_dotProduct]
  rw [hsplit]
  ring

end ReceivedSignal

/-! ### Interference-Plus-Error Covariance Matrix $\mathbf{Q}_u^{(k)}$ (Eq. (18)) -/

section InterferenceCovariance

/-- Interference-plus-phase-error covariance matrix $\mathbf{Q}_u^{(k)}$ (eq. (18)). -/
noncomputable def interferenceCovMatrix {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    (C : Fin U → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin U → ℝ) (u : Fin U) : Matrix (Fin M) (Fin M) ℂ :=
  ((ρ u : ℝ) : ℂ) • (Sᴴ * C u * S) +
    ∑ u' ∈ Finset.univ.erase u,
      ((ρ u' : ℝ) : ℂ) • (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S)

lemma interferenceCovMatrix_def {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    (C : Fin U → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin U → ℝ) (u : Fin U) :
    interferenceCovMatrix hBar C S ρ u =
      ((ρ u : ℝ) : ℂ) • (Sᴴ * C u * S) +
        ∑ u' ∈ Finset.univ.erase u,
          ((ρ u' : ℝ) : ℂ) •
            (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S) := rfl

private lemma posSemidef_finset_sum {ι M : ℕ} (s : Finset (Fin ι))
    {A : Fin ι → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ i ∈ s, (A i).PosSemidef) :
    (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hA a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- `interferenceCovMatrix` is positive semidefinite whenever user powers are nonnegative and
each channel error covariance `C u'` is positive semidefinite. -/
theorem interferenceCovMatrix_posSemidef {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    {C : Fin U → Matrix (Fin M) (Fin M) ℂ}
    (S : Matrix (Fin M) (Fin M) ℂ)
    {ρ : Fin U → ℝ}
    (hρ : ∀ u', 0 ≤ ρ u')
    (hC : ∀ u', (C u').PosSemidef)
    (u : Fin U) :
    (interferenceCovMatrix hBar C S ρ u).PosSemidef := by
  rw [interferenceCovMatrix_def]
  have h1 : (((ρ u : ℝ) : ℂ) • (Sᴴ * C u * S)).PosSemidef := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
    exact ((hC u).conjTranspose_mul_mul_same S).smul (hρ u)
  have h2 : (∑ u' ∈ Finset.univ.erase u,
      ((ρ u' : ℝ) : ℂ) •
        (Sᴴ * (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u') * S)).PosSemidef := by
    refine posSemidef_finset_sum _ fun u' _ ↦ ?_
    rw [← Complex.coe_algebraMap, algebraMap_smul]
    have hsum : (Matrix.vecMulVec (hBar u') (star (hBar u')) + C u').PosSemidef :=
      (Matrix.posSemidef_vecMulVec_self_star (hBar u')).add (hC u')
    exact (hsum.conjTranspose_mul_mul_same S).smul (hρ u')
  exact h1.add h2

/-- `interferenceCovMatrix` is Hermitian under the same hypotheses. -/
theorem interferenceCovMatrix_hermitian {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    {C : Fin U → Matrix (Fin M) (Fin M) ℂ}
    (S : Matrix (Fin M) (Fin M) ℂ)
    {ρ : Fin U → ℝ}
    (hρ : ∀ u', 0 ≤ ρ u')
    (hC : ∀ u', (C u').PosSemidef)
    (u : Fin U) :
    (interferenceCovMatrix hBar C S ρ u).IsHermitian :=
  (interferenceCovMatrix_posSemidef hBar S hρ hC u).isHermitian

/-- Adding positive thermal noise $\sigma_w^2 \mathbf{I}_M$ ($\sigma_w^2 > 0$) to a positive
semidefinite covariance matrix $\mathbf{Q}$ yields a strictly positive definite matrix
$\mathbf{Q} + \sigma_w^2 \mathbf{I}_M$. -/
theorem interferenceCovPlusNoise_posDef {M : ℕ}
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {σwSq : ℝ} (hσ : 0 < σwSq) :
    (Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
  have hnoise : (((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
    rw [← Complex.coe_algebraMap, algebraMap_smul]
    exact Matrix.PosDef.one.smul hσ
  rw [add_comm]
  exact hnoise.add_posSemidef hQ

/-- The inverse $(\mathbf{Q} + \sigma_w^2 \mathbf{I}_M)^{-1}$ is positive definite when
$\mathbf{Q}$ is positive semidefinite and $\sigma_w^2 > 0$. -/
theorem interferenceCovPlusNoise_inv_posDef {M : ℕ}
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {σwSq : ℝ} (hσ : 0 < σwSq) :
    (Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹.PosDef :=
  (interferenceCovPlusNoise_posDef hQ hσ).inv

end InterferenceCovariance

/-! ### Subcarrier SINR and Spectral Efficiency (Eqs. (17), (19), (24)) -/

section SpectralEfficiency

/-- Effective SINR of UE-$u$ on a subcarrier with deterministic channel $\overline{\mathbf{h}}_u$,
mutual coupling $\mathbf{S}$, interference covariance $\mathbf{Q}_u$, allocated power $\rho_u$,
noise power $\sigma_w^2$, and digital precoding vector $\mathbf{v}_u$ (eq. (17)). -/
noncomputable def userSubcarrierSinr {M : ℕ}
    (hBar : Fin M → ℂ)
    (S Q : Matrix (Fin M) (Fin M) ℂ)
    (ρu σwSq : ℝ)
    (v : Fin M → ℂ) : ℝ :=
  (ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2) / (Complex.re (star v ⬝ᵥ (Q *ᵥ v)) + σwSq)

lemma userSubcarrierSinr_def {M : ℕ}
    (hBar : Fin M → ℂ)
    (S Q : Matrix (Fin M) (Fin M) ℂ)
    (ρu σwSq : ℝ)
    (v : Fin M → ℂ) :
    userSubcarrierSinr hBar S Q ρu σwSq v =
      (ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2) / (Complex.re (star v ⬝ᵥ (Q *ᵥ v)) + σwSq) := rfl

/-- `userSubcarrierSinr` is nonnegative whenever `0 ≤ ρu`, `Q.PosSemidef`, and `0 < σwSq`. -/
theorem userSubcarrierSinr_nonneg {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {ρu σwSq : ℝ} (hρ : 0 ≤ ρu) (hσ : 0 < σwSq)
    (v : Fin M → ℂ) :
    0 ≤ userSubcarrierSinr hBar S Q ρu σwSq v := by
  rw [userSubcarrierSinr_def]
  have hnum : 0 ≤ ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2 := by positivity
  have hquad : 0 ≤ Complex.re (star v ⬝ᵥ (Q *ᵥ v)) :=
    (RCLike.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg v)).1
  exact div_nonneg hnum (by linarith)

/-- Achievable spectral efficiency $R_u^{(k)} = \log_2(1 + \mathrm{SINR}_u^{(k)})$ in bps/Hz of
UE-$u$ over a single subcarrier (eq. (17)). -/
noncomputable def userSubcarrierRate {M : ℕ}
    (hBar : Fin M → ℂ)
    (S Q : Matrix (Fin M) (Fin M) ℂ)
    (ρu σwSq : ℝ)
    (v : Fin M → ℂ) : ℝ :=
  Real.logb 2 (1 + userSubcarrierSinr hBar S Q ρu σwSq v)

lemma userSubcarrierRate_def {M : ℕ}
    (hBar : Fin M → ℂ)
    (S Q : Matrix (Fin M) (Fin M) ℂ)
    (ρu σwSq : ℝ)
    (v : Fin M → ℂ) :
    userSubcarrierRate hBar S Q ρu σwSq v =
      Real.logb 2 (1 + userSubcarrierSinr hBar S Q ρu σwSq v) := rfl

/-- `userSubcarrierRate` is nonnegative whenever `0 ≤ ρu`, `Q.PosSemidef`, and `0 < σwSq`. -/
theorem userSubcarrierRate_nonneg {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {ρu σwSq : ℝ} (hρ : 0 ≤ ρu) (hσ : 0 < σwSq)
    (v : Fin M → ℂ) :
    0 ≤ userSubcarrierRate hBar S Q ρu σwSq v := by
  rw [userSubcarrierRate_def]
  exact Real.logb_nonneg one_lt_two
    (by linarith [userSubcarrierSinr_nonneg hBar S hQ hρ hσ v])

/-- System average spectral efficiency $\frac{1}{K} \sum_{k=1}^K \sum_{u=1}^U R_u^{(k)}$ across
$K$ OFDM subcarriers and $U$ users (eqs. (19) and (24)). -/
noncomputable def avgSpectralEfficiency {K U M : ℕ}
    (hBar : Fin K → Fin U → Fin M → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Q : Fin K → Fin U → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ)
    (σwSq : ℝ)
    (v : Fin K → Fin U → Fin M → ℂ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U,
    userSubcarrierRate (hBar k u) (S k) (Q k u) (ρ k u) σwSq (v k u)

lemma avgSpectralEfficiency_def {K U M : ℕ}
    (hBar : Fin K → Fin U → Fin M → ℂ)
    (S : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Q : Fin K → Fin U → Matrix (Fin M) (Fin M) ℂ)
    (ρ : Fin K → Fin U → ℝ)
    (σwSq : ℝ)
    (v : Fin K → Fin U → Fin M → ℂ) :
    avgSpectralEfficiency hBar S Q ρ σwSq v =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∑ u : Fin U,
        userSubcarrierRate (hBar k u) (S k) (Q k u) (ρ k u) σwSq (v k u) := rfl

end SpectralEfficiency

/-! ### MMSE Digital Precoder and Generalized Rayleigh Quotient Optimality (Eqs. (25)–(26)) -/

section MMSEPrecoder

/-- Unnormalized MMSE digital beamforming vector
$\mathbf{w}_u^{(k)} = (\mathbf{Q}_u^{(k)} + \sigma_w^2 \mathbf{I}_M)^{-1}
\mathbf{S}^{(k)\mathrm{H}} \overline{\mathbf{h}}_u^{(k)}$ (numerator of eq. (25)). -/
noncomputable def mmsePrecoderUnnorm {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℂ) (σwSq : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hBar : Fin M → ℂ) : Fin M → ℂ :=
  (Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ (Sᴴ *ᵥ hBar)

lemma mmsePrecoderUnnorm_def {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℂ) (σwSq : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hBar : Fin M → ℂ) :
    mmsePrecoderUnnorm Q σwSq S hBar =
      (Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ (Sᴴ *ᵥ hBar) := rfl

/-- Unit-norm MMSE digital precoding vector
$\mathbf{v}_u^{(k)} = \mathbf{w}_u^{(k)} / \|\mathbf{w}_u^{(k)}\|_2$ (eq. (25)). -/
noncomputable def mmsePrecoder {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℂ) (σwSq : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hBar : Fin M → ℂ) : Fin M → ℂ :=
  let w := mmsePrecoderUnnorm Q σwSq S hBar
  ((1 / euclideanNorm w : ℝ) : ℂ) • w

lemma mmsePrecoder_def {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℂ) (σwSq : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hBar : Fin M → ℂ) :
    mmsePrecoder Q σwSq S hBar =
      ((1 / euclideanNorm (mmsePrecoderUnnorm Q σwSq S hBar) : ℝ) : ℂ) •
        mmsePrecoderUnnorm Q σwSq S hBar := rfl

/-- Whenever `mmsePrecoderUnnorm Q σwSq S hBar ≠ 0`, `mmsePrecoder Q σwSq S hBar` has unit Euclidean
norm `1` (constraint (24b)). -/
theorem mmsePrecoder_unit_norm {M : ℕ}
    {Q : Matrix (Fin M) (Fin M) ℂ} {σwSq : ℝ}
    {S : Matrix (Fin M) (Fin M) ℂ} {hBar : Fin M → ℂ}
    (hw : mmsePrecoderUnnorm Q σwSq S hBar ≠ 0) :
    euclideanNorm (mmsePrecoder Q σwSq S hBar) = 1 := by
  have hpos : 0 < euclideanNorm (mmsePrecoderUnnorm Q σwSq S hBar) :=
    (euclideanNorm_pos_iff _).mpr hw
  rw [mmsePrecoder_def, euclideanNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact one_div_mul_cancel hpos.ne'

private lemma star_dotProduct_comm {M : ℕ} (x y : Fin M → ℂ) :
    star (x ⬝ᵥ y) = star y ⬝ᵥ star x := by
  simp only [dotProduct, star_sum, star_mul']
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma star_dotProduct_mulVec_eq {M : ℕ}
    (hBar : Fin M → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) (v : Fin M → ℂ) :
    star hBar ⬝ᵥ (S *ᵥ v) = star (Sᴴ *ᵥ hBar) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private lemma re_dotProduct_add_noise {M : ℕ}
    (Q : Matrix (Fin M) (Fin M) ℂ) (σwSq : ℝ) (v : Fin M → ℂ) :
    Complex.re (star v ⬝ᵥ ((Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ v)) =
      Complex.re (star v ⬝ᵥ (Q *ᵥ v)) + σwSq * euclideanNormSq v := by
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← euclideanNormSq_eq_re_dotProduct]

private lemma herm_quadForm_ofReal_re {M : ℕ}
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : H.IsHermitian) (x : Fin M → ℂ) :
    ((Complex.re (star x ⬝ᵥ (H *ᵥ x)) : ℝ) : ℂ) = star x ⬝ᵥ (H *ᵥ x) := by
  apply Complex.ext
  · simp
  · have hstar : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
      rw [star_dotProduct_comm, star_star, Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private lemma herm_quadForm_sub_smul {M : ℕ}
    {H : Matrix (Fin M) (Fin M) ℂ} (hH : H.IsHermitian) (v w : Fin M → ℂ) (α : ℂ) :
    star (v - α • w) ⬝ᵥ (H *ᵥ (v - α • w)) =
      star v ⬝ᵥ (H *ᵥ v) - α * star (star w ⬝ᵥ (H *ᵥ v)) -
        star α * (star w ⬝ᵥ (H *ᵥ v)) + star α * α * (star w ⬝ᵥ (H *ᵥ w)) := by
  have hsym : star v ⬝ᵥ (H *ᵥ w) = star (star w ⬝ᵥ (H *ᵥ v)) := by
    rw [star_dotProduct_comm, star_star, Matrix.star_mulVec, hH.eq,
      Matrix.dotProduct_mulVec]
  rw [star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, dotProduct_sub, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
  simp only [smul_eq_mul]
  ring

/-- Closed-form SINR achieved by the MMSE digital precoder (eq. (26)):
$\mathrm{SINR}(\mathbf{v}_u^{(k)}) = \rho_u^{(k)}
\mathrm{Re}(\overline{\mathbf{h}}_u^{(k)\mathrm{H}}
\mathbf{S}^{(k)} (\mathbf{Q}_u^{(k)} + \sigma_w^2 \mathbf{I}_M)^{-1}
\mathbf{S}^{(k)\mathrm{H}} \overline{\mathbf{h}}_u^{(k)})$. -/
theorem mmsePrecoder_sinr_eq {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    (ρu : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq) :
    userSubcarrierSinr hBar S Q ρu σwSq (mmsePrecoder Q σwSq S hBar) =
      ρu * Complex.re (star hBar ⬝ᵥ
        (S *ᵥ ((Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ (Sᴴ *ᵥ hBar)))) := by
  set Mat : Matrix (Fin M) (Fin M) ℂ :=
    Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  set a : Fin M → ℂ := Sᴴ *ᵥ hBar
  set w : Fin M → ℂ := Mat⁻¹ *ᵥ a
  have hMat_pos : Mat.PosDef := interferenceCovPlusNoise_posDef hQ hσ
  have hMat_herm : Mat.IsHermitian := hMat_pos.isHermitian
  have hMat_det : IsUnit Mat.det :=
    (Matrix.isUnit_iff_isUnit_det Mat).mp (Matrix.PosDef.isUnit hMat_pos)
  have hMat_inv : Mat * Mat⁻¹ = 1 := Matrix.mul_nonsing_inv Mat hMat_det
  have hMw : Mat *ᵥ w = a := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hMat_inv, Matrix.one_mulVec]
  by_cases ha : a = 0
  · have hw0 : w = 0 := by simp [w, ha]
    have hv0 : mmsePrecoder Q σwSq S hBar = 0 := by
      rw [mmsePrecoder_def]
      change ((1 / euclideanNorm w : ℝ) : ℂ) • w = 0
      simp [hw0]
    rw [userSubcarrierSinr_def, hv0]
    simp [hw0]
  · have hw_ne : w ≠ 0 := fun hw0 ↦ ha (by rw [← hMw, hw0, Matrix.mulVec_zero])
    have hn_pos : 0 < euclideanNorm w := (euclideanNorm_pos_iff w).mpr hw_ne
    have hnsq_pos : 0 < euclideanNormSq w := by
      rw [euclideanNorm_def, Real.sqrt_pos] at hn_pos
      exact hn_pos
    set c : ℝ := 1 / euclideanNorm w
    have hv_eq : mmsePrecoder Q σwSq S hBar = (c : ℂ) • w := rfl
    have hc_sq : c ^ 2 = 1 / euclideanNormSq w := by
      dsimp [c]
      rw [div_pow, one_pow, euclideanNorm_def, Real.sq_sqrt (euclideanNormSq_nonneg w)]
    have hnorm_v : euclideanNormSq ((c : ℂ) • w) = 1 := by
      rw [← Real.sq_sqrt (euclideanNormSq_nonneg ((c : ℂ) • w)), ← euclideanNorm_def,
        euclideanNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        hc_sq, euclideanNorm_def, Real.sq_sqrt (euclideanNormSq_nonneg w)]
      exact one_div_mul_cancel hnsq_pos.ne'
    have hden_eq : Complex.re (star ((c : ℂ) • w) ⬝ᵥ (Q *ᵥ ((c : ℂ) • w))) + σwSq =
        (1 / euclideanNormSq w) * Complex.re (star w ⬝ᵥ (Mat *ᵥ w)) := by
      have h1 := re_dotProduct_add_noise Q σwSq ((c : ℂ) • w)
      rw [hnorm_v, mul_one] at h1
      rw [← h1, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← sq, hc_sq]
    have hnum_eq : ‖star hBar ⬝ᵥ (S *ᵥ ((c : ℂ) • w))‖ ^ 2 =
        (1 / euclideanNormSq w) * ‖star hBar ⬝ᵥ (S *ᵥ w)‖ ^ 2 := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), hc_sq]
    have hinner_eq : star hBar ⬝ᵥ (S *ᵥ w) = star (star w ⬝ᵥ (Mat *ᵥ w)) := by
      rw [star_dotProduct_mulVec_eq, show Sᴴ *ᵥ hBar = a from rfl, ← hMw,
        star_dotProduct_comm, star_star]
    have hnorm_inner : ‖star hBar ⬝ᵥ (S *ᵥ w)‖ ^ 2 =
        (Complex.re (star w ⬝ᵥ (Mat *ᵥ w))) ^ 2 := by
      rw [hinner_eq, norm_star, ← Complex.normSq_eq_norm_sq]
      have hreal := herm_quadForm_ofReal_re hMat_herm w
      rw [← hreal]
      simp [Complex.normSq_ofReal, sq]
    have hd_pos : 0 < Complex.re (star w ⬝ᵥ (Mat *ᵥ w)) :=
      (RCLike.pos_iff.mp (hMat_pos.dotProduct_mulVec_pos hw_ne)).1
    have hrhs_re : Complex.re (star hBar ⬝ᵥ (S *ᵥ w)) = Complex.re (star w ⬝ᵥ (Mat *ᵥ w)) := by
      rw [hinner_eq, Complex.star_def, Complex.conj_re]
    rw [userSubcarrierSinr_def, hv_eq, hnum_eq, hden_eq, hnorm_inner, hrhs_re]
    have hinv_ne : (1 / euclideanNormSq w : ℝ) ≠ 0 := one_div_ne_zero hnsq_pos.ne'
    field_simp [hinv_ne, hd_pos.ne']

/-- **Generalized Rayleigh Quotient Inequality**: for any positive definite matrix
$\mathbf{M} = \mathbf{Q} + \sigma_w^2 \mathbf{I}_M$ and every nonzero vector
$\mathbf{v} \in \mathbb{C}^M$,
$$\frac{\rho_u \|\overline{\mathbf{h}}^{\mathrm{H}} \mathbf{S} \mathbf{v}\|^2}
{\mathrm{Re}(\mathbf{v}^{\mathrm{H}} \mathbf{M} \mathbf{v})}
\le \rho_u \mathrm{Re}(\overline{\mathbf{h}}^{\mathrm{H}} \mathbf{S} \mathbf{M}^{-1}
\mathbf{S}^{\mathrm{H}} \overline{\mathbf{h}}).$$ -/
theorem generalizedRayleighQuotient_le {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {ρu : ℝ} (hρ : 0 ≤ ρu)
    {σwSq : ℝ} (hσ : 0 < σwSq)
    {v : Fin M → ℂ} (hv : v ≠ 0) :
    let Mat := Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
    (ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2) / Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) ≤
      ρu * Complex.re (star hBar ⬝ᵥ (S *ᵥ (Mat⁻¹ *ᵥ (Sᴴ *ᵥ hBar)))) := by
  intro Mat
  set a : Fin M → ℂ := Sᴴ *ᵥ hBar
  set w : Fin M → ℂ := Mat⁻¹ *ᵥ a
  have hMat_pos : Mat.PosDef := interferenceCovPlusNoise_posDef hQ hσ
  have hMat_herm : Mat.IsHermitian := hMat_pos.isHermitian
  have hMat_det : IsUnit Mat.det :=
    (Matrix.isUnit_iff_isUnit_det Mat).mp (Matrix.PosDef.isUnit hMat_pos)
  have hMat_inv : Mat * Mat⁻¹ = 1 := Matrix.mul_nonsing_inv Mat hMat_det
  have hMw : Mat *ᵥ w = a := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hMat_inv, Matrix.one_mulVec]
  have hden_v_pos : 0 < Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) :=
    (RCLike.pos_iff.mp (hMat_pos.dotProduct_mulVec_pos hv)).1
  by_cases ha : a = 0
  · have hnum0 : star hBar ⬝ᵥ (S *ᵥ v) = 0 := by
      rw [star_dotProduct_mulVec_eq]
      simp [a, ha]
    have hw0 : w = 0 := by simp [w, ha]
    simp [hnum0, hw0]
  · have hw_ne : w ≠ 0 := fun hw0 ↦ ha (by rw [← hMw, hw0, Matrix.mulVec_zero])
    have hd_pos : 0 < Complex.re (star w ⬝ᵥ (Mat *ᵥ w)) :=
      (RCLike.pos_iff.mp (hMat_pos.dotProduct_mulVec_pos hw_ne)).1
    set d : ℝ := Complex.re (star w ⬝ᵥ (Mat *ᵥ w))
    set z : ℂ := star w ⬝ᵥ (Mat *ᵥ v)
    set α : ℂ := z / (d : ℂ)
    have hquad_nn : 0 ≤ Complex.re (star (v - α • w) ⬝ᵥ (Mat *ᵥ (v - α • w))) :=
      (RCLike.nonneg_iff.mp (hMat_pos.posSemidef.dotProduct_mulVec_nonneg (v - α • w))).1
    rw [herm_quadForm_sub_smul hMat_herm] at hquad_nn
    have hww : star w ⬝ᵥ (Mat *ᵥ w) = (d : ℂ) := (herm_quadForm_ofReal_re hMat_herm w).symm
    have hterm1 : α * star z = ((‖z‖ ^ 2 / d : ℝ) : ℂ) := by
      dsimp [α]
      rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    have hterm2 : star α * z = ((‖z‖ ^ 2 / d : ℝ) : ℂ) := by
      dsimp [α]
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm _ z,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    have hterm3 : star α * α * (d : ℂ) = ((‖z‖ ^ 2 / d : ℝ) : ℂ) := by
      dsimp [α]
      rw [map_div₀, Complex.conj_ofReal]
      have hmul : (starRingEnd ℂ z / (d : ℂ)) * (z / (d : ℂ)) * (d : ℂ) =
          (starRingEnd ℂ z * z) / (d : ℂ) := by
        field_simp [hd_pos.ne']
      rw [hmul, mul_comm _ z, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_div]
    have hre_sub : Complex.re (star v ⬝ᵥ (Mat *ᵥ v) - α * star z - star α * z +
        star α * α * (star w ⬝ᵥ (Mat *ᵥ w))) =
        Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) - ‖z‖ ^ 2 / d := by
      rw [hww, hterm1, hterm2, hterm3]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      ring
    rw [hre_sub] at hquad_nn
    have hz_eq : ‖z‖ ^ 2 = ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2 := by
      have hz_inner : star hBar ⬝ᵥ (S *ᵥ v) = z := by
        rw [star_dotProduct_mulVec_eq, show Sᴴ *ᵥ hBar = a from rfl, ← hMw]
        dsimp [z]
        rw [Matrix.star_mulVec, hMat_herm.eq, Matrix.dotProduct_mulVec]
      rw [hz_inner]
    have hrhs_re : Complex.re (star hBar ⬝ᵥ (S *ᵥ w)) = d := by
      have hinner : star hBar ⬝ᵥ (S *ᵥ w) = star (star w ⬝ᵥ (Mat *ᵥ w)) := by
        rw [star_dotProduct_mulVec_eq, show Sᴴ *ᵥ hBar = a from rfl, ← hMw,
          star_dotProduct_comm, star_star]
      rw [hinner, Complex.star_def, Complex.conj_re]
    have hcs : ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2 ≤ Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) * d := by
      rw [← hz_eq, ← div_le_iff₀ hd_pos]
      linarith
    rw [div_le_iff₀ hden_v_pos, hrhs_re]
    calc ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2
        ≤ ρu * (Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) * d) := mul_le_mul_of_nonneg_left hcs hρ
      _ = (ρu * d) * Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) := by ring

/-- **Global Optimality of the MMSE Digital Precoder (Section III.B eqs. (25)–(26))**:
for every nonzero precoding vector $\mathbf{v}$ satisfying the power constraint
$\|\mathbf{v}\|_2 \le 1$ (and in particular every unit-norm vector $\|\mathbf{v}\|_2 = 1$),
`mmsePrecoder Q σwSq S hBar` maximizes `userSubcarrierSinr`. -/
theorem mmsePrecoder_optimal {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {ρu : ℝ} (hρ : 0 ≤ ρu)
    {σwSq : ℝ} (hσ : 0 < σwSq)
    {v : Fin M → ℂ} (hv : v ≠ 0) (hvNorm : euclideanNorm v ≤ 1) :
    userSubcarrierSinr hBar S Q ρu σwSq v ≤
      userSubcarrierSinr hBar S Q ρu σwSq (mmsePrecoder Q σwSq S hBar) := by
  rw [mmsePrecoder_sinr_eq hBar S hQ ρu hσ, userSubcarrierSinr_def]
  set Mat := Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hMat_pos : Mat.PosDef := interferenceCovPlusNoise_posDef hQ hσ
  have hden_Mat_pos : 0 < Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) :=
    (RCLike.pos_iff.mp (hMat_pos.dotProduct_mulVec_pos hv)).1
  have hnormSq_le : euclideanNormSq v ≤ 1 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvNorm 2
    rw [one_pow, ← euclideanNorm_def, euclideanNorm_def,
      Real.sq_sqrt (euclideanNormSq_nonneg v)] at hsq
    exact hsq
  have hden_le : Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) ≤ Complex.re (star v ⬝ᵥ (Q *ᵥ v)) + σwSq := by
    rw [re_dotProduct_add_noise]
    nlinarith
  calc (ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2) / (Complex.re (star v ⬝ᵥ (Q *ᵥ v)) + σwSq)
      ≤ (ρu * ‖star hBar ⬝ᵥ (S *ᵥ v)‖ ^ 2) / Complex.re (star v ⬝ᵥ (Mat *ᵥ v)) :=
        div_le_div_of_nonneg_left (by positivity) hden_Mat_pos hden_le
    _ ≤ ρu * Complex.re (star hBar ⬝ᵥ (S *ᵥ (Mat⁻¹ *ᵥ (Sᴴ *ᵥ hBar)))) :=
        generalizedRayleighQuotient_le hBar S hQ hρ hσ hv

end MMSEPrecoder

/-! ### Iterative Waterfilling Power Allocation (Eqs. (27)–(29)) -/

section IterativeWaterfilling

/-- Effective subcarrier channel gain
$g_u^{(k)} = \rho^{(k)} \mathrm{Re}(\overline{\mathbf{h}}_u^{(k)\mathrm{H}} \mathbf{S}^{(k)}
(\mathbf{Q}_u^{(k)} + \sigma_w^2 \mathbf{I}_M)^{-1} \mathbf{S}^{(k)\mathrm{H}}
\overline{\mathbf{h}}_u^{(k)})$ appearing in eqs. (26), (27), and (29). -/
noncomputable def subcarrierChannelGain {M : ℕ}
    (hBar : Fin M → ℂ)
    (S Q : Matrix (Fin M) (Fin M) ℂ)
    (ρTotal σwSq : ℝ) : ℝ :=
  ρTotal * Complex.re (star hBar ⬝ᵥ
    (S *ᵥ ((Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ (Sᴴ *ᵥ hBar))))

lemma subcarrierChannelGain_def {M : ℕ}
    (hBar : Fin M → ℂ)
    (S Q : Matrix (Fin M) (Fin M) ℂ)
    (ρTotal σwSq : ℝ) :
    subcarrierChannelGain hBar S Q ρTotal σwSq =
      ρTotal * Complex.re (star hBar ⬝ᵥ
        (S *ᵥ ((Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ *ᵥ (Sᴴ *ᵥ hBar)))) :=
  rfl

/-- `subcarrierChannelGain` is nonnegative when `0 ≤ ρTotal`, `Q.PosSemidef`, and `0 < σwSq`. -/
theorem subcarrierChannelGain_nonneg {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    {ρTotal σwSq : ℝ} (hρ : 0 ≤ ρTotal) (hσ : 0 < σwSq) :
    0 ≤ subcarrierChannelGain hBar S Q ρTotal σwSq := by
  set Mat := Q + ((σwSq : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hMat_inv_pos : Mat⁻¹.PosDef := interferenceCovPlusNoise_inv_posDef hQ hσ
  have hinner : star hBar ⬝ᵥ (S *ᵥ (Mat⁻¹ *ᵥ (Sᴴ *ᵥ hBar))) =
      star (Sᴴ *ᵥ hBar) ⬝ᵥ (Mat⁻¹ *ᵥ (Sᴴ *ᵥ hBar)) :=
    star_dotProduct_mulVec_eq hBar S (Mat⁻¹ *ᵥ (Sᴴ *ᵥ hBar))
  rw [subcarrierChannelGain_def]
  change 0 ≤ ρTotal * Complex.re (star hBar ⬝ᵥ (S *ᵥ (Mat⁻¹ *ᵥ (Sᴴ *ᵥ hBar))))
  rw [hinner]
  exact mul_nonneg hρ
    (RCLike.nonneg_iff.mp (hMat_inv_pos.posSemidef.dotProduct_mulVec_nonneg (Sᴴ *ᵥ hBar))).1

/-- With power sharing ratio $p_u$ ($\rho_u^{(k)} = p_u \rho^{(k)}$) and the MMSE digital
precoder (eq. (25)), the achieved subcarrier spectral efficiency $R_u^{(k)}$ equals
$\log_2(1 + p_u g_u^{(k)})$ (eq. (26)). -/
theorem userSubcarrierRate_mmsePrecoder_eq {M : ℕ}
    (hBar : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef)
    (pu ρTotal : ℝ) {σwSq : ℝ} (hσ : 0 < σwSq) :
    userSubcarrierRate hBar S Q (pu * ρTotal) σwSq (mmsePrecoder Q σwSq S hBar) =
      Real.logb 2 (1 + pu * subcarrierChannelGain hBar S Q ρTotal σwSq) := by
  rw [userSubcarrierRate_def, mmsePrecoder_sinr_eq hBar S hQ (pu * ρTotal) hσ,
    subcarrierChannelGain_def, mul_assoc]

/-- Interference-plus-error covariance matrix $\mathbf{Q}_u^{(k, t-1)}$ evaluated at the
previous-iteration power sharing ratios $p_1^{(t-1)}, \dots, p_U^{(t-1)}$ (eq. (28)). -/
noncomputable def iterInterferenceCov {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    (C : Fin U → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρTotal : ℝ) (pPrev : Fin U → ℝ) (u : Fin U) : Matrix (Fin M) (Fin M) ℂ :=
  interferenceCovMatrix hBar C S (fun u' ↦ pPrev u' * ρTotal) u

lemma iterInterferenceCov_def {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    (C : Fin U → Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ)
    (ρTotal : ℝ) (pPrev : Fin U → ℝ) (u : Fin U) :
    iterInterferenceCov hBar C S ρTotal pPrev u =
      interferenceCovMatrix hBar C S (fun u' ↦ pPrev u' * ρTotal) u := rfl

/-- `iterInterferenceCov` is positive semidefinite when `0 ≤ ρTotal`, `0 ≤ pPrev u'`, and
`(C u').PosSemidef`. -/
theorem iterInterferenceCov_posSemidef {U M : ℕ}
    (hBar : Fin U → Fin M → ℂ)
    {C : Fin U → Matrix (Fin M) (Fin M) ℂ}
    (S : Matrix (Fin M) (Fin M) ℂ)
    {ρTotal : ℝ} (hρ : 0 ≤ ρTotal)
    {pPrev : Fin U → ℝ} (hp : ∀ u', 0 ≤ pPrev u')
    (hC : ∀ u', (C u').PosSemidef)
    (u : Fin U) :
    (iterInterferenceCov hBar C S ρTotal pPrev u).PosSemidef :=
  interferenceCovMatrix_posSemidef hBar S (fun u' ↦ mul_nonneg (hp u') hρ) hC u

/-- Closed-form water-level formula $\varrho = \frac{1}{U}\left(1 + \sum_{u=1}^U
\frac{1}{g_u^{(k)}}\right)$ of eq. (29). -/
noncomputable def waterLevelFormula {U : ℕ} (g : Fin U → ℝ) : ℝ :=
  (1 / (U : ℝ)) * (1 + ∑ u : Fin U, 1 / g u)

lemma waterLevelFormula_def {U : ℕ} (g : Fin U → ℝ) :
    waterLevelFormula g = (1 / (U : ℝ)) * (1 + ∑ u : Fin U, 1 / g u) := rfl

/-- Single iterative waterfilling power allocation update
$p_u^{(t)} = [\varrho^{(t-1)} - 1 / g_u^{(k)}]^+ = \max(0, \varrho^{(t-1)} - 1 / g_u^{(k)})$
(eq. (27)). -/
noncomputable def iterWaterfillingStep {U : ℕ} (g : Fin U → ℝ) (u : Fin U) : ℝ :=
  max 0 (waterLevelFormula g - 1 / g u)

lemma iterWaterfillingStep_def {U : ℕ} (g : Fin U → ℝ) :
    iterWaterfillingStep g = fun u ↦ max 0 (waterLevelFormula g - 1 / g u) := rfl

@[simp]
lemma iterWaterfillingStep_apply {U : ℕ} (g : Fin U → ℝ) (u : Fin U) :
    iterWaterfillingStep g u = max 0 (waterLevelFormula g - 1 / g u) := rfl

/-- Every coordinate of `iterWaterfillingStep g` is nonnegative. -/
theorem iterWaterfillingStep_nonneg {U : ℕ} (g : Fin U → ℝ) (u : Fin U) :
    0 ≤ iterWaterfillingStep g u :=
  le_max_left _ _

/-- `iterWaterfillingStep g` coincides with `Optimization.waterfillingAlloc` with unit weights
and dual multiplier $\lambda = 1 / \varrho$. -/
theorem iterWaterfillingStep_eq_waterfillingAlloc {U : ℕ} (g : Fin U → ℝ) :
    iterWaterfillingStep g =
      Optimization.waterfillingAlloc (fun _ : Fin U ↦ 1) g (1 / waterLevelFormula g) := by
  ext u
  simp [iterWaterfillingStep_apply, Optimization.waterfillingAlloc_apply]

private lemma sum_waterLevelFormula_sub {U : ℕ} (hU : 0 < U) (g : Fin U → ℝ) :
    ∑ u : Fin U, (waterLevelFormula g - 1 / g u) = 1 := by
  have hU_ne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    waterLevelFormula_def]
  field_simp [hU_ne]
  ring

/-- When `0 < U` and all users are active (`0 < iterWaterfillingStep g u` for all `u`), the
iterative waterfilling power sharing ratios sum to `1`. -/
theorem sum_iterWaterfillingStep_eq_one_of_pos {U : ℕ} (hU : 0 < U) {g : Fin U → ℝ}
    (hpos : ∀ u : Fin U, 0 < iterWaterfillingStep g u) :
    ∑ u : Fin U, iterWaterfillingStep g u = 1 := by
  have hterm : ∀ u : Fin U, iterWaterfillingStep g u = waterLevelFormula g - 1 / g u := by
    intro u
    have hu := hpos u
    rw [iterWaterfillingStep_apply] at hu ⊢
    by_cases hle : 0 ≤ waterLevelFormula g - 1 / g u
    · exact max_eq_right hle
    · rw [max_eq_left (not_le.mp hle).le] at hu
      exact absurd hu (lt_irrefl 0)
  simp_rw [hterm]
  exact sum_waterLevelFormula_sub hU g

/-- In general (without restricting the water-level sum to the active user subset), the sum of
`iterWaterfillingStep g u` satisfies `1 ≤ ∑ u : Fin U, iterWaterfillingStep g u`. -/
theorem sum_iterWaterfillingStep_ge_one {U : ℕ} (hU : 0 < U) (g : Fin U → ℝ) :
    1 ≤ ∑ u : Fin U, iterWaterfillingStep g u := by
  rw [← sum_waterLevelFormula_sub hU g]
  exact Finset.sum_le_sum fun u _ ↦ le_max_right 0 (waterLevelFormula g - 1 / g u)

/-- Strict inequality `1 < ∑ u : Fin U, iterWaterfillingStep g u` holds whenever at least one
user `u₀` has `waterLevelFormula g < 1 / g u₀` (so `iterWaterfillingStep g u₀ = 0` clips a
strictly negative difference to `0`). -/
theorem one_lt_sum_iterWaterfillingStep_of_exists_lt {U : ℕ} (hU : 0 < U) {g : Fin U → ℝ}
    (hex : ∃ u₀ : Fin U, waterLevelFormula g < 1 / g u₀) :
    1 < ∑ u : Fin U, iterWaterfillingStep g u := by
  obtain ⟨u₀, hu₀⟩ := hex
  rw [← sum_waterLevelFormula_sub hU g]
  refine Finset.sum_lt_sum (fun u _ ↦ le_max_right 0 (waterLevelFormula g - 1 / g u))
    ⟨u₀, Finset.mem_univ u₀, ?_⟩
  rw [iterWaterfillingStep_apply, max_eq_left (sub_nonpos.mpr hu₀.le)]
  linarith

/-- When `0 < U`, `∀ u, 0 < g u`, and all users are active (`∀ u, 0 < iterWaterfillingStep g u`),
`iterWaterfillingStep g` is a global maximizer of the subcarrier base-2 logarithmic sum-rate
`∑ u : Fin U, Real.logb 2 (1 + p u * g u)` on the simplex `{p | (∀ u, 0 ≤ p u) ∧ ∑ u, p u ≤ 1}`. -/
theorem iterWaterfillingStep_isMaxOn_sumRate {U : ℕ} (hU : 0 < U) {g : Fin U → ℝ}
    (hg : ∀ u : Fin U, 0 < g u) (hpos : ∀ u : Fin U, 0 < iterWaterfillingStep g u) :
    IsMaxOn (fun p : Fin U → ℝ ↦ ∑ u : Fin U, Real.logb 2 (1 + p u * g u))
      {p : Fin U → ℝ | (∀ u, 0 ≤ p u) ∧ ∑ u, p u ≤ 1}
      (iterWaterfillingStep g) := by
  have hsum_inv : 0 < ∑ u : Fin U, 1 / g u :=
    Finset.sum_pos (fun u _ ↦ one_div_pos.mpr (hg u))
      ⟨⟨0, hU⟩, Finset.mem_univ _⟩
  have hU_pos : (0 : ℝ) < U := Nat.cast_pos.mpr hU
  have hwl_pos : 0 < waterLevelFormula g := by
    rw [waterLevelFormula_def]
    positivity
  have hlam_pos : 0 < 1 / waterLevelFormula g := one_div_pos.mpr hwl_pos
  have htot : Optimization.waterLevelTotal (fun _ : Fin U ↦ 1) g Finset.univ
      (1 / waterLevelFormula g) = 1 := by
    rw [← Optimization.sum_waterfillingAlloc, ← iterWaterfillingStep_eq_waterfillingAlloc]
    exact sum_iterWaterfillingStep_eq_one_of_pos hU hpos
  have hmax := Optimization.isMaxOn_waterfillingAlloc_logb (s := Finset.univ)
    (fun _ _ ↦ zero_lt_one) (fun u _ ↦ hg u) hlam_pos htot
  rw [← iterWaterfillingStep_eq_waterfillingAlloc] at hmax
  intro p hp
  have hmem : p ∈ {q : Fin U → ℝ | (∀ u ∈ (Finset.univ : Finset (Fin U)), 0 ≤ q u) ∧
      ∑ u ∈ Finset.univ, q u ≤ 1} := ⟨fun u _ ↦ hp.1 u, hp.2⟩
  have hle := hmax hmem
  simpa only [one_mul, mul_comm (g _)] using hle

end IterativeWaterfilling

end Papers.arxiv_2502_11182
