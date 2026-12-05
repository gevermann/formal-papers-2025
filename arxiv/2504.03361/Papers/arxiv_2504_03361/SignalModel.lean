module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Li, Rugui Yao, Alexandros-Apostolos
   A. Boulogeorgos, Theodoros A. Tsiftsis, "Fairness vs. Equality: RSMA-Based Multi-Target and
   Multi-User Integrated Sensing and Communications", arXiv:2504.03361 (v1),
   https://arxiv.org/abs/2504.03361. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# RSMA Downlink Communication Signal Model and Imperfect-CSI Bounds

Formalizes the rate-splitting multiple access (RSMA) downlink communication signal model, transmit
covariance matrices, achievable common and private stream rates, bounded channel state information
(CSI) uncertainty bounds, and Rician channel decomposition from Section II-A, Section II-B, and
Section II-C of `arXiv:2504.03361v1`.

## Main declarations

- `rankOneHermitian`, `posSemidef_rank_le_one_iff`, `posSemidef_rank_eq_one_iff`: Rank-one
  Hermitian outer product `u uᴴ` and spectral characterizations of rank-`≤ 1` and rank-`1`
  positive semidefinite matrices.
- `transmitSignalVec`, `beamformerMatrix`, `transmitCov`, `sampleTransmitCov`,
  `beamformerMatrix_mul_conjTranspose`, `sampleTransmitCov_eq_transmitCov`: Downlink RSMA transmit
  signal vector, beamforming matrix, statistical covariance `U_c + ∑_m U_m`, and block sample
  covariance.
- `receivedSignal`, `receivedSignal_sub_common`, `commonSinrVec`, `privateSinrVec`,
  `receivedSignal_avg_power`, `receivedSignal_postSic_avg_power`: User received signal before and
  after successive interference cancellation (SIC), SINR ratios, and empirical second-moment power
  identities.
- `commonSinrMat`, `privateSinrMat`, `commonRateMat`, `privateRateMat`, `sumRateMat`,
  `sumRateMat_eq_common_add_private`, `robustCommonRate`, `robustPrivateRate`: Matrix-lifted SINRs,
  achievable rates, RSMA sum-rate identity, and worst-case imperfect-CSI rate expressions.
- `csiErrorMatrix`, `csiMaxError`, `channelLowerMat`, `channelUpperMat`,
  `channelUpperMat_posSemidef`, `l2OpNorm_csiErrorMatrix_le`, `re_trace_csi_bounds`,
  `re_trace_spectral_ball_tight`: Imperfect-CSI error matrix norm bound, conservative rank-one
  trace bounds, and spectral-ball tightness.
- `ricianChannel`, `ricianChannel_weights_sq_sum`: Rician line-of-sight / non-line-of-sight channel
  combination.

## Source correspondence

- Section II-B (`ref_MTMU_RSMA_ISAC.tex`, eq. (1), `\label{signal}`): `transmitSignalVec`,
  `beamformerMatrix`, `transmitSignalVec_eq_mulVec`.
- Section II-B (`ref_MTMU_RSMA_ISAC.tex`, eqs. (2)–(4), `\label{received_signal}`,
  `\label{common_SINR}`, `\label{private_SINR}`): `receivedSignal`, `receivedSignal_sub_common`,
  `receivedSignal_avg_power`, `receivedSignal_postSic_avg_power`, `commonSinrVec`,
  `privateSinrVec`, `commonSinrMat`, `privateSinrMat`.
- Section II-B (`ref_MTMU_RSMA_ISAC.tex`, eq. (5), `\label{sum_rate}`): `commonRateMat`,
  `privateRateMat`, `sumRateMat`, `sumRateMat_eq_common_add_private`,
  `sumRateMat_le_common_add_private`.
- Section II-B (`ref_MTMU_RSMA_ISAC.tex`, eqs. (6)–(13), `\label{CSI_2}`,
  `\label{ICSI_1}`–`\label{ICSI_4}`): `csiErrorMatrix`, `csiMaxError`, `channelLowerMat`,
  `channelUpperMat`, `l2OpNorm_csiErrorMatrix_le`, `re_trace_csi_bounds`,
  `re_trace_spectral_ball_tight`, `robustCommonSinr`, `robustPrivateSinr`, `robustCommonRate`,
  `robustPrivateRate`.
- Section II-B (`ref_MTMU_RSMA_ISAC.tex`, eq. (14), `\label{covariance}`): `transmitCov`,
  `sampleTransmitCov`, `beamformerMatrix_mul_conjTranspose`, `sampleTransmitCov_eq_transmitCov`.
- Section II-C (`ref_MTMU_RSMA_ISAC.tex`, line 310): `ricianChannel`,
  `ricianChannel_weights_sq_sum`.

## Formalization notes

- Eqs. (10)–(13) write `max`/`min` equalities for `Tr(H_m U)` in terms of `H_es ± e_{h,max} I`;
  these are exact extrema over the spectral-norm perturbation ball `‖Θ_h‖₂ ≤ e_{h,max}`
  (`re_trace_spectral_ball_tight`) and valid conservative two-sided bounds over rank-one perturbed
  channels `h_es + h_er` with `‖h_er‖₂ ≤ e_h` (`re_trace_csi_bounds`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_03361

open scoped Matrix ComplexOrder

/-! ### Rank-One Hermitian Lifting and Trace Identities -/

/-- Rank-one Hermitian outer product `u uᴴ = Matrix.vecMulVec u (star u)` associated with a
complex vector `u : Fin n → ℂ`. -/
def rankOneHermitian {n : ℕ} (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec u (star u)

theorem rankOneHermitian_def {n : ℕ} (u : Fin n → ℂ) :
    rankOneHermitian u = Matrix.vecMulVec u (star u) := by rfl

@[simp]
theorem rankOneHermitian_apply {n : ℕ} (u : Fin n → ℂ) (i j : Fin n) :
    rankOneHermitian u i j = u i * star (u j) := by rfl

@[simp]
theorem rankOneHermitian_zero (n : ℕ) :
    rankOneHermitian (0 : Fin n → ℂ) = 0 := by
  ext i j
  simp [rankOneHermitian_apply]

/-- Scaling a vector by a complex scalar `c` scales `rankOneHermitian` by `‖c‖^2`. -/
theorem rankOneHermitian_smul {n : ℕ} (c : ℂ) (u : Fin n → ℂ) :
    rankOneHermitian (c • u) = (‖c‖ ^ 2 : ℝ) • rankOneHermitian u := by
  ext i j
  simp only [rankOneHermitian_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply,
    Complex.real_smul]
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    c * u i * (star c * star (u j)) = (c * star c) * (u i * star (u j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (u i * star (u j)) := by rw [hc]

/-- Every outer product `u uᴴ` is Hermitian. -/
theorem rankOneHermitian_isHermitian {n : ℕ} (u : Fin n → ℂ) :
    (rankOneHermitian u).IsHermitian := by
  ext i j
  simp [rankOneHermitian_apply, mul_comm]

/-- Every outer product `u uᴴ` is positive semidefinite. -/
theorem rankOneHermitian_posSemidef {n : ℕ} (u : Fin n → ℂ) :
    (rankOneHermitian u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star u

/-- Every outer product `u uᴴ` has matrix rank at most `1`. -/
theorem rankOneHermitian_rank_le_one {n : ℕ} (u : Fin n → ℂ) :
    (rankOneHermitian u).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le u (star u)

/-- Real part of the trace of `u uᴴ` equals the squared Euclidean norm `∑ i, ‖u i‖^2`. -/
theorem re_trace_rankOneHermitian {n : ℕ} (u : Fin n → ℂ) :
    (rankOneHermitian u).trace.re = ∑ i : Fin n, ‖u i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneHermitian_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Trace inner product `Re Tr((h hᴴ)(u uᴴ))` equals `‖hᴴ u‖^2`. -/
theorem re_trace_rankOneHermitian_mul {n : ℕ} (h u : Fin n → ℂ) :
    (rankOneHermitian h * rankOneHermitian u).trace.re = ‖star h ⬝ᵥ u‖ ^ 2 := by
  have htr : (rankOneHermitian h * rankOneHermitian u).trace =
      (star h ⬝ᵥ u) * star (star h ⬝ᵥ u) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneHermitian_apply,
      dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htr, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Rank of `u uᴴ` is `1` if and only if `u ≠ 0`. -/
theorem rankOneHermitian_rank_eq_one_iff {n : ℕ} (u : Fin n → ℂ) :
    (rankOneHermitian u).rank = 1 ↔ u ≠ 0 := by
  constructor
  · intro hr hu
    subst hu
    simp at hr
  · intro hu
    have hle : (rankOneHermitian u).rank ≤ 1 := rankOneHermitian_rank_le_one u
    have hne : rankOneHermitian u ≠ 0 := by
      intro hzero
      have htr : (rankOneHermitian u).trace.re = 0 := by simp [hzero]
      rw [re_trace_rankOneHermitian] at htr
      have hsum : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖u i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp htr
      apply hu
      ext i
      have hi := hsum i (Finset.mem_univ i)
      simpa using hi
    have hrne : (rankOneHermitian u).rank ≠ 0 := by
      intro hr0
      let hH : (rankOneHermitian u).IsHermitian := rankOneHermitian_isHermitian u
      rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_eq_zero_iff] at hr0
      have heig : ∀ i : Fin n, hH.eigenvalues i = 0 := by
        intro i
        by_contra hi
        exact hr0.false ⟨i, hi⟩
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℂ) = 0 := by
        ext i j
        by_cases hij : i = j <;> simp [hij, heig]
      rw [hdiag, Matrix.mul_zero, Matrix.zero_mul] at hspec
      exact hne hspec
    omega

/-- Spectral factorization of a positive semidefinite complex matrix of rank at most `1` as
`u uᴴ`. -/
theorem posSemidef_rank_le_one_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} :
    U.PosSemidef ∧ U.rank ≤ 1 ↔ ∃ u : Fin n → ℂ, U = rankOneHermitian u := by
  constructor
  · rintro ⟨hU, hrank⟩
    let hH : U.IsHermitian := hU.1
    have hcard : Fintype.card {i : Fin n // hH.eigenvalues i ≠ 0} ≤ 1 := by
      simpa [hH.rank_eq_card_non_zero_eigs] using hrank
    by_cases hne : Nonempty {i : Fin n // hH.eigenvalues i ≠ 0}
    · obtain ⟨⟨i₀, hi₀⟩⟩ := hne
      have hsub : Subsingleton {i : Fin n // hH.eigenvalues i ≠ 0} :=
        Fintype.card_le_one_iff_subsingleton.mp hcard
      have heig_zero : ∀ i : Fin n, i ≠ i₀ → hH.eigenvalues i = 0 := by
        intro i hii₀
        by_contra hne_i
        have heq : (⟨i, hne_i⟩ : {j : Fin n // hH.eigenvalues j ≠ 0}) = ⟨i₀, hi₀⟩ :=
          Subsingleton.elim _ _
        exact hii₀ (congrArg Subtype.val heq)
      have heig_nonneg : 0 ≤ hH.eigenvalues i₀ := hU.eigenvalues_nonneg i₀
      let W : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
      let c : ℂ := ((Real.sqrt (hH.eigenvalues i₀) : ℝ) : ℂ)
      refine ⟨fun r ↦ c * W r i₀, ?_⟩
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      rw [hspec]
      ext r s
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
        Matrix.star_apply, rankOneHermitian_apply, c, W]
      rw [Finset.sum_eq_single i₀]
      · simp only [mul_ite, mul_zero]
        rw [Finset.sum_eq_single i₀]
        · simp only [↓reduceIte]
          have hsq : ((Real.sqrt (hH.eigenvalues i₀) : ℝ) : ℂ) *
              star ((Real.sqrt (hH.eigenvalues i₀) : ℝ) : ℂ) =
              ((hH.eigenvalues i₀ : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt heig_nonneg]
          rw [star_mul']
          calc
            (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) r i₀ *
                (hH.eigenvalues i₀ : ℂ) *
                star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) s i₀)
              = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) r i₀ *
                  (((Real.sqrt (hH.eigenvalues i₀) : ℝ) : ℂ) *
                  star ((Real.sqrt (hH.eigenvalues i₀) : ℝ) : ℂ)) *
                  star ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) s i₀) := by
                    rw [hsq]
            _ = _ := by ring
        · intro j _ hji₀
          simp [hji₀]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ i₀))
      · intro j _ hji₀
        have hj0 : hH.eigenvalues j = 0 := heig_zero j hji₀
        simp [hj0]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    · refine ⟨0, ?_⟩
      have heig_all : ∀ i : Fin n, hH.eigenvalues i = 0 := by
        intro i
        by_contra hi
        exact hne ⟨⟨i, hi⟩⟩
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin n → ℂ) = 0 := by
        ext i j
        by_cases hij : i = j <;> simp [hij, heig_all]
      rw [hdiag, Matrix.mul_zero, Matrix.zero_mul] at hspec
      simpa using hspec
  · rintro ⟨u, rfl⟩
    exact ⟨rankOneHermitian_posSemidef u, rankOneHermitian_rank_le_one u⟩

/-- Characterization of positive semidefinite complex matrices of exact rank `1`. -/
theorem posSemidef_rank_eq_one_iff {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} :
    U.PosSemidef ∧ U.rank = 1 ↔ ∃ u : Fin n → ℂ, u ≠ 0 ∧ U = rankOneHermitian u := by
  constructor
  · rintro ⟨hU, hr⟩
    obtain ⟨u, rfl⟩ := posSemidef_rank_le_one_iff.mp ⟨hU, le_of_eq hr⟩
    exact ⟨u, (rankOneHermitian_rank_eq_one_iff u).mp hr, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨rankOneHermitian_posSemidef u, (rankOneHermitian_rank_eq_one_iff u).mpr hu⟩

/-- Nonzero positive semidefinite matrices of rank at most `1` have exact rank `1`. -/
theorem posSemidef_rank_eq_one_of_ne_zero {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.PosSemidef) (hle : U.rank ≤ 1) (hne : U ≠ 0) : U.rank = 1 := by
  obtain ⟨u, rfl⟩ := posSemidef_rank_le_one_iff.mp ⟨hU, hle⟩
  refine (rankOneHermitian_rank_eq_one_iff u).mpr ?_
  intro hu
  apply hne
  simp [hu]

/-- Nonnegativity of `Re Tr(A * B)` for two complex positive semidefinite matrices. -/
theorem re_trace_posSemidef_mul_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  let hHB : B.IsHermitian := hB.1
  let W : Matrix (Fin n) (Fin n) ℂ := (hHB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hspec := hHB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hspec]
  have hcyc : (A * (W * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues : Fin n → ℂ) *
      star W)).trace =
      ((star W * A * W) *
        Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues : Fin n → ℂ)).trace := by
    have hassoc : A * (W * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues : Fin n → ℂ) *
        star W) =
        (A * W * Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues : Fin n → ℂ)) * star W := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hdiag : (((star W * A * W) *
      Matrix.diagonal (RCLike.ofReal ∘ hHB.eigenvalues : Fin n → ℂ)).trace).re =
      ∑ i : Fin n, ((star W * A * W) i i).re * hHB.eigenvalues i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [hdiag]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hconjA : (star W * A * W).PosSemidef := hA.conjTranspose_mul_mul_same W
  have hdiag_nonneg : 0 ≤ ((star W * A * W) i i).re := by
    have h0 := hconjA.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp h0).1
  exact mul_nonneg hdiag_nonneg (hB.eigenvalues_nonneg i)

/-! ### Transmit Signal, Beamforming Matrix, and Transmit Covariance -/

/-- Downlink RSMA transmit signal vector `x = s_c • u_c + ∑ m, s_m • u_m` superposing one common
stream symbol `sc` and `M` private stream symbols `s`. -/
def transmitSignalVec {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) : Fin nt → ℂ :=
  sc • uc + ∑ m : Fin M, s m • u m

theorem transmitSignalVec_def {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) :
    transmitSignalVec uc u sc s = sc • uc + ∑ m : Fin M, s m • u m := by rfl

@[simp]
theorem transmitSignalVec_apply {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) (i : Fin nt) :
    transmitSignalVec uc u sc s i = sc * uc i + ∑ m : Fin M, s m * u m i := by
  simp [transmitSignalVec_def]

/-- Combined `nt × (1 + M)` transmit beamforming matrix `[u_c, u_1, ..., u_M]` indexed over
`Unit ⊕ Fin M`. -/
def beamformerMatrix {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ) :
    Matrix (Fin nt) (Unit ⊕ Fin M) ℂ :=
  Matrix.of fun i col ↦ Sum.elim (fun _ ↦ uc i) (fun m ↦ u m i) col

theorem beamformerMatrix_def {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ) :
    beamformerMatrix uc u =
      Matrix.of fun i col ↦ Sum.elim (fun _ ↦ uc i) (fun m ↦ u m i) col := by rfl

@[simp]
theorem beamformerMatrix_apply_inl {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (i : Fin nt) (x : Unit) :
    beamformerMatrix uc u i (Sum.inl x) = uc i := by rfl

@[simp]
theorem beamformerMatrix_apply_inr {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (i : Fin nt) (m : Fin M) :
    beamformerMatrix uc u i (Sum.inr m) = u m i := by rfl

/-- Matrix-vector representation `x = U *ᵥ [s_c, s_1, ..., s_M]ᵀ` of the RSMA transmit signal. -/
theorem transmitSignalVec_eq_mulVec {nt M : ℕ} (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) :
    transmitSignalVec uc u sc s =
      beamformerMatrix uc u *ᵥ Sum.elim (fun _ ↦ sc) s := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]

/-- Statistical transmit signal covariance matrix `R_X = U_c + ∑ m, U_m`. -/
def transmitCov {nt M : ℕ} (Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) : Matrix (Fin nt) (Fin nt) ℂ :=
  Uc + ∑ m : Fin M, U m

theorem transmitCov_def {nt M : ℕ} (Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) :
    transmitCov Uc U = Uc + ∑ m : Fin M, U m := by rfl

@[simp]
theorem transmitCov_apply {nt M : ℕ} (Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (i j : Fin nt) :
    transmitCov Uc U i j = Uc i j + ∑ m : Fin M, U m i j := by
  simp [transmitCov_def, Matrix.sum_apply]

/-- Hermitian preservation for `transmitCov`. -/
theorem transmitCov_isHermitian {nt M : ℕ} {Uc : Matrix (Fin nt) (Fin nt) ℂ}
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ}
    (hUc : Uc.IsHermitian) (hU : ∀ m, (U m).IsHermitian) :
    (transmitCov Uc U).IsHermitian := by
  rw [transmitCov_def]
  refine hUc.add ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact congrFun (congrFun (hU m) i) j

/-- Positive semidefiniteness of `transmitCov Uc U` when `Uc` and each `U m` are positive
semidefinite. -/
theorem transmitCov_posSemidef {nt M : ℕ} {Uc : Matrix (Fin nt) (Fin nt) ℂ}
    {U : Fin M → Matrix (Fin nt) (Fin nt) ℂ}
    (hUc : Uc.PosSemidef) (hU : ∀ m, (U m).PosSemidef) :
    (transmitCov Uc U).PosSemidef := by
  rw [transmitCov_def]
  exact hUc.add (Finset.sum_induction U Matrix.PosSemidef (fun _ _ ↦ Matrix.PosSemidef.add)
    Matrix.PosSemidef.zero fun m _ ↦ hU m)

/-- Real trace decomposition `Re Tr(U_c + ∑ m, U_m) = Re Tr(U_c) + ∑ m, Re Tr(U_m)`. -/
theorem re_trace_transmitCov {nt M : ℕ} (Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) :
    (transmitCov Uc U).trace.re = Uc.trace.re + ∑ m : Fin M, (U m).trace.re := by
  rw [transmitCov_def, Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum]

/-- Outer product `U * Uᴴ` of the beamforming matrix equals `U_c + ∑ m, U_m` with
`U_c = rankOneHermitian u_c` and `U_m = rankOneHermitian u_m`. -/
theorem beamformerMatrix_mul_conjTranspose {nt M : ℕ} (uc : Fin nt → ℂ)
    (u : Fin M → Fin nt → ℂ) :
    beamformerMatrix uc u * (beamformerMatrix uc u)ᴴ =
      transmitCov (rankOneHermitian uc) (fun m ↦ rankOneHermitian (u m)) := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Sample transmit covariance matrix `T⁻¹ • ∑ t, x(t) x(t)ᴴ` over `T` coherent transmission
blocks. -/
noncomputable def sampleTransmitCov {nt T : ℕ} (x : Fin T → Fin nt → ℂ) :
    Matrix (Fin nt) (Fin nt) ℂ :=
  (T : ℂ)⁻¹ • ∑ t : Fin T, rankOneHermitian (x t)

theorem sampleTransmitCov_def {nt T : ℕ} (x : Fin T → Fin nt → ℂ) :
    sampleTransmitCov x = (T : ℂ)⁻¹ • ∑ t : Fin T, rankOneHermitian (x t) := by rfl

/-- Sample transmit covariance equals `X * Xᴴ` scaled by `T⁻¹` when columns of `X` are `x t`. -/
theorem sampleTransmitCov_eq_mul_conjTranspose {nt T : ℕ} (X : Matrix (Fin nt) (Fin T) ℂ) :
    sampleTransmitCov (fun t i ↦ X i t) = (T : ℂ)⁻¹ • (X * Xᴴ) := by
  ext i j
  simp [sampleTransmitCov_def, Matrix.mul_apply, Matrix.sum_apply, rankOneHermitian_apply]

/-- Sample transmit covariance coincides with statistical transmit covariance `U_c + ∑ m, U_m`
whenever the stream sequences over `T > 0` blocks have unit empirical power and vanishing empirical
cross-correlations. -/
theorem sampleTransmitCov_eq_transmitCov {nt M T : ℕ} (hT : 0 < T)
    (uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : Fin T → ℂ) (s : Fin M → Fin T → ℂ)
    (hsc_pow : ∑ t : Fin T, sc t * star (sc t) = (T : ℂ))
    (hs_pow : ∀ m : Fin M, ∑ t : Fin T, s m t * star (s m t) = (T : ℂ))
    (hcross_cs : ∀ m : Fin M, ∑ t : Fin T, sc t * star (s m t) = 0)
    (hcross_ss : ∀ m₁ m₂ : Fin M, m₁ ≠ m₂ → ∑ t : Fin T, s m₁ t * star (s m₂ t) = 0) :
    sampleTransmitCov (fun t ↦ transmitSignalVec uc u (sc t) (fun m ↦ s m t)) =
      transmitCov (rankOneHermitian uc) (fun m ↦ rankOneHermitian (u m)) := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcross_sc : ∀ m : Fin M, ∑ t : Fin T, s m t * star (sc t) = 0 := by
    intro m
    have h0 := congrArg star (hcross_cs m)
    rw [star_sum, star_zero] at h0
    simpa [star_mul', mul_comm] using h0
  ext i j
  rw [sampleTransmitCov_def, Matrix.smul_apply, Matrix.sum_apply, transmitCov_apply]
  have hsum :
      (∑ t : Fin T, rankOneHermitian (transmitSignalVec uc u (sc t) (fun m ↦ s m t)) i j) =
        (T : ℂ) * (rankOneHermitian uc i j + ∑ m : Fin M, rankOneHermitian (u m) i j) := by
    simp only [rankOneHermitian_apply, transmitSignalVec_apply, star_add, star_sum, star_mul']
    have hexpand : ∀ t : Fin T,
        (sc t * uc i + ∑ m : Fin M, s m t * u m i) *
          (star (sc t) * star (uc j) + ∑ n : Fin M, star (s n t) * star (u n j)) =
        ((sc t * star (sc t)) * (uc i * star (uc j)) +
          ∑ n : Fin M, (sc t * star (s n t)) * (uc i * star (u n j))) +
        ((∑ m : Fin M, (s m t * star (sc t)) * (u m i * star (uc j))) +
          ∑ m : Fin M, ∑ n : Fin M, (s m t * star (s n t)) * (u m i * star (u n j))) := by
      intro t
      rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun n _ ↦ by ring
      · congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ by ring
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    have h1 : (∑ t : Fin T, (sc t * star (sc t)) * (uc i * star (uc j))) =
        (T : ℂ) * (uc i * star (uc j)) := by
      rw [← Finset.sum_mul, hsc_pow]
    have h2 : (∑ t : Fin T, ∑ n : Fin M, (sc t * star (s n t)) * (uc i * star (u n j))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [← Finset.sum_mul, hcross_cs n, zero_mul]
    have h3 : (∑ t : Fin T, ∑ m : Fin M, (s m t * star (sc t)) * (u m i * star (uc j))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [← Finset.sum_mul, hcross_sc m, zero_mul]
    have h4 : (∑ t : Fin T, ∑ m : Fin M, ∑ n : Fin M,
          (s m t * star (s n t)) * (u m i * star (u n j))) =
        (T : ℂ) * ∑ m : Fin M, u m i * star (u m j) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_eq_single m]
      · rw [← Finset.sum_mul, hs_pow m]
      · intro n _ hnm
        rw [← Finset.sum_mul, hcross_ss m n hnm.symm, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ m))
    rw [h1, h2, h3, h4]
    ring
  rw [hsum, smul_eq_mul, inv_mul_cancel_left₀ hT_ne]

/-! ### Downlink Received Signal, SIC Decomposition, SINR, and Achievable Rates -/

/-- Baseband signal `y_m = (h_mᴴ u_c) s_c + ∑ j, (h_mᴴ u_j) s_j + n_m` received at user `m`. -/
def receivedSignal {nt M : ℕ} (hm uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) (nm : ℂ) : ℂ :=
  (star hm ⬝ᵥ uc) * sc + (∑ j : Fin M, (star hm ⬝ᵥ u j) * s j) + nm

theorem receivedSignal_def {nt M : ℕ} (hm uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) (nm : ℂ) :
    receivedSignal hm uc u sc s nm =
      (star hm ⬝ᵥ uc) * sc + (∑ j : Fin M, (star hm ⬝ᵥ u j) * s j) + nm := by rfl

/-- The user received signal equals `h_mᴴ x + n_m` applied to `transmitSignalVec`. -/
theorem receivedSignal_eq_inner_transmitSignalVec {nt M : ℕ} (hm uc : Fin nt → ℂ)
    (u : Fin M → Fin nt → ℂ) (sc : ℂ) (s : Fin M → ℂ) (nm : ℂ) :
    receivedSignal hm uc u sc s nm = star hm ⬝ᵥ transmitSignalVec uc u sc s + nm := by
  simp only [receivedSignal_def, transmitSignalVec_def, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_sum]
  congr 1
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Post-SIC received signal at user `m` after cancelling the decoded common stream
`(h_mᴴ u_c) s_c`, isolating desired private signal `(h_mᴴ u_m) s_m` from interference and noise. -/
theorem receivedSignal_sub_common {nt M : ℕ} (hm uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : ℂ) (s : Fin M → ℂ) (nm : ℂ) (m : Fin M) :
    receivedSignal hm uc u sc s nm - (star hm ⬝ᵥ uc) * sc =
      (star hm ⬝ᵥ u m) * s m +
        (∑ j ∈ Finset.univ.erase m, (star hm ⬝ᵥ u j) * s j) + nm := by
  rw [receivedSignal_def]
  have hsplit : (∑ j : Fin M, (star hm ⬝ᵥ u j) * s j) =
      (star hm ⬝ᵥ u m) * s m + ∑ j ∈ Finset.univ.erase m, (star hm ⬝ᵥ u j) * s j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  rw [hsplit]
  ring

private lemma orthogonal_family_norm_sq_sum {ι : Type*} [Fintype ι] {T : ℕ}
    (c : ι → ℂ) (v : ι → Fin T → ℂ)
    (horth : ∀ a b : ι, a ≠ b → ∑ t : Fin T, star (v a t) * v b t = 0) :
    (∑ t : Fin T, ‖∑ a : ι, c a * v a t‖ ^ 2) =
      ∑ a : ι, ‖c a‖ ^ 2 * (∑ t : Fin T, ‖v a t‖ ^ 2) := by
  classical
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_re, star_sum, star_mul', Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Complex.re_sum]
  rw [Finset.sum_comm]
  have hinner :
      (∑ x : ι, ∑ t : Fin T, ∑ i : ι, star (c x) * star (v x t) * (c i * v i t)) =
        ∑ x : ι, (star (c x) * c x) * ∑ t : Fin T, star (v x t) * v x t := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    · intro y _ hyx
      have hpull : (∑ t : Fin T, star (c x) * star (v x t) * (c y * v y t)) =
          (star (c x) * c y) * ∑ t : Fin T, star (v x t) * v y t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hpull, horth x y hyx.symm, mul_zero]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hc : star (c a) * c a = (((star (c a) * c a).re : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
    simp
  have hv : (∑ t : Fin T, star (v a t) * v a t) =
      ((∑ t : Fin T, (star (v a t) * v a t).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
    simp
  rw [hc, hv, ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
  simp

/-- Second-moment received power decomposition before SIC: for empirically uncorrelated unit-power
streams and noise of empirical variance `σSq`, average received power splits into common signal
power `‖h_mᴴ u_c‖^2` plus interference-plus-noise power `∑_j ‖h_mᴴ u_j‖^2 + σSq`. -/
theorem receivedSignal_avg_power {nt M T : ℕ}
    (hm uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : Fin T → ℂ) (s : Fin M → Fin T → ℂ) (nm : Fin T → ℂ) (σSq : ℝ)
    (hsc_pow : (T : ℝ)⁻¹ * (∑ t : Fin T, ‖sc t‖ ^ 2) = 1)
    (hs_pow : ∀ j : Fin M, (T : ℝ)⁻¹ * (∑ t : Fin T, ‖s j t‖ ^ 2) = 1)
    (hnm_pow : (T : ℝ)⁻¹ * (∑ t : Fin T, ‖nm t‖ ^ 2) = σSq)
    (hcs : ∀ j : Fin M, ∑ t : Fin T, star (sc t) * s j t = 0)
    (hcn : ∑ t : Fin T, star (sc t) * nm t = 0)
    (hss : ∀ i j : Fin M, i ≠ j → ∑ t : Fin T, star (s i t) * s j t = 0)
    (hsn : ∀ j : Fin M, ∑ t : Fin T, star (s j t) * nm t = 0) :
    (T : ℝ)⁻¹ * (∑ t : Fin T,
        ‖receivedSignal hm uc u (sc t) (fun j ↦ s j t) (nm t)‖ ^ 2) =
      ‖star hm ⬝ᵥ uc‖ ^ 2 + ((∑ j : Fin M, ‖star hm ⬝ᵥ u j‖ ^ 2) + σSq) := by
  let c : Unit ⊕ (Fin M ⊕ Unit) → ℂ :=
    Sum.elim (fun _ ↦ star hm ⬝ᵥ uc) (Sum.elim (fun j ↦ star hm ⬝ᵥ u j) (fun _ ↦ 1))
  let v : Unit ⊕ (Fin M ⊕ Unit) → Fin T → ℂ :=
    Sum.elim (fun _ ↦ sc) (Sum.elim s (fun _ ↦ nm))
  have hrec : ∀ t : Fin T,
      receivedSignal hm uc u (sc t) (fun j ↦ s j t) (nm t) =
        ∑ a : Unit ⊕ (Fin M ⊕ Unit), c a * v a t := by
    intro t
    simp [receivedSignal_def, Fintype.sum_sum_type, c, v, add_assoc]
  have horth : ∀ a b : Unit ⊕ (Fin M ⊕ Unit), a ≠ b → ∑ t : Fin T, star (v a t) * v b t = 0 := by
    intro a b hab
    rcases a with ⟨⟩ | (i | ⟨⟩) <;> rcases b with ⟨⟩ | (j | ⟨⟩)
    · exact False.elim (hab rfl)
    · exact hcs j
    · exact hcn
    · have h0 := congrArg star (hcs i)
      rw [star_sum, star_zero] at h0
      simpa [v, star_mul', mul_comm] using h0
    · exact hss i j (fun h ↦ hab (by simp [h]))
    · exact hsn i
    · have h0 := congrArg star hcn
      rw [star_sum, star_zero] at h0
      simpa [v, star_mul', mul_comm] using h0
    · have h0 := congrArg star (hsn j)
      rw [star_sum, star_zero] at h0
      simpa [v, star_mul', mul_comm] using h0
    · exact False.elim (hab rfl)
  simp_rw [hrec]
  rw [orthogonal_family_norm_sq_sum c v horth]
  simp only [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, Sum.elim_inl,
    Sum.elim_inr, c, v, norm_one, one_pow, one_mul]
  rw [mul_add, mul_add, ← mul_assoc, mul_comm (T : ℝ)⁻¹ (‖star hm ⬝ᵥ uc‖ ^ 2), mul_assoc, hsc_pow,
    mul_one, Finset.mul_sum, hnm_pow]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm (T : ℝ)⁻¹ (‖star hm ⬝ᵥ u j‖ ^ 2), mul_assoc, hs_pow j, mul_one]

/-- Post-SIC second-moment received power decomposition at user `m`, splitting into private signal
power `‖h_mᴴ u_m‖^2` plus residual interference-plus-noise power `∑_{j ≠ m} ‖h_mᴴ u_j‖^2 + σSq`. -/
theorem receivedSignal_postSic_avg_power {nt M T : ℕ}
    (hm uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (sc : Fin T → ℂ) (s : Fin M → Fin T → ℂ) (nm : Fin T → ℂ) (σSq : ℝ) (m : Fin M)
    (hs_pow : ∀ j : Fin M, (T : ℝ)⁻¹ * (∑ t : Fin T, ‖s j t‖ ^ 2) = 1)
    (hnm_pow : (T : ℝ)⁻¹ * (∑ t : Fin T, ‖nm t‖ ^ 2) = σSq)
    (hss : ∀ i j : Fin M, i ≠ j → ∑ t : Fin T, star (s i t) * s j t = 0)
    (hsn : ∀ j : Fin M, ∑ t : Fin T, star (s j t) * nm t = 0) :
    (T : ℝ)⁻¹ * (∑ t : Fin T,
        ‖receivedSignal hm uc u (sc t) (fun j ↦ s j t) (nm t) -
          (star hm ⬝ᵥ uc) * sc t‖ ^ 2) =
      ‖star hm ⬝ᵥ u m‖ ^ 2 +
        ((∑ j ∈ Finset.univ.erase m, ‖star hm ⬝ᵥ u j‖ ^ 2) + σSq) := by
  let c : Fin M ⊕ Unit → ℂ := Sum.elim (fun j ↦ star hm ⬝ᵥ u j) (fun _ ↦ 1)
  let v : Fin M ⊕ Unit → Fin T → ℂ := Sum.elim s (fun _ ↦ nm)
  have hrec : ∀ t : Fin T,
      receivedSignal hm uc u (sc t) (fun j ↦ s j t) (nm t) - (star hm ⬝ᵥ uc) * sc t =
        ∑ a : Fin M ⊕ Unit, c a * v a t := by
    intro t
    rw [receivedSignal_def]
    simp only [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, c, v, one_mul]
    ring
  have horth : ∀ a b : Fin M ⊕ Unit, a ≠ b → ∑ t : Fin T, star (v a t) * v b t = 0 := by
    intro a b hab
    rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
    · exact hss i j (fun h ↦ hab (by simp [h]))
    · exact hsn i
    · have h0 := congrArg star (hsn j)
      rw [star_sum, star_zero] at h0
      simpa [v, star_mul', mul_comm] using h0
    · exact False.elim (hab rfl)
  simp_rw [hrec]
  rw [orthogonal_family_norm_sq_sum c v horth]
  simp only [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton, Sum.elim_inl,
    Sum.elim_inr, c, v, norm_one, one_pow, one_mul]
  rw [mul_add, Finset.mul_sum, hnm_pow]
  have hsum : (∑ j : Fin M, (T : ℝ)⁻¹ * (‖star hm ⬝ᵥ u j‖ ^ 2 * ∑ t : Fin T, ‖s j t‖ ^ 2)) =
      ∑ j : Fin M, ‖star hm ⬝ᵥ u j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (T : ℝ)⁻¹ (‖star hm ⬝ᵥ u j‖ ^ 2), mul_assoc, hs_pow j, mul_one]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_assoc]

/-- Common stream signal-to-interference-plus-noise ratio at user `m` in beamforming-vector
form. -/
noncomputable def commonSinrVec {nt M : ℕ} (h uc : Fin nt → ℂ)
    (u : Fin M → Fin nt → ℂ) (σSq : ℝ) : ℝ :=
  ‖star h ⬝ᵥ uc‖ ^ 2 / ((∑ j : Fin M, ‖star h ⬝ᵥ u j‖ ^ 2) + σSq)

theorem commonSinrVec_def {nt M : ℕ} (h uc : Fin nt → ℂ)
    (u : Fin M → Fin nt → ℂ) (σSq : ℝ) :
    commonSinrVec h uc u σSq =
      ‖star h ⬝ᵥ uc‖ ^ 2 / ((∑ j : Fin M, ‖star h ⬝ᵥ u j‖ ^ 2) + σSq) := by rfl

/-- Private stream signal-to-interference-plus-noise ratio at user `m` in beamforming-vector
form. -/
noncomputable def privateSinrVec {nt M : ℕ} (h : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (σSq : ℝ) (m : Fin M) : ℝ :=
  ‖star h ⬝ᵥ u m‖ ^ 2 /
    ((∑ j ∈ Finset.univ.erase m, ‖star h ⬝ᵥ u j‖ ^ 2) + σSq)

theorem privateSinrVec_def {nt M : ℕ} (h : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (σSq : ℝ) (m : Fin M) :
    privateSinrVec h u σSq m =
      ‖star h ⬝ᵥ u m‖ ^ 2 /
        ((∑ j ∈ Finset.univ.erase m, ‖star h ⬝ᵥ u j‖ ^ 2) + σSq) := by rfl

/-- Common stream SINR in lifted Hermitian-matrix form. -/
noncomputable def commonSinrMat {nt M : ℕ} (H Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) : ℝ :=
  (H * Uc).trace.re / ((∑ j : Fin M, (H * U j).trace.re) + σSq)

theorem commonSinrMat_def {nt M : ℕ} (H Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) :
    commonSinrMat H Uc U σSq =
      (H * Uc).trace.re / ((∑ j : Fin M, (H * U j).trace.re) + σSq) := by rfl

/-- Private stream SINR in lifted Hermitian-matrix form. -/
noncomputable def privateSinrMat {nt M : ℕ} (H : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) : ℝ :=
  (H * U m).trace.re /
    ((∑ j ∈ Finset.univ.erase m, (H * U j).trace.re) + σSq)

theorem privateSinrMat_def {nt M : ℕ} (H : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) :
    privateSinrMat H U σSq m =
      (H * U m).trace.re /
        ((∑ j ∈ Finset.univ.erase m, (H * U j).trace.re) + σSq) := by rfl

/-- Matrix-lifted common SINR coincides with vector common SINR on rank-one outer products. -/
@[simp]
theorem commonSinrMat_rankOne {nt M : ℕ} (h uc : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (σSq : ℝ) :
    commonSinrMat (rankOneHermitian h) (rankOneHermitian uc)
      (fun j ↦ rankOneHermitian (u j)) σSq = commonSinrVec h uc u σSq := by
  simp only [commonSinrMat_def, commonSinrVec_def, re_trace_rankOneHermitian_mul]

/-- Matrix-lifted private SINR coincides with vector private SINR on rank-one outer products. -/
@[simp]
theorem privateSinrMat_rankOne {nt M : ℕ} (h : Fin nt → ℂ) (u : Fin M → Fin nt → ℂ)
    (σSq : ℝ) (m : Fin M) :
    privateSinrMat (rankOneHermitian h) (fun j ↦ rankOneHermitian (u j)) σSq m =
      privateSinrVec h u σSq m := by
  simp only [privateSinrMat_def, privateSinrVec_def, re_trace_rankOneHermitian_mul]

/-- Achievable common stream rate `log₂(1 + γ_c)` in lifted Hermitian-matrix form. -/
noncomputable def commonRateMat {nt M : ℕ} (H Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + commonSinrMat H Uc U σSq)

theorem commonRateMat_def {nt M : ℕ} (H Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) :
    commonRateMat H Uc U σSq = Real.logb 2 (1 + commonSinrMat H Uc U σSq) := by rfl

/-- Achievable private stream rate `log₂(1 + γ_m)` in lifted Hermitian-matrix form. -/
noncomputable def privateRateMat {nt M : ℕ} (H : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) : ℝ :=
  Real.logb 2 (1 + privateSinrMat H U σSq m)

theorem privateRateMat_def {nt M : ℕ} (H : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) :
    privateRateMat H U σSq m = Real.logb 2 (1 + privateSinrMat H U σSq m) := by rfl

/-- Allocated RSMA sum rate `∑ m, (r_{c,m} + R_m)` across `M` communication users. -/
noncomputable def sumRateMat {nt M : ℕ} (H : Fin M → Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (rc : Fin M → ℝ) (σSq : ℝ) : ℝ :=
  ∑ m : Fin M, (rc m + privateRateMat (H m) U σSq m)

theorem sumRateMat_def {nt M : ℕ} (H : Fin M → Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (rc : Fin M → ℝ) (σSq : ℝ) :
    sumRateMat H U rc σSq = ∑ m : Fin M, (rc m + privateRateMat (H m) U σSq m) := by rfl

/-- Exact RSMA sum-rate decomposition: whenever the allocated common-rate portions sum to `Rc`,
`Rc + ∑ m, R_m = ∑ m, (r_{c,m} + R_m)`. -/
theorem sumRateMat_eq_common_add_private {nt M : ℕ}
    (H : Fin M → Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (rc : Fin M → ℝ) (σSq Rc : ℝ)
    (hrc : ∑ m : Fin M, rc m = Rc) :
    Rc + (∑ m : Fin M, privateRateMat (H m) U σSq m) = sumRateMat H U rc σSq := by
  rw [sumRateMat_def, Finset.sum_add_distrib, hrc]

/-- Under common-rate decodability `∑ m, r_{c,m} ≤ R_c`, the allocated RSMA sum rate is bounded
above by `R_c + ∑ m, R_m`. -/
theorem sumRateMat_le_common_add_private {nt M : ℕ}
    (H : Fin M → Matrix (Fin nt) (Fin nt) ℂ)
    (H₀ Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (rc : Fin M → ℝ) (σSq : ℝ)
    (hrc : ∑ m : Fin M, rc m ≤ commonRateMat H₀ Uc U σSq) :
    sumRateMat H U rc σSq ≤
      commonRateMat H₀ Uc U σSq + ∑ m : Fin M, privateRateMat (H m) U σSq m := by
  rw [sumRateMat_def, Finset.sum_add_distrib]
  linarith

/-- Worst-case common stream SINR using lower-bound channel matrix `Hmin` in the signal numerator
and upper-bound channel matrix `Hmax` in the interference denominator. -/
noncomputable def robustCommonSinr {nt M : ℕ} (Hmin Hmax Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) : ℝ :=
  (Hmin * Uc).trace.re / ((∑ j : Fin M, (Hmax * U j).trace.re) + σSq)

theorem robustCommonSinr_def {nt M : ℕ} (Hmin Hmax Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) :
    robustCommonSinr Hmin Hmax Uc U σSq =
      (Hmin * Uc).trace.re / ((∑ j : Fin M, (Hmax * U j).trace.re) + σSq) := by rfl

@[simp]
theorem robustCommonSinr_same {nt M : ℕ} (H Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) :
    robustCommonSinr H H Uc U σSq = commonSinrMat H Uc U σSq := by rfl

/-- Worst-case private stream SINR using `Hmin` in the signal numerator and `Hmax` in the
interference denominator. -/
noncomputable def robustPrivateSinr {nt M : ℕ} (Hmin Hmax : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) : ℝ :=
  (Hmin * U m).trace.re /
    ((∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re) + σSq)

theorem robustPrivateSinr_def {nt M : ℕ} (Hmin Hmax : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) :
    robustPrivateSinr Hmin Hmax U σSq m =
      (Hmin * U m).trace.re /
        ((∑ j ∈ Finset.univ.erase m, (Hmax * U j).trace.re) + σSq) := by rfl

@[simp]
theorem robustPrivateSinr_same {nt M : ℕ} (H : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) :
    robustPrivateSinr H H U σSq m = privateSinrMat H U σSq m := by rfl

/-- Worst-case achievable common stream rate `log₂(1 + robustCommonSinr Hmin Hmax Uc U σSq)`. -/
noncomputable def robustCommonRate {nt M : ℕ} (Hmin Hmax Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + robustCommonSinr Hmin Hmax Uc U σSq)

theorem robustCommonRate_def {nt M : ℕ} (Hmin Hmax Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) :
    robustCommonRate Hmin Hmax Uc U σSq =
      Real.logb 2 (1 + robustCommonSinr Hmin Hmax Uc U σSq) := by rfl

@[simp]
theorem robustCommonRate_same {nt M : ℕ} (H Uc : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) :
    robustCommonRate H H Uc U σSq = commonRateMat H Uc U σSq := by rfl

/-- Worst-case achievable private stream rate `log₂(1 + robustPrivateSinr Hmin Hmax U σSq m)`. -/
noncomputable def robustPrivateRate {nt M : ℕ} (Hmin Hmax : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) : ℝ :=
  Real.logb 2 (1 + robustPrivateSinr Hmin Hmax U σSq m)

theorem robustPrivateRate_def {nt M : ℕ} (Hmin Hmax : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) :
    robustPrivateRate Hmin Hmax U σSq m =
      Real.logb 2 (1 + robustPrivateSinr Hmin Hmax U σSq m) := by rfl

@[simp]
theorem robustPrivateRate_same {nt M : ℕ} (H : Matrix (Fin nt) (Fin nt) ℂ)
    (U : Fin M → Matrix (Fin nt) (Fin nt) ℂ) (σSq : ℝ) (m : Fin M) :
    robustPrivateRate H H U σSq m = privateRateMat H U σSq m := by rfl

/-! ### Bounded Imperfect CSI Perturbation Model and Rician Channel Combination -/

/-- Channel error perturbation matrix `Θ_h = h_es h_erᴴ + h_er h_esᴴ + h_er h_erᴴ`. -/
def csiErrorMatrix {nt : ℕ} (hes her : Fin nt → ℂ) : Matrix (Fin nt) (Fin nt) ℂ :=
  Matrix.vecMulVec hes (star her) + Matrix.vecMulVec her (star hes) +
    Matrix.vecMulVec her (star her)

theorem csiErrorMatrix_def {nt : ℕ} (hes her : Fin nt → ℂ) :
    csiErrorMatrix hes her =
      Matrix.vecMulVec hes (star her) + Matrix.vecMulVec her (star hes) +
        Matrix.vecMulVec her (star her) := by rfl

/-- Spectral-norm error radius `e_{h,max} = e_h^2 + 2 e_h ‖h_es‖_2` induced by bounded channel
estimation error `‖h_er‖_2 ≤ e_h`. -/
noncomputable def csiMaxError {nt : ℕ} (hes : Fin nt → ℂ) (eh : ℝ) : ℝ :=
  eh ^ 2 + 2 * eh * ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖

theorem csiMaxError_def {nt : ℕ} (hes : Fin nt → ℂ) (eh : ℝ) :
    csiMaxError hes eh =
      eh ^ 2 + 2 * eh * ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖ := by rfl

@[simp]
theorem csiMaxError_zero {nt : ℕ} (hes : Fin nt → ℂ) :
    csiMaxError hes 0 = 0 := by
  simp [csiMaxError_def]

/-- Nonnegativity of `csiMaxError hes eh` whenever `0 ≤ eh`. -/
theorem csiMaxError_nonneg {nt : ℕ} (hes : Fin nt → ℂ) {eh : ℝ} (heh : 0 ≤ eh) :
    0 ≤ csiMaxError hes eh := by
  rw [csiMaxError_def]
  positivity

/-- Lower-bound effective channel matrix `H_es - e_{h,max} • 1` under bounded CSI uncertainty. -/
noncomputable def channelLowerMat {nt : ℕ} (hes : Fin nt → ℂ) (eh : ℝ) :
    Matrix (Fin nt) (Fin nt) ℂ :=
  rankOneHermitian hes - csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ)

theorem channelLowerMat_def {nt : ℕ} (hes : Fin nt → ℂ) (eh : ℝ) :
    channelLowerMat hes eh =
      rankOneHermitian hes - csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ) := by rfl

@[simp]
theorem channelLowerMat_zero {nt : ℕ} (hes : Fin nt → ℂ) :
    channelLowerMat hes 0 = rankOneHermitian hes := by
  simp [channelLowerMat_def]

/-- Upper-bound effective channel matrix `H_es + e_{h,max} • 1` under bounded CSI uncertainty. -/
noncomputable def channelUpperMat {nt : ℕ} (hes : Fin nt → ℂ) (eh : ℝ) :
    Matrix (Fin nt) (Fin nt) ℂ :=
  rankOneHermitian hes + csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ)

theorem channelUpperMat_def {nt : ℕ} (hes : Fin nt → ℂ) (eh : ℝ) :
    channelUpperMat hes eh =
      rankOneHermitian hes + csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ) := by rfl

@[simp]
theorem channelUpperMat_zero {nt : ℕ} (hes : Fin nt → ℂ) :
    channelUpperMat hes 0 = rankOneHermitian hes := by
  simp [channelUpperMat_def]

/-- The upper-bound effective channel matrix `H_es + e_{h,max} • 1` is positive semidefinite for
all `0 ≤ eh` and all antenna counts `nt`. -/
theorem channelUpperMat_posSemidef {nt : ℕ} (hes : Fin nt → ℂ) {eh : ℝ} (heh : 0 ≤ eh) :
    (channelUpperMat hes eh).PosSemidef := by
  rw [channelUpperMat_def]
  exact (rankOneHermitian_posSemidef hes).add
    (Matrix.PosSemidef.one.smul (csiMaxError_nonneg hes heh))

/-- Decomposition `(h_es + h_er)(h_es + h_er)ᴴ = h_es h_esᴴ + Θ_h`. -/
theorem rankOneHermitian_add_eq {nt : ℕ} (hes her : Fin nt → ℂ) :
    rankOneHermitian (hes + her) = rankOneHermitian hes + csiErrorMatrix hes her := by
  ext i j
  simp only [rankOneHermitian_apply, Pi.add_apply, star_add, Matrix.add_apply,
    csiErrorMatrix_def, Matrix.vecMulVec_apply, Pi.star_apply]
  ring

/-- The channel error matrix `Θ_h` is Hermitian. -/
theorem csiErrorMatrix_isHermitian {nt : ℕ} (hes her : Fin nt → ℂ) :
    (csiErrorMatrix hes her).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, csiErrorMatrix_def, Matrix.add_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_add, star_mul', star_star]
  ring

private lemma l2OpNorm_vecMulVec_le {nt : ℕ} (u v : Fin nt → ℂ) :
    Matrix.l2OpNorm (Matrix.vecMulVec u (star v)) ≤
      ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm u‖ *
        ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm v‖ := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro x
  let eu : EuclideanSpace ℂ (Fin nt) := (EuclideanSpace.equiv (Fin nt) ℂ).symm u
  let ev : EuclideanSpace ℂ (Fin nt) := (EuclideanSpace.equiv (Fin nt) ℂ).symm v
  have hnorm_y :
      ‖Matrix.toEuclideanRectCLM (Matrix.vecMulVec u (star v)) x‖ =
        ‖star v ⬝ᵥ x.ofLp‖ * ‖eu‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin nt,
        ‖(Matrix.toEuclideanRectCLM (Matrix.vecMulVec u (star v)) x) i‖ ^ 2) =
        ‖star v ⬝ᵥ x.ofLp‖ ^ 2 * ∑ i : Fin nt, ‖eu i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Matrix.toEuclideanRectCLM (Matrix.vecMulVec u (star v)) x) i =
          (star v ⬝ᵥ x.ofLp) * eu i := by
        change (∑ j : Fin nt, (u i * star (v j)) * x.ofLp j) =
          (∑ j : Fin nt, star (v j) * x.ofLp j) * u i
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hi, norm_mul, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hinner : star v ⬝ᵥ x.ofLp = inner ℂ ev x := by
    simp [PiLp.inner_apply, dotProduct, mul_comm, ev]
  rw [hnorm_y, hinner]
  calc
    ‖inner ℂ ev x‖ * ‖eu‖ ≤ (‖ev‖ * ‖x‖) * ‖eu‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm ev x) (norm_nonneg eu)
    _ = ‖eu‖ * ‖ev‖ * ‖x‖ := by ring

/-- Spectral norm bound `‖Θ_h‖₂ ≤ e_h^2 + 2 e_h ‖h_es‖_2` whenever `‖h_er‖₂ ≤ e_h`. -/
theorem l2OpNorm_csiErrorMatrix_le {nt : ℕ} (hes her : Fin nt → ℂ) {eh : ℝ}
    (h_err : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh) :
    Matrix.l2OpNorm (csiErrorMatrix hes her) ≤ csiMaxError hes eh := by
  rw [csiErrorMatrix_def, csiMaxError_def]
  let A : Matrix (Fin nt) (Fin nt) ℂ := Matrix.vecMulVec hes (star her)
  let B : Matrix (Fin nt) (Fin nt) ℂ := Matrix.vecMulVec her (star hes)
  let C : Matrix (Fin nt) (Fin nt) ℂ := Matrix.vecMulVec her (star her)
  have htri1 : Matrix.l2OpNorm (A + B + C) ≤ Matrix.l2OpNorm (A + B) + Matrix.l2OpNorm C :=
    Matrix.l2OpNorm_add_le (A + B) C
  have htri2 : Matrix.l2OpNorm (A + B) ≤ Matrix.l2OpNorm A + Matrix.l2OpNorm B :=
    Matrix.l2OpNorm_add_le A B
  have h1 := l2OpNorm_vecMulVec_le hes her
  have h2 := l2OpNorm_vecMulVec_le her hes
  have h3 := l2OpNorm_vecMulVec_le her her
  have hes_nn : 0 ≤ ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖ := norm_nonneg _
  have her_nn : 0 ≤ ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ := norm_nonneg _
  have hA : Matrix.l2OpNorm A ≤ eh * ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖ := by
    have hmul : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖ *
        ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤
        eh * ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖ := by
      rw [mul_comm eh]
      exact mul_le_mul_of_nonneg_left h_err hes_nn
    exact h1.trans hmul
  have hB : Matrix.l2OpNorm B ≤ eh * ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖ :=
    h2.trans (mul_le_mul_of_nonneg_right h_err hes_nn)
  have hC : Matrix.l2OpNorm C ≤ eh ^ 2 := by
    have hmul : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ *
        ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh ^ 2 := by
      rw [sq]
      exact mul_le_mul h_err h_err her_nn (her_nn.trans h_err)
    exact h3.trans hmul
  change Matrix.l2OpNorm (A + B + C) ≤
    eh ^ 2 + 2 * eh * ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm hes‖
  linarith

/-- Spectral-norm trace inequality `Re Tr(Θ U) ≤ e_max Re Tr(U)` for `‖Θ‖₂ ≤ e_max`
and positive semidefinite `U`. -/
theorem re_trace_hermitian_mul_posSemidef_le {nt : ℕ} {Θ U : Matrix (Fin nt) (Fin nt) ℂ}
    (hU : U.PosSemidef) {eMax : ℝ} (hNorm : Matrix.l2OpNorm Θ ≤ eMax) :
    (Θ * U).trace.re ≤ eMax * U.trace.re := by
  let hHU : U.IsHermitian := hU.1
  let W : Matrix (Fin nt) (Fin nt) ℂ := (hHU.eigenvectorUnitary : Matrix (Fin nt) (Fin nt) ℂ)
  have hW_unit : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem hHU.eigenvectorUnitary.2
  have hW_norm : Matrix.l2OpNorm W ≤ 1 := Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self hW_unit
  have hWstar_norm : Matrix.l2OpNorm (star W) ≤ 1 := by
    change Matrix.l2OpNorm Wᴴ ≤ 1
    rw [Matrix.l2OpNorm_conjTranspose]
    exact hW_norm
  have hΘ'_norm : Matrix.l2OpNorm (star W * Θ * W) ≤ eMax := by
    have hm1 : Matrix.l2OpNorm (star W * Θ * W) ≤
        Matrix.l2OpNorm (star W * Θ) * Matrix.l2OpNorm W := Matrix.l2OpNorm_mul_le _ _
    have hm2 : Matrix.l2OpNorm (star W * Θ) ≤ Matrix.l2OpNorm (star W) * Matrix.l2OpNorm Θ :=
      Matrix.l2OpNorm_mul_le _ _
    have hm3 : Matrix.l2OpNorm (star W) * Matrix.l2OpNorm Θ ≤ 1 * eMax :=
      mul_le_mul hWstar_norm hNorm (Matrix.l2OpNorm_nonneg _) zero_le_one
    have hm4 : (Matrix.l2OpNorm (star W) * Matrix.l2OpNorm Θ) * Matrix.l2OpNorm W ≤
        (1 * eMax) * 1 :=
      mul_le_mul hm3 hW_norm (Matrix.l2OpNorm_nonneg _)
        (mul_nonneg zero_le_one ((Matrix.l2OpNorm_nonneg Θ).trans hNorm))
    calc
      Matrix.l2OpNorm (star W * Θ * W)
        ≤ Matrix.l2OpNorm (star W * Θ) * Matrix.l2OpNorm W := hm1
      _ ≤ (Matrix.l2OpNorm (star W) * Matrix.l2OpNorm Θ) * Matrix.l2OpNorm W :=
        mul_le_mul_of_nonneg_right hm2 (Matrix.l2OpNorm_nonneg W)
      _ ≤ (1 * eMax) * 1 := hm4
      _ = eMax := by ring
  have hspec := hHU.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hU_tr : U.trace.re = ∑ i : Fin nt, hHU.eigenvalues i := by
    have htr := hHU.trace_eq_sum_eigenvalues
    rw [htr, Complex.re_sum]
    simp
  rw [hU_tr]
  conv_lhs => rw [hspec]
  have hcyc : (Θ * (W * Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ) *
      star W)).trace =
      ((star W * Θ * W) *
        Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ)).trace := by
    have hassoc : Θ * (W * Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ) *
        star W) =
        (Θ * W * Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ)) * star W := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hdiag : (((star W * Θ * W) *
      Matrix.diagonal (RCLike.ofReal ∘ hHU.eigenvalues : Fin nt → ℂ)).trace).re =
      ∑ i : Fin nt, ((star W * Θ * W) i i).re * hHU.eigenvalues i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  rw [hdiag, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry : ((star W * Θ * W) i i).re ≤ eMax :=
    (Complex.re_le_norm _).trans ((Matrix.norm_entry_le_l2OpNorm _ i i).trans hΘ'_norm)
  exact mul_le_mul_of_nonneg_right hentry (hU.eigenvalues_nonneg i)

/-- Two-sided trace bounds `Re Tr(channelLowerMat U) ≤ Re Tr(H U) ≤ Re Tr(channelUpperMat U)` for
all channel realizations `h = h_es + h_er` with `‖h_er‖₂ ≤ e_h` and `U ⪰ 0`. -/
theorem re_trace_csi_bounds {nt : ℕ} (hes her : Fin nt → ℂ) {eh : ℝ}
    (h_err : ‖(EuclideanSpace.equiv (Fin nt) ℂ).symm her‖ ≤ eh)
    {U : Matrix (Fin nt) (Fin nt) ℂ} (hU : U.PosSemidef) :
    (channelLowerMat hes eh * U).trace.re ≤
      (rankOneHermitian (hes + her) * U).trace.re ∧
    (rankOneHermitian (hes + her) * U).trace.re ≤
      (channelUpperMat hes eh * U).trace.re := by
  have hnorm : Matrix.l2OpNorm (csiErrorMatrix hes her) ≤ csiMaxError hes eh :=
    l2OpNorm_csiErrorMatrix_le hes her h_err
  have hupper : (csiErrorMatrix hes her * U).trace.re ≤ csiMaxError hes eh * U.trace.re :=
    re_trace_hermitian_mul_posSemidef_le hU hnorm
  have hlower : -(csiMaxError hes eh * U.trace.re) ≤ (csiErrorMatrix hes her * U).trace.re := by
    have hneg : ((-csiErrorMatrix hes her) * U).trace.re ≤ csiMaxError hes eh * U.trace.re :=
      re_trace_hermitian_mul_posSemidef_le hU (by simpa [Matrix.l2OpNorm_neg] using hnorm)
    have hneg_eq : ((-csiErrorMatrix hes her) * U).trace.re =
        -(csiErrorMatrix hes her * U).trace.re := by
      simp [Matrix.trace_neg]
    linarith
  have hid : ((csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ)) * U).trace.re =
      csiMaxError hes eh * U.trace.re := by
    simp [Matrix.trace_smul]
  rw [channelLowerMat_def, channelUpperMat_def, rankOneHermitian_add_eq]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
    Complex.sub_re, Complex.add_re, hid]
  exact ⟨by linarith, by linarith⟩

/-- Over the full Hermitian spectral-norm perturbation ball `‖Θ‖₂ ≤ csiMaxError hes eh` (for
`0 ≤ eh`), `channelLowerMat hes eh` and `channelUpperMat hes eh` attain the exact minimum and
maximum of `Re Tr((H_es + Θ) U)` at `Θ = ∓ csiMaxError hes eh • 1`. -/
theorem re_trace_spectral_ball_tight {nt : ℕ} (hes : Fin nt → ℂ) {eh : ℝ} (heh : 0 ≤ eh)
    (U : Matrix (Fin nt) (Fin nt) ℂ) :
    (∃ Θ : Matrix (Fin nt) (Fin nt) ℂ,
      Θ.IsHermitian ∧ Matrix.l2OpNorm Θ ≤ csiMaxError hes eh ∧
        ((rankOneHermitian hes + Θ) * U).trace.re = (channelLowerMat hes eh * U).trace.re) ∧
    (∃ Θ : Matrix (Fin nt) (Fin nt) ℂ,
      Θ.IsHermitian ∧ Matrix.l2OpNorm Θ ≤ csiMaxError hes eh ∧
        ((rankOneHermitian hes + Θ) * U).trace.re = (channelUpperMat hes eh * U).trace.re) := by
  have hemax : 0 ≤ csiMaxError hes eh := csiMaxError_nonneg hes heh
  have hone_norm : Matrix.l2OpNorm (1 : Matrix (Fin nt) (Fin nt) ℂ) ≤ 1 :=
    Matrix.l2OpNorm_le_one_of_conjTranspose_mul_self (by simp)
  have hsmul_norm :
      Matrix.l2OpNorm (csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ)) ≤
        csiMaxError hes eh := by
    rw [show (csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ)) =
      ((csiMaxError hes eh : ℝ) : ℂ) • (1 : Matrix (Fin nt) (Fin nt) ℂ) by ext; simp,
      Matrix.l2OpNorm_smul, Complex.norm_real, Real.norm_of_nonneg hemax]
    exact mul_le_of_le_one_right hemax hone_norm
  have hsmul_herm : (csiMaxError hes eh • (1 : Matrix (Fin nt) (Fin nt) ℂ)).IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  refine ⟨⟨-(csiMaxError hes eh • 1), hsmul_herm.neg, ?_, ?_⟩,
    ⟨csiMaxError hes eh • 1, hsmul_herm, hsmul_norm, ?_⟩⟩
  · simpa [Matrix.l2OpNorm_neg] using hsmul_norm
  · simp [channelLowerMat_def, sub_eq_add_neg]
  · simp [channelUpperMat_def]

/-- Rician channel decomposition `√ω • hLos + √(1 - ω) • hNlos` combining line-of-sight and
non-line-of-sight channel components with Rician weighting factor `ω ∈ [0, 1]`. -/
noncomputable def ricianChannel {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (ω : ℝ) (hLos hNlos : α) : α :=
  Real.sqrt ω • hLos + Real.sqrt (1 - ω) • hNlos

theorem ricianChannel_def {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (ω : ℝ) (hLos hNlos : α) :
    ricianChannel ω hLos hNlos = Real.sqrt ω • hLos + Real.sqrt (1 - ω) • hNlos := by rfl

@[simp]
theorem ricianChannel_zero {α : Type*} [AddCommMonoid α] [Module ℝ α] (hLos hNlos : α) :
    ricianChannel 0 hLos hNlos = hNlos := by
  simp [ricianChannel_def]

@[simp]
theorem ricianChannel_one {α : Type*} [AddCommMonoid α] [Module ℝ α] (hLos hNlos : α) :
    ricianChannel 1 hLos hNlos = hLos := by
  simp [ricianChannel_def]

/-- Unit-energy normalization `(√ω)^2 + (√(1 - ω))^2 = 1` of the Rician channel weights for
`ω ∈ [0, 1]`. -/
theorem ricianChannel_weights_sq_sum {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    Real.sqrt ω ^ 2 + Real.sqrt (1 - ω) ^ 2 = 1 := by
  rw [Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.mpr h1)]
  ring

end Papers.arxiv_2504_03361
