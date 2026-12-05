module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.RefutedAsymptotics
public import Mathlib.Data.Set.Card

import Papers.arxiv_2508_11619.PCAConsistency
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Refutations of Literal `Lemma A.1`, `Proposition 1`, `Theorem 4.1 (4.6)`, and `Lemma B.6`

This module proves standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`)
refutations of the four remaining literal claims in Jialing Han and Yu-Ning Li, *Approximate Factor
Model with S-vine Copula Structure* (`arXiv:2508.11619v1`):

1. `lemmaA1_literal_refuted` (`MainScript-July.tex` L1173–1186): literal `Lemma A.1` omits the
   zero-mean condition $\mathbb{E}[F_t] = 0$; on `k1AffineModel 10`, $\widetilde{v}_1 \ge 64$ a.s.
   while $v_{1,0} = 1/9$, refuting $|\widetilde{v}_1 - v_{1,0}| = O_P(T^{1/\delta_\varepsilon}
   N^{-1/2} + T^{-1/2})$.
2. `prop1_eq4_3_eq4_4_literal_refuted` and `prop1_eq4_3_eq4_4_nonzero_mean_refuted`
   (`MainScript-July.tex` L524–542): literal `Proposition 1` eqs. `(4.3)`–`(4.4)` fail even on the
   zero-mean factor model `k1AffineModel 0` ($\mathbb{E}[F_t] = 0$) because PCA sign normalization
   (`IsFirstNonzeroPos`) breaks sign symmetry of $R_0 F_t$.
3. `thm4_1_eq4_6_literal_refuted` (`MainScript-July.tex` L561–564): on `k1AffineModel 10`,
   $\sup_{\theta_H, x} |\widehat{G}_j(x; \theta_H) - G_j(x; \theta_H)| \ge 3/4$ deterministically
   for every PCA factor matrix $\widehat{F}$, refuting `(4.6)`.
4. `lemmaB6_part_i_eq2_literal_refuted` and `lemmaB6_part_i_eq2_outside_supp`
   (`MainScript-July.tex` L1644–1646): on `k1AffineModel 10`, $g_j(H_j^\top R_0 F_t) > 0$ a.s. for
   all $t$, whereas deterministically $\ge 3/4$ (and a.s. $100\%$) of sample points
   $H_j^\top \widehat{F}_t$ fall outside $\mathrm{supp}(g_j) = [27, 33]$ with
   $g_j(H_j^\top \widehat{F}_t) = 0$ (making $\log g_j(H_j^\top \widehat{F}_t)$ undefined at $0$),
   and the empirical log-density difference fails $o_P(1)$ by at least $\log 2$ a.s.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal Matrix.Norms.Frobenius
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Shared `K = 1` Spectral, Eigenvector, and Asymptotic Helpers -/

private lemma k1_TSeq_ge_32 (m : ℕ) : 32 ≤ TSeq m := by
  rw [TSeq_def]; exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ m + 2) 5)

private lemma k1_NSeq_ge_1 (m : ℕ) : 1 ≤ NSeq m := by
  rw [NSeq_def]; exact one_le_pow₀ (by omega : 1 ≤ m + 2)

private lemma tendsto_TSeq_nat : Tendsto TSeq atTop atTop :=
  tendsto_natCast_atTop_iff.mp tendsto_TSeq_real

private lemma tendsto_NSeq_real : Tendsto (fun m : ℕ ↦ (NSeq m : ℝ)) atTop atTop := by
  refine Tendsto.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
    ((tendsto_pow_atTop (by omega : 15 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  simp only [Function.comp_apply, NSeq_def]; push_cast; rfl

private lemma tendsto_NSeq_nat : Tendsto NSeq atTop atTop :=
  tendsto_natCast_atTop_iff.mp tendsto_NSeq_real

private lemma k1_exists_pca_seq (c : ℝ) :
    ∃ Fhat : ∀ m : ℕ, k1Omega → Matrix (Fin (TSeq m)) (Fin 1) ℝ,
      ∀ m ω, IsPCAFactors ((k1AffineModel c).obs (NSeq m) (TSeq m) ω)
        (le_trans (by norm_num) (k1_TSeq_ge_32 m)) (Fhat m ω) := by
  have hex : ∀ m ω, ∃ Fh : Matrix (Fin (TSeq m)) (Fin 1) ℝ,
      IsPCAFactors ((k1AffineModel c).obs (NSeq m) (TSeq m) ω)
        (le_trans (by norm_num) (k1_TSeq_ge_32 m)) Fh :=
    fun m ω ↦ exists_isPCAFactors_k1 (le_trans (by norm_num) (k1_TSeq_ge_32 m)) _
  exact ⟨fun m ω ↦ Classical.choose (hex m ω), fun m ω ↦ Classical.choose_spec (hex m ω)⟩

private lemma pca_col_sq_sum_eq {T N : ℕ} {X : Matrix (Fin T) (Fin N) ℝ} {hKT : 1 ≤ T}
    {Fhat : Matrix (Fin T) (Fin 1) ℝ} (hF : IsPCAFactors X hKT Fhat) :
    ∑ t : Fin T, (Fhat t 0) ^ 2 = T := by
  rw [isPCAFactors_def, isRawPCAFactors_def] at hF
  simpa [Matrix.mul_apply, sq] using congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hF.1.2

private lemma sum_sq_filter_card_le {T : ℕ} {f : Fin T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsq : ∑ t : Fin T, (f t) ^ 2 = T) {p : Fin T → Prop} [DecidablePred p]
    (hp : ∀ t, p t → c ≤ f t) : c ^ 2 * ((Finset.univ.filter p).card : ℝ) ≤ T := by
  calc c ^ 2 * ((Finset.univ.filter p).card : ℝ)
      = ∑ _t ∈ Finset.univ.filter p, c ^ 2 := by simp; ring
    _ ≤ ∑ t ∈ Finset.univ.filter p, (f t) ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ pow_le_pow_left₀ hc (hp t (Finset.mem_filter.mp ht).2) 2
    _ ≤ ∑ t : Fin T, (f t) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ = T := hsq

private lemma probReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) : μ.real {ω | P ω} = 1 := by
  have h1 : (1 : ENNReal) ≤ μ {ω | P ω} := calc
    (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ = μ ({ω | P ω} ∪ {ω | P ω}ᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ {ω | P ω} + μ {ω | P ω}ᶜ := measure_union_le _ _
    _ = μ {ω | P ω} := by rw [show {ω | P ω}ᶜ = {ω | ¬ P ω} from rfl, ae_iff.mp h, add_zero]
  rw [measureReal_def, le_antisymm prob_le_one h1, ENNReal.toReal_one]

private lemma k1_not_isBigOProb_of_const_ae {X : ℕ → k1Omega → ℝ} {r : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hr : Tendsto r atTop (𝓝 0))
    (hX : ∀ m : ℕ, ∀ᵐ ω ∂k1Mu, c ≤ |X m ω|) : ¬ IsBigOProb k1Mu atTop X r := by
  have := isProbabilityMeasure_k1Mu
  intro hbig
  obtain ⟨C, _, hEv⟩ := (isBigOProb_iff _ _ _ _).mp hbig (1 / 2) (by norm_num)
  have hEv' : ∀ᶠ m : ℕ in atTop, C * |r m| < c :=
    (hr.abs.const_mul C).eventually (Iio_mem_nhds (by simpa using hc))
  obtain ⟨m, hm1, hm2⟩ := (hEv.and hEv').exists
  have h1 : k1Mu.real {ω | C * |r m| < |X m ω|} = 1 :=
    probReal_eq_one_of_ae ((hX m).mono fun ω hω ↦ hm2.trans_le hω)
  linarith

private lemma sampleGramEig_zero_ge_of_entry_ge {T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N)
    (X : Matrix (Fin T) (Fin N) ℝ) {c : ℝ} (hc : 0 ≤ c) (hX : ∀ t i, c ≤ X t i) :
    c ^ 2 ≤ sampleGramEig X ⟨0, hT⟩ := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let B : Matrix (Fin T) (Fin T) ℝ := pcaSampleGram X
  have hB_psd : B.PosSemidef := by
    simpa [B, pcaSampleGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_self_mul_conjTranspose X).smul (by positivity : 0 ≤ ((T : ℝ) * N)⁻¹)
  have hnorm : Matrix.spectralNorm B = sampleGramEig X ⟨0, hT⟩ := by
    rw [Matrix.spectralNorm_eq_l2OpNorm, sampleGramEig_def]
    exact hB_psd.l2_opNorm_eq_eigenvalues₀_zero.trans (by congr 1)
  let u : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun _ : Fin T ↦ (1 : ℝ))
  have hu_sq : ‖u‖ ^ 2 = (T : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
  have hinner_ub : inner ℝ u ((Matrix.toEuclideanLin B) u) ≤
      sampleGramEig X ⟨0, hT⟩ * (T : ℝ) := by
    calc inner ℝ u ((Matrix.toEuclideanLin B) u)
        ≤ ‖u‖ * ‖(Matrix.toEuclideanLin B) u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (Matrix.spectralNorm B * ‖u‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm B u) (norm_nonneg _)
      _ = sampleGramEig X ⟨0, hT⟩ * (T : ℝ) := by rw [hnorm, ← hu_sq]; ring
  have hinner_eq : inner ℝ u ((Matrix.toEuclideanLin B) u) =
      ((T : ℝ) * N)⁻¹ * ∑ i : Fin N, (∑ t : Fin T, X t i) ^ 2 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ t : Fin T, inner ℝ (u.ofLp t) (((Matrix.toEuclideanLin B) u).ofLp t) =
        ∑ s : Fin T, ((T : ℝ) * N)⁻¹ * ∑ i : Fin N, X t i * X s i := fun t ↦ by
      simp [u, Matrix.mulVec, dotProduct, B, pcaSampleGram_def, Matrix.mul_apply, Finset.mul_sum]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    calc (∑ t : Fin T, ∑ s : Fin T, ∑ i : Fin N, X t i * X s i)
        = ∑ t : Fin T, ∑ i : Fin N, ∑ s : Fin T, X t i * X s i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ t : Fin T, ∑ s : Fin T, X t i * X s i := Finset.sum_comm
      _ = ∑ i : Fin N, (∑ t : Fin T, X t i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_lb : (N : ℝ) * (c * (T : ℝ)) ^ 2 ≤ ∑ i : Fin N, (∑ t : Fin T, X t i) ^ 2 := by
    have hi (i : Fin N) : (c * (T : ℝ)) ^ 2 ≤ (∑ t : Fin T, X t i) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc hTpos.le)
        ((by simp; ring : c * (T : ℝ) = ∑ _t : Fin T, c).symm ▸
          Finset.sum_le_sum fun t _ ↦ hX t i) 2
    exact (by simp : (N : ℝ) * (c * (T : ℝ)) ^ 2 = ∑ _i : Fin N, (c * (T : ℝ)) ^ 2).symm ▸
      Finset.sum_le_sum fun i _ ↦ hi i
  have hmul_lb : c ^ 2 * (T : ℝ) ≤ sampleGramEig X ⟨0, hT⟩ * (T : ℝ) := by
    calc c ^ 2 * (T : ℝ) = ((T : ℝ) * N)⁻¹ * ((N : ℝ) * (c * (T : ℝ)) ^ 2) := by field_simp
      _ ≤ ((T : ℝ) * N)⁻¹ * ∑ i : Fin N, (∑ t : Fin T, X t i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_lb (by positivity)
      _ = inner ℝ u ((Matrix.toEuclideanLin B) u) := hinner_eq.symm
      _ ≤ sampleGramEig X ⟨0, hT⟩ * (T : ℝ) := hinner_ub
  exact le_of_mul_le_mul_right hmul_lb hTpos

private lemma k1Affine10_ae_entry_bounds (m : ℕ) :
    ∀ᵐ ω ∂k1Mu, ∀ (t : Fin (TSeq m)) (i : Fin (NSeq m)),
      (8 : ℝ) ≤ (k1AffineModel 10).obs (NSeq m) (TSeq m) ω t i ∧
        (k1AffineModel 10).obs (NSeq m) (TSeq m) ω t i ≤ 12 := by
  filter_upwards [ae_all_iff.mpr fun t : Fin (TSeq m) ↦
    k1Affine_coord_ae_abs_le_one ((t.1 : ℤ) + 1)] with ω hω t i
  have h1 := abs_le.mp (hω t)
  simp only [ApproxFactorProcess.obs_apply, Fin.sum_univ_one, k1AffineModel_loadings, one_mul,
    k1AffineModel_F_apply, k1AffineModel_eps]
  cases ((ω ((t.1 : ℤ) + 1)).2 i.1) <;> simp [boolRad_apply] <;> constructor <;> linarith

private lemma k1Affine10_pca_entry_abs_le {T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N)
    {X : Matrix (Fin T) (Fin N) ℝ} (hX_lb : ∀ t i, (8 : ℝ) ≤ X t i)
    (hX_ub : ∀ t i, X t i ≤ 12) {Fhat : Matrix (Fin T) (Fin 1) ℝ}
    (hFhat : IsPCAFactors X hT Fhat) (t : Fin T) : |Fhat t 0| ≤ 9 / 4 := by
  have hv0 : (64 : ℝ) ≤ sampleGramEig X ⟨0, hT⟩ := by
    simpa [show (8 : ℝ) ^ 2 = 64 by norm_num] using
      sampleGramEig_zero_ge_of_entry_ge hT hN X (by norm_num) hX_lb
  rw [isPCAFactors_def, isRawPCAFactors_def] at hFhat
  have hcol := congrArg (fun M : Matrix (Fin T) (Fin 1) ℝ ↦ M t 0) hFhat.1.1
  simp only [Matrix.mul_apply, Fin.sum_univ_one, pcaEigMat_def, Matrix.diagonal_apply_eq] at hcol
  change (∑ s : Fin T, pcaSampleGram X t s * Fhat s 0) = Fhat t 0 * sampleGramEig X ⟨0, hT⟩ at hcol
  have hsq : ∑ s : Fin T, (Fhat s 0) ^ 2 = T := by
    simpa [Matrix.mul_apply, sq] using
      congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hFhat.1.2
  have hG_ub : ∀ s : Fin T, (pcaSampleGram X t s) ^ 2 ≤ (144 / (T : ℝ)) ^ 2 := fun s ↦ by
    have h0 : 0 ≤ pcaSampleGram X t s := by
      rw [pcaSampleGram_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (le_trans (by norm_num) (hX_lb t i)) (le_trans (by norm_num) (hX_lb s i)))
    have h1 : pcaSampleGram X t s ≤ 144 / (T : ℝ) := by
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [pcaSampleGram_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have hsum : (∑ i : Fin N, X t i * Xᵀ i s) ≤ (N : ℝ) * 144 := by
        calc (∑ i : Fin N, X t i * Xᵀ i s)
            ≤ ∑ _i : Fin N, (144 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                have h1 : X t i ≤ 12 := hX_ub t i
                have h2 : Xᵀ i s ≤ 12 := hX_ub s i
                have h2_nn : 0 ≤ Xᵀ i s := le_trans (by norm_num) (hX_lb s i)
                nlinarith
          _ = (N : ℝ) * 144 := by simp
      calc ((T : ℝ) * N)⁻¹ * ∑ i : Fin N, X t i * Xᵀ i s
          ≤ ((T : ℝ) * N)⁻¹ * ((N : ℝ) * 144) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 144 / (T : ℝ) := by field_simp
    exact pow_le_pow_left₀ h0 h1 2
  have hsumG : ∑ s : Fin T, (pcaSampleGram X t s) ^ 2 ≤ (T : ℝ) * (144 / (T : ℝ)) ^ 2 :=
    (Finset.sum_le_sum fun s _ ↦ hG_ub s).trans_eq (by simp)
  have hcs : (sampleGramEig X ⟨0, hT⟩ * |Fhat t 0|) ^ 2 ≤ 144 ^ 2 := by
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    calc (sampleGramEig X ⟨0, hT⟩ * |Fhat t 0|) ^ 2
        = sampleGramEig X ⟨0, hT⟩ ^ 2 * |Fhat t 0| ^ 2 := by ring
      _ = (Fhat t 0 * sampleGramEig X ⟨0, hT⟩) ^ 2 := by rw [sq_abs]; ring
      _ = (∑ s : Fin T, pcaSampleGram X t s * Fhat s 0) ^ 2 := by rw [← hcol]
      _ ≤ (∑ s : Fin T, (pcaSampleGram X t s) ^ 2) * (∑ s : Fin T, (Fhat s 0) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ pcaSampleGram X t s)
            (fun s ↦ Fhat s 0)
      _ ≤ ((T : ℝ) * (144 / (T : ℝ)) ^ 2) * (T : ℝ) :=
          mul_le_mul hsumG hsq.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = 144 ^ 2 := by field_simp
  have hprod_le : sampleGramEig X ⟨0, hT⟩ * |Fhat t 0| ≤ 144 :=
    (sq_le_sq₀ (mul_nonneg (by linarith) (abs_nonneg _)) (by norm_num)).mp hcs
  have h64_le : 64 * |Fhat t 0| ≤ sampleGramEig X ⟨0, hT⟩ * |Fhat t 0| :=
    mul_le_mul_of_nonneg_right hv0 (abs_nonneg _)
  linarith

private lemma k1_rate_rpow_le (m : ℕ) {a b : ℝ} {k : ℕ} (hk : 5 * a + 15 * b ≤ -(k : ℝ)) :
    (TSeq m : ℝ) ^ a * (NSeq m : ℝ) ^ b ≤ 1 / ((m : ℝ) + 2) ^ k := by
  let u : ℝ := (m : ℝ) + 2
  have hu2 : 2 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_pos : 0 < u := by linarith
  have hT_eq : (TSeq m : ℝ) = u ^ 5 := by rw [TSeq_def]; push_cast [u]; ring
  have hN_eq : (NSeq m : ℝ) = u ^ 15 := by rw [NSeq_def]; push_cast [u]; ring
  rw [hT_eq, hN_eq, ← Real.rpow_natCast u 5, ← Real.rpow_natCast u 15,
    ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos,
    one_div, ← Real.rpow_natCast u k, ← Real.rpow_neg hu_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) hk

private lemma tendsto_rateA1 :
    Tendsto (fun m : ℕ ↦
      (TSeq m : ℝ) ^ (1 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    (fun _ ↦ by positivity) fun m ↦ ?_
  have h1 := k1_rate_rpow_le m (a := 1 / 4) (b := -(1 / 2)) (k := 1) (by norm_num)
  have h2 := k1_rate_rpow_le m (a := -(1 / 2)) (b := 0) (k := 1) (by norm_num)
  calc (TSeq m : ℝ) ^ (1 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ 1 / ((m : ℝ) + 2) ^ 1 + 1 / ((m : ℝ) + 2) ^ 1 := add_le_add h1 (by simpa using h2)
    _ = 2 / ((m : ℝ) + 2) := by ring

private lemma tendsto_rate4_3 :
    Tendsto (fun m : ℕ ↦
      (TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    (fun _ ↦ by positivity) fun m ↦ ?_
  have h1 := k1_rate_rpow_le m (a := -(1 / 2)) (b := 0) (k := 1) (by norm_num)
  have h2 := k1_rate_rpow_le m (a := 2 / 4) (b := -(1 / 2)) (k := 1) (by norm_num)
  calc (TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ 1 / ((m : ℝ) + 2) ^ 1 + 1 / ((m : ℝ) + 2) ^ 1 := add_le_add (by simpa using h1) h2
    _ = 2 / ((m : ℝ) + 2) := by ring

private lemma tendsto_rate4_4 :
    Tendsto (fun m : ℕ ↦
      Real.sqrt (Real.log (TSeq m : ℝ)) *
        ((TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 * Real.sqrt 5 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    (fun _ ↦ by positivity) fun m ↦ ?_
  let u : ℝ := (m : ℝ) + 2
  have hu2 : 2 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hu_pos : 0 < u := by linarith
  have hT_eq : (TSeq m : ℝ) = u ^ 5 := by rw [TSeq_def]; push_cast [u]; ring
  have hlogT : Real.log (TSeq m : ℝ) = 5 * Real.log u := by rw [hT_eq, Real.log_pow]; norm_num
  have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
  have hsqrt_u : Real.sqrt u ≤ u := Real.sqrt_le_iff.mpr ⟨hu_pos.le, by nlinarith⟩
  have hsqrt_le : Real.sqrt (Real.log (TSeq m : ℝ)) ≤ Real.sqrt 5 * u := by
    rw [hlogT]
    exact (Real.sqrt_le_sqrt (by linarith)).trans
      ((Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5) u).symm ▸
        mul_le_mul_of_nonneg_left hsqrt_u (Real.sqrt_nonneg 5))
  have h1 : (TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / u ^ 2 := by
    simpa [u] using k1_rate_rpow_le m (a := -(1 / 2)) (b := 0) (k := 2) (by norm_num)
  have h2 : (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / u ^ 2 :=
    k1_rate_rpow_le m (a := 2 / 4) (b := -(1 / 2)) (k := 2) (by norm_num)
  calc Real.sqrt (Real.log (TSeq m : ℝ)) *
        ((TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)))
      ≤ (Real.sqrt 5 * u) * (1 / u ^ 2 + 1 / u ^ 2) :=
        mul_le_mul hsqrt_le (add_le_add h1 h2) (by positivity) (by positivity)
    _ = 2 * Real.sqrt 5 / u := by field_simp; ring

private def G_cdf (c : ℝ) : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ :=
  fun _ _ x ↦ cdf nuBump (x / 3 - c)

private lemma k1Affine_rot_cdf_witness (c : ℝ) :
    ∀ (θH : Fin 1 → Fin (1 - 1) → ℝ) (j : Fin 1) (x : ℝ),
      G_cdf c θH j x = k1Mu.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1) k l *
            (k1AffineModel c).F 1 ω l) ≤ x} := by
  have hw := k1Affine_joint_witness c
  intro θH j x; fin_cases j; dsimp [G_cdf]
  have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
  have hcol : (fun k : Fin 1 ↦ sphericalRotMatrix 1 θH k 0) 0 = 1 := by
    rw [Subsingleton.elim θH (0 : Fin 1 → Fin (1 - 1) → ℝ), hw.2.2.2.2.2.2.2.2.2.1]; rfl
  rw [hw.2.2.2.2.2.2.2.2.2.2.1]
  have hset : {ω : k1Omega | (∑ k : Fin 1, sphericalRotMatrix 1 θH k 0 *
      ∑ l : Fin 1, (!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) k l *
        (k1AffineModel c).F 1 ω l) ≤ x} =
      (fun ω : k1Omega ↦ (ω 1).1) ⁻¹' Set.Iic (x / 3 - c) := by
    ext ω
    simp only [Fin.sum_univ_one, hcol, one_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, k1AffineModel_F_apply, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Iic]
    constructor <;> intro <;> linarith
  have hm : Measurable (fun ω : k1Omega ↦ (ω 1).1) := measurable_fst.comp (measurable_pi_apply 1)
  rw [hset, @ProbabilityTheory.cdf_eq_real nuBump isProbabilityMeasure_nuBump, measureReal_def,
    measureReal_def, ← Measure.map_apply hm measurableSet_Iic, k1_coord_map 1]

private lemma k1_TSeq_ge_1 (m : ℕ) : 1 ≤ TSeq m := le_trans (by norm_num) (k1_TSeq_ge_32 m)

private lemma k1Affine10_standing :
    ∃ (phi : (Fin 1 → Fin (1 - 1) → ℝ) × ℝ →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ),
      Nontrivial k1Omega ∧ IsProbabilityMeasure k1Mu ∧
      IsMarkovianSVineModel k1Mu 1 1 (k1AffineModel 10).F k1SVine11
        ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩ ∧
      Assumption1 k1Mu (k1AffineModel 10) 1 (Matrix.diagonal ![1 / 9]) (gAffine 10) 4 ∧
      Assumption2 atTop TSeq rhoBump bSeq ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * popGramMat 1 (Matrix.diagonal ![1 / 9]) * 1 =
        limitEigMat ![1 / 9] ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ = 1 ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1 ∧
      (∀ i : Fin 1, 0 < (![1 / 9] : Fin 1 → ℝ) i) ∧
      sphericalRotMatrix 1 (0 : Fin 1 → Fin (1 - 1) → ℝ) = 1 ∧
      (∀ θH j x, G_cdf 10 θH j x = k1Mu.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * (k1AffineModel 10).F 1 ω l) ≤ x}) ∧
      Assumption3 k1Mu (k1AffineModel 10).F (rotMatrix0 1 ![1 / 9] 1) Set.univ
        (Set.Icc (-1) 1) (0, 0) (G_cdf 10) phi psi ∧
      IsMuchLess atTop (fun m ↦ (TSeq m : ℝ) ^ (4 / (4 : ℝ) + 1)) (fun m ↦ (NSeq m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (NSeq m : ℝ)) (fun m ↦ Real.exp ((TSeq m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, k1Omega → Matrix (Fin (TSeq m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors ((k1AffineModel 10).obs (NSeq m) (TSeq m) ω)
          (k1_TSeq_ge_1 m) (Fhat m ω)) := by
  have hw := k1Affine_joint_witness 10
  exact ⟨_, _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
    k1Affine_rot_cdf_witness 10, hw.2.2.2.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2, k1_exists_pca_seq 10⟩

/-! ### 2. Refutation of Literal `Lemma A.1` (`MainScript-July.tex` L1173–1186) -/

/-- Refutes literal `Lemma A.1` (`MainScript-July.tex` L1173–1186) under all standing and local
hypotheses (`IsMarkovianSVineModel`, `Assumption1`–`Assumption3`, `IsPCAFactors`, exact marginal
CDF `G`, and $T^{4/\delta_\varepsilon+1} \ll N \ll \exp(T^{1/5})$): on `k1AffineModel 10`,
$\widetilde{v}_1 \ge 64$ almost surely while $v_{1,0} = 1/9$, so $|\widetilde{v}_1 - v_{1,0}|$
cannot be $O_P(T^{1/\delta_\varepsilon} N^{-1/2} + T^{-1/2})$. -/
theorem lemmaA1_literal_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m) (_hN_ge : ∀ m, 1 ≤ N m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      ¬ IsBigOProb μ atTop
        (fun m ω ↦ sampleGramEig (M.obs (N m) (T m) ω) ⟨0, hT_ge m⟩ - v0 0)
        (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨phi, psi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    k1Affine10_standing
  refine ⟨k1Omega, ℝ, _, k1Mu, isProbabilityMeasure_k1Mu, _, _, k1AffineModel 10, 1,
    Matrix.diagonal ![1 / 9], gAffine 10, 4, k1SVine11, _, TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1,
    Set.univ, Set.Icc (-1) 1, (0, 0), G_cdf 10, phi, psi, k1_TSeq_ge_1, k1_NSeq_ge_1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  refine k1_not_isBigOProb_of_const_ae (by norm_num : (0 : ℝ) < 63) tendsto_rateA1 fun m ↦ ?_
  filter_upwards [k1Affine10_ae_entry_bounds m] with ω hω
  have hv0 : (64 : ℝ) ≤ sampleGramEig ((k1AffineModel 10).obs (NSeq m) (TSeq m) ω)
      ⟨0, k1_TSeq_ge_1 m⟩ := by
    simpa [show (8 : ℝ) ^ 2 = 64 by norm_num] using
      sampleGramEig_zero_ge_of_entry_ge (k1_TSeq_ge_1 m) (k1_NSeq_ge_1 m)
        ((k1AffineModel 10).obs (NSeq m) (TSeq m) ω) (by norm_num) fun t i ↦ (hω t i).1
  exact (by norm_num at *; linarith : (63 : ℝ) ≤
    sampleGramEig ((k1AffineModel 10).obs (NSeq m) (TSeq m) ω) ⟨0, k1_TSeq_ge_1 m⟩ -
      (![1 / 9] : Fin 1 → ℝ) 0).trans (le_abs_self _)

/-! ### 3. Refutation of Literal `Proposition 1` `(4.3)`–`(4.4)` (`MainScript-July.tex` L524–542) -/

private def negOmega (ω : k1Omega) : k1Omega :=
  fun t ↦ (-(ω t).1, fun i ↦ !((ω t).2 i))

private lemma measurable_negOmega : Measurable negOmega :=
  measurable_pi_iff.mpr fun t ↦
    (measurable_neg.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      (measurable_pi_iff.mpr fun i ↦
        (measurable_of_finite Bool.not).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t))))

private lemma negOmega_involutive (ω : k1Omega) : negOmega (negOmega ω) = ω := by
  ext t <;> simp [negOmega]

private lemma k1Mu_map_negOmega : k1Mu.map negOmega = k1Mu := by
  have := isProbabilityMeasure_nuBump; have := isProbabilityMeasure_nuBoolSeq
  have hbool : uniformBoolMeasure.map Bool.not = uniformBoolMeasure := by
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [Measure.map_apply (measurable_of_finite Bool.not) (measurableSet_singleton b)]
    have hpre : Bool.not ⁻¹' ({b} : Set Bool) = {!b} := by
      ext x; cases x <;> cases b <;> simp
    rw [hpre, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def,
      measureReal_uniformBoolMeasure_singleton, measureReal_uniformBoolMeasure_singleton]
  let flipSeq : (ℕ → Bool) → (ℕ → Bool) := fun f i ↦ !(f i)
  have hflipSeq : Measurable flipSeq :=
    measurable_pi_iff.mpr fun i ↦ (measurable_of_finite Bool.not).comp (measurable_pi_apply i)
  have hseq : nuBoolSeq.map flipSeq = nuBoolSeq := by
    rw [nuBoolSeq_def, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_finite Bool.not)]
    simp only [hbool]
  have hprod : (nuBump.prod nuBoolSeq).map (Prod.map Neg.neg flipSeq) = nuBump.prod nuBoolSeq :=
    (Measure.map_prod_map nuBump nuBoolSeq measurable_neg hflipSeq).symm.trans
      (by rw [nuBump_map_neg, hseq])
  rw [k1Mu_def, omegaProdMeasure_def]
  have hpi := Measure.infinitePi_map_pi (fun _ : ℤ ↦ nuBump.prod nuBoolSeq)
    (fun _ ↦ measurable_neg.prodMap hflipSeq)
  rw [hprod] at hpi
  exact hpi

private lemma k1Mu_negOmega_preimage_eq (s : Set k1Omega) :
    k1Mu (negOmega ⁻¹' s) = k1Mu s := by
  let e : k1Omega ≃ᵐ k1Omega :=
    { toFun := negOmega, invFun := negOmega
      left_inv := negOmega_involutive, right_inv := negOmega_involutive
      measurable_toFun := measurable_negOmega, measurable_invFun := measurable_negOmega }
  have hmp : MeasurePreserving e k1Mu k1Mu := ⟨measurable_negOmega, k1Mu_map_negOmega⟩
  exact hmp.measure_preimage_emb e.measurableEmbedding s

private lemma pcaFactors_k1_unique_of_gram_eq {T N₁ N₂ : ℕ} (hT1 : 1 ≤ T) (hT2 : 2 ≤ T)
    {X₁ : Matrix (Fin T) (Fin N₁) ℝ} {X₂ : Matrix (Fin T) (Fin N₂) ℝ}
    (hgram : pcaSampleGram X₁ = pcaSampleGram X₂)
    (hgap : sampleGramEig X₁ ⟨1, hT2⟩ < sampleGramEig X₁ ⟨0, hT1⟩)
    {F₁ F₂ : Matrix (Fin T) (Fin 1) ℝ}
    (hF₁ : IsPCAFactors X₁ hT1 F₁) (hF₂ : IsPCAFactors X₂ hT1 F₂) :
    F₁ = F₂ := by
  have heig_eq : ∀ k : Fin T, sampleGramEig X₂ k = sampleGramEig X₁ k := fun k ↦ by
    simp only [sampleGramEig_def]; congr 1; exact hgram.symm
  have hF₂' : IsPCAFactors X₁ hT1 F₂ := by
    rw [isPCAFactors_def, isRawPCAFactors_def] at hF₂ ⊢
    have hpca : pcaEigMat X₂ 1 hT1 = pcaEigMat X₁ 1 hT1 := by
      ext i j; fin_cases i; fin_cases j; simp [pcaEigMat_def, heig_eq]
    exact ⟨⟨hgram ▸ hpca ▸ hF₂.1.1, hF₂.1.2⟩, hF₂.2⟩
  let A : Matrix (Fin T) (Fin T) ℝ := pcaSampleGram X₁
  have hA : A.IsHermitian := isHermitian_pcaSampleGram X₁
  let b := hA.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin T)))
  let e0 := finCongr (Fintype.card_fin T).symm
  let j0 : Fin T := e (e0 ⟨0, hT1⟩)
  have hj0_val : hA.eigenvalues j0 = sampleGramEig X₁ ⟨0, hT1⟩ := by
    dsimp [j0]; rw [sampleGramEig_def, hA.eigenvalues_apply_equivOfCardEq]
  have hj_ne : ∀ j : Fin T, j ≠ j0 → hA.eigenvalues j ≠ hA.eigenvalues j0 := by
    intro j hj
    let k : Fin T := e0.symm (e.symm j)
    have hek : e (e0 k) = j := by simp [k]
    have hk0 : k ≠ ⟨0, hT1⟩ := fun hk ↦ hj (by rw [← hek, hk])
    have hk1 : (⟨1, hT2⟩ : Fin T) ≤ k :=
      Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0))
    have hj_val : hA.eigenvalues j = sampleGramEig X₁ k := by
      rw [← hek, sampleGramEig_def, hA.eigenvalues_apply_equivOfCardEq]
    rw [hj_val, hj0_val]
    exact ((sampleGramEig_antitone X₁ hk1).trans_lt hgap).ne
  have hvec_rep : ∀ F : Matrix (Fin T) (Fin 1) ℝ, IsPCAFactors X₁ hT1 F →
      ∃ c : ℝ, c ^ 2 = T ∧ ∀ t : Fin T, F t 0 = c * (b j0) t := by
    intro F hF
    rw [isPCAFactors_def, isRawPCAFactors_def] at hF
    let v : EuclideanSpace ℝ (Fin T) := WithLp.toLp 2 (fun t ↦ F t 0)
    have hv_eig : ∀ t : Fin T, (A *ᵥ v.ofLp) t = hA.eigenvalues j0 * v t := fun t ↦ by
      have hcol := congrArg (fun M : Matrix (Fin T) (Fin 1) ℝ ↦ M t 0) hF.1.1
      simp only [Matrix.mul_apply, Fin.sum_univ_one, pcaEigMat_def,
        Matrix.diagonal_apply_eq] at hcol
      change (∑ s : Fin T, pcaSampleGram X₁ t s * F s 0) = F t 0 * sampleGramEig X₁ ⟨0, hT1⟩ at hcol
      rw [Matrix.mulVec, dotProduct, hj0_val]
      simpa [A, v, mul_comm] using hcol
    have hcoeff : ∀ j : Fin T, b.repr v j * hA.eigenvalues j = hA.eigenvalues j0 * b.repr v j := by
      intro j
      have hbj := congrFun (hA.mulVec_eigenvectorBasis j)
      have hinner : b.repr v j = ∑ t : Fin T, (b j) t * v t := by
        rw [b.repr_apply_apply, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
      calc b.repr v j * hA.eigenvalues j
          = ∑ t : Fin T, (hA.eigenvalues j * (b j) t) * v t := by
              rw [hinner, Finset.sum_mul]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ t : Fin T, (A *ᵥ (b j).ofLp) t * v t := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have ht := hbj t; simp only [Pi.smul_apply, smul_eq_mul] at ht; rw [ht]
        _ = ∑ t : Fin T, ∑ s : Fin T, A t s * (b j) s * v t := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        _ = ∑ s : Fin T, (b j) s * (A *ᵥ v.ofLp) s := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have hsym : A t s = A s t := congrFun (congrFun hA.eq s) t
              rw [hsym]; ring
        _ = hA.eigenvalues j0 * b.repr v j := by
              rw [hinner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hv_eig s]; ring
    have hv_eq : v = (b.repr v j0) • b j0 := by
      conv_lhs => rw [← b.sum_repr v]
      refine Finset.sum_eq_single j0 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j0) h)
      have hzero : b.repr v j * (hA.eigenvalues j - hA.eigenvalues j0) = 0 := by
        linarith [hcoeff j]
      rcases mul_eq_zero.mp hzero with hbr | hdiff
      · simp [hbr]
      · exact absurd (sub_eq_zero.mp hdiff) (hj_ne j hj)
    have hsq : ∑ t : Fin T, (F t 0) ^ 2 = T := by
      simpa [Matrix.mul_apply, sq] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hF.1.2
    have hc_sq : (b.repr v j0) ^ 2 = T := by
      have h1 : ‖v‖ ^ 2 = (T : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [v, Real.norm_eq_abs, sq_abs] using hsq
      have h2 : ‖(b.repr v j0) • b j0‖ ^ 2 = (b.repr v j0) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 j0, mul_one, sq_abs]
      rw [← hv_eq, h1] at h2; exact h2.symm
    refine ⟨b.repr v j0, hc_sq, fun t ↦ ?_⟩
    have ht := congrArg (fun w : EuclideanSpace ℝ (Fin T) ↦ w t) hv_eq
    simpa [v, smul_eq_mul] using ht
  obtain ⟨c₁, hc₁, h1⟩ := hvec_rep F₁ hF₁
  obtain ⟨c₂, hc₂, h2⟩ := hvec_rep F₂ hF₂'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc₁.trans hc₂.symm) with rfl | rfl
  · ext t k; fin_cases k; dsimp; rw [h1 t, h2 t]
  · exfalso
    have hF₁_ne : ∃ t : Fin T, F₁ t 0 ≠ 0 := by
      by_contra h0; push Not at h0
      have hzero : ∑ t : Fin T, (F₁ t 0) ^ 2 = 0 := Finset.sum_eq_zero fun t _ ↦ by simp [h0 t]
      rw [isPCAFactors_def, isRawPCAFactors_def] at hF₁
      have hsq : ∑ t : Fin T, (F₁ t 0) ^ 2 = T := by
        simpa [Matrix.mul_apply, sq] using
          congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hF₁.1.2
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1
      linarith
    let nz : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ F₁ t 0 ≠ 0
    have hnz : nz.Nonempty := by
      rcases hF₁_ne with ⟨t, ht⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    let t0 : Fin T := nz.min' hnz
    have ht0_ne : F₁ t0 0 ≠ 0 := (Finset.mem_filter.mp (nz.min'_mem hnz)).2
    have ht0_min : ∀ s : Fin T, s < t0 → F₁ s 0 = 0 := fun s hs ↦ by
      by_contra hne
      exact not_le_of_gt hs (nz.min'_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩))
    rw [isPCAFactors_def] at hF₁ hF₂'; simp_rw [isFirstNonzeroPos_def] at hF₁ hF₂'
    have hpos1 : 0 < F₁ t0 0 := hF₁.2 0 t0 ht0_min ht0_ne
    have hF₂_eq : ∀ s : Fin T, F₂ s 0 = -F₁ s 0 := fun s ↦ by rw [h2 s, h1 s]; ring
    have ht0_min2 : ∀ s : Fin T, s < t0 → F₂ s 0 = 0 := fun s hs ↦ by
      rw [hF₂_eq s, ht0_min s hs, neg_zero]
    have ht0_ne2 : F₂ t0 0 ≠ 0 := by rw [hF₂_eq t0]; exact neg_ne_zero.mpr ht0_ne
    have hpos2 : 0 < F₂ t0 0 := hF₂'.2 0 t0 ht0_min2 ht0_ne2
    rw [hF₂_eq t0] at hpos2; linarith

/-- Refutes literal `Proposition 1` eqs. `(4.3)` and `(4.4)` (`MainScript-July.tex` L524–542)
even on the **zero-mean** factor model `k1AffineModel 0` ($\mathbb{E}[F_t] = 0$): by sign symmetry
$\omega \mapsto -\omega$ of `k1Mu`, `pcaSampleGram` is even, so on the high-probability
spectral-gap event $\widetilde{v}_1 > \widetilde{v}_2$ every PCA factor matrix $\widehat{F}$
satisfying `IsFirstNonzeroPos` is invariant ($\widehat{F}(-\omega) = \widehat{F}(\omega)$), forcing
$R_{NT}(-\omega) = -R_{NT}(\omega)$ while $R_0 F_t(-\omega) = -R_0 F_t(\omega)$. -/
theorem prop1_eq4_3_eq4_4_literal_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m) (_hN_ge : ∀ m, 1 ≤ N m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      (∀ t : ℤ, ∀ k : Fin 1, ∫ ω, M.F t ω k ∂μ = 0) ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        (¬ IsBigOProb μ atTop
          (fun m ω ↦ ‖rotMatrixNT (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)
            (M.factorMat (T m) ω) M.loadings - rotMatrix0 SigmaL v0 U0‖)
          (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
            (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
        ¬ IsBigOProb μ atTop
          (fun m ω ↦ sSup {d : ℝ | ∃ t : Fin (T m),
            d = vecNorm (fun k ↦ Fhat m ω t k -
              ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l)})
          (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) *
            ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
              (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  have hw := k1Affine_joint_witness 0
  have := isProbabilityMeasure_k1Mu
  let M0 := k1AffineModel 0
  have hT_ge : ∀ m : ℕ, 1 ≤ TSeq m := fun m ↦ le_trans (by norm_num) (k1_TSeq_ge_32 m)
  have hT2_ge : ∀ m : ℕ, 2 ≤ TSeq m := fun m ↦ le_trans (by norm_num) (k1_TSeq_ge_32 m)
  have hF0_mean : ∀ t : ℤ, ∀ k : Fin 1, ∫ ω, M0.F t ω k ∂k1Mu = 0 := fun t k ↦ by
    fin_cases k
    have hm : Measurable (fun ω : k1Omega ↦ (ω t).1) := measurable_fst.comp (measurable_pi_apply t)
    simp only [M0, k1AffineModel_F_apply, add_zero]
    change ∫ ω : k1Omega, id (ω t).1 ∂k1Mu = 0
    rw [← integral_map hm.aemeasurable measurable_id.aestronglyMeasurable, k1_coord_map t]
    simpa using integral_id_nuBump
  refine ⟨k1Omega, ℝ, inferInstance, k1Mu, isProbabilityMeasure_k1Mu, inferInstance, inferInstance,
    M0, 1, Matrix.diagonal ![1 / 9], gAffine 0, 4, k1SVine11,
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩,
    TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1, Set.univ, Set.Icc (-1) 1, (0, 0),
    G_cdf 0, _, _, hT_ge, k1_NSeq_ge_1, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hF0_mean,
    hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, k1Affine_rot_cdf_witness 0,
    hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.2,
    k1_exists_pca_seq 0, ?_⟩
  intro Fhat hFhat
  have hrot : rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1 = !![(3 : ℝ)] :=
    hw.2.2.2.2.2.2.2.2.2.2.1
  have hHerm : (popGramMat (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal ![1 / 9])).IsHermitian :=
    isHermitian_popGramMat (Matrix.isHermitian_diagonal _)
  have hv0_eig : hHerm.eigenvalues₀ (finCongr (Fintype.card_fin 1).symm 0) = 1 / 9 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))
    have h1 := hHerm.eigenvalues_eq (e (finCongr (Fintype.card_fin 1).symm 0))
    rw [hHerm.eigenvalues_apply_equivOfCardEq] at h1
    have hcov : Matrix.covSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 :=
      ((Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr (Matrix.one_mul 1)).symm
    have hpop : popGramMat (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal ![1 / 9]) =
        Matrix.diagonal ![1 / 9] := by
      simp [popGramMat_def, hcov]
    have hnorm : ‖(hHerm.eigenvectorBasis (e (finCongr (Fintype.card_fin 1).symm 0)))‖ = 1 :=
      hHerm.eigenvectorBasis.orthonormal.1 _
    have hb_sq : (hHerm.eigenvectorBasis (e (finCongr (Fintype.card_fin 1).symm 0)) 0) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [h1]
    have hmul_vec : (popGramMat (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.diagonal ![1 / 9])) *ᵥ
        (hHerm.eigenvectorBasis (e (finCongr (Fintype.card_fin 1).symm 0))).ofLp =
        (Matrix.diagonal ![1 / 9] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        (hHerm.eigenvectorBasis (e (finCongr (Fintype.card_fin 1).symm 0))).ofLp := by
      congr 1
    rw [hmul_vec]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, RCLike.re_to_real]
    have hmul : ∀ a : ℝ, a * ((1 / 9 : ℝ) * a) = a ^ 2 * (1 / 9) := fun a ↦ by ring
    rw [hmul, hb_sq, one_mul]
  have hA1 := lemmaA1_repaired k1Mu atTop TSeq NSeq tendsto_TSeq_nat tendsto_NSeq_nat
    M0 1 (Matrix.diagonal ![1 / 9]) (gAffine 0) 4 (k1Affine_assumption1 0) hF0_mean hHerm
  let E : ℕ → Set k1Omega := fun m ↦
    {ω | sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) ⟨1, hT2_ge m⟩ <
      sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) ⟨0, hT_ge m⟩}
  have hEc_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, k1Mu.real (E m)ᶜ < δ := by
    intro δ hδ
    obtain ⟨C0, hC0, hEv0⟩ := (isBigOProb_iff _ _ _ _).mp (hA1.1 0) (δ / 2) (half_pos hδ)
    obtain ⟨C1, hC1, hEv1⟩ := (isBigOProb_iff _ _ _ _).mp hA1.2 (δ / 2) (half_pos hδ)
    let rA1 : ℕ → ℝ := fun m ↦
      (TSeq m : ℝ) ^ (1 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (-(1 / 2 : ℝ))
    have hR0 : ∀ᶠ m : ℕ in atTop, C0 * |rA1 m| < 1 / 36 :=
      (tendsto_rateA1.abs.const_mul C0).eventually (Iio_mem_nhds (by norm_num))
    have hR1 : ∀ᶠ m : ℕ in atTop, C1 * |rA1 m| < 1 / 36 :=
      (tendsto_rateA1.abs.const_mul C1).eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hEv0, hEv1, hR0, hR1] with m hm0 hm1 hr0 hr1
    have hsub : (E m)ᶜ ⊆
        {ω | C0 * |rA1 m| < |(if hKT : 1 ≤ TSeq m then
          sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) (Fin.castLE hKT 0) -
            hHerm.eigenvalues₀ (finCongr (Fintype.card_fin 1).symm 0) else 0)|} ∪
        {ω | C1 * |rA1 m| < |(Finset.univ : Finset (Fin (TSeq m))).fold max 0 fun t ↦
          if 1 ≤ t.1 then |sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) t| else 0|} := by
      intro ω hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
      by_cases h0 : 1 / 36 < |sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) ⟨0, hT_ge m⟩ - 1 / 9|
      · left; simp only [Set.mem_ofPred_eq, hT_ge m, ↓reduceDIte, hv0_eig]
        exact hr0.trans h0
      · right
        have h1_ge : 1 / 12 ≤ sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) ⟨1, hT2_ge m⟩ := by
          linarith [(abs_le.mp (not_lt.mp h0)).1]
        have hfold : 1 / 12 ≤ (Finset.univ : Finset (Fin (TSeq m))).fold max 0 fun t ↦
            if 1 ≤ t.1 then |sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) t| else 0 := by
          have hmem := le_fold_max_zero (Finset.univ : Finset (Fin (TSeq m)))
            (fun t ↦ if 1 ≤ t.1 then |sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) t| else 0)
            (Finset.mem_univ ⟨1, hT2_ge m⟩)
          simpa using hmem.trans' (h1_ge.trans (le_abs_self _))
        rw [Set.mem_ofPred_eq, abs_of_nonneg (fold_max_zero_nonneg _ _)]
        linarith
    exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))
  have hE_lb : ∀ m : ℕ, 1 - k1Mu.real (E m)ᶜ ≤ k1Mu.real (E m) := fun m ↦ by
    have huniv : (1 : ℝ) ≤ k1Mu.real (E m) + k1Mu.real (E m)ᶜ := by
      rw [← probReal_univ (μ := k1Mu), ← Set.union_compl_self (E m)]
      exact measureReal_union_le _ _
    linarith
  have hobs_neg : ∀ m (ω : k1Omega),
      M0.obs (NSeq m) (TSeq m) (negOmega ω) = - M0.obs (NSeq m) (TSeq m) ω := fun m ω ↦ by
    ext t i
    simp only [ApproxFactorProcess.obs_apply, Matrix.neg_apply, Fin.sum_univ_one,
      k1AffineModel_loadings, one_mul, M0, k1AffineModel_F_apply, add_zero, k1AffineModel_eps,
      negOmega]
    cases ((ω ((t.1 : ℤ) + 1)).2 i.1) <;> simp [boolRad_apply] <;> ring
  have hgram_neg : ∀ m (ω : k1Omega),
      pcaSampleGram (M0.obs (NSeq m) (TSeq m) (negOmega ω)) =
        pcaSampleGram (M0.obs (NSeq m) (TSeq m) ω) := fun m ω ↦ by
    rw [pcaSampleGram_def, pcaSampleGram_def, hobs_neg m ω, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hFhat_neg : ∀ m (ω : k1Omega), ω ∈ E m → Fhat m (negOmega ω) = Fhat m ω := by
    intro m ω hω
    have heig : ∀ k, sampleGramEig (M0.obs (NSeq m) (TSeq m) (negOmega ω)) k =
        sampleGramEig (M0.obs (NSeq m) (TSeq m) ω) k := fun k ↦ by
      simp only [sampleGramEig_def]; congr 1; exact hgram_neg m ω
    exact pcaFactors_k1_unique_of_gram_eq (hT_ge m) (hT2_ge m) (hgram_neg m ω)
      (by simpa only [E, Set.mem_ofPred_eq, heig] using hω)
      (hFhat m (negOmega ω)) (hFhat m ω)
  constructor
  · intro hbig
    obtain ⟨C, _, hEvC⟩ := (isBigOProb_iff _ _ _ _).mp hbig (1 / 4) (by norm_num)
    have hEvR : ∀ᶠ m : ℕ in atTop, C * |(TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ))| < 3 :=
      (tendsto_rate4_3.abs.const_mul C).eventually (Iio_mem_nhds (by norm_num : C * |(0 : ℝ)| < 3))
    obtain ⟨m, hmC, hmR, hmEc⟩ := (hEvC.and (hEvR.and (hEc_ev (1 / 4) (by norm_num)))).exists
    let A : Set k1Omega := {ω | 3 ≤ ‖rotMatrixNT (M0.obs (NSeq m) (TSeq m) ω) (hT_ge m)
      (Fhat m ω) (M0.factorMat (TSeq m) ω) M0.loadings - rotMatrix0 1 ![1 / 9] 1‖}
    have hE_sub : E m ⊆ A ∪ negOmega ⁻¹' A := fun ω hω ↦ by
      have hF_neg : M0.factorMat (TSeq m) (negOmega ω) = - M0.factorMat (TSeq m) ω := by
        ext t k; fin_cases k; simp [M0, negOmega]
      have hV_neg : pcaEigMat (M0.obs (NSeq m) (TSeq m) (negOmega ω)) 1 (hT_ge m) =
          pcaEigMat (M0.obs (NSeq m) (TSeq m) ω) 1 (hT_ge m) := by
        ext i j; fin_cases i; fin_cases j
        simp only [pcaEigMat_def, Matrix.diagonal_apply_eq, sampleGramEig_def]
        congr 1; exact hgram_neg m ω
      have hR_neg : rotMatrixNT (M0.obs (NSeq m) (TSeq m) (negOmega ω)) (hT_ge m)
          (Fhat m (negOmega ω)) (M0.factorMat (TSeq m) (negOmega ω)) M0.loadings =
          - rotMatrixNT (M0.obs (NSeq m) (TSeq m) ω) (hT_ge m) (Fhat m ω)
            (M0.factorMat (TSeq m) ω) M0.loadings := by
        rw [rotMatrixNT_def, rotMatrixNT_def, hV_neg, hFhat_neg m ω hω, hF_neg,
          Matrix.mul_neg, smul_neg, Matrix.mul_neg, Matrix.neg_mul]
      let r := rotMatrixNT (M0.obs (NSeq m) (TSeq m) ω) (hT_ge m) (Fhat m ω)
        (M0.factorMat (TSeq m) ω) M0.loadings 0 0
      have hr1 : |r - 3| ≤ ‖rotMatrixNT (M0.obs (NSeq m) (TSeq m) ω) (hT_ge m) (Fhat m ω)
          (M0.factorMat (TSeq m) ω) M0.loadings - rotMatrix0 1 ![1 / 9] 1‖ := by
        have h00 : (rotMatrixNT (M0.obs (NSeq m) (TSeq m) ω) (hT_ge m) (Fhat m ω)
            (M0.factorMat (TSeq m) ω) M0.loadings - rotMatrix0 1 ![1 / 9] 1) 0 0 = r - 3 := by
          rw [Matrix.sub_apply, hrot]; rfl
        exact h00 ▸ abs_entry_le_frobenius_norm _ 0 0
      have hr2 : |-r - 3| ≤ ‖rotMatrixNT (M0.obs (NSeq m) (TSeq m) (negOmega ω)) (hT_ge m)
          (Fhat m (negOmega ω)) (M0.factorMat (TSeq m) (negOmega ω)) M0.loadings -
            rotMatrix0 1 ![1 / 9] 1‖ := by
        have h00 : (rotMatrixNT (M0.obs (NSeq m) (TSeq m) (negOmega ω)) (hT_ge m)
            (Fhat m (negOmega ω)) (M0.factorMat (TSeq m) (negOmega ω)) M0.loadings -
              rotMatrix0 1 ![1 / 9] 1) 0 0 = -r - 3 := by
          rw [hR_neg, Matrix.sub_apply, Matrix.neg_apply, hrot]; rfl
        exact h00 ▸ abs_entry_le_frobenius_norm _ 0 0
      by_cases hr0 : r ≤ 0
      · left; exact (by linarith [neg_le_abs (r - 3)] : (3 : ℝ) ≤ |r - 3|).trans hr1
      · right; exact (by linarith [neg_le_abs (-r - 3)] : (3 : ℝ) ≤ |-r - 3|).trans hr2
    have hA_lb : 3 / 8 ≤ k1Mu.real A := by
      have hpre : k1Mu.real (negOmega ⁻¹' A) = k1Mu.real A := by
        rw [measureReal_def, measureReal_def, k1Mu_negOmega_preimage_eq A]
      have h1 : k1Mu.real (E m) ≤ k1Mu.real A + k1Mu.real (negOmega ⁻¹' A) :=
        (measureReal_mono hE_sub).trans (measureReal_union_le A (negOmega ⁻¹' A))
      linarith [hE_lb m]
    have hA_sub : A ⊆ {ω | C * |(TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ))| <
        |‖rotMatrixNT (M0.obs (NSeq m) (TSeq m) ω) (hT_ge m) (Fhat m ω)
          (M0.factorMat (TSeq m) ω) M0.loadings - rotMatrix0 1 ![1 / 9] 1‖|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, abs_of_nonneg (norm_nonneg _)]
      exact hmR.trans_le hω
    have h_lt := (measureReal_mono hA_sub).trans_lt hmC
    linarith
  · intro hbig
    obtain ⟨C, _, hEvC⟩ := (isBigOProb_iff _ _ _ _).mp hbig (1 / 64) (by norm_num)
    have hEvR : ∀ᶠ m : ℕ in atTop, C * |Real.sqrt (Real.log (TSeq m : ℝ)) *
        ((TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)))| < 3 / 2 :=
      (tendsto_rate4_4.abs.const_mul C).eventually
        (Iio_mem_nhds (by norm_num : C * |(0 : ℝ)| < 3 / 2))
    let F1Set : Set k1Omega := {ω | (1 / 2 : ℝ) ≤ |(ω 1).1|}
    have hF1_prob : 1 / 16 ≤ k1Mu.real F1Set := by
      have hsub : (fun ω : k1Omega ↦ (ω 1).1) ⁻¹' Set.Icc (1 / 2) 1 ⊆ F1Set := fun ω hω ↦
        (hω.1).trans (le_abs_self _)
      have hm : Measurable (fun ω : k1Omega ↦ (ω 1).1) :=
        measurable_fst.comp (measurable_pi_apply 1)
      have hIcc : k1Mu.real ((fun ω : k1Omega ↦ (ω 1).1) ⁻¹' Set.Icc (1 / 2) 1) =
          ∫ x in (1 / 2 : ℝ)..1, rhoBump x := by
        rw [measureReal_def, ← Measure.map_apply hm measurableSet_Icc, k1_coord_map 1,
          nuBump_def, withDensity_apply _ measurableSet_Icc,
          ← ofReal_integral_eq_lintegral_ofReal continuous_rhoBump.integrableOn_Icc
            (Filter.Eventually.of_forall rhoBump_nonneg),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ rhoBump_nonneg _),
          integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
      have hint : (1 / 16 : ℝ) ≤ ∫ x in (1 / 2 : ℝ)..1, rhoBump x := by
        have hcongr : ∫ x in (1 / 2 : ℝ)..1, rhoBump x =
            ∫ x in (1 / 2 : ℝ)..1, (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3 :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
            rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦
              (hn (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)).elim]
        let P : ℝ → ℝ := fun x ↦ (35 / 32 : ℝ) * (x - x ^ 3 + (3 / 5) * x ^ 5 - (1 / 7) * x ^ 7)
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 / 2 : ℝ)) (b := 1)
          (f := P) (f' := fun x ↦ (35 / 32 : ℝ) * (1 - x ^ 2) ^ 3) (fun x _ ↦
            (((((hasDerivAt_id' x).sub ((hasDerivAt_id' x).fun_pow 3)).add
              (((hasDerivAt_id' x).fun_pow 5).const_mul (3 / 5))).sub
              (((hasDerivAt_id' x).fun_pow 7).const_mul (1 / 7))).const_mul
              (35 / 32 : ℝ)).congr_deriv (by simp; ring))
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [hcongr, hFTC]; dsimp only [P]; norm_num
      exact (hint.trans_eq hIcc.symm).trans (measureReal_mono hsub)
    obtain ⟨m, hmC, hmR, hmEc⟩ := (hEvC.and (hEvR.and (hEc_ev (1 / 32) (by norm_num)))).exists
    let t0 : Fin (TSeq m) := ⟨0, hT_ge m⟩
    let B : Set k1Omega := {ω | 3 / 2 ≤ sSup {d : ℝ | ∃ t : Fin (TSeq m),
      d = vecNorm (fun k ↦ Fhat m ω t k -
        ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M0.F ((t.1 : ℤ) + 1) ω l)}}
    have hbdd (ω' : k1Omega) : BddAbove {d : ℝ | ∃ t : Fin (TSeq m),
        d = vecNorm (fun k ↦ Fhat m ω' t k -
          ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M0.F ((t.1 : ℤ) + 1) ω' l)} :=
      (Finset.univ.image fun t : Fin (TSeq m) ↦ vecNorm (fun k ↦ Fhat m ω' t k -
        ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l *
          M0.F ((t.1 : ℤ) + 1) ω' l)).bddAbove.mono (by rintro d ⟨t, rfl⟩; simp)
    have hEF_lb : 1 / 32 ≤ k1Mu.real (E m ∩ F1Set) := by
      have hu : k1Mu.real F1Set ≤ k1Mu.real (E m ∩ F1Set) + k1Mu.real (E m)ᶜ :=
        (measureReal_mono fun ω hω ↦
          if hE : ω ∈ E m then Or.inl ⟨hE, hω⟩ else Or.inr hE).trans (measureReal_union_le _ _)
      linarith
    have hEF_sub : E m ∩ F1Set ⊆ B ∪ negOmega ⁻¹' B := fun ω ⟨hE, hF1⟩ ↦ by
      let a := Fhat m ω t0 0
      let b := 3 * (ω 1).1
      have hval1 : |a - b| ≤ sSup {d : ℝ | ∃ t : Fin (TSeq m),
          d = vecNorm (fun k ↦ Fhat m ω t k -
            ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M0.F ((t.1 : ℤ) + 1) ω l)} := by
        refine le_trans ?_ (le_csSup (hbdd ω) ⟨t0, rfl⟩)
        rw [hrot, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
        simp [a, b, M0, t0]
      have hval2 : |a + b| ≤ sSup {d : ℝ | ∃ t : Fin (TSeq m),
          d = vecNorm (fun k ↦ Fhat m (negOmega ω) t k -
            ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l *
              M0.F ((t.1 : ℤ) + 1) (negOmega ω) l)} := by
        refine le_trans ?_ (le_csSup (hbdd (negOmega ω)) ⟨t0, rfl⟩)
        rw [hrot, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
          hFhat_neg m ω hE]
        simp [a, b, M0, t0, negOmega, sub_neg_eq_add]
      have htri : (3 : ℝ) ≤ |a - b| + |a + b| := by
        have hb1 : (1 / 2 : ℝ) ≤ |(ω 1).1| := hF1
        have h6 : (3 : ℝ) ≤ 2 * |b| := by
          rw [show b = 3 * (ω 1).1 from rfl, abs_mul, abs_of_nonneg (by norm_num)]; linarith
        have hsum : 2 * |b| ≤ |a - b| + |a + b| := by
          have hab : |(a + b) - (a - b)| = 2 * |b| := by
            rw [show (a + b) - (a - b) = 2 * b by ring, abs_mul, abs_of_nonneg (by norm_num)]
          calc 2 * |b| = |(a + b) - (a - b)| := hab.symm
            _ ≤ |a + b| + |a - b| := abs_sub _ _
            _ = |a - b| + |a + b| := add_comm _ _
        linarith
      by_cases h1 : 3 / 2 ≤ |a - b|
      · left; exact h1.trans hval1
      · right; exact (by linarith : (3 / 2 : ℝ) ≤ |a + b|).trans hval2
    have hB_lb : 1 / 64 ≤ k1Mu.real B := by
      have hpre : k1Mu.real (negOmega ⁻¹' B) = k1Mu.real B := by
        rw [measureReal_def, measureReal_def, k1Mu_negOmega_preimage_eq B]
      have h1 : k1Mu.real (E m ∩ F1Set) ≤ k1Mu.real B + k1Mu.real (negOmega ⁻¹' B) :=
        (measureReal_mono hEF_sub).trans (measureReal_union_le B (negOmega ⁻¹' B))
      linarith
    have hB_sub : B ⊆ {ω | C * |Real.sqrt (Real.log (TSeq m : ℝ)) *
        ((TSeq m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (TSeq m : ℝ) ^ (2 / (4 : ℝ)) * (NSeq m : ℝ) ^ (-(1 / 2 : ℝ)))| <
        |sSup {d : ℝ | ∃ t : Fin (TSeq m), d = vecNorm (fun k ↦ Fhat m ω t k -
          ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M0.F ((t.1 : ℤ) + 1) ω l)}|} := by
      intro ω hω
      have hnn : 0 ≤ sSup {d : ℝ | ∃ t : Fin (TSeq m), d = vecNorm (fun k ↦ Fhat m ω t k -
          ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M0.F ((t.1 : ℤ) + 1) ω l)} :=
        (vecNorm_nonneg _).trans (le_csSup (hbdd ω) ⟨t0, rfl⟩)
      rw [Set.mem_ofPred_eq, abs_of_nonneg hnn]
      exact hmR.trans_le hω
    have h_lt := (measureReal_mono hB_sub).trans_lt hmC
    linarith

/-- Nonzero-mean companion refutation of literal `Proposition 1` eqs. `(4.3)` and `(4.4)`
(`MainScript-July.tex` L524–542), obtained directly from `prop1_eq4_3_eq4_4_literal_refuted`. -/
theorem prop1_eq4_3_eq4_4_nonzero_mean_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m) (_hN_ge : ∀ m, 1 ≤ N m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        ¬ IsBigOProb μ atTop
          (fun m ω ↦ ‖rotMatrixNT (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)
            (M.factorMat (T m) ω) M.loadings - rotMatrix0 SigmaL v0 U0‖)
          (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
            (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        ¬ IsBigOProb μ atTop
          (fun m ω ↦ sSup {d : ℝ | ∃ t : Fin (T m),
            d = vecNorm (fun k ↦ Fhat m ω t k -
              ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l)})
          (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) *
            ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
              (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨Ω, PC, mΩ, μ, hμ, nPC, sPC, M, SigmaL, SigmaF, gProj, deltaEps, S, C, T, N, W, b,
    v0, U0, ThetaH, ThetaC, thetaStar, G, phi, psi, hT_ge, hN_ge,
    h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    prop1_eq4_3_eq4_4_literal_refuted
  exact ⟨Ω, PC, mΩ, μ, hμ, nPC, sPC, M, SigmaL, SigmaF, gProj, deltaEps, S, C, T, N, W, b,
    v0, U0, ThetaH, ThetaC, thetaStar, G, phi, psi, hT_ge, hN_ge,
    h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

/-! ### 4. Refutation of Literal `Theorem 4.1` Eq. `(4.6)` (`MainScript-July.tex` L561–564) -/

private lemma k1_hatG_at_two_ge {T : ℕ} (hT : 1 ≤ T) {Fhat : Matrix (Fin T) (Fin 1) ℝ}
    (hsq : ∑ t : Fin T, (Fhat t 0) ^ 2 = T) : 3 / 4 ≤ hatG ![1] Fhat 2 := by
  let A : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ 2 < Fhat t 0
  have hA_sq : (4 : ℝ) * (A.card : ℝ) ≤ T := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      sum_sq_filter_card_le (by norm_num : (0 : ℝ) ≤ 2) hsq (p := fun t ↦ 2 < Fhat t 0)
        fun _ h ↦ h.le
  have hB_eq : Finset.univ.filter (fun t : Fin T ↦ Fhat t 0 ≤ 2) = Finset.univ \ A := by
    ext t; simp [A, not_lt]
  have hB_card : ((Finset.univ.filter fun t : Fin T ↦ Fhat t 0 ≤ 2).card : ℝ) =
      (T : ℝ) - (A.card : ℝ) := by
    rw [hB_eq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub ((Finset.card_filter_le _ _).trans_eq (by simp))]
  rw [hatG_def, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hT),
    show (∑ t : Fin T, if (∑ k : Fin 1, (![1] : Fin 1 → ℝ) k * Fhat t k) ≤ 2 then (1 : ℝ)
      else 0) = ((Finset.univ.filter fun t : Fin T ↦ Fhat t 0 ≤ 2).card : ℝ) by simp, hB_card]
  linarith

/-- Refutes literal `Theorem 4.1` eq. `(4.6)` (`MainScript-July.tex` L561–564) under all standing
and local hypotheses: on `k1AffineModel 10`, $G(0, 2) = 0$ while $\widehat{G}(0, 2) \ge 3/4$
deterministically for every PCA factor matrix $\widehat{F}$, so $\sup_{\theta_H, x}
|\widehat{G}_j(x; \theta_H) - G_j(x; \theta_H)| \ge 3/4$ deterministically. -/
theorem thm4_1_eq4_6_literal_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        ¬ TendstoInProb μ (fun m ω ↦
          sSup {d : ℝ | ∃ θ ∈ ThetaH, ∃ x : ℝ,
            let h := fun k ↦ sphericalRotMatrix 1 θ k 0
            d = |hatG h (Fhat m ω) x - G θ 0 x|}) atTop (fun _ ↦ 0) := by
  obtain ⟨phi, psi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    k1Affine10_standing
  refine ⟨k1Omega, ℝ, _, k1Mu, isProbabilityMeasure_k1Mu, _, _, k1AffineModel 10, 1,
    Matrix.diagonal ![1 / 9], gAffine 10, 4, k1SVine11, _, TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1,
    Set.univ, Set.Icc (-1) 1, (0, 0), G_cdf 10, phi, psi, k1_TSeq_ge_1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  intro Fhat hFhat htend
  have := isProbabilityMeasure_k1Mu
  let hT_ge := k1_TSeq_ge_1
  let θ0 : Fin 1 → Fin (1 - 1) → ℝ := 0
  have hH0 : (fun k : Fin 1 ↦ sphericalRotMatrix 1 θ0 k 0) = ![1] := by
    ext k; fin_cases k; rw [h10]; rfl
  have hG2 : G_cdf 10 θ0 0 2 = 0 := by
    dsimp [G_cdf]
    rw [@ProbabilityTheory.cdf_eq_real nuBump isProbabilityMeasure_nuBump, measureReal_def]
    have hsub : Set.Iic (2 / 3 - 10 : ℝ) ⊆ {y : ℝ | 1 < |y|} := fun y hy ↦ by
      have hy' : y ≤ 2 / 3 - 10 := hy
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_neg (by linarith)]; linarith
    have h1 : nuBump {y : ℝ | 1 < |y|} = 0 := by
      rw [show {y : ℝ | 1 < |y|} = {y : ℝ | ¬ |y| ≤ 1} from by ext; simp, ← ae_iff]
      exact nuBump_ae_abs_le_one
    rw [measure_mono_null hsub h1, ENNReal.toReal_zero]
  have h_ge : ∀ m : ℕ, ∀ᵐ ω ∂k1Mu, (3 / 4 : ℝ) ≤
      sSup {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
        let h := fun k ↦ sphericalRotMatrix 1 θ k 0
        d = |hatG h (Fhat m ω) x - G_cdf 10 θ 0 x|} := fun m ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hGhat := k1_hatG_at_two_ge (hT_ge m) (pca_col_sq_sum_eq (hFhat m ω))
      have hbdd : BddAbove {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
          let h := fun k ↦ sphericalRotMatrix 1 θ k 0
          d = |hatG h (Fhat m ω) x - G_cdf 10 θ 0 x|} := by
        refine ⟨1, ?_⟩
        rintro d ⟨θ, _, x, rfl⟩
        have ha : hatG (fun k ↦ sphericalRotMatrix 1 θ k 0) (Fhat m ω) x ∈ Set.Icc (0 : ℝ) 1 := by
          have hTpos : (0 : ℝ) < TSeq m := Nat.cast_pos.mpr (hT_ge m)
          rw [hatG_def]
          refine ⟨mul_nonneg (inv_nonneg.mpr hTpos.le)
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
          rw [← div_eq_inv_mul, div_le_one hTpos]
          exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
            split_ifs <;> norm_num).trans_eq (by simp)
        have hb : G_cdf 10 θ 0 x ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have hmem : |hatG (fun k ↦ sphericalRotMatrix 1 θ0 k 0) (Fhat m ω) 2 - G_cdf 10 θ0 0 2| ∈
          {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
            let h := fun k ↦ sphericalRotMatrix 1 θ k 0
            d = |hatG h (Fhat m ω) x - G_cdf 10 θ 0 x|} := ⟨θ0, Set.mem_univ _, 2, rfl⟩
      refine le_trans ?_ (le_csSup hbdd hmem)
      rw [hH0, hG2, sub_zero, abs_of_nonneg (by linarith)]
      exact hGhat
  have ht := (tendstoInProb_iff_measureReal k1Mu _ atTop (fun _ ↦ (0 : ℝ))).mp htend (1 / 2)
    (by norm_num)
  obtain ⟨m, hm⟩ := (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have h1 : k1Mu.real {ω | (1 / 2 : ℝ) ≤ dist
      (sSup {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)), ∃ x : ℝ,
        let h := fun k ↦ sphericalRotMatrix 1 θ k 0
        d = |hatG h (Fhat m ω) x - G_cdf 10 θ 0 x|}) 0} = 1 :=
    probReal_eq_one_of_ae ((h_ge m).mono fun ω hω ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith)
  linarith

/-! ### 5. Refutation of Literal `Lemma B.6(i)` Eq. `(2)` (`MainScript-July.tex` L1644–1646) -/

private lemma cdf_nuBump_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : cdf nuBump x = 0 := by
  have := isProbabilityMeasure_nuBump
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  have hsub : Set.Iic x ⊆ {y : ℝ | 1 < |y|} ∪ {-1} := fun y hy ↦ by
    rcases eq_or_lt_of_le ((Set.mem_Iic.mp hy).trans hx) with rfl | _
    · exact Or.inr rfl
    · exact Or.inl (show 1 < |y| by rw [abs_of_neg (by linarith)]; linarith)
  have h1 : nuBump {y : ℝ | 1 < |y|} = 0 := by
    rw [show {y : ℝ | 1 < |y|} = {y : ℝ | ¬ |y| ≤ 1} from by ext; simp, ← ae_iff]
    exact nuBump_ae_abs_le_one
  have hu : nuBump ({y : ℝ | 1 < |y|} ∪ {-1}) = 0 := le_antisymm
    ((measure_union_le _ _).trans (by rw [h1, nullSingletonClass_nuBump.1 _, add_zero])) bot_le
  rw [measure_mono_null hsub hu, ENNReal.toReal_zero]

private lemma hasDerivAt_cdf_nuBump (x : ℝ) : HasDerivAt (cdf nuBump) (rhoBump x) x := by
  have heq : ∀ t : ℝ, cdf nuBump t = ∫ s in (-1 : ℝ)..t, rhoBump s := fun t ↦ by
    by_cases ht : t ≤ -1
    · rw [cdf_nuBump_eq_zero_of_le_neg_one ht, intervalIntegral.integral_symm]
      have hint0 : ∫ s in t..(-1 : ℝ), rhoBump s = ∫ _ in t..(-1 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le ht] at hs
          rcases eq_or_lt_of_le hs.2 with rfl | _
          · norm_num [rhoBump_apply]
          · exact rhoBump_eq_zero_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith)
      rw [hint0, intervalIntegral.integral_zero, neg_zero]
    · have := isProbabilityMeasure_nuBump
      have hdiff : Set.Iic t \ Set.Iic (-1 : ℝ) = Set.Ioc (-1 : ℝ) t := by
        ext s; simp [Set.mem_Ioc, and_comm]
      have hle : (-1 : ℝ) ≤ t := (not_le.mp ht).le
      rw [← sub_zero (cdf nuBump t), ← cdf_nuBump_eq_zero_of_le_neg_one (le_refl (-1 : ℝ)),
        ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, ← measureReal_sdiff
          (fun _ hs ↦ (Set.mem_Iic.mp hs).trans hle) measurableSet_Iic, hdiff, measureReal_def,
        nuBump_def, withDensity_apply _ measurableSet_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal continuous_rhoBump.integrableOn_Ioc
          (.of_forall rhoBump_nonneg),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ rhoBump_nonneg _),
        ← intervalIntegral.integral_of_le hle]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_rhoBump.intervalIntegrable _ _)
    continuous_rhoBump.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_rhoBump.continuousAt).congr_of_eventuallyEq (.of_forall heq)

private def g10_fn : (Fin 1 → Fin 0 → ℝ) → Fin 1 → ℝ → ℝ :=
  fun _ _ x ↦ (1 / 3 : ℝ) * rhoBump (x / 3 - 10)

private lemma G10_hasDerivAt (θ : Fin 1 → Fin 0 → ℝ) (j : Fin 1) (x : ℝ) :
    HasDerivAt (G_cdf 10 θ j) (g10_fn θ j x) x :=
  ((hasDerivAt_cdf_nuBump (x / 3 - 10)).comp x (by
    simpa using ((hasDerivAt_id' x).div_const (3 : ℝ)).sub_const 10)).congr_deriv
    (by simp [g10_fn, mul_comm])

private lemma k1_sphericalRotMatrix_col0 (θ : Fin 1 → Fin (1 - 1) → ℝ) :
    sphericalRotMatrix 1 θ 0 0 = 1 := by
  have hw := k1Affine_joint_witness 10
  have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
    inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
  rw [Subsingleton.elim θ (0 : Fin 1 → Fin (1 - 1) → ℝ), hw.2.2.2.2.2.2.2.2.2.1]; rfl

private lemma g10_eq_rotProj (θ : Fin 1 → Fin (1 - 1) → ℝ) (j : Fin 1) (x : ℝ) :
    let v : Fin 1 → ℝ := (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1)ᵀ *ᵥ
      fun k ↦ sphericalRotMatrix 1 θ k j
    let r : ℝ := vecNorm v
    g10_fn θ j x = r⁻¹ * gAffine 10 (fun k ↦ r⁻¹ * v k) (r⁻¹ * x) := by
  have hw := k1Affine_joint_witness 10
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have hcol : (fun k : Fin 1 ↦ sphericalRotMatrix 1 θ k 0) = ![1] := by
    ext k; fin_cases k; exact k1_sphericalRotMatrix_col0 θ
  rw [hw.2.2.2.2.2.2.2.2.2.2.1, hcol]
  have hv : ((!![(3 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ ![1]) = ![3] := by
    ext k; fin_cases k; simp [Matrix.mulVec, dotProduct]
  have hr : vecNorm ![3] = 3 := by
    simp [vecNorm_apply, vecSqNorm_apply, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  dsimp only; rw [hv, hr, gAffine_def]
  simp [g10_fn, div_eq_inv_mul, mul_comm]

private lemma k1Affine10_oracle_g10_bounds_ae :
    ∀ᵐ ω ∂k1Mu, ∀ m (t : Fin (TSeq m)) (θ : Fin 1 → Fin (1 - 1) → ℝ),
      let y := ∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 *
        ∑ l : Fin 1, (rotMatrix0 (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1 / 9] 1) k l *
          (k1AffineModel 10).F ((t.1 : ℤ) + 1) ω l
      0 < g10_fn θ 0 y ∧ g10_fn θ 0 y ≤ 35 / 96 := by
  have hw := k1Affine_joint_witness 10
  have hae_lt : ∀ z : ℤ, ∀ᵐ ω : k1Omega ∂k1Mu, |(ω z).1| < 1 := fun z ↦ by
    have hm : Measurable (fun ω : k1Omega ↦ (ω z).1) := measurable_fst.comp (measurable_pi_apply z)
    have h1 : ∀ᵐ ω : k1Omega ∂k1Mu, (ω z).1 ≠ 1 := by
      rw [ae_iff]; simp only [not_not]
      rw [show {a : k1Omega | (a z).1 = 1} = (fun ω : k1Omega ↦ (ω z).1) ⁻¹' {1} from rfl,
        ← Measure.map_apply hm (measurableSet_singleton 1), k1_coord_map z]
      exact nullSingletonClass_nuBump.1 1
    have hm1 : ∀ᵐ ω : k1Omega ∂k1Mu, (ω z).1 ≠ -1 := by
      rw [ae_iff]; simp only [not_not]
      rw [show {a : k1Omega | (a z).1 = -1} = (fun ω : k1Omega ↦ (ω z).1) ⁻¹' {-1} from rfl,
        ← Measure.map_apply hm (measurableSet_singleton (-1)), k1_coord_map z]
      exact nullSingletonClass_nuBump.1 (-1)
    filter_upwards [k1Affine_coord_ae_abs_le_one z, h1, hm1] with ω hle hp1 hm1'
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp heq with h | h
      · exact absurd h hp1
      · exact absurd h hm1'
  filter_upwards [ae_all_iff.mpr hae_lt] with ω hω m t θ
  rw [hw.2.2.2.2.2.2.2.2.2.2.1]
  simp only [Fin.sum_univ_one, k1_sphericalRotMatrix_col0 θ, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, k1AffineModel_F_apply, g10_fn]
  have hlt1 : |(ω ((t.1 : ℤ) + 1)).1| < 1 := hω ((t.1 : ℤ) + 1)
  have harg : 3 * ((ω ((t.1 : ℤ) + 1)).1 + 10) / 3 - 10 = (ω ((t.1 : ℤ) + 1)).1 := by ring
  rw [harg]
  refine ⟨?_, ?_⟩
  · rw [rhoBump_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hlt1.le).elim]
    have hsq : 0 < 1 - (ω ((t.1 : ℤ) + 1)).1 ^ 2 :=
      sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hlt1)
    positivity
  · linarith [rhoBump_le ((ω ((t.1 : ℤ) + 1)).1)]

private lemma k1Affine10_pca_outside_supp_card
    (Fhat : ∀ m, k1Omega → Matrix (Fin (TSeq m)) (Fin 1) ℝ)
    (hFhat : ∀ m ω, IsPCAFactors ((k1AffineModel 10).obs (NSeq m) (TSeq m) ω)
      (le_trans (by norm_num) (k1_TSeq_ge_32 m)) (Fhat m ω))
    (m : ℕ) (ω : k1Omega) (θ : Fin 1 → Fin (1 - 1) → ℝ) :
    (3 / 4 : ℝ) * (TSeq m : ℝ) ≤
      ((Set.ncard {t : Fin (TSeq m) |
        (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) ∉ tsupport (g10_fn θ 0) ∧
        g10_fn θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) = 0}) : ℝ) := by
  classical
  have hsq : ∑ t : Fin (TSeq m), (Fhat m ω t 0) ^ 2 = TSeq m := pca_col_sq_sum_eq (hFhat m ω)
  let A : Finset (Fin (TSeq m)) := Finset.univ.filter fun t : Fin (TSeq m) ↦ 2 < |Fhat m ω t 0|
  have hA_sq : (4 : ℝ) * (A.card : ℝ) ≤ TSeq m := by
    have hsq' : ∑ t : Fin (TSeq m), |Fhat m ω t 0| ^ 2 = TSeq m := by simpa [sq_abs] using hsq
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
      sum_sq_filter_card_le (by norm_num : (0 : ℝ) ≤ 2) hsq' (p := fun t ↦ 2 < |Fhat m ω t 0|)
        fun _ h ↦ h.le
  let S_le2 : Finset (Fin (TSeq m)) :=
    Finset.univ.filter fun t : Fin (TSeq m) ↦ |Fhat m ω t 0| ≤ 2
  have hS_eq : S_le2 = Finset.univ \ A := by ext t; simp [S_le2, A, not_lt]
  have hS_card : (S_le2.card : ℝ) = (TSeq m : ℝ) - (A.card : ℝ) := by
    rw [hS_eq, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub ((Finset.card_filter_le _ _).trans_eq (by simp))]
  have hS_sub : S_le2 ⊆ Finset.univ.filter fun t : Fin (TSeq m) ↦
      (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) ∉ tsupport (g10_fn θ 0) ∧
      g10_fn θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) = 0 := by
    intro t ht
    have ht2 : |Fhat m ω t 0| ≤ 2 := (Finset.mem_filter.mp ht).2
    have hval : (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) = Fhat m ω t 0 := by
      rw [Fin.sum_univ_one, k1_sphericalRotMatrix_col0 θ, one_mul]
    have hzero_nbhd : ∀ y ∈ Set.Iio (27 : ℝ), g10_fn θ 0 y = 0 := fun y hy ↦ by
      have hy' : y < 27 := hy
      have hgt : 1 < |y / 3 - 10| := by rw [abs_of_neg (by linarith)]; linarith
      dsimp [g10_fn]; rw [rhoBump_eq_zero_of_one_lt_abs hgt, mul_zero]
    have h27 : Fhat m ω t 0 < 27 := by linarith [(abs_le.mp ht2).2]
    have hnot_supp : Fhat m ω t 0 ∉ tsupport (g10_fn θ 0) :=
      notMem_tsupport_iff_eventuallyEq.mpr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio 27, Iio_mem_nhds h27, hzero_nbhd⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hval ▸ hnot_supp, hval ▸ hzero_nbhd _ h27⟩
  have hcard_le : (S_le2.card : ℝ) ≤ ((Set.ncard {t : Fin (TSeq m) |
      (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) ∉ tsupport (g10_fn θ 0) ∧
      g10_fn θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) = 0}) : ℝ) := by
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
    exact Nat.cast_le.mpr (Finset.card_le_card hS_sub)
  linarith

/-- Full refutation of literal `Lemma B.6(i)` eq. `(2)` (`MainScript-July.tex` L1644–1646): on
`k1AffineModel 10`, $g_j(H_j^\top R_0 F_t) > 0$ almost surely for all $t$, whereas deterministically
at least $3/4$ (and a.s. $100\%$) of sample points $H_j^\top \widehat{F}_t$ lie strictly outside
$\mathrm{tsupport}(g_j) = [27, 33]$ with $g_j(H_j^\top \widehat{F}_t) = 0$, and the empirical
log-density difference fails $o_P(1)$ by at least $\log 2$ almost surely. -/
theorem lemmaB6_part_i_eq2_literal_refuted :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G g : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      (∀ θH j x, HasDerivAt (G θH j) (g θH j x) x) ∧
      (∀ θH j x,
        let v : Fin 1 → ℝ := (rotMatrix0 SigmaL v0 U0)ᵀ *ᵥ fun k ↦ sphericalRotMatrix 1 θH k j
        let r : ℝ := vecNorm v
        g θH j x = r⁻¹ * gProj (fun k ↦ r⁻¹ * v k) (r⁻¹ * x)) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      (∀ᵐ ω ∂μ, ∀ m (t : Fin (T m)) (θ : Fin 1 → Fin (1 - 1) → ℝ),
        0 < g θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        (∀ m ω (θ : Fin 1 → Fin (1 - 1) → ℝ),
          (3 / 4 : ℝ) * (T m : ℝ) ≤
            ((Set.ncard {t : Fin (T m) |
              (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) ∉ tsupport (g θ 0) ∧
              g θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) = 0}) : ℝ)) ∧
        ¬ TendstoInProb μ (fun m ω ↦
          sSup {d : ℝ | ∃ θ ∈ ThetaH,
            let h := fun k ↦ sphericalRotMatrix 1 θ k 0
            d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
              Real.log (g θ 0 (∑ k : Fin 1, h k * Fhat m ω t k)) -
              (T m : ℝ)⁻¹ * ∑ t : Fin (T m),
              Real.log (g θ 0 (∑ k : Fin 1, h k *
                ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l))|})
          atTop (fun _ ↦ 0) := by
  obtain ⟨phi, psi, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    k1Affine10_standing
  refine ⟨k1Omega, ℝ, _, k1Mu, isProbabilityMeasure_k1Mu, _, _, k1AffineModel 10, 1,
    Matrix.diagonal ![1 / 9], gAffine 10, 4, k1SVine11, _, TSeq, NSeq, rhoBump, bSeq, ![1 / 9], 1,
    Set.univ, Set.Icc (-1) 1, (0, 0), G_cdf 10, g10_fn, phi, psi, k1_TSeq_ge_1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, G10_hasDerivAt, g10_eq_rotProj,
    h12, h13, h14, h15,
    k1Affine10_oracle_g10_bounds_ae.mono (fun _ hω m t θ ↦ (hω m t θ).1),
    fun Fhat hFhat ↦ ⟨k1Affine10_pca_outside_supp_card Fhat hFhat, fun htend ↦ ?_⟩⟩
  have := isProbabilityMeasure_k1Mu
  let M10 := k1AffineModel 10
  let θ0 : Fin 1 → Fin (1 - 1) → ℝ := 0
  have hH0 : sphericalRotMatrix 1 θ0 0 0 = 1 := k1_sphericalRotMatrix_col0 θ0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  let diffSet (m : ℕ) (ω : k1Omega) : Set ℝ :=
    {d : ℝ | ∃ θ ∈ (Set.univ : Set (Fin 1 → Fin (1 - 1) → ℝ)),
      let h := fun k ↦ sphericalRotMatrix 1 θ k 0
      d = |(TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m),
        Real.log (g10_fn θ 0 (∑ k : Fin 1, h k * Fhat m ω t k)) -
        (TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m),
        Real.log (g10_fn θ 0 (∑ k : Fin 1, h k *
          ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l))|}
  have h_ae : ∀ m : ℕ, ∀ᵐ ω ∂k1Mu, Real.log 2 ≤ sSup (diffSet m ω) := fun m ↦ by
    filter_upwards [k1Affine10_ae_entry_bounds m, k1Affine10_oracle_g10_bounds_ae] with
      ω hX horacle
    have hFhat_le : ∀ t : Fin (TSeq m), |Fhat m ω t 0| ≤ 9 / 4 := fun t ↦
      k1Affine10_pca_entry_abs_le (k1_TSeq_ge_1 m) (k1_NSeq_ge_1 m) (fun s i ↦ (hX s i).1)
        (fun s i ↦ (hX s i).2) (hFhat m ω) t
    have hsum1 : (∑ t : Fin (TSeq m), Real.log (g10_fn θ0 0
        (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 * Fhat m ω t k))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have harg : (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 * Fhat m ω t k) = Fhat m ω t 0 := by
        rw [Fin.sum_univ_one, hH0, one_mul]
      have hgt : 1 < |Fhat m ω t 0 / 3 - 10| := by
        have ht := (abs_le.mp (hFhat_le t)).2; rw [abs_of_neg (by linarith)]; linarith
      rw [harg]; dsimp [g10_fn]; rw [rhoBump_eq_zero_of_one_lt_abs hgt, mul_zero, Real.log_zero]
    have havg2 : (TSeq m : ℝ)⁻¹ * (∑ t : Fin (TSeq m), Real.log (g10_fn θ0 0
        (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 *
          ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l))) ≤
        -Real.log 2 := by
      have hsum2 : (∑ t : Fin (TSeq m), Real.log (g10_fn θ0 0
          (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 *
            ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l))) ≤
          -((TSeq m : ℝ) * Real.log 2) := by
        calc (∑ t : Fin (TSeq m), Real.log (g10_fn θ0 0
            (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 *
              ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l)))
            ≤ ∑ _ : Fin (TSeq m), -Real.log 2 :=
              Finset.sum_le_sum fun t _ ↦
                (Real.log_le_log (horacle m t θ0).1
                  ((horacle m t θ0).2.trans (by norm_num : (35 / 96 : ℝ) ≤ 2⁻¹))).trans_eq
                  (Real.log_inv 2)
          _ = -((TSeq m : ℝ) * Real.log 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg]
      have hTpos : (0 : ℝ) < TSeq m := Nat.cast_pos.mpr (k1_TSeq_ge_1 m)
      rw [← div_eq_inv_mul, div_le_iff₀ hTpos]; linarith
    have : Subsingleton (Fin 1 → Fin (1 - 1) → ℝ) :=
      inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
    have hbdd : BddAbove (diffSet m ω) := by
      refine ⟨|(TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m),
          Real.log (g10_fn θ0 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 * Fhat m ω t k)) -
          (TSeq m : ℝ)⁻¹ * ∑ t : Fin (TSeq m),
          Real.log (g10_fn θ0 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ0 k 0 *
            ∑ l : Fin 1, (rotMatrix0 1 ![1 / 9] 1) k l * M10.F ((t.1 : ℤ) + 1) ω l))|, ?_⟩
      rintro d ⟨θ, _, rfl⟩; obtain rfl : θ = θ0 := Subsingleton.elim θ θ0; exact le_rfl
    refine le_trans ?_ (le_csSup hbdd ⟨θ0, Set.mem_univ _, rfl⟩)
    rw [hsum1, mul_zero, zero_sub, abs_of_nonneg (by linarith)]; linarith
  have ht := (tendstoInProb_iff_measureReal k1Mu _ atTop (fun _ ↦ (0 : ℝ))).mp htend
    (Real.log 2 / 2) (half_pos hlog2_pos)
  obtain ⟨m, hm⟩ := (ht.eventually (Iio_mem_nhds (half_pos hlog2_pos))).exists
  have h1 : k1Mu.real {ω | Real.log 2 / 2 ≤ dist (sSup (diffSet m ω)) 0} = 1 :=
    probReal_eq_one_of_ae ((h_ae m).mono fun ω hω ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith)
  linarith

/-- Outside-support and `log 0` companion refutation of literal `Lemma B.6(i)` eq. `(2)`
(`MainScript-July.tex` L1644–1646), obtained directly from `lemmaB6_part_i_eq2_literal_refuted`. -/
theorem lemmaB6_part_i_eq2_outside_supp :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G g : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ)
      (hT_ge : ∀ m, 1 ≤ T m),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧ (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      (∀ θH j x, G θH j x = μ.real {ω |
        (∑ k : Fin 1, sphericalRotMatrix 1 θH k j *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F 1 ω l) ≤ x}) ∧
      (∀ θH j x, HasDerivAt (G θH j) (g θH j x) x) ∧
      (∀ θH j x,
        let v : Fin 1 → ℝ := (rotMatrix0 SigmaL v0 U0)ᵀ *ᵥ fun k ↦ sphericalRotMatrix 1 θH k j
        let r : ℝ := vecNorm v
        g θH j x = r⁻¹ * gProj (fun k ↦ r⁻¹ * v k) (r⁻¹ * x)) ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) ∧
      (∃ Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ,
        ∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) ∧
      (∀ᵐ ω ∂μ, ∀ m (t : Fin (T m)) (θ : Fin 1 → Fin (1 - 1) → ℝ),
        0 < g θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 *
          ∑ l : Fin 1, (rotMatrix0 SigmaL v0 U0) k l * M.F ((t.1 : ℤ) + 1) ω l)) ∧
      ∀ (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin 1) ℝ),
        (∀ m ω, IsPCAFactors (M.obs (N m) (T m) ω) (hT_ge m) (Fhat m ω)) →
        ∀ m ω (θ : Fin 1 → Fin (1 - 1) → ℝ),
          (3 / 4 : ℝ) * (T m : ℝ) ≤
            ((Set.ncard {t : Fin (T m) |
              (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) ∉ tsupport (g θ 0) ∧
              g θ 0 (∑ k : Fin 1, sphericalRotMatrix 1 θ k 0 * Fhat m ω t k) = 0}) : ℝ) := by
  obtain ⟨Ω, PC, mΩ, μ, hμ, nPC, sPC, M, SigmaL, SigmaF, gProj, deltaEps, S, C, T, N, W, b,
    v0, U0, ThetaH, ThetaC, thetaStar, G, g, phi, psi, hT_ge,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hpos, hF⟩ :=
    lemmaB6_part_i_eq2_literal_refuted
  exact ⟨Ω, PC, mΩ, μ, hμ, nPC, sPC, M, SigmaL, SigmaF, gProj, deltaEps, S, C, T, N, W, b,
    v0, U0, ThetaH, ThetaC, thetaStar, G, g, phi, psi, hT_ge,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hpos,
    fun Fhat hFhat ↦ (hF Fhat hFhat).1⟩

end Papers.arxiv_2508_11619
