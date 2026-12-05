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

public import Papers.arxiv_2508_11619.Prop1Eq42
public import Papers.arxiv_2508_11619.UniformConsistency

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Repaired Proposition 1 and Theorem 4.1 (4.6) (`arxiv-2508.11619`)

This module proves the repaired rotation-matrix and uniform factor consistency bounds of
`Proposition 1` (`MainScript-July.tex` L530–542, eqs. `(4.3)` and `(4.4)`) building on
`prop1_eq4_2` (`Prop1Eq42.lean`), and composes them with `thm4_1_eq4_6_sign_aligned` to deduce
repaired `Theorem 4.1` eq. `(4.6)` (`L561–564`), under `Assumption 1`, zero-mean
latent factors (`∀ t k, ∫ ω, M.F t ω k ∂μ = 0`), and the lower asymptotic rate condition
$T^{4/\delta_\varepsilon} \ll N$ (respectively $T^{4/\delta_\varepsilon + 1} \ll N$ for `(4.6)`;
the paper's upper rate condition $N \ll \exp(T^{1/5})$ is not required):

- `prop1_eq4_3_repaired`: repaired rotation-matrix consistency eq. `(4.3)` with diagonal sign
  matrix $S_{NT} \in \{\pm 1\}^K$,
  $\|R_{NT} - S_{NT} R_0\|_{\mathrm{op}} = O_P(T^{-1/2} + T^{2/\delta_\varepsilon} N^{-1/2})$.
- `prop1_eq4_4_repaired`: repaired uniform factor consistency eq. `(4.4)`,
  $\max_{1 \le t \le T} \|\widehat{F}_t - S_{NT} R_0 F_t\| =
  O_P((\log T)^{1/2} (T^{-1/2} + T^{2/\delta_\varepsilon} N^{-1/2}))$.
- `thm4_1_eq4_6_repaired`: repaired `Theorem 4.1` eq. `(4.6)`,
  $\sup_{\|h\|=1, x \in \mathbb{R}} |\widehat G_h(x) - G_{S_{NT}^\top h}(x)| \to_P 0$.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

open scoped Matrix.Norms.Frobenius

/-! ### 1. Proof of Repaired Rotation Consistency `prop1_eq4_3_repaired` (`eq. (4.3)`) -/

section Prop1Eq43

private lemma sortedEigenDecomp_of_orth_conj {K : ℕ}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} (hL : SigmaL.PosDef) (hF : SigmaF.PosDef)
    (hHerm : (popGramMat SigmaL SigmaF).IsHermitian)
    (hDistinct : StrictAnti (fun i : Fin K ↦
      hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm i)))
    (v0 : Fin K → ℝ) (U0 : Matrix (Fin K) (Fin K) ℝ)
    (hU0_orth : U0ᵀ * U0 = 1) (hv0_anti : Antitone v0)
    (hEig : U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0) :
    U0 * U0ᵀ = 1 ∧
      (∀ k : Fin K, hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm k) = v0 k) ∧
      (∀ i j : Fin K, i ≠ j → v0 i ≠ v0 j) ∧ (∀ i : Fin K, 0 < v0 i) := by
  have hU0_mem : U0 ∈ Matrix.orthogonalGroup (Fin K) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin K) ℝ).mpr hU0_orth
  have hU0_mul_T : U0 * U0ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin K) ℝ).mp hU0_mem
  have hDelta0 : popGramMat SigmaL SigmaF = U0 * Matrix.diagonal v0 * U0ᵀ := by
    calc popGramMat SigmaL SigmaF
        = (U0 * U0ᵀ) * popGramMat SigmaL SigmaF * (U0 * U0ᵀ) := by
          rw [hU0_mul_T, one_mul, mul_one]
      _ = U0 * (U0ᵀ * popGramMat SigmaL SigmaF * U0) * U0ᵀ := by simp only [Matrix.mul_assoc]
      _ = U0 * Matrix.diagonal v0 * U0ᵀ := by rw [hEig, limitEigMat_def]
  have hv0_eq := eigenvalues₀_eq_of_isSortedEigenDecomp hHerm ⟨hU0_mem, hv0_anti, hDelta0⟩
  have hv0_strict : StrictAnti v0 := fun i j hij ↦ by
    rw [← hv0_eq i, ← hv0_eq j]; exact hDistinct hij
  refine ⟨hU0_mul_T, hv0_eq, fun _ _ hij ↦ hv0_strict.injective.ne hij, fun i ↦ ?_⟩
  rw [← hv0_eq i]; exact popGramMat_eigenvalues₀_pos hL hF hHerm i

private lemma VNT_sub_V0_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ) {K : ℕ}
    (M : ApproxFactorProcess Ω K) {deltaEps : ℝ} (v0 : Fin K → ℝ)
    (hEigDiff : ∀ k : Fin K, IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        ‖pcaEigMat (M.obs (N m) (T m) ω) K hKT - limitEigMat v0‖ else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦
    ⟨by split_ifs <;> [exact norm_nonneg _; exact le_rfl], ?_⟩)
    (isBigOProb_finset_sum Finset.univ fun k _ ↦
      isBigOProb_of_abs_le (.of_forall fun _ _ ↦ by rw [abs_abs]) (hEigDiff k))
  split_ifs with hKT
  · have hle : ‖pcaEigMat (M.obs (N m) (T m) ω) K hKT - limitEigMat v0‖ ≤
        ∑ k : Fin K, |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| := by
      refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
      rw [pcaEigMat_def, limitEigMat_def, Matrix.diagonal_sub, frobenius_norm_diagonal_sq]
      calc ∑ k : Fin K, (sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k) ^ 2
          = ∑ k : Fin K, |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ (sq_abs _).symm
        _ ≤ (∑ k : Fin K,
              |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              (f := fun k ↦ |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k|)
              (fun _ _ ↦ abs_nonneg _)
    exact hle
  · simp

private lemma bNormMat_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0) :
    IsBigOProb μ l (fun m ω ↦ ‖bNormMat M (N m) (T m) ω‖) (fun _ ↦ (1 : ℝ)) := by
  have hDelta := deltaNT_sub_popGramMat_isBigOProb hT_lim hN_lim hA1 hF_mean
  have hDelta_bd : IsBigOProb μ l
      (fun m ω ↦ ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω‖)
      (fun _ ↦ (1 : ℝ)) :=
    isBigOProb_of_nonneg_le (.of_forall fun m ω ↦
      ⟨norm_nonneg _, by
        simpa using norm_add_le
          ((bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω - popGramMat SigmaL SigmaF)
          (popGramMat SigmaL SigmaF)⟩)
      (isBigOProb_add_same (isBigOProb_of_rate_nonneg_le (M := 2) two_pos
        (((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
          fun m ⟨hmT, hmN⟩ ↦ ⟨by positivity, by
            have := rpow_neg_half_le_one hmN; have := rpow_neg_half_le_one hmT; linarith⟩) hDelta)
        (isBigOProb_const_bound (X := fun _ _ ↦ ‖popGramMat SigmaL SigmaF‖)
          (M := ‖popGramMat SigmaL SigmaF‖) (norm_nonneg _)
          (.of_forall fun _ _ ↦ by rw [abs_of_nonneg (norm_nonneg _)])))
  have hsum : IsBigOProb μ l
      (fun m ω ↦ (K : ℝ) * ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω‖ + 1)
      (fun _ ↦ (1 : ℝ)) :=
    isBigOProb_add_same (isBigOProb_const_mul (K : ℝ) hDelta_bd)
      (isBigOProb_const_bound (X := fun _ _ ↦ (1 : ℝ)) (M := 1) zero_le_one
        (.of_forall fun _ _ ↦ by simp))
  refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦ ⟨norm_nonneg _, ?_⟩) hsum
  have hsq_le : ‖bNormMat M (N m) (T m) ω‖ ^ 2 ≤
      (K : ℝ) * ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω‖ := by
    rw [frobenius_norm_sq_eq, Finset.sum_comm]
    have hdiag : ∀ k : Fin K, ∑ t : Fin (T m), (bNormMat M (N m) (T m) ω t k) ^ 2 ≤
        ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω‖ := fun k ↦ by
      have hent : ((bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω) k k =
          ∑ t : Fin (T m), (bNormMat M (N m) (T m) ω t k) ^ 2 := by simp [Matrix.mul_apply, sq]
      rw [← hent]; exact (le_abs_self _).trans (abs_entry_le_frobenius_norm _ k k)
    exact (Finset.sum_le_sum fun k _ ↦ hdiag k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  nlinarith [sq_nonneg (‖bNormMat M (N m) (T m) ω‖ - 1)]

private lemma Wstar_commutator_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0) (v0 : Fin K → ℝ)
    (hV_diff : IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        ‖pcaEigMat (M.obs (N m) (T m) ω) K hKT - limitEigMat v0‖ else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ))))
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) :
    let rA1 : ι → ℝ := fun m ↦
      (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))
    let Wstar : ι → Ω → Matrix (Fin K) (Fin K) ℝ := fun m ω ↦
      (bNormMat M (N m) (T m) ω)ᵀ * (((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω)
    IsBigOProb μ l (fun m ω ↦ if K ≤ T m then ‖Wstar m ω‖ else 0) (fun _ ↦ (1 : ℝ)) ∧
    IsBigOProb μ l
      (fun m ω ↦ if K ≤ T m then
        ‖popGramMat SigmaL SigmaF * Wstar m ω - Wstar m ω * limitEigMat v0‖ else 0) rA1 := by
  intro rA1 Wstar
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  have hB_bd := bNormMat_frobenius_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF
    gProj deltaEps hA1 hF_mean
  have hW_bd : IsBigOProb μ l (fun m ω ↦ if K ≤ T m then ‖Wstar m ω‖ else 0) (fun _ ↦ (1 : ℝ)) := by
    refine isBigOProb_of_nonneg_le ?_ (isBigOProb_const_mul (Real.sqrt K) hB_bd)
    filter_upwards [hFhat, hT_lim.eventually_ge_atTop 1] with m ⟨hKT, hmF⟩ hmT ω
    refine ⟨by simp only [hKT, ↓reduceIte]; positivity, ?_⟩
    simp only [hKT, ↓reduceIte, Wstar]
    calc ‖(bNormMat M (N m) (T m) ω)ᵀ * (((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω)‖
        ≤ ‖(bNormMat M (N m) (T m) ω)ᵀ‖ * ‖((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω‖ :=
          Matrix.frobenius_norm_mul _ _
      _ = Real.sqrt K * ‖bNormMat M (N m) (T m) ω‖ := by
          rw [frobenius_norm_transpose, scaled_pcaFactors_frobenius hmT (hmF ω), mul_comm]
  refine ⟨hW_bd, ?_⟩
  have hDelta_rA1 : IsBigOProb μ l
      (fun m ω ↦ ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω -
        popGramMat SigmaL SigmaF‖) rA1 :=
    isBigOProb_of_rate_nonneg_le (M := 1) one_pos ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦
      ⟨by positivity, by
        have hTr := Real.one_le_rpow (by exact_mod_cast hmT : (1 : ℝ) ≤ T m)
          (one_div_nonneg.mpr hd_pos.le)
        rw [one_mul]; exact add_le_add (le_mul_of_one_le_left (by positivity) hTr) le_rfl⟩)
      (deltaNT_sub_popGramMat_isBigOProb hT_lim hN_lim hA1 hF_mean)
  have hgram := gram_sub_omega1_isBigOProb hT_lim hN_lim hA1
  have ht1 : IsBigOProb μ l
      (fun m ω ↦ ‖(bNormMat M (N m) (T m) ω)ᵀ * bNormMat M (N m) (T m) ω -
        popGramMat SigmaL SigmaF‖ * (if K ≤ T m then ‖Wstar m ω‖ else 0)) rA1 := by
    simpa only [mul_one] using isBigOProb_mul hDelta_rA1 hW_bd
  have ht2 : IsBigOProb μ l
      (fun m ω ↦ Real.sqrt K * ‖bNormMat M (N m) (T m) ω‖ *
        Matrix.spectralNorm (pcaSampleGram (M.obs (N m) (T m) ω) - omega1Mat M (N m) (T m) ω))
      rA1 := by
    simpa only [one_mul, mul_assoc] using
      isBigOProb_const_mul (Real.sqrt K) (isBigOProb_mul hB_bd hgram)
  have ht3 : IsBigOProb μ l
      (fun m ω ↦ (if K ≤ T m then ‖Wstar m ω‖ else 0) *
        (if hKT : K ≤ T m then ‖pcaEigMat (M.obs (N m) (T m) ω) K hKT - limitEigMat v0‖ else 0))
      rA1 := by
    simpa only [one_mul] using isBigOProb_mul hW_bd hV_diff
  refine isBigOProb_of_nonneg_le ?_ (isBigOProb_add_same (isBigOProb_add_same ht1 ht2) ht3)
  filter_upwards [hFhat, hT_lim.eventually_ge_atTop 1] with m ⟨hKT, hmF⟩ hmT ω
  refine ⟨by simp only [hKT, ↓reduceIte]; positivity, ?_⟩
  simp only [hKT, ↓reduceDIte]
  let B := bNormMat M (N m) (T m) ω
  let Q := ((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω
  let E := pcaSampleGram (M.obs (N m) (T m) ω) - omega1Mat M (N m) (T m) ω
  let VNT := pcaEigMat (M.obs (N m) (T m) ω) K hKT
  have hPQ : pcaSampleGram (M.obs (N m) (T m) ω) * Q = Q * VNT := by
    have hF := hmF ω; rw [isPCAFactors_def, isRawPCAFactors_def] at hF
    dsimp only [Q, VNT]; rw [Matrix.mul_smul, hF.1.1, Matrix.smul_mul]
  have hmid : (Bᵀ * B) * Wstar m ω - Wstar m ω * VNT = -(Bᵀ * E * Q) := by
    calc (Bᵀ * B) * (Bᵀ * Q) - (Bᵀ * Q) * VNT
        = Bᵀ * ((B * Bᵀ) * Q - Q * VNT) := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = Bᵀ * (omega1Mat M (N m) (T m) ω * Q - pcaSampleGram (M.obs (N m) (T m) ω) * Q) := by
          rw [← omega1Mat_eq_bNormMat_mul_transpose, hPQ]
      _ = -(Bᵀ * E * Q) := by
          dsimp only [E]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hdecomp : popGramMat SigmaL SigmaF * Wstar m ω - Wstar m ω * limitEigMat v0 =
      (popGramMat SigmaL SigmaF - Bᵀ * B) * Wstar m ω + -(Bᵀ * E * Q) +
        Wstar m ω * (VNT - limitEigMat v0) := by
    rw [← hmid]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hBEQ : ‖-(Bᵀ * E * Q)‖ ≤ Real.sqrt K * ‖B‖ * Matrix.spectralNorm E := by
    rw [norm_neg, Matrix.mul_assoc]
    calc ‖Bᵀ * (E * Q)‖ ≤ ‖Bᵀ‖ * ‖E * Q‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖Bᵀ‖ * (Matrix.spectralNorm E * ‖Q‖) :=
          mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_spectralNorm_mul_frobenius E Q)
            (norm_nonneg _)
      _ = Real.sqrt K * ‖B‖ * Matrix.spectralNorm E := by
          rw [frobenius_norm_transpose, scaled_pcaFactors_frobenius hmT (hmF ω)]; ring
  rw [hdecomp]
  calc ‖(popGramMat SigmaL SigmaF - Bᵀ * B) * Wstar m ω + -(Bᵀ * E * Q) +
          Wstar m ω * (VNT - limitEigMat v0)‖
      ≤ ‖(popGramMat SigmaL SigmaF - Bᵀ * B) * Wstar m ω‖ + ‖-(Bᵀ * E * Q)‖ +
          ‖Wstar m ω * (VNT - limitEigMat v0)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖popGramMat SigmaL SigmaF - Bᵀ * B‖ * ‖Wstar m ω‖ +
          Real.sqrt K * ‖B‖ * Matrix.spectralNorm E + ‖Wstar m ω‖ * ‖VNT - limitEigMat v0‖ :=
        add_le_add (add_le_add (Matrix.frobenius_norm_mul _ _) hBEQ)
          (Matrix.frobenius_norm_mul _ _)
    _ = ‖Bᵀ * B - popGramMat SigmaL SigmaF‖ * ‖Wstar m ω‖ +
          Real.sqrt K * ‖B‖ * Matrix.spectralNorm E + ‖Wstar m ω‖ * ‖VNT - limitEigMat v0‖ := by
        rw [norm_sub_rev (popGramMat SigmaL SigmaF) (Bᵀ * B)]

private lemma VNT_inv_sub_invV0_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    {K : ℕ} (M : ApproxFactorProcess Ω K) {deltaEps : ℝ} (v0 : Fin K → ℝ)
    (E : ι → Set Ω) (vMin : ℝ) (hvMin : 0 < vMin)
    (hE_prob : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, μ.real (E m)ᶜ < ε)
    (hE_lb : ∀ m, ∀ ω ∈ E m, ∀ hKT : K ≤ T m, ∀ k : Fin K,
      vMin / 2 ≤ sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))
    (hv0_lb : ∀ k : Fin K, vMin ≤ v0 k)
    (hEigDiff : ∀ k : Fin K, IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹ -
          Matrix.diagonal (fun k ↦ (v0 k)⁻¹)‖ else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  refine isBigOProb_of_good_nonneg_le E hE_prob ?_
    (isBigOProb_const_mul (2 / vMin ^ 2)
      (isBigOProb_finset_sum Finset.univ fun k _ ↦
        isBigOProb_of_abs_le (.of_forall fun _ _ ↦ by rw [abs_abs]) (hEigDiff k)))
  refine .of_forall fun m ω hω ↦
    ⟨by split_ifs <;> [exact norm_nonneg _; exact le_rfl], ?_⟩
  split_ifs with hKT
  · have hnorm_le : ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹ -
        Matrix.diagonal (fun k ↦ (v0 k)⁻¹)‖ ≤
        ∑ k : Fin K, |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹| := by
      refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
      have hinv_diag : (Matrix.diagonal fun k : Fin K ↦
          sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ =
          Matrix.diagonal (fun k ↦ (sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹) :=
        Matrix.inv_eq_right_inv (by
          ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with hij
          · subst hij; exact mul_inv_cancel₀ (by linarith [hE_lb m ω hω hKT i])
          · rfl)
      rw [pcaEigMat_def, hinv_diag, Matrix.diagonal_sub, frobenius_norm_diagonal_sq]
      calc ∑ k : Fin K,
            ((sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹) ^ 2
          = ∑ k : Fin K,
              |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹| ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ (sq_abs _).symm
        _ ≤ (∑ k : Fin K,
              |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
              (f := fun k ↦
                |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹|)
              (fun _ _ ↦ abs_nonneg _)
    have hterm : ∀ k : Fin K,
        |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹| ≤
          (2 / vMin ^ 2) * |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| :=
      fun k ↦ by
        have hk_eig := hE_lb m ω hω hKT k
        have hk_v0 := hv0_lb k
        have hpos1 : 0 < sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) := by linarith
        have hpos2 : 0 < v0 k := lt_of_lt_of_le hvMin hk_v0
        rw [inv_sub_inv hpos1.ne' hpos2.ne', abs_div, abs_sub_comm,
          abs_of_pos (mul_pos hpos1 hpos2), div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hmul : vMin ^ 2 / 2 ≤
            sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) * v0 k :=
          (by ring : vMin ^ 2 / 2 = (vMin / 2) * vMin).trans_le
            (mul_le_mul hk_eig hk_v0 hvMin.le hpos1.le)
        exact (inv_anti₀ (by positivity) hmul).trans_eq (by rw [inv_div])
    calc ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹ - Matrix.diagonal (fun k ↦ (v0 k)⁻¹)‖
        ≤ ∑ k : Fin K, |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ - (v0 k)⁻¹| :=
          hnorm_le
      _ ≤ ∑ k : Fin K,
            (2 / vMin ^ 2) * |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (2 / vMin ^ 2) *
            ∑ k : Fin K, |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| := by
          rw [← Finset.mul_sum]
  · simp

private lemma WstarT_sub_sign_sqrtV0_U0T_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ)))
    (v0 : Fin K → ℝ) (U0 : Matrix (Fin K) (Fin K) ℝ) (hU0_mul_T : U0 * U0ᵀ = 1)
    (hEig : U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0)
    (hv0_ne : ∀ i j : Fin K, i ≠ j → v0 i ≠ v0 j) (hv0_pos : ∀ i : Fin K, 0 < v0 i)
    (hV_diff : IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        ‖pcaEigMat (M.obs (N m) (T m) ω) K hKT - limitEigMat v0‖ else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ))))
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω))
    (hW_comm : IsBigOProb μ l
      (fun m ω ↦ if K ≤ T m then
        ‖popGramMat SigmaL SigmaF *
            ((bNormMat M (N m) (T m) ω)ᵀ * (((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω)) -
          ((bNormMat M (N m) (T m) ω)ᵀ * (((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω)) *
            limitEigMat v0‖ else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    let rA1 : ι → ℝ := fun m ↦
      (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))
    let Wstar : ι → Ω → Matrix (Fin K) (Fin K) ℝ := fun m ω ↦
      (bNormMat M (N m) (T m) ω)ᵀ * (((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω)
    let s : ι → Ω → Fin K → ℝ := fun m ω j ↦
      if 0 ≤ (U0ᵀ * Wstar m ω) j j then 1 else -1
    IsBigOProb μ l
      (fun m ω ↦ if K ≤ T m then
        ‖(Wstar m ω)ᵀ - Matrix.diagonal (s m ω) *
          Matrix.diagonal (fun j ↦ Real.sqrt (v0 j)) * U0ᵀ‖
        else 0) rA1 := by
  classical
  intro rA1 Wstar s
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  let A : ι → Ω → Matrix (Fin K) (Fin K) ℝ := fun m ω ↦ U0ᵀ * Wstar m ω
  have hcomm_A : IsBigOProb μ l
      (fun m ω ↦ if K ≤ T m then ‖limitEigMat v0 * A m ω - A m ω * limitEigMat v0‖ else 0) rA1 := by
    refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦
      ⟨by split_ifs <;> [exact norm_nonneg _; exact le_rfl], ?_⟩)
      (isBigOProb_const_mul ‖U0ᵀ‖ hW_comm)
    split_ifs
    · have hV0U : limitEigMat v0 * U0ᵀ = U0ᵀ * popGramMat SigmaL SigmaF := by
        calc limitEigMat v0 * U0ᵀ
            = (U0ᵀ * popGramMat SigmaL SigmaF * U0) * U0ᵀ := by rw [hEig]
          _ = U0ᵀ * popGramMat SigmaL SigmaF * (U0 * U0ᵀ) := by simp only [Matrix.mul_assoc]
          _ = U0ᵀ * popGramMat SigmaL SigmaF := by rw [hU0_mul_T, Matrix.mul_one]
      have hmul : limitEigMat v0 * A m ω - A m ω * limitEigMat v0 =
          U0ᵀ * (popGramMat SigmaL SigmaF * Wstar m ω - Wstar m ω * limitEigMat v0) := by
        calc limitEigMat v0 * (U0ᵀ * Wstar m ω) - (U0ᵀ * Wstar m ω) * limitEigMat v0
            = (limitEigMat v0 * U0ᵀ) * Wstar m ω - U0ᵀ * (Wstar m ω * limitEigMat v0) := by
              simp only [Matrix.mul_assoc]
          _ = U0ᵀ * (popGramMat SigmaL SigmaF * Wstar m ω - Wstar m ω * limitEigMat v0) := by
              rw [hV0U, Matrix.mul_sub, Matrix.mul_assoc]
      rw [hmul]; exact Matrix.frobenius_norm_mul _ _
    · simp
  have hoffDiag : ∀ i j : Fin K, i ≠ j →
      IsBigOProb μ l (fun m ω ↦ if K ≤ T m then A m ω i j else 0) rA1 := fun i j hij ↦ by
    have hgap_ne : v0 i - v0 j ≠ 0 := sub_ne_zero.mpr (hv0_ne i j hij)
    refine isBigOProb_of_abs_le (.of_forall fun m ω ↦ ?_)
      (isBigOProb_const_mul |v0 i - v0 j|⁻¹ hcomm_A)
    split_ifs
    · have hent : (limitEigMat v0 * A m ω - A m ω * limitEigMat v0) i j =
          (v0 i - v0 j) * A m ω i j := by
        simp [limitEigMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      have habs : |v0 i - v0 j| * |A m ω i j| ≤
          ‖limitEigMat v0 * A m ω - A m ω * limitEigMat v0‖ := by
        rw [← abs_mul, ← hent]; exact abs_entry_le_frobenius_norm _ i j
      rw [← inv_mul_cancel_left₀ (abs_ne_zero.mpr hgap_ne) |A m ω i j|]
      exact (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (abs_nonneg _))).trans
        (le_abs_self _)
    · simp
  have hrA1_sq : ∀ᶠ m in l, 0 ≤ (rA1 m) ^ 2 ∧ (rA1 m) ^ 2 ≤ 1 * rA1 m := by
    refine (tendsto_rA1_zero hT_lim hN_lim hd_pos hRate1 |>.eventually_le_const
      zero_lt_one).mono fun m hm ↦ ⟨sq_nonneg _, ?_⟩
    rw [one_mul, sq]; exact mul_le_of_le_one_left (by positivity) hm
  have hoffDiag_sq : ∀ i j : Fin K, i ≠ j →
      IsBigOProb μ l (fun m ω ↦ if K ≤ T m then (A m ω i j) ^ 2 else 0) rA1 := fun i j hij ↦ by
    have hsq := isBigOProb_pow_two (hoffDiag i j hij)
    have heq : (fun m ω ↦ (if K ≤ T m then A m ω i j else 0) ^ 2) =
        fun m ω ↦ if K ≤ T m then (A m ω i j) ^ 2 else 0 := by
      ext m ω; split_ifs <;> simp
    rw [heq] at hsq
    exact isBigOProb_of_rate_nonneg_le (M := 1) one_pos hrA1_sq hsq
  have hAtA : IsBigOProb μ l
      (fun m ω ↦ if K ≤ T m then ‖(A m ω)ᵀ * A m ω - limitEigMat v0‖ else 0) rA1 := by
    have hgram := gram_sub_omega1_isBigOProb hT_lim hN_lim hA1
    refine isBigOProb_of_nonneg_le ?_
      (isBigOProb_add_same hV_diff (isBigOProb_const_mul (K : ℝ) hgram))
    filter_upwards [hFhat, hT_lim.eventually_ge_atTop 1] with m ⟨hKT, hmF⟩ hmT ω
    refine ⟨by simp only [hKT, ↓reduceIte]; positivity, ?_⟩
    simp only [hKT, ↓reduceDIte]
    let Q := ((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω
    let B := bNormMat M (N m) (T m) ω
    let E := pcaSampleGram (M.obs (N m) (T m) ω) - omega1Mat M (N m) (T m) ω
    let VNT := pcaEigMat (M.obs (N m) (T m) ω) K hKT
    have hQ_norm : ‖Q‖ = Real.sqrt K := scaled_pcaFactors_frobenius hmT (hmF ω)
    have hQtQ : Qᵀ * Q = 1 := scaled_pcaFactors_transpose_mul_self hmT (hmF ω)
    have hPQ : pcaSampleGram (M.obs (N m) (T m) ω) * Q = Q * VNT := by
      have hF := hmF ω; rw [isPCAFactors_def, isRawPCAFactors_def] at hF
      dsimp only [Q, VNT]; rw [Matrix.mul_smul, hF.1.1, Matrix.smul_mul]
    have hE_eq : omega1Mat M (N m) (T m) ω = pcaSampleGram (M.obs (N m) (T m) ω) - E := by
      dsimp only [E]; abel
    have hAtA_eq : (A m ω)ᵀ * A m ω = VNT - Qᵀ * E * Q := by
      calc (A m ω)ᵀ * A m ω
          = (Wstar m ω)ᵀ * (U0 * U0ᵀ) * Wstar m ω := by
            dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]
        _ = (Bᵀ * Q)ᵀ * (Bᵀ * Q) := by rw [hU0_mul_T, Matrix.mul_one]
        _ = Qᵀ * (B * Bᵀ) * Q := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * (pcaSampleGram (M.obs (N m) (T m) ω) - E) * Q := by
            rw [← omega1Mat_eq_bNormMat_mul_transpose, hE_eq]
        _ = Qᵀ * (pcaSampleGram (M.obs (N m) (T m) ω) * Q) - Qᵀ * E * Q := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = VNT - Qᵀ * E * Q := by rw [hPQ, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    have hQEQ : ‖Qᵀ * E * Q‖ ≤ (K : ℝ) * Matrix.spectralNorm E := by
      rw [Matrix.mul_assoc]
      calc ‖Qᵀ * (E * Q)‖ ≤ ‖Qᵀ‖ * ‖E * Q‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ ‖Qᵀ‖ * (Matrix.spectralNorm E * ‖Q‖) :=
            mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_spectralNorm_mul_frobenius E Q)
              (norm_nonneg _)
        _ = (K : ℝ) * Matrix.spectralNorm E := by
            rw [frobenius_norm_transpose, hQ_norm, mul_comm (Matrix.spectralNorm E) (Real.sqrt K),
              ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    rw [hAtA_eq, sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hQEQ)
  have hdiag_sq : ∀ j : Fin K,
      IsBigOProb μ l (fun m ω ↦ if K ≤ T m then (A m ω j j) ^ 2 - v0 j else 0) rA1 :=
    fun j ↦ by
      have hsum_off := isBigOProb_finset_sum (Finset.univ.erase j) fun i hi ↦
        hoffDiag_sq i j (Finset.ne_of_mem_erase hi)
      refine isBigOProb_of_abs_le (.of_forall fun m ω ↦ ?_) (isBigOProb_add_same hAtA hsum_off)
      split_ifs
      · have hent : ((A m ω)ᵀ * A m ω - limitEigMat v0) j j =
            ((A m ω j j) ^ 2 - v0 j) + ∑ i ∈ Finset.univ.erase j, (A m ω i j) ^ 2 := by
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            limitEigMat_def, Matrix.diagonal_apply_eq, ← sq]
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (A m ω i j) ^ 2) (Finset.mem_univ j)]
          ring
        have hsub_eq : (A m ω j j) ^ 2 - v0 j =
            ((A m ω)ᵀ * A m ω - limitEigMat v0) j j -
              ∑ i ∈ Finset.univ.erase j, (A m ω i j) ^ 2 := by linarith
        rw [hsub_eq]
        refine ((abs_sub _ _).trans (add_le_add (abs_entry_le_frobenius_norm _ j j)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            le_of_eq (abs_of_nonneg (sq_nonneg (A m ω i j))))))).trans (le_abs_self _)
      · simp
  have hdiag_sign : ∀ j : Fin K,
      IsBigOProb μ l
        (fun m ω ↦ if K ≤ T m then A m ω j j - s m ω j * Real.sqrt (v0 j) else 0) rA1 :=
    fun j ↦ by
      have hsqrt_pos : 0 < Real.sqrt (v0 j) := Real.sqrt_pos.mpr (hv0_pos j)
      have hsq_v : Real.sqrt (v0 j) ^ 2 = v0 j := Real.sq_sqrt (hv0_pos j).le
      refine isBigOProb_of_abs_le (.of_forall fun m ω ↦ ?_)
        (isBigOProb_const_mul (Real.sqrt (v0 j))⁻¹ (hdiag_sq j))
      split_ifs
      · have hmul_le : Real.sqrt (v0 j) * |A m ω j j - s m ω j * Real.sqrt (v0 j)| ≤
            |(A m ω j j) ^ 2 - v0 j| := by
          dsimp only [s, A]
          by_cases h0 : 0 ≤ (U0ᵀ * Wstar m ω) j j
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), one_mul]
            have hdiff : ((U0ᵀ * Wstar m ω) j j) ^ 2 - v0 j =
                ((U0ᵀ * Wstar m ω) j j + Real.sqrt (v0 j)) *
                  ((U0ᵀ * Wstar m ω) j j - Real.sqrt (v0 j)) := by
              calc ((U0ᵀ * Wstar m ω) j j) ^ 2 - v0 j
                  = ((U0ᵀ * Wstar m ω) j j) ^ 2 - Real.sqrt (v0 j) ^ 2 := by rw [hsq_v]
                _ = _ := by ring
            rw [hdiff, abs_mul]
            have hle : Real.sqrt (v0 j) ≤ |(U0ᵀ * Wstar m ω) j j + Real.sqrt (v0 j)| :=
              (by linarith : Real.sqrt (v0 j) ≤
                (U0ᵀ * Wstar m ω) j j + Real.sqrt (v0 j)).trans (le_abs_self _)
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          · push Not at h0
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr h0)), neg_one_mul]
            have hsub_pos : (U0ᵀ * Wstar m ω) j j - -(Real.sqrt (v0 j)) =
                Real.sqrt (v0 j) - -(U0ᵀ * Wstar m ω) j j := by ring
            have hdiff : ((U0ᵀ * Wstar m ω) j j) ^ 2 - v0 j =
                -((Real.sqrt (v0 j) + -(U0ᵀ * Wstar m ω) j j) *
                  (Real.sqrt (v0 j) - -(U0ᵀ * Wstar m ω) j j)) := by
              calc ((U0ᵀ * Wstar m ω) j j) ^ 2 - v0 j
                  = ((U0ᵀ * Wstar m ω) j j) ^ 2 - Real.sqrt (v0 j) ^ 2 := by rw [hsq_v]
                _ = _ := by ring
            rw [hsub_pos, hdiff, abs_neg, abs_mul]
            have hle : Real.sqrt (v0 j) ≤ |Real.sqrt (v0 j) + -(U0ᵀ * Wstar m ω) j j| :=
              (by linarith : Real.sqrt (v0 j) ≤
                Real.sqrt (v0 j) + -(U0ᵀ * Wstar m ω) j j).trans (le_abs_self _)
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        calc |A m ω j j - s m ω j * Real.sqrt (v0 j)|
            = (Real.sqrt (v0 j))⁻¹ *
                (Real.sqrt (v0 j) * |A m ω j j - s m ω j * Real.sqrt (v0 j)|) :=
              (inv_mul_cancel_left₀ hsqrt_pos.ne' _).symm
          _ ≤ (Real.sqrt (v0 j))⁻¹ * |(A m ω j j) ^ 2 - v0 j| :=
              mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hsqrt_pos.le)
          _ = |(Real.sqrt (v0 j))⁻¹ * ((A m ω j j) ^ 2 - v0 j)| := by
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      · simp
  let sqrtV0 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (v0 j))
  have hA_sub : IsBigOProb μ l
      (fun m ω ↦ if K ≤ T m then ‖A m ω - Matrix.diagonal (s m ω) * sqrtV0‖ else 0) rA1 := by
    let entryBd : Fin K → Fin K → ι → Ω → ℝ := fun i j m ω ↦
      if i = j then |if K ≤ T m then A m ω j j - s m ω j * Real.sqrt (v0 j) else 0|
      else |if K ≤ T m then A m ω i j else 0|
    have hentry_bigO : ∀ i j : Fin K, IsBigOProb μ l (entryBd i j) rA1 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simpa [entryBd] using isBigOProb_of_abs_le (.of_forall fun _ _ ↦ by rw [abs_abs])
          (hdiag_sign i)
      · simpa [entryBd, hij] using isBigOProb_of_abs_le (.of_forall fun _ _ ↦ by rw [abs_abs])
          (hoffDiag i j hij)
    refine isBigOProb_of_abs_le (.of_forall fun m ω ↦ ?_)
      (isBigOProb_finset_sum Finset.univ fun i _ ↦
        isBigOProb_finset_sum Finset.univ fun j _ ↦ hentry_bigO i j)
    split_ifs with hKT
    · have hsum : ‖A m ω - Matrix.diagonal (s m ω) * sqrtV0‖ ≤
          ∑ i : Fin K, ∑ j : Fin K, entryBd i j m ω := by
        refine (frobenius_norm_le_sum_abs_entries _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ ?_)
        simp only [Matrix.sub_apply, sqrtV0, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
          entryBd]
        split_ifs with hij
        · subst hij; exact le_rfl
        · simp only [sub_zero, le_rfl]
      rw [abs_of_nonneg (norm_nonneg _)]
      exact hsum.trans (le_abs_self _)
    · simp
  refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦
    ⟨by split_ifs <;> [exact norm_nonneg _; exact le_rfl], ?_⟩)
    (isBigOProb_const_mul ‖U0ᵀ‖ hA_sub)
  split_ifs
  · have hW_eq : (Wstar m ω)ᵀ = (A m ω)ᵀ * U0ᵀ := by
      calc (Wstar m ω)ᵀ = ((U0 * U0ᵀ) * Wstar m ω)ᵀ := by rw [hU0_mul_T, Matrix.one_mul]
        _ = (U0 * A m ω)ᵀ := by simp only [A, Matrix.mul_assoc]
        _ = (A m ω)ᵀ * U0ᵀ := Matrix.transpose_mul _ _
    have hD_sym : (Matrix.diagonal (s m ω) * sqrtV0)ᵀ = Matrix.diagonal (s m ω) * sqrtV0 := by
      dsimp only [sqrtV0]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
    have hsub_eq : (Wstar m ω)ᵀ - Matrix.diagonal (s m ω) * sqrtV0 * U0ᵀ =
        (A m ω - Matrix.diagonal (s m ω) * sqrtV0)ᵀ * U0ᵀ := by
      rw [hW_eq, ← Matrix.sub_mul, Matrix.transpose_sub, hD_sym]
    rw [hsub_eq, mul_comm ‖U0ᵀ‖,
      ← frobenius_norm_transpose (A m ω - Matrix.diagonal (s m ω) * sqrtV0)]
    exact Matrix.frobenius_norm_mul _ _
  · simp

/-- Repaired rotation-matrix consistency (`Proposition 1` eq. `(4.3)`, `MainScript-July.tex`
L530–532): there exists a diagonal sign matrix `S_{NT} m ω = Matrix.diagonal (s m ω)` with
entries `s m ω k ∈ {1, -1}` such that
`‖R_{NT} - S_{NT} R_0‖_op = O_P(T^{-1/2} + T^{2/δ_ε} N^{-1/2})`.
The paper's upper rate condition `N ≪ exp(T^{1/5})` is not required. -/
theorem prop1_eq4_3_repaired {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ)))
    (v0 : Fin K → ℝ) (U0 : Matrix (Fin K) (Fin K) ℝ)
    (hU0_orth : U0ᵀ * U0 = 1) (hv0_anti : Antitone v0)
    (hEig : U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0)
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) :
    ∃ SNT : ι → Ω → Matrix (Fin K) (Fin K) ℝ,
      (∀ m ω, ∃ s : Fin K → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ SNT m ω = Matrix.diagonal s) ∧
      IsBigOProb μ l
        (fun m ω ↦
          if hKT : K ≤ T m then
            Matrix.spectralNorm
              (rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
                (M.factorMat (T m) ω) M.loadings -
                SNT m ω * rotMatrix0 SigmaL v0 U0)
          else 0)
        (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  by_cases hK : K = 0
  · subst hK
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ ⟨fun _ ↦ 1, fun k ↦ k.elim0, by ext i; exact i.elim0⟩,
      isBigOProb_of_det_le le_rfl (.of_forall fun m ω ↦ ?_)⟩
    split_ifs
    · rw [sub_eq_zero.mpr (Subsingleton.elim _ _), Matrix.spectralNorm_zero, abs_zero, zero_mul]
    · simp
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
    have hHerm := isHermitian_popGramMat (SigmaL := SigmaL) hA1.sigmaF_posDef.isHermitian
    obtain ⟨hU0_mul_T, hv0_eq, hv0_ne, hv0_pos⟩ := sortedEigenDecomp_of_orth_conj
      hA1.sigmaL_posDef hA1.sigmaF_posDef hHerm (hA1.pop_eigs_distinct hHerm)
      v0 U0 hU0_orth hv0_anti hEig
    have hA1_rep := (lemmaA1_repaired μ l T N hT_lim hN_lim M SigmaL SigmaF gProj
      deltaEps hA1 hF_mean hHerm).1
    have hEigDiff : ∀ k : Fin K, IsBigOProb μ l
        (fun m ω ↦ if hKT : K ≤ T m then
          sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0)
        (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (-(1 / 2 : ℝ))) := fun k ↦ by
      simpa only [hv0_eq k] using hA1_rep k
    obtain ⟨hvMin_pos, hvMin_le, hE_prob⟩ := pcaEigMat_good_event μ l T N hT_lim hN_lim hK_pos
      M hd_pos hRate1 v0 hv0_pos hEigDiff
    let vMin : ℝ := Finset.univ.inf' ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩ v0
    let E : ι → Set Ω := fun m ↦ {ω : Ω | ∀ hKT : K ≤ T m, ∀ k : Fin K,
      |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| ≤ vMin / 2}
    have hE_lb : ∀ m, ∀ ω ∈ E m, ∀ hKT : K ≤ T m, ∀ k : Fin K,
        vMin / 2 ≤ sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) :=
      fun m ω hω hKT k ↦ by linarith [(abs_le.mp (hω hKT k)).1, hvMin_le k]
    let Wstar : ι → Ω → Matrix (Fin K) (Fin K) ℝ := fun m ω ↦
      (bNormMat M (N m) (T m) ω)ᵀ * (((Real.sqrt (T m : ℝ))⁻¹) • Fhat m ω)
    let s : ι → Ω → Fin K → ℝ := fun m ω j ↦
      if 0 ≤ (U0ᵀ * Wstar m ω) j j then 1 else -1
    let SNT : ι → Ω → Matrix (Fin K) (Fin K) ℝ := fun m ω ↦ Matrix.diagonal (s m ω)
    refine ⟨SNT, fun m ω ↦ ⟨s m ω, fun k ↦ ?_, rfl⟩, ?_⟩
    · dsimp only [s]; split_ifs <;> simp
    · let rA1 : ι → ℝ := fun m ↦
        (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ))
      have hV_diff := VNT_sub_V0_frobenius_isBigOProb μ l T N M v0 hEigDiff
      obtain ⟨hW_bd, hW_comm⟩ := Wstar_commutator_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF
        gProj deltaEps hA1 hF_mean v0 hV_diff Fhat hFhat
      have hVinv_diff := VNT_inv_sub_invV0_frobenius_isBigOProb μ l T N M v0 E vMin hvMin_pos
        hE_prob hE_lb hvMin_le hEigDiff
      have hWT_diff := WstarT_sub_sign_sqrtV0_U0T_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF
        gProj deltaEps hA1 hRate1 v0 U0 hU0_mul_T hEig hv0_ne hv0_pos hV_diff Fhat hFhat hW_comm
      obtain ⟨C_S, hC_S, hS_bd⟩ := covSqrt_sampleLoadingsCov_sub_bound hA1
      let S₀ := Matrix.covSqrt SigmaL
      let C_SN := C_S + ‖S₀‖
      have hSN_bd : ∀ N₀ : ℕ, 1 ≤ N₀ →
          ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀)‖ ≤ C_SN := fun N₀ hN₀ ↦ by
        calc ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀)‖
            ≤ ‖Matrix.covSqrt (sampleLoadingsCov M.loadings N₀) - S₀‖ + ‖S₀‖ := by
              simpa using norm_add_le (Matrix.covSqrt (sampleLoadingsCov M.loadings N₀) - S₀) S₀
          _ ≤ C_S * 1 + ‖S₀‖ :=
              add_le_add ((hS_bd N₀ hN₀).trans
                (mul_le_mul_of_nonneg_left (rpow_neg_half_le_one hN₀) hC_S)) le_rfl
          _ = C_SN := by ring
      let invV0 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ (v0 k)⁻¹)
      let sqrtV0 : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal (fun k ↦ Real.sqrt (v0 k))
      have ht1 : IsBigOProb μ l
          (fun m ω ↦ (if hKT : K ≤ T m then
            ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹ - invV0‖ else 0) *
            (if K ≤ T m then ‖Wstar m ω‖ else 0) * C_SN) rA1 := by
        simpa only [mul_one, mul_assoc] using
          isBigOProb_mul (isBigOProb_mul hVinv_diff hW_bd)
            (isBigOProb_const_bound (X := fun _ _ ↦ C_SN) (M := C_SN) (by positivity)
              (.of_forall fun _ _ ↦ by rw [abs_of_nonneg (by positivity)]))
      have ht2 : IsBigOProb μ l
          (fun m ω ↦ ‖invV0‖ * (if K ≤ T m then
            ‖(Wstar m ω)ᵀ - SNT m ω * sqrtV0 * U0ᵀ‖ else 0) * C_SN) rA1 := by
        simpa only [mul_one, mul_assoc] using
          isBigOProb_const_mul ‖invV0‖
            (isBigOProb_mul hWT_diff
              (isBigOProb_const_bound (X := fun _ _ ↦ C_SN) (M := C_SN) (by positivity)
                (.of_forall fun _ _ ↦ by rw [abs_of_nonneg (by positivity)])))
      have hS_diff_bigO : IsBigOProb μ l
          (fun m _ ↦ ‖Matrix.covSqrt (sampleLoadingsCov M.loadings (N m)) - S₀‖) rA1 :=
        isBigOProb_of_det_le hC_S (((hT_lim.eventually_ge_atTop 1).and
          (hN_lim.eventually_ge_atTop 1)).mono fun m ⟨hmT, hmN⟩ _ ↦ by
            have hTr := Real.one_le_rpow (by exact_mod_cast hmT : (1 : ℝ) ≤ T m)
              (one_div_nonneg.mpr hd_pos.le)
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by dsimp [rA1]; positivity)]
            calc ‖Matrix.covSqrt (sampleLoadingsCov M.loadings (N m)) - S₀‖
                ≤ C_S * (N m : ℝ) ^ (-(1 / 2 : ℝ)) := hS_bd (N m) hmN
              _ ≤ C_S * ((T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hTr) hC_S
              _ ≤ C_S * rA1 m :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC_S)
      have ht3 : IsBigOProb μ l
          (fun m ω ↦ ‖invV0‖ * (Real.sqrt K * ‖sqrtV0‖ * ‖U0ᵀ‖) *
            ‖Matrix.covSqrt (sampleLoadingsCov M.loadings (N m)) - S₀‖) rA1 := by
        simpa only [mul_assoc] using
          isBigOProb_const_mul (‖invV0‖ * (Real.sqrt K * ‖sqrtV0‖ * ‖U0ᵀ‖)) hS_diff_bigO
      have hfrob_rA1 : IsBigOProb μ l
          (fun m ω ↦ if hKT : K ≤ T m then
            ‖rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
              (M.factorMat (T m) ω) M.loadings - SNT m ω * rotMatrix0 SigmaL v0 U0‖ else 0)
          rA1 := by
        refine isBigOProb_of_nonneg_le ?_ (isBigOProb_add_same (isBigOProb_add_same ht1 ht2) ht3)
        filter_upwards [hT_lim.eventually_ge_atTop 1, hN_lim.eventually_ge_atTop 1]
          with m hmT hmN ω
        refine ⟨by split_ifs <;> [exact norm_nonneg _; exact le_rfl], ?_⟩
        split_ifs with hKT
        · have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
          let S_N := Matrix.covSqrt (sampleLoadingsCov M.loadings (N m))
          let VNT_inv := (pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹
          have hWT_eq : (Wstar m ω)ᵀ =
              (((T m : ℝ)⁻¹) • ((Fhat m ω)ᵀ * M.factorMat (T m) ω)) * S_N := by
            have hsqrt : (Real.sqrt (T m : ℝ))⁻¹ * (Real.sqrt (T m : ℝ))⁻¹ = (T m : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hT_pos.le]
            dsimp only [Wstar, S_N]
            rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul,
              bNormMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt, Matrix.smul_mul,
              Matrix.mul_assoc]
          have hRNT_eq : rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
              (M.factorMat (T m) ω) M.loadings = VNT_inv * (Wstar m ω)ᵀ * S_N := by
            rw [rotMatrixNT_def, hWT_eq]
            simp only [VNT_inv, S_N, Matrix.mul_assoc]
            congr 2; exact (posSemidef_sampleLoadingsCov M.loadings (N m)).covSqrt_mul_self.symm
          have hSR0_eq : SNT m ω * rotMatrix0 SigmaL v0 U0 =
              invV0 * (SNT m ω * sqrtV0 * U0ᵀ) * S₀ := by
            rw [rotMatrix0_def]
            simp only [invV0, SNT, sqrtV0, S₀, ← Matrix.mul_assoc]
            congr 2
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
              Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply]
            split_ifs with hij
            · subst hij
              have hpos : 0 < v0 i := hv0_pos i
              have hne : Real.sqrt (v0 i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              have hinv : (v0 i)⁻¹ * Real.sqrt (v0 i) = (Real.sqrt (v0 i))⁻¹ := by
                rw [inv_mul_eq_iff_eq_mul₀ hpos.ne', eq_mul_inv_iff_mul_eq₀ hne,
                  Real.mul_self_sqrt hpos.le]
              rw [mul_right_comm, hinv, mul_comm]
            · rfl
          have hdecomp : rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
              (M.factorMat (T m) ω) M.loadings - SNT m ω * rotMatrix0 SigmaL v0 U0 =
              (VNT_inv - invV0) * (Wstar m ω)ᵀ * S_N +
              invV0 * ((Wstar m ω)ᵀ - SNT m ω * sqrtV0 * U0ᵀ) * S_N +
              invV0 * (SNT m ω * sqrtV0 * U0ᵀ) * (S_N - S₀) := by
            rw [hRNT_eq, hSR0_eq]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
          have hSNT_norm : ‖SNT m ω‖ = Real.sqrt K := by
            refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
            rw [frobenius_norm_diagonal_sq, Real.sq_sqrt (Nat.cast_nonneg K)]
            have hterm : ∀ k : Fin K, (s m ω k) ^ 2 = 1 := fun k ↦ by
              dsimp only [s]; split_ifs <;> norm_num
            simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          have hmid_norm : ‖SNT m ω * sqrtV0 * U0ᵀ‖ ≤ Real.sqrt K * ‖sqrtV0‖ * ‖U0ᵀ‖ :=
            (frobenius_norm_mul₃ _ _ _).trans (by rw [hSNT_norm])
          have hSN_le := hSN_bd (N m) hmN
          rw [hdecomp]
          calc ‖(VNT_inv - invV0) * (Wstar m ω)ᵀ * S_N +
                  invV0 * ((Wstar m ω)ᵀ - SNT m ω * sqrtV0 * U0ᵀ) * S_N +
                  invV0 * (SNT m ω * sqrtV0 * U0ᵀ) * (S_N - S₀)‖
              ≤ ‖(VNT_inv - invV0) * (Wstar m ω)ᵀ * S_N‖ +
                  ‖invV0 * ((Wstar m ω)ᵀ - SNT m ω * sqrtV0 * U0ᵀ) * S_N‖ +
                  ‖invV0 * (SNT m ω * sqrtV0 * U0ᵀ) * (S_N - S₀)‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ ‖VNT_inv - invV0‖ * ‖(Wstar m ω)ᵀ‖ * ‖S_N‖ +
                  ‖invV0‖ * ‖(Wstar m ω)ᵀ - SNT m ω * sqrtV0 * U0ᵀ‖ * ‖S_N‖ +
                  ‖invV0‖ * ‖SNT m ω * sqrtV0 * U0ᵀ‖ * ‖S_N - S₀‖ :=
                add_le_add (add_le_add (frobenius_norm_mul₃ _ _ _) (frobenius_norm_mul₃ _ _ _))
                  (frobenius_norm_mul₃ _ _ _)
            _ ≤ ‖VNT_inv - invV0‖ * ‖Wstar m ω‖ * C_SN +
                  ‖invV0‖ * ‖(Wstar m ω)ᵀ - SNT m ω * sqrtV0 * U0ᵀ‖ * C_SN +
                  ‖invV0‖ * (Real.sqrt K * ‖sqrtV0‖ * ‖U0ᵀ‖) * ‖S_N - S₀‖ := by
                rw [frobenius_norm_transpose]; gcongr
        · simp only [zero_mul, mul_zero, zero_add]; positivity
      have hspec_rA1 : IsBigOProb μ l
          (fun m ω ↦ if hKT : K ≤ T m then
            Matrix.spectralNorm (rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
              (M.factorMat (T m) ω) M.loadings - SNT m ω * rotMatrix0 SigmaL v0 U0) else 0)
          rA1 :=
        isBigOProb_of_nonneg_le (.of_forall fun m ω ↦
          ⟨by split_ifs <;> [exact Matrix.spectralNorm_nonneg _; exact le_rfl], by
            split_ifs
            · exact Matrix.spectralNorm_le_frobenius_norm _
            · exact le_rfl⟩) hfrob_rA1
      exact isBigOProb_of_rate_nonneg_le (M := 1) one_pos
        (rA1_le_rate43_eventually hT_lim hd_pos) hspec_rA1

end Prop1Eq43

/-! ### 2. Proof of Repaired Uniform Factor Consistency `prop1_eq4_4_repaired` (`eq. (4.4)`) -/

section Prop1Eq44

/-- Repaired uniform consistency of PCA factor estimates (`Proposition 1` eq. `(4.4)`,
`MainScript-July.tex` L534–536): there exists a diagonal sign matrix
`S_{NT} m ω = Matrix.diagonal (s m ω)` with entries `s m ω k ∈ {1, -1}` such that
`max_{1 ≤ t ≤ T} ‖F̂_t - S_{NT} R_0 F_t‖ = O_P((log T)^{1/2} (T^{-1/2} + T^{2/δ_ε} N^{-1/2}))`.
The paper's upper rate condition `N ≪ exp(T^{1/5})` is not required. -/
theorem prop1_eq4_4_repaired {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ)))
    (v0 : Fin K → ℝ) (U0 : Matrix (Fin K) (Fin K) ℝ)
    (hU0_orth : U0ᵀ * U0 = 1) (hv0_anti : Antitone v0)
    (hEig : U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0)
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) :
    ∃ SNT : ι → Ω → Matrix (Fin K) (Fin K) ℝ,
      (∀ m ω, ∃ s : Fin K → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ SNT m ω = Matrix.diagonal s) ∧
      IsBigOProb μ l
        (fun m ω ↦
          if _hKT : K ≤ T m then
            let R0 := rotMatrix0 SigmaL v0 U0
            (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
              vecNorm (fun k ↦ Fhat m ω t k -
                ∑ j : Fin K, (SNT m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j)
          else 0)
        (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) *
          ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
            (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨SNT, hSNT_sign, hR_diff⟩ := prop1_eq4_3_repaired μ l T N hT_lim hN_lim M SigmaL SigmaF
    gProj deltaEps hA1 hF_mean hRate1 v0 U0 hU0_orth hv0_anti hEig Fhat hFhat
  refine ⟨SNT, hSNT_sign, ?_⟩
  have h42 := prop1_eq4_2 μ l T N hT_lim hN_lim M SigmaL SigmaF gProj deltaEps hA1
    hRate1 Fhat hFhat
  have h42_scaled := isBigOProb_of_rate_nonneg_le (M := 1) one_pos
    (rate42_le_rate44_eventually hT_lim) h42
  have hF_max := factorMat_max_vecNorm_isBigOProb μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1
  have hprod_raw : IsBigOProb μ l
      (fun m ω ↦ Real.sqrt K *
        (if hKT : K ≤ T m then
          Matrix.spectralNorm (rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
            (M.factorMat (T m) ω) M.loadings - SNT m ω * rotMatrix0 SigmaL v0 U0) else 0) *
        ((Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦ vecNorm (M.F ((t.1 : ℤ) + 1) ω)))
      (fun m ↦ ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (Real.log (T m : ℝ))) := by
    simpa only [mul_assoc] using isBigOProb_const_mul (Real.sqrt K) (isBigOProb_mul hR_diff hF_max)
  have hprod := isBigOProb_of_rate_nonneg_le (M := 1) one_pos
    (.of_forall fun m ↦ ⟨mul_nonneg
      (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (Real.sqrt_nonneg _), by rw [one_mul, mul_comm]⟩) hprod_raw
  refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦ ?_) (isBigOProb_add_same h42_scaled hprod)
  split_ifs with hKT
  · refine ⟨fold_max_zero_nonneg _ _, ?_⟩
    let RNT := rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω) (M.factorMat (T m) ω) M.loadings
    let R0 := rotMatrix0 SigmaL v0 U0
    let fDiff : Fin (T m) → ℝ := fun s ↦
      vecNorm (fun k ↦ Fhat m ω s k - ∑ j : Fin K, RNT k j * M.F ((s.1 : ℤ) + 1) ω j)
    refine (Finset.fold_max_le _).mpr ⟨add_nonneg (fold_max_zero_nonneg _ _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg _))
        (fold_max_zero_nonneg _ _)), fun t ht ↦ ?_⟩
    have hsplit : (fun k : Fin K ↦ Fhat m ω t k -
        ∑ j : Fin K, (SNT m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j) =
        fun k ↦ (Fhat m ω t k - ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j) +
          ∑ j : Fin K, (RNT - SNT m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j := by
      ext k; simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
    have h1 : fDiff t ≤ (Finset.univ : Finset (Fin (T m))).fold max 0 fDiff :=
      le_fold_max_zero (Finset.univ : Finset (Fin (T m))) fDiff ht
    have h2 : vecNorm (fun k ↦ ∑ j : Fin K, (RNT - SNT m ω * R0) k j *
        M.F ((t.1 : ℤ) + 1) ω j) ≤
        Real.sqrt K * Matrix.spectralNorm (RNT - SNT m ω * R0) *
          ((Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦
            vecNorm (M.F ((s.1 : ℤ) + 1) ω)) := by
      calc vecNorm (fun k ↦ ∑ j : Fin K, (RNT - SNT m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j)
          ≤ ‖RNT - SNT m ω * R0‖ * vecNorm (M.F ((t.1 : ℤ) + 1) ω) :=
            vecNorm_mulVec_le _ _
        _ ≤ (Real.sqrt K * Matrix.spectralNorm (RNT - SNT m ω * R0)) *
              ((Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦
                vecNorm (M.F ((s.1 : ℤ) + 1) ω)) :=
            mul_le_mul (frobenius_norm_le_sqrt_card_mul_spectralNorm _)
              (le_fold_max_zero (Finset.univ : Finset (Fin (T m)))
                (fun s ↦ vecNorm (M.F ((s.1 : ℤ) + 1) ω)) ht)
              (vecNorm_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg _))
        _ = Real.sqrt K * Matrix.spectralNorm (RNT - SNT m ω * R0) *
              ((Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦
                vecNorm (M.F ((s.1 : ℤ) + 1) ω)) := by ring
    rw [hsplit]
    exact (vecNorm_add_le _ _).trans (add_le_add h1 h2)
  · exact ⟨le_rfl, add_nonneg le_rfl (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) le_rfl)
      (fold_max_zero_nonneg _ _))⟩

end Prop1Eq44

/-! ### 3. Repaired `Theorem 4.1` eq. `(4.6)` Composing `(4.4)` and Uniform Consistency -/

section Thm41Eq46

private lemma isMuchLess_rpow_four_div_of_add_one {ι : Type*} {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) {deltaEps : ℝ}
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ))) :
    IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ)) := by
  rw [isMuchLess_iff] at hRate1 ⊢
  refine ⟨((hT_lim.eventually_ge_atTop 1).and hRate1.1).mono fun m ⟨hmT, _, hN_pos⟩ ↦
      ⟨Real.rpow_pos_of_pos (by exact_mod_cast hmT) _, hN_pos⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate1.2
      (((hT_lim.eventually_ge_atTop 1).and hRate1.1).mono fun m ⟨_, _, hN_pos⟩ ↦
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hN_pos.le)
      (((hT_lim.eventually_ge_atTop 1).and hRate1.1).mono fun m ⟨hmT, _, hN_pos⟩ ↦
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT) (by linarith)) hN_pos.le)⟩

private lemma tendsto_rate44_zero {ι : Type*} {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {deltaEps : ℝ}
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ))) :
    Tendsto (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) *
      ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) l (𝓝 0) := by
  rw [isMuchLess_iff] at hRate1
  have h1_lim : Tendsto (fun m ↦ Real.sqrt 2 * (T m : ℝ) ^ (-(1 / 4 : ℝ))) l (𝓝 0) := by
    simpa [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := Real.sqrt 2)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp hT_lim))
  have h2_lim : Tendsto (fun m ↦ Real.sqrt ((T m : ℝ) ^ (4 / deltaEps + 1) / (N m : ℝ)))
      l (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hRate1.2
  have hsum_lim : Tendsto (fun m ↦ Real.sqrt 2 * (T m : ℝ) ^ (-(1 / 4 : ℝ)) +
      Real.sqrt ((T m : ℝ) ^ (4 / deltaEps + 1) / (N m : ℝ))) l (𝓝 0) := by
    simpa only [add_zero] using h1_lim.add h2_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ by
      have hlog_nn : 0 ≤ Real.log (T m : ℝ) := Real.log_nonneg (by exact_mod_cast hmT)
      positivity)
    (((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono fun m
      ⟨hmT, hmN⟩ ↦ ?_)
  have hT_ge1 : (1 : ℝ) ≤ T m := by exact_mod_cast hmT
  have hT_pos : (0 : ℝ) < T m := by linarith
  have hN_pos : (0 : ℝ) < N m := by exact_mod_cast hmN
  have hlog_le_half : Real.log (T m : ℝ) ≤ 2 * (T m : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ))
    rw [Real.log_rpow hT_pos] at hlog1; linarith
  have hsqrt_le1 : Real.sqrt (Real.log (T m : ℝ)) ≤ Real.sqrt 2 * (T m : ℝ) ^ (1 / 4 : ℝ) := by
    refine (Real.sqrt_le_sqrt hlog_le_half).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((T m : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hT_pos.le]
    norm_num
  have hterm1 : Real.sqrt (Real.log (T m : ℝ)) * (T m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * (T m : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right hsqrt_le1 (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hT_pos]; norm_num
  have hlog_le_T : Real.log (T m : ℝ) ≤ T m :=
    (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
  have hsqrt_le2 : Real.sqrt (Real.log (T m : ℝ)) ≤ (T m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hlog_le_T
  have hterm2 : Real.sqrt (Real.log (T m : ℝ)) *
      ((T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) ≤
      Real.sqrt ((T m : ℝ) ^ (4 / deltaEps + 1) / (N m : ℝ)) := by
    calc Real.sqrt (Real.log (T m : ℝ)) *
          ((T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ (T m : ℝ) ^ (1 / 2 : ℝ) *
            ((T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsqrt_le2 (by positivity)
      _ = (T m : ℝ) ^ (1 / 2 + 2 / deltaEps) / (N m : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hT_pos, Real.rpow_neg hN_pos.le,
            ← div_eq_mul_inv ((T m : ℝ) ^ (1 / 2 + 2 / deltaEps))]
      _ = Real.sqrt ((T m : ℝ) ^ (4 / deltaEps + 1) / (N m : ℝ)) := by
          rw [Real.sqrt_div (Real.rpow_nonneg hT_pos.le _),
            Real.sqrt_eq_rpow ((T m : ℝ) ^ (4 / deltaEps + 1)),
            Real.sqrt_eq_rpow (N m : ℝ), ← Real.rpow_mul hT_pos.le]
          congr 2; ring
  rw [mul_add]; exact add_le_add hterm1 hterm2

/-- Repaired `Theorem 4.1` eq. `(4.6)` (`MainScript-July.tex` L561–564): under `Assumption 1`,
zero-mean latent factors, and $T^{4/\delta_\varepsilon + 1} \ll N$, there exists a diagonal sign
matrix `S_{NT} m ω = Matrix.diagonal (s m ω)` with entries `s m ω k ∈ {1, -1}` such that
`sup_{‖h‖=1, x ∈ ℝ} |Ĝ_h(x) - G_{S_{NT}ᵀ h}(x)| →_P 0`. -/
theorem thm4_1_eq4_6_repaired {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hF_mean : ∀ t : ℤ, ∀ k : Fin K, ∫ ω, M.F t ω k ∂μ = 0)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)))
    (v0 : Fin K → ℝ) (U0 : Matrix (Fin K) (Fin K) ℝ)
    (hU0_orth : U0ᵀ * U0 = 1) (hv0_anti : Antitone v0)
    (hEig : U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0)
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) :
    ∃ SNT : ι → Ω → Matrix (Fin K) (Fin K) ℝ,
      (∀ m ω, ∃ s : Fin K → ℝ, (∀ k, s k = 1 ∨ s k = -1) ∧ SNT m ω = Matrix.diagonal s) ∧
      TendstoInProb μ (fun m ω ↦
        sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
          d = |hatG h (Fhat m ω) x -
            projCdf μ M (rotMatrix0 SigmaL v0 U0) ((SNT m ω)ᵀ *ᵥ h) x|}) l (fun _ ↦ 0) := by
  obtain ⟨SNT, hSNT_sign, hBigO⟩ := prop1_eq4_4_repaired μ l T N hT_lim hN_lim M SigmaL SigmaF
    gProj deltaEps hA1 hF_mean (isMuchLess_rpow_four_div_of_add_one hT_lim hRate1) v0 U0 hU0_orth
    hv0_anti hEig Fhat hFhat
  have hHerm := isHermitian_popGramMat (SigmaL := SigmaL) hA1.sigmaF_posDef.isHermitian
  obtain ⟨_, _, _, hv0_pos⟩ := sortedEigenDecomp_of_orth_conj hA1.sigmaL_posDef hA1.sigmaF_posDef
    hHerm (hA1.pop_eigs_distinct hHerm) v0 U0 hU0_orth hv0_anti hEig
  have hU0_det_ne : U0ᵀ.det ≠ 0 := by
    have h1 : (U0ᵀ * U0).det = 1 := by rw [hU0_orth, Matrix.det_one]
    rw [Matrix.det_mul] at h1; exact left_ne_zero_of_mul_eq_one h1
  have hcov_det_ne : (Matrix.covSqrt SigmaL).det ≠ 0 := by
    have hmul : (Matrix.covSqrt SigmaL * Matrix.covSqrt SigmaL).det = SigmaL.det := by
      rw [hA1.sigmaL_posDef.posSemidef.covSqrt_mul_self]
    rw [Matrix.det_mul, ← sq] at hmul
    intro h0; rw [h0, sq, mul_zero] at hmul; exact hA1.sigmaL_posDef.det_pos.ne' hmul.symm
  have hdiag_det_ne : (Matrix.diagonal (fun i ↦ (Real.sqrt (v0 i))⁻¹)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (Real.sqrt_pos.mpr (hv0_pos i)).ne'
  have hR0_unit : IsUnit (rotMatrix0 SigmaL v0 U0).det := isUnit_iff_ne_zero.mpr (by
    rw [rotMatrix0_def, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hdiag_det_ne hU0_det_ne) hcov_det_ne)
  have hSNT_orth : ∀ m ω, SNT m ω * (SNT m ω)ᵀ = 1 := fun m ω ↦ by
    obtain ⟨s, hs, hEq⟩ := hSNT_sign m ω
    rw [hEq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; rcases hs i with h | h <;> norm_num [h]
    · rfl
  have hF_tendsto : TendstoInProb μ (fun m ω ↦
      (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
        vecNorm (fun k ↦ Fhat m ω t k -
          ∑ j : Fin K, (SNT m ω * rotMatrix0 SigmaL v0 U0) k j *
            M.F ((t.1 : ℤ) + 1) ω j)) l (fun _ ↦ 0) := by
    rw [tendstoInProb_iff_measureReal]; intro δ hδ; rw [Metric.tendsto_nhds]; intro ε hε
    have hev := isBigOProb_tendsto_zero_event hBigO
      (tendsto_rate44_zero hT_lim hN_lim hRate1) hδ ε hε
    filter_upwards [hev, hT_lim.eventually_ge_atTop K] with m hm hmKT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hm
    have hnn : 0 ≤ (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
        vecNorm (fun k ↦ Fhat m ω t k -
          ∑ j : Fin K, (SNT m ω * rotMatrix0 SigmaL v0 U0) k j *
            M.F ((t.1 : ℤ) + 1) ω j) := fold_max_zero_nonneg _ _
    simpa [hmKT, Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hω
  exact ⟨SNT, hSNT_sign, thm4_1_eq4_6_sign_aligned μ l T hT_lim M SigmaL SigmaF gProj deltaEps
    hA1 (rotMatrix0 SigmaL v0 U0) hR0_unit Fhat SNT hSNT_orth hF_tendsto⟩

end Thm41Eq46

end Papers.arxiv_2508_11619

