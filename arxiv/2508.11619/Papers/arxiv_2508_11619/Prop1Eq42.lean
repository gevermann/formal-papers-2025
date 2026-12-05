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

public import Papers.arxiv_2508_11619.PCAConsistency

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform Factor-Space Consistency `Proposition 1` eq. `(4.2)` (`arxiv-2508.11619`)

This module establishes the asymptotic rate helpers, spectral good-event bounds, and the uniform
factor-space consistency bound `prop1_eq4_2` (`Proposition 1` eq. `(4.2)`, `MainScript-July.tex`
L524–528) under `Assumption 1` and the lower asymptotic rate condition
$T^{4/\delta_\varepsilon} \ll N$ (neither zero-mean factors $\mathbb{E}[F_t] = 0$ nor the paper's
upper rate condition $N \ll \exp(T^{1/5})$ is required):

- `prop1_eq4_2`: uniform factor-space consistency eq. `(4.2)`,
  $\max_{1 \le t \le T} \|\widehat{F}_t - R_{NT} F_t\| =
  O_P((\log T)^{1/2} / T + T^{2/\delta_\varepsilon} N^{-1/2})$.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

open scoped Matrix.Norms.Frobenius

/-! ### 1. Asymptotic Rate Inequalities, Matrix Norms, and Good-Event Bounds -/

section RateAndSpectralHelpers

/-- For `1 ≤ n`, `(n : ℝ) ^ (-1/2) ≤ 1`. -/
lemma rpow_neg_half_le_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), inv_le_one_iff₀]
  right; exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

private lemma inv_mul_sqrt_eq_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x⁻¹ * Real.sqrt x = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  nth_rw 1 [← Real.mul_self_sqrt hx.le]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne', mul_one]

private lemma rpow_neg_half_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) * Real.sqrt x = 1 := by
  rw [← inv_mul_sqrt_eq_rpow_neg_half hx, mul_assoc, Real.mul_self_sqrt hx.le,
    inv_mul_cancel₀ hx.ne']

private lemma inv_TN_mul_sqrt_KT_mul_sqrt_T {T K : ℝ} (N : ℝ) (hT : 0 < T) (hK : 0 ≤ K) :
    (T * N)⁻¹ * Real.sqrt (K * T) * Real.sqrt T = Real.sqrt K * N⁻¹ := by
  rw [Real.sqrt_mul hK, mul_inv]
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT.le
  calc T⁻¹ * N⁻¹ * (Real.sqrt K * Real.sqrt T) * Real.sqrt T
      = Real.sqrt K * N⁻¹ * (T⁻¹ * (Real.sqrt T * Real.sqrt T)) := by ring
    _ = Real.sqrt K * N⁻¹ := by rw [hsq, inv_mul_cancel₀ hT.ne', mul_one]

private lemma sqrt_log_le_sqrt_deltaEps_mul_rpow {x deltaEps : ℝ} (hx : 1 ≤ x)
    (hd : 0 < deltaEps) :
    Real.sqrt (Real.log x) ≤ Real.sqrt deltaEps * x ^ (2 / deltaEps) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow_ge : 1 ≤ x ^ (2 / deltaEps) := Real.one_le_rpow hx (div_pos two_pos hd).le
  have hlog_le : Real.log x ≤ deltaEps * x ^ (4 / deltaEps) := by
    have hlog1 : Real.log (x ^ (2 / deltaEps)) ≤ x ^ (2 / deltaEps) - 1 :=
      Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hpow_ge)
    rw [Real.log_rpow hx_pos] at hlog1
    have hmul : Real.log x ≤ (deltaEps / 2) * x ^ (2 / deltaEps) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ two_pos]
      calc Real.log x * 2 = deltaEps * ((2 / deltaEps) * Real.log x) := by field_simp [hd.ne']
        _ ≤ deltaEps * (x ^ (2 / deltaEps) - 1) := mul_le_mul_of_nonneg_left hlog1 hd.le
        _ ≤ deltaEps * x ^ (2 / deltaEps) := by gcongr; linarith
    have hpow_le : x ^ (2 / deltaEps) ≤ x ^ (4 / deltaEps) :=
      Real.rpow_le_rpow_of_exponent_le hx (div_le_div_of_nonneg_right (by norm_num) hd.le)
    calc Real.log x ≤ (deltaEps / 2) * x ^ (2 / deltaEps) := hmul
      _ ≤ deltaEps * x ^ (4 / deltaEps) :=
          mul_le_mul (by linarith) hpow_le (by positivity) hd.le
  calc Real.sqrt (Real.log x)
      ≤ Real.sqrt (deltaEps * x ^ (4 / deltaEps)) := Real.sqrt_le_sqrt hlog_le
    _ = Real.sqrt deltaEps * Real.sqrt (x ^ (4 / deltaEps)) := Real.sqrt_mul hd.le _
    _ = Real.sqrt deltaEps * x ^ (2 / deltaEps) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; ring_nf

private lemma tendsto_rpow_two_div_deltaEps_mul_inv_sqrt_N {ι : Type*} {l : Filter ι}
    {T N : ι → ℕ} (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {deltaEps : ℝ}
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ))) :
    Tendsto (fun m ↦ (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) l (𝓝 0) := by
  rw [isMuchLess_iff] at hRate1
  have hsqrt : Tendsto (fun m ↦ Real.sqrt ((T m : ℝ) ^ (4 / deltaEps) / (N m : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hRate1.2
  refine hsqrt.congr' (((hT_lim.eventually_ge_atTop 1).and
    (hN_lim.eventually_ge_atTop 1)).mono fun m _ ↦ ?_)
  have hT_nn : (0 : ℝ) ≤ (T m : ℝ) := Nat.cast_nonneg _
  have hN_nn : (0 : ℝ) ≤ (N m : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_div (Real.rpow_nonneg hT_nn _), div_eq_mul_inv, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hT_nn, show (4 / deltaEps) * (1 / 2 : ℝ) = 2 / deltaEps by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_neg hN_nn]

/-- The Lemma A.1 rate `T^{1/δ_ε} N^{-1/2} + T^{-1/2}` tends to `0` under `T^{4/δ_ε} ≪ N`. -/
lemma tendsto_rA1_zero {ι : Type*} {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {deltaEps : ℝ} (hd : 0 < deltaEps)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ))) :
    Tendsto (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
      (T m : ℝ) ^ (-(1 / 2 : ℝ))) l (𝓝 0) := by
  have h0 : Tendsto (fun m ↦ (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
      (T m : ℝ) ^ (-(1 / 2 : ℝ))) l (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using
      (tendsto_rpow_two_div_deltaEps_mul_inv_sqrt_N hT_lim hN_lim hRate1).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp hT_lim))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    ((hT_lim.eventually_ge_atTop 1).mono fun m _ ↦ by positivity)
    ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ?_)
  have hpow : (T m : ℝ) ^ (1 / deltaEps) ≤ (T m : ℝ) ^ (2 / deltaEps) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT)
      (div_le_div_of_nonneg_right (by norm_num) hd.le)
  gcongr

/-- Eventually, the Lemma A.1 rate is bounded by the eq. `(4.3)` rate. -/
lemma rA1_le_rate43_eventually {ι : Type*} {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) {deltaEps : ℝ} (hd : 0 < deltaEps) :
    ∀ᶠ m in l,
      0 ≤ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) + (T m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        1 * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) :=
  (hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ⟨by positivity, by
    have hpow : (T m : ℝ) ^ (1 / deltaEps) ≤ (T m : ℝ) ^ (2 / deltaEps) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT)
        (div_le_div_of_nonneg_right (by norm_num) hd.le)
    rw [one_mul, add_comm ((T m : ℝ) ^ (-(1 / 2 : ℝ)))]
    exact add_le_add (mul_le_mul_of_nonneg_right hpow (by positivity)) le_rfl⟩

private lemma one_le_sqrt_log_eventually {ι : Type*} {l : Filter ι} {T : ι → ℕ}
    (hT_lim : Tendsto T l atTop) :
    ∀ᶠ m in l, 1 ≤ Real.sqrt (Real.log (T m : ℝ)) :=
  (hT_lim.eventually_ge_atTop 3).mono fun m hmT ↦ by
    have hexp3 : Real.exp 1 < (T m : ℝ) :=
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)).trans_le
        (by exact_mod_cast hmT)
    have hlog1 : 1 ≤ Real.log (T m : ℝ) := by
      simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) hexp3).le
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hlog1

/-- Eventually, the eq. `(4.2)` rate is bounded by the eq. `(4.4)` rate. -/
lemma rate42_le_rate44_eventually {ι : Type*} {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) {deltaEps : ℝ} :
    ∀ᶠ m in l,
      0 ≤ Real.sqrt (Real.log (T m : ℝ)) / (T m : ℝ) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      Real.sqrt (Real.log (T m : ℝ)) / (T m : ℝ) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        1 * (Real.sqrt (Real.log (T m : ℝ)) * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)))) :=
  ((hT_lim.eventually_ge_atTop 1).and (one_le_sqrt_log_eventually hT_lim)).mono
    fun m ⟨hmT, hlog⟩ ↦ by
      have h1 : Real.sqrt (Real.log (T m : ℝ)) / (T m : ℝ) ≤
          Real.sqrt (Real.log (T m : ℝ)) * (T m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT) (by norm_num))
          (Real.sqrt_nonneg _)
      have h2 : (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          Real.sqrt (Real.log (T m : ℝ)) *
            ((T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) :=
        le_mul_of_one_le_left (by positivity) hlog
      refine ⟨by positivity, ?_⟩; rw [one_mul, mul_add]; exact add_le_add h1 h2

private lemma rate43_le_two_sqrt_log_eventually {ι : Type*} {l : Filter ι} {T N : ι → ℕ}
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {deltaEps : ℝ}
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ))) :
    ∀ᶠ m in l,
      0 ≤ (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
          (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * Real.sqrt (Real.log (T m : ℝ)) := by
  have ht1 : Tendsto (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp hT_lim)
  have hsum : Tendsto (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)) +
      (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) l (𝓝 0) := by
    simpa only [add_zero] using ht1.add (tendsto_rpow_two_div_deltaEps_mul_inv_sqrt_N
      hT_lim hN_lim hRate1)
  filter_upwards [hsum.eventually_le_const (by norm_num : (0 : ℝ) < 2),
    one_le_sqrt_log_eventually hT_lim] with m hm_le hlog
  exact ⟨by positivity, hm_le.trans (by linarith)⟩

/-- Every sorted eigenvalue of `popGramMat SigmaL SigmaF` is strictly positive when `SigmaL` and
`SigmaF` are positive definite. -/
lemma popGramMat_eigenvalues₀_pos {K : ℕ}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} (hL : SigmaL.PosDef) (hF : SigmaF.PosDef)
    (hHerm : (popGramMat SigmaL SigmaF).IsHermitian) (k : Fin K) :
    0 < hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm k) := by
  rw [← hHerm.eigenvalues_apply_equivOfCardEq]; exact (popGramMat_posDef hL hF).eigenvalues_pos _

/-- High-probability good event on which the top `K` sample Gram eigenvalues stay within `vMin / 2`
of the positive population eigenvalues `v0`. -/
lemma pcaEigMat_good_event {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ} (hK : 0 < K)
    (M : ApproxFactorProcess Ω K) {deltaEps : ℝ} (hd : 0 < deltaEps)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ)))
    (v0 : Fin K → ℝ) (hv0_pos : ∀ k : Fin K, 0 < v0 k)
    (hEigDiff : ∀ k : Fin K, IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0)
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ)) +
        (T m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    let vMin : ℝ := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ v0
    let E : ι → Set Ω := fun m ↦ {ω : Ω | ∀ hKT : K ≤ T m, ∀ k : Fin K,
      |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| ≤ vMin / 2}
    0 < vMin ∧ (∀ k : Fin K, vMin ≤ v0 k) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, μ.real (E m)ᶜ < ε) := by
  classical
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let vMin : ℝ := Finset.univ.inf' hne v0
  have hvMin_pos : 0 < vMin := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hv0_pos k
  have hvMin_le : ∀ k : Fin K, vMin ≤ v0 k := fun k ↦ Finset.inf'_le v0 (Finset.mem_univ k)
  let E : ι → Set Ω := fun m ↦ {ω : Ω | ∀ hKT : K ≤ T m, ∀ k : Fin K,
    |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| ≤ vMin / 2}
  have hrA1_lim := tendsto_rA1_zero hT_lim hN_lim hd hRate1
  refine ⟨hvMin_pos, hvMin_le, fun ε hε ↦ ?_⟩
  have hk_ev : ∀ k : Fin K, ∀ᶠ m in l,
      μ.real {ω | vMin / 2 ≤ |if hKT : K ≤ T m then
        sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0|} <
        ε / (K : ℝ) := fun k ↦
    isBigOProb_tendsto_zero_event (hEigDiff k) hrA1_lim (half_pos hvMin_pos)
      (ε / (K : ℝ)) (div_pos hε (Nat.cast_pos.mpr hK))
  refine (eventually_all.mpr hk_ev).mono fun m hm ↦ ?_
  have hsub : (E m)ᶜ ⊆ ⋃ k : Fin K, {ω | vMin / 2 ≤ |if hKT : K ≤ T m then
      sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0|} := by
    intro ω hω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨hKT, k, hk⟩ := hω
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩; simp only [Set.mem_ofPred_eq, hKT, ↓reduceDIte]; exact hk.le
  calc μ.real (E m)ᶜ
      ≤ μ.real (⋃ k : Fin K, {ω | vMin / 2 ≤ |if hKT : K ≤ T m then
          sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0|}) :=
        measureReal_mono hsub
    _ ≤ ∑ k : Fin K, μ.real {ω | vMin / 2 ≤ |if hKT : K ≤ T m then
          sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k else 0|} :=
        measureReal_iUnion_fintype_le _
    _ < ∑ _k : Fin K, ε / (K : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hm k
    _ = ε := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp

private lemma inv_diagonal_of_ne_zero {K : ℕ} (v : Fin K → ℝ) (hv : ∀ k, v k ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun k ↦ (v k)⁻¹) :=
  Matrix.inv_eq_right_inv
    (by ext i j; simp [Matrix.one_apply]; split_ifs with hij <;> simp_all)

/-- Triple submultiplicativity of the Frobenius norm on `K × K` matrices. -/
lemma frobenius_norm_mul₃ {K : ℕ} (A B C : Matrix (Fin K) (Fin K) ℝ) :
    ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))

private lemma frobenius_norm_pcaFactors {T N K : ℕ} {X : Matrix (Fin T) (Fin N) ℝ}
    {hKT : K ≤ T} {Fhat : Matrix (Fin T) (Fin K) ℝ} (hF : IsPCAFactors X hKT Fhat) :
    ‖Fhat‖ = Real.sqrt ((K : ℝ) * (T : ℝ)) := by
  rw [isPCAFactors_def, isRawPCAFactors_def] at hF
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq, Real.sq_sqrt (by positivity), Finset.sum_comm]
  have hdiag : ∀ k : Fin K, ∑ t : Fin T, (Fhat t k) ^ 2 = (T : ℝ) := fun k ↦ by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun hF.1.2 k) k
  simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- The scaled PCA factor matrix `T^{-1/2} F̂` has Frobenius norm `√K`. -/
lemma scaled_pcaFactors_frobenius {T N K : ℕ} (hT : 1 ≤ T)
    {X : Matrix (Fin T) (Fin N) ℝ} {hKT : K ≤ T} {Fhat : Matrix (Fin T) (Fin K) ℝ}
    (hF : IsPCAFactors X hKT Fhat) :
    ‖((Real.sqrt (T : ℝ))⁻¹) • Fhat‖ = Real.sqrt K := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    frobenius_norm_pcaFactors hF, Real.sqrt_mul (Nat.cast_nonneg K),
    mul_comm (Real.sqrt K), ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hT_pos).ne', one_mul]

/-- The columns of `T^{-1/2} F̂` are orthonormal. -/
lemma scaled_pcaFactors_transpose_mul_self {T N K : ℕ} (hT : 1 ≤ T)
    {X : Matrix (Fin T) (Fin N) ℝ} {hKT : K ≤ T} {Fhat : Matrix (Fin T) (Fin K) ℝ}
    (hF : IsPCAFactors X hKT Fhat) :
    (((Real.sqrt (T : ℝ))⁻¹) • Fhat)ᵀ * (((Real.sqrt (T : ℝ))⁻¹) • Fhat) = 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [isPCAFactors_def, isRawPCAFactors_def] at hF
  have hsqrt : (Real.sqrt (T : ℝ))⁻¹ * (Real.sqrt (T : ℝ))⁻¹ = (T : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hT_pos.le]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt,
    hF.1.2, smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul]

/-- The Frobenius norm of a matrix is bounded by the `ℓ¹` sum of its absolute entries. -/
lemma frobenius_norm_le_sum_abs_entries {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ ∑ i : m, ∑ j : n, |A i j| := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq]
  calc ∑ i : m, ∑ j : n, (A i j) ^ 2
      = ∑ i : m, ∑ j : n, |A i j| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
    _ ≤ ∑ i : m, (∑ j : n, |A i j|) ^ 2 := Finset.sum_le_sum fun i _ ↦
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j ↦ |A i j|)
          (fun _ _ ↦ abs_nonneg _)
    _ ≤ (∑ i : m, ∑ j : n, |A i j|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun i ↦ ∑ j : n, |A i j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma epsCovMat_symm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (s t : Fin T) :
    epsCovMat μ M N T s t = epsCovMat μ M N T t s := by
  simp only [epsCovMat_apply]
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

private lemma epsCovMat_col_vecNorm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (M : ApproxFactorProcess Ω K) (N T : ℕ) (t : Fin T) {Ccov : ℝ} (hCcov : 0 ≤ Ccov)
    (hrow : ∑ s : Fin T, |epsCovMat μ M N T s t| ≤ Ccov * (N : ℝ)) :
    vecNorm (fun s : Fin T ↦ epsCovMat μ M N T s t) ≤ Ccov * (N : ℝ) := by
  refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).mp ?_
  rw [vecNorm_apply, vecSqNorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc ∑ s : Fin T, (epsCovMat μ M N T s t) ^ 2
      = ∑ s : Fin T, |epsCovMat μ M N T s t| * |epsCovMat μ M N T s t| :=
        Finset.sum_congr rfl fun s _ ↦ by rw [← sq_abs, sq]
    _ ≤ ∑ s : Fin T, (Ccov * (N : ℝ)) * |epsCovMat μ M N T s t| :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)).trans hrow)
          (abs_nonneg _)
    _ = (Ccov * (N : ℝ)) * ∑ s : Fin T, |epsCovMat μ M N T s t| := by rw [← Finset.mul_sum]
    _ ≤ (Ccov * (N : ℝ)) * (Ccov * (N : ℝ)) := mul_le_mul_of_nonneg_left hrow (by positivity)
    _ = (Ccov * (N : ℝ)) ^ 2 := by ring

end RateAndSpectralHelpers

/-! ### 2. Proof of Uniform Factor-Space Consistency `prop1_eq4_2` (`eq. (4.2)`) -/

section Prop1Eq42

private lemma pca_factor_residual_decomp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) (M : ApproxFactorProcess Ω K) (ω : Ω)
    {hKT : K ≤ T} {Fhat : Matrix (Fin T) (Fin K) ℝ} (hF : IsPCAFactors (M.obs N T ω) hKT Fhat)
    (hVNT : pcaEigMat (M.obs N T ω) K hKT * (pcaEigMat (M.obs N T ω) K hKT)⁻¹ = 1) :
    let X := M.obs N T ω
    let Λ := loadingMat M.loadings N
    let E := epsMat M N T ω
    let Cε := epsCovMat μ M N T
    let VNT := pcaEigMat X K hKT
    let RNT := rotMatrixNT X hKT Fhat (M.factorMat T ω) M.loadings
    let piF1 : Fin T → Fin K → ℝ := fun t k ↦
      ((T : ℝ) * (N : ℝ))⁻¹ * ∑ r : Fin K, (Fhatᵀ * M.factorMat T ω) k r *
        (∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω)
    let piF2 : Fin T → Fin K → ℝ := fun t k ↦
      ((T : ℝ) * (N : ℝ))⁻¹ * ∑ l : Fin K, (Fhatᵀ * (E * Λ)) k l * M.factorMat T ω t l
    let piF3 : Fin T → Fin K → ℝ := fun t k ↦
      ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, Fhat s k * Cε s t
    let piF4 : Fin T → Fin K → ℝ := fun t k ↦
      ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, Fhat s k * (E * Eᵀ - Cε) s t
    (∀ t : Fin T, ∀ k : Fin K,
      (VNT *ᵥ (fun j ↦ Fhat t j - ∑ l : Fin K, RNT j l * M.factorMat T ω t l)) k =
        piF1 t k + piF2 t k + piF3 t k + piF4 t k) ∧
    (∀ t : Fin T, vecNorm (piF1 t) ≤
      ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) * ‖M.factorMat T ω‖ *
        vecNorm (fun r ↦ ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω)) ∧
    (∀ t : Fin T, vecNorm (piF2 t) ≤
      ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) * ‖Λᵀ * Eᵀ‖ *
        vecNorm (M.factorMat T ω t)) ∧
    (∀ t : Fin T, vecNorm (piF3 t) ≤
      ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) * vecNorm (fun s ↦ Cε s t)) ∧
    (∀ t : Fin T, vecNorm (piF3 t) ≤
      ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, |Cε s t| * vecNorm (Fhat s)) ∧
    (∀ t : Fin T, vecNorm (piF4 t) ≤
      ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) *
        vecNorm (fun s ↦ (E * Eᵀ - Cε) s t)) := by
  intro X Λ E Cε VNT RNT piF1 piF2 piF3 piF4
  let F := M.factorMat T ω
  have hFhat_norm : ‖Fhat‖ = Real.sqrt ((K : ℝ) * (T : ℝ)) := frobenius_norm_pcaFactors hF
  rw [isPCAFactors_def, isRawPCAFactors_def] at hF
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hTN_nn : 0 ≤ ((T : ℝ) * (N : ℝ))⁻¹ := by positivity
  refine ⟨fun t k ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 : (VNT *ᵥ Fhat t) k = (pcaSampleGram X * Fhat) t k := by
      have hmul : (VNT *ᵥ Fhat t) k = (Fhat * VNT) t k := by
        simp only [VNT, pcaEigMat_def, Matrix.mulVec_diagonal, Matrix.mul_diagonal, mul_comm]
      rw [hmul, hF.1.1]
    have hVR : VNT * RNT = (((T : ℝ) * (N : ℝ))⁻¹) • (Fhatᵀ * F * (Λᵀ * Λ)) := by
      dsimp only [VNT, RNT, Λ, F]
      rw [rotMatrixNT_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVNT, Matrix.one_mul,
        ← loadingMat_transpose_mul_self M.loadings N, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm ((T : ℝ)⁻¹), ← mul_inv, mul_comm (N : ℝ) (T : ℝ)]
    have h2 : (VNT *ᵥ (fun j ↦ ∑ l : Fin K, RNT j l * F t l)) k =
        ((T : ℝ) * (N : ℝ))⁻¹ * (Fhatᵀ * F * (Λᵀ * Λ) * Fᵀ) k t := by
      have hvec : (VNT *ᵥ (fun j ↦ ∑ l : Fin K, RNT j l * F t l)) k =
          ((VNT * RNT) *ᵥ F t) k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
          mul_assoc]
        exact Finset.sum_comm
      rw [hvec, hVR]
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      congr 1
    have hXX : X * Xᵀ = F * (Λᵀ * Λ) * Fᵀ + E * Λ * Fᵀ + F * Λᵀ * Eᵀ + Cε + (E * Eᵀ - Cε) := by
      rw [show X = F * Λᵀ + E from obs_eq_factorMat_mul_loadingMat_add_epsMat M N T ω,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.mul_assoc]; abel
    have hgram_mul : (pcaSampleGram X * Fhat) t k =
        ((T : ℝ) * (N : ℝ))⁻¹ * (
          (F * (Λᵀ * Λ) * Fᵀ * Fhat) t k + (E * Λ * Fᵀ * Fhat) t k +
          (F * Λᵀ * Eᵀ * Fhat) t k + (Cε * Fhat) t k + ((E * Eᵀ - Cε) * Fhat) t k) := by
      rw [pcaSampleGram_def, Matrix.smul_mul, hXX]
      simp only [Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hentry_T : ∀ A : Matrix (Fin T) (Fin T) ℝ, (A * Fhat) t k = (Fhatᵀ * Aᵀ) k t := fun A ↦ by
      rw [← Matrix.transpose_apply (A * Fhat) k t, Matrix.transpose_mul]
    have hsig : (F * (Λᵀ * Λ) * Fᵀ * Fhat) t k = (Fhatᵀ * F * (Λᵀ * Λ) * Fᵀ) k t := by
      rw [hentry_T]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hu_eq : ∀ s r, (∑ i : Fin N, M.loadings i.1 r * M.eps ((s.1 : ℤ) + 1) i.1 ω) =
        (E * Λ) s r := fun s r ↦ by
      simp only [E, Λ, Matrix.mul_apply, epsMat_apply, loadingMat_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hp1 : ((T : ℝ) * (N : ℝ))⁻¹ * (E * Λ * Fᵀ * Fhat) t k = piF1 t k := by
      have hT1 : (E * Λ * Fᵀ * Fhat)ᵀ = Fhatᵀ * F * (E * Λ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      congr 1
      rw [← Matrix.transpose_apply (E * Λ * Fᵀ * Fhat) k t, hT1]
      dsimp only [F]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hu_eq]
    have hp2 : ((T : ℝ) * (N : ℝ))⁻¹ * (F * Λᵀ * Eᵀ * Fhat) t k = piF2 t k := by
      have hT2 : (F * Λᵀ * Eᵀ * Fhat)ᵀ = Fhatᵀ * (E * Λ) * Fᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc,
          Matrix.mul_assoc]
      congr 1
      rw [← Matrix.transpose_apply (F * Λᵀ * Eᵀ * Fhat) k t, hT2]
      dsimp only [F]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hp3 : ((T : ℝ) * (N : ℝ))⁻¹ * (Cε * Fhat) t k = piF3 t k := by
      congr 1; rw [hentry_T]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Cε, epsCovMat_symm μ M N T]
    have hp4 : ((T : ℝ) * (N : ℝ))⁻¹ * ((E * Eᵀ - Cε) * Fhat) t k = piF4 t k := by
      have hC_sym : Cεᵀ = Cε := by
        ext a b; simp only [Matrix.transpose_apply]; exact epsCovMat_symm μ M N T b a
      have hT4 : (E * Eᵀ - Cε)ᵀ = E * Eᵀ - Cε := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hC_sym]
      congr 1; rw [hentry_T, hT4]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hlin : (VNT *ᵥ (fun j ↦ Fhat t j - ∑ l : Fin K, RNT j l * F t l)) k =
        (VNT *ᵥ Fhat t) k - (VNT *ᵥ (fun j ↦ ∑ l : Fin K, RNT j l * F t l)) k := by
      simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hlin, h1, h2, hgram_mul, hsig]
    linear_combination hp1 + hp2 + hp3 + hp4
  · dsimp only [piF1, F]
    calc vecNorm (fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ * ∑ r : Fin K, (Fhatᵀ * M.factorMat T ω) k r *
            (∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω))
        = ((T : ℝ) * (N : ℝ))⁻¹ * vecNorm (fun k ↦ ∑ r : Fin K, (Fhatᵀ * M.factorMat T ω) k r *
            (∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω)) := by
          simpa [abs_of_nonneg hTN_nn] using vecNorm_smul_eq (((T : ℝ) * (N : ℝ))⁻¹) _
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * (‖Fhatᵀ * M.factorMat T ω‖ *
            vecNorm (fun r ↦ ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω)) :=
          mul_le_mul_of_nonneg_left (vecNorm_mulVec_le (Fhatᵀ * M.factorMat T ω) _) hTN_nn
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * ((‖Fhatᵀ‖ * ‖M.factorMat T ω‖) *
            vecNorm (fun r ↦ ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (vecNorm_nonneg _)) hTN_nn
      _ = ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) * ‖M.factorMat T ω‖ *
            vecNorm (fun r ↦ ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω) := by
          rw [frobenius_norm_transpose, hFhat_norm]; ring
  · dsimp only [piF2, F]
    calc vecNorm (fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ *
            ∑ l : Fin K, (Fhatᵀ * (E * Λ)) k l * M.factorMat T ω t l)
        = ((T : ℝ) * (N : ℝ))⁻¹ *
            vecNorm (fun k ↦ ∑ l : Fin K, (Fhatᵀ * (E * Λ)) k l * M.factorMat T ω t l) := by
          simpa [abs_of_nonneg hTN_nn] using vecNorm_smul_eq (((T : ℝ) * (N : ℝ))⁻¹) _
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * (‖Fhatᵀ * (E * Λ)‖ * vecNorm (M.factorMat T ω t)) :=
          mul_le_mul_of_nonneg_left
            (vecNorm_mulVec_le (Fhatᵀ * (E * Λ)) (M.factorMat T ω t)) hTN_nn
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * ((‖Fhatᵀ‖ * ‖E * Λ‖) * vecNorm (M.factorMat T ω t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (vecNorm_nonneg _)) hTN_nn
      _ = ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) * ‖Λᵀ * Eᵀ‖ *
            vecNorm (M.factorMat T ω t) := by
          rw [frobenius_norm_transpose, hFhat_norm, ← frobenius_norm_transpose (E * Λ),
            Matrix.transpose_mul]; ring
  · calc vecNorm (piF3 t)
        = ((T : ℝ) * (N : ℝ))⁻¹ * vecNorm (fun k ↦ ∑ s : Fin T, Fhat s k * Cε s t) := by
          simpa [piF3, abs_of_nonneg hTN_nn] using vecNorm_smul_eq (((T : ℝ) * (N : ℝ))⁻¹) _
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * (‖Fhat‖ * vecNorm (fun s ↦ Cε s t)) :=
          mul_le_mul_of_nonneg_left (vecNorm_transpose_mulVec_le Fhat (fun s ↦ Cε s t)) hTN_nn
      _ = ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) *
            vecNorm (fun s ↦ Cε s t) := by rw [hFhat_norm, mul_assoc]
  · have hcomm : piF3 t = fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, Cε s t * Fhat s k := by
      ext k; dsimp only [piF3]; congr 1; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    rw [hcomm]
    calc vecNorm (fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, Cε s t * Fhat s k)
        = ((T : ℝ) * (N : ℝ))⁻¹ * vecNorm (fun k ↦ ∑ s : Fin T, Cε s t * Fhat s k) := by
          simpa [abs_of_nonneg hTN_nn] using vecNorm_smul_eq (((T : ℝ) * (N : ℝ))⁻¹) _
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, |Cε s t| * vecNorm (Fhat s) :=
          mul_le_mul_of_nonneg_left (vecNorm_sum_le Finset.univ (fun s ↦ Cε s t) Fhat) hTN_nn
  · calc vecNorm (piF4 t)
        = ((T : ℝ) * (N : ℝ))⁻¹ *
            vecNorm (fun k ↦ ∑ s : Fin T, Fhat s k * (E * Eᵀ - Cε) s t) := by
          simpa [piF4, abs_of_nonneg hTN_nn] using vecNorm_smul_eq (((T : ℝ) * (N : ℝ))⁻¹) _
      _ ≤ ((T : ℝ) * (N : ℝ))⁻¹ * (‖Fhat‖ * vecNorm (fun s ↦ (E * Eᵀ - Cε) s t)) :=
          mul_le_mul_of_nonneg_left
            (vecNorm_transpose_mulVec_le Fhat (fun s ↦ (E * Eᵀ - Cε) s t)) hTN_nn
      _ = ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) *
            vecNorm (fun s ↦ (E * Eᵀ - Cε) s t) := by rw [hFhat_norm, mul_assoc]

private lemma max_lam_eps_vecNorm_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
        vecNorm (fun r : Fin K ↦ ∑ i : Fin (N m), M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω))
      (fun m ↦ (T m : ℝ) ^ (1 / deltaEps) * Real.sqrt (N m : ℝ)) := by
  obtain ⟨c2, hc2, hlam⟩ := hA1.lam_eps_moment
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  let X : ∀ m, Fin (T m) → Ω → ℝ := fun m t ω ↦
    vecNorm (fun r : Fin K ↦ ∑ i : Fin (N m), M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω)
  have hX_nn : ∀ m t ω, 0 ≤ X m t ω := fun _ _ _ ↦ vecNorm_nonneg _
  have hmom : ∀ᶠ m in l, 0 < Fintype.card (Fin (T m)) ∧ 0 < Real.sqrt (N m : ℝ) ∧
      ∀ t : Fin (T m), Integrable (fun ω ↦ |X m t ω| ^ deltaEps) μ ∧
        ∫ ω, |X m t ω| ^ deltaEps ∂μ ≤ c2 * (Real.sqrt (N m : ℝ)) ^ deltaEps := by
    refine ((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
      fun m ⟨hmT, hmN⟩ ↦ ?_
    have hpow_eq : (Real.sqrt (N m : ℝ)) ^ deltaEps = (N m : ℝ) ^ (deltaEps / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf
    refine ⟨by simp; omega, Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)), fun t ↦ ?_⟩
    obtain ⟨hInt, hbd⟩ := hlam (N m) (T m) t
    have heq : (fun ω ↦ |X m t ω| ^ deltaEps) = fun ω ↦ (X m t ω) ^ deltaEps := by
      ext ω; rw [abs_of_nonneg (hX_nn m t ω)]
    rw [heq, hpow_eq]; exact ⟨hInt, hbd⟩
  have hmax := isBigOProb_fold_max_of_rpow_moment hd_pos hc2.le hmom
  refine isBigOProb_of_nonneg_le (.of_forall fun m ω ↦
    ⟨fold_max_zero_nonneg _ _, ?_⟩) (by simpa [Fintype.card_fin] using hmax)
  refine (Finset.fold_max_le _).mpr ⟨fold_max_zero_nonneg _ _, fun t ht ↦ ?_⟩
  simpa only [abs_of_nonneg (hX_nn m t ω)] using
    le_fold_max_zero (Finset.univ : Finset (Fin (T m))) (fun t ↦ |X m t ω|) ht

private lemma max_eps_quad_diff_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    IsBigOProb μ l
      (fun m ω ↦ (Finset.univ : Finset (Fin (T m) × Fin (T m))).fold max 0 fun p ↦
        |(epsMat M (N m) (T m) ω * (epsMat M (N m) (T m) ω)ᵀ -
          epsCovMat μ M (N m) (T m)) p.1 p.2|)
      (fun m ↦ (T m : ℝ) ^ (2 / deltaEps) * Real.sqrt (N m : ℝ)) := by
  obtain ⟨c2, hc2, hquad⟩ := hA1.eps_quad_moment
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  let X : ∀ m, Fin (T m) × Fin (T m) → Ω → ℝ := fun m p ω ↦
    ∑ i : Fin (N m), (M.eps ((p.1.1 : ℤ) + 1) i.1 ω * M.eps ((p.2.1 : ℤ) + 1) i.1 ω -
      ∫ ω', M.eps ((p.1.1 : ℤ) + 1) i.1 ω' * M.eps ((p.2.1 : ℤ) + 1) i.1 ω' ∂μ)
  have hmom : ∀ᶠ m in l, 0 < Fintype.card (Fin (T m) × Fin (T m)) ∧
      0 < Real.sqrt (N m : ℝ) ∧
      ∀ p : Fin (T m) × Fin (T m), Integrable (fun ω ↦ |X m p ω| ^ deltaEps) μ ∧
        ∫ ω, |X m p ω| ^ deltaEps ∂μ ≤ c2 * (Real.sqrt (N m : ℝ)) ^ deltaEps := by
    refine ((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
      fun m ⟨hmT, hmN⟩ ↦ ?_
    have hpow_eq : (Real.sqrt (N m : ℝ)) ^ deltaEps = (N m : ℝ) ^ (deltaEps / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]; ring_nf
    rw [hpow_eq]
    refine ⟨by simpa [Fintype.card_prod] using Nat.mul_pos hmT hmT,
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)), fun p ↦ hquad (N m) (T m) p.1 p.2⟩
  have hmax := isBigOProb_fold_max_of_rpow_moment hd_pos hc2.le hmom
  have hent_eq : ∀ m ω (p : Fin (T m) × Fin (T m)),
      (epsMat M (N m) (T m) ω * (epsMat M (N m) (T m) ω)ᵀ -
        epsCovMat μ M (N m) (T m)) p.1 p.2 = X m p ω := fun m ω p ↦ by
    simp [X, Matrix.mul_apply, Finset.sum_sub_distrib]
  simp_rw [hent_eq]
  refine isBigOProb_of_rate_nonneg_le (M := 1) one_pos
    ((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1) |>.mono
      fun m ⟨hmT, _⟩ ↦ ⟨by positivity, ?_⟩) hmax
  rw [one_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq,
    ← Real.rpow_natCast (T m : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
    show (2 : ℕ) * (1 / deltaEps) = 2 / deltaEps by ring]

private lemma rotMatrixNT_frobenius_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (E : ι → Set Ω) (vMin : ℝ) (hvMin : 0 < vMin)
    (hE_prob : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in l, μ.real (E m)ᶜ < ε)
    (hE_lb : ∀ m, ∀ ω ∈ E m, ∀ hKT : K ≤ T m, ∀ k : Fin K,
      vMin / 2 ≤ sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) :
    IsBigOProb μ l
      (fun m ω ↦ if hKT : K ≤ T m then
        ‖rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω) (M.factorMat (T m) ω) M.loadings‖
        else 0) (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨lamConst, _, hlam_bd⟩ := hA1.lam_rate
  let C_L : ℝ := Real.sqrt K * lamConst + ‖SigmaL‖
  have hF_scaled : IsBigOProb μ l
      (fun m ω ↦ Real.sqrt K * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) * ‖M.factorMat (T m) ω‖))
      (fun _ ↦ (1 : ℝ)) := by
    refine isBigOProb_const_mul (Real.sqrt K) (isBigOProb_of_rate_nonneg_le (M := 1) one_pos
      ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ⟨by positivity, ?_⟩)
      (isBigOProb_mul_det (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)))
        (factorMat_frobenius_isBigOProb hT_lim hA1)))
    rw [one_mul, rpow_neg_half_mul_sqrt (Nat.cast_pos.mpr (by omega))]
  let hV_const : ℝ := Real.sqrt K * (2 / vMin) * C_L
  refine isBigOProb_of_good_nonneg_le E hE_prob ?_ (isBigOProb_const_mul hV_const hF_scaled)
  filter_upwards [hFhat, hT_lim.eventually_ge_atTop 1, hN_lim.eventually_ge_atTop 1]
    with m ⟨hKT, hmF⟩ hmT hmN ω hω
  refine ⟨by simp only [hKT, ↓reduceDIte]; positivity, ?_⟩
  simp only [hKT, ↓reduceDIte, rotMatrixNT_def]
  have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_norm : ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹‖ ≤ Real.sqrt K * (2 / vMin) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [pcaEigMat_def, inv_diagonal_of_ne_zero
      (fun k ↦ sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))
      (fun k ↦ by linarith [hE_lb m ω hω hKT k]),
      frobenius_norm_diagonal_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
    have hterm : ∀ k : Fin K,
        (sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹ ^ 2 ≤ (2 / vMin) ^ 2 :=
      fun k ↦ by
        have hk := hE_lb m ω hω hKT k
        have habs : |(sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))⁻¹| ≤
            2 / vMin := by
          rw [abs_inv, abs_of_pos (by linarith)]
          exact (inv_le_comm₀ (by linarith) (div_pos two_pos hvMin)).mpr (by simpa using hk)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hL_norm : ‖sampleLoadingsCov M.loadings (N m)‖ ≤ C_L := by
    calc ‖sampleLoadingsCov M.loadings (N m)‖
        ≤ ‖sampleLoadingsCov M.loadings (N m) - SigmaL‖ + ‖SigmaL‖ := by
          simpa using norm_add_le (sampleLoadingsCov M.loadings (N m) - SigmaL) SigmaL
      _ ≤ Real.sqrt K * Matrix.spectralNorm (sampleLoadingsCov M.loadings (N m) - SigmaL) +
            ‖SigmaL‖ := add_le_add (frobenius_norm_le_sqrt_card_mul_spectralNorm _) le_rfl
      _ ≤ Real.sqrt K * (lamConst * (N m : ℝ) ^ (-(1 / 2 : ℝ))) + ‖SigmaL‖ := by
          gcongr; exact hlam_bd (N m) hmN
      _ ≤ Real.sqrt K * (lamConst * 1) + ‖SigmaL‖ := by gcongr; exact rpow_neg_half_le_one hmN
      _ = C_L := by ring
  have hF_norm : ‖((T m : ℝ)⁻¹) • ((Fhat m ω)ᵀ * M.factorMat (T m) ω)‖ ≤
      Real.sqrt K * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) * ‖M.factorMat (T m) ω‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hT_pos.le)]
    calc (T m : ℝ)⁻¹ * ‖(Fhat m ω)ᵀ * M.factorMat (T m) ω‖
        ≤ (T m : ℝ)⁻¹ * (‖(Fhat m ω)ᵀ‖ * ‖M.factorMat (T m) ω‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (inv_nonneg.mpr hT_pos.le)
      _ = (T m : ℝ)⁻¹ * (Real.sqrt ((K : ℝ) * (T m : ℝ)) * ‖M.factorMat (T m) ω‖) := by
          rw [frobenius_norm_transpose, frobenius_norm_pcaFactors (hmF ω)]
      _ = Real.sqrt K * (((T m : ℝ)⁻¹ * Real.sqrt (T m : ℝ)) * ‖M.factorMat (T m) ω‖) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg K)]; ring
      _ = Real.sqrt K * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) * ‖M.factorMat (T m) ω‖) := by
          rw [inv_mul_sqrt_eq_rpow_neg_half hT_pos]
  calc ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹ *
          (((T m : ℝ)⁻¹) • ((Fhat m ω)ᵀ * M.factorMat (T m) ω)) *
          sampleLoadingsCov M.loadings (N m)‖
      ≤ ‖(pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹‖ *
          ‖((T m : ℝ)⁻¹) • ((Fhat m ω)ᵀ * M.factorMat (T m) ω)‖ *
          ‖sampleLoadingsCov M.loadings (N m)‖ := frobenius_norm_mul₃ _ _ _
    _ ≤ (Real.sqrt K * (2 / vMin)) *
          (Real.sqrt K * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) * ‖M.factorMat (T m) ω‖)) * C_L := by gcongr
    _ = hV_const * (Real.sqrt K * ((T m : ℝ) ^ (-(1 / 2 : ℝ)) * ‖M.factorMat (T m) ω‖)) := by
        dsimp only [hV_const]; ring

private lemma piF124_terms_isBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    let r2 : ι → ℝ := fun m ↦ (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))
    let term1 : ι → Ω → ℝ := fun m ω ↦
      ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) * ‖M.factorMat (T m) ω‖ *
        ((Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦ vecNorm (fun r : Fin K ↦
          ∑ i : Fin (N m), M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω))
    let term2 : ι → Ω → ℝ := fun m ω ↦
      ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) *
        ‖(loadingMat M.loadings (N m))ᵀ * (epsMat M (N m) (T m) ω)ᵀ‖ *
        ((Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦ vecNorm (M.F ((t.1 : ℤ) + 1) ω))
    let term4 : ι → Ω → ℝ := fun m ω ↦
      Real.sqrt K * (N m : ℝ)⁻¹ *
        ((Finset.univ : Finset (Fin (T m) × Fin (T m))).fold max 0 fun p ↦
          |(epsMat M (N m) (T m) ω * (epsMat M (N m) (T m) ω)ᵀ -
            epsCovMat μ M (N m) (T m)) p.1 p.2|)
    IsBigOProb μ l (fun m ω ↦ term1 m ω + term2 m ω + term4 m ω) r2 := by
  intro r2 term1 term2 term4
  have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
  have hterm1 : IsBigOProb μ l term1 r2 := by
    have hprod : IsBigOProb μ l term1
        (fun m ↦ ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) *
          Real.sqrt (T m : ℝ) * ((T m : ℝ) ^ (1 / deltaEps) * Real.sqrt (N m : ℝ))) := by
      simpa only [term1, mul_assoc] using isBigOProb_mul
        (isBigOProb_mul_det (fun m ↦ ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)))
          (factorMat_frobenius_isBigOProb hT_lim hA1))
        (max_lam_eps_vecNorm_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF gProj deltaEps hA1)
    refine isBigOProb_of_rate_nonneg_le (M := Real.sqrt K + 1) (by positivity)
      (((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
        fun m ⟨hmT, hmN⟩ ↦ ⟨by positivity, ?_⟩) hprod
    have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow12 : (T m : ℝ) ^ (1 / deltaEps) ≤ (T m : ℝ) ^ (2 / deltaEps) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hmT)
        (div_le_div_of_nonneg_right (by norm_num) hd_pos.le)
    calc ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) * Real.sqrt (T m : ℝ) *
          ((T m : ℝ) ^ (1 / deltaEps) * Real.sqrt (N m : ℝ))
        = (Real.sqrt K * (N m : ℝ)⁻¹) * ((T m : ℝ) ^ (1 / deltaEps) * Real.sqrt (N m : ℝ)) := by
          rw [inv_TN_mul_sqrt_KT_mul_sqrt_T (N m : ℝ) hT_pos (Nat.cast_nonneg K)]
      _ = Real.sqrt K * ((T m : ℝ) ^ (1 / deltaEps) * ((N m : ℝ)⁻¹ * Real.sqrt (N m : ℝ))) := by
          ring
      _ = Real.sqrt K * ((T m : ℝ) ^ (1 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [inv_mul_sqrt_eq_rpow_neg_half hN_pos]
      _ ≤ Real.sqrt K * r2 m := by dsimp [r2]; gcongr
      _ ≤ (Real.sqrt K + 1) * r2 m :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (by dsimp [r2]; positivity)
  have hterm2 : IsBigOProb μ l term2 r2 := by
    have hprod : IsBigOProb μ l term2
        (fun m ↦ ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) *
          Real.sqrt ((T m : ℝ) * (N m : ℝ)) * Real.sqrt (Real.log (T m : ℝ))) := by
      simpa only [term2, mul_assoc] using isBigOProb_mul
        (isBigOProb_mul_det (fun m ↦ ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)))
          (lam_eps_frobenius_isBigOProb hT_lim hN_lim hA1))
        (factorMat_max_vecNorm_isBigOProb μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1)
    refine isBigOProb_of_rate_nonneg_le (M := Real.sqrt K * Real.sqrt deltaEps + 1)
      (by positivity) (((hT_lim.eventually_ge_atTop 1).and (hN_lim.eventually_ge_atTop 1)).mono
        fun m ⟨hmT, hmN⟩ ↦ ⟨by positivity, ?_⟩) hprod
    have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_le := sqrt_log_le_sqrt_deltaEps_mul_rpow (by exact_mod_cast hmT : (1 : ℝ) ≤ T m)
      hd_pos
    calc ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) *
          Real.sqrt ((T m : ℝ) * (N m : ℝ)) * Real.sqrt (Real.log (T m : ℝ))
        = (((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) * Real.sqrt (T m : ℝ)) *
            Real.sqrt (N m : ℝ) * Real.sqrt (Real.log (T m : ℝ)) := by
          rw [Real.sqrt_mul hT_pos.le]; ring
      _ = Real.sqrt K * (Real.sqrt (Real.log (T m : ℝ)) * ((N m : ℝ)⁻¹ * Real.sqrt (N m : ℝ))) := by
          rw [inv_TN_mul_sqrt_KT_mul_sqrt_T (N m : ℝ) hT_pos (Nat.cast_nonneg K)]; ring
      _ = Real.sqrt K * (Real.sqrt (Real.log (T m : ℝ)) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [inv_mul_sqrt_eq_rpow_neg_half hN_pos]
      _ ≤ Real.sqrt K * ((Real.sqrt deltaEps * (T m : ℝ) ^ (2 / deltaEps)) *
            (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by gcongr
      _ ≤ (Real.sqrt K * Real.sqrt deltaEps + 1) * r2 m := by
          dsimp [r2]
          rw [show Real.sqrt K * (Real.sqrt deltaEps * (T m : ℝ) ^ (2 / deltaEps) *
            (N m : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt K * Real.sqrt deltaEps) *
            ((T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) by ring]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hterm4 : IsBigOProb μ l term4 r2 := by
    have hprod := isBigOProb_mul_det (fun m ↦ Real.sqrt K * (N m : ℝ)⁻¹)
      (max_eps_quad_diff_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF gProj deltaEps hA1)
    refine isBigOProb_of_rate_nonneg_le (M := Real.sqrt K + 1) (by positivity)
      ((hN_lim.eventually_ge_atTop 1).mono fun m hmN ↦ ⟨by positivity, ?_⟩) hprod
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    calc Real.sqrt K * (N m : ℝ)⁻¹ * ((T m : ℝ) ^ (2 / deltaEps) * Real.sqrt (N m : ℝ))
        = Real.sqrt K * ((T m : ℝ) ^ (2 / deltaEps) * ((N m : ℝ)⁻¹ * Real.sqrt (N m : ℝ))) := by
          ring
      _ = Real.sqrt K * r2 m := by rw [inv_mul_sqrt_eq_rpow_neg_half hN_pos]
      _ ≤ (Real.sqrt K + 1) * r2 m :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (by dsimp [r2]; positivity)
  exact isBigOProb_add_same (isBigOProb_add_same hterm1 hterm2) hterm4

private lemma max_residual_le_of_piF3_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K T N : ℕ} (hT : 1 ≤ T) (hN : 1 ≤ N) (M : ApproxFactorProcess Ω K) (ω : Ω)
    {hKT : K ≤ T} {Fhat : Matrix (Fin T) (Fin K) ℝ} (hF : IsPCAFactors (M.obs N T ω) hKT Fhat)
    {vMin : ℝ} (hvMin : 0 < vMin)
    (hVNT : pcaEigMat (M.obs N T ω) K hKT * (pcaEigMat (M.obs N T ω) K hKT)⁻¹ = 1)
    (hVec : ∀ w : Fin K → ℝ,
      vecNorm w ≤ (2 / vMin) * vecNorm (pcaEigMat (M.obs N T ω) K hKT *ᵥ w))
    {piF3Bd : ℝ} (hpiF3Bd : 0 ≤ piF3Bd)
    (hpiF3 : ∀ t : Fin T, vecNorm (fun k : Fin K ↦
      ((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, Fhat s k * epsCovMat μ M N T s t) ≤ piF3Bd) :
    let RNT := rotMatrixNT (M.obs N T ω) hKT Fhat (M.factorMat T ω) M.loadings
    let term1 := ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) * ‖M.factorMat T ω‖ *
      ((Finset.univ : Finset (Fin T)).fold max 0 fun t ↦ vecNorm (fun r : Fin K ↦
        ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω))
    let term2 := ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) *
      ‖(loadingMat M.loadings N)ᵀ * (epsMat M N T ω)ᵀ‖ *
      ((Finset.univ : Finset (Fin T)).fold max 0 fun t ↦ vecNorm (M.F ((t.1 : ℤ) + 1) ω))
    let term4 := Real.sqrt K * (N : ℝ)⁻¹ *
      ((Finset.univ : Finset (Fin T × Fin T)).fold max 0 fun p ↦
        |(epsMat M N T ω * (epsMat M N T ω)ᵀ - epsCovMat μ M N T) p.1 p.2|)
    ((Finset.univ : Finset (Fin T)).fold max 0 fun t ↦
      vecNorm (fun k ↦ Fhat t k - ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j)) ≤
      (2 / vMin) * (piF3Bd + (term1 + term2 + term4)) := by
  intro RNT term1 term2 term4
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdec := pca_factor_residual_decomp μ hT hN M ω hF hVNT
  refine (Finset.fold_max_le _).mpr ⟨mul_nonneg (by positivity) (add_nonneg hpiF3Bd
    (add_nonneg (add_nonneg (mul_nonneg (by positivity) (fold_max_zero_nonneg _ _))
      (mul_nonneg (by positivity) (fold_max_zero_nonneg _ _)))
      (mul_nonneg (by positivity) (fold_max_zero_nonneg _ _)))), fun t ht ↦ ?_⟩
  have hFt : M.factorMat T ω t = M.F ((t.1 : ℤ) + 1) ω := by
    ext k; exact M.factorMat_apply T ω t k
  let w : Fin K → ℝ := fun k ↦ Fhat t k - ∑ j : Fin K, RNT k j * M.factorMat T ω t j
  have hVw : (pcaEigMat (M.obs N T ω) K hKT *ᵥ w) = fun k ↦
      (((T : ℝ) * (N : ℝ))⁻¹ * ∑ r : Fin K, (Fhatᵀ * M.factorMat T ω) k r *
        ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω) +
      (((T : ℝ) * (N : ℝ))⁻¹ * ∑ l : Fin K,
        (Fhatᵀ * (epsMat M N T ω * loadingMat M.loadings N)) k l * M.factorMat T ω t l) +
      (((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T, Fhat s k * epsCovMat μ M N T s t) +
      (((T : ℝ) * (N : ℝ))⁻¹ * ∑ s : Fin T,
        Fhat s k * (epsMat M N T ω * (epsMat M N T ω)ᵀ - epsCovMat μ M N T) s t) := by
    ext k; exact hdec.1 t k
  have hp1_le : vecNorm (fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ *
      ∑ r : Fin K, (Fhatᵀ * M.factorMat T ω) k r *
        ∑ i : Fin N, M.loadings i.1 r * M.eps ((t.1 : ℤ) + 1) i.1 ω) ≤ term1 :=
    (hdec.2.1 t).trans (mul_le_mul_of_nonneg_left
      (le_fold_max_zero (Finset.univ : Finset (Fin T))
        (fun s ↦ vecNorm (fun r : Fin K ↦
          ∑ i : Fin N, M.loadings i.1 r * M.eps ((s.1 : ℤ) + 1) i.1 ω)) ht) (by positivity))
  have hp2_le : vecNorm (fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ *
      ∑ l : Fin K, (Fhatᵀ * (epsMat M N T ω * loadingMat M.loadings N)) k l *
        M.factorMat T ω t l) ≤ term2 := by
    refine (hdec.2.2.1 t).trans ?_
    rw [hFt]
    exact mul_le_mul_of_nonneg_left (le_fold_max_zero (Finset.univ : Finset (Fin T))
      (fun s ↦ vecNorm (M.F ((s.1 : ℤ) + 1) ω)) ht) (by positivity)
  have hp4_le : vecNorm (fun k ↦ ((T : ℝ) * (N : ℝ))⁻¹ *
      ∑ s : Fin T, Fhat s k * (epsMat M N T ω * (epsMat M N T ω)ᵀ -
        epsCovMat μ M N T) s t) ≤ term4 := by
    refine (hdec.2.2.2.2.2 t).trans ?_
    let f4 : Fin T × Fin T → ℝ := fun p ↦
      |(epsMat M N T ω * (epsMat M N T ω)ᵀ - epsCovMat μ M N T) p.1 p.2|
    let Mmax := (Finset.univ : Finset (Fin T × Fin T)).fold max 0 f4
    have hMmax_nn : 0 ≤ Mmax := fold_max_zero_nonneg _ _
    have hvec_4 : vecNorm (fun s : Fin T ↦
        (epsMat M N T ω * (epsMat M N T ω)ᵀ - epsCovMat μ M N T) s t) ≤
        Real.sqrt (T : ℝ) * Mmax := by
      refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).mp ?_
      rw [vecNorm_apply, vecSqNorm_apply,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, Real.sq_sqrt hT_pos.le]
      calc ∑ s : Fin T, ((epsMat M N T ω * (epsMat M N T ω)ᵀ -
              epsCovMat μ M N T) s t) ^ 2
          ≤ ∑ _s : Fin T, Mmax ^ 2 := Finset.sum_le_sum fun s _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (le_fold_max_zero (Finset.univ : Finset (Fin T × Fin T)) f4
                (Finset.mem_univ (s, t))) 2
        _ = (T : ℝ) * Mmax ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) *
          vecNorm (fun s ↦ (epsMat M N T ω * (epsMat M N T ω)ᵀ -
            epsCovMat μ M N T) s t)
        ≤ ((T : ℝ) * (N : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T : ℝ)) *
            (Real.sqrt (T : ℝ) * Mmax) := by gcongr
      _ = term4 := by
          dsimp only [term4, Mmax, f4]
          rw [← mul_assoc, inv_TN_mul_sqrt_KT_mul_sqrt_T (N : ℝ) hT_pos (Nat.cast_nonneg K)]
  simp_rw [← hFt]
  calc vecNorm w
      ≤ (2 / vMin) * vecNorm (pcaEigMat (M.obs N T ω) K hKT *ᵥ w) := hVec w
    _ ≤ (2 / vMin) * (term1 + term2 + piF3Bd + term4) := by
        rw [hVw]
        exact mul_le_mul_of_nonneg_left ((vecNorm_add_le _ _).trans (add_le_add
          ((vecNorm_add_le _ _).trans (add_le_add
            ((vecNorm_add_le _ _).trans (add_le_add hp1_le hp2_le)) (hpiF3 t))) hp4_le))
          (by positivity)
    _ = (2 / vMin) * (piF3Bd + (term1 + term2 + term4)) := by ring

/-- Uniform consistency of PCA factor estimates up to the stochastic rotation matrix `R_{NT}`
(`Proposition 1` eq. `(4.2)`, `MainScript-July.tex` L524–528):
`max_{1 ≤ t ≤ T} ‖F̂_t - R_{NT} F_t‖ = O_P((log T)^{1/2} / T + T^{2/δ_ε} N^{-1/2})`.
Neither zero-mean factors (`𝔼[F_t] = 0`) nor the paper's upper rate condition `N ≪ exp(T^{1/5})`
is required. -/
theorem prop1_eq4_2 {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T N : ι → ℕ)
    (hT_lim : Tendsto T l atTop) (hN_lim : Tendsto N l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (hRate1 : IsMuchLess l (fun m ↦ (T m : ℝ) ^ (4 / deltaEps)) (fun m ↦ (N m : ℝ)))
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : ∀ᶠ m in l, ∃ hKT : K ≤ T m, ∀ ω, IsPCAFactors (M.obs (N m) (T m) ω) hKT (Fhat m ω)) :
    IsBigOProb μ l
      (fun m ω ↦
        if hKT : K ≤ T m then
          let RNT := rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
            (M.factorMat (T m) ω) M.loadings
          (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
            vecNorm (fun k ↦ Fhat m ω t k - ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j)
        else 0)
      (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) / (T m : ℝ) +
        (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  by_cases hK : K = 0
  · subst hK
    refine isBigOProb_of_det_le le_rfl (.of_forall fun m ω ↦ ?_)
    split_ifs with hKT
    · have hzero : ∀ t : Fin (T m), vecNorm (fun k : Fin 0 ↦ Fhat m ω t k -
          ∑ j : Fin 0, rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
            (M.factorMat (T m) ω) M.loadings k j * M.F ((t.1 : ℤ) + 1) ω j) = 0 := fun t ↦ by
        simp [vecNorm_apply, vecSqNorm_apply]
      simp_rw [hzero]
      have hfold : (Finset.univ : Finset (Fin (T m))).fold max 0 (fun _ : Fin (T m) ↦ (0 : ℝ)) =
          0 := le_antisymm ((Finset.fold_max_le _).mpr ⟨le_rfl, fun _ _ ↦ le_rfl⟩)
        (fold_max_zero_nonneg _ _)
      simp [hfold]
    · simp
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have hd_pos : 0 < deltaEps := lt_trans two_pos hA1.deltaEps_gt_two
    have hF2_posDef := popFactorSecondMom_posDef hA1
    have hHerm := isHermitian_popGramMat (SigmaL := SigmaL) hF2_posDef.isHermitian
    let v0 : Fin K → ℝ := fun k ↦ hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm k)
    have hv0_pos : ∀ k : Fin K, 0 < v0 k :=
      popGramMat_eigenvalues₀_pos hA1.sigmaL_posDef hF2_posDef hHerm
    obtain ⟨hvMin_pos, hvMin_le, hE_prob⟩ := pcaEigMat_good_event μ l T N hT_lim hN_lim hK_pos
      M hd_pos hRate1 v0 hv0_pos
      (lemmaA1_secondMom μ l T N hT_lim hN_lim M SigmaL SigmaF gProj deltaEps hA1 hHerm).1
    let vMin : ℝ := Finset.univ.inf' ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩ v0
    let E : ι → Set Ω := fun m ↦ {ω : Ω | ∀ hKT : K ≤ T m, ∀ k : Fin K,
      |sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) - v0 k| ≤ vMin / 2}
    have hE_lb : ∀ m, ∀ ω ∈ E m, ∀ hKT : K ≤ T m, ∀ k : Fin K,
        vMin / 2 ≤ sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) :=
      fun m ω hω hKT k ↦ by linarith [(abs_le.mp (hω hKT k)).1, hvMin_le k]
    have hE_inv : ∀ m, ∀ ω ∈ E m, ∀ hKT : K ≤ T m,
        pcaEigMat (M.obs (N m) (T m) ω) K hKT *
          (pcaEigMat (M.obs (N m) (T m) ω) K hKT)⁻¹ = 1 := fun m ω hω hKT ↦ by
      rw [pcaEigMat_def, inv_diagonal_of_ne_zero
        (fun k ↦ sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k))
        (fun k ↦ by linarith [hE_lb m ω hω hKT k]),
        Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; rw [mul_inv_cancel₀ (by linarith [hE_lb m ω hω hKT i])]
      · rfl
    have hE_vec : ∀ m, ∀ ω ∈ E m, ∀ hKT : K ≤ T m, ∀ w : Fin K → ℝ,
        vecNorm w ≤ (2 / vMin) * vecNorm (pcaEigMat (M.obs (N m) (T m) ω) K hKT *ᵥ w) :=
      fun m ω hω hKT w ↦ by
        refine (sq_le_sq₀ (vecNorm_nonneg _) (mul_nonneg (by positivity) (vecNorm_nonneg _))).mp ?_
        rw [vecNorm_apply, vecSqNorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          mul_pow, vecNorm_apply, vecSqNorm_apply,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hVk : (pcaEigMat (M.obs (N m) (T m) ω) K hKT *ᵥ w) k =
            sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) * w k := by
          simp only [pcaEigMat_def, Matrix.mulVec_diagonal]
        rw [hVk, mul_pow, ← mul_assoc]
        have hle1 : (1 : ℝ) ≤ (2 / vMin) ^ 2 *
            (sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k)) ^ 2 := by
          have h1 : 1 ≤ (2 / vMin) * sampleGramEig (M.obs (N m) (T m) ω) (Fin.castLE hKT k) := by
            have := hE_lb m ω hω hKT k
            rw [div_mul_eq_mul_div, one_le_div hvMin_pos]; linarith
          simpa [mul_pow] using pow_le_pow_left₀ zero_le_one h1 2
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _))
    let r2 : ι → ℝ := fun m ↦ (T m : ℝ) ^ (2 / deltaEps) * (N m : ℝ) ^ (-(1 / 2 : ℝ))
    let rRough : ι → ℝ := fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ)) + r2 m
    have hr2_nn : ∀ᶠ m in l, 0 ≤ r2 m := .of_forall fun _ ↦ by positivity
    have h124 := piF124_terms_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF gProj deltaEps hA1
    obtain ⟨Ccov, hCcov_nn, hCcov_bd⟩ := eps_cov_rowSum_bound hA1
    let term3Rough : ι → Ω → ℝ := fun m _ ↦ Real.sqrt K * Ccov * (T m : ℝ) ^ (-(1 / 2 : ℝ))
    have hterm3Rough : IsBigOProb μ l term3Rough (fun m ↦ (T m : ℝ) ^ (-(1 / 2 : ℝ))) :=
      isBigOProb_of_det_le (M := Real.sqrt K * Ccov) (by positivity) (.of_forall fun m _ ↦ by
        dsimp [term3Rough]
        rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    let diffMax : ι → Ω → ℝ := fun m ω ↦
      if hKT : K ≤ T m then
        let RNT := rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
          (M.factorMat (T m) ω) M.loadings
        (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
          vecNorm (fun k ↦ Fhat m ω t k - ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j)
      else 0
    have hdiffMax_rough : IsBigOProb μ l diffMax rRough := by
      have hsum_bd := isBigOProb_const_mul (2 / vMin)
        (isBigOProb_add (.of_forall fun _ ↦ by positivity) hr2_nn hterm3Rough h124)
      refine isBigOProb_of_good_nonneg_le E hE_prob ?_ hsum_bd
      filter_upwards [hFhat, hT_lim.eventually_ge_atTop 1, hN_lim.eventually_ge_atTop 1]
        with m ⟨hKT, hmF⟩ hmT hmN ω hω
      refine ⟨by dsimp only [diffMax]; simp only [hKT, ↓reduceDIte]; exact fold_max_zero_nonneg _ _,
        ?_⟩
      dsimp only [diffMax]; simp only [hKT, ↓reduceDIte]
      have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdec := pca_factor_residual_decomp μ hmT hmN M ω (hmF ω) (hE_inv m ω hω hKT)
      refine max_residual_le_of_piF3_bound μ hmT hmN M ω (hmF ω) hvMin_pos
        (hE_inv m ω hω hKT) (hE_vec m ω hω hKT) (by positivity) fun t ↦ ?_
      refine (hdec.2.2.2.1 t).trans ?_
      have hrow : ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t| ≤ Ccov * (N m : ℝ) := by
        calc ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t|
            = ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) t s| :=
              Finset.sum_congr rfl fun s _ ↦ by rw [epsCovMat_symm μ M (N m) (T m) s t]
          _ = ∑ s : Fin (T m), |∑ i : Fin (N m),
                ∫ ω', M.eps ((t.1 : ℤ) + 1) i.1 ω' * M.eps ((s.1 : ℤ) + 1) i.1 ω' ∂μ| :=
              Finset.sum_congr rfl fun s _ ↦ by rw [epsCovMat_apply]
          _ ≤ Ccov * (N m : ℝ) := hCcov_bd (N m) (T m) t
      calc ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) *
            vecNorm (fun s ↦ epsCovMat μ M (N m) (T m) s t)
          ≤ ((T m : ℝ) * (N m : ℝ))⁻¹ * Real.sqrt ((K : ℝ) * (T m : ℝ)) *
              (Ccov * (N m : ℝ)) := by
            gcongr; exact epsCovMat_col_vecNorm_le μ M (N m) (T m) t hCcov_nn hrow
        _ = term3Rough m ω := by
            dsimp only [term3Rough]
            rw [Real.sqrt_mul (Nat.cast_nonneg K), ← inv_mul_sqrt_eq_rpow_neg_half hT_pos]
            field_simp [hT_pos.ne', hN_pos.ne']
    have hRNT_bd := rotMatrixNT_frobenius_isBigOProb μ l T N hT_lim hN_lim M SigmaL SigmaF
      gProj deltaEps hA1 E vMin hvMin_pos hE_prob hE_lb Fhat hFhat
    have hF_max := factorMat_max_vecNorm_isBigOProb μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1
    have hfhat_max : IsBigOProb μ l
        (fun m ω ↦ (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦ vecNorm (Fhat m ω t))
        (fun m ↦ Real.sqrt (Real.log (T m : ℝ))) := by
      have hdiff_log : IsBigOProb μ l diffMax (fun m ↦ Real.sqrt (Real.log (T m : ℝ))) :=
        isBigOProb_of_rate_nonneg_le (M := 2) two_pos
          (rate43_le_two_sqrt_log_eventually hT_lim hN_lim hRate1) hdiffMax_rough
      have hRNT_F_max : IsBigOProb μ l
          (fun m ω ↦ (if hKT : K ≤ T m then
              ‖rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω)
                (M.factorMat (T m) ω) M.loadings‖
            else 0) *
            ((Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦
              vecNorm (M.F ((s.1 : ℤ) + 1) ω)))
          (fun m ↦ Real.sqrt (Real.log (T m : ℝ))) := by
        simpa only [one_mul] using isBigOProb_mul hRNT_bd hF_max
      refine isBigOProb_of_nonneg_le ?_ (isBigOProb_add_same hdiff_log hRNT_F_max)
      filter_upwards [hFhat] with m ⟨hKT, _⟩ ω
      have hdiff_nn : 0 ≤ diffMax m ω := by
        dsimp only [diffMax]; simp only [hKT, ↓reduceDIte]; exact fold_max_zero_nonneg _ _
      refine ⟨fold_max_zero_nonneg _ _, (Finset.fold_max_le _).mpr
        ⟨add_nonneg hdiff_nn
          (mul_nonneg (by simp only [hKT, ↓reduceDIte]; exact norm_nonneg _)
            (fold_max_zero_nonneg _ _)),
        fun t ht ↦ ?_⟩⟩
      let RNT := rotMatrixNT (M.obs (N m) (T m) ω) hKT (Fhat m ω) (M.factorMat (T m) ω) M.loadings
      have hsplit : Fhat m ω t = fun k ↦
          (Fhat m ω t k - ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j) +
          ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j := by ext k; ring
      have hle1 : vecNorm (fun k ↦ Fhat m ω t k -
          ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j) ≤ diffMax m ω := by
        dsimp only [diffMax]; simp only [hKT, ↓reduceDIte]
        exact le_fold_max_zero (Finset.univ : Finset (Fin (T m)))
          (fun s ↦ vecNorm (fun k ↦ Fhat m ω s k - ∑ j : Fin K, RNT k j * M.F ((s.1 : ℤ) + 1) ω j))
          ht
      have hle2 : vecNorm (fun k ↦ ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j) ≤
          (if h : K ≤ T m then ‖rotMatrixNT (M.obs (N m) (T m) ω) h (Fhat m ω)
            (M.factorMat (T m) ω) M.loadings‖ else 0) *
          ((Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦
            vecNorm (M.F ((s.1 : ℤ) + 1) ω)) := by
        simp only [hKT, ↓reduceDIte]
        exact (vecNorm_mulVec_le RNT (M.F ((t.1 : ℤ) + 1) ω)).trans
          (mul_le_mul_of_nonneg_left
            (le_fold_max_zero (Finset.univ : Finset (Fin (T m)))
              (fun s ↦ vecNorm (M.F ((s.1 : ℤ) + 1) ω)) ht) (norm_nonneg _))
      calc vecNorm (Fhat m ω t)
          ≤ vecNorm (fun k ↦ Fhat m ω t k -
              ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j) +
            vecNorm (fun k ↦ ∑ j : Fin K, RNT k j * M.F ((t.1 : ℤ) + 1) ω j) := by
              nth_rw 1 [hsplit]; exact vecNorm_add_le _ _
        _ ≤ diffMax m ω + _ := add_le_add hle1 hle2
    let term3Sharp : ι → Ω → ℝ := fun m ω ↦
      Ccov * (T m : ℝ)⁻¹ *
        ((Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦ vecNorm (Fhat m ω s))
    have hterm3Sharp : IsBigOProb μ l term3Sharp
        (fun m ↦ Real.sqrt (Real.log (T m : ℝ)) / (T m : ℝ)) := by
      have h1 : IsBigOProb μ l term3Sharp (fun m ↦ (T m : ℝ)⁻¹ * Real.sqrt (Real.log (T m : ℝ))) :=
        by simpa only [term3Sharp, mul_assoc] using
          isBigOProb_const_mul Ccov (isBigOProb_mul_det (fun m ↦ (T m : ℝ)⁻¹) hfhat_max)
      refine isBigOProb_of_rate_nonneg_le (M := 1) one_pos
        ((hT_lim.eventually_ge_atTop 2).mono fun m _ ↦ ⟨by positivity, ?_⟩) h1
      rw [one_mul, div_eq_mul_inv, mul_comm]
    have hfinal := isBigOProb_const_mul (2 / vMin)
      (isBigOProb_add (.of_forall fun _ ↦ by positivity) hr2_nn hterm3Sharp h124)
    refine isBigOProb_of_good_nonneg_le E hE_prob ?_ hfinal
    filter_upwards [hFhat, hT_lim.eventually_ge_atTop 1, hN_lim.eventually_ge_atTop 1]
      with m ⟨hKT, hmF⟩ hmT hmN ω hω
    refine ⟨by simp only [hKT, ↓reduceDIte]; exact fold_max_zero_nonneg _ _, ?_⟩
    simp only [hKT, ↓reduceDIte]
    have hT_pos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdec := pca_factor_residual_decomp μ hmT hmN M ω (hmF ω) (hE_inv m ω hω hKT)
    refine max_residual_le_of_piF3_bound μ hmT hmN M ω (hmF ω) hvMin_pos
      (hE_inv m ω hω hKT) (hE_vec m ω hω hKT)
      (mul_nonneg (by positivity) (fold_max_zero_nonneg _ _)) fun t ↦ ?_
    refine (hdec.2.2.2.2.1 t).trans ?_
    let Fmax := (Finset.univ : Finset (Fin (T m))).fold max 0 fun s ↦ vecNorm (Fhat m ω s)
    have hFmax_nn : 0 ≤ Fmax := fold_max_zero_nonneg _ _
    have hrow : ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t| ≤ Ccov * (N m : ℝ) := by
      calc ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t|
          = ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) t s| :=
            Finset.sum_congr rfl fun s _ ↦ by rw [epsCovMat_symm μ M (N m) (T m) s t]
        _ = ∑ s : Fin (T m), |∑ i : Fin (N m),
              ∫ ω', M.eps ((t.1 : ℤ) + 1) i.1 ω' * M.eps ((s.1 : ℤ) + 1) i.1 ω' ∂μ| :=
            Finset.sum_congr rfl fun s _ ↦ by rw [epsCovMat_apply]
        _ ≤ Ccov * (N m : ℝ) := hCcov_bd (N m) (T m) t
    calc ((T m : ℝ) * (N m : ℝ))⁻¹ *
          ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t| * vecNorm (Fhat m ω s)
        ≤ ((T m : ℝ) * (N m : ℝ))⁻¹ *
            ∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t| * Fmax := by
          gcongr with s hs
          exact le_fold_max_zero (Finset.univ : Finset (Fin (T m)))
            (fun s ↦ vecNorm (Fhat m ω s)) hs
      _ = ((T m : ℝ) * (N m : ℝ))⁻¹ *
            ((∑ s : Fin (T m), |epsCovMat μ M (N m) (T m) s t|) * Fmax) := by
          rw [← Finset.sum_mul]
      _ ≤ ((T m : ℝ) * (N m : ℝ))⁻¹ * ((Ccov * (N m : ℝ)) * Fmax) := by gcongr
      _ = term3Sharp m ω := by
          dsimp only [term3Sharp, Fmax]; field_simp [hT_pos.ne', hN_pos.ne']

end Prop1Eq42

end Papers.arxiv_2508_11619
