module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.InformationTheory.DifferentialPrivacy.RelPrivacy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_09388.DPFanoPacking
public import Papers.arxiv_2507_09388.LinkModel
public import Papers.arxiv_2507_09388.TwoLevelCoupling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2507_09388.NonparametricUpper

/-!
# Nonparametric and Parametric $\ell_\infty$ Lower Bounds (Theorems 2.4, Remark 1, 3.4, 3.2)

Formalizes the unified two-level DP-Fano engine, top-$k$-to-$\ell_\infty$ transfer,
Theorem 2.4 (`edge_nonparametric_ranking_lower_bound*`), Remark 1
(`edge_parametric_linf_lower_bound`), Theorem 3.4 (`indiv_nonparametric_ranking_lower_bound*`),
Theorem 3.2 (`indiv_parametric_linf_lower_bound`), and exact-recovery $\delta$-regime boundary
counterexamples (Formalization Note 4) for `arXiv:2507.09388v1`.

## Formalization notes
In Theorems 2.4 (`2_Edge_Privacy.tex:264`) and 3.4 (`3_Individual_Privacy.tex:207`), the
denominator $m \log n \cdot n^{10 m} / \varepsilon$ in the bound
$\delta < c_0 (m \log n \cdot n^{10 m} / \varepsilon)^{-1}$ vanishes at $m = 0$ ($u = 0$),
making the reciprocal expression undefined and leaving $\delta$ unconstrained. When unconstrained
$\delta$ permits $\delta = 1$, deterministic Copeland succeeds under both edge and individual DP
(`edge_copeland_succeeds_at_delta_one`, `indiv_copeland_succeeds_at_delta_one`). We use
$\delta \le \tfrac{1}{8}(\max(m, 1)\log n \cdot n^{e(m)}/\varepsilon)^{-1}$ with $e(0) = 1$ and
$e(m) = 10 m$ for $m \ge 1$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Section 6: Unified two-level DP-Fano engine and top-$k$-to-$\ell_\infty$ transfer -/

private lemma twoLevel_fano_lower_bound {X : Type*} [MeasurableSpace X]
    {n k u : ℕ} {ν₁ ν₂ S_eff ε δ η : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hS : 0 < S_eff)
    (hk : u < k) (hkn : k + u < n)
    (hu_bound : (2 * u : ℝ) ≤
      (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)))
    (hn_large : packLogThresh ν₁ ν₂ ≤ Real.log n)
    (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hδ : δ ≤ (1 / 8) * (((max u 1 : ℕ) : ℝ) * Real.log n *
      (n : ℝ) ^ (if u = 0 then 1 else 10 * u) / ε)⁻¹)
    (hη_rate : η ≤ Real.sqrt (min ν₁ (1 / 2) * min ν₂ 1 * Real.log n / (2048 * S_eff)) ∨
      η ≤ min ν₁ (1 / 2) * min ν₂ 1 * Real.log n / (640 * S_eff * ε))
    {Adj : X → X → Prop} {P : (Fin n → Fin n → ℝ) → Measure X}
    (hP : ∀ ρ, IsPairwiseProbMatrix ρ → IsProbabilityMeasure (P ρ))
    {d : X → X → ℝ} (hd_nn : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun z : X × X ↦ d z.1 z.2)
    (hchain : ∀ x y : X, d x y ≤ 10 * (16 * ((max u 1 : ℕ) : ℝ) * S_eff * η) →
      ∃ t : ℕ, (t : ℝ) ≤ 10 * (16 * ((max u 1 : ℕ) : ℝ) * S_eff * η) ∧ AdjChain Adj t x y)
    (hmodel : ∀ ρ₁ ρ₂, IsPairwiseProbMatrix ρ₁ → IsPairwiseProbMatrix ρ₂ →
      (∀ e : Pair n, 1 / 4 ≤ ρ₂ e.fst e.snd ∧ ρ₂ e.fst e.snd ≤ 3 / 4) →
      (∃ C : Measure (X × X), IsProbabilityMeasure C ∧
        C.map Prod.fst = P ρ₁ ∧ C.map Prod.snd = P ρ₂ ∧ Integrable (fun z ↦ d z.1 z.2) C ∧
        ∫ z, d z.1 z.2 ∂C ≤ (S_eff / n) * ∑ e : Pair n, |ρ₁ e.fst e.snd - ρ₂ e.fst e.snd|) ∧
      klDiv (P ρ₁) (P ρ₂) ≤
        ENNReal.ofReal (8 * (S_eff / n) * ∑ e : Pair n, (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) ^ 2))
    (M : Kernel X (Finset (Fin n))) [IsMarkovKernel M]
    (hM : IsRelDifferentiallyPrivate Adj M ε δ) :
    ∃ S : Finset (Fin n), S.card = k ∧
      (1 / 10 : ℝ) ≤ (M ∘ₘ P (twoLevelMatrix S η)).real
        {Shat | 2 * u < setHammingDist Shat S} := by
  obtain ⟨I, hI4, hI_up, hlog_I, hI_k, hI_sep, hI_diam⟩ :=
    exists_topK_packing hν₁ hν₂ hk hkn hu_bound hn_large
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hu1_pos : (0 : ℝ) < (max u 1 : ℕ) := by exact_mod_cast (by omega : 0 < max u 1)
  set D : ℝ := 16 * ((max u 1 : ℕ) : ℝ) * S_eff * η
  set β : ℝ := 256 * ((max u 1 : ℕ) : ℝ) * S_eff * η ^ 2
  let B : Finset (Fin n) → Set (Finset (Fin n)) := fun S ↦ {Shat | setHammingDist Shat S ≤ 2 * u}
  have hpair (S₁ S₂ : Finset (Fin n)) := hmodel (twoLevelMatrix S₁ η) (twoLevelMatrix S₂ η)
    (isPairwiseProbMatrix_twoLevelMatrix S₁ hη0.le (by linarith))
    (isPairwiseProbMatrix_twoLevelMatrix S₂ hη0.le (by linarith))
    (fun e ↦ by simp only [twoLevelMatrix_def]; split_ifs <;> constructor <;> linarith)
  have hcheck : (1 / 10 : ℝ) ≤ max (1 - (β + Real.log 2) / Real.log I.card)
      (0.45 * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        10 * ((I.card : ℝ) - 1) * D * δ) := by
    have hI_ge4 : (4 : ℝ) ≤ I.card := by exact_mod_cast hI4
    have hI_pos : (0 : ℝ) < I.card := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4 : 2 * Real.log 2 ≤ Real.log I.card := by
      simpa [Real.log_pow] using Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by linarith)
    have hlog_pos : 0 < Real.log I.card := by linarith
    rcases hη_rate with hnp | hpr
    · refine le_max_of_le_left ?_
      have := lt_min hν₁ (by norm_num : (0 : ℝ) < 1 / 2); have := lt_min hν₂ zero_lt_one
      have hsq := pow_le_pow_left₀ hη0.le hnp 2
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hsq
      have : β ≤ (1 / 4) * Real.log I.card := by dsimp [β]; nlinarith
      have := (div_le_iff₀ hlog_pos).mpr (by linarith : β + Real.log 2 ≤ (3 / 4) * Real.log I.card)
      linarith
    · refine le_max_of_le_right ?_
      rw [le_div_iff₀ (by positivity)] at hpr
      have hpr' : 10 * ε * D ≤ (1 / 2) * Real.log I.card := by dsimp [D]; nlinarith
      have hexp_le : Real.exp (10 * ε * D) ≤ (I.card : ℝ) - 1 := by
        have hsq : Real.exp ((1 / 2) * Real.log I.card) ^ 2 = (I.card : ℝ) := by
          rw [sq, ← Real.exp_add, show (1 / 2) * Real.log I.card + (1 / 2) * Real.log I.card =
            Real.log I.card by ring, Real.exp_log hI_pos]
        exact (Real.exp_le_exp.mpr hpr').trans
          (by nlinarith [Real.exp_pos ((1 / 2) * Real.log I.card), hsq])
      rw [min_eq_left ((one_le_div (Real.exp_pos _)).mpr hexp_le), mul_one]
      set E4 : ℕ := if u = 0 then 1 else 4 * u; set E10 : ℕ := if u = 0 then 1 else 10 * u
      have hI_le_nE : (I.card : ℝ) ≤ (n : ℝ) ^ E10 :=
        (by exact_mod_cast hI_up : (I.card : ℝ) ≤ (n : ℝ) ^ E4).trans
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n))
            (by dsimp [E4, E10]; split_ifs <;> omega))
      have hlogI_le : Real.log I.card ≤ 4 * ((max u 1 : ℕ) : ℝ) * Real.log n := by
        have h1 := Real.log_le_log hI_pos (by exact_mod_cast hI_up : (I.card : ℝ) ≤ (n : ℝ) ^ E4)
        rw [Real.log_pow] at h1
        have : (E4 : ℝ) ≤ 4 * ((max u 1 : ℕ) : ℝ) := by
          exact_mod_cast (by dsimp [E4]; split_ifs <;> omega : E4 ≤ 4 * max u 1)
        nlinarith
      have h10D : 10 * D ≤ 2 * ((max u 1 : ℕ) : ℝ) * Real.log n / ε :=
        (le_div_iff₀ hε).mpr (by nlinarith)
      set A : ℝ := ((max u 1 : ℕ) : ℝ) * Real.log n * (n : ℝ) ^ E10 / ε
      have hA_pos : 0 < A := by positivity
      have hprod : 10 * ((I.card : ℝ) - 1) * D ≤ 2 * A :=
        (show 10 * ((I.card : ℝ) - 1) * D = ((I.card : ℝ) - 1) * (10 * D) by ring).trans_le <|
          (mul_le_mul (by linarith : (I.card : ℝ) - 1 ≤ (n : ℝ) ^ E10) h10D (by positivity)
            (by positivity)).trans_eq (by dsimp [A]; ring)
      have h_delta : 10 * ((I.card : ℝ) - 1) * D * δ ≤ 1 / 4 :=
        (mul_le_mul hprod hδ hδ0 (by positivity)).trans_eq (by field_simp [hA_pos.ne']; ring)
      linarith
  have htest := hcheck.trans (dpFano_testing_lower_bound (B := B) (by omega : 2 ≤ I.card)
    (fun S _ ↦ hP _ (isPairwiseProbMatrix_twoLevelMatrix S hη0.le (by linarith)))
    (fun _ _ ↦ MeasurableSet.of_discrete)
    (fun S₁ h₁ S₂ h₂ hne ↦ Set.disjoint_left.mpr fun Shat hS₁ hS₂ ↦ by
      have := setHammingDist_comm S₁ Shat ▸ setHammingDist_triangle S₁ Shat S₂
      have := hI_sep S₁ h₁ S₂ h₂ hne
      simp only [B, Set.mem_ofPred_eq] at hS₁ hS₂
      omega)
    Adj M hd_nn hd_meas (by positivity) (by positivity) hε.le hδ0
    (fun S₁ h₁ S₂ h₂ _ ↦ (hpair S₁ S₂).2.trans (ENNReal.ofReal_le_ofReal <| by
      have hdiam : (setHammingDist S₁ S₂ : ℝ) ≤ 8 * ((max u 1 : ℕ) : ℝ) := by
        exact_mod_cast hI_diam S₁ h₁ S₂ h₂
      calc
        8 * (S_eff / n) *
            ∑ e : Pair n, (twoLevelMatrix S₁ η e.fst e.snd - twoLevelMatrix S₂ η e.fst e.snd) ^ 2
          ≤ 8 * (S_eff / n) * (4 * (setHammingDist S₁ S₂ : ℝ) * (n : ℝ) * η ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_pair_twoLevelMatrix_bounds S₁ S₂ hη0.le).2
              (by positivity)
        _ ≤ 8 * (S_eff / n) * (4 * (8 * ((max u 1 : ℕ) : ℝ)) * (n : ℝ) * η ^ 2) :=
            mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
        _ = β := by dsimp [β]; field_simp [hn_pos.ne']; ring)) hM hchain
    (fun S₁ h₁ S₂ h₂ _ ↦ let ⟨C, hCp, hCf, hCs, hCi, hCle⟩ := (hpair S₁ S₂).1
      ⟨C, hCp, hCf, hCs, hCi, hCle.trans <| by
        have hdiam : (setHammingDist S₁ S₂ : ℝ) ≤ 8 * ((max u 1 : ℕ) : ℝ) := by
          exact_mod_cast hI_diam S₁ h₁ S₂ h₂
        calc
          (S_eff / n) *
              ∑ e : Pair n, |twoLevelMatrix S₁ η e.fst e.snd - twoLevelMatrix S₂ η e.fst e.snd|
            ≤ (S_eff / n) * (2 * (setHammingDist S₁ S₂ : ℝ) * (n : ℝ) * η) :=
              mul_le_mul_of_nonneg_left (sum_pair_twoLevelMatrix_bounds S₁ S₂ hη0.le).1
                (by positivity)
          _ ≤ (S_eff / n) * (2 * (8 * ((max u 1 : ℕ) : ℝ)) * (n : ℝ) * η) :=
              mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
          _ = D := by dsimp [D]; field_simp [hn_pos.ne']; ring⟩))
  obtain ⟨S, hS, hge⟩ : ∃ S ∈ I, (1 / 10 : ℝ) ≤ (M ∘ₘ P (twoLevelMatrix S η)).real (B S)ᶜ := by
    by_contra hall; push Not at hall
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < I.card))] at htest
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega : 0 < I.card)) hall
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hlt; linarith
  exact ⟨S, hI_k S hS, by rwa [show (B S)ᶜ = {Shat : Finset (Fin n) | 2 * u < setHammingDist Shat S}
    by ext Shat; simp [B]] at hge⟩

private lemma linf_lower_bound_of_topK_exact {X : Type*} [MeasurableSpace X]
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) {Adj : X → X → Prop}
    {P : (Fin n → Fin n → ℝ) → Measure X}
    (hP : ∀ ρ, IsPairwiseProbMatrix ρ → IsProbabilityMeasure (P ρ))
    {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂)
    {ε δ η : ℝ} (hη0 : 0 < η) (hηF : η ≤ F 1 - 1 / 2)
    (htopK : ∀ K : Kernel X (Finset (Fin n)), IsMarkovKernel K →
      IsRelDifferentiallyPrivate Adj K ε δ →
      ∃ S : Finset (Fin n), S.card = k ∧
        (1 / 10 : ℝ) ≤ (K ∘ₘ P (twoLevelMatrix S η)).real {Shat | 0 < setHammingDist Shat S})
    (M : Kernel X (EuclideanSpace ℝ (Fin n))) [IsMarkovKernel M]
    (hM : IsRelDifferentiallyPrivate Adj M ε δ)
    (hInt : ∀ θ ∈ ParamBall n, Integrable (fun v ↦ ‖WithLp.ofLp (v - θ)‖)
      (M ∘ₘ P (parametricProbMatrix F θ))) :
    ∃ θ ∈ ParamBall n, (1 / (5 * κ₁)) * η ≤
      ∫ v, ‖WithLp.ofLp (v - θ)‖ ∂(M ∘ₘ P (parametricProbMatrix F θ)) := by
  obtain ⟨a, ha0, ha1, hFa⟩ :=
    exists_twoLevelParam_of_continuous hF.symm hF.contDiff.continuous hη0.le hηF
  have ha_ge : (4 / κ₁) * η ≤ a := by
    have hlip := hF.abs_sub_le a 0
    rw [hFa, hF.apply_zero, sub_zero, show 1 / 2 + η - 1 / 2 = η by ring, abs_of_pos hη0,
      abs_of_nonneg ha0] at hlip
    rw [div_mul_eq_mul_div, div_le_iff₀ hF.κ₁_pos]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (mul_pos (div_pos (by norm_num) hF.κ₁_pos) hη0) ha_ge
  let topF : EuclideanSpace ℝ (Fin n) → Finset (Fin n) := fun v ↦ topKSet (WithLp.ofLp v) k
  have hofLp_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ WithLp.ofLp v) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
  have htopF_meas : Measurable topF := (measurable_topKSet n k).comp hofLp_cont.measurable
  obtain ⟨S, hS_card, hprob_ge⟩ := htopK (M.map topF)
    ⟨fun x ↦ ⟨by rw [Kernel.map_apply M htopF_meas,
      Measure.map_apply htopF_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
    fun x y hAdj ↦ by
      rw [Kernel.map_apply M htopF_meas, Kernel.map_apply M htopF_meas]
      exact (hM hAdj).map htopF_meas
  let θ : EuclideanSpace ℝ (Fin n) := twoLevelParam S a
  have hθ_mem : θ ∈ ParamBall n := twoLevelParam_mem_paramBall (by omega) S ha0 ha1
  have hρ_eq : parametricProbMatrix F θ = twoLevelMatrix S η :=
    parametricProbMatrix_twoLevelParam hF.symm S hFa
  have _ : IsProbabilityMeasure (P (parametricProbMatrix F θ)) :=
    hP _ (isPairwiseProbMatrix_parametric hF θ)
  have hsub : topF ⁻¹' {Shat | 0 < setHammingDist Shat S} ⊆
      {v : EuclideanSpace ℝ (Fin n) | a / 2 ≤ ‖WithLp.ofLp (v - θ)‖} := fun v hv ↦ by
    by_contra hle; have hlt : ‖WithLp.ofLp (v - θ)‖ < a / 2 := not_le.mp hle
    have hstrict : ∀ i ∈ S, ∀ j ∉ S, WithLp.ofLp v j < WithLp.ofLp v i := fun i hi j hj ↦ by
      have hvi : |WithLp.ofLp v i - WithLp.ofLp θ i| < a / 2 :=
        (norm_le_pi_norm (WithLp.ofLp (v - θ)) i).trans_lt hlt
      have hvj : |WithLp.ofLp v j - WithLp.ofLp θ j| < a / 2 :=
        (norm_le_pi_norm (WithLp.ofLp (v - θ)) j).trans_lt hlt
      have : WithLp.ofLp θ i - WithLp.ofLp θ j = a := by
        simp only [θ, twoLevelParam_apply, hi, hj, ↓reduceIte]; ring
      rw [abs_lt] at hvi hvj; linarith
    have heq : topF v = S := eq_of_isTopKSet_of_strict
      ((isTopKSet_iff (WithLp.ofLp v) k S).mpr ⟨hS_card, fun i hi j hj ↦ (hstrict i hi j hj).le⟩)
      (isTopKSet_topKSet (WithLp.ofLp v) (by omega)) hstrict
    have hpos : 0 < setHammingDist (topF v) S := hv; rw [heq, setHammingDist_self] at hpos; omega
  have hmap_eq : ((M.map topF) ∘ₘ P (twoLevelMatrix S η)).real {Shat | 0 < setHammingDist Shat S} =
      (M ∘ₘ P (parametricProbMatrix F θ)).real (topF ⁻¹' {Shat | 0 < setHammingDist Shat S}) := by
    rw [← hρ_eq, Measure.real, Measure.real,
      ← Measure.map_comp (P (parametricProbMatrix F θ)) M htopF_meas,
      Measure.map_apply htopF_meas MeasurableSet.of_discrete]
  have hmarkov : (a / 2) * (M ∘ₘ P (parametricProbMatrix F θ)).real
      {v : EuclideanSpace ℝ (Fin n) | a / 2 ≤ ‖WithLp.ofLp (v - θ)‖} ≤
      ∫ v, ‖WithLp.ofLp (v - θ)‖ ∂(M ∘ₘ P (parametricProbMatrix F θ)) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
      (hInt θ hθ_mem).integrableOn (measurableSet_le measurable_const
        (hofLp_cont.comp (continuous_id.sub continuous_const)).norm.measurable) fun _ hv ↦ hv).trans
      (setIntegral_le_integral (hInt θ hθ_mem) (ae_of_all _ fun _ ↦ norm_nonneg _))
  refine ⟨θ, hθ_mem, (show (1 / (5 * κ₁)) * η ≤ (a / 2) * (1 / 10) by
    have : (1 / (5 * κ₁)) * η = ((4 / κ₁) * η) / 20 := by field_simp [hF.κ₁_pos.ne']; ring
    linarith).trans <|
    (mul_le_mul_of_nonneg_left ((hmap_eq ▸ hprob_ge).trans (measureReal_mono hsub))
      (by linarith)).trans hmarkov⟩

private noncomputable def rateConst (F : ℝ → ℝ) (ν₁ ν₂ : ℝ) : ℝ :=
  min (min (1 / 4) (F 1 - 1 / 2))
    (min (Real.sqrt (min ν₁ (1 / 2) * min ν₂ 1 / 2048) / 2) (min ν₁ (1 / 2) * min ν₂ 1 / 1280))

private lemma rateConst_pos {F : ℝ → ℝ} (hF_mono : StrictMono F) (hF_symm : ∀ x, F x = 1 - F (-x))
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) : 0 < rateConst F ν₁ ν₂ := by
  have := lt_min hν₁ (by norm_num : (0 : ℝ) < 1 / 2); have := lt_min hν₂ zero_lt_one
  have hF0 : F 0 = 1 / 2 := by have h := hF_symm 0; simp only [neg_zero] at h; linarith
  exact lt_min (lt_min (by norm_num) (by linarith [hF_mono zero_lt_one]))
    (lt_min (by positivity) (by positivity))

private lemma rate_eta_props {F : ℝ → ℝ} {ν₁ ν₂ c S_eff ε logn : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hc0 : 0 < c) (hc : c ≤ rateConst F ν₁ ν₂) (hS : 0 < S_eff) (hε : 0 < ε) (hlogn : 0 < logn)
    (hr : Real.sqrt (logn / S_eff) + logn / (S_eff * ε) ≤ 1) :
    let η := c * (Real.sqrt (logn / S_eff) + logn / (S_eff * ε))
    (0 < η ∧ η ≤ 1 / 4 ∧ η ≤ F 1 - 1 / 2) ∧
      (η ≤ Real.sqrt (min ν₁ (1 / 2) * min ν₂ 1 * logn / (2048 * S_eff)) ∨
        η ≤ min ν₁ (1 / 2) * min ν₂ 1 * logn / (640 * S_eff * ε)) := by
  have := lt_min hν₁ (by norm_num : (0 : ℝ) < 1 / 2); have := lt_min hν₂ zero_lt_one
  have hle : c * (Real.sqrt (logn / S_eff) + logn / (S_eff * ε)) ≤ rateConst F ν₁ ν₂ := by nlinarith
  refine ⟨⟨mul_pos hc0 (by positivity), hle.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hle.trans ((min_le_left _ _).trans (min_le_right _ _))⟩, ?_⟩
  rcases le_total (logn / (S_eff * ε)) (Real.sqrt (logn / S_eff)) with hle' | hle'
  · refine Or.inl <| (mul_le_mul (hc.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith : Real.sqrt (logn / S_eff) + logn / (S_eff * ε) ≤ 2 * Real.sqrt (logn / S_eff))
      (by positivity) (by positivity)).trans_eq ?_
    rw [show (Real.sqrt (min ν₁ (1 / 2) * min ν₂ 1 / 2048) / 2) * (2 * Real.sqrt (logn / S_eff)) =
      Real.sqrt (min ν₁ (1 / 2) * min ν₂ 1 / 2048) * Real.sqrt (logn / S_eff) by ring,
      ← Real.sqrt_mul (by positivity)]; congr 1; ring
  · exact Or.inr <| (mul_le_mul (hc.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (by linarith : Real.sqrt (logn / S_eff) + logn / (S_eff * ε) ≤ 2 * (logn / (S_eff * ε)))
      (by positivity) (by positivity)).trans_eq (by ring)

private lemma parametric_ranking_of_twoLevel {X : Type*} [MeasurableSpace X]
    {n k u : ℕ} (hk : u < k) (hkn : k + u < n) {F : ℝ → ℝ}
    (hF_symm : ∀ x, F x = 1 - F (-x)) (hF_cont : Continuous F)
    {P : (Fin n → Fin n → ℝ) → Measure X} (M : Kernel X (Finset (Fin n)))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hηF : η ≤ F 1 - 1 / 2)
    (h : ∃ S : Finset (Fin n), S.card = k ∧
      (1 / 10 : ℝ) ≤ (M ∘ₘ P (twoLevelMatrix S η)).real
        {Shat | 2 * u < setHammingDist Shat S}) :
    ∃ θ ∈ ParamBall n, parametricProbMatrix F θ ∈ NonparamClass n k u hk hkn η ∧
      (1 / 10 : ℝ) ≤ (M ∘ₘ P (parametricProbMatrix F θ)).real
        {Shat | 2 * u < setHammingDist Shat
          (topKSet (avgWinProb (parametricProbMatrix F θ)) k)} := by
  obtain ⟨S, hS_card, hge⟩ := h
  obtain ⟨a, ha0, ha1, hFa⟩ := exists_twoLevelParam_of_continuous hF_symm hF_cont hη0.le hηF
  obtain ⟨htop, hgap⟩ := topKSet_and_gapAt_twoLevelMatrix hk hkn hS_card hη0
  refine ⟨twoLevelParam S a, twoLevelParam_mem_paramBall (by omega) S ha0 ha1, ?_, ?_⟩
  · rw [parametricProbMatrix_twoLevelParam hF_symm S hFa]
    exact mem_nonparamClass_iff.mpr
      ⟨isPairwiseProbMatrix_twoLevelMatrix S hη0.le (by linarith), hgap.symm.le⟩
  · rwa [parametricProbMatrix_twoLevelParam hF_symm S hFa, htop]

/-! ### Section 7: Theorems 2.4, Remark 1, 3.4, and 3.2 -/

private lemma edge_twoLevel_fano {n k m : ℕ} {ν₁ ν₂ p ε δ η : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hk : m < k) (hkn : k + m < n)
    (hm_bound : (2 * m : ℝ) ≤
      (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)))
    (hn_large : packLogThresh ν₁ ν₂ ≤ Real.log n)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hδ : δ ≤ (1 / 8) * (((max m 1 : ℕ) : ℝ) * Real.log n *
      (n : ℝ) ^ (if m = 0 then 1 else 10 * m) / ε)⁻¹)
    (hη_rate : η ≤ Real.sqrt (min ν₁ (1 / 2) * min ν₂ 1 * Real.log n / (2048 * (n * p))) ∨
      η ≤ min ν₁ (1 / 2) * min ν₂ 1 * Real.log n / (640 * (n * p) * ε))
    (M : Kernel (EdgeDataset n) (Finset (Fin n))) [IsMarkovKernel M]
    (hM : IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ) :
    ∃ S : Finset (Fin n), S.card = k ∧
      (1 / 10 : ℝ) ≤ (M ∘ₘ edgeDataMeasure p (twoLevelMatrix S η)).real
        {Shat | 2 * m < setHammingDist Shat S} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set D : ℝ := 16 * ((max m 1 : ℕ) : ℝ) * (n * p) * η
  let d : EdgeDataset n → EdgeDataset n → ℝ := fun Y₁ Y₂ ↦
    if ∀ e, Y₁ e = .unobserved ↔ Y₂ e = .unobserved then (hammingDist Y₁ Y₂ : ℝ) else 10 * D + 1
  exact twoLevel_fano_lower_bound (S_eff := n * p) (d := d) hν₁ hν₂ (mul_pos hn_pos hp0) hk hkn
    hm_bound hn_large hε hδ0 hη0 hη1 hδ hη_rate
    (fun _ hρ ↦ isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ)
    (fun Y₁ Y₂ ↦ by dsimp [d]; split_ifs <;> positivity) .of_discrete
    (fun Y₁ Y₂ hle ↦ by
      have hsame : ∀ e, Y₁ e = .unobserved ↔ Y₂ e = .unobserved := by
        by_contra hnot; simp only [d, hnot, ↓reduceIte] at hle; linarith [show 0 ≤ D by positivity]
      rw [show d Y₁ Y₂ = (hammingDist Y₁ Y₂ : ℝ) from
        ite_eq_left_iff.mpr fun h ↦ absurd hsame h] at hle
      exact ⟨hammingDist Y₁ Y₂, hle, adjChain_of_coordStep
        (Inv := fun A B ↦ ∀ e, A e = .unobserved ↔ B e = .unobserved)
        (fun A B e₀ hAB e ↦ by by_cases he : e = e₀ <;> simp [Function.update, he, hAB e])
        (fun A B e₀ hAB hne ↦ edgeSwapAdj_iff.mpr <| Or.inl ⟨e₀,
          fun h0 ↦ hne (by rw [Function.update_self] at h0; rw [h0, (hAB e₀).mp h0]),
          fun h0 ↦ hne (by rw [(hAB e₀).mpr h0, h0]),
          fun e he ↦ Function.update_of_ne he _ B⟩) hsame⟩)
    (fun ρ₁ ρ₂ hρ₁ hρ₂ hmid ↦ by
      have h := edgeDataMeasure_coupling_and_kl hp0.le hp1 hρ₁ hρ₂ hmid (10 * D + 1)
      rw [show (n : ℝ) * p / n = p by field_simp [hn_pos.ne']]
      exact ⟨let ⟨C, a, b, c, e, f⟩ := h.1; ⟨C, a, b, c, e, f.le⟩, h.2⟩) M hM

private lemma indiv_twoLevel_fano_of_rate {F : ℝ → ℝ} {n k u m L : ℕ} {ν₁ ν₂ ε δ : ℝ}
    (hF_mono : StrictMono F) (hF_symm : ∀ x, F x = 1 - F (-x))
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hk : u < k) (hkn : k + u < n) (hm_pos : 0 < m) (hL_pos : 0 < L)
    (hu_bound : (2 * u : ℝ) ≤
      (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)))
    (hn_large : packLogThresh ν₁ ν₂ ≤ Real.log n) (hε : 0 < ε) (hδ0 : 0 ≤ δ)
    (hrate : Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε) ≤ 1)
    (hδ : δ ≤ (1 / 8) * (((max u 1 : ℕ) : ℝ) * Real.log n *
      (n : ℝ) ^ (if u = 0 then 1 else 10 * u) / ε)⁻¹)
    (M : Kernel (IndivDataset n m L) (Finset (Fin n))) [IsMarkovKernel M]
    (hM : IsRelDifferentiallyPrivate IndivAdjacent M ε δ) :
    let η := (rateConst F ν₁ ν₂ / 4) *
      (Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε))
    ∃ S : Finset (Fin n), S.card = k ∧
      (1 / 10 : ℝ) ≤ (M ∘ₘ indivDataMeasure m L (twoLevelMatrix S η)).real
        {Shat | 2 * u < setHammingDist Shat S} := by
  have hn2 : 2 ≤ n := by omega
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hc0 := rateConst_pos hF_mono hF_symm hν₁ hν₂
  have hS_pos : 0 < 4 * (m : ℝ) * L / n := by positivity
  have hsq : Real.sqrt (Real.log n / (4 * (m : ℝ) * L / n)) =
      (1 / 2) * Real.sqrt (n * Real.log n / (m * L)) := by
    rw [show Real.log n / (4 * (m : ℝ) * L / n) = (1 / 2) ^ 2 * (n * Real.log n / (m * L)) by
      field_simp [hn_pos.ne', hmR.ne', hLR.ne']; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlin : Real.log n / (4 * (m : ℝ) * L / n * ε) = (1 / 4) * (n * Real.log n / (m * L * ε)) :=
    by field_simp [hn_pos.ne', hmR.ne', hLR.ne', hε.ne']
  have hcmp : (rateConst F ν₁ ν₂ / 4) *
      (Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε)) ≤
      rateConst F ν₁ ν₂ * (Real.sqrt (Real.log n / (4 * (m : ℝ) * L / n)) +
        Real.log n / (4 * (m : ℝ) * L / n * ε)) := by
    rw [hsq, hlin]; nlinarith [Real.sqrt_nonneg (n * Real.log n / (m * L))]
  have ⟨⟨_, hη1', _⟩, hsplit'⟩ := rate_eta_props hν₁ hν₂ hc0 le_rfl hS_pos hε hlog
    (by rw [hsq, hlin]
        have hs_nn : 0 ≤ Real.sqrt (n * Real.log n / (m * L)) := Real.sqrt_nonneg _
        have hd_nn : 0 ≤ (n : ℝ) * Real.log n / ((m : ℝ) * (L : ℝ) * ε) := by positivity
        linarith [hrate])
  have hcard_inv : (Fintype.card (Pair n) : ℝ)⁻¹ ≤ 4 / (n : ℝ) ^ 2 := by
    rw [card_pair_real]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    rw [inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
  exact twoLevel_fano_lower_bound (S_eff := 4 * (m : ℝ) * L / n)
    (d := fun D₁ D₂ : IndivDataset n m L ↦ (hammingDist D₁ D₂ : ℝ)) hν₁ hν₂ hS_pos hk hkn hu_bound
    hn_large hε hδ0 (mul_pos (by positivity) (by positivity)) (hcmp.trans hη1') hδ
    (hsplit'.imp (hcmp.trans ·) (hcmp.trans ·))
    (fun _ hρ ↦ isProbabilityMeasure_indivDataMeasure hn2 hρ) (fun _ _ ↦ Nat.cast_nonneg _)
    (fun s _ ↦ by
      classical
      rw [show _ ⁻¹' s = ⋃ z ∈ Finset.univ.filter (fun z : IndivDataset n m L × _ ↦
          (hammingDist z.1 z.2 : ℝ) ∈ s), {z.1} ×ˢ {z.2} by ext ⟨a, b⟩; simp]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun z _ ↦
        (measurableSet_singleton z.1).prod (measurableSet_singleton z.2))
    (fun D₁ D₂ hle ↦ ⟨hammingDist D₁ D₂, hle, adjChain_of_coordStep (Inv := fun _ _ ↦ True)
      (fun _ _ _ _ ↦ trivial)
      (fun _ B k₀ _ _ ↦ indivAdjacent_iff.mpr ⟨k₀, fun k hk ↦ Function.update_of_ne hk _ B⟩)
      trivial⟩)
    (fun ρ₁ ρ₂ hρ₁ hρ₂ hmid ↦ by
      have h := indivDataMeasure_coupling_and_kl (m := m) (L := L) hn2 hρ₁ hρ₂ hmid
      have hcoef : (m : ℝ) * L * (Fintype.card (Pair n) : ℝ)⁻¹ ≤ 4 * (m : ℝ) * L / n / n :=
        (mul_le_mul_of_nonneg_left hcard_inv (by positivity)).trans_eq (by ring)
      exact ⟨let ⟨C, a, b, c, e, f⟩ := h.1
        ⟨C, a, b, c, e, f.trans (mul_le_mul_of_nonneg_right hcoef
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))⟩,
        h.2.trans <| ENNReal.ofReal_le_ofReal <| by
          have hs := Finset.sum_nonneg fun (e : Pair n) (_ : e ∈ Finset.univ) ↦
            sq_nonneg (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd)
          nlinarith [mul_le_mul_of_nonneg_right hcoef hs]⟩) M hM

/-- **Theorem 2.4 (`thm: nonparametric ranking lower bound`, `2_Edge_Privacy.tex`)**: under edge
DP (`EdgeSwapAdj`, hence also `EdgeAdjacent`), no $(\varepsilon, \delta)$-DP estimator achieves
failure probability $< 1 / 10$ over $\widetilde\Theta(k, m, c)$ at gap
$c \cdot \frac{\log n}{n p \varepsilon}$. -/
theorem edge_nonparametric_ranking_lower_bound {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k m : ℕ} (hk : m < k) (hkn : k + m < n), N₀ ≤ n →
      (2 * m : ℝ) ≤ (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)) →
      ∀ {p ε δ : ℝ}, 0 < p → p ≤ 1 → 0 < ε → 0 ≤ δ → Real.log n / (n * p * ε) ≤ 1 →
      δ ≤ (1 / 8) * (((max m 1 : ℕ) : ℝ) * Real.log n *
        (n : ℝ) ^ (if m = 0 then 1 else 10 * m) / ε)⁻¹ →
      ∀ M : Kernel (EdgeDataset n) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ →
      ∃ ρ ∈ NonparamClass n k m hk hkn (c * (Real.log n / (n * p * ε))),
        (1 / 10 : ℝ) ≤ (M ∘ₘ edgeDataMeasure p ρ).real
          {Shat | 2 * m < setHammingDist Shat (topKSet (avgWinProb ρ) k)} := by
  have := lt_min hν₁ (by norm_num : (0 : ℝ) < 1 / 2); have := lt_min hν₂ zero_lt_one
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_packLogThresh ν₁ ν₂
  let c : ℝ := min (1 / 4) (min ν₁ (1 / 2) * min ν₂ 1 / 640)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc, N₀, fun {n k m} hk hkn hn hm_bound {p ε δ} hp0 hp1 hε hδ0 hrate hδ M _ hM ↦ ?_⟩
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hη0 : 0 < c * (Real.log n / (n * p * ε)) := mul_pos hc (by positivity)
  have hη1 : c * (Real.log n / (n * p * ε)) ≤ 1 / 4 :=
    ((mul_le_mul_of_nonneg_left hrate hc.le).trans_eq (mul_one c)).trans (min_le_left _ _)
  obtain ⟨S, hS_card, hge⟩ := edge_twoLevel_fano hν₁ hν₂ hk hkn hm_bound (hN₀ _ hn) hp0 hp1 hε hδ0
    hη0 hη1 hδ
    (Or.inr <| (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by ring))
    M hM
  obtain ⟨htop, hgap⟩ := topKSet_and_gapAt_twoLevelMatrix hk hkn hS_card hη0
  exact ⟨twoLevelMatrix S _, mem_nonparamClass_iff.mpr
    ⟨isPairwiseProbMatrix_twoLevelMatrix S hη0.le (by linarith), hgap.symm.le⟩, by rwa [htop]⟩

/-- **Theorem 2.4 (parametric restriction)**: edge-DP top-$k$ ranking lower bound on the parametric
family $\rho_{ij} = F(\theta_i - \theta_j)$, $\theta \in \Theta_0$, at
$c\bigl(\sqrt{\frac{\log n}{n p}} + \frac{\log n}{n p \varepsilon}\bigr)$ for continuous (A0)
link $F$. -/
theorem edge_parametric_ranking_lower_bound {F : ℝ → ℝ} (hF_mono : StrictMono F)
    (hF_symm : ∀ x, F x = 1 - F (-x)) (hF_cont : Continuous F)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k m : ℕ} (hk : m < k) (hkn : k + m < n), N₀ ≤ n →
      (2 * m : ℝ) ≤ (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)) →
      ∀ {p ε δ : ℝ}, 0 < p → p ≤ 1 → 0 < ε → 0 ≤ δ →
      Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε) ≤ 1 →
      δ ≤ (1 / 8) * (((max m 1 : ℕ) : ℝ) * Real.log n *
        (n : ℝ) ^ (if m = 0 then 1 else 10 * m) / ε)⁻¹ →
      ∀ M : Kernel (EdgeDataset n) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ →
      ∃ θ ∈ ParamBall n,
        parametricProbMatrix F θ ∈ NonparamClass n k m hk hkn
          (c * (Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε))) ∧
        (1 / 10 : ℝ) ≤ (M ∘ₘ edgeDataMeasure p (parametricProbMatrix F θ)).real
          {Shat | 2 * m < setHammingDist Shat
            (topKSet (avgWinProb (parametricProbMatrix F θ)) k)} := by
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_packLogThresh ν₁ ν₂
  have hc := rateConst_pos hF_mono hF_symm hν₁ hν₂
  refine ⟨rateConst F ν₁ ν₂, hc, N₀,
    fun {n k m} hk hkn hn hm_bound {p ε δ} hp0 hp1 hε hδ0 hrate hδ M _ hM ↦ ?_⟩
  obtain ⟨⟨hη0, hη1, hηF⟩, hsplit⟩ := rate_eta_props hν₁ hν₂ hc le_rfl
    (mul_pos (Nat.cast_pos.mpr (by omega)) hp0) hε
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hrate
  exact parametric_ranking_of_twoLevel hk hkn hF_symm hF_cont M hη0 hη1 hηF <|
    edge_twoLevel_fano hν₁ hν₂ hk hkn hm_bound (hN₀ _ hn) hp0 hp1 hε hδ0 hη0 hη1 hδ
      (by simpa [mul_assoc] using hsplit) M hM

/-- **Theorem 2.4 (combined non-private and private rate)**: edge-DP top-$k$ ranking lower bound
over $\Theta(k, m, c)$ at $c\bigl(\sqrt{\frac{\log n}{n p}} + \frac{\log n}{n p \varepsilon}\bigr)$.
-/
theorem edge_nonparametric_ranking_lower_bound_combined {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k m : ℕ} (hk : m < k) (hkn : k + m < n), N₀ ≤ n →
      (2 * m : ℝ) ≤ (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)) →
      ∀ {p ε δ : ℝ}, 0 < p → p ≤ 1 → 0 < ε → 0 ≤ δ →
      Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε) ≤ 1 →
      δ ≤ (1 / 8) * (((max m 1 : ℕ) : ℝ) * Real.log n *
        (n : ℝ) ^ (if m = 0 then 1 else 10 * m) / ε)⁻¹ →
      ∀ M : Kernel (EdgeDataset n) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ →
      ∃ ρ ∈ NonparamClass n k m hk hkn
          (c * (Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε))),
        (1 / 10 : ℝ) ≤ (M ∘ₘ edgeDataMeasure p ρ).real
          {Shat | 2 * m < setHammingDist Shat (topKSet (avgWinProb ρ) k)} := by
  have hlog := isRegularLink_logisticLink
  obtain ⟨c, hc, N₀, hthm⟩ :=
    edge_parametric_ranking_lower_bound hlog.strictMono hlog.symm hlog.contDiff.continuous hν₁ hν₂
  exact ⟨c, hc, N₀, fun {n k m} hk hkn hn hm_bound {p ε δ} hp0 hp1 hε hδ0 hrate hδ M hMark hM ↦
    let ⟨θ, _, hmem, hge⟩ := hthm hk hkn hn hm_bound hp0 hp1 hε hδ0 hrate hδ M hMark hM
    ⟨parametricProbMatrix logisticLink θ, hmem, hge⟩⟩

/-- **Theorem 2.4 (`m = 0` exact-recovery specialization)**: exact top-$k$ recovery under edge DP
when $\delta \le \tfrac{1}{8}(n \log n / \varepsilon)^{-1}$. -/
theorem edge_nonparametric_ranking_lower_bound_exact :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k : ℕ} (hk : 0 < k) (hkn : k < n), N₀ ≤ n →
      ∀ {p ε δ : ℝ}, 0 < p → p ≤ 1 → 0 < ε → 0 ≤ δ →
      Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε) ≤ 1 →
      δ ≤ (1 / 8) * ((n : ℝ) * Real.log n / ε)⁻¹ →
      ∀ M : Kernel (EdgeDataset n) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ →
      ∃ ρ ∈ NonparamClass n k 0 hk (by omega)
          (c * (Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε))),
        (1 / 10 : ℝ) ≤ (M ∘ₘ edgeDataMeasure p ρ).real
          {Shat | Shat ≠ topKSet (avgWinProb ρ) k} := by
  obtain ⟨c, hc, N₀, hthm⟩ := edge_nonparametric_ranking_lower_bound_combined
    (ν₁ := 1 / 2) (ν₂ := 1) (by norm_num) zero_lt_one
  refine ⟨c, hc, N₀, fun {n k} hk hkn hn {p ε δ} hp0 hp1 hε hδ0 hrate hδ M hMark hM ↦ ?_⟩
  obtain ⟨ρ, hρ, hge⟩ := hthm hk (by omega) hn
    (by rw [Nat.cast_zero, mul_zero]; positivity) hp0 hp1 hε hδ0 hrate
    (by simpa [mul_comm] using hδ) M hMark hM
  exact ⟨ρ, hρ, by convert hge using 2; ext Shat; simp⟩

/-- **Remark 1 (`rem:top-k-to-l-infty-LB`, `2_Edge_Privacy.tex`)**: under edge DP (`EdgeSwapAdj`)
and `IsRegularLink F κ₁ κ₂`, any $(\varepsilon, \delta)$-DP estimator $M$ of $\theta^* \in \Theta_0$
suffers worst-case $\ell_\infty$ error at least
$c\bigl(\sqrt{\frac{\log n}{n p}} + \frac{\log n}{n p \varepsilon}\bigr)$. -/
theorem edge_parametric_linf_lower_bound {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → ∀ {p ε δ : ℝ}, 0 < p → p ≤ 1 → 0 < ε → 0 ≤ δ →
      Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε) ≤ 1 →
      δ ≤ (1 / 8) * ((n : ℝ) * Real.log n / ε)⁻¹ →
      ∀ M : Kernel (EdgeDataset n) (EuclideanSpace ℝ (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate EdgeSwapAdj M ε δ →
      (∀ θ ∈ ParamBall n, Integrable (fun v ↦ ‖WithLp.ofLp (v - θ)‖)
        (M ∘ₘ edgeDataMeasure p (parametricProbMatrix F θ))) →
      ∃ θ ∈ ParamBall n,
        c * (Real.sqrt (Real.log n / (n * p)) + Real.log n / (n * p * ε)) ≤
          ∫ v, ‖WithLp.ofLp (v - θ)‖ ∂(M ∘ₘ edgeDataMeasure p (parametricProbMatrix F θ)) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_packLogThresh (1 / 2) 1
  have hcη := rateConst_pos hF.strictMono hF.symm (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  refine ⟨(1 / (5 * κ₁)) * rateConst F (1 / 2) 1,
    mul_pos (div_pos one_pos (by linarith [hF.κ₁_pos])) hcη, N₀,
    fun {n} hn {p ε δ} hp0 hp1 hε hδ0 hrate hδ M _ hM hInt ↦ ?_⟩
  obtain ⟨⟨hη0, hη1, hηF⟩, hsplit⟩ := rate_eta_props (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    hcη le_rfl (mul_pos (Nat.cast_pos.mpr (by omega)) hp0) hε
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hrate
  obtain ⟨θ, hθ, hle⟩ := linf_lower_bound_of_topK_exact (k := n / 2) (by omega) (by omega)
    (P := edgeDataMeasure p) (fun _ hρ ↦ isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hρ)
    hF hη0 hηF (fun K _ hK ↦ by
      simpa using edge_twoLevel_fano (ν₁ := 1 / 2) (ν₂ := 1) (m := 0) (k := n / 2) (by norm_num)
        zero_lt_one (by omega) (by omega)
        (by rw [Nat.cast_zero, mul_zero]; positivity)
        (hN₀ n hn) hp0 hp1 hε hδ0 hη0 hη1 (by simpa [mul_comm] using hδ)
        (by simpa [mul_assoc] using hsplit) K hK) M hM hInt
  exact ⟨θ, hθ, by rwa [mul_assoc]⟩

/-- **Theorem 3.4 (parametric restriction)**: individual-DP top-$k$ ranking lower bound on the
parametric family $\rho_{ij} = F(\theta_i - \theta_j)$, $\theta \in \Theta_0$, for continuous (A0)
link $F$. -/
theorem indiv_parametric_ranking_lower_bound {F : ℝ → ℝ} (hF_mono : StrictMono F)
    (hF_symm : ∀ x, F x = 1 - F (-x)) (hF_cont : Continuous F)
    {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k u m L : ℕ} (hk : u < k) (hkn : k + u < n),
      N₀ ≤ n → 0 < m → 0 < L →
      (2 * u : ℝ) ≤ (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)) →
      ∀ {ε δ : ℝ}, 0 < ε → 0 ≤ δ →
      Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε) ≤ 1 →
      δ ≤ (1 / 8) * (((max u 1 : ℕ) : ℝ) * Real.log n *
        (n : ℝ) ^ (if u = 0 then 1 else 10 * u) / ε)⁻¹ →
      ∀ M : Kernel (IndivDataset n m L) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate IndivAdjacent M ε δ →
      ∃ θ ∈ ParamBall n,
        parametricProbMatrix F θ ∈ NonparamClass n k u hk hkn
          (c * (Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε))) ∧
        (1 / 10 : ℝ) ≤ (M ∘ₘ indivDataMeasure m L (parametricProbMatrix F θ)).real
          {Shat | 2 * u < setHammingDist Shat
            (topKSet (avgWinProb (parametricProbMatrix F θ)) k)} := by
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_packLogThresh ν₁ ν₂
  have hc0 := rateConst_pos hF_mono hF_symm hν₁ hν₂
  refine ⟨rateConst F ν₁ ν₂ / 4, div_pos hc0 (by norm_num), N₀,
    fun {n k u m L} hk hkn hn hm_pos hL_pos hu_bound {ε δ} hε hδ0 hrate hδ M _ hM ↦ ?_⟩
  obtain ⟨⟨hη0, hη1, hηF⟩, _⟩ := rate_eta_props hν₁ hν₂ (div_pos hc0 (by norm_num : (0 : ℝ) < 4))
    (div_le_self hc0.le (by norm_num : (1 : ℝ) ≤ 4))
    (mul_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hL_pos)) hε
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    hrate
  exact parametric_ranking_of_twoLevel hk hkn hF_symm hF_cont M hη0 hη1 hηF <|
    indiv_twoLevel_fano_of_rate hF_mono hF_symm hν₁ hν₂ hk hkn hm_pos hL_pos
      hu_bound (hN₀ _ hn) hε hδ0 hrate hδ M hM

/-- **Theorem 3.4 (`thm: individual nonparametric ranking lower bound`,
`3_Individual_Privacy.tex`)**: under individual DP (`IndivAdjacent`), no $(\varepsilon, \delta)$-DP
estimator achieves failure probability $< 1 / 10$ over $\Theta(k, u, c)$ at separation
$c\bigl(\sqrt{\frac{n \log n}{m L}} + \frac{n \log n}{m L \varepsilon}\bigr)$. -/
theorem indiv_nonparametric_ranking_lower_bound {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k u m L : ℕ} (hk : u < k) (hkn : k + u < n),
      N₀ ≤ n → 0 < m → 0 < L →
      (2 * u : ℝ) ≤ (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)) →
      ∀ {ε δ : ℝ}, 0 < ε → 0 ≤ δ →
      Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε) ≤ 1 →
      δ ≤ (1 / 8) * (((max u 1 : ℕ) : ℝ) * Real.log n *
        (n : ℝ) ^ (if u = 0 then 1 else 10 * u) / ε)⁻¹ →
      ∀ M : Kernel (IndivDataset n m L) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate IndivAdjacent M ε δ →
      ∃ ρ ∈ NonparamClass n k u hk hkn
          (c * (Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε))),
        (1 / 10 : ℝ) ≤ (M ∘ₘ indivDataMeasure m L ρ).real
          {Shat | 2 * u < setHammingDist Shat (topKSet (avgWinProb ρ) k)} := by
  have hlog := isRegularLink_logisticLink
  obtain ⟨c, hc, N₀, hthm⟩ :=
    indiv_parametric_ranking_lower_bound hlog.strictMono hlog.symm hlog.contDiff.continuous hν₁ hν₂
  exact ⟨c, hc, N₀,
    fun {n k u m L} hk hkn hn hm_pos hL_pos hu_bound {ε δ} hε hδ0 hrate hδ M hMark hM ↦
    let ⟨θ, _, hmem, hge⟩ := hthm hk hkn hn hm_pos hL_pos hu_bound hε hδ0 hrate hδ M hMark hM
    ⟨parametricProbMatrix logisticLink θ, hmem, hge⟩⟩

/-- **Theorem 3.4 (`u = 0` exact-recovery specialization)**: exact top-$k$ recovery under
individual DP when $\delta \le \tfrac{1}{8}(n \log n / \varepsilon)^{-1}$. -/
theorem indiv_nonparametric_ranking_lower_bound_exact :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n k m L : ℕ} (hk : 0 < k) (hkn : k < n),
      N₀ ≤ n → 0 < m → 0 < L → ∀ {ε δ : ℝ}, 0 < ε → 0 ≤ δ →
      Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε) ≤ 1 →
      δ ≤ (1 / 8) * ((n : ℝ) * Real.log n / ε)⁻¹ →
      ∀ M : Kernel (IndivDataset n m L) (Finset (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate IndivAdjacent M ε δ →
      ∃ ρ ∈ NonparamClass n k 0 hk (by omega)
          (c * (Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε))),
        (1 / 10 : ℝ) ≤ (M ∘ₘ indivDataMeasure m L ρ).real
          {Shat | Shat ≠ topKSet (avgWinProb ρ) k} := by
  obtain ⟨c, hc, N₀, hthm⟩ := indiv_nonparametric_ranking_lower_bound
    (ν₁ := 1 / 2) (ν₂ := 1) (by norm_num) zero_lt_one
  refine ⟨c, hc, N₀, fun {n k m L} hk hkn hn hm_pos hL_pos {ε δ} hε hδ0 hrate hδ M hMark hM ↦ ?_⟩
  obtain ⟨ρ, hρ, hge⟩ := hthm hk (by omega) hn hm_pos hL_pos
    (by rw [Nat.cast_zero, mul_zero]; positivity) hε hδ0 hrate
    (by simpa [mul_comm] using hδ) M hMark hM
  exact ⟨ρ, hρ, by convert hge using 2; ext Shat; simp⟩

/-- **Theorem 3.2 (`thm: individual-privacy-lower`, `3_Individual_Privacy.tex`)**: under individual
DP (`IndivAdjacent`) and `IsRegularLink F κ₁ κ₂`, any $(\varepsilon, \delta)$-DP estimator $M$ of
$\theta^* \in \Theta_0$ suffers worst-case $\ell_\infty$ error at least
$c\bigl(\sqrt{\frac{n \log n}{m L}} + \frac{n \log n}{m L \varepsilon}\bigr)$. -/
theorem indiv_parametric_linf_lower_bound {F : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hF : IsRegularLink F κ₁ κ₂) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ {n m L : ℕ}, N₀ ≤ n → 0 < m → 0 < L → ∀ {ε δ : ℝ}, 0 < ε → 0 ≤ δ →
      Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε) ≤ 1 →
      δ ≤ (1 / 8) * ((n : ℝ) * Real.log n / ε)⁻¹ →
      ∀ M : Kernel (IndivDataset n m L) (EuclideanSpace ℝ (Fin n)), IsMarkovKernel M →
      IsRelDifferentiallyPrivate IndivAdjacent M ε δ →
      (∀ θ ∈ ParamBall n, Integrable (fun v ↦ ‖WithLp.ofLp (v - θ)‖)
        (M ∘ₘ indivDataMeasure m L (parametricProbMatrix F θ))) →
      ∃ θ ∈ ParamBall n,
        c * (Real.sqrt (n * Real.log n / (m * L)) + n * Real.log n / (m * L * ε)) ≤
          ∫ v, ‖WithLp.ofLp (v - θ)‖ ∂(M ∘ₘ indivDataMeasure m L (parametricProbMatrix F θ)) := by
  obtain ⟨N₀, _, hN₀⟩ := exists_nat_packLogThresh (1 / 2) 1
  have hc0 := rateConst_pos hF.strictMono hF.symm (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  refine ⟨(1 / (5 * κ₁)) * (rateConst F (1 / 2) 1 / 4),
    mul_pos (div_pos one_pos (by linarith [hF.κ₁_pos])) (by positivity), N₀,
    fun {n m L} hn hm_pos hL_pos {ε δ} hε hδ0 hrate hδ M _ hM hInt ↦ ?_⟩
  obtain ⟨⟨hη0, _, hηF⟩, _⟩ := rate_eta_props (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
    (div_pos hc0 (by norm_num : (0 : ℝ) < 4)) (div_le_self hc0.le (by norm_num : (1 : ℝ) ≤ 4))
    (mul_pos (Nat.cast_pos.mpr hm_pos) (Nat.cast_pos.mpr hL_pos)) hε
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast (by omega : 1 < n))))
    hrate
  obtain ⟨θ, hθ, hle⟩ := linf_lower_bound_of_topK_exact (k := n / 2) (by omega) (by omega)
    (P := indivDataMeasure m L) (fun _ hρ ↦ isProbabilityMeasure_indivDataMeasure (by omega) hρ)
    hF hη0 hηF (fun K _ hK ↦ by
      simpa using indiv_twoLevel_fano_of_rate (F := F) (ν₁ := 1 / 2) (ν₂ := 1) (u := 0)
        (k := n / 2) hF.strictMono hF.symm (by norm_num) zero_lt_one (by omega) (by omega) hm_pos
        hL_pos (by rw [Nat.cast_zero, mul_zero]; positivity) (hN₀ n hn) hε hδ0 hrate
        (by simpa [mul_comm] using hδ) K hK)
    M hM hInt
  exact ⟨θ, hθ, by rwa [mul_assoc]⟩

/-! ### Section 8: Formalization Note 4 (`m = 0` / `u = 0` degeneracy and necessity of `δ` bound) -/

private lemma isRelDifferentiallyPrivate_delta_one {X Θ : Type*} [MeasurableSpace X]
    [MeasurableSpace Θ] (Adj : X → X → Prop) (M : Kernel X Θ) [IsMarkovKernel M]
    (ε : ℝ) : IsRelDifferentiallyPrivate Adj M ε 1 := by
  intro x y _; rw [isApproxIndistinguishable_iff_forall]; intro E _
  rw [approxIndistinguishableReal_iff]
  have hMx : (M x).real E ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hMy : (M y).real E ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hexp : 0 ≤ Real.exp ε := (Real.exp_pos ε).le
  exact ⟨by linarith [mul_nonneg hexp (measureReal_nonneg (μ := M y) (s := E))],
    by linarith [mul_nonneg hexp (measureReal_nonneg (μ := M x) (s := E))]⟩

private lemma det_bind_measureReal_eq {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (μ : Measure X) (f : X → Θ) (hf : Measurable f)
    {s : Set Θ} (hs : MeasurableSet s) :
    (Kernel.deterministic f hf ∘ₘ μ).real s = μ.real (f ⁻¹' s) := by
  rw [Measure.real, Measure.real,
    Measure.bind_apply hs (Kernel.deterministic f hf).measurable.aemeasurable]
  have hfun : (fun x : X ↦ (Kernel.deterministic f hf x) s) = (f ⁻¹' s).indicator (fun _ ↦ 1) := by
    ext x; rw [Kernel.deterministic_apply' hf x hs]; by_cases hx : f x ∈ s <;> simp [hx]
  rw [hfun, lintegral_indicator_const (hf hs), one_mul]

private lemma gapAt_one_zero_le_sub {n : ℕ} {v : Fin n → ℝ} (hk : 0 < 1) (hkn : 1 < n)
    {a b : Fin n} (ha : a ∈ topKSet v 1) (hb : b ∉ topKSet v 1) :
    gapAt v 1 0 hk hkn ≤ v a - v b := by
  have ha' := orderStat_le_of_mem_topKSet v (by omega) (by omega) ha
  have hb' := le_orderStat_of_not_mem_topKSet v hkn hb
  rw [gapAt_def]; linarith

/-- **Formalization Note 4 (edge-DP counterexample when unconstrained $m = 0$ permits
$\delta = 1$)**: for every $c > 0$, $c_0 > 0$, and $N_0 \in \mathbb{N}$, there exist $n \ge N_0$,
$k = 1 < n$, $p = 1$, and $\varepsilon > 0$ with $\sqrt{\log n / (n p)} + \log n / (n p \varepsilon)
< \min(c_0, 1)$ such that the deterministic Copeland kernel (`edgeWinCount` top-$1$) is
$(\varepsilon, 1)$-edge-DP (`EdgeAdjacent`, hence `EdgeSwapAdj`), yet achieves failure probability
$< 1 / 10$ uniformly over `NonparamClass n 1 0 hk hkn (c * (Real.log n / (n * p * ε)))` (and
hence over the combined-rate class). -/
theorem edge_copeland_succeeds_at_delta_one {c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ ∃ hk : 0 < 1, ∃ hkn : 1 < n, ∃ p ε : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 < ε ∧
      Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε) < min c₀ 1 ∧
      let M : Kernel (EdgeDataset n) (Finset (Fin n)) :=
        Kernel.deterministic (fun Y ↦ topKSet (edgeWinCount Y) 1) .of_discrete
      IsRelDifferentiallyPrivate EdgeAdjacent M ε 1 ∧
      ∀ ρ ∈ NonparamClass n 1 0 hk hkn (c * (Real.log n / ((n : ℝ) * p * ε))),
        (M ∘ₘ edgeDataMeasure p ρ).real {Shat | Shat ≠ topKSet (avgWinProb ρ) 1} < 1 / 10 := by
  set R : ℝ := min c₀ 1; have hR_pos : 0 < R := lt_min hc₀ zero_lt_one
  set A : ℝ := (1 + 32 / c) / R; have hA_pos : 0 < A := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * A ^ 2)
  let K : ℕ := max N₀ (max 2 M₀)
  have hK2 : 2 ≤ K := (le_max_left 2 M₀).trans (le_max_right N₀ _)
  have hKM : M₀ ≤ K := (le_max_right 2 M₀).trans (le_max_right N₀ _)
  let n : ℕ := K ^ 2
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ _).trans (Nat.le_self_pow (by norm_num) K)
  have hn4 : 4 ≤ n := by dsimp [n]; nlinarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_lt : Real.log n < 2 * (K : ℝ) := by
    have hn_eq : (n : ℝ) = (K : ℝ) ^ (2 : ℕ) := by push_cast [n]; rfl
    rw [hn_eq, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hK_pos]
  have hratio_lt : Real.log n / (n : ℝ) < (R / (1 + 32 / c)) ^ 2 := by
    have hn_sq : (n : ℝ) = (K : ℝ) * (K : ℝ) := by push_cast [n]; ring
    have hK_gt : 2 * A ^ 2 < (K : ℝ) := hM₀.trans_le (by exact_mod_cast hKM)
    have h2K : 2 / (K : ℝ) < 1 / A ^ 2 := by
      rw [div_lt_div_iff₀ hK_pos (sq_pos_of_pos hA_pos)]; linarith
    have hinvA : 1 / A ^ 2 = (R / (1 + 32 / c)) ^ 2 := by dsimp [A]; field_simp
    calc Real.log n / (n : ℝ) < (2 * (K : ℝ)) / (n : ℝ) := div_lt_div_of_pos_right hlog_lt hn_pos
      _ = 2 / (K : ℝ) := by rw [hn_sq]; field_simp [hK_pos.ne']
      _ < (R / (1 + 32 / c)) ^ 2 := hinvA ▸ h2K
  have hsqrt_lt : Real.sqrt (Real.log n / (n : ℝ)) < R / (1 + 32 / c) :=
    (Real.sqrt_lt' (by positivity)).mpr hratio_lt
  let ε : ℝ := (c / 32) * Real.sqrt (Real.log n / (n : ℝ))
  have hε_pos : 0 < ε := mul_pos (by positivity) (Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos))
  have hrt_pos : 0 < Real.sqrt (Real.log n / (n : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)
  have hdiv : Real.log n / ((n : ℝ) * 1 * ε) = (32 / c) * Real.sqrt (Real.log n / (n : ℝ)) := by
    have hq_div : (Real.log n / (n : ℝ)) / Real.sqrt (Real.log n / (n : ℝ)) =
        Real.sqrt (Real.log n / (n : ℝ)) :=
      div_eq_of_eq_mul hrt_pos.ne' (Real.mul_self_sqrt (div_pos hlog_pos hn_pos).le).symm
    calc Real.log n / ((n : ℝ) * 1 * ε)
        = (32 / c) * ((Real.log n / (n : ℝ)) / Real.sqrt (Real.log n / (n : ℝ))) := by
            dsimp only [ε]; ring
      _ = (32 / c) * Real.sqrt (Real.log n / (n : ℝ)) := by rw [hq_div]
  have hrate_lt : Real.sqrt (Real.log n / ((n : ℝ) * 1)) +
      Real.log n / ((n : ℝ) * 1 * ε) < R := by
    rw [hdiv, mul_one]
    calc Real.sqrt (Real.log n / (n : ℝ)) + (32 / c) * Real.sqrt (Real.log n / (n : ℝ))
        = (1 + 32 / c) * Real.sqrt (Real.log n / (n : ℝ)) := by ring
      _ < (1 + 32 / c) * (R / (1 + 32 / c)) := mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ = R := by field_simp [(show 0 < 1 + 32 / c by positivity).ne']
  refine ⟨n, hn_N₀, zero_lt_one, by omega, 1, ε, zero_lt_one, le_rfl, hε_pos, hrate_lt,
    isRelDifferentiallyPrivate_delta_one EdgeAdjacent _ ε, fun ρ hρ ↦ ?_⟩
  rcases mem_nonparamClass_iff.mp hρ with ⟨hmat, hgap⟩
  have _ := isProbabilityMeasure_edgeDataMeasure zero_le_one le_rfl hmat
  rw [det_bind_measureReal_eq _ _ .of_discrete MeasurableSet.of_discrete]
  have hsub : (fun Y ↦ topKSet (edgeWinCount Y) 1) ⁻¹' {Shat | Shat ≠ topKSet (avgWinProb ρ) 1} ⊆
      { Y | ∃ i : Fin n, 4 * Real.sqrt ((n : ℝ) * 1 * Real.log n) + 4 * Real.log n ≤
        |edgeWinCount Y i - 1 * ((n : ℝ) * avgWinProb ρ i - 1 / 2)| } := by
    intro Y hbad; by_contra hgood
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hgood
    have hlog_le_n : Real.log n ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    have hlog_le_rt : Real.log n ≤ Real.sqrt ((n : ℝ) * 1 * Real.log n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_one]; exact (pow_two (Real.log n)).symm ▸ mul_le_mul_of_nonneg_right hlog_le_n
        hlog_pos.le
    have hrt_prod : (n : ℝ) * Real.sqrt (Real.log n / (n : ℝ)) =
        Real.sqrt ((n : ℝ) * 1 * Real.log n) := by
      calc (n : ℝ) * Real.sqrt (Real.log n / (n : ℝ))
          = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (Real.log n / (n : ℝ)) := by
              rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((n : ℝ) ^ 2 * (Real.log n / (n : ℝ))) :=
              (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((n : ℝ) * 1 * Real.log n) := by
              congr 1; field_simp [hn_pos.ne']
    have hsep_gap : (n : ℝ) * gapAt (avgWinProb ρ) 1 0 zero_lt_one (by omega) ≥
        32 * Real.sqrt ((n : ℝ) * 1 * Real.log n) := by
      have hdiv_eq : c * (Real.log n / ((n : ℝ) * 1 * ε)) =
          32 * Real.sqrt (Real.log n / (n : ℝ)) := by
        rw [hdiv]; field_simp [hc.ne']
      calc 32 * Real.sqrt ((n : ℝ) * 1 * Real.log n)
          = (n : ℝ) * (32 * Real.sqrt (Real.log n / (n : ℝ))) := by rw [← hrt_prod]; ring
        _ = (n : ℝ) * (c * (Real.log n / ((n : ℝ) * 1 * ε))) := by rw [hdiv_eq]
        _ ≤ (n : ℝ) * gapAt (avgWinProb ρ) 1 0 zero_lt_one (by omega) :=
            mul_le_mul_of_nonneg_left hgap hn_pos.le
    have hstrict : ∀ a ∈ topKSet (avgWinProb ρ) 1, ∀ b ∉ topKSet (avgWinProb ρ) 1,
        edgeWinCount Y b < edgeWinCount Y a := fun a ha b hb ↦ by
      have hda := abs_lt.mp (hgood a); have hdb := abs_lt.mp (hgood b)
      have hgab := gapAt_one_zero_le_sub zero_lt_one (by omega) ha hb
      have hmean : 1 * ((n : ℝ) * avgWinProb ρ a - 1 / 2) -
          1 * ((n : ℝ) * avgWinProb ρ b - 1 / 2) =
          (n : ℝ) * (avgWinProb ρ a - avgWinProb ρ b) := by ring
      have hn_gab : (n : ℝ) * gapAt (avgWinProb ρ) 1 0 zero_lt_one (by omega) ≤
          (n : ℝ) * (avgWinProb ρ a - avgWinProb ρ b) :=
        mul_le_mul_of_nonneg_left hgab hn_pos.le
      linarith [hlog_le_rt, Real.sqrt_pos.mpr (show 0 < (n : ℝ) * 1 * Real.log n by positivity)]
    exact hbad (eq_of_isTopKSet_of_strict ((isTopKSet_iff _ _ _).mpr
      ⟨card_topKSet _ (by omega), fun a ha b hb ↦ (hstrict a ha b hb).le⟩)
      (isTopKSet_topKSet _ (by omega)) hstrict)
  have hconc := (measureReal_mono hsub).trans
    (edgeWinCount_concentration_all (by omega : 2 ≤ n) zero_le_one le_rfl hmat)
  have hpow : (n : ℝ) ^ (-5 : ℤ) ≤ (4 : ℝ) ^ (-5 : ℤ) := by
    rw [show (-5 : ℤ) = -(5 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    gcongr; exact_mod_cast hn4
  exact hconc.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow zero_le_two) (by norm_num))

/-- **Formalization Note 4 (individual-DP counterexample when unconstrained $u = 0$ permits
$\delta = 1$)**: for every $c > 0$, $c_0 > 0$, and $N_0 \in \mathbb{N}$, there exist
$n \ge N_0$, $k = 1 < n$, $m \ge 1$, $L = 1$, and $\varepsilon > 0$ with
$\sqrt{n \log n / m} + n \log n / (m \varepsilon) < \min(c_0, 1)$ such that the deterministic
Copeland kernel (`indivWinCount` top-$1$) is $(\varepsilon, 1)$-individually DP, yet achieves
failure probability $< 1 / 10$ uniformly over
`NonparamClass n 1 0 hk hkn (c * (n * Real.log n / (m * ε)))` (and hence over the combined
separation class). -/
theorem indiv_copeland_succeeds_at_delta_one {c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ ∃ hk : 0 < 1, ∃ hkn : 1 < n, ∃ m : ℕ, 0 < m ∧ ∃ ε : ℝ, 0 < ε ∧
      Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
        (n : ℝ) * Real.log n / ((m : ℝ) * ε) < min c₀ 1 ∧
      let M : Kernel (IndivDataset n m 1) (Finset (Fin n)) :=
        Kernel.deterministic (fun D ↦ topKSet (indivWinCount D) 1) .of_discrete
      IsRelDifferentiallyPrivate IndivAdjacent M ε 1 ∧
      ∀ ρ ∈ NonparamClass n 1 0 hk hkn (c * ((n : ℝ) * Real.log n / ((m : ℝ) * ε))),
        (M ∘ₘ indivDataMeasure m 1 ρ).real {Shat | Shat ≠ topKSet (avgWinProb ρ) 1} < 1 / 10 := by
  let n : ℕ := max N₀ 2
  have hn2 : 2 ≤ n := le_max_right _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set R : ℝ := min c₀ 1; have hR_pos : 0 < R := lt_min hc₀ zero_lt_one
  set A : ℝ := (1 + 24 / c) / R; have hA_pos : 0 < A := by positivity
  obtain ⟨m, hm_gt⟩ :=
    exists_nat_gt (max ((n : ℝ) * Real.log n) ((n : ℝ) * Real.log n * A ^ 2))
  have hm_nlog : (n : ℝ) * Real.log n < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hm_A : (n : ℝ) * Real.log n * A ^ 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
  have hm_pos_r : (0 : ℝ) < m := lt_trans (mul_pos hn_pos hlog_pos) hm_nlog
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_r
  have hratio_lt : (n : ℝ) * Real.log n / (m : ℝ) < (R / (1 + 24 / c)) ^ 2 := by
    have hinvA : 1 / A ^ 2 = (R / (1 + 24 / c)) ^ 2 := by dsimp [A]; field_simp
    rw [← hinvA, div_lt_div_iff₀ hm_pos_r (sq_pos_of_pos hA_pos), one_mul]
    exact hm_A
  have hsqrt_lt : Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) < R / (1 + 24 / c) :=
    (Real.sqrt_lt' (by positivity)).mpr hratio_lt
  let ε : ℝ := (c / 24) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))
  have hε_pos : 0 < ε := mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hrt_pos0 : 0 < Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdiv : (n : ℝ) * Real.log n / ((m : ℝ) * ε) =
      (24 / c) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) := by
    have hq_div : ((n : ℝ) * Real.log n / (m : ℝ)) /
        Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) =
        Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) :=
      div_eq_of_eq_mul hrt_pos0.ne'
        (Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.log n / (m : ℝ))).symm
    calc (n : ℝ) * Real.log n / ((m : ℝ) * ε)
        = (24 / c) * (((n : ℝ) * Real.log n / (m : ℝ)) /
            Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))) := by
          dsimp only [ε]; ring
      _ = (24 / c) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) := by rw [hq_div]
  have hrate_lt : Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
      (n : ℝ) * Real.log n / ((m : ℝ) * ε) < R := by
    rw [hdiv]
    calc Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
          (24 / c) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))
        = (1 + 24 / c) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) := by ring
      _ < (1 + 24 / c) * (R / (1 + 24 / c)) := mul_lt_mul_of_pos_left hsqrt_lt (by positivity)
      _ = R := by field_simp [(show 0 < 1 + 24 / c by positivity).ne']
  refine ⟨n, le_max_left _ _, zero_lt_one, by omega, m, hm_pos, ε, hε_pos, hrate_lt,
    isRelDifferentiallyPrivate_delta_one IndivAdjacent _ ε, fun ρ hρ ↦ ?_⟩
  rcases mem_nonparamClass_iff.mp hρ with ⟨hmat, hgap⟩
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := 1) hn2 hmat
  rw [det_bind_measureReal_eq _ _ .of_discrete MeasurableSet.of_discrete]
  have hsub :
      (fun D : IndivDataset n m 1 ↦ topKSet (indivWinCount D) 1) ⁻¹'
        {Shat | Shat ≠ topKSet (avgWinProb ρ) 1} ⊆
      { D : IndivDataset n m 1 | ∃ i : Fin n,
        4 * Real.sqrt ((2 * (m : ℝ) * ((1 : ℕ) : ℝ) / (n : ℝ)) * Real.log n) + 4 * Real.log n ≤
          |indivWinCount D i - (2 * (m : ℝ) * ((1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((n : ℝ) * avgWinProb ρ i - 1 / 2)| } := by
    intro D hbad; by_contra hgood
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hgood
    have hlog_le_mn : Real.log n ≤ (m : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
    have hlog_le_rt : Real.log n ≤ Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) :=
      Real.le_sqrt_of_sq_le <| (pow_two (Real.log n)).symm ▸
        mul_le_mul_of_nonneg_right hlog_le_mn hlog_pos.le
    have hsqrt2 : Real.sqrt ((2 * (m : ℝ) * ((1 : ℕ) : ℝ) / (n : ℝ)) * Real.log n) ≤
        2 * Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) := by
      rw [Nat.cast_one, mul_one, show 2 * (m : ℝ) / (n : ℝ) * Real.log n =
          2 * (((m : ℝ) / (n : ℝ)) * Real.log n) by ring, Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩)
        (Real.sqrt_nonneg _)
    have hrt_prod : (2 * (m : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) =
        2 * Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) := by
      calc (2 * (m : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))
          = 2 * (Real.sqrt (((m : ℝ) / (n : ℝ)) ^ 2) *
              Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))) := by
            rw [Real.sqrt_sq (div_pos hm_pos_r hn_pos).le]; ring
        _ = 2 * Real.sqrt (((m : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ) * Real.log n / (m : ℝ))) := by
            rw [Real.sqrt_mul (sq_nonneg _)]
        _ = 2 * Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) := by
            congr 2; field_simp [hm_pos_r.ne', hn_pos.ne']
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hsep_gap : (2 * (m : ℝ) * ((1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * (n : ℝ) *
        gapAt (avgWinProb ρ) 1 0 zero_lt_one (by omega) ≥
        48 * Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) := by
      have hdiv_eq : c * ((n : ℝ) * Real.log n / ((m : ℝ) * ε)) =
          24 * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) := by
        rw [hdiv]; field_simp [hc.ne']
      have hmn_le : 2 * (m : ℝ) / (n : ℝ) ≤
          (2 * (m : ℝ) * ((1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * (n : ℝ) := by
        rw [Nat.cast_one, mul_one, show (2 * (m : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * (n : ℝ) =
            2 * (m : ℝ) / ((n : ℝ) - 1) by field_simp [hn_pos.ne', hn1_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) hn1_pos (by linarith)
      calc 48 * Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n)
          = (2 * (m : ℝ) / (n : ℝ)) * (24 * Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))) := by
              rw [← mul_assoc _ 24 _, mul_comm (2 * (m : ℝ) / (n : ℝ)) 24, mul_assoc, hrt_prod]
              ring
        _ = (2 * (m : ℝ) / (n : ℝ)) * (c * ((n : ℝ) * Real.log n / ((m : ℝ) * ε))) := by
              rw [hdiv_eq]
        _ ≤ (2 * (m : ℝ) * ((1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * (n : ℝ) *
              gapAt (avgWinProb ρ) 1 0 zero_lt_one (by omega) :=
            mul_le_mul hmn_le hgap (by positivity) (by positivity)
    have hstrict : ∀ a ∈ topKSet (avgWinProb ρ) 1, ∀ b ∉ topKSet (avgWinProb ρ) 1,
        indivWinCount D b < indivWinCount D a := fun a ha b hb ↦ by
      have hda := abs_lt.mp (hgood a); have hdb := abs_lt.mp (hgood b)
      have hgab := gapAt_one_zero_le_sub zero_lt_one (by omega) ha hb
      set sc : ℝ := 2 * (m : ℝ) * ((1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))
      have hsc_nn : 0 ≤ sc := by positivity
      have hmean : sc * ((n : ℝ) * avgWinProb ρ a - 1 / 2) -
          sc * ((n : ℝ) * avgWinProb ρ b - 1 / 2) =
          sc * (n : ℝ) * (avgWinProb ρ a - avgWinProb ρ b) := by ring
      have hsc_gab : sc * (n : ℝ) * gapAt (avgWinProb ρ) 1 0 zero_lt_one (by omega) ≤
          sc * (n : ℝ) * (avgWinProb ρ a - avgWinProb ρ b) :=
        mul_le_mul_of_nonneg_left hgab (mul_nonneg hsc_nn hn_pos.le)
      have hrt_pos : 0 < Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) :=
        Real.sqrt_pos.mpr (by positivity)
      linarith [hlog_le_rt, hsqrt2, hsep_gap]
    exact hbad (eq_of_isTopKSet_of_strict ((isTopKSet_iff _ _ _).mpr
      ⟨card_topKSet _ (by omega), fun a ha b hb ↦ (hstrict a ha b hb).le⟩)
      (isTopKSet_topKSet _ (by omega)) hstrict)
  have hconc := (measureReal_mono hsub).trans (indivWinCount_concentration_all (m := m) (L := 1)
    hn2 hmat)
  have hpow : (n : ℝ) ^ (-5 : ℤ) ≤ (2 : ℝ) ^ (-5 : ℤ) := by
    rw [show (-5 : ℤ) = -(5 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    gcongr; exact_mod_cast hn2
  exact hconc.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow zero_le_two) (by norm_num))

end Papers.arxiv_2507_09388
