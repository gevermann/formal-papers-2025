module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Li, Ellen Vitercik, Mingwei Yang,
   "Smoothed Analysis of Online Metric Matching with a Single Sample: Beyond Metric Distortion",
   arXiv:2510.20288, https://arxiv.org/abs/2510.20288. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20288.Defs
public import Papers.arxiv_2510_20288.EuclideanCube

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_20288.MajorizationPB
import TauCeti.Probability.Distributions.PoissonBinomial.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# One-Dimensional and Unified Smoothed Optimum Lower Bounds (`arXiv:2510.20288`, Section 5.2)

Completes Section 5.2 of `arXiv:2510.20288` (*Smoothed Analysis of Online Metric Matching with a
Single Sample: Beyond Metric Distortion*):

* Proves **Lemma `lem:bound-mean-devia`** (`bound_mean_devia`, `main.tex` lines 984–986) via
  majorization (`poissonBinomial_mad_mono`) and Berend–Kontorovich
  (`binomial_mad_ge_std_div_sqrt_two`), together with a threshold-free linear lower bound
  (`bound_mean_devia_linear`) valid for all `n ≥ 1` and `σ ∈ (0, 1]`.
* Proves the unnamed integral lemma (`integral_sqrt_W_ge`, `main.tex` lines 1043–1049) via Tonelli
  / Fubini without requiring Lebesgue densities.
* Proves the `d = 1` lower bound `opt_lb_smooth_d1` (`(1 / 288) * σ * √n`) and combines it with
  `opt_lb_smooth_near_neigh` from `EuclideanCube.lean` to obtain **Lemma `lem:lb-smooth`**
  (`opt_lb_smooth`, `main.tex` lines 782–791).

## Main definitions

* `Papers.arxiv_2510_20288.intervalCount`: 1D count of points in `[x, x + L]`.
* `Papers.arxiv_2510_20288.intervalExpected`: expected 1D request count `W(x)` in `[x, x + L]`.

## Main results

* `Papers.arxiv_2510_20288.bound_mean_devia`: **Lemma `lem:bound-mean-devia`**.
* `Papers.arxiv_2510_20288.integral_sqrt_W_ge`: unnamed integral lemma (`main.tex` lines
  1043–1049).
* `Papers.arxiv_2510_20288.opt_lb_smooth_d1`: 1D case of **Lemma `lem:lb-smooth`**.
* `Papers.arxiv_2510_20288.opt_lb_smooth`: **Lemma `lem:lb-smooth`** for all `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2510_20288

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

section OneDimLowerBound

private lemma half_mad_le_abs_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Integrable Y μ) (c : ℝ) :
    (1 / 2 : ℝ) * ∫ ω, |Y ω - ∫ x, Y x ∂μ| ∂μ ≤ ∫ ω, |Y ω - c| ∂μ := by
  set m : ℝ := ∫ x, Y x ∂μ
  have hmc : |c - m| ≤ ∫ x, |Y x - c| ∂μ := by
    have hcm : c - m = ∫ x, (c - Y x) ∂μ := by
      rw [integral_sub (integrable_const c) hY, integral_const, probReal_univ, one_smul]
    rw [hcm]
    calc
      |∫ x, (c - Y x) ∂μ|
        ≤ ∫ x, |c - Y x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, |Y x - c| ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ abs_sub_comm c _)
  have htri : ∀ ω : Ω, |Y ω - m| ≤ |Y ω - c| + ∫ x, |Y x - c| ∂μ := fun ω ↦ by
    linarith [abs_sub_le (Y ω) c m, hmc]
  have hint1 : Integrable (fun ω ↦ |Y ω - m|) μ := (hY.sub (integrable_const m)).abs
  have hint2 : Integrable (fun ω ↦ |Y ω - c|) μ := (hY.sub (integrable_const c)).abs
  have hle : ∫ ω, |Y ω - m| ∂μ ≤ 2 * ∫ ω, |Y ω - c| ∂μ := by
    calc
      ∫ ω, |Y ω - m| ∂μ
        ≤ ∫ ω, (|Y ω - c| + ∫ x, |Y x - c| ∂μ) ∂μ :=
          integral_mono hint1 (hint2.add (integrable_const _)) htri
      _ = (∫ ω, |Y ω - c| ∂μ) + (∫ x, |Y x - c| ∂μ) := by
          rw [integral_add hint2 (integrable_const _), integral_const, probReal_univ, one_smul]
      _ = 2 * ∫ ω, |Y ω - c| ∂μ := by ring
  linarith

private lemma poissonBinomial_mad_ge_of_ge_one {n : ℕ} (p : Fin n → unitInterval)
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / 2) (hW : 1 ≤ ∑ i : Fin n, (p i : ℝ)) :
    Real.sqrt (∑ i : Fin n, (p i : ℝ)) / (4 * Real.sqrt 2) ≤
      ∫ k, |(k : ℝ) - ∑ i : Fin n, (p i : ℝ)| ∂poissonBinomialMeasure p := by
  set W : ℝ := ∑ i : Fin n, (p i : ℝ)
  set m : ℕ := Nat.floor (2 * W)
  have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
  have h2W_le_n : 2 * W ≤ (n : ℝ) := by
    have hsum : W ≤ (n : ℝ) * (1 / 2) := by
      calc
        W = ∑ i : Fin n, (p i : ℝ) := rfl
        _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hp i
        _ = (n : ℝ) * (1 / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hm_le_n : m ≤ n := by
    have h1 : (m : ℝ) ≤ 2 * W := Nat.floor_le (by linarith)
    exact_mod_cast (h1.trans h2W_le_n)
  set rem : ℝ := W - (m : ℝ) / 2
  have hrem_nn : 0 ≤ rem := by
    have h1 : (m : ℝ) ≤ 2 * W := Nat.floor_le (by linarith)
    dsimp only [rem]; linarith
  have hrem_lt_half : rem < 1 / 2 := by
    have h2 : 2 * W < (m : ℝ) + 1 := Nat.lt_floor_add_one (2 * W)
    dsimp only [rem]; linarith
  have hrem_mem : rem ∈ unitInterval := ⟨hrem_nn, by linarith⟩
  let halfU : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let remU : unitInterval := ⟨rem, hrem_mem⟩
  let zeroU : unitInterval := ⟨0, by norm_num, by norm_num⟩
  let q : Fin n → unitInterval := fun i ↦
    if i.1 < m then halfU else if i.1 = m then remU else zeroU
  have hq_anti : Antitone (fun i : Fin n ↦ (q i : ℝ)) := by
    intro i j hij
    dsimp only [q]
    split_ifs <;> dsimp only [halfU, remU, zeroU] <;>
      first | linarith | omega
  have hcard_lt : ∀ k : ℕ, k ≤ n → (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)).card = k := by
    intro k hk
    let f : Fin k → Fin n := fun j ↦ ⟨j.1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)
    have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) = Finset.image f Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; exact j.2
    rw [hbij, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_le : ∀ k : ℕ, k < n →
      (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k)).card = k + 1 := by
    intro k hk
    have hrew : (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ k)) =
        (Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hrew, hcard_lt (k + 1) (by omega)]
  have hq_sum : ∑ i : Fin n, (q i : ℝ) = W := by
    by_cases hmn : m = n
    · have h2W_eq : 2 * W = (n : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * W := by
          have : (m : ℝ) ≤ 2 * W := Nat.floor_le (by linarith)
          rwa [hmn] at this
        linarith
      have hterm : ∀ i : Fin n, (q i : ℝ) = 1 / 2 := fun i ↦ by
        have hi : i.1 < m := by omega
        simp [q, hi, halfU]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    · have hm_lt : m < n := lt_of_le_of_ne hm_le_n hmn
      have hrew : ∀ i : Fin n, (q i : ℝ) =
          (if i.1 < m then (1 / 2 : ℝ) else 0) + (if i = ⟨m, hm_lt⟩ then rem else 0) := by
        intro i
        dsimp only [q]
        by_cases h1 : i.1 < m
        · have hne : i ≠ ⟨m, hm_lt⟩ := by intro heq; rw [heq] at h1; exact lt_irrefl _ h1
          simp [h1, hne, halfU]
        · by_cases h2 : i.1 = m
          · have heq : i = ⟨m, hm_lt⟩ := Fin.ext h2
            simp [heq, remU]
          · have hne : i ≠ ⟨m, hm_lt⟩ := by intro heq; apply h2; exact congrArg Fin.val heq
            simp [h1, h2, hne, zeroU]
      simp_rw [hrew]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, hcard_lt m hm_le_n, nsmul_eq_mul]
      dsimp only [rem]
      ring
  have hmaj : Majorizes (fun i ↦ (q i : ℝ)) (fun i ↦ (p i : ℝ)) := by
    rw [majorizes_iff]
    obtain ⟨τ, hτ⟩ := sortDesc_eq_comp_perm (fun j ↦ (p j : ℝ))
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [sortDesc_of_antitone hq_anti]
      by_cases hkm : k ≤ m
      · have hp_le : prefixSum k (sortDesc (fun i ↦ (p i : ℝ))) ≤ (k : ℝ) * (1 / 2) := by
          rw [prefixSum_def, hτ]
          calc
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
                ((fun j ↦ (p j : ℝ)) ∘ τ) i
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (1 / 2 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hp (τ i)
            _ = (k : ℝ) * (1 / 2) := by
                simp [Finset.sum_const, hcard_lt k (le_of_lt hk), nsmul_eq_mul]
        have hq_eq : prefixSum k (fun i ↦ (q i : ℝ)) = (k : ℝ) * (1 / 2) := by
          rw [prefixSum_def]
          have hval : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), (q i : ℝ) = 1 / 2 := by
            intro i hi
            have hik : i.1 < k := (Finset.mem_filter.1 hi).2
            have him : i.1 < m := by omega
            simp [q, him, halfU]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard_lt k (le_of_lt hk), nsmul_eq_mul]
        linarith
      · have hq_eq : prefixSum k (fun i ↦ (q i : ℝ)) = W := by
          rw [← hq_sum, prefixSum_def]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
          rw [Finset.mem_filter] at hi
          push Not at hi
          have hik : k ≤ i.1 := hi (Finset.mem_univ i)
          have h1 : ¬ i.1 < m := by omega
          have h2 : i.1 ≠ m := by omega
          simp [q, h1, h2, zeroU]
        have hp_le : prefixSum k (sortDesc (fun i ↦ (p i : ℝ))) ≤ W := by
          rw [prefixSum_def]
          calc
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k),
                sortDesc (fun j ↦ (p j : ℝ)) i
              ≤ ∑ i : Fin n, sortDesc (fun j ↦ (p j : ℝ)) i :=
                Finset.sum_le_univ_sum_of_nonneg fun i ↦ by rw [hτ]; exact (p (τ i)).2.1
            _ = W := sum_sortDesc _
        linarith
    · rw [sum_sortDesc, sum_sortDesc, hq_sum]
  have hmono := poissonBinomial_mad_mono hmaj
  rw [hq_sum] at hmono
  have hpb_m : binomial m halfU = poissonBinomialMeasure (fun _ : Fin m ↦ halfU) := by
    simp [Fintype.card_fin, poissonBinomialMeasure_const]
  have hbin_lb : Real.sqrt (m : ℝ) / (2 * Real.sqrt 2) ≤
      ∫ k, |(k : ℝ) - (m : ℝ) / 2| ∂binomial m halfU := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have hlo : (1 : ℝ) / (m : ℝ) ≤ (halfU : ℝ) := by
      dsimp only [halfU]; rw [div_le_iff₀ (by linarith)]; linarith
    have hhi : (halfU : ℝ) ≤ 1 - (1 : ℝ) / (m : ℝ) := by
      dsimp only [halfU]
      have h1 : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hbk := binomial_mad_ge_std_div_sqrt_two hm_ge2 hlo hhi
    have hstd : Real.sqrt ((m : ℝ) * (halfU : ℝ) * (1 - (halfU : ℝ))) =
        Real.sqrt (m : ℝ) / 2 := by
      dsimp only [halfU]
      rw [show (m : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2) = (m : ℝ) / 4 by ring,
        Real.sqrt_div (Nat.cast_nonneg m), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hmean : (m : ℝ) * (halfU : ℝ) = (m : ℝ) / 2 := by dsimp only [halfU]; ring
    rw [hstd, hmean] at hbk
    simpa [div_div, mul_comm] using hbk
  have hbin_shift : ∀ c : ℝ,
      Real.sqrt (m : ℝ) / (4 * Real.sqrt 2) ≤ ∫ k, |(k : ℝ) - c| ∂binomial m halfU := by
    intro c
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (binomial m halfU) := by
      rw [hpb_m]; exact integrable_poissonBinomialMeasure _ _
    have hmean : ∫ k : ℕ, (k : ℝ) ∂binomial m halfU = (m : ℝ) / 2 := by
      rw [hpb_m]
      have hmap := integral_map (μ := poissonBinomialMeasure (fun _ : Fin m ↦ halfU))
        (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
        (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
      rw [← hmap, integral_id_map_cast_poissonBinomialMeasure]
      simp [halfU, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hsh := half_mad_le_abs_sub hint c
    rw [hmean] at hsh
    have hhalf : (1 / 2 : ℝ) * (Real.sqrt (m : ℝ) / (2 * Real.sqrt 2)) =
        Real.sqrt (m : ℝ) / (4 * Real.sqrt 2) := by ring
    linarith [hbin_lb, hsh, hhalf]
  have hm_ge_W : W ≤ (m : ℝ) := by
    have h1 : 2 * W - 1 < (m : ℝ) := Nat.sub_one_lt_floor (2 * W)
    linarith
  have hsqrt_le : Real.sqrt W / (4 * Real.sqrt 2) ≤ Real.sqrt (m : ℝ) / (4 * Real.sqrt 2) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hm_ge_W) (by positivity)
  have hq_lb : Real.sqrt (m : ℝ) / (4 * Real.sqrt 2) ≤
      ∫ k, |(k : ℝ) - W| ∂poissonBinomialMeasure q := by
    by_cases hmn : m = n
    · have h2W_eq : W = (m : ℝ) / 2 := by
        have h1 : (m : ℝ) ≤ 2 * W := Nat.floor_le (by linarith)
        have h2 : 2 * W ≤ (m : ℝ) := by rwa [← hmn] at h2W_le_n
        linarith
      have hq_const : q = fun _ : Fin n ↦ halfU := by
        funext i; have hi : i.1 < m := by omega
        simp [q, hi]
      rw [hq_const, h2W_eq]
      have hpb_n : poissonBinomialMeasure (fun _ : Fin n ↦ halfU) = binomial m halfU := by
        rw [← hmn]; exact hpb_m.symm
      rw [hpb_n]
      exact hbin_shift ((m : ℝ) / 2)
    · have hm_lt : m < n := lt_of_le_of_ne hm_le_n hmn
      rw [integral_poissonBinomialMeasure]
      simp_rw [smul_eq_mul]
      let embFun : Fin m → Fin n := fun j ↦ ⟨j.1, by omega⟩
      let emb : Fin m ↪ Fin n :=
        ⟨embFun, fun a b hab ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab)⟩
      have hemb_val : ∀ j : Fin m, (emb j).1 = j.1 := fun _ ↦ rfl
      let idxM : Fin n := ⟨m, hm_lt⟩
      have hweight_zero : ∀ s : Finset (Fin n),
          (∃ i ∈ s, m < i.1) → poissonBinomialWeight q s = 0 := by
        rintro s ⟨i, his, him⟩
        rw [poissonBinomialWeight_def]
        have hqi : q i = zeroU := by
          have h1 : ¬ i.1 < m := by omega
          have h2 : i.1 ≠ m := by omega
          simp [q, h1, h2]
        have hprod0 : ∏ j ∈ s, unitInterval.toNNReal (q j) = 0 := by
          refine Finset.prod_eq_zero his ?_
          rw [hqi]
          ext
          simp [zeroU]
        simp [hprod0]
      let S0 : Finset (Finset (Fin n)) := Finset.univ.image (fun t : Finset (Fin m) ↦ t.map emb)
      let S1 : Finset (Finset (Fin n)) :=
        Finset.univ.image (fun t : Finset (Fin m) ↦ insert idxM (t.map emb))
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro s hs0 hs1
        rcases Finset.mem_image.1 hs0 with ⟨t0, _, rfl⟩
        rcases Finset.mem_image.1 hs1 with ⟨t1, _, heq⟩
        have hmem : idxM ∈ t0.map emb := heq ▸ Finset.mem_insert_self idxM _
        rcases Finset.mem_map.1 hmem with ⟨j, _, hj⟩
        have hjval : j.1 = m := congrArg Fin.val hj
        omega
      have hsub_sum : ∑ s : Finset (Fin n), (poissonBinomialWeight q s : ℝ) * |(s.card : ℝ) - W| =
          (∑ s ∈ S0, (poissonBinomialWeight q s : ℝ) * |(s.card : ℝ) - W|) +
          (∑ s ∈ S1, (poissonBinomialWeight q s : ℝ) * |(s.card : ℝ) - W|) := by
        rw [← Finset.sum_union hdisj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
        by_cases hgt : ∃ i ∈ s, m < i.1
        · rw [hweight_zero s hgt]; simp
        · push Not at hgt
          exfalso; apply hs; rw [Finset.mem_union]
          let t : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ emb j ∈ s
          by_cases hm_in : idxM ∈ s
          · right
            refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩
            ext i
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, t, emb, embFun, idxM]
            constructor
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact hm_in
              · exact hj
            · intro his
              have hle := hgt i his
              by_cases him : i.1 = m
              · left; exact Fin.ext him
              · right; exact ⟨⟨i.1, by omega⟩, his, Fin.ext rfl⟩
          · left
            refine Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩
            ext i
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, t, emb,
              embFun]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro his
              have hle := hgt i his
              have hne : i.1 ≠ m := by
                intro heq; exact hm_in (by rwa [show idxM = i from Fin.ext heq.symm])
              exact ⟨⟨i.1, by omega⟩, his, Fin.ext rfl⟩
      have hw_split : ∀ t : Finset (Fin m),
          (poissonBinomialWeight q (t.map emb) : ℝ) =
            (1 - rem) * (poissonBinomialWeight (fun _ : Fin m ↦ halfU) t : ℝ) ∧
          (poissonBinomialWeight q (insert idxM (t.map emb)) : ℝ) =
            rem * (poissonBinomialWeight (fun _ : Fin m ↦ halfU) t : ℝ) := by
        intro t
        have hnot_in : idxM ∉ t.map emb := by
          intro hmem
          rcases Finset.mem_map.1 hmem with ⟨j, _, hj⟩
          have : j.1 = m := congrArg Fin.val hj
          omega
        have hprod_t : ∏ j ∈ t.map emb, (q j : ℝ) = ∏ _j ∈ t, (halfU : ℝ) := by
          rw [Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hlt : (emb j).1 < m := by rw [hemb_val]; exact j.2
          simp [q, hlt]
        have hcompl_eq : (t.map emb)ᶜ =
            insert idxM (tᶜ.map emb ∪ Finset.univ.filter fun i : Fin n ↦ m < i.1) := by
          ext i
          simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and, emb, embFun, idxM]
          constructor
          · intro hni
            by_cases h1 : i.1 < m
            · right; left
              refine ⟨⟨i.1, h1⟩, ?_, Fin.ext rfl⟩
              intro hmem; exact hni ⟨⟨i.1, h1⟩, hmem, Fin.ext rfl⟩
            · by_cases h2 : i.1 = m
              · left; exact Fin.ext h2
              · right; right; omega
          · rintro (rfl | ⟨j, hj, rfl⟩ | hgt)
            · rintro ⟨j, _, hj⟩; have : j.1 = m := congrArg Fin.val hj; omega
            · rintro ⟨j', hj', heq⟩
              have : j' = j := emb.injective heq
              exact hj (this ▸ hj')
            · rintro ⟨j, _, rfl⟩
              have hj1 : (⟨j.1, by omega⟩ : Fin n).1 = j.1 := rfl
              have hlt : j.1 < m := j.2
              change m < j.1 at hgt
              omega
        have hdisj_c : Disjoint (tᶜ.map emb) (Finset.univ.filter fun i : Fin n ↦ m < i.1) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rcases Finset.mem_map.1 hi1 with ⟨j, _, rfl⟩
          have hgt := (Finset.mem_filter.1 hi2).2
          have hj1 := hemb_val j
          have := j.2; omega
        have hnot_c : idxM ∉ tᶜ.map emb ∪ Finset.univ.filter (fun i : Fin n ↦ m < i.1) := by
          simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or]
          refine ⟨?_, by simp [idxM]⟩
          rintro ⟨j, _, hj⟩; have : j.1 = m := congrArg Fin.val hj; omega
        have hprod_gt :
            ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ m < i.1), (1 - (q i : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          have hgt := (Finset.mem_filter.1 hi).2
          have h1 : ¬ i.1 < m := by omega
          have h2 : i.1 ≠ m := by omega
          simp [q, h1, h2, zeroU]
        have hprod_tc :
            ∏ i ∈ tᶜ.map emb, (1 - (q i : ℝ)) = ∏ _j ∈ tᶜ, (1 - (halfU : ℝ)) := by
          rw [Finset.prod_map]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hlt : (emb j).1 < m := by rw [hemb_val]; exact j.2
          simp [q, hlt]
        have hqm : (q idxM : ℝ) = rem := by
          have h1 : ¬ idxM.1 < m := by simp [idxM]
          have h2 : idxM.1 = m := rfl
          simp [q, h2, remU]
        have hcompl_ins : (insert idxM (t.map emb))ᶜ =
            tᶜ.map emb ∪ Finset.univ.filter (fun i : Fin n ↦ m < i.1) := by
          rw [Finset.compl_insert, hcompl_eq, Finset.erase_insert hnot_c]
        have hnn_coe : ∀ u : unitInterval, ((unitInterval.toNNReal u : ℝ≥0) : ℝ) = (u : ℝ) :=
          fun _ ↦ rfl
        constructor
        · rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
          push_cast
          simp only [hnn_coe, unitInterval.symm]
          rw [hprod_t, hcompl_eq, Finset.prod_insert hnot_c, Finset.prod_union hdisj_c,
            hprod_tc, hprod_gt, hqm, mul_one]
          ring
        · rw [poissonBinomialWeight_def, poissonBinomialWeight_def]
          push_cast
          simp only [hnn_coe, unitInterval.symm]
          rw [Finset.prod_insert hnot_in, hprod_t, hcompl_ins, Finset.prod_union hdisj_c,
            hprod_tc, hprod_gt, hqm, mul_one]
          ring
      have hS0_eq : ∑ s ∈ S0, (poissonBinomialWeight q s : ℝ) * |(s.card : ℝ) - W| =
          (1 - rem) * ∫ k, |(k : ℝ) - W| ∂binomial m halfU := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ Finset.map_injective emb hab),
          hpb_m, integral_poissonBinomialMeasure, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [(hw_split t).1, Finset.card_map, smul_eq_mul]
        ring
      have hS1_eq : ∑ s ∈ S1, (poissonBinomialWeight q s : ℝ) * |(s.card : ℝ) - W| =
          rem * ∫ k, |(k : ℝ) - (W - 1)| ∂binomial m halfU := by
        have hinj : Set.InjOn (fun t : Finset (Fin m) ↦ insert idxM (t.map emb))
            (↑(Finset.univ : Finset (Finset (Fin m)))) := by
          intro a _ b _ hab
          have ha : idxM ∉ a.map emb := by
            intro hm'; rcases Finset.mem_map.1 hm' with ⟨j, _, hj⟩
            have : j.1 = m := congrArg Fin.val hj; omega
          have hb : idxM ∉ b.map emb := by
            intro hm'; rcases Finset.mem_map.1 hm' with ⟨j, _, hj⟩
            have : j.1 = m := congrArg Fin.val hj; omega
          have heq := congrArg (fun s ↦ s.erase idxM) hab
          rw [Finset.erase_insert ha, Finset.erase_insert hb] at heq
          exact Finset.map_injective emb heq
        rw [Finset.sum_image hinj, hpb_m, integral_poissonBinomialMeasure, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hnot_in : idxM ∉ t.map emb := by
          intro hm'; rcases Finset.mem_map.1 hm' with ⟨j, _, hj⟩
          have : j.1 = m := congrArg Fin.val hj; omega
        rw [(hw_split t).2, Finset.card_insert_of_notMem hnot_in, Finset.card_map, smul_eq_mul]
        push_cast
        have hsub : ((t.card : ℝ) + 1) - W = (t.card : ℝ) - (W - 1) := by ring
        rw [hsub]
        ring
      rw [hsub_sum, hS0_eq, hS1_eq]
      have h1 := mul_le_mul_of_nonneg_left (hbin_shift W) (show 0 ≤ 1 - rem by linarith)
      have h2 := mul_le_mul_of_nonneg_left (hbin_shift (W - 1)) hrem_nn
      linarith
  exact hsqrt_le.trans (hq_lb.trans hmono)

private lemma poissonBinomial_mad_ge_of_lt_one {n : ℕ} (p : Fin n → unitInterval)
    (hp : ∀ i : Fin n, (p i : ℝ) ≤ 1 / 2) (hW : ∑ i : Fin n, (p i : ℝ) ≤ 1) :
    (∑ i : Fin n, (p i : ℝ)) / 9 ≤
      ∫ k, |(k : ℝ) - ∑ i : Fin n, (p i : ℝ)| ∂poissonBinomialMeasure p := by
  set W : ℝ := ∑ i : Fin n, (p i : ℝ)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ (p i).2.1
  rw [integral_poissonBinomialMeasure]
  simp_rw [smul_eq_mul]
  have hsingle : (poissonBinomialWeight p ∅ : ℝ) * |((∅ : Finset (Fin n)).card : ℝ) - W| ≤
      ∑ s : Finset (Fin n), (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - W| :=
    Finset.single_le_sum (f := fun s : Finset (Fin n) ↦
        (poissonBinomialWeight p s : ℝ) * |(s.card : ℝ) - W|)
      (fun s _ ↦ mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _))
      (Finset.mem_univ ∅)
  refine le_trans ?_ hsingle
  simp only [Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hW_nn]
  have hw0 : (poissonBinomialWeight p ∅ : ℝ) = ∏ i : Fin n, (1 - (p i : ℝ)) := by
    rw [poissonBinomialWeight_def]
    push_cast
    simp [unitInterval.symm]
  rw [hw0]
  have hexp_term : ∀ i : Fin n, Real.exp (-2 * (p i : ℝ)) ≤ 1 - (p i : ℝ) := by
    intro i
    have hp0 : 0 ≤ (p i : ℝ) := (p i).2.1
    have hp2 : (p i : ℝ) ≤ 1 / 2 := hp i
    have hden_pos : 0 < 1 + 2 * (p i : ℝ) := by linarith
    have h1 : (1 + 2 * (p i : ℝ))⁻¹ ≤ 1 - (p i : ℝ) := by
      rw [inv_le_iff_one_le_mul₀' hden_pos]
      nlinarith
    have h2 : Real.exp (-2 * (p i : ℝ)) ≤ (1 + 2 * (p i : ℝ))⁻¹ := by
      rw [show -2 * (p i : ℝ) = -(2 * (p i : ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ hden_pos (by linarith [Real.add_one_le_exp (2 * (p i : ℝ))])
    exact h2.trans h1
  have hprod_ge : (1 / 9 : ℝ) ≤ ∏ i : Fin n, (1 - (p i : ℝ)) := by
    have h1 : Real.exp (-2 * W) ≤ ∏ i : Fin n, (1 - (p i : ℝ)) := by
      calc
        Real.exp (-2 * W)
          = Real.exp (∑ i : Fin n, (-2 * (p i : ℝ))) := by rw [← Finset.mul_sum]
        _ = ∏ i : Fin n, Real.exp (-2 * (p i : ℝ)) := Real.exp_sum _ _
        _ ≤ ∏ i : Fin n, (1 - (p i : ℝ)) := by
            gcongr with i _
            exact hexp_term i
    have h2 : (1 / 9 : ℝ) ≤ Real.exp (-2 * W) := by
      have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hexp2 : Real.exp 2 ≤ 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have hpos : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      calc
        (1 / 9 : ℝ) = (9 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) hexp2
        _ = Real.exp (-2) := (Real.exp_neg 2).symm
        _ ≤ Real.exp (-2 * W) := Real.exp_le_exp.2 (by linarith)
    exact h2.trans h1
  calc
    W / 9 = (1 / 9 : ℝ) * W := by ring
    _ ≤ (∏ i : Fin n, (1 - (p i : ℝ))) * W := mul_le_mul_of_nonneg_right hprod_ge hW_nn

/-- Number of 1D points `P : Fin n → EuclideanSpace ℝ (Fin 1)` in `[x, x + L]`. -/
noncomputable def intervalCount {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 1)) (x L : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ P i 0 ∈ Set.Icc x (x + L)).card

/-- Expected number of 1D requests in `[x, x + L]` under `D = ∏_i D_i`. -/
noncomputable def intervalExpected {n : ℕ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) (x L : ℝ) : ℝ :=
  ∑ i : Fin n, (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)}

lemma intervalExpected_nonneg {n : ℕ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) (x L : ℝ) :
    0 ≤ intervalExpected D x L :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

lemma intervalExpected_le_n {n : ℕ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (x L : ℝ) :
    intervalExpected D x L ≤ (n : ℝ) := by
  calc
    intervalExpected D x L
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h : (D i) {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} ≤ 1 :=
          prob_le_one
        simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top h
    _ = (n : ℝ) := by simp

private lemma hasLaw_intervalCount {n : ℕ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (x L : ℝ) :
    HasLaw (fun R : Fin n → EuclideanSpace ℝ (Fin 1) ↦ intervalCount R x L)
      (poissonBinomialMeasure fun i : Fin n ↦
        ⟨(D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)}, by simp⟩)
      (Measure.pi D) := by
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have h := hasLaw_card_filter_mem_pi D
    (s := fun _ : Fin n ↦ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)})
    (fun _ ↦ hmeas)
  simpa [intervalCount] using h

private lemma integral_abs_intervalCount_sub {n : ℕ}
    (S : Fin n → EuclideanSpace ℝ (Fin 1))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (x L : ℝ) :
    (1 / 2 : ℝ) *
        ∫ k, |(k : ℝ) - intervalExpected D x L| ∂poissonBinomialMeasure (fun i : Fin n ↦
          ⟨(D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)}, by simp⟩) ≤
      ∫ R, |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)| ∂Measure.pi D := by
  let p : Fin n → unitInterval := fun i ↦
    ⟨(D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)}, by simp⟩
  have hlaw := hasLaw_intervalCount D x L
  have hmap_abs : ∀ c : ℝ,
      ∫ R, |(intervalCount R x L : ℝ) - c| ∂Measure.pi D =
        ∫ k, |(k : ℝ) - c| ∂poissonBinomialMeasure p := fun c ↦ by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have hmean : ∫ k : ℕ, (k : ℝ) ∂poissonBinomialMeasure p = intervalExpected D x L := by
    have hmap := integral_map (μ := poissonBinomialMeasure p)
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
      (f := fun z : ℝ ↦ z) aestronglyMeasurable_id
    rw [← hmap, integral_id_map_cast_poissonBinomialMeasure]
    rfl
  have hsh := half_mad_le_abs_sub (integrable_poissonBinomialMeasure (fun k : ℕ ↦ (k : ℝ)) p)
    (intervalCount S x L : ℝ)
  rw [hmean] at hsh
  have hsym : ∫ R, |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)| ∂Measure.pi D =
      ∫ R, |(intervalCount R x L : ℝ) - (intervalCount S x L : ℝ)| ∂Measure.pi D :=
    integral_congr_ae (Filter.Eventually.of_forall fun R ↦ abs_sub_comm _ _)
  rw [hsym, hmap_abs]
  exact hsh

/-- **Lemma `lem:bound-mean-devia`** (`main.tex` lines 984–986): for `L = σ / 4`, `σ`-smooth
1D request distributions `D_i`, and any server set `S` and `x ∈ ℝ`,
`\E[|\hat{s}(x) - \hat{r}(x)|] ≥ (1 / (8 √2)) √(W(x)) - 1`. -/
theorem bound_mean_devia {n : ℕ} {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 1))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1))
    (x : ℝ) :
    Real.sqrt (intervalExpected D x (σ / 4)) / (8 * Real.sqrt 2) - 1 ≤
      ∫ R, |(intervalCount S x (σ / 4) : ℝ) - (intervalCount R x (σ / 4) : ℝ)| ∂Measure.pi D := by
  by_cases hW1 : 1 ≤ intervalExpected D x (σ / 4)
  · have hσ_pos : 0 < σ := by
      by_cases hn0 : n = 0
      · subst hn0; simp [intervalExpected] at hW1; linarith
      · exact (hsm ⟨0, Nat.pos_of_ne_zero hn0⟩).pos
    let p : Fin n → unitInterval := fun i ↦
      ⟨(D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + σ / 4)}, by simp⟩
    have hp_le : ∀ i : Fin n, (p i : ℝ) ≤ 1 / 2 := by
      intro i
      have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + σ / 4)} :=
        measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
      have h1 := (hsm i).measureReal_le hmeas
      have h2 : (uniformCubeMeasure 1).real
          {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + σ / 4)} ≤ σ / 4 := by
        have hu := uniformCubeMeasure_d1_Icc_le x (x + σ / 4)
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
        rw [ENNReal.toReal_ofReal (by linarith)] at hto
        simpa [Measure.real] using hto
      have h3 : (p i : ℝ) ≤ (σ / 4) / σ := h1.trans (div_le_div_of_nonneg_right h2 hσ_pos.le)
      have h4 : (σ / 4) / σ = 1 / 4 := by field_simp [hσ_pos.ne']
      linarith
    have hpb : Real.sqrt (intervalExpected D x (σ / 4)) / (4 * Real.sqrt 2) ≤
        ∫ k, |(k : ℝ) - intervalExpected D x (σ / 4)| ∂poissonBinomialMeasure p :=
      poissonBinomial_mad_ge_of_ge_one p hp_le hW1
    have hsh := integral_abs_intervalCount_sub S D x (σ / 4)
    have hhalf : (1 / 2 : ℝ) * (Real.sqrt (intervalExpected D x (σ / 4)) / (4 * Real.sqrt 2)) =
        Real.sqrt (intervalExpected D x (σ / 4)) / (8 * Real.sqrt 2) := by ring
    linarith
  · push Not at hW1
    have hsqrt_le : Real.sqrt (intervalExpected D x (σ / 4)) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hW1.le
    have hden : (1 : ℝ) ≤ 8 * Real.sqrt 2 := by
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hle1 : Real.sqrt (intervalExpected D x (σ / 4)) / (8 * Real.sqrt 2) ≤ 1 :=
      (div_le_one (by linarith)).2 (hsqrt_le.trans hden)
    have hint_nn : 0 ≤
        ∫ R, |(intervalCount S x (σ / 4) : ℝ) - (intervalCount R x (σ / 4) : ℝ)| ∂Measure.pi D :=
      integral_nonneg fun _ ↦ abs_nonneg _
    linarith

/-- Threshold-free linear MAD lower bound valid for ALL `n ≥ 1`, `σ ∈ (0, 1]`, and `x ∈ ℝ`:
`\E[|\hat{s}(x) - \hat{r}(x)|] ≥ W(x) / (18 √n)`. -/
theorem bound_mean_devia_linear {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 1))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1))
    (x : ℝ) :
    intervalExpected D x (σ / 4) / (18 * Real.sqrt n) ≤
      ∫ R, |(intervalCount S x (σ / 4) : ℝ) - (intervalCount R x (σ / 4) : ℝ)| ∂Measure.pi D := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  let p : Fin n → unitInterval := fun i ↦
    ⟨(D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + σ / 4)}, by simp⟩
  have hp_le : ∀ i : Fin n, (p i : ℝ) ≤ 1 / 2 := by
    intro i
    have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + σ / 4)} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    have h1 := (hsm i).measureReal_le hmeas
    have h2 : (uniformCubeMeasure 1).real
        {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + σ / 4)} ≤ σ / 4 := by
      have hu := uniformCubeMeasure_d1_Icc_le x (x + σ / 4)
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
      rw [ENNReal.toReal_ofReal (by linarith)] at hto
      simpa [Measure.real] using hto
    have h3 : (p i : ℝ) ≤ (σ / 4) / σ := h1.trans (div_le_div_of_nonneg_right h2 hσ_pos.le)
    have h4 : (σ / 4) / σ = 1 / 4 := by field_simp [hσ_pos.ne']
    linarith
  have hsh := integral_abs_intervalCount_sub S D x (σ / 4)
  set W : ℝ := intervalExpected D x (σ / 4)
  have hW_nn : 0 ≤ W := intervalExpected_nonneg D x (σ / 4)
  have hW_le_n : W ≤ (n : ℝ) := intervalExpected_le_n D x (σ / 4)
  have hsqrtn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hpb_lin : W / (9 * Real.sqrt n) ≤ ∫ k, |(k : ℝ) - W| ∂poissonBinomialMeasure p := by
    by_cases hW1 : 1 ≤ W
    · have hpb := poissonBinomial_mad_ge_of_ge_one p hp_le hW1
      have hsqrtW : W / Real.sqrt n ≤ Real.sqrt W := by
        rw [div_le_iff₀ (by positivity)]
        calc
          W = Real.sqrt W * Real.sqrt W := (Real.mul_self_sqrt hW_nn).symm
          _ ≤ Real.sqrt W * Real.sqrt n :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_le_n) (Real.sqrt_nonneg _)
      have h4sqrt2 : 4 * Real.sqrt 2 ≤ 9 := by
        have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (9 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq hsq (by norm_num)
      have hstep : W / (9 * Real.sqrt n) ≤ Real.sqrt W / (4 * Real.sqrt 2) := by
        calc
          W / (9 * Real.sqrt n) = (W / Real.sqrt n) / 9 := by ring
          _ ≤ Real.sqrt W / 9 := div_le_div_of_nonneg_right hsqrtW (by norm_num)
          _ ≤ Real.sqrt W / (4 * Real.sqrt 2) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) h4sqrt2
      exact hstep.trans hpb
    · push Not at hW1
      have hpb := poissonBinomial_mad_ge_of_lt_one p hp_le hW1.le
      have hstep : W / (9 * Real.sqrt n) ≤ W / 9 := by
        rw [show W / (9 * Real.sqrt n) = (W / 9) / Real.sqrt n by ring]
        exact div_le_self (by positivity) hsqrtn_ge1
      exact hstep.trans hpb
  have hhalf : (1 / 2 : ℝ) * (W / (9 * Real.sqrt n)) = W / (18 * Real.sqrt n) := by ring
  linarith

private lemma integrableOn_intervalProb (L : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 1)))
    [IsProbabilityMeasure μ] :
    IntegrableOn (fun x ↦ μ.real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)})
      (Set.Icc (0 : ℝ) (1 - L)) volume := by
  let E : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {p | p.1 ≤ p.2 0 ∧ p.2 0 ≤ p.1 + L}
  have hE_closed : IsClosed E :=
    (isClosed_le continuous_fst
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).inter
      (isClosed_le ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)
        (continuous_fst.add continuous_const))
  have hfin_vol : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (1 - L))) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hf_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ E.indicator (fun _ ↦ (1 : ℝ)) p)
      ((volume.restrict (Set.Icc (0 : ℝ) (1 - L))).prod μ) :=
    Integrable.of_bound (measurable_const.indicator hE_closed.measurableSet).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ E <;> simp [hp])
  have hrew : (fun x ↦ μ.real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)}) =
      fun x ↦ ∫ y, E.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μ := by
    funext x
    have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    rw [← integral_indicator_one hset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y 0 ∈ Set.Icc x (x + L)
    · have hy' : y ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} := hy
      have hmem : (x, y) ∈ E := hy
      dsimp only
      rw [Set.indicator_of_mem hy', Set.indicator_of_mem hmem]; rfl
    · have hy' : y ∉ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} := hy
      have hmem : (x, y) ∉ E := hy
      dsimp only
      rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hmem]
  rw [hrew]
  exact hf_int.integral_prod_left

private lemma integral_intervalExpected_ge {n : ℕ} {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1)) :
    σ * (n : ℝ) / 8 ≤ ∫ x in Set.Icc (0 : ℝ) (1 - σ / 4), intervalExpected D x (σ / 4) := by
  set L : ℝ := σ / 4
  have hL_pos : 0 < L := by positivity
  have hL_le : L ≤ 1 / 4 := by dsimp only [L]; linarith
  have hterm : ∀ i : Fin n,
      L / 2 ≤ ∫ x in Set.Icc (0 : ℝ) (1 - L),
        (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} := by
    intro i
    let E : Set (ℝ × EuclideanSpace ℝ (Fin 1)) := {p | p.1 ≤ p.2 0 ∧ p.2 0 ≤ p.1 + L}
    have hE_closed : IsClosed E :=
      (isClosed_le continuous_fst
          ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).inter
        (isClosed_le ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)
          (continuous_fst.add continuous_const))
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun x y ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, y)
    have hfin_vol : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (1 - L))) := by
      constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hf_int : Integrable (Function.uncurry f)
        ((volume.restrict (Set.Icc (0 : ℝ) (1 - L))).prod (D i)) :=
      Integrable.of_bound
        (measurable_const.indicator hE_closed.measurableSet).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          change ‖E.indicator (fun _ ↦ (1 : ℝ)) p‖ ≤ 1
          by_cases hp : p ∈ E <;> simp [hp])
    have hlhs : ∀ x : ℝ,
        (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} =
          ∫ y, f x y ∂(D i) := by
      intro x
      have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} :=
        measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
      rw [← integral_indicator_one hset]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y 0 ∈ Set.Icc x (x + L)
      · have hy' : y ∈ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} := hy
        have hmem : (x, y) ∈ E := hy
        rw [Set.indicator_of_mem hy']; dsimp only [f]; rw [Set.indicator_of_mem hmem]; rfl
      · have hy' : y ∉ {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} := hy
        have hmem : (x, y) ∉ E := hy
        rw [Set.indicator_of_notMem hy']; dsimp only [f]; rw [Set.indicator_of_notMem hmem]
    simp_rw [hlhs]
    rw [integral_integral_swap hf_int]
    let mid : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc L (1 - L)}
    have hmid_meas : MeasurableSet mid :=
      measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    have hinner_ge : ∀ y : EuclideanSpace ℝ (Fin 1),
        mid.indicator (fun _ ↦ L) y ≤ ∫ x in Set.Icc (0 : ℝ) (1 - L), f x y := by
      intro y
      by_cases hy : y ∈ mid
      · rw [Set.indicator_of_mem hy]
        have hy_lo : L ≤ y 0 := hy.1
        have hy_hi : y 0 ≤ 1 - L := hy.2
        have hslice : {x : ℝ | (x, y) ∈ E} = Set.Icc (y 0 - L) (y 0) := by
          ext x
          simp only [Set.mem_ofPred_eq, E, Set.mem_Icc]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        have hsub : Set.Icc (y 0 - L) (y 0) ⊆ Set.Icc (0 : ℝ) (1 - L) := by
          intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hrew : (fun x ↦ f x y) = (Set.Icc (y 0 - L) (y 0)).indicator (fun _ ↦ (1 : ℝ)) := by
          funext x
          by_cases hx : x ∈ Set.Icc (y 0 - L) (y 0)
          · have hmem : (x, y) ∈ E := by rw [← hslice] at hx; exact hx
            simp [f, hx, hmem]
          · have hmem : (x, y) ∉ E := by rw [← hslice] at hx; exact hx
            simp [f, hx, hmem]
        rw [hrew, integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.2 hsub, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        linarith
      · rw [Set.indicator_of_notMem hy]
        refine integral_nonneg fun x ↦ ?_
        by_cases hx : (x, y) ∈ E <;> simp [f, hx]
    have hmid_lb : (1 / 2 : ℝ) ≤ (D i).real mid := by
      have hbad_sub : unitCube 1 ∩ midᶜ ⊆
          {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 L} ∪
          {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (1 - L) 1} := by
        intro y ⟨hyu, hyn⟩
        have hy0 := mem_unitCube_iff.1 hyu 0
        rw [Set.mem_compl_iff] at hyn
        change ¬ (L ≤ y 0 ∧ y 0 ≤ 1 - L) at hyn
        by_cases hlt : y 0 < L
        · left; exact ⟨hy0.1, hlt.le⟩
        · right
          push Not at hlt
          have hgt : 1 - L < y 0 := lt_of_not_ge fun hle ↦ hyn ⟨hlt, hle⟩
          exact ⟨hgt.le, hy0.2⟩
      have hleft_le : (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 L} ≤ 1 / 4 := by
        have hms : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 L} :=
          measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
        have h1 := (hsm i).measureReal_le hms
        have h2 : (uniformCubeMeasure 1).real
            {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 L} ≤ L := by
          have hu := uniformCubeMeasure_d1_Icc_le 0 L
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
          rw [ENNReal.toReal_ofReal (by linarith)] at hto
          simpa [Measure.real] using hto
        have h3 := h1.trans (div_le_div_of_nonneg_right h2 hσ_pos.le)
        have h4 : L / σ = 1 / 4 := by dsimp only [L]; field_simp [hσ_pos.ne']
        linarith
      have hright_le :
          (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (1 - L) 1} ≤ 1 / 4 := by
        have hms : MeasurableSet {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (1 - L) 1} :=
          measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
        have h1 := (hsm i).measureReal_le hms
        have h2 : (uniformCubeMeasure 1).real
            {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (1 - L) 1} ≤ L := by
          have hu := uniformCubeMeasure_d1_Icc_le (1 - L) 1
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
          rw [ENNReal.toReal_ofReal (by linarith)] at hto
          simpa [Measure.real] using hto
        have h3 := h1.trans (div_le_div_of_nonneg_right h2 hσ_pos.le)
        have h4 : L / σ = 1 / 4 := by dsimp only [L]; field_simp [hσ_pos.ne']
        linarith
      have hcompl_le : (D i).real midᶜ ≤ 1 / 2 := by
        have hsplit : (D i).real midᶜ = (D i).real (unitCube 1 ∩ midᶜ) := by
          have hsub1 : midᶜ ⊆ (unitCube 1 ∩ midᶜ) ∪ (unitCube 1)ᶜ := by
            intro y hy
            by_cases hu : y ∈ unitCube 1
            · left; exact ⟨hu, hy⟩
            · right; exact hu
          have hle1 : (D i) midᶜ ≤ (D i) (unitCube 1 ∩ midᶜ) := by
            calc
              (D i) midᶜ ≤ (D i) ((unitCube 1 ∩ midᶜ) ∪ (unitCube 1)ᶜ) := measure_mono hsub1
              _ ≤ (D i) (unitCube 1 ∩ midᶜ) + (D i) (unitCube 1)ᶜ := measure_union_le _ _
              _ = (D i) (unitCube 1 ∩ midᶜ) := by
                  rw [isSmooth_measure_compl_unitCube (hsm i), add_zero]
          have hge1 : (D i) (unitCube 1 ∩ midᶜ) ≤ (D i) midᶜ := measure_mono Set.inter_subset_right
          simp only [Measure.real, le_antisymm hle1 hge1]
        rw [hsplit]
        calc
          (D i).real (unitCube 1 ∩ midᶜ)
            ≤ (D i).real ({y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 L} ∪
                {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (1 - L) 1}) :=
              measureReal_mono hbad_sub
          _ ≤ (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc 0 L} +
              (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc (1 - L) 1} :=
              measureReal_union_le _ _
          _ ≤ 1 / 4 + 1 / 4 := add_le_add hleft_le hright_le
          _ = 1 / 2 := by norm_num
      have hcompl_eq : (D i).real midᶜ = 1 - (D i).real mid := probReal_compl_eq_one_sub hmid_meas
      linarith
    calc
      L / 2 = (1 / 2 : ℝ) * L := by ring
      _ ≤ (D i).real mid * L := mul_le_mul_of_nonneg_right hmid_lb hL_pos.le
      _ = ∫ y, mid.indicator (fun _ ↦ L) y ∂(D i) := by
          rw [integral_indicator_const L hmid_meas, smul_eq_mul]
      _ ≤ ∫ y, (∫ x in Set.Icc (0 : ℝ) (1 - L), f x y) ∂(D i) :=
          integral_mono ((integrable_const L).indicator hmid_meas) hf_int.integral_prod_right
            hinner_ge
  calc
    σ * (n : ℝ) / 8 = (n : ℝ) * (L / 2) := by dsimp only [L]; ring
    _ = ∑ _i : Fin n, (L / 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin n, ∫ x in Set.Icc (0 : ℝ) (1 - L),
          (D i).real {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ Set.Icc x (x + L)} :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ∫ x in Set.Icc (0 : ℝ) (1 - L), intervalExpected D x L := by
        rw [← integral_finsetSum _ fun i _ ↦ integrableOn_intervalProb L (D i)]
        rfl

/-- **Unnamed Integral Lemma** (`main.tex` lines 1043–1049): for `L = σ / 4`, `n ≥ 1`, and
`σ`-smooth 1D request distributions `D_i`,
`∫_{0}^{1 - σ/4} √(W(x)) dx ≥ (1 / 8) * σ * √n`. -/
theorem integral_sqrt_W_ge {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1))) [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1)) :
    (1 / 8 : ℝ) * σ * Real.sqrt n ≤
      ∫ x in Set.Icc (0 : ℝ) (1 - σ / 4), Real.sqrt (intervalExpected D x (σ / 4)) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, hn⟩).le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := σ / 4
  have hfin_vol : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (1 - L))) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hW_int : IntegrableOn (fun x ↦ intervalExpected D x L) (Set.Icc (0 : ℝ) (1 - L)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrableOn_intervalProb L (D i)
  have hsqrt_int : IntegrableOn (fun x ↦ Real.sqrt (intervalExpected D x L))
      (Set.Icc (0 : ℝ) (1 - L)) volume := by
    refine Integrable.of_bound
      (Real.continuous_sqrt.comp_aestronglyMeasurable hW_int.aestronglyMeasurable) (Real.sqrt n) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (intervalExpected_le_n D x L)
  have hpt : ∀ x : ℝ,
      intervalExpected D x L / Real.sqrt n ≤ Real.sqrt (intervalExpected D x L) := by
    intro x
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn_pos)]
    calc
      intervalExpected D x L
        = Real.sqrt (intervalExpected D x L) * Real.sqrt (intervalExpected D x L) :=
          (Real.mul_self_sqrt (intervalExpected_nonneg D x L)).symm
      _ ≤ Real.sqrt (intervalExpected D x L) * Real.sqrt n :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (intervalExpected_le_n D x L))
            (Real.sqrt_nonneg _)
  calc
    (1 / 8 : ℝ) * σ * Real.sqrt n
      = (σ * (n : ℝ) / 8) / Real.sqrt n := by
        rw [eq_div_iff (Real.sqrt_pos.2 hn_pos).ne']
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          (1 / 8 : ℝ) * σ * Real.sqrt n * Real.sqrt n
            = (1 / 8 : ℝ) * σ * (Real.sqrt n * Real.sqrt n) := by ring
          _ = σ * (n : ℝ) / 8 := by rw [hsq]; ring
    _ ≤ (∫ x in Set.Icc (0 : ℝ) (1 - L), intervalExpected D x L) / Real.sqrt n :=
        div_le_div_of_nonneg_right (integral_intervalExpected_ge hσ_pos hσ_le D hsm) (by positivity)
    _ = ∫ x in Set.Icc (0 : ℝ) (1 - L), intervalExpected D x L / Real.sqrt n := by
        rw [integral_div]
    _ ≤ ∫ x in Set.Icc (0 : ℝ) (1 - L), Real.sqrt (intervalExpected D x L) :=
        integral_mono (hW_int.div_const _) hsqrt_int hpt

private lemma interval_abs_diff_integral_le_two_mul_optCost {n : ℕ} (L : ℝ)
    (S R : Fin n → EuclideanSpace ℝ (Fin 1)) :
    ∫ x in Set.Icc (0 : ℝ) (1 - L), |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)| ≤
      2 * optCost S R := by
  let π := chooseMinCostMatching S R
  let cross (x : ℝ) : ℝ :=
    ∑ i : Fin n,
      (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))).indicator (fun _ ↦ (1 : ℝ)) x
  have hpt : ∀ x : ℝ,
      |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)| ≤ cross x + cross (x + L) := by
    intro x
    let I : Set ℝ := Set.Icc x (x + L)
    let A_S := Finset.univ.filter fun i : Fin n ↦ S (π i) 0 ∈ I
    let A_R := Finset.univ.filter fun i : Fin n ↦ R i 0 ∈ I
    have hcountS : intervalCount S x L = A_S.card := by
      unfold intervalCount
      refine Finset.card_bij (fun j _ ↦ π.symm j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by simpa [I] using hj.2⟩
      · intro j₁ _ j₂ _ heq; exact π.symm.injective heq
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨π i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩, by simp⟩
    have hdiff_le : ∀ (A B : Finset (Fin n)),
        ((A.card : ℝ) - (B.card : ℝ)) ≤ ((A \ B).card : ℝ) := by
      intro A B
      have h1 : A.card = (A ∩ B).card + (A \ B).card := (Finset.card_inter_add_card_sdiff A B).symm
      have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have h1r : (A.card : ℝ) = ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) := by exact_mod_cast h1
      have h2r : ((A ∩ B).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast h2
      linarith
    have hsdiff_le : ∀ i : Fin n,
        (if (S (π i) 0 ∈ I ∧ R i 0 ∉ I) ∨ (R i 0 ∈ I ∧ S (π i) 0 ∉ I) then (1 : ℝ) else 0) ≤
          (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))).indicator (fun _ ↦ 1) x +
          (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))).indicator (fun _ ↦ 1)
            (x + L) := by
      intro i
      set a := S (π i) 0
      set b := R i 0
      have hnn1 : 0 ≤ (Set.Icc (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases h : x ∈ Set.Icc (min a b) (max a b) <;> simp [h]
      have hnn2 : 0 ≤ (Set.Icc (min a b) (max a b)).indicator (fun _ ↦ (1 : ℝ)) (x + L) := by
        by_cases h : x + L ∈ Set.Icc (min a b) (max a b) <;> simp [h]
      have hml := min_le_left a b
      have hmr := min_le_right a b
      have hxl := le_max_left a b
      have hxr := le_max_right a b
      split_ifs with hcond
      · rcases hcond with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · have hb' : b < x ∨ x + L < b := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb; exact hb
          rcases hb' with hlt | hgt
          · have hx_in : x ∈ Set.Icc (min a b) (max a b) := ⟨by linarith, by linarith [ha.1]⟩
            rw [Set.indicator_of_mem hx_in]; linarith
          · have hxL_in : x + L ∈ Set.Icc (min a b) (max a b) :=
              ⟨by linarith [ha.2], by linarith⟩
            rw [Set.indicator_of_mem hxL_in]; linarith
        · have ha' : a < x ∨ x + L < a := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha; exact ha
          rcases ha' with hlt | hgt
          · have hx_in : x ∈ Set.Icc (min a b) (max a b) := ⟨by linarith, by linarith [hb.1]⟩
            rw [Set.indicator_of_mem hx_in]; linarith
          · have hxL_in : x + L ∈ Set.Icc (min a b) (max a b) :=
              ⟨by linarith [hb.2], by linarith⟩
            rw [Set.indicator_of_mem hxL_in]; linarith
      · linarith
    have hSR : ((A_S \ A_R).card : ℝ) ≤ cross x + cross (x + L) := by
      have hset : A_S \ A_R = Finset.univ.filter fun i : Fin n ↦ S (π i) 0 ∈ I ∧ R i 0 ∉ I := by
        ext i; simp [A_S, A_R]
      rw [hset, Finset.card_filter, Nat.cast_sum]
      dsimp only [cross]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine le_trans ?_ (hsdiff_le i)
      split_ifs with h1 h2
      · norm_num
      · exact absurd (Or.inl h1) h2
      · norm_num
      · norm_num
    have hRS : ((A_R \ A_S).card : ℝ) ≤ cross x + cross (x + L) := by
      have hset : A_R \ A_S = Finset.univ.filter fun i : Fin n ↦ R i 0 ∈ I ∧ S (π i) 0 ∉ I := by
        ext i; simp [A_S, A_R]
      rw [hset, Finset.card_filter, Nat.cast_sum]
      dsimp only [cross]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine le_trans ?_ (hsdiff_le i)
      split_ifs with h1 h2
      · norm_num
      · exact absurd (Or.inr h1) h2
      · norm_num
      · norm_num
    rw [hcountS]
    have hcountR : intervalCount R x L = A_R.card := rfl
    rw [hcountR, abs_le]
    exact ⟨by linarith [hdiff_le A_R A_S, hRS], (hdiff_le A_S A_R).trans hSR⟩
  have hfin_vol : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (1 - L))) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hint_lhs : IntegrableOn
      (fun x ↦ |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)|)
      (Set.Icc (0 : ℝ) (1 - L)) volume := by
    have hmP : ∀ P : Fin n → EuclideanSpace ℝ (Fin 1),
        Measurable (fun x : ℝ ↦ (intervalCount P x L : ℝ)) := fun P ↦ by
      have hrew : (fun x : ℝ ↦ (intervalCount P x L : ℝ)) =
          fun x ↦ ∑ i : Fin n, (Set.Icc (P i 0 - L) (P i 0)).indicator (fun _ ↦ (1 : ℝ)) x := by
        funext x
        rw [intervalCount, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : P i 0 ∈ Set.Icc x (x + L)
        · have hx' : x ∈ Set.Icc (P i 0 - L) (P i 0) := ⟨by linarith [hx.2], hx.1⟩
          simp [hx, hx']
        · have hx' : x ∉ Set.Icc (P i 0 - L) (P i 0) := fun h ↦ hx ⟨h.2, by linarith [h.1]⟩
          simp [hx, hx']
      rw [hrew]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator measurableSet_Icc
    refine Integrable.of_bound
      (continuous_abs.measurable.comp ((hmP S).sub (hmP R))).aestronglyMeasurable (n : ℝ) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have hS_le : (intervalCount S x L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hR_le : (intervalCount R x L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    rw [abs_le]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (intervalCount S x L)],
      by linarith [Nat.cast_nonneg (α := ℝ) (intervalCount R x L)]⟩
  have hterm_int1 : ∀ i : Fin n,
      IntegrableOn
        ((Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))).indicator (fun _ ↦ (1 : ℝ)))
        (Set.Icc (0 : ℝ) (1 - L)) volume := fun i ↦
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hterm_shift : ∀ i : Fin n,
      (fun x ↦ (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))).indicator
        (fun _ ↦ (1 : ℝ)) (x + L)) =
      (Set.Icc (min (S (π i) 0) (R i 0) - L) (max (S (π i) 0) (R i 0) - L)).indicator
        (fun _ ↦ (1 : ℝ)) := by
    intro i; funext x
    by_cases h : x + L ∈ Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))
    · have h' : x ∈ Set.Icc (min (S (π i) 0) (R i 0) - L) (max (S (π i) 0) (R i 0) - L) :=
        ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [h, h']
    · have h' : x ∉ Set.Icc (min (S (π i) 0) (R i 0) - L) (max (S (π i) 0) (R i 0) - L) :=
        fun hc ↦ h ⟨by linarith [hc.1], by linarith [hc.2]⟩
      simp [h, h']
  have hterm_int2 : ∀ i : Fin n,
      IntegrableOn
        (fun x ↦ (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))).indicator
          (fun _ ↦ (1 : ℝ)) (x + L))
        (Set.Icc (0 : ℝ) (1 - L)) volume := fun i ↦ by
    rw [hterm_shift i]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hcross1 : IntegrableOn cross (Set.Icc (0 : ℝ) (1 - L)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm_int1 i
  have hcross2 : IntegrableOn (fun x ↦ cross (x + L)) (Set.Icc (0 : ℝ) (1 - L)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm_int2 i
  have hdist1 : ∀ i : Fin n,
      max (S (π i) 0) (R i 0) - min (S (π i) 0) (R i 0) = dist (S (π i)) (R i) := by
    intro i
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
    rcases le_total (S (π i) 0) (R i 0) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (by linarith)]
  have hint_cross1 : ∫ x in Set.Icc (0 : ℝ) (1 - L), cross x ≤ matchingCost S R π := by
    dsimp only [cross]
    rw [integral_finsetSum _ fun i _ ↦ hterm_int1 i, matchingCost_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one, Measure.real]
    have hle : (volume.restrict (Set.Icc (0 : ℝ) (1 - L)))
        (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))) ≤
        volume (Set.Icc (min (S (π i) 0) (R i 0)) (max (S (π i) 0) (R i 0))) :=
      Measure.restrict_apply_le _ _
    have hto := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hle
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 min_le_max), hdist1 i] at hto
    exact hto
  have hint_cross2 : ∫ x in Set.Icc (0 : ℝ) (1 - L), cross (x + L) ≤ matchingCost S R π := by
    dsimp only [cross]
    rw [integral_finsetSum _ fun i _ ↦ hterm_int2 i, matchingCost_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hterm_shift i, integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
      Measure.real]
    have hle : (volume.restrict (Set.Icc (0 : ℝ) (1 - L)))
        (Set.Icc (min (S (π i) 0) (R i 0) - L) (max (S (π i) 0) (R i 0) - L)) ≤
        volume (Set.Icc (min (S (π i) 0) (R i 0) - L) (max (S (π i) 0) (R i 0) - L)) :=
      Measure.restrict_apply_le _ _
    have hto := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hle
    rw [Real.volume_Icc,
      show (max (S (π i) 0) (R i 0) - L) - (min (S (π i) 0) (R i 0) - L) =
        max (S (π i) 0) (R i 0) - min (S (π i) 0) (R i 0) by ring,
      ENNReal.toReal_ofReal (sub_nonneg.2 min_le_max), hdist1 i] at hto
    exact hto
  calc
    ∫ x in Set.Icc (0 : ℝ) (1 - L), |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)|
      ≤ ∫ x in Set.Icc (0 : ℝ) (1 - L), (cross x + cross (x + L)) :=
        integral_mono hint_lhs (hcross1.add hcross2) hpt
    _ = (∫ x in Set.Icc (0 : ℝ) (1 - L), cross x) +
        (∫ x in Set.Icc (0 : ℝ) (1 - L), cross (x + L)) := integral_add hcross1 hcross2
    _ ≤ matchingCost S R π + matchingCost S R π := add_le_add hint_cross1 hint_cross2
    _ = 2 * optCost S R := by
        rw [(isMinCostMatching_iff S R π).1 (chooseMinCostMatching_spec S R)]; ring

/-- Lower bound for `d = 1` (**Lemma `lem:lb-smooth`**, `d = 1` case):
`expOptCost S (Measure.pi D) ≥ (1 / 288) * σ * √n` for ALL `n ≥ 1`, `σ ∈ (0, 1]`, and ALL `S`. -/
theorem opt_lb_smooth_d1 {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin 1))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin 1)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure 1)) :
    (1 / 288 : ℝ) * σ * Real.sqrt n ≤ expOptCost S (Measure.pi D) := by
  have hσ_pos : 0 < σ := (hsm ⟨0, hn⟩).pos
  have hσ_le : σ ≤ 1 := (hsm ⟨0, hn⟩).le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := σ / 4
  have hfin_vol : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (1 - L))) := by
    constructor; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let F : ℝ → (Fin n → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun x R ↦ |(intervalCount S x L : ℝ) - (intervalCount R x L : ℝ)|
  have hF_meas : Measurable (Function.uncurry F) := by
    have hmS : Measurable (fun p : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) ↦
        (intervalCount S p.1 L : ℝ)) := by
      have hrew : (fun p : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) ↦
            (intervalCount S p.1 L : ℝ)) =
          fun p ↦ ∑ i : Fin n, (Set.Icc (S i 0 - L) (S i 0)).indicator (fun _ ↦ (1 : ℝ)) p.1 := by
        funext ⟨x, R⟩
        rw [intervalCount, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : S i 0 ∈ Set.Icc x (x + L)
        · have hx' : x ∈ Set.Icc (S i 0 - L) (S i 0) := ⟨by linarith [hx.2], hx.1⟩
          simp [hx, hx']
        · have hx' : x ∉ Set.Icc (S i 0 - L) (S i 0) := fun h ↦ hx ⟨h.2, by linarith [h.1]⟩
          simp [hx, hx']
      rw [hrew]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    have hmR : Measurable (fun p : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) ↦
        (intervalCount p.2 p.1 L : ℝ)) := by
      have hrew : (fun p : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) ↦
            (intervalCount p.2 p.1 L : ℝ)) =
          fun p ↦ ∑ i : Fin n,
            ({q : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) |
              q.1 ≤ q.2 i 0 ∧ q.2 i 0 ≤ q.1 + L}).indicator (fun _ ↦ (1 : ℝ)) p := by
        funext ⟨x, R⟩
        rw [intervalCount, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : R i 0 ∈ Set.Icc x (x + L)
        · have hmem : (x, R) ∈ {q : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) |
              q.1 ≤ q.2 i 0 ∧ q.2 i 0 ≤ q.1 + L} := hx
          simp only [hx, ↓reduceIte, Nat.cast_one, Set.indicator_of_mem hmem]
        · have hmem : (x, R) ∉ {q : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) |
              q.1 ≤ q.2 i 0 ∧ q.2 i 0 ≤ q.1 + L} := hx
          simp only [hx, ↓reduceIte, Nat.cast_zero, Set.indicator_of_notMem hmem]
      rw [hrew]
      refine Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator ?_
      have hci : Continuous (fun q : ℝ × (Fin n → EuclideanSpace ℝ (Fin 1)) ↦ q.2 i 0) :=
        (EuclideanSpace.proj (0 : Fin 1)).continuous.comp ((continuous_apply i).comp continuous_snd)
      exact ((isClosed_le continuous_fst hci).inter
        (isClosed_le hci (continuous_fst.add continuous_const))).measurableSet
    exact continuous_abs.measurable.comp (hmS.sub hmR)
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Icc (0 : ℝ) (1 - L))).prod (Measure.pi D)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (n : ℝ)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖|(intervalCount S p.1 L : ℝ) - (intervalCount p.2 p.1 L : ℝ)|‖ ≤ (n : ℝ)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have hS_le : (intervalCount S p.1 L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hR_le : (intervalCount p.2 p.1 L : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (intervalCount S p.1 L)],
      by linarith [Nat.cast_nonneg (α := ℝ) (intervalCount p.2 p.1 L)]⟩
  have hW_int : IntegrableOn (fun x ↦ intervalExpected D x L) (Set.Icc (0 : ℝ) (1 - L)) volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrableOn_intervalProb L (D i)
  have hchain : (1 / 144 : ℝ) * σ * Real.sqrt n ≤ 2 * expOptCost S (Measure.pi D) := by
    calc
      (1 / 144 : ℝ) * σ * Real.sqrt n
        = (σ * (n : ℝ) / 8) / (18 * Real.sqrt n) := by
          rw [eq_div_iff (by positivity)]
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          calc
            (1 / 144 : ℝ) * σ * Real.sqrt n * (18 * Real.sqrt n)
              = (1 / 8 : ℝ) * σ * (Real.sqrt n * Real.sqrt n) := by ring
            _ = σ * (n : ℝ) / 8 := by rw [hsq]; ring
      _ ≤ (∫ x in Set.Icc (0 : ℝ) (1 - L), intervalExpected D x L) / (18 * Real.sqrt n) :=
          div_le_div_of_nonneg_right
            (integral_intervalExpected_ge hσ_pos hσ_le D hsm) (by positivity)
      _ = ∫ x in Set.Icc (0 : ℝ) (1 - L), intervalExpected D x L / (18 * Real.sqrt n) := by
          rw [integral_div]
      _ ≤ ∫ x in Set.Icc (0 : ℝ) (1 - L), (∫ R, F x R ∂Measure.pi D) :=
          integral_mono (hW_int.div_const _) hF_int.integral_prod_left
            (fun x ↦ bound_mean_devia_linear hn S D hsm x)
      _ = ∫ R, (∫ x in Set.Icc (0 : ℝ) (1 - L), F x R) ∂Measure.pi D :=
          integral_integral_swap hF_int
      _ ≤ ∫ R, 2 * optCost S R ∂Measure.pi D :=
          integral_mono hF_int.integral_prod_right
            ((integrable_optCost_of_smooth S D hsm).const_mul 2)
            (fun R ↦ interval_abs_diff_integral_le_two_mul_optCost L S R)
      _ = 2 * expOptCost S (Measure.pi D) := by
          rw [integral_const_mul, expOptCost_eq]
  linarith

/-- **Lemma `lem:lb-smooth`** (`main.tex` lines 782–791, unified across all dimensions `d ≥ 1`
and `n ≥ 1`): for any `σ`-smooth product distribution `D = ∏_i D_i` on `[0, 1]^d` and any
adversarial server configuration `S`,
`opt(S, D) ≥ (1 / 288) * σ * √n` (`d = 1`) and
`opt(S, D) ≥ (1 / 8) * σ^(1/d) * n^(1 - 1/d)` (`d ≥ 2`). -/
theorem opt_lb_smooth {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {σ : ℝ}
    (S : Fin n → EuclideanSpace ℝ (Fin d))
    (D : Fin n → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsProbabilityMeasure (D i)]
    (hsm : ∀ i, IsSmooth σ (D i) (uniformCubeMeasure d)) :
    (if d = 1 then (1 / 288 : ℝ) * σ * Real.sqrt n
     else (1 / 8 : ℝ) * σ ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ))) ≤
      expOptCost S (Measure.pi D) := by
  by_cases hd1 : d = 1
  · subst hd1
    simp only [↓reduceIte]
    exact opt_lb_smooth_d1 hn S D hsm
  · simp only [hd1, ↓reduceIte]
    exact opt_lb_smooth_near_neigh hd hn S D hsm

end OneDimLowerBound

end Papers.arxiv_2510_20288
