module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stephenson, Alex Newcombe, Eric
   Piette, Dennis Soemers, "Best Agent Identification for General Game Playing",
   arXiv:2507.00451 (v1), https://arxiv.org/abs/2507.00451. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00451.RCPPACInit

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Infinite-Product Multi-Bandit Non-Vacuity Witnesses and Rate Helpers

Constructs concrete infinite-product probability spaces (`Measure.infinitePi`) on unequal-arm
two-game environments (`ggpArmCounts = ![2, 3]`), establishes joint non-vacuity of zero-initialized
`RCP + PAC` (`ggpDemo_rcpPAC_nonvacuous`), and sets up the scaled-Bernoulli environment
(`ggpSepEnv`, `ggpSepRewards`) together with a Borel–Cantelli `n^{-1/4}` sample-mean concentration
rate lemma (`ae_sampleMean_rate_unit_interval`) used in
`Papers.«arxiv-2507.00451».SeparatedWitness`.

## Main declarations

* `Papers.«arxiv-2507.00451».bernoulliProductMeasure`,
  `Papers.«arxiv-2507.00451».bernoulliStream`,
  `Papers.«arxiv-2507.00451».fairCoinProductMeasure`,
  `Papers.«arxiv-2507.00451».scaledBernoulliStream`: Infinite-product Bernoulli and scaled-Bernoulli
  reward stream constructions.
* `Papers.«arxiv-2507.00451».ggpArmCounts`, `Papers.«arxiv-2507.00451».ggpDemoEnv`,
  `Papers.«arxiv-2507.00451».ggpDemo_rcpPAC_nonvacuous`: Two-game environment (`![2, 3]`, unique
  winner in game `0`, tied winners in game `1`) exercising `rcpPAC_*`.
* `Papers.«arxiv-2507.00451».ggpSepEnv`, `Papers.«arxiv-2507.00451».ggpSepMeasure`,
  `Papers.«arxiv-2507.00451».ggpSepRewards`: Two-game scaled-Bernoulli environment
  (`{7/8, 15/16}` vs `{1/16, 1/8}`) with unique optimal arms `{0}` and `{1}`.

## Source correspondence

* Section 2.2 (`MultiBanditEnv`, multiple optimal arms), Section 5.3 (1-pull initialization), and
  Appendix D (`\label{app:pac}`): intended-domain witness constructions for `rcpPAC_*`.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2507_00451

/-! ### 1. Infinite-Product Bernoulli and Scaled-Bernoulli Helpers -/

section ProductBernoulliHelpers

/-- Product Bernoulli measure on `(ArmIndex K × ℕ) → Bool` with marginal success means
`env.mean m k`. -/
noncomputable def bernoulliProductMeasure {M : ℕ} {K : Fin M → ℕ} (env : MultiBanditEnv M K)
    (h1 : env.IsUnitBounded) : Measure ((ArmIndex K × ℕ) → Bool) :=
  Measure.infinitePi fun idx ↦ bernoulliMeasure true false
    (⟨env.mean idx.1.1 idx.1.2, by
      have hm := env.mean_mem_Icc idx.1.1 idx.1.2
      rwa [env.isUnitBounded_iff.mp h1] at hm⟩ : ↥unitInterval)

instance instIsProbabilityMeasureBernoulliProduct {M : ℕ} {K : Fin M → ℕ}
    (env : MultiBanditEnv M K) (h1 : env.IsUnitBounded) :
    IsProbabilityMeasure (bernoulliProductMeasure env h1) := by
  unfold bernoulliProductMeasure; infer_instance

/-- Measure of a finite cylinder event `{ω | ∀ idx ∈ S, ω idx = true}` under
`bernoulliProductMeasure`. -/
theorem bernoulliProductMeasure_pi_singleton_true {M : ℕ} {K : Fin M → ℕ}
    (env : MultiBanditEnv M K) (h1 : env.IsUnitBounded) (S : Finset (ArmIndex K × ℕ)) :
    bernoulliProductMeasure env h1
        (Set.pi (S : Set (ArmIndex K × ℕ)) (fun _ ↦ ({true} : Set Bool))) =
      ∏ idx ∈ S, ENNReal.ofReal (env.mean idx.1.1 idx.1.2) := by
  unfold bernoulliProductMeasure
  rw [Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ MeasurableSet.of_discrete rfl Bool.false_ne_true,
    ENNReal.coe_nnreal_eq]
  have hm := env.mean_mem_Icc idx.1.1 idx.1.2
  rw [env.isUnitBounded_iff.mp h1] at hm
  simp

/-- `{0, 1}`-valued Bernoulli reward stream extracted from `(ArmIndex K × ℕ) → Bool`. -/
def bernoulliStream {M : ℕ} {K : Fin M → ℕ} (m : Fin M) (k : Fin (K m)) (s : ℕ)
    (ω : (ArmIndex K × ℕ) → Bool) : ℝ :=
  if ω (⟨m, k⟩, s) then 1 else 0

/-- Evaluation of `bernoulliStream` on a `true` coin flip. -/
theorem bernoulliStream_eq_one_of_true {M : ℕ} {K : Fin M → ℕ} {m : Fin M} {k : Fin (K m)}
    {s : ℕ} {ω : (ArmIndex K × ℕ) → Bool} (h : ω (⟨m, k⟩, s) = true) :
    bernoulliStream m k s ω = 1 := by
  simp [bernoulliStream, h]

/-- Evaluation of `bernoulliStream` on a `false` coin flip. -/
theorem bernoulliStream_eq_zero_of_false {M : ℕ} {K : Fin M → ℕ} {m : Fin M} {k : Fin (K m)}
    {s : ℕ} {ω : (ArmIndex K × ℕ) → Bool} (h : ω (⟨m, k⟩, s) = false) :
    bernoulliStream m k s ω = 0 := by
  simp [bernoulliStream, h]

/-- Measurability of `bernoulliStream m k s`. -/
theorem measurable_bernoulliStream {M : ℕ} {K : Fin M → ℕ} (m : Fin M) (k : Fin (K m))
    (s : ℕ) : Measurable (bernoulliStream m k s) :=
  (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
    (measurable_pi_apply ((⟨m, k⟩ : ArmIndex K), s))

/-- Every outcome of `bernoulliStream m k s` lies in `[0, 1]`. -/
theorem bernoulliStream_mem_Icc {M : ℕ} {K : Fin M → ℕ} (m : Fin M) (k : Fin (K m))
    (s : ℕ) (ω : (ArmIndex K × ℕ) → Bool) : bernoulliStream m k s ω ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [bernoulliStream]; split_ifs <;> norm_num

/-- Independence across pulls `s : ℕ` for `bernoulliStream m k` under
`bernoulliProductMeasure`. -/
theorem iIndepFun_bernoulliStream {M : ℕ} {K : Fin M → ℕ} (env : MultiBanditEnv M K)
    (h1 : env.IsUnitBounded) (m : Fin M) (k : Fin (K m)) :
    iIndepFun (bernoulliStream m k) (bernoulliProductMeasure env h1) := by
  let g : ArmIndex K × ℕ → Bool → ℝ := fun _ b ↦ if b then (1 : ℝ) else 0
  have hall : iIndepFun (fun (idx : ArmIndex K × ℕ) (ω : (ArmIndex K × ℕ) → Bool) ↦ g idx (ω idx))
      (bernoulliProductMeasure env h1) := by
    unfold bernoulliProductMeasure
    exact iIndepFun_infinitePi (X := g) fun _ ↦ measurable_of_finite _
  have hinj : Function.Injective (fun s : ℕ ↦ ((⟨m, k⟩ : ArmIndex K), s)) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  exact ProbabilityTheory.iIndepFun.precomp
    (g := fun s : ℕ ↦ ((⟨m, k⟩ : ArmIndex K), s)) hinj hall

/-- Expectation of `bernoulliStream m k s` equals `env.mean m k`. -/
theorem integral_bernoulliStream {M : ℕ} {K : Fin M → ℕ} (env : MultiBanditEnv M K)
    (h1 : env.IsUnitBounded) (m : Fin M) (k : Fin (K m)) (s : ℕ) :
    (bernoulliProductMeasure env h1)[bernoulliStream m k s] = env.mean m k := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  let ev : ((ArmIndex K × ℕ) → Bool) → Bool := fun ω ↦ ω ((⟨m, k⟩ : ArmIndex K), s)
  have hev : Measurable ev := measurable_pi_apply ((⟨m, k⟩ : ArmIndex K), s)
  change ∫ ω, g (ev ω) ∂bernoulliProductMeasure env h1 = env.mean m k
  rw [← integral_map hev.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    bernoulliProductMeasure, Measure.infinitePi_map_eval, integral_bernoulliMeasure]
  simp [g]

/-- Variance of `bernoulliStream m k s` equals `env.mean m k * (1 - env.mean m k)`. -/
theorem variance_bernoulliStream {M : ℕ} {K : Fin M → ℕ} (env : MultiBanditEnv M K)
    (h1 : env.IsUnitBounded) (m : Fin M) (k : Fin (K m)) (s : ℕ) :
    ProbabilityTheory.variance (bernoulliStream m k s) (bernoulliProductMeasure env h1) =
      env.mean m k * (1 - env.mean m k) := by
  have hmem : MemLp (bernoulliStream m k s) 2 (bernoulliProductMeasure env h1) :=
    MemLp.of_bound (measurable_bernoulliStream m k s).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        have hb := bernoulliStream_mem_Icc m k s ω
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hsq : (bernoulliStream m k s : ((ArmIndex K × ℕ) → Bool) → ℝ) ^ 2 =
      bernoulliStream m k s := by
    ext ω; simp only [Pi.pow_apply, bernoulliStream]; split_ifs <;> norm_num
  rw [variance_eq_sub hmem, hsq, integral_bernoulliStream]; ring

/-- Fair-coin infinite-product probability measure on `(ArmIndex K × ℕ) → Bool`. -/
noncomputable def fairCoinProductMeasure {M : ℕ} (K : Fin M → ℕ) :
    Measure ((ArmIndex K × ℕ) → Bool) :=
  Measure.infinitePi fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance instIsProbabilityMeasureFairCoinProduct {M : ℕ} (K : Fin M → ℕ) :
    IsProbabilityMeasure (fairCoinProductMeasure K) := by
  unfold fairCoinProductMeasure; infer_instance

/-- Scaled fair-coin Bernoulli stream taking values in `{lo m k, hi m k}`. -/
def scaledBernoulliStream {M : ℕ} {K : Fin M → ℕ} (lo hi : (m : Fin M) → Fin (K m) → ℝ)
    (m : Fin M) (k : Fin (K m)) (s : ℕ) (ω : (ArmIndex K × ℕ) → Bool) : ℝ :=
  if ω (⟨m, k⟩, s) then hi m k else lo m k

/-- Measurability of `scaledBernoulliStream lo hi m k s`. -/
theorem measurable_scaledBernoulliStream {M : ℕ} {K : Fin M → ℕ}
    (lo hi : (m : Fin M) → Fin (K m) → ℝ) (m : Fin M) (k : Fin (K m)) (s : ℕ) :
    Measurable (scaledBernoulliStream lo hi m k s) :=
  (measurable_of_finite (fun b : Bool ↦ if b then hi m k else lo m k)).comp
    (measurable_pi_apply ((⟨m, k⟩ : ArmIndex K), s))

/-- Every outcome of `scaledBernoulliStream lo hi m k s` lies in `[lo m k, hi m k]` when
`lo m k ≤ hi m k`. -/
theorem scaledBernoulliStream_mem_Icc {M : ℕ} {K : Fin M → ℕ}
    {lo hi : (m : Fin M) → Fin (K m) → ℝ} (hle : ∀ m k, lo m k ≤ hi m k)
    (m : Fin M) (k : Fin (K m)) (s : ℕ) (ω : (ArmIndex K × ℕ) → Bool) :
    scaledBernoulliStream lo hi m k s ω ∈ Set.Icc (lo m k) (hi m k) := by
  simp only [scaledBernoulliStream]; split_ifs
  · exact ⟨hle m k, le_rfl⟩
  · exact ⟨le_rfl, hle m k⟩

/-- Independence across pulls `s : ℕ` for `scaledBernoulliStream lo hi m k`. -/
theorem iIndepFun_scaledBernoulliStream {M : ℕ} {K : Fin M → ℕ}
    (lo hi : (m : Fin M) → Fin (K m) → ℝ) (m : Fin M) (k : Fin (K m)) :
    iIndepFun (scaledBernoulliStream lo hi m k) (fairCoinProductMeasure K) := by
  let g : ArmIndex K × ℕ → Bool → ℝ :=
    fun idx b ↦ if b then hi idx.1.1 idx.1.2 else lo idx.1.1 idx.1.2
  have hall : iIndepFun (fun (idx : ArmIndex K × ℕ) (ω : (ArmIndex K × ℕ) → Bool) ↦ g idx (ω idx))
      (fairCoinProductMeasure K) := by
    unfold fairCoinProductMeasure
    exact iIndepFun_infinitePi (X := g) fun _ ↦ measurable_of_finite _
  have hinj : Function.Injective (fun s : ℕ ↦ ((⟨m, k⟩ : ArmIndex K), s)) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  exact ProbabilityTheory.iIndepFun.precomp
    (g := fun s : ℕ ↦ ((⟨m, k⟩ : ArmIndex K), s)) hinj hall

/-- Expectation of `scaledBernoulliStream lo hi m k s` equals `(lo m k + hi m k) / 2`. -/
theorem integral_scaledBernoulliStream {M : ℕ} {K : Fin M → ℕ}
    (lo hi : (m : Fin M) → Fin (K m) → ℝ) (m : Fin M) (k : Fin (K m)) (s : ℕ) :
    (fairCoinProductMeasure K)[scaledBernoulliStream lo hi m k s] = (lo m k + hi m k) / 2 := by
  let g : Bool → ℝ := fun b ↦ if b then hi m k else lo m k
  let ev : ((ArmIndex K × ℕ) → Bool) → Bool := fun ω ↦ ω ((⟨m, k⟩ : ArmIndex K), s)
  have hev : Measurable ev := measurable_pi_apply ((⟨m, k⟩ : ArmIndex K), s)
  change ∫ ω, g (ev ω) ∂fairCoinProductMeasure K = (lo m k + hi m k) / 2
  rw [← integral_map hev.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    fairCoinProductMeasure, Measure.infinitePi_map_eval, integral_bernoulliMeasure]
  simp only [g, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Variance of `scaledBernoulliStream lo hi m k s` equals `((hi m k - lo m k) / 2) ^ 2`. -/
theorem variance_scaledBernoulliStream {M : ℕ} {K : Fin M → ℕ}
    (lo hi : (m : Fin M) → Fin (K m) → ℝ) (m : Fin M) (k : Fin (K m)) (s : ℕ) :
    ProbabilityTheory.variance (scaledBernoulliStream lo hi m k s) (fairCoinProductMeasure K) =
      ((hi m k - lo m k) / 2) ^ 2 := by
  let C := max |lo m k| |hi m k|
  have hmem : MemLp (scaledBernoulliStream lo hi m k s) 2 (fairCoinProductMeasure K) :=
    MemLp.of_bound (measurable_scaledBernoulliStream lo hi m k s).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [scaledBernoulliStream, Real.norm_eq_abs]; split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _)
  have hsq : (scaledBernoulliStream lo hi m k s : ((ArmIndex K × ℕ) → Bool) → ℝ) ^ 2 =
      scaledBernoulliStream (fun m' k' ↦ lo m' k' ^ 2) (fun m' k' ↦ hi m' k' ^ 2) m k s := by
    ext ω; simp only [Pi.pow_apply, scaledBernoulliStream]; split_ifs <;> rfl
  rw [variance_eq_sub hmem, hsq, integral_scaledBernoulliStream, integral_scaledBernoulliStream]
  ring

/-- Almost-sure `n ^ (-1/4)` empirical mean concentration for i.i.d. `[0, 1]`-bounded streams. -/
theorem ae_sampleMean_rate_unit_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P)
    (h_meas : ∀ s, Measurable (X s)) (h_bound : ∀ s ω, X s ω ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} (h_mean : ∀ s, P[X s] = μ) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n, K ≤ n → 1 ≤ n →
      |sampleMean (fun s ↦ X s ω) n - μ| ≤ 1 / √(√(n : ℝ)) := by
  let E : ℕ → Set Ω := fun r ↦
    {ω | |sampleMean (fun s ↦ X s ω) (r + 1) - μ| > 1 / √(√((r + 1 : ℕ) : ℝ))}
  have hE_le : ∀ r : ℕ, P.real (E r) ≤ 3 / ((r + 1 : ℕ) : ℝ) ^ 2 := fun r ↦ by
    let n := r + 1
    have hn : 0 < n := Nat.succ_pos r
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let δ₀ : ℝ := 2 * Real.exp (-2 * √(n : ℝ))
    have hδ₀ : 0 < δ₀ := by positivity
    have hrad : Real.sqrt (Real.log (2 / δ₀) / (2 * (n : ℝ))) = 1 / √(√(n : ℝ)) := by
      have harg : Real.log (2 / δ₀) / (2 * (n : ℝ)) = 1 / √(n : ℝ) := by
        have h2d : 2 / δ₀ = Real.exp (2 * √(n : ℝ)) := by
          dsimp [δ₀]
          rw [show (-2 : ℝ) * √(n : ℝ) = -(2 * √(n : ℝ)) by ring, Real.exp_neg]
          have hexp : Real.exp (2 * √(n : ℝ)) ≠ 0 := Real.exp_ne_zero _
          field_simp
        rw [h2d, Real.log_exp]
        have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
        have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
        field_simp; linarith
      rw [harg, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hhoeff := hoeffding_sampleMean_unit_interval h_indep
      (fun s _ ↦ (h_meas s).aemeasurable)
      (fun s _ ↦ Filter.Eventually.of_forall (h_bound s)) (fun s _ ↦ h_mean s) hn hδ₀
    rw [hrad] at hhoeff
    have hexp_le : Real.exp (-2 * √(n : ℝ)) ≤ 24 / (2 * √(n : ℝ)) ^ 4 := by
      have h4 := Real.pow_div_factorial_le_exp (x := 2 * √(n : ℝ)) (by positivity) 4
      have hfact : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
      rw [hfact] at h4
      rw [show (-2 : ℝ) * √(n : ℝ) = -(2 * √(n : ℝ)) by ring, Real.exp_neg,
        le_div_iff₀ (by positivity)]
      calc (Real.exp (2 * √(n : ℝ)))⁻¹ * (2 * √(n : ℝ)) ^ 4
          ≤ (Real.exp (2 * √(n : ℝ)))⁻¹ * (24 * Real.exp (2 * √(n : ℝ))) := by
            gcongr; linarith [(div_le_iff₀ (by positivity)).mp h4]
        _ = 24 := by
            have := (Real.exp_pos (2 * √(n : ℝ))).ne'; field_simp
    have h24 : 2 * (24 / (2 * √(n : ℝ)) ^ 4) = 3 / (n : ℝ) ^ 2 := by
      have hpow : (2 * √(n : ℝ)) ^ 4 = 16 * (n : ℝ) ^ 2 := by
        calc (2 * √(n : ℝ)) ^ 4 = 16 * (√(n : ℝ) ^ 2) ^ 2 := by ring
          _ = 16 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      rw [hpow]; ring
    exact hhoeff.trans (by dsimp [δ₀]; linarith)
  have hsum : Summable (fun r : ℕ ↦ 3 / ((r + 1 : ℕ) : ℝ) ^ 2) := by
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h3 := (h2.comp_injective Nat.succ_injective).mul_left (3 : ℝ)
    exact h3.congr fun r ↦ by simp [div_eq_mul_inv]
  have hsum_P : (∑' r : ℕ, P (E r)) ≠ ⊤ := by
    have hP_le : ∀ r, P (E r) ≤ ENNReal.ofReal (3 / ((r + 1 : ℕ) : ℝ) ^ 2) := fun r ↦ by
      rw [← MeasureTheory.ofReal_measureReal (s := E r) (μ := P)]
      exact ENNReal.ofReal_le_ofReal (hE_le r)
    have htsum_le : ∑' r : ℕ, P (E r) ≤ ∑' r : ℕ, ENNReal.ofReal (3 / ((r + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_le_tsum hP_le
    have hne : ∑' r : ℕ, ENNReal.ofReal (3 / ((r + 1 : ℕ) : ℝ) ^ 2) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) hsum]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne htsum_le
  have hnull : P (Filter.limsup E Filter.atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero hsum_P
  have hae : ∀ᵐ ω ∂P, ω ∉ Filter.limsup E Filter.atTop := ae_iff.mpr (by simpa using hnull)
  refine hae.mono fun ω hω ↦ ?_
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
  obtain ⟨K₀, hK₀⟩ := hω
  refine ⟨K₀ + 1, fun n hnK hn1 ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hnot := hK₀ r (by omega)
  simp only [E, Set.mem_ofPred_eq, gt_iff_lt, not_lt] at hnot
  exact hnot

/-- Pointwise `[a, b]` bounds propagate to `sampleMean Y n` for all `n ≥ 1`. -/
theorem sampleMean_mem_Icc_of_forall {Y : ℕ → ℝ} {a b : ℝ} (hY : ∀ s, Y s ∈ Set.Icc a b)
    {n : ℕ} (hn : 1 ≤ n) : sampleMean Y n ∈ Set.Icc a b := by
  rw [sampleMean_of_ne_zero _ (by omega)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo : (n : ℝ) * a ≤ ∑ s ∈ Finset.range n, Y s := by
    calc (n : ℝ) * a = ∑ _s ∈ Finset.range n, a := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ s ∈ Finset.range n, Y s := Finset.sum_le_sum fun s _ ↦ (hY s).1
  have hhi : ∑ s ∈ Finset.range n, Y s ≤ (n : ℝ) * b := by
    calc ∑ s ∈ Finset.range n, Y s ≤ ∑ _s ∈ Finset.range n, b :=
          Finset.sum_le_sum fun s _ ↦ (hY s).2
      _ = (n : ℝ) * b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ⟨(le_div_iff₀ hn_pos).mpr (by linarith), (div_le_iff₀ hn_pos).mpr (by linarith)⟩

end ProductBernoulliHelpers

/-! ### 2. Zero-Initialized Two-Game Non-Vacuity Witness -/

/-- Unequal per-game agent counts `![2, 3]` for the two-game general-game-playing demonstration. -/
def ggpArmCounts : Fin 2 → ℕ := ![2, 3]

/-- Every game in `ggpArmCounts` has at least one available agent. -/
instance instNeZeroGgpArmCounts (m : Fin 2) : NeZero (ggpArmCounts m) := by
  fin_cases m <;> exact ⟨by decide⟩

/-- Total number of arms across both games in `ggpArmCounts` equals `5`. -/
theorem totalArms_ggpArmCounts : totalArms ggpArmCounts = 5 := by
  rw [totalArms_def, Fin.sum_univ_two]; rfl

/-- Game `0` in `ggpArmCounts` has `2` agents. -/
@[simp] theorem ggpArmCounts_zero : ggpArmCounts 0 = 2 := by rfl

/-- Game `1` in `ggpArmCounts` has `3` agents. -/
@[simp] theorem ggpArmCounts_one : ggpArmCounts 1 = 3 := by rfl

/-- The two games in `ggpArmCounts` have unequal numbers of agents (`2 ≠ 3`). -/
theorem ggpArmCounts_ne : ggpArmCounts 0 ≠ ggpArmCounts 1 := by decide

/-- Expected win-rate table for the two-game demonstration environment: game `0` has means
`(3 / 4, 1 / 4)` and game `1` has means `(2 / 3, 2 / 3, 1 / 3)`. -/
noncomputable def ggpDemoMean (m : Fin 2) (k : Fin (ggpArmCounts m)) : ℝ :=
  if m.val = 0 then (if k.val = 0 then 3 / 4 else 1 / 4)
  else (if k.val ≤ 1 then 2 / 3 else 1 / 3)

private lemma ggpDemoMean_mem_Ioo (m : Fin 2) (k : Fin (ggpArmCounts m)) :
    ggpDemoMean m k ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [ggpDemoMean]; split_ifs <;> norm_num

/-- Non-degenerate unit-bounded general-game-playing environment on `2` games with unequal arm
counts `![2, 3]`, a unique optimal agent in game `0`, and two tied optimal agents in game `1`. -/
noncomputable def ggpDemoEnv : MultiBanditEnv 2 ggpArmCounts where
  bound := 1
  bound_nonneg := zero_le_one
  mean := ggpDemoMean
  mean_mem_Icc m k := Set.Ioo_subset_Icc_self (ggpDemoMean_mem_Ioo m k)

/-- Infinite-product sample space `(ArmIndex ggpArmCounts × ℕ) → Bool` for `ggpArmCounts`. -/
abbrev GgpDemoSampleSpace : Type := (ArmIndex ggpArmCounts × ℕ) → Bool

/-- Product Bernoulli probability measure on `GgpDemoSampleSpace` with marginals
`ggpDemoEnv.mean`. -/
noncomputable def ggpDemoMeasure : Measure GgpDemoSampleSpace :=
  bernoulliProductMeasure ggpDemoEnv (ggpDemoEnv.isUnitBounded_iff.mpr rfl)

/-- Probability-measure instance on `ggpDemoMeasure`. -/
instance instIsProbabilityMeasureGgpDemoMeasure : IsProbabilityMeasure ggpDemoMeasure := by
  unfold ggpDemoMeasure bernoulliProductMeasure; infer_instance

/-- `[0, 1]`-valued Bernoulli reward streams on `GgpDemoSampleSpace`. -/
def ggpDemoRewards (m : Fin 2) (k : Fin (ggpArmCounts m)) (s : ℕ) (ω : GgpDemoSampleSpace) : ℝ :=
  bernoulliStream m k s ω

/-- **Intended-domain joint non-vacuity of `RCP + PAC`** on `ggpDemoEnv`: simultaneously
establishes unit reward bounds, unequal arm counts (`2 ≠ 3`), a unique optimal agent in game `0`
and two optimal agents in game `1`, i.i.d. `[0, 1]` Bernoulli streams with strictly positive
variances, anytime uniform coverage `≥ 1 - δ`, and stopped error probability `≤ δ`. -/
theorem ggpDemo_rcpPAC_nonvacuous :
    ggpDemoEnv.IsUnitBounded ∧
      ggpArmCounts 0 ≠ ggpArmCounts 1 ∧
      (ggpDemoEnv.optimalArms 0).card = 1 ∧
      (ggpDemoEnv.optimalArms 1).card = 2 ∧
      (∀ m k, iIndepFun (ggpDemoRewards m k) ggpDemoMeasure) ∧
      (∀ m k s, Measurable (ggpDemoRewards m k s)) ∧
      (∀ m k s ω, ggpDemoRewards m k s ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m k s, ggpDemoMeasure[ggpDemoRewards m k s] = ggpDemoEnv.mean m k) ∧
      (∀ m k, 0 < ProbabilityTheory.variance (ggpDemoRewards m k 0) ggpDemoMeasure) ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        1 - δ ≤ ggpDemoMeasure.real (uniformCoverageEvent ggpDemoEnv δ
          (fun ω ↦ rcpPACPullSeq δ (fun m k s ↦ ggpDemoRewards m k s ω)) ggpDemoRewards) ∧
        ggpDemoMeasure.real {ω | ω ∈ pacSeparatedStopEvent
            (fun ω t m k ↦ (armPacInterval δ
              (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ ggpDemoRewards m' k' s ω'))
              ggpDemoRewards ω t m k).1)
            (fun ω t m k ↦ (armPacInterval δ
              (fun ω' ↦ rcpPACPullSeq δ (fun m' k' s ↦ ggpDemoRewards m' k' s ω'))
              ggpDemoRewards ω t m k).2)
            (fun ω t ↦ rcpPACRecommend δ (fun m' k' s ↦ ggpDemoRewards m' k' s ω) t)
            (rcpPACStoppingTime δ ggpDemoRewards) ∧
          ∃ m, rcpPACRecommend δ (fun m' k' s ↦ ggpDemoRewards m' k' s ω)
            (rcpPACStoppingTime δ ggpDemoRewards ω) m ∉ ggpDemoEnv.optimalArms m} ≤ δ := by
  have h1 : ggpDemoEnv.IsUnitBounded := ggpDemoEnv.isUnitBounded_iff.mpr rfl
  have hbest0 : ggpDemoEnv.bestMean 0 = 3 / 4 := le_antisymm
    ((ggpDemoEnv.bestMean_le_iff 0).mpr fun k ↦ by
      fin_cases k <;> simp [ggpDemoEnv, ggpDemoMean]; norm_num)
    (by
      have h0 := ggpDemoEnv.mean_le_bestMean 0 0
      simpa [ggpDemoEnv, ggpDemoMean] using h0)
  have hbest1 : ggpDemoEnv.bestMean 1 = 2 / 3 := le_antisymm
    ((ggpDemoEnv.bestMean_le_iff 1).mpr fun k ↦ by
      fin_cases k <;> simp [ggpDemoEnv, ggpDemoMean]; norm_num)
    (by
      have h0 := ggpDemoEnv.mean_le_bestMean 1 0
      simpa [ggpDemoEnv, ggpDemoMean] using h0)
  have hopt0 : ggpDemoEnv.optimalArms 0 = {0} := by
    ext k; rw [ggpDemoEnv.mem_optimalArms_iff, hbest0]
    fin_cases k
    · simp only [Fin.isValue, ggpDemoEnv, ggpDemoMean, Fin.val_zero, ↓reduceIte,
        Finset.mem_singleton]
      exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩
    · simp only [Fin.isValue, ggpDemoEnv, ggpDemoMean, Fin.val_zero, ↓reduceIte,
        one_ne_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (by decide)⟩
  have hopt1 : ggpDemoEnv.optimalArms 1 = {0, 1} := by
    ext k; rw [ggpDemoEnv.mem_optimalArms_iff, hbest1]
    fin_cases k
    · simp only [Fin.isValue, ggpDemoEnv, ggpDemoMean, Fin.val_one, one_ne_zero,
        ↓reduceIte, Nat.zero_le, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num⟩
    · simp only [Fin.isValue, ggpDemoEnv, ggpDemoMean, Fin.val_one, one_ne_zero,
        ↓reduceIte, le_refl, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by norm_num⟩
    · simp only [Fin.isValue, ggpDemoEnv, ggpDemoMean, Fin.val_one, one_ne_zero,
        ↓reduceIte, Nat.reduceLeDiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ absurd h (by norm_num),
        fun h ↦ by rcases h with h0 | h1 <;> exact absurd (by assumption) (by decide)⟩
  have hindep : ∀ m k, iIndepFun (ggpDemoRewards m k) ggpDemoMeasure :=
    iIndepFun_bernoulliStream ggpDemoEnv h1
  have hmeas : ∀ m k s, Measurable (ggpDemoRewards m k s) := measurable_bernoulliStream
  have hbound : ∀ m k s ω, ggpDemoRewards m k s ω ∈ Set.Icc (0 : ℝ) 1 := bernoulliStream_mem_Icc
  have hmean : ∀ m k s, ggpDemoMeasure[ggpDemoRewards m k s] = ggpDemoEnv.mean m k :=
    integral_bernoulliStream ggpDemoEnv h1
  refine ⟨h1, by decide, by rw [hopt0]; rfl, by rw [hopt1]; decide, hindep, hmeas, hbound, hmean,
    fun m k ↦ ?_, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · unfold ggpDemoRewards ggpDemoMeasure
    rw [variance_bernoulliStream ggpDemoEnv h1 m k 0]
    have hIoo := ggpDemoMean_mem_Ioo m k
    exact mul_pos hIoo.1 (sub_pos.mpr hIoo.2)
  · exact rcpPAC_prob_uniformCoverageEvent_ge ggpDemoEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean
  · exact rcpPAC_stopped_prob_error_le ggpDemoEnv hδ.1 hindep hmeas
      (fun m k s ↦ Filter.Eventually.of_forall (hbound m k s)) hmean

/-! ### 3. Separated Two-Game Environment Definitions -/

/-- Optimal agent index in `ggpSepEnv`: agent `0` in game `0` and agent `1` in game `1`. -/
def ggpSepOptIdx : (m : Fin 2) → Fin (ggpArmCounts m)
  | 0 => 0
  | 1 => 1

/-- In game `0`, the unique optimal agent in `ggpSepEnv` is `0`. -/
@[simp] theorem ggpSepOptIdx_zero : ggpSepOptIdx 0 = 0 := by rfl

/-- In game `1`, the unique optimal agent in `ggpSepEnv` is `1`. -/
@[simp] theorem ggpSepOptIdx_one : ggpSepOptIdx 1 = 1 := by rfl

/-- Lower outcome values of `ggpSepRewards`: `7 / 8` for optimal arms and `1 / 16` otherwise. -/
noncomputable def ggpSepLo (m : Fin 2) (k : Fin (ggpArmCounts m)) : ℝ :=
  if k = ggpSepOptIdx m then 7 / 8 else 1 / 16

/-- Upper outcome values of `ggpSepRewards`: `15 / 16` for optimal arms and `1 / 8` otherwise. -/
noncomputable def ggpSepHi (m : Fin 2) (k : Fin (ggpArmCounts m)) : ℝ :=
  if k = ggpSepOptIdx m then 15 / 16 else 1 / 8

/-- True mean rewards of `ggpSepEnv`: `29 / 32` for optimal arms and `3 / 32` otherwise. -/
noncomputable def ggpSepMean (m : Fin 2) (k : Fin (ggpArmCounts m)) : ℝ :=
  (ggpSepLo m k + ggpSepHi m k) / 2

/-- Strict separation of outcome endpoints on `ggpSepRewards`. -/
theorem ggpSepLo_lt_hi (m : Fin 2) (k : Fin (ggpArmCounts m)) :
    ggpSepLo m k < ggpSepHi m k := by
  simp only [ggpSepLo, ggpSepHi]; split_ifs <;> norm_num

/-- Optimal-arm lower outcome in `ggpSepRewards` equals `7 / 8`. -/
theorem ggpSepLo_opt (m : Fin 2) : ggpSepLo m (ggpSepOptIdx m) = 7 / 8 := by
  simp [ggpSepLo]

/-- Suboptimal-arm lower outcome in `ggpSepRewards` equals `1 / 16`. -/
theorem ggpSepLo_sub {m : Fin 2} {k : Fin (ggpArmCounts m)} (hk : k ≠ ggpSepOptIdx m) :
    ggpSepLo m k = 1 / 16 := by
  simp [ggpSepLo, hk]

/-- Optimal-arm upper outcome in `ggpSepRewards` equals `15 / 16`. -/
theorem ggpSepHi_opt (m : Fin 2) : ggpSepHi m (ggpSepOptIdx m) = 15 / 16 := by
  simp [ggpSepHi]

/-- Suboptimal-arm upper outcome in `ggpSepRewards` equals `1 / 8`. -/
theorem ggpSepHi_sub {m : Fin 2} {k : Fin (ggpArmCounts m)} (hk : k ≠ ggpSepOptIdx m) :
    ggpSepHi m k = 1 / 8 := by
  simp [ggpSepHi, hk]

/-- Optimal-arm true mean in `ggpSepEnv` equals `29 / 32`. -/
theorem ggpSepMean_opt (m : Fin 2) : ggpSepMean m (ggpSepOptIdx m) = 29 / 32 := by
  rw [ggpSepMean, ggpSepLo_opt, ggpSepHi_opt]; norm_num

/-- Suboptimal-arm true mean in `ggpSepEnv` equals `3 / 32`. -/
theorem ggpSepMean_sub {m : Fin 2} {k : Fin (ggpArmCounts m)} (hk : k ≠ ggpSepOptIdx m) :
    ggpSepMean m k = 3 / 32 := by
  rw [ggpSepMean, ggpSepLo_sub hk, ggpSepHi_sub hk]; norm_num

private lemma ggpSepMean_mem_Icc (m : Fin 2) (k : Fin (ggpArmCounts m)) :
    ggpSepMean m k ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [ggpSepMean, ggpSepLo, ggpSepHi]; split_ifs <;> norm_num

/-- Non-degenerate separated two-game environment on `ggpArmCounts = ![2, 3]` with unique optimal
agents (`ggpSepOptIdx 0 = 0`, `ggpSepOptIdx 1 = 1`) and wide separated reward bands. -/
noncomputable def ggpSepEnv : MultiBanditEnv 2 ggpArmCounts where
  bound := 1
  bound_nonneg := zero_le_one
  mean := ggpSepMean
  mean_mem_Icc := ggpSepMean_mem_Icc

/-- Definitional equation for `ggpSepEnv.mean`. -/
@[simp] theorem ggpSepEnv_mean (m : Fin 2) (k : Fin (ggpArmCounts m)) :
    ggpSepEnv.mean m k = ggpSepMean m k := by rfl

/-- Unit-boundedness of `ggpSepEnv`. -/
theorem ggpSepEnv_isUnitBounded : ggpSepEnv.IsUnitBounded := by
  exact ggpSepEnv.isUnitBounded_iff.mpr rfl

/-- Fair-coin product probability measure on `GgpDemoSampleSpace` driving `ggpSepRewards`. -/
noncomputable def ggpSepMeasure : Measure GgpDemoSampleSpace :=
  fairCoinProductMeasure ggpArmCounts

instance instIsProbabilityMeasureGgpSepMeasure : IsProbabilityMeasure ggpSepMeasure := by
  unfold ggpSepMeasure fairCoinProductMeasure; infer_instance

/-- Scaled fair-coin Bernoulli reward streams on `{7 / 8, 15 / 16}` (optimal) and
`{1 / 16, 1 / 8}` (suboptimal). -/
noncomputable def ggpSepRewards (m : Fin 2) (k : Fin (ggpArmCounts m)) (s : ℕ)
    (ω : GgpDemoSampleSpace) : ℝ :=
  scaledBernoulliStream ggpSepLo ggpSepHi m k s ω

/-- Optimal-arm rewards in `ggpSepRewards` lie in `[7 / 8, 15 / 16]`. -/
theorem ggpSepRewards_mem_Icc_opt (m : Fin 2) (s : ℕ) (ω : GgpDemoSampleSpace) :
    ggpSepRewards m (ggpSepOptIdx m) s ω ∈ Set.Icc (7 / 8 : ℝ) (15 / 16) := by
  have hb := scaledBernoulliStream_mem_Icc (fun m' k' ↦ (ggpSepLo_lt_hi m' k').le) m
    (ggpSepOptIdx m) s ω
  rwa [ggpSepLo_opt, ggpSepHi_opt] at hb

/-- Suboptimal-arm rewards in `ggpSepRewards` lie in `[1 / 16, 1 / 8]`. -/
theorem ggpSepRewards_mem_Icc_sub {m : Fin 2} {k : Fin (ggpArmCounts m)}
    (hk : k ≠ ggpSepOptIdx m) (s : ℕ) (ω : GgpDemoSampleSpace) :
    ggpSepRewards m k s ω ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) := by
  have hb := scaledBernoulliStream_mem_Icc (fun m' k' ↦ (ggpSepLo_lt_hi m' k').le) m k s ω
  rwa [ggpSepLo_sub hk, ggpSepHi_sub hk] at hb

/-- Every outcome of `ggpSepRewards` lies in `[0, 1]`. -/
theorem ggpSepRewards_mem_unit_Icc (m : Fin 2) (k : Fin (ggpArmCounts m)) (s : ℕ)
    (ω : GgpDemoSampleSpace) : ggpSepRewards m k s ω ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hk : k = ggpSepOptIdx m
  · subst hk
    have h := ggpSepRewards_mem_Icc_opt m s ω
    exact ⟨(by norm_num : (0 : ℝ) ≤ 7 / 8).trans h.1, h.2.trans (by norm_num)⟩
  · have h := ggpSepRewards_mem_Icc_sub hk s ω
    exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 16).trans h.1, h.2.trans (by norm_num)⟩

/-- Independence across pulls `s : ℕ` for `ggpSepRewards m k` under `ggpSepMeasure`. -/
theorem iIndepFun_ggpSepRewards (m : Fin 2) (k : Fin (ggpArmCounts m)) :
    iIndepFun (ggpSepRewards m k) ggpSepMeasure :=
  iIndepFun_scaledBernoulliStream ggpSepLo ggpSepHi m k

/-- Measurability of `ggpSepRewards m k s`. -/
theorem measurable_ggpSepRewards (m : Fin 2) (k : Fin (ggpArmCounts m)) (s : ℕ) :
    Measurable (ggpSepRewards m k s) :=
  measurable_scaledBernoulliStream ggpSepLo ggpSepHi m k s

/-- Expectation of `ggpSepRewards m k s` equals `ggpSepEnv.mean m k`. -/
theorem integral_ggpSepRewards (m : Fin 2) (k : Fin (ggpArmCounts m)) (s : ℕ) :
    ggpSepMeasure[ggpSepRewards m k s] = ggpSepEnv.mean m k :=
  integral_scaledBernoulliStream ggpSepLo ggpSepHi m k s

/-- Variance of `ggpSepRewards m k s` equals `((ggpSepHi m k - ggpSepLo m k) / 2) ^ 2 > 0`. -/
theorem variance_ggpSepRewards_pos (m : Fin 2) (k : Fin (ggpArmCounts m)) :
    0 < ProbabilityTheory.variance (ggpSepRewards m k 0) ggpSepMeasure := by
  unfold ggpSepRewards ggpSepMeasure
  rw [variance_scaledBernoulliStream]
  exact sq_pos_of_pos (by linarith [ggpSepLo_lt_hi m k])

/-- Finset of suboptimal arms across both games of `ggpSepEnv`. -/
def ggpSepSubArms : Finset (ArmIndex ggpArmCounts) :=
  Finset.univ.filter fun p ↦ p.2 ≠ ggpSepOptIdx p.1

/-- Membership characterization for `ggpSepSubArms`. -/
@[simp] theorem mem_ggpSepSubArms_iff {p : ArmIndex ggpArmCounts} :
    p ∈ ggpSepSubArms ↔ p.2 ≠ ggpSepOptIdx p.1 := by
  simp [ggpSepSubArms]

/-- `ggpSepSubArms` contains exactly `3` suboptimal arms across both games. -/
theorem card_ggpSepSubArms : ggpSepSubArms.card = 3 := by
  unfold ggpSepSubArms; decide

/-- Complement of `ggpSepSubArms` consists of the two unique optimal arms. -/
theorem univ_sdiff_ggpSepSubArms :
    (Finset.univ \ ggpSepSubArms : Finset (ArmIndex ggpArmCounts)) =
      {⟨0, ggpSepOptIdx 0⟩, ⟨1, ggpSepOptIdx 1⟩} := by
  unfold ggpSepSubArms; decide

/-- The two optimal arms in `ggpSepEnv` lie in distinct bandits and are unequal. -/
theorem ggpSepOptPair_ne :
    (⟨0, ggpSepOptIdx 0⟩ : ArmIndex ggpArmCounts) ≠ ⟨1, ggpSepOptIdx 1⟩ := by
  decide

/-- Best mean reward of `ggpSepEnv` equals `29 / 32` in both games. -/
theorem ggpSepEnv_bestMean (m : Fin 2) : ggpSepEnv.bestMean m = 29 / 32 := by
  refine le_antisymm ((ggpSepEnv.bestMean_le_iff m).mpr fun k ↦ ?_) ?_
  · by_cases hk : k = ggpSepOptIdx m
    · subst hk; rw [ggpSepEnv_mean, ggpSepMean_opt]
    · rw [ggpSepEnv_mean, ggpSepMean_sub hk]; norm_num
  · have h := ggpSepEnv.mean_le_bestMean m (ggpSepOptIdx m)
    rwa [ggpSepEnv_mean, ggpSepMean_opt] at h

/-- Game `0` has unique optimal agent `{0}` in `ggpSepEnv`. -/
theorem ggpSepEnv_optimalArms_zero : ggpSepEnv.optimalArms 0 = {0} := by
  ext k; rw [ggpSepEnv.mem_optimalArms_iff, ggpSepEnv_bestMean, Finset.mem_singleton]
  by_cases hk : k = ggpSepOptIdx 0
  · subst hk; rw [ggpSepEnv_mean, ggpSepMean_opt, ggpSepOptIdx_zero]; simp
  · rw [ggpSepEnv_mean, ggpSepMean_sub hk, ← ggpSepOptIdx_zero]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hk⟩

/-- Game `1` has unique optimal agent `{1}` in `ggpSepEnv`. -/
theorem ggpSepEnv_optimalArms_one : ggpSepEnv.optimalArms 1 = {1} := by
  ext k; rw [ggpSepEnv.mem_optimalArms_iff, ggpSepEnv_bestMean, Finset.mem_singleton]
  by_cases hk : k = ggpSepOptIdx 1
  · subst hk; rw [ggpSepEnv_mean, ggpSepMean_opt, ggpSepOptIdx_one]; simp
  · rw [ggpSepEnv_mean, ggpSepMean_sub hk, ← ggpSepOptIdx_one]
    exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hk⟩

end Papers.arxiv_2507_00451
