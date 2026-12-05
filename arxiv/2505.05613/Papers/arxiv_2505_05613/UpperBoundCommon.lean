module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Azize, Yulian Wu, Junya Honda,
   Francesco Orabona, Shinji Ito, Debabrota Basu, "Optimal Regret of Bernoulli Bandits under
   Global Differential Privacy", arXiv:2505.05613 (v1), https://arxiv.org/abs/2505.05613v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05613.Algorithms

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Shared Probabilistic Stream Coupling and Series Bounds for Regret Upper Bounds

Constructs the horizon-independent infinite Bernoulli–Laplace product space for $K$-armed bandits,
couples finite-horizon reward-stack and Laplace-noise expectations to the infinite stream measure,
and establishes the pre-convergence exponential moment series bound, post-convergence epoch
threshold and tail series bound, and asymptotic $o(\log T)$ extraction lemmas used in the regret
upper bounds of DP-IMED and DP-KLUCB (`arXiv:2505.05613v1`).

## Main declarations
- `Papers.arxiv_2505_05613.BanditStreamIdx`, `Papers.arxiv_2505_05613.BanditStreamCoord`,
  `Papers.arxiv_2505_05613.BanditStreamSpace`,
  `Papers.arxiv_2505_05613.banditStreamMeasure`,
  `Papers.arxiv_2505_05613.streamReward`, `Papers.arxiv_2505_05613.streamNoise`,
  `Papers.arxiv_2505_05613.streamEpochMean`,
  `Papers.arxiv_2505_05613.sum_bernoulliPMF_mul_integral_laplacePi_eq_integral_banditStream`,
  `Papers.arxiv_2505_05613.sum_bernoulliPMF_mul_measureReal_laplacePi_eq_measureReal_banditStream`
  (finite-horizon reward-stack / Laplace-noise bridges).
- `Papers.arxiv_2505_05613.exists_batch_epoch_sum_le`,
  `Papers.arxiv_2505_05613.preConvergenceStreamTerm`,
  `Papers.arxiv_2505_05613.preConvergenceStreamSum`,
  `Papers.arxiv_2505_05613.exists_preConvergence_stream_bound`,
  `Papers.arxiv_2505_05613.epochThreshold`,
  `Papers.arxiv_2505_05613.le_geomCumPulls_epochThreshold`,
  `Papers.arxiv_2505_05613.geomCumPulls_epochThreshold_sub_le`,
  `Papers.arxiv_2505_05613.exists_postConvergence_stream_bound`,
  `Papers.arxiv_2505_05613.eventually_div_log_le_of_parametric_bound`,
  `Papers.arxiv_2505_05613.limsup_ofReal_div_log_le_of_parametric_bound`,
  `Papers.arxiv_2505_05613.tendsto_max_sub_div_log_zero_of_parametric_bound`.

## Source correspondence
- `appendix/ub_proof.tex`, lines 322–488: `exists_batch_epoch_sum_le`,
  `preConvergenceStreamTerm`, `preConvergenceStreamSum`, `exists_preConvergence_stream_bound`.
- `appendix/ub_proof.tex`, lines 544–641: `epochThreshold`, `le_geomCumPulls_epochThreshold`,
  `geomCumPulls_epochThreshold_sub_le`, `exists_postConvergence_stream_bound`.
- `sections/upper_bound.tex`, lines 203–210:
  `eventually_div_log_le_of_parametric_bound`,
  `limsup_ofReal_div_log_le_of_parametric_bound`,
  `tendsto_max_sub_div_log_zero_of_parametric_bound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05613

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Horizon-Independent Bernoulli–Laplace Stream Space and Stack Projection -/

section StreamSpace

/-- Coordinate index type `(Fin K × ℕ) ⊕ (Fin K × ℕ)` for infinite Bernoulli reward streams (`inl`)
and infinite Laplace noise streams (`inr`) across $K$ arms. -/
abbrev BanditStreamIdx (K : ℕ) : Type := (Fin K × ℕ) ⊕ (Fin K × ℕ)

/-- Coordinate fiber type (`Bool` for Bernoulli rewards, `ℝ` for Laplace noises). -/
def BanditStreamCoord (K : ℕ) : BanditStreamIdx K → Type
  | Sum.inl _ => Bool
  | Sum.inr _ => ℝ

instance instMeasurableSpaceBanditStreamCoord (K : ℕ) (idx : BanditStreamIdx K) :
    MeasurableSpace (BanditStreamCoord K idx) :=
  match idx with
  | Sum.inl _ => inferInstanceAs (MeasurableSpace Bool)
  | Sum.inr _ => inferInstanceAs (MeasurableSpace ℝ)

/-- Sample space of infinite arm-wise Bernoulli reward streams and Laplace noise streams. -/
abbrev BanditStreamSpace (K : ℕ) : Type := ∀ idx : BanditStreamIdx K, BanditStreamCoord K idx

/-- Coordinate probability measure on `BanditStreamCoord K idx` for bandit `ν` and scale `1 / ε`. -/
noncomputable def banditStreamCoordMeasure {K : ℕ} (ν : BernoulliBandit K) (ε : ℝ) :
    (idx : BanditStreamIdx K) → Measure (BanditStreamCoord K idx)
  | Sum.inl p => bernoulliMeasure true false ⟨ν.μ p.1, ν.μ_mem_Icc p.1⟩
  | Sum.inr _ => TauCeti.Probability.laplaceMeasure 0 (1 / ε)

/-- Each coordinate measure of `banditStreamCoordMeasure ν ε` is a probability measure for
`0 < ε`. -/
theorem isProbabilityMeasure_banditStreamCoordMeasure {K : ℕ} (ν : BernoulliBandit K)
    {ε : ℝ} (hε : 0 < ε) (idx : BanditStreamIdx K) :
    IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
  match idx with
  | Sum.inl p =>
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false ⟨ν.μ p.1, ν.μ_mem_Icc p.1⟩))
  | Sum.inr _ => TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr hε) 0

/-- Infinite product probability measure on `BanditStreamSpace K` for bandit `ν` and privacy
parameter `ε > 0`. -/
noncomputable def banditStreamMeasure {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε) :
    Measure (BanditStreamSpace K) :=
  have _ : ∀ idx : BanditStreamIdx K, IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
    isProbabilityMeasure_banditStreamCoordMeasure ν hε
  Measure.infinitePi (banditStreamCoordMeasure ν ε)

instance instIsProbabilityMeasureBanditStream {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ}
    (hε : 0 < ε) : IsProbabilityMeasure (banditStreamMeasure ν hε) := by
  have _ : ∀ idx : BanditStreamIdx K, IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
    isProbabilityMeasure_banditStreamCoordMeasure ν hε
  dsimp only [banditStreamMeasure]; infer_instance

/-- Real-valued $n$-th Bernoulli reward of arm `k` on `BanditStreamSpace K`. -/
def streamReward {K : ℕ} (k : Fin K) (n : ℕ) (ω : BanditStreamSpace K) : ℝ :=
  boolToReal (ω (Sum.inl (k, n)))

/-- $l$-th Laplace noise sample of arm `k` on `BanditStreamSpace K`. -/
def streamNoise {K : ℕ} (k : Fin K) (l : ℕ) (ω : BanditStreamSpace K) : ℝ :=
  ω (Sum.inr (k, l))

private def coordToReal {K : ℕ} : (idx : BanditStreamIdx K) → BanditStreamCoord K idx → ℝ
  | Sum.inl _, b => boolToReal b
  | Sum.inr _, y => y

private lemma measurable_coordToReal {K : ℕ} (idx : BanditStreamIdx K) :
    Measurable (coordToReal (K := K) idx) := by
  have hbool : Measurable (boolToReal : Bool → ℝ) := Measurable.of_discrete
  rcases idx with p | p
  · exact hbool
  · exact measurable_id

/-- Mutual independence of the infinite Bernoulli reward stream `streamReward k` and Laplace noise
stream `streamNoise k` for any fixed arm `k` under `banditStreamMeasure ν hε`. -/
theorem iIndepFun_streamReward_streamNoise {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε)
    (k : Fin K) :
    iIndepFun (Sum.elim (streamReward k) (streamNoise k)) (banditStreamMeasure ν hε) := by
  have _ : ∀ idx : BanditStreamIdx K, IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
    isProbabilityMeasure_banditStreamCoordMeasure ν hε
  have hall : iIndepFun (fun (idx : BanditStreamIdx K) (ω : BanditStreamSpace K) ↦
      coordToReal idx (ω idx)) (banditStreamMeasure ν hε) :=
    iIndepFun_infinitePi (P := banditStreamCoordMeasure ν ε) measurable_coordToReal
  have hinj1 : Function.Injective (fun n : ℕ ↦ (k, n)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hinj2 : Function.Injective (fun l : ℕ ↦ (k, l)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hpre := hall.precomp (hinj1.sumMap hinj2)
  have heq : (fun m : ℕ ⊕ ℕ ↦ fun ω : BanditStreamSpace K ↦
      coordToReal (Sum.map (fun n ↦ (k, n)) (fun l ↦ (k, l)) m)
        (ω (Sum.map (fun n ↦ (k, n)) (fun l ↦ (k, l)) m))) =
      Sum.elim (streamReward k) (streamNoise k) := by
    ext (n | l) ω <;> rfl
  rwa [heq] at hpre

/-- Marginal Bernoulli law `Ber(1, 0, ⟨ν.μ k, _⟩)` of `streamReward k n`. -/
theorem hasLaw_streamReward {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε)
    (k : Fin K) (n : ℕ) :
    HasLaw (streamReward k n) Ber((1 : ℝ), 0, ⟨ν.μ k, ν.μ_mem_Icc k⟩)
      (banditStreamMeasure ν hε) := by
  have _ : ∀ idx : BanditStreamIdx K, IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
    isProbabilityMeasure_banditStreamCoordMeasure ν hε
  have heval : HasLaw (fun ω : BanditStreamSpace K ↦ ω (Sum.inl (k, n)))
      (bernoulliMeasure true false ⟨ν.μ k, ν.μ_mem_Icc k⟩) (banditStreamMeasure ν hε) :=
    { aemeasurable := (measurable_pi_apply (Sum.inl (k, n))).aemeasurable
      map_eq := Measure.infinitePi_map_eval (μ := banditStreamCoordMeasure ν ε) (Sum.inl (k, n)) }
  have hcast : HasLaw boolToReal Ber((1 : ℝ), 0, ⟨ν.μ k, ν.μ_mem_Icc k⟩)
      (bernoulliMeasure true false ⟨ν.μ k, ν.μ_mem_Icc k⟩) :=
    { aemeasurable := Measurable.of_discrete.aemeasurable
      map_eq := by simp [map_bernoulliMeasure] }
  exact hcast.comp heval

/-- Marginal Laplace law `laplaceMeasure 0 (1 / ε)` of `streamNoise k l`. -/
theorem hasLaw_streamNoise {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε)
    (k : Fin K) (l : ℕ) :
    HasLaw (streamNoise k l) (TauCeti.Probability.laplaceMeasure 0 (1 / ε))
      (banditStreamMeasure ν hε) := by
  have _ : ∀ idx : BanditStreamIdx K, IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
    isProbabilityMeasure_banditStreamCoordMeasure ν hε
  exact { aemeasurable := (measurable_pi_apply (Sum.inr (k, l))).aemeasurable
          map_eq := Measure.infinitePi_map_eval (μ := banditStreamCoordMeasure ν ε)
            (Sum.inr (k, l)) }

/-- Horizon-independent empirical private mean of arm `j` after `m` post-initial batches on
`BanditStreamSpace K`. -/
noncomputable def streamEpochMean {K : ℕ} (B : ℕ → ℕ) (j : Fin K) (m : ℕ)
    (ω : BanditStreamSpace K) : ℝ :=
  ((∑ n ∈ Finset.range (cumBatch B m), streamReward j n ω) +
    ∑ l ∈ Finset.range (m + 1), streamNoise j l ω) / (cumBatch B m : ℝ)

/-- Borel measurability of `streamEpochMean B j m` on `BanditStreamSpace K`. -/
theorem measurable_streamEpochMean {K : ℕ} (B : ℕ → ℕ) (j : Fin K) (m : ℕ) :
    Measurable (streamEpochMean (K := K) B j m) := by
  have hbool : Measurable (boolToReal : Bool → ℝ) := Measurable.of_discrete
  have hr : ∀ n : ℕ, Measurable (streamReward (K := K) j n) :=
    fun n ↦ hbool.comp (measurable_pi_apply (Sum.inl (j, n)))
  have hn : ∀ l : ℕ, Measurable (streamNoise (K := K) j l) :=
    fun l ↦ measurable_pi_apply (Sum.inr (j, l))
  exact ((Finset.measurable_sum _ fun n _ ↦ hr n).add
    (Finset.measurable_sum _ fun l _ ↦ hn l)).div_const _

/-- Finite-horizon reward stack projection from `BanditStreamSpace K`. -/
def projStack {K : ℕ} (T : ℕ) (ω : BanditStreamSpace K) : Fin K → Fin T → Bool :=
  fun i n ↦ ω (Sum.inl (i, n.1))

/-- Finite-horizon Laplace noise table projection from `BanditStreamSpace K`. -/
def projNoise {K : ℕ} (T : ℕ) (ω : BanditStreamSpace K) : Fin K × Fin T → ℝ :=
  fun p ↦ ω (Sum.inr (p.1, p.2.1))

/-- Borel measurability of `projStack T`. -/
theorem measurable_projStack {K : ℕ} (T : ℕ) : Measurable (projStack (K := K) T) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (Sum.inl (i, n.1))

/-- Borel measurability of `projNoise T`. -/
theorem measurable_projNoise {K : ℕ} (T : ℕ) : Measurable (projNoise (K := K) T) :=
  measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Sum.inr (p.1, p.2.1))

/-- Equality `stackEpochMean B (projStack T ω) (projNoise T ω) j m = streamEpochMean B j m ω`
whenever `cumBatch B m ≤ T`. -/
theorem stackEpochMean_projStack_eq_streamEpochMean {K T : ℕ} {B : ℕ → ℕ} (hB : ∀ k, 0 < B k)
    (ω : BanditStreamSpace K) (j : Fin K) {m : ℕ} (hm : cumBatch B m ≤ T) :
    stackEpochMean B (projStack T ω) (projNoise T ω) j m = streamEpochMean B j m ω := by
  rw [stackEpochMean_eq_fin_sum hB (projStack T ω) (projNoise T ω) j hm, streamEpochMean]
  congr 1; congr 1
  · exact Fin.sum_univ_eq_sum_range (fun n ↦ streamReward j n ω) (cumBatch B m)
  · exact Fin.sum_univ_eq_sum_range (fun l ↦ streamNoise j l ω) (m + 1)

private abbrev FinStreamIdx (K T : ℕ) : Type := (Fin K × Fin T) ⊕ (Fin K × Fin T)

private def finStreamCoord (K T : ℕ) : FinStreamIdx K T → Type
  | Sum.inl _ => Bool
  | Sum.inr _ => ℝ

private instance instMeasurableSpaceFinStreamCoord (K T : ℕ) (idx : FinStreamIdx K T) :
    MeasurableSpace (finStreamCoord K T idx) :=
  match idx with
  | Sum.inl _ => inferInstanceAs (MeasurableSpace Bool)
  | Sum.inr _ => inferInstanceAs (MeasurableSpace ℝ)

private def finToInfIdx {K T : ℕ} : FinStreamIdx K T → BanditStreamIdx K
  | Sum.inl p => Sum.inl (p.1, p.2.1)
  | Sum.inr p => Sum.inr (p.1, p.2.1)

private lemma injective_finToInfIdx {K T : ℕ} :
    Function.Injective (finToInfIdx (K := K) (T := T)) := by
  rintro (⟨i₁, n₁⟩ | ⟨i₁, l₁⟩) (⟨i₂, n₂⟩ | ⟨i₂, l₂⟩) h <;> simp only [finToInfIdx, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl (Prod.ext h.1 (Fin.ext h.2))
  · exact congrArg Sum.inr (Prod.ext h.1 (Fin.ext h.2))

private noncomputable def finStreamCoordMeasure {K T : ℕ} (ν : BernoulliBandit K) (ε : ℝ) :
    (idx : FinStreamIdx K T) → Measure (finStreamCoord K T idx)
  | Sum.inl p => bernoulliMeasure true false ⟨ν.μ p.1, ν.μ_mem_Icc p.1⟩
  | Sum.inr _ => TauCeti.Probability.laplaceMeasure 0 (1 / ε)

private lemma isProbabilityMeasure_finStreamCoordMeasure {K T : ℕ} (ν : BernoulliBandit K)
    {ε : ℝ} (hε : 0 < ε) (idx : FinStreamIdx K T) :
    IsProbabilityMeasure (finStreamCoordMeasure (T := T) ν ε idx) :=
  match idx with
  | Sum.inl p =>
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false ⟨ν.μ p.1, ν.μ_mem_Icc p.1⟩))
  | Sum.inr _ => TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr hε) 0

private def restrictToFinStream {K T : ℕ} (ω : BanditStreamSpace K) :
    ∀ idx : FinStreamIdx K T, finStreamCoord K T idx
  | Sum.inl p => ω (Sum.inl (p.1, p.2.1))
  | Sum.inr p => ω (Sum.inr (p.1, p.2.1))

private lemma measurable_restrictToFinStream {K T : ℕ} :
    Measurable (restrictToFinStream (K := K) (T := T)) :=
  measurable_pi_iff.mpr fun idx ↦ match idx with
    | Sum.inl p => measurable_pi_apply (Sum.inl (p.1, p.2.1))
    | Sum.inr p => measurable_pi_apply (Sum.inr (p.1, p.2.1))

private def liftFinCylinder {K T : ℕ}
    (s : (i : FinStreamIdx K T) → Set (finStreamCoord K T i)) :
    (j : BanditStreamIdx K) → Set (BanditStreamCoord K j)
  | Sum.inl (k, n) => if hn : n < T then s (Sum.inl (k, ⟨n, hn⟩)) else Set.univ
  | Sum.inr (k, l) => if hl : l < T then s (Sum.inr (k, ⟨l, hl⟩)) else Set.univ

private lemma map_banditStreamMeasure_restrict {K T : ℕ} (ν : BernoulliBandit K) {ε : ℝ}
    (hε : 0 < ε) :
    (banditStreamMeasure ν hε).map (restrictToFinStream (K := K) (T := T)) =
      Measure.pi (finStreamCoordMeasure (T := T) ν ε) := by
  classical
  have _ : ∀ idx : BanditStreamIdx K, IsProbabilityMeasure (banditStreamCoordMeasure ν ε idx) :=
    isProbabilityMeasure_banditStreamCoordMeasure ν hε
  have _ : ∀ idx : FinStreamIdx K T,
      IsProbabilityMeasure (finStreamCoordMeasure (T := T) ν ε idx) :=
    isProbabilityMeasure_finStreamCoordMeasure ν hε
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_restrictToFinStream (MeasurableSet.univ_pi hs)]
  let S : Finset (BanditStreamIdx K) := Finset.univ.image (finToInfIdx (K := K) (T := T))
  have ht_meas : ∀ j ∈ S, MeasurableSet (liftFinCylinder s j) := fun j _ ↦ by
    rcases j with ⟨k, n⟩ | ⟨k, l⟩
    · by_cases hn : n < T
      · simp only [liftFinCylinder, hn, ↓reduceDIte]
        exact hs (Sum.inl (k, ⟨n, hn⟩))
      · simp only [liftFinCylinder, hn, ↓reduceDIte]
        exact MeasurableSet.univ
    · by_cases hl : l < T
      · simp only [liftFinCylinder, hl, ↓reduceDIte]
        exact hs (Sum.inr (k, ⟨l, hl⟩))
      · simp only [liftFinCylinder, hl, ↓reduceDIte]
        exact MeasurableSet.univ
  have hpre : restrictToFinStream ⁻¹' (Set.univ.pi s) =
      (S : Set (BanditStreamIdx K)).pi (liftFinCylinder s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, S]
    refine ⟨fun hω j hj ↦ ?_, fun hω idx ↦ ?_⟩
    · obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hj
      rcases idx with ⟨k, n⟩ | ⟨k, l⟩
      · simp only [finToInfIdx, liftFinCylinder, n.2, ↓reduceDIte]
        exact hω (Sum.inl (k, n))
      · simp only [finToInfIdx, liftFinCylinder, l.2, ↓reduceDIte]
        exact hω (Sum.inr (k, l))
    · have hmem := hω (finToInfIdx idx) (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
      rcases idx with ⟨k, n⟩ | ⟨k, l⟩
      · simp only [finToInfIdx, liftFinCylinder, n.2, ↓reduceDIte] at hmem
        exact hmem
      · simp only [finToInfIdx, liftFinCylinder, l.2, ↓reduceDIte] at hmem
        exact hmem
  rw [hpre]
  dsimp only [banditStreamMeasure]
  rw [Measure.infinitePi_pi _ ht_meas, Finset.prod_image (fun _ _ _ _ h ↦ injective_finToInfIdx h)]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rcases idx with ⟨k, n⟩ | ⟨k, l⟩
  · simp only [finToInfIdx, liftFinCylinder, n.2, ↓reduceDIte]; rfl
  · simp only [finToInfIdx, liftFinCylinder, l.2, ↓reduceDIte]; rfl

private lemma bernoulliMeasure_singleton_real (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = bernoulliPMF (p : ℝ) b := by
  cases b
  · rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by decide) rfl]
    simp [bernoulliPMF_false]
  · rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by decide)]
    simp [bernoulliPMF_true]

/-- Exact finite-horizon expectation bridge: summing over Bernoulli reward stacks `st` and
integrating against `laplacePiMeasure 0 (1 / ε)` equals integration against `banditStreamMeasure`
composed with `(projStack T, projNoise T)`. -/
theorem sum_bernoulliPMF_mul_integral_laplacePi_eq_integral_banditStream {K : ℕ}
    (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (g : (Fin K → Fin T → Bool) → (Fin K × Fin T → ℝ) → ℝ)
    (hg : Measurable (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2))
    (hint : Integrable (fun ω : BanditStreamSpace K ↦ g (projStack T ω) (projNoise T ω))
      (banditStreamMeasure ν hε)) :
    (∑ st : Fin K → Fin T → Bool,
      (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
        ∫ ξ, g st ξ ∂(laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε))) =
      ∫ ω, g (projStack T ω) (projNoise T ω) ∂(banditStreamMeasure ν hε) := by
  classical
  have _ : ∀ idx : FinStreamIdx K T,
      IsProbabilityMeasure (finStreamCoordMeasure (T := T) ν ε idx) :=
    isProbabilityMeasure_finStreamCoordMeasure ν hε
  have _ : ∀ p : Fin K × Fin T,
      IsProbabilityMeasure (bernoulliMeasure true false ⟨ν.μ p.1, ν.μ_mem_Icc p.1⟩) :=
    fun _ ↦ inferInstance
  have _ : ∀ _ : Fin K × Fin T,
      IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ε)) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (one_div_pos.mpr hε) 0
  let P_flat : Measure (Fin K × Fin T → Bool) :=
    Measure.pi (fun p : Fin K × Fin T ↦ bernoulliMeasure true false ⟨ν.μ p.1, ν.μ_mem_Icc p.1⟩)
  let P_lap : Measure (Fin K × Fin T → ℝ) :=
    Measure.pi (fun _ : Fin K × Fin T ↦ TauCeti.Probability.laplaceMeasure 0 (1 / ε))
  have hP_lap : P_lap = laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε) :=
    (laplacePiMeasure_def (0 : Fin K × Fin T → ℝ) (1 / ε)).symm
  let eSum : (∀ idx : FinStreamIdx K T, finStreamCoord K T idx) ≃ᵐ
      (Fin K × Fin T → Bool) × (Fin K × Fin T → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (finStreamCoord K T)
  let eCurry : (Fin K × Fin T → Bool) ≃ᵐ (Fin K → Fin T → Bool) :=
    { toEquiv := Equiv.curry (Fin K) (Fin T) Bool
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun n ↦
        measurable_pi_apply (i, n)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  let eProd : (∀ idx : FinStreamIdx K T, finStreamCoord K T idx) ≃ᵐ
      (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) :=
    eSum.trans (eCurry.prodCongr (MeasurableEquiv.refl (Fin K × Fin T → ℝ)))
  have hmp_sum : MeasurePreserving eSum (Measure.pi (finStreamCoordMeasure (T := T) ν ε))
      (P_flat.prod P_lap) :=
    measurePreserving_sumPiEquivProdPi (finStreamCoordMeasure (T := T) ν ε)
  let φ : BanditStreamSpace K → (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) :=
    fun ω ↦ (projStack T ω, projNoise T ω)
  have hφ_meas : Measurable φ := (measurable_projStack T).prodMk (measurable_projNoise T)
  have hproj_eq : φ = eProd ∘ restrictToFinStream := by ext ω <;> rfl
  have hcoe_prod :
      (⇑(eCurry.prodCongr (MeasurableEquiv.refl (Fin K × Fin T → ℝ)))) =
        Prod.map (⇑eCurry) id := by
    ext ⟨x, y⟩ <;> rfl
  have hmap : (banditStreamMeasure ν hε).map φ = (P_flat.map eCurry).prod P_lap := by
    rw [hproj_eq, ← Measure.map_map eProd.measurable measurable_restrictToFinStream,
      map_banditStreamMeasure_restrict ν hε]
    dsimp only [eProd]
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map
      (eCurry.prodCongr (MeasurableEquiv.refl (Fin K × Fin T → ℝ))).measurable eSum.measurable,
      hmp_sum.map_eq, hcoe_prod]
    conv_rhs => rw [← Measure.map_id (μ := P_lap)]
    exact (Measure.map_prod_map P_flat P_lap eCurry.measurable measurable_id).symm
  have hint_prod : Integrable (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2)
      ((P_flat.map eCurry).prod P_lap) := by
    rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hφ_meas.aemeasurable).mpr hint
  have hint_eq : ∫ ω, g (projStack T ω) (projNoise T ω) ∂(banditStreamMeasure ν hε) =
      ∫ q, g q.1 q.2 ∂((P_flat.map eCurry).prod P_lap) := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hg.aestronglyMeasurable]
  rw [hint_eq, integral_prod _ hint_prod]
  dsimp only
  let F : (Fin K → Fin T → Bool) → ℝ := fun st ↦ ∫ ξ, g st ξ ∂P_lap
  have _ : IsFiniteMeasure (P_flat.map eCurry) :=
    ⟨by rw [Measure.map_apply eCurry.measurable MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top P_flat Set.univ⟩
  have hF_pt : (fun st ↦ ∫ ξ, g st ξ ∂P_lap) = fun st ↦
      ∑ st₀ : Fin K → Fin T → Bool,
        ({st₀} : Set (Fin K → Fin T → Bool)).indicator (fun _ ↦ F st₀) st := by
    ext st
    have hsum : (∑ st₀ : Fin K → Fin T → Bool,
        ({st₀} : Set (Fin K → Fin T → Bool)).indicator (fun _ ↦ F st₀) st) =
        ∑ st₀ : Fin K → Fin T → Bool, if st = st₀ then F st₀ else 0 :=
      Finset.sum_congr rfl fun st₀ _ ↦ by by_cases h : st = st₀ <;> simp [h]
    rw [hsum, Finset.sum_ite_eq]
    simp [F]
  rw [hF_pt, integral_finsetSum Finset.univ fun st₀ _ ↦
    (integrable_const (F st₀)).indicator (measurableSet_singleton st₀)]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  dsimp only [F]
  rw [integral_indicator_const _ (measurableSet_singleton st), smul_eq_mul, hP_lap]
  congr 1
  have hpre_sing : eCurry ⁻¹' {st} = {eCurry.symm st} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, eCurry.symm_apply_apply], fun h ↦ by rw [h, eCurry.apply_symm_apply]⟩
  have hpi_sing : ({eCurry.symm st} : Set (Fin K × Fin T → Bool)) =
      Set.univ.pi (fun p : Fin K × Fin T ↦ {st p.1 p.2}) := by
    ext f
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff]
    rfl
  rw [measureReal_def, Measure.map_apply eCurry.measurable (measurableSet_singleton st),
    hpre_sing, hpi_sing, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun n _ ↦ ?_
  rw [← measureReal_def, bernoulliMeasure_singleton_real]

/-- Exact finite-horizon probability bridge: summing over Bernoulli reward stacks `st` weighted by
the `laplacePiMeasure 0 (1 / ε)` probability of `{ξ | E st ξ}` equals the `banditStreamMeasure`
probability of `{ω | E (projStack T ω) (projNoise T ω)}`. -/
theorem sum_bernoulliPMF_mul_measureReal_laplacePi_eq_measureReal_banditStream {K : ℕ}
    (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (E : (Fin K → Fin T → Bool) → (Fin K × Fin T → ℝ) → Prop)
    (hE : MeasurableSet {q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) | E q.1 q.2}) :
    (∑ st : Fin K → Fin T → Bool,
      (∏ i : Fin K, ∏ n : Fin T, bernoulliPMF (ν.μ i) (st i n)) *
        (laplacePiMeasure (0 : Fin K × Fin T → ℝ) (1 / ε)).real {ξ | E st ξ}) =
      (banditStreamMeasure ν hε).real {ω | E (projStack T ω) (projNoise T ω)} := by
  let S : Set ((Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ)) := {q | E q.1 q.2}
  let g : (Fin K → Fin T → Bool) → (Fin K × Fin T → ℝ) → ℝ :=
    fun st ξ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (st, ξ)
  have hg : Measurable (fun q : (Fin K → Fin T → Bool) × (Fin K × Fin T → ℝ) ↦ g q.1 q.2) :=
    measurable_const.indicator hE
  have hpre_meas : MeasurableSet {ω : BanditStreamSpace K | E (projStack T ω) (projNoise T ω)} :=
    hE.preimage ((measurable_projStack T).prodMk (measurable_projNoise T))
  have hint : Integrable (fun ω : BanditStreamSpace K ↦ g (projStack T ω) (projNoise T ω))
      (banditStreamMeasure ν hε) :=
    (integrable_const (1 : ℝ)).indicator hpre_meas
  have hbridge := sum_bernoulliPMF_mul_integral_laplacePi_eq_integral_banditStream ν hε T g hg hint
  have hRHS : ∫ ω, g (projStack T ω) (projNoise T ω) ∂(banditStreamMeasure ν hε) =
      (banditStreamMeasure ν hε).real {ω | E (projStack T ω) (projNoise T ω)} := by
    have hpt : (fun ω ↦ g (projStack T ω) (projNoise T ω)) =
        ({ω : BanditStreamSpace K | E (projStack T ω) (projNoise T ω)}).indicator (fun _ ↦ 1) := by
      ext ω; by_cases h : E (projStack T ω) (projNoise T ω) <;> simp [g, S, h]
    rw [hpt, integral_indicator_const (1 : ℝ) hpre_meas, smul_eq_mul, mul_one]
  rw [hRHS] at hbridge
  rw [← hbridge]
  refine Finset.sum_congr rfl fun st _ ↦ ?_
  congr 1
  have hslice_meas : MeasurableSet {ξ : Fin K × Fin T → ℝ | E st ξ} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  have hpt : (fun ξ ↦ g st ξ) = ({ξ : Fin K × Fin T → ℝ | E st ξ}).indicator (fun _ ↦ 1) := by
    ext ξ; by_cases h : E st ξ <;> simp [g, S, h]
  rw [hpt, integral_indicator_const (1 : ℝ) hslice_meas, smul_eq_mul, mul_one]

private lemma exists_streamEpochMean_tail {K : ℕ} (ν : BernoulliBandit K) {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) {B : ℕ → ℕ} (hB_pos : ∀ m, 0 < B m)
    (hB_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (cumBatch B m : ℝ)) atTop (𝓝 0))
    (k : Fin K) :
    ∃ A > 0, ∀ m : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (x ≤ ν.μ k →
        (banditStreamMeasure ν hε).real {ω | unitClip (streamEpochMean B k m ω) ≤ x} ≤
          A * Real.exp (-(cumBatch B m : ℝ) * (privateTransportDiv ε x (ν.μ k) - a))) ∧
      (ν.μ k ≤ x →
        (banditStreamMeasure ν hε).real {ω | x ≤ unitClip (streamEpochMean B k m ω)} ≤
          A * Real.exp (-(cumBatch B m : ℝ) * (privateTransportDiv ε x (ν.μ k) - a))) := by
  obtain ⟨A, hA_pos, hConc⟩ := exists_stream_privateMean_concentration hε ha
    (n := fun m ↦ cumBatch B m) (fun m ↦ cumBatch_pos hB_pos m) hB_ratio
    (iIndepFun_streamReward_streamNoise ν hε k) (hasLaw_streamReward ν hε k)
    (hasLaw_streamNoise ν hε k)
  refine ⟨A, hA_pos, fun m x hx ↦ ?_⟩
  obtain ⟨_, _, h1, h2⟩ := hConc m x hx
  exact ⟨h1, h2⟩

end StreamSpace

/-! ### 2. Unified Batch-Sum Bound and Pre-Convergence Stream Bound -/

section PreConvergence

/-- Unified geometric batch-sum bound: if `Q m` implies `cumBatch (geomBatchSize n₀ α) m ≤ S` for
all `m < T` (with `1 < α` and `0 ≤ S`), then `∑ m < T, Q m → B (m + 1)` is at most `α * S + 1`. -/
theorem exists_batch_epoch_sum_le (n₀ : ℕ) {α S : ℝ} (hα : 1 < α) (hS : 0 ≤ S) (T : ℕ)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ m ∈ Finset.range T, Q m → (cumBatch (geomBatchSize n₀ α) m : ℝ) ≤ S) :
    (∑ m ∈ (Finset.range T).filter Q, geomBatchSize n₀ α (m + 1) : ℝ) ≤ α * S + 1 := by
  let B := geomBatchSize n₀ α
  let F := (Finset.range T).filter Q
  rcases F.eq_empty_or_nonempty with hemp | hne
  · simp only [F] at hemp; rw [hemp, Finset.sum_empty]; positivity
  · set M := F.max' hne
    have hM_mem : M ∈ F := Finset.max'_mem F hne
    have hsub : F ⊆ Finset.range (M + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' F m hm))
    have hsum_le : ∑ m ∈ F, B (m + 1) ≤ ∑ m ∈ Finset.range (M + 1), B (m + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    rw [sum_range_batch_succ B (M + 1)] at hsum_le
    have hle_B0 : B 0 ≤ cumBatch B (M + 1) := le_cumBatch_zero B (M + 1)
    have hcast : (∑ m ∈ F, (B (m + 1) : ℝ)) ≤ (cumBatch B (M + 1) : ℝ) - (B 0 : ℝ) := by
      have h1 : ((∑ m ∈ F, B (m + 1) : ℕ) : ℝ) ≤ ((cumBatch B (M + 1) - B 0 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hsum_le
      rwa [Nat.cast_sum, Nat.cast_sub hle_B0] at h1
    have hB0 : B 0 = n₀ := geomBatchSize_zero n₀ hα.ne'
    have hcumM : cumBatch B M = geomCumPulls n₀ α M := cumBatch_geomBatchSize n₀ hα M
    have hcumM1 : cumBatch B (M + 1) = geomCumPulls n₀ α (M + 1) :=
      cumBatch_geomBatchSize n₀ hα (M + 1)
    have hsucc := geomCumPulls_succ_lt n₀ hα M
    have hQM : (cumBatch B M : ℝ) ≤ S :=
      hQ M (Finset.mem_filter.mp hM_mem).1 (Finset.mem_filter.mp hM_mem).2
    rw [hB0, hcumM1] at hcast
    rw [hcumM] at hQM
    have hα_pos : 0 < α := zero_lt_one.trans hα
    exact hcast.trans (by nlinarith)

private lemma binaryKLDiv_sub_ge_half_sq {z μStar δ : ℝ} (hμStar : μStar ∈ Set.Ioo 0 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < μStar) (hz : z ≤ μStar - δ) :
    δ ^ 2 / 2 ≤ binaryKLDiv z μStar - binaryKLDiv z (μStar - δ) := by
  let a := μStar - δ
  have ha_pos : 0 < a := sub_pos.mpr hδ_lt
  have hsub_Ioo : Set.Icc a μStar ⊆ Set.Ioo 0 1 := fun y hy ↦
    ⟨ha_pos.trans_le hy.1, hy.2.trans_lt hμStar.2⟩
  let g : ℝ → ℝ := fun y ↦ binaryKLDiv z y - (y - a) ^ 2 / 2
  have hg_cont : ContinuousOn g (Set.Icc a μStar) := by
    have hkl : ContinuousOn (fun y : ℝ ↦ binaryKLDiv z y) (Set.Icc a μStar) :=
      InformationTheory.continuousOn_binaryKLDiv_prod.comp
        (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨trivial, hsub_Ioo hy⟩
    exact hkl.sub (((continuous_id.sub continuous_const).pow 2).div_const 2).continuousOn
  have hg_deriv : ∀ y ∈ interior (Set.Icc a μStar),
      HasDerivWithinAt g ((y - z) / (y * (1 - y)) - (y - a)) (interior (Set.Icc a μStar)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hy_Ioo : y ∈ Set.Ioo 0 1 := hsub_Ioo ⟨hy.1.le, hy.2.le⟩
    have hd1 := hasDerivAt_binaryKLDiv_right z hy_Ioo
    have hd2 : HasDerivAt (fun w : ℝ ↦ (w - a) ^ 2 / 2) (y - a) y := by
      simpa using (((hasDerivAt_id y).sub (hasDerivAt_const y a)).pow 2).div_const 2
    exact (hd1.sub hd2).hasDerivWithinAt
  have hg_nonneg : ∀ y ∈ interior (Set.Icc a μStar), 0 ≤ (y - z) / (y * (1 - y)) - (y - a) := by
    intro y hy
    rw [interior_Icc] at hy
    have hy_Ioo : y ∈ Set.Ioo 0 1 := hsub_Ioo ⟨hy.1.le, hy.2.le⟩
    have hy1_pos : 0 < 1 - y := sub_pos.mpr hy_Ioo.2
    have hprod_pos : 0 < y * (1 - y) := mul_pos hy_Ioo.1 hy1_pos
    have hprod_le : y * (1 - y) ≤ 1 := by
      calc y * (1 - y) ≤ 1 * (1 - y) := mul_le_mul_of_nonneg_right hy_Ioo.2.le hy1_pos.le
        _ ≤ 1 := by linarith [hy_Ioo.1]
    have hnum : y - a ≤ y - z := by dsimp [a] at hz ⊢; linarith
    have hya_nonneg : 0 ≤ y - a := sub_nonneg.mpr hy.1.le
    rw [sub_nonneg, le_div_iff₀ hprod_pos]
    calc (y - a) * (y * (1 - y)) ≤ (y - a) * 1 := mul_le_mul_of_nonneg_left hprod_le hya_nonneg
      _ = y - a := mul_one _
      _ ≤ y - z := hnum
  have hmono :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a μStar) hg_cont hg_deriv hg_nonneg
  have hle := hmono ⟨le_rfl, sub_le_self μStar hδ_pos.le⟩ ⟨sub_le_self μStar hδ_pos.le, le_rfl⟩
    (sub_le_self μStar hδ_pos.le)
  dsimp only [g, a] at hle
  have hsub_eq : μStar - (μStar - δ) = δ := by ring
  rw [sub_self, hsub_eq] at hle
  linarith

/-- Strict transport-divergence separation on `[0, μStar - δ]`: for `0 < ε`, `μStar ∈ Set.Ioo 0 1`,
and `δ ∈ Set.Ioo 0 μStar`, there exists `η > 0` such that `privateTransportDiv ε u (μStar - δ) ≤
privateTransportDiv ε u μStar - η` for all `u ∈ [0, μStar - δ]`. -/
theorem exists_privateTransportDiv_sub_strict_gap {ε μStar δ : ℝ} (hε : 0 < ε)
    (hμStar : μStar ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ) (hδ_lt : δ < μStar) :
    ∃ η > 0, ∀ u ∈ Set.Icc (0 : ℝ) (μStar - δ),
      privateTransportDiv ε u (μStar - δ) ≤ privateTransportDiv ε u μStar - η := by
  have hδ_sub_Ioo : μStar - δ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hδ_lt, by linarith [hμStar.2]⟩
  have hδ_sub_Icc : μStar - δ ∈ Set.Icc 0 1 := ⟨hδ_sub_Ioo.1.le, hδ_sub_Ioo.2.le⟩
  have hμStar_Icc : μStar ∈ Set.Icc 0 1 := ⟨hμStar.1.le, hμStar.2.le⟩
  have hdiv_pos : 0 < privateTransportDiv ε (μStar - δ) μStar :=
    (privateTransportDiv_pos_iff hε hδ_sub_Icc hμStar_Icc).mpr (by linarith)
  refine ⟨min (δ ^ 2 / 2) (privateTransportDiv ε (μStar - δ) μStar),
    lt_min (by positivity) hdiv_pos, fun u hu ↦ ?_⟩
  have hu_Icc : u ∈ Set.Icc 0 1 := ⟨hu.1, hu.2.trans hδ_sub_Icc.2⟩
  obtain ⟨z, hz, hz_eq⟩ := exists_eq_privateTransportDiv hε.le hu_Icc hμStar
  have hu_le_μStar : u ≤ μStar := hu.2.trans (sub_le_self μStar hδ_pos.le)
  rw [min_eq_left hu_le_μStar, max_eq_right hu_le_μStar] at hz
  have hz01 : z ∈ Set.Icc 0 1 := ⟨hu.1.trans hz.1, hz.2.trans hμStar.2.le⟩
  rcases le_or_gt z (μStar - δ) with hz_le | hz_gt
  · have hz_mem : z ∈ Set.Icc (min u (μStar - δ)) (max u (μStar - δ)) := by
      rw [min_eq_left hu.2, max_eq_right hu.2]; exact ⟨hz.1, hz_le⟩
    have h_ub := privateTransportDiv_le_of_mem hε.le hz01 hδ_sub_Ioo hz_mem
    have h_kl := binaryKLDiv_sub_ge_half_sq hμStar hδ_pos hδ_lt hz_le
    have h_min : min (δ ^ 2 / 2) (privateTransportDiv ε (μStar - δ) μStar) ≤ δ ^ 2 / 2 :=
      min_le_left _ _
    linarith
  · have h_abs : |z - u| = |(μStar - δ) - u| + |z - (μStar - δ)| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hu.2),
        abs_of_nonneg (sub_nonneg.mpr hz_gt.le)]
      ring
    have h_part1 : privateTransportDiv ε u (μStar - δ) ≤ ε * |(μStar - δ) - u| :=
      privateTransportDiv_le_mul_abs_sub hε.le u hδ_sub_Icc
    have h_part2 : privateTransportDiv ε (μStar - δ) μStar ≤
        ε * |z - (μStar - δ)| + binaryKLDiv z μStar := by
      rw [privateTransportDiv_eq_sInf hε.le hδ_sub_Icc hμStar]
      have h_bdd : BddBelow ((fun w : ℝ ↦ ε * |w - (μStar - δ)| + binaryKLDiv w μStar) ''
          Set.Icc (min (μStar - δ) μStar) (max (μStar - δ) μStar)) := by
        refine ⟨0, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ add_nonneg (mul_nonneg hε.le (abs_nonneg _))
          (binaryKLDiv_nonneg ?_ hμStar)⟩
        rw [min_eq_left (sub_le_self μStar hδ_pos.le),
          max_eq_right (sub_le_self μStar hδ_pos.le)] at hw
        exact ⟨hδ_sub_Icc.1.trans hw.1, hw.2.trans hμStar_Icc.2⟩
      refine csInf_le h_bdd ⟨z, ?_, rfl⟩
      rw [min_eq_left (sub_le_self μStar hδ_pos.le),
        max_eq_right (sub_le_self μStar hδ_pos.le)]
      exact ⟨hz_gt.le, hz.2⟩
    have h_min : min (δ ^ 2 / 2) (privateTransportDiv ε (μStar - δ) μStar) ≤
        privateTransportDiv ε (μStar - δ) μStar := min_le_right _ _
    rw [hz_eq, h_abs, mul_add]
    linarith

/-- Single-epoch pre-convergence exponential-moment term on `BanditStreamSpace K`. -/
noncomputable def preConvergenceStreamTerm {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ) (j : Fin K)
    (m : ℕ) (ω : BanditStreamSpace K) : ℝ :=
  if streamEpochMean B j m ω < μStar - δ then
    (cumBatch B m : ℝ) *
      Real.exp ((cumBatch B m : ℝ) *
        privateTransportDiv ε (unitClip (streamEpochMean B j m ω)) (μStar - δ))
  else 0
theorem preConvergenceStreamTerm_def {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ) (j : Fin K)
    (m : ℕ) (ω : BanditStreamSpace K) :
    preConvergenceStreamTerm B ε μStar δ j m ω =
      if streamEpochMean B j m ω < μStar - δ then
        (cumBatch B m : ℝ) *
          Real.exp ((cumBatch B m : ℝ) *
            privateTransportDiv ε (unitClip (streamEpochMean B j m ω)) (μStar - δ))
      else 0 := rfl

/-- Pre-convergence exponential-moment sum over epochs `m < T` on `BanditStreamSpace K`. -/
noncomputable def preConvergenceStreamSum {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ) (j : Fin K)
    (T : ℕ) (ω : BanditStreamSpace K) : ℝ :=
  ∑ m ∈ Finset.range T, preConvergenceStreamTerm B ε μStar δ j m ω
theorem preConvergenceStreamSum_def {K : ℕ} (B : ℕ → ℕ) (ε μStar δ : ℝ) (j : Fin K)
    (T : ℕ) (ω : BanditStreamSpace K) :
    preConvergenceStreamSum B ε μStar δ j T ω =
      ∑ m ∈ Finset.range T, preConvergenceStreamTerm B ε μStar δ j m ω := rfl

private lemma measurable_expTransportTerm {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) {ε : ℝ} (hε : 0 ≤ ε) {μStar δ : ℝ}
    (hδ_sub : μStar - δ ∈ Set.Icc 0 1) (n : ℕ) :
    Measurable (fun ω : Ω ↦
      if X ω < μStar - δ then
        (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))
      else 0) := by
  have hm_div : Measurable (fun ω : Ω ↦ privateTransportDiv ε (unitClip (X ω)) (μStar - δ)) :=
    ((continuous_privateTransportDiv_first hε hδ_sub).comp continuous_unitClip).measurable.comp hX
  have hm_val : Measurable (fun ω : Ω ↦
      (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hm_div))
  exact hm_val.ite (measurableSet_lt hX measurable_const) measurable_const

private lemma integrable_expTransportTerm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ε : ℝ} (hε : 0 ≤ ε)
    {μStar δ : ℝ} (hδ_sub : μStar - δ ∈ Set.Icc 0 1) (n : ℕ) :
    Integrable (fun ω : Ω ↦
      if X ω < μStar - δ then
        (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))
      else 0) P := by
  refine Integrable.of_bound
    (measurable_expTransportTerm hX hε hδ_sub n).aestronglyMeasurable
    ((n : ℝ) * Real.exp ((n : ℝ) * ε))
    (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ (if X ω < μStar - δ then
      (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))
    else 0) := by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  rw [Real.norm_of_nonneg hnn]
  split_ifs
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hu := unitClip_mem_Icc (X ω)
    have habs : |(μStar - δ) - unitClip (X ω)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hδ_sub.1, hδ_sub.2, hu.1, hu.2]
    exact (privateTransportDiv_le_mul_abs_sub hε _ hδ_sub).trans
      ((mul_le_mul_of_nonneg_left habs hε).trans_eq (mul_one ε))
  · positivity

private lemma preConvergence_discretization_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {ε μStar δ η A : ℝ} (hε : 0 < ε) (hμStar : μStar ∈ Set.Ioo 0 1)
    (hδ_pos : 0 < δ) (hδ_lt : δ < μStar) (hA_nonneg : 0 ≤ A)
    {n : ℕ} (hn_pos : 0 < n)
    (hη_gap : ∀ u ∈ Set.Icc (0 : ℝ) (μStar - δ),
      privateTransportDiv ε u (μStar - δ) ≤ privateTransportDiv ε u μStar - η)
    (hConc : ∀ c ∈ Set.Icc (0 : ℝ) μStar,
      P.real {ω | unitClip (X ω) ≤ c} ≤
        A * Real.exp (-(n : ℝ) * (privateTransportDiv ε c μStar - η / 2))) :
    ∫ ω, (if X ω < μStar - δ then
        (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))
      else 0) ∂P ≤
      ((privateTransportDiv ε 0 μStar + 2) * A * Real.exp 1) *
        (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (η / 2)) := by
  classical
  have hδ_sub_Ioo : μStar - δ ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hδ_lt, by linarith [hμStar.2]⟩
  have hδ_sub_Icc : μStar - δ ∈ Set.Icc 0 1 := ⟨hδ_sub_Ioo.1.le, hδ_sub_Ioo.2.le⟩
  have hμStar_Icc : μStar ∈ Set.Icc 0 1 := ⟨hμStar.1.le, hμStar.2.le⟩
  let d₁ := privateTransportDiv ε 0 μStar
  have hd₁_pos : 0 < d₁ :=
    (privateTransportDiv_pos_iff hε ⟨le_rfl, zero_le_one⟩ hμStar_Icc).mpr hμStar.1.ne
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  let M : ℕ := Nat.ceil ((n : ℝ) * d₁) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let Δ : ℝ := d₁ / (M : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hd₁_pos hM_real_pos
  have hnΔ_le : (n : ℝ) * Δ ≤ 1 := by
    dsimp only [Δ]
    rw [mul_div_assoc', div_le_one hM_real_pos]
    have hceil : (n : ℝ) * d₁ ≤ (Nat.ceil ((n : ℝ) * d₁) : ℝ) := Nat.le_ceil _
    have hM_cast : (M : ℝ) = (Nat.ceil ((n : ℝ) * d₁) : ℝ) + 1 := by dsimp [M]; push_cast; rfl
    linarith
  have hc_ex : ∀ k : Fin M, ∃ c ∈ Set.Icc (0 : ℝ) μStar,
      privateTransportDiv ε c μStar = (k.1 : ℝ) * Δ := fun k ↦ by
    refine exists_privateTransportDiv_eq_of_mem_Icc hε.le hμStar_Icc ⟨by positivity, ?_⟩
    have hk_le : (k.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr k.2.le
    calc (k.1 : ℝ) * Δ ≤ (M : ℝ) * Δ := mul_le_mul_of_nonneg_right hk_le hΔ_pos.le
      _ = d₁ := mul_div_cancel₀ d₁ hM_real_pos.ne'
  let c : Fin M → ℝ := fun k ↦ (hc_ex k).choose
  have hc_mem : ∀ k : Fin M, c k ∈ Set.Icc (0 : ℝ) μStar := fun k ↦ (hc_ex k).choose_spec.1
  have hc_eq : ∀ k : Fin M, privateTransportDiv ε (c k) μStar = (k.1 : ℝ) * Δ :=
    fun k ↦ (hc_ex k).choose_spec.2
  let E : Fin M → Set Ω := fun k ↦ {ω | unitClip (X ω) ≤ c k}
  have hE_meas : ∀ k : Fin M, MeasurableSet (E k) := fun k ↦
    measurableSet_le (measurable_unitClip.comp hX) measurable_const
  let w : Fin M → ℝ := fun k ↦ (n : ℝ) * Real.exp ((n : ℝ) * ((k.1 : ℝ) * Δ + Δ - η))
  have hw_nonneg : ∀ k : Fin M, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have hpt_le : ∀ ω : Ω,
      (if X ω < μStar - δ then
        (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))
      else 0) ≤ ∑ k : Fin M, (E k).indicator (fun _ ↦ w k) ω := by
    intro ω
    split_ifs with hlt
    · let u := unitClip (X ω)
      have hu_lt : u < μStar - δ :=
        (unitClip_lt_iff ⟨hδ_sub_Ioo.1, hδ_sub_Ioo.2.le⟩).mpr hlt
      have hu_sub : u ∈ Set.Icc 0 (μStar - δ) := ⟨unitClip_nonneg _, hu_lt.le⟩
      have hu_μStar : u ∈ Set.Icc 0 μStar :=
        ⟨hu_sub.1, hu_sub.2.trans (sub_le_self μStar hδ_pos.le)⟩
      let D := privateTransportDiv ε u μStar
      have hD_nonneg : 0 ≤ D := privateTransportDiv_nonneg ε u μStar
      have hD_le_d₁ : D ≤ d₁ :=
        antitoneOn_privateTransportDiv_first hε.le hμStar_Icc
          ⟨le_rfl, hμStar.1.le⟩ hu_μStar hu_sub.1
      let k₀ : ℕ := min (M - 1) ⌊D / Δ⌋₊
      have hk₀_lt : k₀ < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)
      let k : Fin M := ⟨k₀, hk₀_lt⟩
      have hk_low : (k.1 : ℝ) * Δ ≤ D := by
        have hk_le_fl : (k₀ : ℝ) ≤ (⌊D / Δ⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        have hfl_le : (⌊D / Δ⌋₊ : ℝ) ≤ D / Δ := Nat.floor_le (div_nonneg hD_nonneg hΔ_pos.le)
        exact (mul_le_mul_of_nonneg_right (hk_le_fl.trans hfl_le) hΔ_pos.le).trans_eq
          (div_mul_cancel₀ D hΔ_pos.ne')
      have hk_high : D ≤ (k.1 : ℝ) * Δ + Δ := by
        rcases le_or_gt ⌊D / Δ⌋₊ (M - 1) with hfl | hfl
        · have hk_eq : k₀ = ⌊D / Δ⌋₊ := min_eq_right hfl
          have hlt_fl : D / Δ < (k₀ : ℝ) + 1 := by
            rw [hk_eq]; exact Nat.lt_floor_add_one (D / Δ)
          have hmul := (mul_lt_mul_of_pos_right hlt_fl hΔ_pos).le
          rw [div_mul_cancel₀ D hΔ_pos.ne', add_mul, one_mul] at hmul
          exact hmul
        · have hk_eq : k₀ = M - 1 := min_eq_left hfl.le
          have hk_succ : (k₀ : ℝ) + 1 = (M : ℝ) := by
            have : k₀ + 1 = M := by omega
            exact_mod_cast this
          calc D ≤ d₁ := hD_le_d₁
            _ = (M : ℝ) * Δ := (mul_div_cancel₀ d₁ hM_real_pos.ne').symm
            _ = ((k₀ : ℝ) + 1) * Δ := by rw [hk_succ]
            _ = (k.1 : ℝ) * Δ + Δ := by ring
      have hω_mem : ω ∈ E k := by
        change u ≤ c k
        refine (privateTransportDiv_le_iff_le_of_mem_Icc hε hμStar.2.le hu_μStar (hc_mem k)).mp ?_
        rw [hc_eq k]; exact hk_low
      have hgap := hη_gap u hu_sub
      have hterm_le : (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε u (μStar - δ)) ≤ w k := by
        dsimp only [w]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      refine hterm_le.trans ?_
      have hind : (E k).indicator (fun _ ↦ w k) ω = w k := indicator_of_mem hω_mem _
      rw [← hind]
      exact Finset.single_le_sum (fun k' _ ↦ indicator_nonneg (fun _ _ ↦ hw_nonneg k') ω)
        (Finset.mem_univ k)
    · exact Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ hw_nonneg k) ω
  have hint_rhs : Integrable (fun ω ↦ ∑ k : Fin M, (E k).indicator (fun _ ↦ w k) ω) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (integrable_const (w k)).indicator (hE_meas k)
  have hint_int := integral_mono (integrable_expTransportTerm hX hε.le hδ_sub_Icc n) hint_rhs hpt_le
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_const (w k)).indicator (hE_meas k)] at hint_int
  have hk_bound : ∀ k : Fin M,
      ∫ ω, (E k).indicator (fun _ ↦ w k) ω ∂P ≤
        A * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ) * (η / 2)) := fun k ↦ by
    rw [integral_indicator_const (w k) (hE_meas k), smul_eq_mul]
    have htail := hConc (c k) (hc_mem k)
    rw [hc_eq k] at htail
    refine (mul_le_mul_of_nonneg_right htail (hw_nonneg k)).trans ?_
    dsimp only [w]
    have hexp_prod : Real.exp (-(n : ℝ) * ((k.1 : ℝ) * Δ - η / 2)) *
        Real.exp ((n : ℝ) * ((k.1 : ℝ) * Δ + Δ - η)) =
        Real.exp ((n : ℝ) * Δ) * Real.exp (-(n : ℝ) * (η / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp1 : Real.exp ((n : ℝ) * Δ) ≤ Real.exp 1 := Real.exp_le_exp.mpr hnΔ_le
    calc A * Real.exp (-(n : ℝ) * ((k.1 : ℝ) * Δ - η / 2)) *
          ((n : ℝ) * Real.exp ((n : ℝ) * ((k.1 : ℝ) * Δ + Δ - η)))
        = A * (n : ℝ) * (Real.exp (-(n : ℝ) * ((k.1 : ℝ) * Δ - η / 2)) *
            Real.exp ((n : ℝ) * ((k.1 : ℝ) * Δ + Δ - η))) := by ring
      _ = A * (n : ℝ) * (Real.exp ((n : ℝ) * Δ) * Real.exp (-(n : ℝ) * (η / 2))) := by
            rw [hexp_prod]
      _ ≤ A * (n : ℝ) * (Real.exp 1 * Real.exp (-(n : ℝ) * (η / 2))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le)
              (mul_nonneg hA_nonneg (Nat.cast_nonneg _))
      _ = A * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ) * (η / 2)) := by ring
  have hsum_k : (∑ k : Fin M, ∫ ω, (E k).indicator (fun _ ↦ w k) ω ∂P) ≤
      (M : ℝ) * (A * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ) * (η / 2))) := by
    refine (Finset.sum_le_sum fun k _ ↦ hk_bound k).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hM_le : (M : ℝ) ≤ (d₁ + 2) * (n : ℝ) := by
    have hceil_lt : (Nat.ceil ((n : ℝ) * d₁) : ℝ) < (n : ℝ) * d₁ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hM_cast : (M : ℝ) = (Nat.ceil ((n : ℝ) * d₁) : ℝ) + 1 := by dsimp [M]; push_cast; rfl
    nlinarith
  have hcoeff_nonneg : 0 ≤ A * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ) * (η / 2)) := by positivity
  calc ∫ ω, (if X ω < μStar - δ then
          (n : ℝ) * Real.exp ((n : ℝ) * privateTransportDiv ε (unitClip (X ω)) (μStar - δ))
        else 0) ∂P
      ≤ (M : ℝ) * (A * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ) * (η / 2))) :=
        hint_int.trans hsum_k
    _ ≤ ((d₁ + 2) * (n : ℝ)) * (A * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ) * (η / 2))) :=
        mul_le_mul_of_nonneg_right hM_le hcoeff_nonneg
    _ = ((d₁ + 2) * A * Real.exp 1) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (η / 2)) := by ring

private lemma sq_mul_exp_neg_le {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(η / 2) * x) ≤ (64 / η ^ 2) * Real.exp (-(η / 4) * x) := by
  let y := (η / 4) * x
  have hy : 0 ≤ y := by positivity
  have hexp_half : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
  have hsq_le : (y / 2) ^ 2 ≤ Real.exp y := by
    calc (y / 2) ^ 2 ≤ (y / 2 + 1) ^ 2 := by nlinarith
      _ ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hexp_half 2
      _ = Real.exp (y / 2 + y / 2) := (Real.exp_add (y / 2) (y / 2)).symm ▸ sq _
      _ = Real.exp y := by ring_nf
  have hx_sq : x ^ 2 ≤ (64 / η ^ 2) * Real.exp y := by
    have h1 : (η ^ 2 / 64) * x ^ 2 = (y / 2) ^ 2 := by dsimp [y]; ring
    have h2 : (η ^ 2 / 64) * x ^ 2 ≤ Real.exp y := h1 ▸ hsq_le
    calc x ^ 2 = (64 / η ^ 2) * ((η ^ 2 / 64) * x ^ 2) := by field_simp [hη.ne']
      _ ≤ (64 / η ^ 2) * Real.exp y := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc x ^ 2 * Real.exp (-(η / 2) * x)
      ≤ ((64 / η ^ 2) * Real.exp y) * Real.exp (-(η / 2) * x) :=
        mul_le_mul_of_nonneg_right hx_sq (Real.exp_pos _).le
    _ = (64 / η ^ 2) * (Real.exp ((η / 4) * x) * Real.exp (-(η / 2) * x)) := by dsimp [y]; ring
    _ = (64 / η ^ 2) * Real.exp ((η / 4) * x + -(η / 2) * x) := by rw [← Real.exp_add]
    _ = (64 / η ^ 2) * Real.exp (-(η / 4) * x) := by ring_nf

private lemma preConvergence_epoch_real_le {d₁ A η : ℝ} (hd₁ : 0 ≤ d₁) (hA : 0 ≤ A) (hη : 0 < η)
    {m n : ℕ} (hmn : m ≤ n) :
    ((d₁ + 2) * A * Real.exp 1) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (η / 2)) ≤
      ((d₁ + 2) * A * Real.exp 1 * (64 / η ^ 2)) * (Real.exp (-(η / 4))) ^ m := by
  have hsq := sq_mul_exp_neg_le hη (Nat.cast_nonneg n)
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hexp_m : Real.exp (-(η / 4) * (n : ℝ)) ≤ (Real.exp (-(η / 4))) ^ m := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hpre_nonneg : 0 ≤ (d₁ + 2) * A * Real.exp 1 := by positivity
  calc ((d₁ + 2) * A * Real.exp 1) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * (η / 2))
      = ((d₁ + 2) * A * Real.exp 1) * ((n : ℝ) ^ 2 * Real.exp (-(η / 2) * (n : ℝ))) := by
        rw [mul_assoc, show -(n : ℝ) * (η / 2) = -(η / 2) * (n : ℝ) by ring]
    _ ≤ ((d₁ + 2) * A * Real.exp 1) * ((64 / η ^ 2) * Real.exp (-(η / 4) * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq hpre_nonneg
    _ = ((d₁ + 2) * A * Real.exp 1 * (64 / η ^ 2)) * Real.exp (-(η / 4) * (n : ℝ)) := by ring
    _ ≤ ((d₁ + 2) * A * Real.exp 1 * (64 / η ^ 2)) * (Real.exp (-(η / 4))) ^ m :=
        mul_le_mul_of_nonneg_left hexp_m (by positivity)

private lemma exists_preConvergence_stream_bound_of_schedule {K : ℕ} (ν : BernoulliBandit K)
    {ε : ℝ} (hε : 0 < ε) {B : ℕ → ℕ} (hB_pos : ∀ m, 0 < B m)
    (hB_ratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / (cumBatch B m : ℝ)) atTop (𝓝 0))
    {μStar δ : ℝ} (hμStar : μStar ∈ Set.Ioo 0 1) (hδ_pos : 0 < δ) (hδ_lt : δ < μStar)
    (j : Fin K) (hνj : ν.μ j = μStar) :
    ∃ C_pre ≥ 0, ∀ T : ℕ,
      Integrable (preConvergenceStreamSum B ε μStar δ j T) (banditStreamMeasure ν hε) ∧
      ∫ ω, preConvergenceStreamSum B ε μStar δ j T ω ∂(banditStreamMeasure ν hε) ≤ C_pre := by
  have hδ_sub_Icc : μStar - δ ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hδ_lt.le, by linarith [hμStar.2]⟩
  obtain ⟨η, hη, hη_gap⟩ := exists_privateTransportDiv_sub_strict_gap hε hμStar hδ_pos hδ_lt
  obtain ⟨A, hA_pos, hConc⟩ := exists_streamEpochMean_tail ν hε (half_pos hη) hB_pos hB_ratio j
  have hd₁_nonneg : 0 ≤ privateTransportDiv ε 0 μStar := privateTransportDiv_nonneg ε 0 μStar
  have hC_step_nonneg :
      0 ≤ (privateTransportDiv ε 0 μStar + 2) * A * Real.exp 1 * (64 / η ^ 2) := by
    positivity
  have hq_nonneg : 0 ≤ Real.exp (-(η / 4)) := (Real.exp_pos _).le
  have hq_lt_one : Real.exp (-(η / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨((privateTransportDiv ε 0 μStar + 2) * A * Real.exp 1 * (64 / η ^ 2)) *
      (1 - Real.exp (-(η / 4)))⁻¹,
    mul_nonneg hC_step_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq_lt_one.le)), fun T ↦ ?_⟩
  have hint_m : ∀ m : ℕ,
      Integrable (preConvergenceStreamTerm B ε μStar δ j m) (banditStreamMeasure ν hε) :=
    fun m ↦ integrable_expTransportTerm (measurable_streamEpochMean B j m) hε.le hδ_sub_Icc
      (cumBatch B m)
  refine ⟨integrable_finsetSum (Finset.range T) (fun m _ ↦ hint_m m), ?_⟩
  dsimp only [preConvergenceStreamSum]
  rw [integral_finsetSum (Finset.range T) (fun m _ ↦ hint_m m)]
  have h_epoch : ∀ m : ℕ,
      ∫ ω, preConvergenceStreamTerm B ε μStar δ j m ω ∂(banditStreamMeasure ν hε) ≤
        ((privateTransportDiv ε 0 μStar + 2) * A * Real.exp 1 * (64 / η ^ 2)) *
          (Real.exp (-(η / 4))) ^ m := fun m ↦ by
    have hdisc := preConvergence_discretization_bound
      (measurable_streamEpochMean B j m) hε hμStar hδ_pos hδ_lt
      hA_pos.le (cumBatch_pos hB_pos m) hη_gap
      (fun c hc ↦ by
        have htail := (hConc m c ⟨hc.1, hc.2.trans hμStar.2.le⟩).1 (hνj ▸ hc.2)
        rwa [hνj] at htail)
    exact hdisc.trans (preConvergence_epoch_real_le hd₁_nonneg hA_pos.le hη
      (Nat.le_of_succ_le (add_one_le_cumBatch hB_pos m)))
  have hsumm : Summable (fun m : ℕ ↦
      ((privateTransportDiv ε 0 μStar + 2) * A * Real.exp 1 * (64 / η ^ 2)) *
        (Real.exp (-(η / 4))) ^ m) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left _
  refine (Finset.sum_le_sum fun m _ ↦ h_epoch m).trans ?_
  refine (hsumm.sum_le_tsum (Finset.range T) fun m _ ↦
    mul_nonneg hC_step_nonneg (pow_nonneg hq_nonneg m)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one]

private lemma tendsto_div_cumBatch_geomBatchSize {n₀ : ℕ} {α : ℝ} (hn₀ : 0 < n₀) (hα : 1 < α) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) / (cumBatch (geomBatchSize n₀ α) m : ℝ)) atTop (𝓝 0) :=
  (tendsto_div_geomCumPulls hn₀ hα).congr fun m ↦ by rw [cumBatch_geomBatchSize n₀ hα m]

/-- Pre-convergence stream expectation bound: under geometric batches `B = geomBatchSize n₀ α`
(`0 < n₀`, `1 < α`) and optimal arm `j` with `ν.μ j = μStar` (`μStar ∈ Set.Ioo 0 1`) and
`0 < δ < μStar`, there exists `C_pre ≥ 0` independent of `T` such that `preConvergenceStreamSum`
is integrable and has expectation at most `C_pre` for every `T : ℕ`. -/
theorem exists_preConvergence_stream_bound {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α) {μStar : ℝ}
    (hμStar : μStar ∈ Set.Ioo 0 1) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < μStar)
    (j : Fin K) (hνj : ν.μ j = μStar) :
    ∃ C_pre ≥ 0, ∀ T : ℕ,
      Integrable (preConvergenceStreamSum (geomBatchSize n₀ α) ε μStar δ j T)
        (banditStreamMeasure ν hε) ∧
      ∫ ω, preConvergenceStreamSum (geomBatchSize n₀ α) ε μStar δ j T ω
        ∂(banditStreamMeasure ν hε) ≤ C_pre :=
  exists_preConvergence_stream_bound_of_schedule ν hε (geomBatchSize_pos hn₀ hα)
    (tendsto_div_cumBatch_geomBatchSize hn₀ hα) hμStar hδ_pos hδ_lt j hνj

end PreConvergence

/-! ### 3. Epoch Threshold and Post-Convergence Stream Bound -/

section PostConvergence

/-- First geometric batch epoch `m* = inf {m : ℕ | H ≤ geomCumPulls n₀ α m}` reaching `H`. -/
noncomputable def epochThreshold (n₀ : ℕ) (α H : ℝ) : ℕ :=
  sInf {m : ℕ | H ≤ (geomCumPulls n₀ α m : ℝ)}

private lemma nonempty_epochThreshold_set {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α) (H : ℝ) :
    {m : ℕ | H ≤ (geomCumPulls n₀ α m : ℝ)}.Nonempty := by
  have hlim : Tendsto (fun m : ℕ ↦ (n₀ : ℝ) * α ^ m) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hα).const_mul_atTop (Nat.cast_pos.mpr hn₀)
  obtain ⟨m, hm⟩ := (hlim.eventually (eventually_ge_atTop H)).exists
  exact ⟨m, hm.trans (mul_pow_le_geomCumPulls n₀ hα m)⟩

/-- Threshold attainment `H ≤ geomCumPulls n₀ α (epochThreshold n₀ α H)` for `0 < n₀` and `1 < α`.
-/
theorem le_geomCumPulls_epochThreshold {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α) (H : ℝ) :
    H ≤ (geomCumPulls n₀ α (epochThreshold n₀ α H) : ℝ) :=
  Nat.sInf_mem (nonempty_epochThreshold_set hn₀ hα H)

/-- Pre-threshold batch sum bound
`geomCumPulls n₀ α (epochThreshold n₀ α H) - geomBatchSize n₀ α 0 ≤ α * H + 1` for `0 ≤ H`. -/
theorem geomCumPulls_epochThreshold_sub_le {n₀ : ℕ} (_hn₀ : 0 < n₀) {α H : ℝ} (hα : 1 < α)
    (hH : 0 ≤ H) :
    (geomCumPulls n₀ α (epochThreshold n₀ α H) : ℝ) - (geomBatchSize n₀ α 0 : ℝ) ≤ α * H + 1 := by
  have hB0 : geomBatchSize n₀ α 0 = n₀ := geomBatchSize_zero n₀ hα.ne'
  rw [hB0]
  cases hm : epochThreshold n₀ α H with
  | zero =>
    rw [geomCumPulls_zero n₀ hα.ne', sub_self]
    have hα_pos : 0 < α := zero_lt_one.trans hα
    positivity
  | succ k =>
    have hnot : ¬ (H ≤ (geomCumPulls n₀ α k : ℝ)) := by
      intro hle
      have hle_sInf : epochThreshold n₀ α H ≤ k :=
        Nat.sInf_le (s := {m : ℕ | H ≤ (geomCumPulls n₀ α m : ℝ)}) hle
      omega
    push Not at hnot
    have hsucc := geomCumPulls_succ_lt n₀ hα k
    have hα_pos : 0 < α := zero_lt_one.trans hα
    nlinarith

private lemma postConvergence_term_real_le {n₀ : ℕ} (hn₀ : 0 < n₀) {α d_post A : ℝ}
    (hα : 1 < α) (hd : 0 < d_post) (hA : 0 ≤ A) (m : ℕ) :
    (geomBatchSize n₀ α (m + 1) : ℝ) *
      (A * Real.exp (-(cumBatch (geomBatchSize n₀ α) m : ℝ) * (d_post - d_post / 2))) ≤
      (2 * (n₀ : ℝ) * α * A * (2 / ((n₀ : ℝ) * (d_post / 2)))) *
        (Real.exp (-((((n₀ : ℝ) * (d_post / 2)) / 2) * (α - 1)))) ^ m := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  let c : ℝ := (n₀ : ℝ) * (d_post / 2)
  have hc_pos : 0 < c := by positivity
  have hB_le : (geomBatchSize n₀ α (m + 1) : ℝ) ≤ 2 * (n₀ : ℝ) * α * α ^ m := by
    calc (geomBatchSize n₀ α (m + 1) : ℝ)
        ≤ 2 * (n₀ : ℝ) * α ^ (m + 1) := geomBatchSize_le_two_mul hn₀ hα (m + 1)
      _ = 2 * (n₀ : ℝ) * α * α ^ m := by rw [pow_succ']; ring
  have hn_ge : (n₀ : ℝ) * α ^ m ≤ (cumBatch (geomBatchSize n₀ α) m : ℝ) := by
    rw [cumBatch_geomBatchSize n₀ hα m]; exact mul_pow_le_geomCumPulls n₀ hα m
  have hexp_n : Real.exp (-(cumBatch (geomBatchSize n₀ α) m : ℝ) * (d_post - d_post / 2)) ≤
      Real.exp (-c * α ^ m) := by
    refine Real.exp_le_exp.mpr ?_
    have hd_sub : d_post - d_post / 2 = d_post / 2 := by ring
    rw [hd_sub]
    calc -(cumBatch (geomBatchSize n₀ α) m : ℝ) * (d_post / 2)
        ≤ -((n₀ : ℝ) * α ^ m) * (d_post / 2) := by nlinarith
      _ = -c * α ^ m := by dsimp [c]; ring
  have hlin_exp : α ^ m ≤ (2 / c) * Real.exp (c * α ^ m / 2) := by
    have hα_nonneg : 0 ≤ α ^ m := pow_nonneg hα_pos.le m
    have h1 : c * α ^ m / 2 ≤ Real.exp (c * α ^ m / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c * α ^ m / 2))
    calc α ^ m = (2 / c) * (c * α ^ m / 2) := by field_simp [hc_pos.ne']
      _ ≤ (2 / c) * Real.exp (c * α ^ m / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbern : (m : ℝ) * (α - 1) ≤ α ^ m := by
    have h1 := one_add_mul_le_pow (a := α - 1) (by linarith) m
    rw [add_sub_cancel] at h1
    linarith
  have hexp_r : Real.exp (-(c / 2) * α ^ m) ≤ (Real.exp (-((c / 2) * (α - 1)))) ^ m := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    calc -(c / 2) * α ^ m ≤ -(c / 2) * ((m : ℝ) * (α - 1)) :=
          mul_le_mul_of_nonpos_left hbern (by linarith)
      _ = (m : ℝ) * -((c / 2) * (α - 1)) := by ring
  have hexp_comb : α ^ m * Real.exp (-c * α ^ m) ≤
      (2 / c) * (Real.exp (-((c / 2) * (α - 1)))) ^ m := by
    calc α ^ m * Real.exp (-c * α ^ m)
        ≤ ((2 / c) * Real.exp (c * α ^ m / 2)) * Real.exp (-c * α ^ m) :=
          mul_le_mul_of_nonneg_right hlin_exp (Real.exp_pos _).le
      _ = (2 / c) * (Real.exp (c * α ^ m / 2) * Real.exp (-c * α ^ m)) := by ring
      _ = (2 / c) * Real.exp (c * α ^ m / 2 + -c * α ^ m) := by rw [← Real.exp_add]
      _ = (2 / c) * Real.exp (-(c / 2) * α ^ m) := by ring_nf
      _ ≤ (2 / c) * (Real.exp (-((c / 2) * (α - 1)))) ^ m :=
          mul_le_mul_of_nonneg_left hexp_r (by positivity)
  calc (geomBatchSize n₀ α (m + 1) : ℝ) *
        (A * Real.exp (-(cumBatch (geomBatchSize n₀ α) m : ℝ) * (d_post - d_post / 2)))
      ≤ (2 * (n₀ : ℝ) * α * α ^ m) * (A * Real.exp (-c * α ^ m)) :=
        mul_le_mul hB_le (mul_le_mul_of_nonneg_left hexp_n hA) (by positivity) (by positivity)
    _ = (2 * (n₀ : ℝ) * α * A) * (α ^ m * Real.exp (-c * α ^ m)) := by ring
    _ ≤ (2 * (n₀ : ℝ) * α * A) * ((2 / c) * (Real.exp (-((c / 2) * (α - 1)))) ^ m) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ = (2 * (n₀ : ℝ) * α * A * (2 / c)) * (Real.exp (-((c / 2) * (α - 1)))) ^ m := by ring

private lemma sum_postConvergence_geometric_le {n₀ : ℕ} (hn₀ : 0 < n₀) {α d_post A : ℝ}
    (hα : 1 < α) (hd : 0 < d_post) (hA : 0 ≤ A) :
    ∃ C_post ≥ 0, ∀ mStart T : ℕ,
      (∑ m ∈ Finset.Ico mStart T,
        (geomBatchSize n₀ α (m + 1) : ℝ) *
          (A * Real.exp (-(cumBatch (geomBatchSize n₀ α) m : ℝ) * (d_post - d_post / 2)))) ≤
        C_post := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hd_half : 0 < d_post / 2 := half_pos hd
  have hα_sub : 0 < α - 1 := sub_pos.mpr hα
  have hr_nonneg : 0 ≤ Real.exp (-((((n₀ : ℝ) * (d_post / 2)) / 2) * (α - 1))) :=
    (Real.exp_pos _).le
  have hr_lt_one : Real.exp (-((((n₀ : ℝ) * (d_post / 2)) / 2) * (α - 1))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hcoeff_nonneg : 0 ≤ 2 * (n₀ : ℝ) * α * A * (2 / ((n₀ : ℝ) * (d_post / 2))) := by
    positivity
  refine ⟨(2 * (n₀ : ℝ) * α * A * (2 / ((n₀ : ℝ) * (d_post / 2)))) *
      (1 - Real.exp (-((((n₀ : ℝ) * (d_post / 2)) / 2) * (α - 1))))⁻¹,
    mul_nonneg hcoeff_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hr_lt_one.le)),
    fun mStart T ↦ ?_⟩
  have hsumm : Summable (fun m : ℕ ↦
      (2 * (n₀ : ℝ) * α * A * (2 / ((n₀ : ℝ) * (d_post / 2)))) *
        (Real.exp (-((((n₀ : ℝ) * (d_post / 2)) / 2) * (α - 1)))) ^ m) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  refine (Finset.sum_le_sum fun m _ ↦
    postConvergence_term_real_le hn₀ hα hd hA m).trans ?_
  refine (hsumm.sum_le_tsum (Finset.Ico mStart T) fun m _ ↦
    mul_nonneg hcoeff_nonneg (pow_nonneg hr_nonneg m)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]

/-- Post-convergence stream tail bound: for `0 < ε`, `0 < n₀`, `1 < α`, suboptimal arm `i` with
`μ_i = ν.μ i`, `μStar ∈ Set.Ioo 0 1`, and `0 < δ < μStar` satisfying
`μ_i + (δ / (1 - μStar)) / ε ≤ μStar`, there exists `C_post ≥ 0` independent of `mStart`
and `T` such that the tail batch-weighted probability over `m ∈ Finset.Ico mStart T` is at most
`C_post`. -/
theorem exists_postConvergence_stream_bound {K : ℕ} (ν : BernoulliBandit K) {ε : ℝ} (hε : 0 < ε)
    {n₀ : ℕ} (hn₀ : 0 < n₀) {α : ℝ} (hα : 1 < α) {μStar : ℝ}
    (hμStar : μStar ∈ Set.Ioo 0 1) {δ : ℝ} (hδ_pos : 0 < δ)
    (i : Fin K) (hδ_margin : ν.μ i + (δ / (1 - μStar)) / ε ≤ μStar) :
    let δ' := δ / (1 - μStar)
    ∃ C_post ≥ 0, ∀ mStart T : ℕ,
      (∑ m ∈ Finset.Ico mStart T,
        (geomBatchSize n₀ α (m + 1) : ℝ) *
          (banditStreamMeasure ν hε).real
            {ω | ν.μ i + δ' / ε ≤ unitClip (streamEpochMean (geomBatchSize n₀ α) i m ω)}) ≤
        C_post := by
  intro δ'
  have h1μStar : 0 < 1 - μStar := sub_pos.mpr hμStar.2
  have hδ'_pos : 0 < δ' := div_pos hδ_pos h1μStar
  have hx_ge : ν.μ i ≤ ν.μ i + δ' / ε := le_add_of_nonneg_right (by positivity)
  have hx_gt : ν.μ i < ν.μ i + δ' / ε := lt_add_of_pos_right _ (by positivity)
  have hx_Icc : ν.μ i + δ' / ε ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(ν.μ_nonneg i).trans hx_ge, hδ_margin.trans hμStar.2.le⟩
  have hd_pos : 0 < privateTransportDiv ε (ν.μ i + δ' / ε) (ν.μ i) :=
    (privateTransportDiv_pos_iff hε hx_Icc (ν.μ_mem_Icc i)).mpr hx_gt.ne'
  obtain ⟨A, hA_pos, hConc⟩ := exists_streamEpochMean_tail ν hε (half_pos hd_pos)
    (geomBatchSize_pos hn₀ hα) (tendsto_div_cumBatch_geomBatchSize hn₀ hα) i
  obtain ⟨C_post, hC_nonneg, hC_bound⟩ :=
    sum_postConvergence_geometric_le hn₀ hα hd_pos hA_pos.le
  refine ⟨C_post, hC_nonneg, fun mStart T ↦ ?_⟩
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans (hC_bound mStart T)
  exact mul_le_mul_of_nonneg_left ((hConc m (ν.μ i + δ' / ε) hx_Icc).2 hx_ge) (Nat.cast_nonneg _)

end PostConvergence

/-! ### 4. Asymptotic `o(log T)` and `limsup` Extraction Lemmas -/

section Asymptotics

/-- From a parametric finite-horizon upper bound `R T ≤ (L + η) * log T + C` for every `η > 0`,
deduce that `R T / log T ≤ L + η` eventually as `T → ∞`. -/
theorem eventually_div_log_le_of_parametric_bound {R : ℕ → ℝ} {L : ℝ}
    (hR : ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀, R T ≤ (L + η) * Real.log (T : ℝ) + C) :
    ∀ η > 0, ∀ᶠ T : ℕ in atTop, R T / Real.log (T : ℝ) ≤ L + η := by
  intro η hη
  obtain ⟨C, T₀, hT₀⟩ := hR (η / 2) (half_pos hη)
  have hlog_top : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC_lim : Tendsto (fun T : ℕ ↦ C / Real.log (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  filter_upwards [eventually_ge_atTop (max T₀ 2),
    hC_lim.eventually (eventually_le_nhds (half_pos hη))] with T hT hC
  have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_right T₀ 2).trans hT
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlog_pos]
  have hC_mul : C ≤ (η / 2) * Real.log (T : ℝ) := (div_le_iff₀ hlog_pos).mp hC
  linarith [hT₀ T hT_ge]

/-- `ENNReal.ofReal` `Filter.limsup` upper bound from a parametric `O(log T)` bound. -/
theorem limsup_ofReal_div_log_le_of_parametric_bound {R : ℕ → ℝ} {L : ℝ}
    (hR : ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀, R T ≤ (L + η) * Real.log (T : ℝ) + C) :
    Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (R T / Real.log (T : ℝ))) atTop ≤
      ENNReal.ofReal L := by
  have hev := eventually_div_log_le_of_parametric_bound hR
  have h_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (L + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal L)) := by
    have h1 : Tendsto (fun n : ℕ ↦ L + 1 / ((n : ℝ) + 1)) atTop (𝓝 (L + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto L).comp h1
  refine ge_of_tendsto' h_lim fun n ↦ ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev (1 / ((n : ℝ) + 1)) (by positivity)] with T hT
  exact ENNReal.ofReal_le_ofReal hT

/-- `o(log T)` positive-part convergence `max 0 (R T - L * log T) / log T → 0` from a parametric
`(L + η) * log T + C` upper bound. -/
theorem tendsto_max_sub_div_log_zero_of_parametric_bound {R : ℕ → ℝ} {L : ℝ}
    (hR : ∀ η > 0, ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T ≥ T₀, R T ≤ (L + η) * Real.log (T : ℝ) + C) :
    Tendsto (fun T : ℕ ↦ max 0 (R T - L * Real.log (T : ℝ)) / Real.log (T : ℝ)) atTop (𝓝 0) := by
  have hev := eventually_div_log_le_of_parametric_bound hR
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hev (ε / 2) (half_pos hε))
  refine ⟨max T₀ 2, fun T hT ↦ ?_⟩
  have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_max_right T₀ 2).trans hT
  have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hdiv : R T / Real.log (T : ℝ) ≤ L + ε / 2 := hT₀ T hT_ge
  have hsub : R T - L * Real.log (T : ℝ) ≤ (ε / 2) * Real.log (T : ℝ) := by
    have hmul := (div_le_iff₀ hlog_pos).mp hdiv
    linarith
  have hmax : max 0 (R T - L * Real.log (T : ℝ)) ≤ (ε / 2) * Real.log (T : ℝ) :=
    max_le (by positivity) hsub
  have hnonneg : 0 ≤ max 0 (R T - L * Real.log (T : ℝ)) / Real.log (T : ℝ) :=
    div_nonneg (le_max_left _ _) hlog_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hlog_pos]
  nlinarith

end Asymptotics

end Papers.arxiv_2505_05613
