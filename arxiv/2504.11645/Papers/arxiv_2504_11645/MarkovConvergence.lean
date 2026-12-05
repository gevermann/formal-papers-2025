module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Zhu, Aritra Mitra, Robert W. Heath,
   "Achieving Tighter Finite-Time Rates for Heterogeneous Federated Stochastic Approximation
   under Markovian Sampling", arXiv:2504.11645 (v1), https://arxiv.org/abs/2504.11645v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11645.IntendedDomainWitness
public import Papers.arxiv_2504_11645.MarkovBias

/-!
# Finite-Time Convergence and Linear Speedup of `FedHSA` under Markovian Sampling

Section 4 and Appendix C.1 main Markovian convergence results (Lemma 7, Theorem 2, and
Corollary 1) for Feng Zhu, Aritra Mitra, and Robert W. Heath, *"Achieving Tighter Finite-Time
Rates for Heterogeneous Federated Stochastic Approximation under Markovian Sampling"*,
`arXiv:2504.11645v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `markovRecConst`, `one_le_markovRecConst`, `lem_theorem_markov`,
    `exists_universal_lem_theorem_markov`: combined Markovian one-step recursion (Lemma 7).
  * `markovStepConst`, `one_le_markovStepConst`, `markovInitConst`, `one_le_markovInitConst`,
    `markovMSEConst`, `one_le_markovMSEConst`, `theorem_markov_mse`,
    `exists_universal_theorem_markov_mse`: main finite-time MSE convergence rate (Theorem 2).
  * `markovCoroConst`, `one_le_markovCoroConst`, `coro_markov`, `exists_universal_coro_markov`,
    `exists_universal_theorem_and_coro_markov`: $M$-fold linear speedup corollary (Corollary 1).
  * `witness_theorem_markov_mse`, `witness_coro_markov`: joint intended-domain instantiations of
    Theorem 2 and Corollary 1 on the heterogeneous 2-agent Markovian witness.

## Source correspondence

`arxiv_v1.tex`:
* Lemma 7, `\label{theorem::markov}` (L1446–1468): `markovRecConst`, `lem_theorem_markov`,
  `exists_universal_lem_theorem_markov`.
* Theorem 2, `\label{eqn::markov}` (L384–392, proof L1470–1519):
  `markovStepConst`, `markovInitConst`, `markovMSEConst`, `theorem_markov_mse`,
  `exists_universal_theorem_markov_mse`.
* Corollary 1, `\label{coro::markov}` (L395–400): `markovCoroConst`, `coro_markov`,
  `exists_universal_coro_markov`, `exists_universal_theorem_and_coro_markov`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 0. Private finite-history, step-size, and logarithmic helpers -/

section Helpers

private def FactorsHist {M : ℕ} {S Ω α : Type*} (o : Fin M → ℕ → Ω → S) (N : ℕ)
    (f : Ω → α) : Prop :=
  ∃ Φ : (Fin M → Fin N → S) → α, ∀ ω, f ω = Φ (historyTuple o N ω)

private lemma FactorsHist.obs {M : ℕ} {S Ω : Type*} (o : Fin M → ℕ → Ω → S) (N : ℕ)
    (i : Fin M) {n : ℕ} (hn : n < N) : FactorsHist o N (o i n) :=
  ⟨fun W ↦ W i ⟨n, hn⟩, fun ω ↦ (historyTuple_apply o N ω i ⟨n, hn⟩).symm⟩

private lemma FactorsHist.comp {M N : ℕ} {S Ω α β : Type*} {o : Fin M → ℕ → Ω → S}
    {f : Ω → α} (hf : FactorsHist o N f) (g : α → β) : FactorsHist o N (fun ω ↦ g (f ω)) :=
  let ⟨Φ, hΦ⟩ := hf; ⟨fun W ↦ g (Φ W), fun ω ↦ congrArg g (hΦ ω)⟩

private lemma FactorsHist.comp₂ {M N : ℕ} {S Ω α β γ : Type*} {o : Fin M → ℕ → Ω → S}
    {f₁ : Ω → α} {f₂ : Ω → β} (h₁ : FactorsHist o N f₁) (h₂ : FactorsHist o N f₂)
    (g : α → β → γ) : FactorsHist o N (fun ω ↦ g (f₁ ω) (f₂ ω)) :=
  let ⟨Φ₁, hΦ₁⟩ := h₁; let ⟨Φ₂, hΦ₂⟩ := h₂
  ⟨fun W ↦ g (Φ₁ W) (Φ₂ W), fun ω ↦ by dsimp only; rw [hΦ₁ ω, hΦ₂ ω]⟩

private lemma FactorsHist.sum {M N : ℕ} {S Ω α ι : Type*} [AddCommMonoid α]
    {o : Fin M → ℕ → Ω → S} {s : Finset ι} {f : ι → Ω → α}
    (hf : ∀ i ∈ s, FactorsHist o N (f i)) : FactorsHist o N (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
  | @insert a s has ih =>
    obtain ⟨Φa, hΦa⟩ := hf a (mem_insert_self a s)
    obtain ⟨Φs, hΦs⟩ := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact ⟨fun W ↦ Φa W + Φs W,
      fun ω ↦ by dsimp only at hΦs ⊢; rw [sum_insert has, hΦa ω, hΦs ω]⟩

private lemma FactorsHist.roundAvg {d M H : ℕ} {S Ω : Type*} {o : Fin M → ℕ → Ω → S}
    (N : ℕ) (c : ℝ) {f : Fin M → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N (f i ℓ)) :
    FactorsHist o N (fun ω ↦ c • ∑ i : Fin M, ∑ ℓ ∈ range H, f i ℓ ω) :=
  (FactorsHist.sum fun i _ ↦ FactorsHist.sum (hf i)).comp (c • ·)

private lemma FactorsHist.global {d M : ℕ} {S Ω : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (N t : ℕ) (ht : t * H ≤ N) : FactorsHist o N (fedhsaGlobal G o H η α_g θ₀ t) := by
  obtain ⟨Fg, hFg⟩ := exists_fedhsaGlobal_eq_comp_historyTuple G o H η α_g θ₀ t
  exact ⟨fun W ↦ Fg (fun j s ↦ W j ⟨s.1, s.2.trans_le ht⟩),
    fun ω ↦ (hFg ω).trans (by congr 1; ext j s; simp [historyTuple_apply])⟩

private lemma FactorsHist.local_ {d M : ℕ} {S Ω : Type*}
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (N t : ℕ) (i : Fin M) (ℓ : ℕ) (hℓ : t * H + ℓ ≤ N) :
    FactorsHist o N (fedhsaLocal G o H η α_g θ₀ t i ℓ) := by
  obtain ⟨Fl, hFl⟩ := exists_fedhsaLocal_eq_comp_historyTuple G o H η α_g θ₀ t i ℓ
  exact ⟨fun W ↦ Fl (fun j s ↦ W j ⟨s.1, s.2.trans_le hℓ⟩),
    fun ω ↦ (hFl ω).trans (by congr 1; ext j s; simp [historyTuple_apply])⟩

private lemma FactorsHist.integrable {M N : ℕ} {S Ω E : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    [NormedAddCommGroup E] {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (P_meas : Measure Ω) [IsFiniteMeasure P_meas] {f : Ω → E} (hf : FactorsHist o N f) :
    Integrable f P_meas := by
  obtain ⟨Φ, hΦ⟩ := hf; rw [show f = fun ω ↦ Φ (historyTuple o N ω) from funext hΦ]
  exact integrable_comp_historyTuple ho P_meas N Φ

private lemma integral_add4_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsFiniteMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {F f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : FactorsHist o N f₁) (h₂ : FactorsHist o N f₂) (h₃ : FactorsHist o N f₃)
    (h₄ : FactorsHist o N f₄) (hpt : ∀ ω, F ω = f₁ ω + f₂ ω + f₃ ω + f₄ ω) :
    ∫ ω, F ω ∂P_meas = (∫ ω, f₁ ω ∂P_meas) + (∫ ω, f₂ ω ∂P_meas) +
      (∫ ω, f₃ ω ∂P_meas) + (∫ ω, f₄ ω ∂P_meas) := by
  have i₁ := h₁.integrable ho P_meas; have i₂ := h₂.integrable ho P_meas
  have i₃ := h₃.integrable ho P_meas; have i₄ := h₄.integrable ho P_meas
  have i₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P_meas := i₁.add i₂
  have i₁₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P_meas := i₁₂.add i₃
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i₁₃ i₄,
    integral_add i₁₂ i₃, integral_add i₁ i₂]

private lemma integral_le_add₁_const_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {f g : Ω → ℝ} (c₁ c₂ : ℝ)
    (hf : FactorsHist o N f) (hg : FactorsHist o N g) (hpt : ∀ ω, f ω ≤ c₁ * g ω + c₂) :
    ∫ ω, f ω ∂P_meas ≤ c₁ * (∫ ω, g ω ∂P_meas) + c₂ := by
  have ig := (hg.integrable ho P_meas).const_mul c₁
  calc ∫ ω, f ω ∂P_meas
      ≤ ∫ ω, (c₁ * g ω + c₂) ∂P_meas :=
        integral_mono (hf.integrable ho P_meas) (ig.add (integrable_const c₂)) hpt
    _ = ∫ ω, c₁ * g ω ∂P_meas + ∫ _ω, c₂ ∂P_meas := integral_add ig (integrable_const c₂)
    _ = c₁ * (∫ ω, g ω ∂P_meas) + c₂ := by rw [integral_const_mul, integral_const]; simp

private lemma stepSize_props {H : ℕ} (hH : 0 < H) {L C μ_bound η : ℝ}
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hμ1 : μ_bound ≤ 1) (τ : ℕ)
    (hη0 : 0 < η) (hη : η ≤ μ_bound / ((τ : ℝ) * C * (H : ℝ) * L ^ 2)) :
    1 ≤ τ ∧ 0 < effectiveStepSize H η 1 ∧
      (τ : ℝ) * C * L ^ 2 * effectiveStepSize H η 1 ≤ 1 ∧
      (τ : ℝ) * L ^ 2 * effectiveStepSize H η 1 ≤ 1 ∧
      effectiveStepSize H η 1 ≤ 1 ∧ effectiveStepSize H η 1 * L ≤ 1 ∧
      (τ : ℝ) * effectiveStepSize H η 1 ≤ 1 ∧ η ≤ 1 / (L * (H : ℝ)) := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hτ1 : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.cast_zero, zero_mul, zero_mul, zero_mul, div_zero] at hη; linarith only [hη0, hη]
  have hτ_r : (1 : ℝ) ≤ τ := by exact_mod_cast hτ1
  set α := effectiveStepSize H η 1
  have hα0 : 0 < α := by dsimp only [α]; rw [effectiveStepSize_apply, mul_one]; positivity
  have hα_mul : (τ : ℝ) * C * L ^ 2 * α ≤ 1 := by
    have hη_mul := (le_div_iff₀ (by positivity : 0 < (τ : ℝ) * C * (H : ℝ) * L ^ 2)).mp hη
    have heq : (τ : ℝ) * C * L ^ 2 * α = η * ((τ : ℝ) * C * (H : ℝ) * L ^ 2) := by
      dsimp only [α]; rw [effectiveStepSize_apply]; ring
    linarith only [hη_mul, hμ1, heq]
  have hτL2α : (τ : ℝ) * L ^ 2 * α ≤ 1 := by
    nlinarith only [hC, hα_mul, (by positivity : 0 ≤ (τ : ℝ) * L ^ 2 * α)]
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL]
  have hL2α : L ^ 2 * α ≤ 1 := by nlinarith only [hτ_r, hτL2α, (by positivity : 0 ≤ L ^ 2 * α)]
  have hα1 : α ≤ 1 := by nlinarith only [hL2, hL2α, hα0]
  have hαL : α * L ≤ 1 := by nlinarith only [(by nlinarith only [hL] : L ≤ L ^ 2), hL2α, hα0]
  have hτα : (τ : ℝ) * α ≤ 1 := by nlinarith only [hL2, hτL2α, (by positivity : 0 ≤ (τ : ℝ) * α)]
  have hη_drift : η ≤ 1 / (L * (H : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hL0 hH_pos)]
    have heq : η * (L * (H : ℝ)) = α * L := by dsimp only [α]; rw [effectiveStepSize_apply]; ring
    exact heq ▸ hαL
  exact ⟨hτ1, hα0, hα_mul, hτL2α, hα1, hαL, hτα, hη_drift⟩

private lemma norm_avg_round_le {d M H : ℕ} (hM : 0 < M) (hH : 0 < H)
    (X : Fin M → ℕ → EuclideanSpace ℝ (Fin d)) (B : ℝ)
    (hX : ∀ i : Fin M, ∀ ℓ ∈ range H, ‖X i ℓ‖ ≤ B) :
    ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, X i ℓ‖ ≤ B := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le univ _).trans
    (sum_le_sum fun i _ ↦ (norm_sum_le (range H) _).trans (sum_le_sum (hX i))))
    (by positivity)).trans_eq ?_
  simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMH_pos.ne']

private lemma mul_sum_one_sub_pow (x : ℝ) (k : ℕ) :
    x * (∑ j ∈ range k, (1 - x) ^ j) = 1 - (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma half_le_log_two_and_exp_one_le_four :
    (1 / 2 : ℝ) ≤ Real.log 2 ∧ Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    exact ((le_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))).mp h1).trans (by norm_num)
  have h4 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog4 : 1 ≤ Real.log ((2 : ℝ) ^ 2) := by
    have h42 : Real.exp 1 ≤ (2 : ℝ) ^ 2 := by norm_num; exact h4
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h42
  rw [Real.log_pow] at hlog4
  norm_num at hlog4
  exact ⟨by linarith, h4⟩

end Helpers

/-! ### 1. Combined one-step Markovian recursion (Lemma 7) -/

section Lemma7

/-- Universal recursion constant $C_{\mathrm{rec}} = 2 C_{\mathrm{dl}}^2 + C_{U_2, \mathrm{plug}}
+ C_{\mathrm{bias}} \ge 1$ in Lemma 7. -/
noncomputable def markovRecConst : ℝ :=
  2 * driftLinearConst ^ 2 + pluggedUpdateConst + markovBiasConst

theorem one_le_markovRecConst : 1 ≤ markovRecConst := by
  rw [markovRecConst]
  have hd : 1 ≤ driftLinearConst ^ 2 := by nlinarith only [one_le_driftLinearConst]
  linarith only [hd, one_le_pluggedUpdateConst, one_le_markovBiasConst]

private lemma avg_localTrueOp_decomp {d M H : ℕ} {S Ω : Type*} [Fintype S] (hH : 0 < H)
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    (μ_dist : Fin M → S → ℝ) (o : Fin M → ℕ → Ω → S)
    (η α_g : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) =
      ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          (localTrueOp G μ_dist i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) -
            localTrueOp G μ_dist i (fedhsaGlobal G o H η α_g θ₀ t ω))) +
        avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω) := by
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hconst : (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ _ℓ ∈ range H,
      localTrueOp G μ_dist i (fedhsaGlobal G o H η α_g θ₀ t ω) =
      avgTrueOp G μ_dist (fedhsaGlobal G o H η α_g θ₀ t ω) := by
    rw [avgTrueOp_apply]
    simp_rw [sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ H, ← smul_sum, smul_smul]
    congr 1; field_simp [hH_ne]
  rw [← hconst, ← smul_add, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ (sub_add_cancel _ _).symm

private lemma integral_c2Fn_le {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    {η : ℝ} (hη0 : 0 < η) (hη_drift : η ≤ 1 / (L * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ t ω - θ_star,
        ((2 * effectiveStepSize H η 1) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)⟫_ℝ ∂P_meas ≤
      (-(3 / 2 : ℝ) * (effectiveStepSize H η 1 * μ_mono) +
          2 * driftLinearConst * L ^ 2 * effectiveStepSize H η 1 ^ 2) *
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
        2 * driftLinearConst ^ 2 * effectiveStepSize H η 1 ^ 3 * L ^ 4 *
          noiseParam hM σ_vec θ_star ^ 2 / μ_mono := by
  set α := effectiveStepSize H η 1; set σ := noiseParam hM σ_vec θ_star
  have hα0 : 0 < α := by dsimp only [α]; rw [effectiveStepSize_apply, mul_one]; positivity
  have hL0 : 0 ≤ L := zero_le_one.trans hG.one_le_L
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hdl0 : 0 ≤ driftLinearConst := zero_le_one.trans one_le_driftLinearConst
  let N := (t + 1) * H
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have hl_fh : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N (fedhsaLocal G o H η 1 θ₀ t i ℓ) :=
    fun i ℓ hℓ ↦ FactorsHist.local_ G o H η 1 θ₀ N t i ℓ
      (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  let c2Fn (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ t ω - θ_star,
    ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)⟫_ℝ
  have hc2_fh : FactorsHist o N c2Fn := (hg_fh.comp (· - θ_star)).comp₂
    (FactorsHist.roundAvg N ((2 * α) / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp (localTrueOp G hP.stationaryDist i)) (⟪·, ·⟫_ℝ)
  refine (integral_le_add₁_const_fh ho
    (-(3 / 2 : ℝ) * (α * μ_mono) + 2 * driftLinearConst * L ^ 2 * α ^ 2)
    (2 * driftLinearConst ^ 2 * α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono)
    hc2_fh (hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2) fun ω ↦ ?_).trans_eq
    (by rw [← fedhsaMSE_def])
  set θ_g := fedhsaGlobal G o H η 1 θ₀ t ω
  let avgDiff := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) -
      localTrueOp G hP.stationaryDist i θ_g)
  have hc2_eq : c2Fn ω = (2 * α) * ⟪θ_g - θ_star, avgDiff⟫_ℝ +
      (2 * α) * ⟪θ_g - θ_star, avgTrueOp G hP.stationaryDist θ_g⟫_ℝ := by
    dsimp only [c2Fn]
    rw [show ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) =
        (2 * α) • ((1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)) by
        rw [smul_smul]; congr 1; ring,
      avg_localTrueOp_decomp hH G hP.stationaryDist o η 1 θ₀ t ω, smul_add, inner_add_right]
    simp only [avgDiff, θ_g, real_inner_smul_right]
  have hdiff_bd : ‖avgDiff‖ ≤ driftLinearConst * α * L ^ 2 * (‖θ_g - θ_star‖ + σ) := by
    refine norm_avg_round_le hM hH _ _ fun i ℓ hℓ ↦ ?_
    have hd := norm_fedhsaLocal_sub_fedhsaGlobal_le hM hH hG o hη0.le hη_drift 1 θ₀ θ_star t i
      (mem_range.mp hℓ).le ω
    have hloc := norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i)
      (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) θ_g
    have heq : driftLinearConst * (η * L * (H : ℝ)) = driftLinearConst * α * L := by
      dsimp only [α]; rw [effectiveStepSize_apply]; ring
    rw [heq] at hd
    exact (hloc.trans (mul_le_mul_of_nonneg_left hd hL0)).trans_eq (by ring)
  set a := ‖θ_g - θ_star‖
  have h1 : (2 * α) * ⟪θ_g - θ_star, avgDiff⟫_ℝ ≤
      2 * driftLinearConst * α ^ 2 * L ^ 2 * (a ^ 2 + a * σ) := by
    have hcs := (real_inner_le_norm (θ_g - θ_star) avgDiff).trans
      (mul_le_mul_of_nonneg_left hdiff_bd (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
  have hy : 2 * driftLinearConst * α ^ 2 * L ^ 2 * (a * σ) ≤
      (α * μ_mono / 2) * a ^ 2 + 2 * driftLinearConst ^ 2 * α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono := by
    have hdiv := div_nonneg (sq_nonneg (α * μ_mono * a - 2 * driftLinearConst * α ^ 2 * L ^ 2 * σ))
      (by positivity : 0 ≤ 2 * α * μ_mono)
    have hid : (α * μ_mono / 2) * a ^ 2 +
          2 * driftLinearConst ^ 2 * α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono -
          2 * driftLinearConst * α ^ 2 * L ^ 2 * (a * σ) =
        (α * μ_mono * a - 2 * driftLinearConst * α ^ 2 * L ^ 2 * σ) ^ 2 / (2 * α * μ_mono) := by
      field_simp [hα0.ne', hμ0.ne']; ring
    linarith only [hdiv, hid]
  have hmono_pt : (2 * α) * ⟪θ_g - θ_star, avgTrueOp G hP.stationaryDist θ_g⟫_ℝ ≤
      (2 * α) * (-μ_mono * a ^ 2) :=
    mul_le_mul_of_nonneg_left (hMono.inner_le_of_root hroot θ_g) (by positivity)
  linarith only [hc2_eq, h1, hy, hmono_pt,
    show 2 * driftLinearConst * α ^ 2 * L ^ 2 * (a ^ 2 + a * σ) =
      2 * driftLinearConst * L ^ 2 * α ^ 2 * a ^ 2 +
        2 * driftLinearConst * α ^ 2 * L ^ 2 * (a * σ) by ring,
    show (-(3 / 2 : ℝ) * (α * μ_mono) + 2 * driftLinearConst * L ^ 2 * α ^ 2) * a ^ 2 =
      (α * μ_mono / 2) * a ^ 2 + (2 * α) * (-μ_mono * a ^ 2) +
        2 * driftLinearConst * L ^ 2 * α ^ 2 * a ^ 2 by ring]

/-- Lemma 7 (`\label{theorem::markov}`, L1446–1468): under the conditions of Lemma 5 and
Assumption 2 ($\mu$-one-point strong monotonicity), for $\alpha_g = 1$,
$0 < \eta \le \frac{1}{\bar\tau \tilde C H L^2}$, and every $t \ge 2\bar\tau$,
$d_{t+1} \le (1 - \frac{\alpha \mu}{2} + C_{\mathrm{rec}} \bar\tau L^2 \alpha^2) d_t +
C_{\mathrm{rec}} (\frac{\bar\tau \alpha^2 L^2}{M H (1 - \rho)} + \frac{\alpha^3 L^4}{\mu})
\sigma^2$. -/
theorem lem_theorem_markov {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
      diffTauStepConst * (H : ℝ) * L ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t + 1) ≤
      (1 - effectiveStepSize H η 1 * μ_mono / 2 +
          markovRecConst * (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
            L ^ 2 * effectiveStepSize H η 1 ^ 2) *
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
      markovRecConst *
        ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
            effectiveStepSize H η 1 ^ 2 * L ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
          effectiveStepSize H η 1 ^ 3 * L ^ 4 / μ_mono) *
        noiseParam hM σ_vec θ_star ^ 2 := by
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, _, _, hα1, _, _, hη_drift⟩ :=
    stepSize_props hH hG.one_le_L one_le_diffTauStepConst le_rfl barTau hη0 hη
  set α := effectiveStepSize H η 1; set σ := noiseParam hM σ_vec θ_star
  have hτ1_r : (1 : ℝ) ≤ barTau := by exact_mod_cast hτ1
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hμ1 : μ_mono ≤ 1 := hMono.mu_le_one
  let N := (t + 1) * H
  have ho_fh : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N (o i (t * H + ℓ)) := fun i ℓ hℓ ↦
    FactorsHist.obs o N i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have hl_fh : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N (fedhsaLocal G o H η 1 θ₀ t i ℓ) :=
    fun i ℓ hℓ ↦ FactorsHist.local_ G o H η 1 θ₀ N t i ℓ
      (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  let gAvg (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)
  let c1Fn (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ t ω - θ_star,
    ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
        localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))⟫_ℝ
  let c2Fn (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ t ω - θ_star,
    ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)⟫_ℝ
  have hc1_fh : FactorsHist o N c1Fn := (hg_fh.comp (· - θ_star)).comp₂
    (FactorsHist.roundAvg N ((2 * α) / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ)
        fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ) (⟪·, ·⟫_ℝ)
  have hc2_fh : FactorsHist o N c2Fn := (hg_fh.comp (· - θ_star)).comp₂
    (FactorsHist.roundAvg N ((2 * α) / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp (localTrueOp G hP.stationaryDist i)) (⟪·, ·⟫_ℝ)
  have hu2_fh : FactorsHist o N (fun ω ↦ α ^ 2 * ‖gAvg ω‖ ^ 2) :=
    (FactorsHist.roundAvg N (1 / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
      (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) (G i)).comp fun v ↦ α ^ 2 * ‖v‖ ^ 2
  have herr_upd : fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t + 1) =
      fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
        markovBiasTerm G hP o H η 1 θ₀ θ_star P_meas t +
        ∫ ω, c2Fn ω ∂P_meas + α ^ 2 * ∫ ω, ‖gAvg ω‖ ^ 2 ∂P_meas := by
    have hpt : ∀ ω : Ω, ‖fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_star‖ ^ 2 =
        ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 + c1Fn ω + c2Fn ω +
          α ^ 2 * ‖gAvg ω‖ ^ 2 := fun ω ↦ by
      have hsub := fedhsaGlobal_succ_sub_effective hM hH G o η 1 θ₀ t ω
      have hstep : fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_star =
          (fedhsaGlobal G o H η 1 θ₀ t ω - θ_star) + α • gAvg ω := by
        rw [show fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - θ_star =
            (fedhsaGlobal G o H η 1 θ₀ t ω - θ_star) +
              (fedhsaGlobal G o H η 1 θ₀ (t + 1) ω - fedhsaGlobal G o H η 1 θ₀ t ω) by abel,
          hsub]; dsimp only [α, gAvg]; rw [smul_smul, div_eq_mul_one_div]
      rw [hstep, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
      have hu1 : 2 * ⟪fedhsaGlobal G o H η 1 θ₀ t ω - θ_star, α • gAvg ω⟫_ℝ =
          c1Fn ω + c2Fn ω := by
        dsimp only [c1Fn, c2Fn, gAvg]; rw [← inner_add_right, ← smul_add, ← sum_add_distrib]
        have hsum_eq : (∑ i : Fin M, (∑ ℓ ∈ range H,
              (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
                localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)) +
              ∑ ℓ ∈ range H,
                localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))) =
            ∑ i : Fin M, ∑ ℓ ∈ range H,
              G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) :=
          sum_congr rfl fun _ _ ↦ by
            rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ sub_add_cancel _ _
        rw [hsum_eq, smul_smul, real_inner_smul_right, real_inner_smul_right]; ring
      linarith
    rw [fedhsaMSE_def, fedhsaMSE_def, markovBiasTerm_apply]
    have hadd := integral_add4_fh (P_meas := P_meas) hIndep.measurable
      (hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2) hc1_fh hc2_fh hu2_fh hpt
    rw [integral_const_mul] at hadd; exact hadd
  have hmb := markovBiasTerm_le_sharp hM hH hG hP hroot hMono hIndep hMC hη0 hη θ₀ ht
  have hc2 :=
    integral_c2Fn_le (P_meas := P_meas) hM hH hG hP hroot hMono hIndep.measurable hη0 hη_drift θ₀ t
  have hu2 := integral_roundUpdate_plugged_le hM hH hG hP hIndep hMC hη0 hη_drift θ₀ hroot
    (by omega : barTau ≤ t)
  set dt := fedhsaMSE G o H η 1 θ₀ θ_star P_meas t
  have hdt0 : 0 ≤ dt := fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t
  have hpu0 : 0 ≤ pluggedUpdateConst := zero_le_one.trans one_le_pluggedUpdateConst
  have hτ_dt1 : L ^ 2 * α ^ 2 * dt ≤ (barTau : ℝ) * L ^ 2 * α ^ 2 * dt := by
    nlinarith only [hτ1_r, (by positivity : 0 ≤ L ^ 2 * α ^ 2 * dt)]
  have hτ_dt2 : 2 * driftLinearConst * L ^ 2 * α ^ 2 * dt ≤
      2 * driftLinearConst * (barTau : ℝ) * L ^ 2 * α ^ 2 * dt := by
    have hdl0 : 0 ≤ driftLinearConst := zero_le_one.trans one_le_driftLinearConst
    have hnn : 0 ≤ 2 * driftLinearConst * L ^ 2 * α ^ 2 * dt := by positivity
    nlinarith only [hτ1_r, hnn]
  have hα_s1 : L ^ 4 * α ^ 4 * σ ^ 2 ≤ α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono := by
    rw [le_div_iff₀ hμ0]
    have hα43 : α ^ 4 ≤ α ^ 3 := by
      simpa [pow_succ'] using mul_le_of_le_one_left (pow_nonneg hα0.le 3) hα1
    have h1 : L ^ 4 * α ^ 4 * σ ^ 2 * μ_mono ≤ L ^ 4 * α ^ 4 * σ ^ 2 :=
      mul_le_of_le_one_right (by positivity) hμ1
    have h2 : L ^ 4 * α ^ 4 * σ ^ 2 ≤ L ^ 4 * α ^ 3 * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα43 (by positivity)) (sq_nonneg σ)
    linarith only [h1, h2, show α ^ 3 * L ^ 4 * σ ^ 2 = L ^ 4 * α ^ 3 * σ ^ 2 by ring]
  have hτ_s2 : L ^ 2 * α ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) ≤
      (barTau : ℝ) * α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) := by
    have hnn : 0 ≤ L ^ 2 * α ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) := by
      positivity
    calc L ^ 2 * α ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))
        ≤ (barTau : ℝ) *
            (L ^ 2 * α ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
          nlinarith only [hτ1_r, hnn]
      _ = _ := by ring
  have hdl_sq : 2 * driftLinearConst ≤ 2 * driftLinearConst ^ 2 := by
    nlinarith only [one_le_driftLinearConst]
  have hdt_dl :=
    mul_le_mul_of_nonneg_right hdl_sq (by positivity : 0 ≤ (barTau : ℝ) * L ^ 2 * α ^ 2 * dt)
  have hu2' : α ^ 2 * ∫ ω, ‖gAvg ω‖ ^ 2 ∂P_meas ≤
      pluggedUpdateConst *
        ((barTau : ℝ) * L ^ 2 * α ^ 2 * dt + α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono +
          (barTau : ℝ) * α ^ 2 * L ^ 2 * σ ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) :=
    hu2.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hτ_dt1 hα_s1) hτ_s2) hpu0)
  have hnonneg_s2 : 0 ≤ 2 * driftLinearConst ^ 2 *
      ((barTau : ℝ) * α ^ 2 * L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
    have : 0 ≤ driftLinearConst ^ 2 := sq_nonneg _
    positivity
  have hαμ : 0 ≤ α * μ_mono * dt / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hα0.le hμ0.le) hdt0) zero_le_two
  rw [markovRecConst]
  dsimp only [gAvg, c2Fn] at herr_upd hc2 hu2'
  linarith only [herr_upd, hmb, hc2, hu2', hτ_dt2, hdt_dl, hnonneg_s2, hαμ,
    show dt + ((α * μ_mono) / 2 + markovBiasConst * ((barTau : ℝ) * L ^ 2 * α ^ 2)) * dt +
        (-(3 / 2 : ℝ) * (α * μ_mono) + 2 * driftLinearConst * L ^ 2 * α ^ 2) * dt =
      (1 - α * μ_mono / 2) * dt - (α * μ_mono * dt / 2) +
        markovBiasConst * ((barTau : ℝ) * L ^ 2 * α ^ 2 * dt) +
        2 * driftLinearConst * L ^ 2 * α ^ 2 * dt by ring,
    show (1 - α * μ_mono / 2 +
        (2 * driftLinearConst ^ 2 + pluggedUpdateConst + markovBiasConst) *
          (barTau : ℝ) * L ^ 2 * α ^ 2) * dt =
      (1 - α * μ_mono / 2) * dt +
        (2 * driftLinearConst ^ 2) * ((barTau : ℝ) * L ^ 2 * α ^ 2 * dt) +
        pluggedUpdateConst * ((barTau : ℝ) * L ^ 2 * α ^ 2 * dt) +
        markovBiasConst * ((barTau : ℝ) * L ^ 2 * α ^ 2 * dt) by ring,
    show (2 * driftLinearConst ^ 2 + pluggedUpdateConst + markovBiasConst) *
        ((barTau : ℝ) * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
          α ^ 3 * L ^ 4 / μ_mono) * σ ^ 2 =
      markovBiasConst * (L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono +
          (barTau : ℝ) * L ^ 2 * σ ^ 2 * α ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) +
        2 * driftLinearConst ^ 2 * α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono +
        2 * driftLinearConst ^ 2 *
          ((barTau : ℝ) * α ^ 2 * L ^ 2 * σ ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) +
        pluggedUpdateConst * (α ^ 3 * L ^ 4 * σ ^ 2 / μ_mono +
          (barTau : ℝ) * α ^ 2 * L ^ 2 * σ ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) by ring]

/-- Universal-constant existential version of Lemma 7 (`\label{theorem::markov}`, L1446–1453). -/
theorem exists_universal_lem_theorem_markov :
    ∃ C_bar C_rec : ℝ, 1 ≤ C_bar ∧ 1 ≤ C_rec ∧
      ∀ {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
        {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
        {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
        (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
        (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
        {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
        (_hMC : IsMarkovChainSampling hP o P_meas)
        {η : ℝ} (_hη0 : 0 < η)
        (_hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
          C_bar * (H : ℝ) * L ^ 2))
        (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
        (_ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t),
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t + 1) ≤
          (1 - effectiveStepSize H η 1 * μ_mono / 2 +
              C_rec * (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                L ^ 2 * effectiveStepSize H η 1 ^ 2) *
            fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
          C_rec *
            ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                effectiveStepSize H η 1 ^ 2 * L ^ 2 /
                ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
              effectiveStepSize H η 1 ^ 3 * L ^ 4 / μ_mono) *
            noiseParam hM σ_vec θ_star ^ 2 := by
  refine ⟨diffTauStepConst, markovRecConst, one_le_diffTauStepConst, one_le_markovRecConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
    hIndep hMC η hη0 hη θ₀ t ht
  exact lem_theorem_markov hM hH hG hP hroot hMono hIndep hMC hη0 hη θ₀ ht

end Lemma7

/-! ### 2. Main Markovian convergence theorem (Theorem 2) -/

section Theorem2

/-- Universal step-size constant $C' \ge 1$ in Theorem 2 (`\label{theorem::markov_mse}`, L385) and
Corollary 1 (`\label{coro::markov}`, L396). -/
noncomputable def markovStepConst : ℝ :=
  max diffTauStepConst (max (4 * markovRecConst) (8 * driftLinearConst))

theorem one_le_markovStepConst : 1 ≤ markovStepConst :=
  one_le_diffTauStepConst.trans (le_max_left _ _)

/-- Universal initial-error constant $C_{\mathrm{init}} = 8 e^3 \ge 1$ in Theorem 2
(`\label{theorem::markov_mse}`, Eq. (8)). -/
noncomputable def markovInitConst : ℝ := 8 * Real.exp 3

theorem one_le_markovInitConst : 1 ≤ markovInitConst := by
  rw [markovInitConst]
  have he : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  linarith only [he]

/-- Universal Markovian noise-floor constant $C_{\mathrm{MSE}} = 4 C_{\mathrm{rec}} \ge 1$ in
Theorem 2 (`\label{theorem::markov_mse}`, Eq. (8)). -/
noncomputable def markovMSEConst : ℝ := 4 * markovRecConst

theorem one_le_markovMSEConst : 1 ≤ markovMSEConst := by
  rw [markovMSEConst]; linarith only [one_le_markovRecConst]

/-- Theorem 2 (Main Result, L384–392, proof
L1470–1519): under Working Assumptions 1–4 and $\bar G(\theta^\star) = 0$, with $\alpha_g = 1$
and $0 < \eta \le \frac{\mu}{C' \bar\tau L^2 H}$, for every round $T \ge 2\bar\tau$,
$d_T \le \exp(-\frac{\mu}{4}\alpha T) C_{\mathrm{init}} (\|\bar\theta^{(0)} - \theta^\star\|_2^2
+ \sigma^2) + C_{\mathrm{MSE}} (\frac{\bar\tau \alpha L^2}{\mu M H (1 - \rho)} +
\frac{\alpha^2 L^4}{\mu^2}) \sigma^2$. -/
theorem theorem_markov_mse {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ μ_mono / (markovStepConst *
      (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hT : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ T) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
      Real.exp (-(μ_mono / 4) * effectiveStepSize H η 1 * (T : ℝ)) *
          markovInitConst * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2) +
        markovMSEConst *
          ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
              effectiveStepSize H η 1 * L ^ 2 /
              (μ_mono * (M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
            effectiveStepSize H η 1 ^ 2 * L ^ 4 / μ_mono ^ 2) *
          noiseParam hM σ_vec θ_star ^ 2 := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  have hL1 : 1 ≤ L := hG.one_le_L
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hμ1 : μ_mono ≤ 1 := hMono.mu_le_one
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, hα_mul, hτL2α, hα1, _, hτα, _⟩ := stepSize_props hH hL1 one_le_markovStepConst
    hμ1 barTau hη0 (hη.trans_eq (by ring))
  set α := effectiveStepSize H η 1; set σ := noiseParam hM σ_vec θ_star
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hτ1_r : (1 : ℝ) ≤ barTau := by exact_mod_cast hτ1
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hdt_step0 : 0 < diffTauStepConst := zero_lt_one.trans_le one_le_diffTauStepConst
  have hmrec0 : 0 < markovRecConst := zero_lt_one.trans_le one_le_markovRecConst
  have hdl0 : 0 ≤ driftLinearConst := zero_le_one.trans one_le_driftLinearConst
  have hη_lem5 : η ≤ 1 / ((barTau : ℝ) * diffTauStepConst * (H : ℝ) * L ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < (barTau : ℝ) * diffTauStepConst * (H : ℝ) * L ^ 2)]
    have h1 : η * ((barTau : ℝ) * diffTauStepConst * (H : ℝ) * L ^ 2) =
        diffTauStepConst * ((barTau : ℝ) * L ^ 2 * α) := by
      dsimp only [α]; rw [effectiveStepSize_apply]; ring
    have hnn : 0 ≤ (barTau : ℝ) * L ^ 2 * α := by positivity
    have h2 : diffTauStepConst * ((barTau : ℝ) * L ^ 2 * α) ≤
        markovStepConst * ((barTau : ℝ) * L ^ 2 * α) :=
      mul_le_mul_of_nonneg_right
        (le_max_left diffTauStepConst (max (4 * markovRecConst) (8 * driftLinearConst))) hnn
    linarith only [h1, h2, hα_mul,
      show (barTau : ℝ) * markovStepConst * L ^ 2 * α =
        markovStepConst * ((barTau : ℝ) * L ^ 2 * α) by ring]
  have hrec_step : markovRecConst * (barTau : ℝ) * L ^ 2 * α ^ 2 ≤ α * μ_mono / 4 := by
    have hη_rec := hη.trans (div_le_div_of_nonneg_left hμ0.le
      (by positivity : 0 < (4 * markovRecConst) * (barTau : ℝ) * L ^ 2 * (H : ℝ))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right diffTauStepConst _)) hτ_pos.le) (by positivity))
        hH_pos.le))
    have hmul := (le_div_iff₀ (by positivity :
      0 < 4 * markovRecConst * (barTau : ℝ) * L ^ 2 * (H : ℝ))).mp hη_rec
    have heq : 4 * (markovRecConst * (barTau : ℝ) * L ^ 2 * α) =
        η * (4 * markovRecConst * (barTau : ℝ) * L ^ 2 * (H : ℝ)) := by
      dsimp only [α]; rw [effectiveStepSize_apply]; ring
    have hlin : 4 * (markovRecConst * (barTau : ℝ) * L ^ 2 * α) ≤ μ_mono := heq ▸ hmul
    nlinarith only [hlin, hα0]
  set r : ℝ := 1 - α * μ_mono / 4
  have hr_nn : 0 ≤ r := by
    dsimp only [r]; nlinarith only [hα0, hα1, hμ0, hμ1]
  let E : ℝ := markovRecConst *
    ((barTau : ℝ) * α ^ 2 * L ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
      α ^ 3 * L ^ 4 / μ_mono) * σ ^ 2
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have honestep : ∀ t : ℕ, 2 * barTau ≤ t →
      fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t + 1) ≤
        r * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + E := fun t ht ↦ by
    have h7 := lem_theorem_markov hM hH hG hP hroot hMono hIndep hMC hη0 hη_lem5 θ₀ ht
    have hdt0 := fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t
    have hmul := mul_le_mul_of_nonneg_right hrec_step hdt0
    dsimp only [r, E]; linarith only [h7, hmul,
      show (1 - α * μ_mono / 2 + markovRecConst * (barTau : ℝ) * L ^ 2 * α ^ 2) *
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas t =
        (1 - α * μ_mono / 4) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
          (markovRecConst * (barTau : ℝ) * L ^ 2 * α ^ 2 *
              fedhsaMSE G o H η 1 θ₀ θ_star P_meas t -
            α * μ_mono / 4 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t) by ring]
  have hunroll : ∀ k : ℕ, fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau + k) ≤
      r ^ k * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau) +
        E * ∑ j ∈ range k, r ^ j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h1 := honestep (2 * barTau + k) (Nat.le_add_right _ k)
      have h2 := mul_le_mul_of_nonneg_left ih hr_nn
      have hgeom : r * (E * ∑ j ∈ range k, r ^ j) + E = E * ∑ j ∈ range (k + 1), r ^ j := by
        rw [sum_range_succ' (fun j ↦ r ^ j) k, pow_zero, mul_add, mul_one, ← mul_assoc,
          mul_comm r E, mul_assoc, mul_sum]
        exact congrArg (· + E) (congrArg (E * ·)
          (sum_congr rfl fun j _ ↦ (pow_succ' r j).symm))
      rw [← Nat.add_assoc]
      calc fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau + k + 1)
          ≤ r * (r ^ k * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau) +
              E * ∑ j ∈ range k, r ^ j) + E := by linarith only [h1, h2]
        _ = r ^ (k + 1) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau) +
              (r * (E * ∑ j ∈ range k, r ^ j) + E) := by rw [pow_succ']; ring
        _ = _ := by rw [hgeom]
  have hinit_bd : fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau) ≤
      8 * Real.exp 2 * (‖θ₀ - θ_star‖ ^ 2 + σ ^ 2) := by
    have hstep_ge : 8 * driftLinearConst ≤ markovStepConst :=
      (le_max_right (4 * markovRecConst) (8 * driftLinearConst)).trans (le_max_right _ _)
    have hmul_dl : 8 * (driftLinearConst * (barTau : ℝ) * L ^ 2 * α) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hstep_ge (by positivity : 0 ≤ (barTau : ℝ) * L ^ 2 * α)
      linarith only [h1, hα_mul,
        show (8 * driftLinearConst) * ((barTau : ℝ) * L ^ 2 * α) =
          8 * (driftLinearConst * (barTau : ℝ) * L ^ 2 * α) by ring,
        show markovStepConst * ((barTau : ℝ) * L ^ 2 * α) =
          (barTau : ℝ) * markovStepConst * L ^ 2 * α by ring]
    have hL12 : L ≤ L ^ 2 := by nlinarith only [hL1]
    have hL2α_le : α * L ≤ L ^ 2 * α := by nlinarith only [hL12, hα0]
    have hL2_tau : L ^ 2 * α ≤ (barTau : ℝ) * L ^ 2 * α := by
      nlinarith only [hτ1_r, (by positivity : 0 ≤ L ^ 2 * α)]
    have hα_drift : driftLinearConst * (α * L) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (hL2α_le.trans hL2_tau) hdl0
      have hnn : 0 ≤ driftLinearConst * ((barTau : ℝ) * L ^ 2 * α) := by positivity
      linarith only [hmul_dl, h1, hnn,
        show driftLinearConst * ((barTau : ℝ) * L ^ 2 * α) =
          driftLinearConst * (barTau : ℝ) * L ^ 2 * α by ring]
    have hα_K : 2 * ((2 * barTau : ℕ) : ℝ) * (α * L) ≤ 1 := by
      push_cast
      have h1 := mul_le_mul_of_nonneg_left hL2α_le hτ_pos.le
      have h2 := mul_le_mul_of_nonneg_right (one_le_driftLinearConst)
        (by positivity : 0 ≤ (barTau : ℝ) * (L ^ 2 * α))
      have h3 : (barTau : ℝ) * (α * L) ≤ driftLinearConst * ((barTau : ℝ) * (L ^ 2 * α)) :=
        h1.trans ((one_mul _).symm.trans_le h2)
      have hnn : 0 ≤ driftLinearConst * (barTau : ℝ) * L ^ 2 * α := by positivity
      linarith only [hmul_dl, h3, hnn,
        show 2 * (2 * (barTau : ℝ)) * (α * L) = 4 * ((barTau : ℝ) * (α * L)) by ring,
        show driftLinearConst * ((barTau : ℝ) * (L ^ 2 * α)) =
          driftLinearConst * (barTau : ℝ) * L ^ 2 * α by ring]
    exact fedhsaMSE_le_of_step_bound hM hH hG hIndep.measurable P_meas hη0.le hα_drift hα_K
      θ₀ θ_star (le_refl (2 * barTau))
  let k := T - 2 * barTau
  have hk_add : 2 * barTau + k = T := Nat.add_sub_of_le hT
  have hexp_term : r ^ k * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau) ≤
      Real.exp (-(μ_mono / 4) * α * (T : ℝ)) * markovInitConst * (‖θ₀ - θ_star‖ ^ 2 + σ ^ 2) := by
    have hr_exp : r ≤ Real.exp (-(α * μ_mono / 4)) := by
      dsimp only [r]; linarith only [Real.add_one_le_exp (-(α * μ_mono / 4))]
    have hT_r : (k : ℝ) = (T : ℝ) - 2 * (barTau : ℝ) := by
      dsimp only [k]; rw [Nat.cast_sub hT]; push_cast; ring
    have hmul_pow : r ^ k ≤ Real.exp (-(μ_mono / 4) * α * (T : ℝ)) * Real.exp 1 := by
      calc r ^ k
          ≤ (Real.exp (-(α * μ_mono / 4))) ^ k := pow_le_pow_left₀ hr_nn hr_exp k
        _ = Real.exp ((k : ℝ) * (-(α * μ_mono / 4))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(μ_mono / 4) * α * (T : ℝ) + μ_mono * (barTau : ℝ) * α / 2) := by
            congr 1; rw [hT_r]; ring
        _ = Real.exp (-(μ_mono / 4) * α * (T : ℝ)) * Real.exp (μ_mono * (barTau : ℝ) * α / 2) :=
            Real.exp_add _ _
        _ ≤ Real.exp (-(μ_mono / 4) * α * (T : ℝ)) * Real.exp 1 := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            have : μ_mono * (barTau : ℝ) * α ≤ 1 := by nlinarith only [hτα, hμ1, hμ0.le]
            linarith only [this]
    have hpow_le := mul_le_mul hmul_pow hinit_bd
      (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas (2 * barTau)) (by positivity)
    refine hpow_le.trans_eq ?_
    rw [markovInitConst, show Real.exp 3 = Real.exp 2 * Real.exp 1 by
      rw [← Real.exp_add]; norm_num]
    ring
  have hnoise_term : E * ∑ j ∈ range k, r ^ j ≤
      markovMSEConst *
        ((barTau : ℝ) * α * L ^ 2 / (μ_mono * (M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
          α ^ 2 * L ^ 4 / μ_mono ^ 2) * σ ^ 2 := by
    have hsum_le : ∑ j ∈ range k, r ^ j ≤ 4 / (α * μ_mono) := by
      have hid := mul_sum_one_sub_pow (α * μ_mono / 4) k
      have hpow_nn : 0 ≤ (1 - α * μ_mono / 4) ^ k := pow_nonneg hr_nn k
      rw [le_div_iff₀ (mul_pos hα0 hμ0)]
      dsimp only [r]
      linarith only [hid, hpow_nn,
        show (∑ j ∈ range k, (1 - α * μ_mono / 4) ^ j) * (α * μ_mono) =
          4 * ((α * μ_mono / 4) * ∑ j ∈ range k, (1 - α * μ_mono / 4) ^ j) by ring]
    calc E * ∑ j ∈ range k, r ^ j
        ≤ E * (4 / (α * μ_mono)) := mul_le_mul_of_nonneg_left hsum_le hE_nn
      _ = _ := by
          dsimp only [E]; rw [markovMSEConst]
          field_simp [hα0.ne', hμ0.ne', hMH_pos.ne', h1ρ.ne']
  calc fedhsaMSE G o H η 1 θ₀ θ_star P_meas T
      = fedhsaMSE G o H η 1 θ₀ θ_star P_meas (2 * barTau + k) := by rw [hk_add]
    _ ≤ _ := (hunroll k).trans (add_le_add hexp_term hnoise_term)

/-- Universal-constant existential version of Theorem 2 (`\label{theorem::markov_mse}`,
L384–392). -/
theorem exists_universal_theorem_markov_mse :
    ∃ C' C_init C_noise : ℝ, 1 ≤ C' ∧ 1 ≤ C_init ∧ 1 ≤ C_noise ∧
      ∀ {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
        {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
        {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
        (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
        (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
        {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
        (_hMC : IsMarkovChainSampling hP o P_meas)
        {η : ℝ} (_hη0 : 0 < η)
        (_hη : η ≤ μ_mono / (C' *
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 * (H : ℝ)))
        (θ₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
        (_hT : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ T),
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
          Real.exp (-(μ_mono / 4) * effectiveStepSize H η 1 * (T : ℝ)) *
              C_init * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2) +
            C_noise *
              ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                  effectiveStepSize H η 1 * L ^ 2 /
                  (μ_mono * (M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
                effectiveStepSize H η 1 ^ 2 * L ^ 4 / μ_mono ^ 2) *
              noiseParam hM σ_vec θ_star ^ 2 := by
  refine ⟨markovStepConst, markovInitConst, markovMSEConst,
    one_le_markovStepConst, one_le_markovInitConst, one_le_markovMSEConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
    hIndep hMC η hη0 hη θ₀ T hT
  exact theorem_markov_mse hM hH hG hP hroot hMono hIndep hMC hη0 hη θ₀ hT

end Theorem2

/-! ### 3. Linear speedup corollary and joint witness instantiations -/

section Corollary1

/-- Universal corollary constant $C_{\mathrm{coro}} = C_{\mathrm{init}} + 20 C_{\mathrm{MSE}} \ge 1$
in Corollary 1 (`\label{coro::markov}`, Eq. (9)). -/
noncomputable def markovCoroConst : ℝ := markovInitConst + 20 * markovMSEConst

theorem one_le_markovCoroConst : 1 ≤ markovCoroConst := by
  rw [markovCoroConst]; linarith only [one_le_markovInitConst, one_le_markovMSEConst]

/-- Corollary 1 (Linear Speedup, L395–400): under the conditions of
Theorem 2, choosing $\eta = \frac{4 \log(M H T)}{\mu H T}$ and
$T \ge \frac{L^2}{\mu^2} \max\{4 C' \bar\tau \log(M H T), \frac{M H (1 - \rho)}{\bar\tau}\}$
with $T \ge \max\{2, 2\bar\tau\}$ and $1 \le \bar\tau$ ensures
$d_T \le C_{\mathrm{coro}} \log^2(M H T) (\|\bar\theta^{(0)} - \theta^\star\|_2^2 +
\frac{\bar\tau L^2 \sigma^2}{\mu^2(1 - \rho)}) \frac{1}{M H T}$, exhibiting an $M$-fold linear
speedup in sample complexity $M H T$. -/
theorem coro_markov {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    (hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} {T : ℕ} (hT2 : 2 ≤ T)
    (hη_eq : η = 4 * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) / (μ_mono * (H : ℝ) * (T : ℝ)))
    (hτ1 : 1 ≤ hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2))
    (hT : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ T)
    (hT_max : (L ^ 2 / μ_mono ^ 2) *
      max (4 * markovStepConst *
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
          Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)))
        ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM) /
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ)) ≤ (T : ℝ))
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
      markovCoroConst * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
        (‖θ₀ - θ_star‖ ^ 2 +
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
            L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            (μ_mono ^ 2 * (1 - hP.maxMixingRate hM))) /
        ((M : ℝ) * (H : ℝ) * (T : ℝ)) := by
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  set ρ := hP.maxMixingRate hM
  set σ := noiseParam hM σ_vec θ_star
  set K : ℝ := (M : ℝ) * (H : ℝ) * (T : ℝ)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hT2_r : (2 : ℝ) ≤ T := by exact_mod_cast hT2
  have hMH1 : (1 : ℝ) ≤ (M : ℝ) * (H : ℝ) := by nlinarith only [hM1, hH1]
  have hK2 : 2 ≤ K := by dsimp only [K]; nlinarith only [hMH1, hT2_r]
  have hK_pos : 0 < K := by linarith only [hK2]
  have hM_pos : (0 : ℝ) < M := by positivity
  have hH_pos : (0 : ℝ) < H := by positivity
  have hT_pos : (0 : ℝ) < T := by positivity
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hτ1_r : (1 : ℝ) ≤ barTau := by exact_mod_cast hτ1
  have hL1 : 1 ≤ L := hG.one_le_L
  have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hμ1 : μ_mono ≤ 1 := hMono.mu_le_one
  have hstep0 : 0 < markovStepConst := zero_lt_one.trans_le one_le_markovStepConst
  have hstep2 : 2 ≤ markovStepConst := by
    have h8 : 8 ≤ 8 * driftLinearConst := by nlinarith only [one_le_driftLinearConst]
    exact (by norm_num : (2 : ℝ) ≤ 8).trans
      (h8.trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hρ_mem := hP.maxMixingRate_mem_Ioo hM
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_mem.2
  have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith only [hρ_mem.1]
  obtain ⟨hlog2, hexp4⟩ := half_le_log_two_and_exp_one_le_four
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log K := hlog2.trans (Real.log_le_log (by norm_num) hK2)
  have hlog_pos : 0 < Real.log K := lt_of_lt_of_le (by norm_num) hlog_ge_half
  have hη0 : 0 < η := by rw [hη_eq]; positivity
  have hT_branch1 :
      4 * markovStepConst * (barTau : ℝ) * Real.log K ≤ (T : ℝ) * (μ_mono ^ 2 / L ^ 2) := by
    have h := (le_max_left (4 * markovStepConst * (barTau : ℝ) * Real.log K)
      ((M : ℝ) * (H : ℝ) * (1 - ρ) / (barTau : ℝ)))
    have hmul := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L ^ 2 / μ_mono ^ 2)).trans hT_max
    rw [← le_div_iff₀' (by positivity : 0 < L ^ 2 / μ_mono ^ 2)] at hmul
    exact hmul.trans_eq (by field_simp [hL1, hμ0.ne'])
  have hT_branch2 :
      (M : ℝ) * (H : ℝ) * (1 - ρ) / (barTau : ℝ) ≤ (T : ℝ) * (μ_mono ^ 2 / L ^ 2) := by
    have h := (le_max_right (4 * markovStepConst * (barTau : ℝ) * Real.log K)
      ((M : ℝ) * (H : ℝ) * (1 - ρ) / (barTau : ℝ)))
    have hmul := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L ^ 2 / μ_mono ^ 2)).trans hT_max
    rw [← le_div_iff₀' (by positivity : 0 < L ^ 2 / μ_mono ^ 2)] at hmul
    exact hmul.trans_eq (by field_simp [hL1, hμ0.ne'])
  have hη_le : η ≤ μ_mono / (markovStepConst * (barTau : ℝ) * L ^ 2 * (H : ℝ)) := by
    rw [hη_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hT_branch1 (by positivity : 0 ≤ L ^ 2 * (H : ℝ))
    calc 4 * Real.log K * (markovStepConst * (barTau : ℝ) * L ^ 2 * (H : ℝ))
        = (L ^ 2 * (H : ℝ)) * (4 * markovStepConst * (barTau : ℝ) * Real.log K) := by ring
      _ ≤ (L ^ 2 * (H : ℝ)) * ((T : ℝ) * (μ_mono ^ 2 / L ^ 2)) := hmul
      _ = μ_mono * (μ_mono * (H : ℝ) * (T : ℝ)) := by
          have hL0 : L ≠ 0 := (zero_lt_one.trans_le hL1).ne'
          field_simp [hL0]
  have hthm := theorem_markov_mse hM hH hG hP hroot hMono hIndep hMC hη0 hη_le θ₀ hT
  have hT_ge4 : 4 ≤ (T : ℝ) := by
    have hμL_le1 : μ_mono ^ 2 / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (pow_le_one₀ hμ0.le hμ1).trans hL2_ge1
    have hT_ge_b1 : 4 * markovStepConst * (barTau : ℝ) * Real.log K ≤ (T : ℝ) :=
      hT_branch1.trans (mul_le_of_le_one_right hT_pos.le hμL_le1)
    have h4m : (8 : ℝ) ≤ 4 * markovStepConst := by linarith only [hstep2]
    have hτlog : (1 / 2 : ℝ) ≤ (barTau : ℝ) * Real.log K :=
      (by norm_num : (1 / 2 : ℝ) = 1 * (1 / 2)).le.trans
        (mul_le_mul hτ1_r hlog_ge_half (by norm_num) hτ_pos.le)
    have h4 : (4 : ℝ) ≤ 4 * markovStepConst * (barTau : ℝ) * Real.log K := calc
      (4 : ℝ) = 8 * (1 / 2) := by norm_num
      _ ≤ (4 * markovStepConst) * ((barTau : ℝ) * Real.log K) :=
          mul_le_mul h4m hτlog (by norm_num) (by linarith only [h4m])
      _ = 4 * markovStepConst * (barTau : ℝ) * Real.log K := by ring
    linarith only [h4, hT_ge_b1]
  have hK_ge_exp : Real.exp 1 ≤ K :=
    hexp4.trans (by dsimp only [K]; nlinarith only [hMH1, hT_ge4])
  have hlog1 : 1 ≤ Real.log K := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hK_ge_exp
  have hlog_sq : Real.log K ≤ Real.log K ^ 2 := by nlinarith only [hlog1]
  have h1_log_sq : 1 ≤ Real.log K ^ 2 := hlog1.trans hlog_sq
  set α := effectiveStepSize H η 1
  have hα_eq : α = 4 * Real.log K / (μ_mono * (T : ℝ)) := by
    dsimp only [α]; rw [effectiveStepSize_apply, mul_one, hη_eq]
    field_simp [hH_pos.ne', hμ0.ne', hT_pos.ne']
  have hexp_eq : Real.exp (-(μ_mono / 4) * α * (T : ℝ)) = 1 / K := by
    have he : -(μ_mono / 4) * α * (T : ℝ) = -Real.log K := by
      rw [hα_eq]; field_simp [hμ0.ne', hT_pos.ne']
    rw [he, Real.exp_neg, Real.exp_log hK_pos, one_div]
  have hσ_le : σ ^ 2 ≤ (barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ)) := by
    have hnum : μ_mono ^ 2 * (1 - ρ) ≤ (barTau : ℝ) * L ^ 2 := by
      have h1 : μ_mono ^ 2 * (1 - ρ) ≤ 1 := by
        nlinarith only [(pow_le_one₀ hμ0.le hμ1 : μ_mono ^ 2 ≤ 1), h1ρ, h1ρ_le1]
      have h2 : 1 ≤ (barTau : ℝ) * L ^ 2 := by nlinarith only [hτ1_r, hL2_ge1]
      linarith only [h1, h2]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hnum (sq_nonneg σ)).trans_eq (by ring)
  set F_err : ℝ := ‖θ₀ - θ_star‖ ^ 2 + (barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))
  have hF_nn : 0 ≤ F_err := by dsimp only [F_err]; positivity
  have hT_init : Real.exp (-(μ_mono / 4) * α * (T : ℝ)) * markovInitConst *
        (‖θ₀ - θ_star‖ ^ 2 + σ ^ 2) ≤
      markovInitConst * Real.log K ^ 2 * F_err / K := by
    rw [hexp_eq]
    have h1 : (1 / K) * markovInitConst * (‖θ₀ - θ_star‖ ^ 2 + σ ^ 2) ≤
        (1 / K) * markovInitConst * F_err :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hσ_le)
        (mul_nonneg (by positivity) (zero_le_one.trans one_le_markovInitConst))
    have h2 : (1 / K) * markovInitConst * F_err ≤
        (1 / K) * markovInitConst * (Real.log K ^ 2 * F_err) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hF_nn h1_log_sq)
        (mul_nonneg (by positivity) (zero_le_one.trans one_le_markovInitConst))
    exact (h1.trans h2).trans_eq (by ring)
  have hT_n1 : markovMSEConst * ((barTau : ℝ) * α * L ^ 2 /
        (μ_mono * (M : ℝ) * (H : ℝ) * (1 - ρ))) * σ ^ 2 ≤
      4 * markovMSEConst * Real.log K ^ 2 * F_err / K := by
    have hmse0 : 0 ≤ markovMSEConst := zero_le_one.trans one_le_markovMSEConst
    have h_eq : markovMSEConst * ((barTau : ℝ) * α * L ^ 2 /
          (μ_mono * (M : ℝ) * (H : ℝ) * (1 - ρ))) * σ ^ 2 =
        4 * markovMSEConst * Real.log K *
          ((barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) / K := by
      rw [hα_eq]; dsimp only [K]
      field_simp [hM_pos.ne', hH_pos.ne', hT_pos.ne', hμ0.ne', h1ρ.ne']
    rw [h_eq]
    have hnum_le : 4 * markovMSEConst * Real.log K *
          ((barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) ≤
        4 * markovMSEConst * Real.log K ^ 2 * F_err := by
      have h_le1 : Real.log K * ((barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) ≤
          Real.log K ^ 2 * F_err :=
        mul_le_mul hlog_sq (le_add_of_nonneg_left (sq_nonneg _)) (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left h_le1 (by positivity : 0 ≤ 4 * markovMSEConst)
      linarith only [this]
    exact div_le_div_of_nonneg_right hnum_le hK_pos.le
  have hT_n2 : markovMSEConst * (α ^ 2 * L ^ 4 / μ_mono ^ 2) * σ ^ 2 ≤
      16 * markovMSEConst * Real.log K ^ 2 * F_err / K := by
    have hmse0 : 0 ≤ markovMSEConst := zero_le_one.trans one_le_markovMSEConst
    have hL2_T : L ^ 2 / (μ_mono ^ 2 * (T : ℝ)) ≤ (barTau : ℝ) / ((M : ℝ) * (H : ℝ) * (1 - ρ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hT_branch2 (by positivity : 0 ≤ (barTau : ℝ) * L ^ 2)
      calc L ^ 2 * ((M : ℝ) * (H : ℝ) * (1 - ρ))
          = ((barTau : ℝ) * L ^ 2) * ((M : ℝ) * (H : ℝ) * (1 - ρ) / (barTau : ℝ)) := by
            field_simp [hτ_pos.ne']
        _ ≤ ((barTau : ℝ) * L ^ 2) * ((T : ℝ) * (μ_mono ^ 2 / L ^ 2)) := hmul
        _ = (barTau : ℝ) * (μ_mono ^ 2 * (T : ℝ)) := by
            have hL0 : L ≠ 0 := (zero_lt_one.trans_le hL1).ne'
            field_simp [hL0]
    have h_eq : markovMSEConst * (α ^ 2 * L ^ 4 / μ_mono ^ 2) * σ ^ 2 =
        16 * markovMSEConst * Real.log K ^ 2 *
          ((L ^ 2 / (μ_mono ^ 2 * (T : ℝ))) * (L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (T : ℝ)))) := by
      rw [hα_eq]; field_simp [hμ0.ne', hT_pos.ne']; ring
    have h_prod : (L ^ 2 / (μ_mono ^ 2 * (T : ℝ))) * (L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (T : ℝ))) ≤
        F_err / K := by
      have h1 := mul_le_mul_of_nonneg_right hL2_T (by positivity :
        0 ≤ L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (T : ℝ)))
      have h2 : ((barTau : ℝ) / ((M : ℝ) * (H : ℝ) * (1 - ρ))) *
            (L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (T : ℝ))) =
          ((barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) / K := by
        dsimp only [K]; field_simp [hM_pos.ne', hH_pos.ne', hT_pos.ne', hμ0.ne', h1ρ.ne']
      exact (h1.trans_eq h2).trans (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left (sq_nonneg _)) hK_pos.le)
    calc markovMSEConst * (α ^ 2 * L ^ 4 / μ_mono ^ 2) * σ ^ 2
        ≤ 16 * markovMSEConst * Real.log K ^ 2 * (F_err / K) := by
          rw [h_eq]; exact mul_le_mul_of_nonneg_left h_prod (by positivity)
      _ = _ := by ring
  have hsplit : markovMSEConst * ((barTau : ℝ) * α * L ^ 2 /
          (μ_mono * (M : ℝ) * (H : ℝ) * (1 - ρ)) + α ^ 2 * L ^ 4 / μ_mono ^ 2) * σ ^ 2 =
      markovMSEConst * ((barTau : ℝ) * α * L ^ 2 /
          (μ_mono * (M : ℝ) * (H : ℝ) * (1 - ρ))) * σ ^ 2 +
        markovMSEConst * (α ^ 2 * L ^ 4 / μ_mono ^ 2) * σ ^ 2 := by ring
  rw [markovCoroConst]
  dsimp only [F_err, K] at hT_init hT_n1 hT_n2
  linarith only [hthm, hsplit, hT_init, hT_n1, hT_n2,
    show (markovInitConst + 20 * markovMSEConst) * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
        (‖θ₀ - θ_star‖ ^ 2 + (barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) /
        ((M : ℝ) * (H : ℝ) * (T : ℝ)) =
      markovInitConst * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
          (‖θ₀ - θ_star‖ ^ 2 + (barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) /
          ((M : ℝ) * (H : ℝ) * (T : ℝ)) +
        4 * markovMSEConst * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
          (‖θ₀ - θ_star‖ ^ 2 + (barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) /
          ((M : ℝ) * (H : ℝ) * (T : ℝ)) +
        16 * markovMSEConst * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
          (‖θ₀ - θ_star‖ ^ 2 + (barTau : ℝ) * L ^ 2 * σ ^ 2 / (μ_mono ^ 2 * (1 - ρ))) /
          ((M : ℝ) * (H : ℝ) * (T : ℝ)) by ring]

/-- Universal-constant existential version of Corollary 1 (`\label{coro::markov}`, L395–400). -/
theorem exists_universal_coro_markov :
    ∃ C' C_coro : ℝ, 1 ≤ C' ∧ 1 ≤ C_coro ∧
      ∀ {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
        {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
        {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
        (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
        (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
        {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
        (_hMC : IsMarkovChainSampling hP o P_meas)
        {η : ℝ} {T : ℕ} (_hT2 : 2 ≤ T)
        (_hη_eq : η = 4 * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) / (μ_mono * (H : ℝ) * (T : ℝ)))
        (_hτ1 : 1 ≤ hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2))
        (_hT : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ T)
        (_hT_max : (L ^ 2 / μ_mono ^ 2) *
          max (4 * C' *
              (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
              Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)))
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM) /
              (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ)) ≤ (T : ℝ))
        (θ₀ : EuclideanSpace ℝ (Fin d)),
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
          C_coro * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
            (‖θ₀ - θ_star‖ ^ 2 +
              (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
                (μ_mono ^ 2 * (1 - hP.maxMixingRate hM))) /
            ((M : ℝ) * (H : ℝ) * (T : ℝ)) := by
  refine ⟨markovStepConst, markovCoroConst, one_le_markovStepConst, one_le_markovCoroConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
    hIndep hMC η T hT2 hη_eq hτ1 hT hT_max θ₀
  exact coro_markov hM hH hG hP hroot hMono hIndep hMC hT2 hη_eq hτ1 hT hT_max θ₀

/-- Joint universal-constant formulation of Theorem 2 and Corollary 1 sharing the same step-size
constant $C' \ge 1$. -/
theorem exists_universal_theorem_and_coro_markov :
    ∃ C' C_init C_noise C_coro : ℝ, 1 ≤ C' ∧ 1 ≤ C_init ∧ 1 ≤ C_noise ∧ 1 ≤ C_coro ∧
      (∀ {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
          [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
          {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (_hH : 0 < H)
          {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
          {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
          {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
          {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
          (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
          (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
          {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
          (_hMC : IsMarkovChainSampling hP o P_meas)
          {η : ℝ} (_hη0 : 0 < η)
          (_hη : η ≤ μ_mono / (C' *
            (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 * (H : ℝ)))
          (θ₀ : EuclideanSpace ℝ (Fin d)) {T : ℕ}
          (_hT : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ T),
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
            Real.exp (-(μ_mono / 4) * effectiveStepSize H η 1 * (T : ℝ)) *
                C_init * (‖θ₀ - θ_star‖ ^ 2 + noiseParam hM σ_vec θ_star ^ 2) +
              C_noise *
                ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                    effectiveStepSize H η 1 * L ^ 2 /
                    (μ_mono * (M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)) +
                  effectiveStepSize H η 1 ^ 2 * L ^ 4 / μ_mono ^ 2) *
                noiseParam hM σ_vec θ_star ^ 2) ∧
      (∀ {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
          [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
          {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (_hH : 0 < H)
          {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
          {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
          {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
          {θ_star : EuclideanSpace ℝ (Fin d)} {μ_mono : ℝ}
          (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
          (_hMono : IsOnePointStronglyMonotone (avgTrueOp G hP.stationaryDist) θ_star μ_mono)
          {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
          (_hMC : IsMarkovChainSampling hP o P_meas)
          {η : ℝ} {T : ℕ} (_hT2 : 2 ≤ T)
          (_hη_eq : η = 4 * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) / (μ_mono * (H : ℝ) * (T : ℝ)))
          (_hτ1 : 1 ≤ hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2))
          (_hT : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ T)
          (_hT_max : (L ^ 2 / μ_mono ^ 2) *
            max (4 * C' *
                (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)))
              ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM) /
                (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ)) ≤ (T : ℝ))
          (θ₀ : EuclideanSpace ℝ (Fin d)),
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas T ≤
            C_coro * Real.log ((M : ℝ) * (H : ℝ) * (T : ℝ)) ^ 2 *
              (‖θ₀ - θ_star‖ ^ 2 +
                (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                  L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
                  (μ_mono ^ 2 * (1 - hP.maxMixingRate hM))) /
              ((M : ℝ) * (H : ℝ) * (T : ℝ))) := by
  refine ⟨markovStepConst, markovInitConst, markovMSEConst, markovCoroConst,
    one_le_markovStepConst, one_le_markovInitConst, one_le_markovMSEConst, one_le_markovCoroConst,
    ?_, ?_⟩
  · intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
      hIndep hMC η hη0 hη θ₀ T hT
    exact theorem_markov_mse hM hH hG hP hroot hMono hIndep hMC hη0 hη θ₀ hT
  · intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
      hIndep hMC η T hT2 hη_eq hτ1 hT hT_max θ₀
    exact coro_markov hM hH hG hP hroot hMono hIndep hMC hT2 hη_eq hτ1 hT hT_max θ₀

/-- Concrete non-vacuous instantiation of Theorem 2 (`theorem_markov_mse`) on the heterogeneous
2-agent 2D non-stationary Markovian `FedHSA` witness. -/
theorem witness_theorem_markov_mse :
    ∃ (T : ℕ) (η : ℝ), 2 ≤ T ∧ 0 < η ∧
      2 * witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) ≤ T ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin 2),
        fedhsaMSE witnessOp witnessObs 2 η 1 θ₀ 0 witnessMarkovMeasure T ≤
          Real.exp (-(1 / 4 : ℝ) * effectiveStepSize 2 η 1 * (T : ℝ)) *
              markovInitConst * (‖θ₀‖ ^ 2 + 9) +
            markovMSEConst *
              ((witnessTransition_isIrreducibleAperiodic.slowestMixingTime (by decide : 0 < 2)
                  (effectiveStepSize 2 η 1 ^ 2) : ℝ) *
                  effectiveStepSize 2 η 1 /
                  (4 * (1 - witnessTransition_isIrreducibleAperiodic.maxMixingRate
                    (by decide : 0 < 2))) +
                effectiveStepSize 2 η 1 ^ 2) * 9 := by
  obtain ⟨T, η, hT2, hη0, _, _, h2τ, _, hη⟩ := exists_markov_coro_horizon one_le_markovStepConst
  refine ⟨T, η, hT2, hη0, h2τ, fun θ₀ ↦ ?_⟩
  have hthm := theorem_markov_mse (by decide : 0 < 2) (by decide : 0 < 2) witnessOp_isSmoothNoisyOp
    witnessTransition_isIrreducibleAperiodic witnessOp_avgTrueOp_zero
    witnessOp_isOnePointStronglyMonotone witnessObs_areAgentsIndependent
    witnessObs_isMarkovChainSampling hη0 (by simpa using hη) θ₀ h2τ
  have hσ : noiseParam (by decide : 0 < 2) (fun _ ↦ 3) (0 : EuclideanSpace ℝ (Fin 2)) = 3 := by
    simp [noiseParam_def]
  rw [hσ] at hthm
  simpa only [sub_zero, one_pow, mul_one, one_mul, div_one] using
    (hthm.trans_eq (by norm_num))

/-- Concrete non-vacuous instantiation of Corollary 1 (`coro_markov`) on the heterogeneous
2-agent 2D non-stationary Markovian `FedHSA` witness. -/
theorem witness_coro_markov :
    ∃ (T : ℕ) (η : ℝ), 2 ≤ T ∧ 0 < η ∧
      η = 4 * Real.log (4 * (T : ℝ)) / (2 * (T : ℝ)) ∧
      1 ≤ witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) ∧
      2 * witnessTransition_isIrreducibleAperiodic.slowestMixingTime
        (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) ≤ T ∧
      ∀ θ₀ : EuclideanSpace ℝ (Fin 2),
        fedhsaMSE witnessOp witnessObs 2 η 1 θ₀ 0 witnessMarkovMeasure T ≤
          markovCoroConst * Real.log (4 * (T : ℝ)) ^ 2 *
            (‖θ₀‖ ^ 2 + 9 * (witnessTransition_isIrreducibleAperiodic.slowestMixingTime
                (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) : ℝ) /
              (1 - witnessTransition_isIrreducibleAperiodic.maxMixingRate
                (by decide : 0 < 2))) /
            (4 * (T : ℝ)) := by
  obtain ⟨T, η, hT2, hη0, hη_eq, hτ1, h2τ, hmax, _⟩ :=
    exists_markov_coro_horizon one_le_markovStepConst
  refine ⟨T, η, hT2, hη0, hη_eq, hτ1, h2τ, fun θ₀ ↦ ?_⟩
  have hη_eq' : η = 4 * Real.log (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (T : ℝ)) /
      (1 * ((2 : ℕ) : ℝ) * (T : ℝ)) := by
    rw [hη_eq]; norm_num
  have hmax' : ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2) *
      max (4 * markovStepConst * (witnessTransition_isIrreducibleAperiodic.slowestMixingTime
          (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) : ℝ) *
          Real.log (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * (T : ℝ)))
        (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) *
          (1 - witnessTransition_isIrreducibleAperiodic.maxMixingRate (by decide : 0 < 2)) /
          (witnessTransition_isIrreducibleAperiodic.slowestMixingTime
            (by decide : 0 < 2) (effectiveStepSize 2 η 1 ^ 2) : ℝ)) ≤ (T : ℝ) := by
    norm_num at hmax ⊢; exact hmax
  have hcoro := coro_markov (by decide : 0 < 2) (by decide : 0 < 2) witnessOp_isSmoothNoisyOp
    witnessTransition_isIrreducibleAperiodic witnessOp_avgTrueOp_zero
    witnessOp_isOnePointStronglyMonotone witnessObs_areAgentsIndependent
    witnessObs_isMarkovChainSampling hT2 hη_eq' hτ1 h2τ hmax' θ₀
  have hσ : noiseParam (by decide : 0 < 2) (fun _ ↦ 3) (0 : EuclideanSpace ℝ (Fin 2)) = 3 := by
    simp [noiseParam_def]
  rw [hσ] at hcoro
  exact hcoro.trans_eq (by norm_num; ring)

end Corollary1

end Papers.arxiv_2504_11645
