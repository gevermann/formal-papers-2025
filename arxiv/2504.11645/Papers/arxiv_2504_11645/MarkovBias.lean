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

public import Papers.arxiv_2504_11645.MarkovDelay

/-!
# Markovian Bias Control for `FedHSA`

Appendix C.1 and Section 4 Markovian temporal-correlation bias bounds for Feng Zhu,
Robert W. Heath Jr., and Aritra Mitra, *"Achieving Tighter Finite-Time Rates for Heterogeneous
Federated Stochastic Approximation under Markovian Sampling"*, `arXiv:2504.11645v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `markovBiasTerm`, `markovBiasTerm_def`, `markovBiasTerm_apply`, `markovBiasConst`,
    `one_le_markovBiasConst`: Markovian bias term $T_{\mathrm{bias}} = C_1$ and universal
    constant $C_{\mathrm{bias}} \ge 1$.
  * `markovBiasTerm_le_sharp`, `lem_markov_bias`, `exists_universal_lem_markov_bias`,
    `claim_markov_bias_control`: sharp and asymptotic Markovian bias bounds (Lemma 6, and
    Informal Claim).

## Source correspondence

`arxiv_v1.tex`:
* Lemma 6, `\label{lem::markov_bias}` (L1312–1443): `markovBiasTerm`, `markovBiasConst`,
  `markovBiasTerm_le_sharp`, `lem_markov_bias`, `exists_universal_lem_markov_bias`.
* Claim (Informal) (Markovian Bias Control) (L441–448): `claim_markov_bias_control`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 0. Private finite-history, step-size, and algebraic helpers -/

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

private lemma integral_le_add₂_const_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {f g₁ g₂ : Ω → ℝ} (c₁ c₂ c₃ : ℝ)
    (hf : FactorsHist o N f) (h₁ : FactorsHist o N g₁) (h₂ : FactorsHist o N g₂)
    (hpt : ∀ ω, f ω ≤ c₁ * g₁ ω + c₂ * g₂ ω + c₃) :
    ∫ ω, f ω ∂P_meas ≤ c₁ * (∫ ω, g₁ ω ∂P_meas) + c₂ * (∫ ω, g₂ ω ∂P_meas) + c₃ := by
  have i₁ := (h₁.integrable ho P_meas).const_mul c₁
  have i₂ := (h₂.integrable ho P_meas).const_mul c₂
  calc ∫ ω, f ω ∂P_meas
      ≤ ∫ ω, (c₁ * g₁ ω + c₂ * g₂ ω + c₃) ∂P_meas :=
        integral_mono (hf.integrable ho P_meas) ((i₁.add i₂).add (integrable_const c₃)) hpt
    _ = ∫ ω, (c₁ * g₁ ω + c₂ * g₂ ω) ∂P_meas + ∫ _ω, c₃ ∂P_meas :=
        integral_add (i₁.add i₂) (integrable_const c₃)
    _ = (∫ ω, c₁ * g₁ ω ∂P_meas + ∫ ω, c₂ * g₂ ω ∂P_meas) + c₃ := by
        rw [integral_add i₁ i₂, integral_const, probReal_univ, one_smul]
    _ = c₁ * (∫ ω, g₁ ω ∂P_meas) + c₂ * (∫ ω, g₂ ω ∂P_meas) + c₃ := by
        rw [integral_const_mul, integral_const_mul]

private lemma integral_le_add₁_const_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {f g : Ω → ℝ} (c₁ c₂ : ℝ)
    (hf : FactorsHist o N f) (hg : FactorsHist o N g) (hpt : ∀ ω, f ω ≤ c₁ * g ω + c₂) :
    ∫ ω, f ω ∂P_meas ≤ c₁ * (∫ ω, g ω ∂P_meas) + c₂ := by
  simpa using integral_le_add₂_const_fh ho c₁ 0 c₂ hf hg hg fun ω ↦ by simpa using hpt ω

private lemma integral_le_add₂_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {f g₁ g₂ : Ω → ℝ} (c₁ c₂ : ℝ)
    (hf : FactorsHist o N f) (h₁ : FactorsHist o N g₁) (h₂ : FactorsHist o N g₂)
    (hpt : ∀ ω, f ω ≤ c₁ * g₁ ω + c₂ * g₂ ω) :
    ∫ ω, f ω ∂P_meas ≤ c₁ * (∫ ω, g₁ ω ∂P_meas) + c₂ * (∫ ω, g₂ ω ∂P_meas) := by
  simpa using integral_le_add₂_const_fh ho c₁ c₂ 0 hf h₁ h₂ fun ω ↦ by simpa using hpt ω

private lemma integral_add6_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsFiniteMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {F f₁ f₂ f₃ f₄ f₅ f₆ : Ω → ℝ}
    (h₁ : FactorsHist o N f₁) (h₂ : FactorsHist o N f₂) (h₃ : FactorsHist o N f₃)
    (h₄ : FactorsHist o N f₄) (h₅ : FactorsHist o N f₅) (h₆ : FactorsHist o N f₆)
    (hpt : ∀ ω, F ω = f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω + f₆ ω) :
    ∫ ω, F ω ∂P_meas = (∫ ω, f₁ ω ∂P_meas) + (∫ ω, f₂ ω ∂P_meas) + (∫ ω, f₃ ω ∂P_meas) +
      (∫ ω, f₄ ω ∂P_meas) + (∫ ω, f₅ ω ∂P_meas) + (∫ ω, f₆ ω ∂P_meas) := by
  have i₁ := h₁.integrable ho P_meas; have i₂ := h₂.integrable ho P_meas
  have i₃ := h₃.integrable ho P_meas; have i₄ := h₄.integrable ho P_meas
  have i₅ := h₅.integrable ho P_meas; have i₆ := h₆.integrable ho P_meas
  have i₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P_meas := i₁.add i₂
  have i₁₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P_meas := i₁₂.add i₃
  have i₁₄ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) P_meas := i₁₃.add i₄
  have i₁₅ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) P_meas := i₁₄.add i₅
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add i₁₅ i₆,
    integral_add i₁₄ i₅, integral_add i₁₃ i₄, integral_add i₁₂ i₃, integral_add i₁ i₂]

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

private lemma barTau_sig_le {L σ α μ_mono : ℝ} {barTau : ℕ} (hμ0 : 0 < μ_mono)
    (hμ1 : μ_mono ≤ 1) (hα0 : 0 ≤ α) (hτα : (barTau : ℝ) * α ≤ 1) :
    (barTau : ℝ) * L ^ 4 * α ^ 4 * σ ^ 2 ≤ L ^ 4 * α ^ 3 * σ ^ 2 / μ_mono := by
  rw [le_div_iff₀ hμ0]
  have hmul : (barTau : ℝ) * α * μ_mono ≤ 1 := by nlinarith only [hτα, hμ1, hμ0.le]
  calc (barTau : ℝ) * L ^ 4 * α ^ 4 * σ ^ 2 * μ_mono
      = ((barTau : ℝ) * α * μ_mono) * (L ^ 4 * α ^ 3 * σ ^ 2) := by ring
    _ ≤ 1 * (L ^ 4 * α ^ 3 * σ ^ 2) := mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = _ := one_mul _

end Helpers

/-! ### 1. Markovian bias control (Lemma 6, L441–448, L1312–1443) -/

section MarkovianBias

/-- Markovian temporal-correlation bias term $T_{\mathrm{bias}} = C_1$ at round $t$:
$\mathbb{E}[\langle \bar\theta^{(t)} - \theta^\star, \frac{2\alpha}{M H}\sum_{i=1}^M
\sum_{\ell=0}^{H-1} (G_i(\theta_{i, \ell}^{(t)}, o_{i, t H + \ell}) -
\bar G_i(\theta_{i, \ell}^{(t)})) \rangle]$. -/
noncomputable def markovBiasTerm {d M : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (P_meas : Measure Ω) (t : ℕ) : ℝ :=
  ∫ ω, ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
    ((2 * effectiveStepSize H η α_g) / ((M : ℝ) * (H : ℝ))) •
      ∑ i : Fin M, ∑ ℓ ∈ range H,
        (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
          localTrueOp G hP.stationaryDist i
            (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))⟫_ℝ ∂P_meas

theorem markovBiasTerm_def {d M : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (P_meas : Measure Ω) :
    markovBiasTerm G hP o H η α_g θ₀ θ_star P_meas = fun t ↦
      ∫ ω, ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
        ((2 * effectiveStepSize H η α_g) / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i
                (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))⟫_ℝ ∂P_meas := by rfl

@[simp]
theorem markovBiasTerm_apply {d M : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace Ω]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (o : Fin M → ℕ → Ω → S) (H : ℕ) (η α_g : ℝ)
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (P_meas : Measure Ω) (t : ℕ) :
    markovBiasTerm G hP o H η α_g θ₀ θ_star P_meas t =
      ∫ ω, ⟪fedhsaGlobal G o H η α_g θ₀ t ω - θ_star,
        ((2 * effectiveStepSize H η α_g) / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            (G i (fedhsaLocal G o H η α_g θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i
                (fedhsaLocal G o H η α_g θ₀ t i ℓ ω))⟫_ℝ ∂P_meas := by rfl

/-- Universal Markovian bias constant $C_{\mathrm{bias}} \ge 1$ in Lemma 6. -/
noncomputable def markovBiasConst : ℝ :=
  (33 + 2 * driftLinearConst) * diffTauConst +
    (vrMarkovConst / 2) * (driftConst + 1) + 28 + 16 * driftLinearConst ^ 2

theorem one_le_markovBiasConst : 1 ≤ markovBiasConst := by
  rw [markovBiasConst]
  have hd1 : 0 ≤ driftLinearConst := zero_le_one.trans one_le_driftLinearConst
  have hd2 : 0 ≤ driftConst := zero_le_one.trans one_le_driftConst
  have hvr : 0 ≤ vrMarkovConst := zero_le_one.trans one_le_vrMarkovConst
  nlinarith only [hd1, hd2, one_le_diffTauConst, hvr]

private lemma markovBias_D1_alg {eAvgInt d1 d_diff D_drift vr dc τ_r L α σ mse μ s2 : ℝ}
    (hd1 : d1 ≤ (1 / τ_r) * d_diff + τ_r * α ^ 2 * eAvgInt)
    (hvr : 2 * α ^ 2 * eAvgInt ≤
      vr * (L ^ 2 * α ^ 2 * D_drift + L ^ 2 * α ^ 2 * mse + L ^ 2 * α ^ 6 * σ ^ 2 + s2))
    (hD : L ^ 2 * α ^ 2 * D_drift ≤ dc * L ^ 4 * α ^ 4 * (mse + σ ^ 2))
    (hL2α2 : L ^ 2 * α ^ 2 ≤ 1) (hαL2 : α ^ 2 ≤ L ^ 2)
    (hσ : τ_r * L ^ 4 * α ^ 4 * σ ^ 2 ≤ L ^ 4 * σ ^ 2 * α ^ 3 / μ)
    (hvr0 : 0 ≤ vr) (hdc0 : 0 ≤ dc) (hτ0 : 0 ≤ τ_r) (hmse : 0 ≤ mse) :
    d1 ≤ (1 / τ_r) * d_diff + (vr / 2) * ((dc + 1) * τ_r * L ^ 2 * α ^ 2 * mse +
      (dc + 1) * L ^ 4 * σ ^ 2 * α ^ 3 / μ + τ_r * s2) := by
  have h1 : dc * L ^ 4 * α ^ 4 * mse ≤ dc * L ^ 2 * α ^ 2 * mse := by
    have h := mul_le_mul_of_nonneg_right hL2α2 (by positivity : 0 ≤ dc * L ^ 2 * α ^ 2 * mse)
    linarith only [h, show dc * L ^ 4 * α ^ 4 * mse =
      (L ^ 2 * α ^ 2) * (dc * L ^ 2 * α ^ 2 * mse) by ring]
  have h2 : L ^ 2 * α ^ 6 * σ ^ 2 ≤ L ^ 4 * α ^ 4 * σ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hαL2 (by positivity : 0 ≤ L ^ 2 * α ^ 4 * σ ^ 2)
    linarith only [h, show L ^ 2 * α ^ 6 * σ ^ 2 = α ^ 2 * (L ^ 2 * α ^ 4 * σ ^ 2) by ring,
      show L ^ 4 * α ^ 4 * σ ^ 2 = L ^ 2 * (L ^ 2 * α ^ 4 * σ ^ 2) by ring]
  have h3 : 2 * α ^ 2 * eAvgInt ≤
      vr * ((dc + 1) * L ^ 2 * α ^ 2 * mse + (dc + 1) * L ^ 4 * α ^ 4 * σ ^ 2 + s2) := by
    refine hvr.trans (mul_le_mul_of_nonneg_left ?_ hvr0)
    linarith only [hD, h1, h2,
      show dc * L ^ 4 * α ^ 4 * (mse + σ ^ 2) =
        dc * L ^ 4 * α ^ 4 * mse + dc * L ^ 4 * α ^ 4 * σ ^ 2 by ring,
      show (dc + 1) * L ^ 2 * α ^ 2 * mse = dc * L ^ 2 * α ^ 2 * mse + L ^ 2 * α ^ 2 * mse by
        ring,
      show (dc + 1) * L ^ 4 * α ^ 4 * σ ^ 2 =
        dc * L ^ 4 * α ^ 4 * σ ^ 2 + L ^ 4 * α ^ 4 * σ ^ 2 by ring]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ τ_r / 2)
  have h5 := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ (vr / 2) * (dc + 1))
  linarith only [hd1, h4, h5,
    show τ_r * α ^ 2 * eAvgInt = (τ_r / 2) * (2 * α ^ 2 * eAvgInt) by ring,
    show (τ_r / 2) * (vr * ((dc + 1) * L ^ 2 * α ^ 2 * mse +
        (dc + 1) * L ^ 4 * α ^ 4 * σ ^ 2 + s2)) =
      (vr / 2) * ((dc + 1) * τ_r * L ^ 2 * α ^ 2 * mse + τ_r * s2) +
        ((vr / 2) * (dc + 1)) * (τ_r * L ^ 4 * α ^ 4 * σ ^ 2) by ring,
    show (vr / 2) * ((dc + 1) * τ_r * L ^ 2 * α ^ 2 * mse +
        (dc + 1) * L ^ 4 * σ ^ 2 * α ^ 3 / μ + τ_r * s2) =
      (vr / 2) * ((dc + 1) * τ_r * L ^ 2 * α ^ 2 * mse + τ_r * s2) +
        ((vr / 2) * (dc + 1)) * (L ^ 4 * σ ^ 2 * α ^ 3 / μ) by ring]

private lemma markovBias_D1_le {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (θ_star : EuclideanSpace ℝ (Fin d)) {μ_mono : ℝ} (hμ0 : 0 < μ_mono) (hμ1 : μ_mono ≤ 1)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
      diffTauStepConst * (H : ℝ) * L ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ t ω -
          fedhsaGlobal G o H η 1 θ₀
            (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω,
        ((2 * effectiveStepSize H η 1) / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i
                (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))⟫_ℝ ∂P_meas ≤
      (1 / (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ)) *
          ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
              fedhsaGlobal G o H η 1 θ₀
                (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω‖ ^ 2 ∂P_meas +
        (vrMarkovConst / 2) *
          ((driftConst + 1) * (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
              L ^ 2 * effectiveStepSize H η 1 ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
            (driftConst + 1) * L ^ 4 * noiseParam hM σ_vec θ_star ^ 2 *
              effectiveStepSize H η 1 ^ 3 / μ_mono +
            (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 *
              noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 2 /
              ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hL1 : 1 ≤ L := hG.one_le_L
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, _, hτL2α, hα1, _, hτα, hη_drift⟩ :=
    stepSize_props hH hL1 one_le_diffTauStepConst le_rfl barTau hη0 hη
  set α := effectiveStepSize H η 1
  set σ := noiseParam hM σ_vec θ_star
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hτ1_r : (1 : ℝ) ≤ barTau := by exact_mod_cast hτ1
  let N := (t + 1) * H
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have htau_fh := FactorsHist.global G o H η 1 θ₀ N (t - barTau) (Nat.mul_le_mul_right H (by omega))
  let eAvg (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))
  have heAvg_fh : FactorsHist o N eAvg :=
    FactorsHist.roundAvg N (1 / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
      (FactorsHist.local_ G o H η 1 θ₀ N t i ℓ
        (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)).comp₂
        (FactorsHist.obs o N i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega))
        fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ
  have hd1_int :
      ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω,
          ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
            (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))⟫_ℝ ∂P_meas ≤
        (1 / (barTau : ℝ)) * ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
            fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ ^ 2 ∂P_meas +
          (barTau : ℝ) * α ^ 2 * ∫ ω, ‖eAvg ω‖ ^ 2 ∂P_meas := by
    have hsm : ∀ ω : Ω, ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)) =
        (2 * α) • eAvg ω := fun ω ↦ by dsimp only [eAvg]; rw [smul_smul]; congr 1; ring
    simp_rw [hsm]
    refine integral_le_add₂_fh hIndep.measurable (1 / (barTau : ℝ)) ((barTau : ℝ) * α ^ 2)
      ((hg_fh.comp₂ htau_fh (· - ·)).comp₂ (heAvg_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
      (hg_fh.comp₂ htau_fh fun a b ↦ ‖a - b‖ ^ 2) (heAvg_fh.comp (‖·‖ ^ 2)) fun ω ↦ ?_
    have hy := inner_le_young
      (fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω)
      ((2 * α) • eAvg ω) (by positivity : (0 : ℝ) < 2 / (barTau : ℝ))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hy
    refine hy.trans_eq ?_; field_simp [hτ_pos.ne']
  set D_drift : ℝ := (1 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
    ∫ ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas
  have hD_plug : L ^ 2 * α ^ 2 * D_drift ≤
      driftConst * L ^ 4 * α ^ 4 * (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + σ ^ 2) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_drift_sum_le hM hH hG hIndep.measurable hη0.le hη_drift θ₀ θ_star t)
      (by positivity)) (by positivity)).trans_eq (by dsimp only [α, σ]; field_simp [hMH_pos.ne'])
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  have hL2α : L ^ 2 * α ≤ 1 := by
    nlinarith only [hτL2α, hτ1_r, (by positivity : 0 ≤ L ^ 2 * α)]
  have hL2α2 : L ^ 2 * α ^ 2 ≤ 1 := by nlinarith only [hL2α, hα1, hα0]
  have hαL2 : α ^ 2 ≤ L ^ 2 := (by nlinarith only [hα0, hα1] : α ^ 2 ≤ 1).trans hL2
  set s2 : ℝ := L ^ 2 * α ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))
  have hvr : 2 * α ^ 2 * ∫ ω, ‖eAvg ω‖ ^ 2 ∂P_meas ≤
      vrMarkovConst * (L ^ 2 * α ^ 2 * D_drift +
        L ^ 2 * α ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + L ^ 2 * α ^ 6 * σ ^ 2 + s2) :=
    (lem_vr_markov hM hH hG hP hIndep hMC η 1 θ₀ θ_star (by omega : barTau ≤ t)).trans_eq
      (by dsimp only [D_drift, s2, α, σ]; ring)
  have hσ_le : (barTau : ℝ) * L ^ 4 * α ^ 4 * σ ^ 2 ≤ L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono :=
    (barTau_sig_le hμ0 hμ1 hα0.le hτα).trans_eq (by ring)
  exact (markovBias_D1_alg hd1_int hvr hD_plug hL2α2 hαL2 hσ_le
    (zero_le_one.trans one_le_vrMarkovConst) (zero_le_one.trans one_le_driftConst) hτ_pos.le
    (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t)).trans_eq (by dsimp only [s2]; ring)

private lemma markovBias_drift_cross_pt_le {dc α L σ μ_mono τ_r a δ : ℝ}
    (hd0 : 0 ≤ dc) (hα0 : 0 < α) (hμ0 : 0 < μ_mono) (hτ_pos : 0 < τ_r) (hτ1_r : 1 ≤ τ_r)
    (hα2L2 : α ^ 2 * L ^ 2 ≤ 1 / τ_r)
    (htau_sig : τ_r * L ^ 4 * α ^ 4 * σ ^ 2 ≤ L ^ 4 * α ^ 3 * σ ^ 2 / μ_mono) :
    2 * dc * α ^ 2 * L ^ 2 * (δ * a + a ^ 2 + a * σ + δ * σ) ≤
      (α * μ_mono / 4 + 3 * dc * τ_r * L ^ 2 * α ^ 2) * a ^ 2 +
        (dc + 1) * (1 / τ_r) * δ ^ 2 + 5 * dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by
  have h_d : dc * α ^ 2 * L ^ 2 * δ ^ 2 ≤ dc * (1 / τ_r) * δ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2L2 hd0) (sq_nonneg δ)
    linarith only [h, show dc * α ^ 2 * L ^ 2 * δ ^ 2 = dc * (α ^ 2 * L ^ 2) * δ ^ 2 by ring]
  have h_a : 3 * dc * α ^ 2 * L ^ 2 * a ^ 2 ≤ 3 * dc * τ_r * L ^ 2 * α ^ 2 * a ^ 2 := by
    nlinarith only [hτ1_r, (by positivity : 0 ≤ 3 * dc * L ^ 2 * α ^ 2 * a ^ 2)]
  have h_mul_da := mul_le_mul_of_nonneg_left
    (by nlinarith only [sq_nonneg (δ - a)] : 2 * (δ * a) ≤ δ ^ 2 + a ^ 2)
    (by positivity : 0 ≤ dc * α ^ 2 * L ^ 2)
  have h_asig : 2 * dc * α ^ 2 * L ^ 2 * (a * σ) ≤
      (α * μ_mono / 4) * a ^ 2 + 4 * dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by
    have hdiv := div_nonneg (sq_nonneg (α * μ_mono * a - 4 * dc * α ^ 2 * L ^ 2 * σ))
      (by positivity : 0 ≤ 4 * α * μ_mono)
    have hid : (α * μ_mono / 4) * a ^ 2 + 4 * dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono -
          2 * dc * α ^ 2 * L ^ 2 * (a * σ) =
        (α * μ_mono * a - 4 * dc * α ^ 2 * L ^ 2 * σ) ^ 2 / (4 * α * μ_mono) := by
      field_simp [hα0.ne', hμ0.ne']; ring
    linarith only [hdiv, hid]
  have h_dsig : 2 * dc * α ^ 2 * L ^ 2 * (δ * σ) ≤
      (1 / τ_r) * δ ^ 2 + dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by
    have hdiv := div_nonneg (sq_nonneg (δ - τ_r * dc * α ^ 2 * L ^ 2 * σ)) hτ_pos.le
    have hid : (1 / τ_r) * δ ^ 2 + τ_r * dc ^ 2 * α ^ 4 * L ^ 4 * σ ^ 2 -
          2 * dc * α ^ 2 * L ^ 2 * (δ * σ) =
        (δ - τ_r * dc * α ^ 2 * L ^ 2 * σ) ^ 2 / τ_r := by field_simp [hτ_pos.ne']; ring
    have htau := mul_le_mul_of_nonneg_left htau_sig (sq_nonneg dc)
    linarith only [hdiv, hid, htau,
      show dc ^ 2 * (τ_r * L ^ 4 * α ^ 4 * σ ^ 2) = τ_r * dc ^ 2 * α ^ 4 * L ^ 4 * σ ^ 2 by ring,
      show dc ^ 2 * (L ^ 4 * α ^ 3 * σ ^ 2 / μ_mono) = dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono by
        ring]
  linarith only [h_d, h_a, h_mul_da, h_asig, h_dsig,
    show 2 * dc * α ^ 2 * L ^ 2 * (δ * a + a ^ 2 + a * σ + δ * σ) =
      dc * α ^ 2 * L ^ 2 * (2 * (δ * a)) + 2 * dc * α ^ 2 * L ^ 2 * a ^ 2 +
        2 * dc * α ^ 2 * L ^ 2 * (a * σ) + 2 * dc * α ^ 2 * L ^ 2 * (δ * σ) by ring,
    show dc * α ^ 2 * L ^ 2 * (δ ^ 2 + a ^ 2) + 2 * dc * α ^ 2 * L ^ 2 * a ^ 2 =
      dc * α ^ 2 * L ^ 2 * δ ^ 2 + 3 * dc * α ^ 2 * L ^ 2 * a ^ 2 by ring,
    show (α * μ_mono / 4 + 3 * dc * τ_r * L ^ 2 * α ^ 2) * a ^ 2 =
      (α * μ_mono / 4) * a ^ 2 + 3 * dc * τ_r * L ^ 2 * α ^ 2 * a ^ 2 by ring,
    show (dc + 1) * (1 / τ_r) * δ ^ 2 = dc * (1 / τ_r) * δ ^ 2 + (1 / τ_r) * δ ^ 2 by ring,
    show 5 * dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono =
      4 * dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono + dc ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono by
        ring]

private lemma markovBias_drift_cross_le {d M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {L μ_mono η : ℝ} (hL : 1 ≤ L) (hμ0 : 0 < μ_mono) (hμ1 : μ_mono ≤ 1)
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {t barTau : ℕ} (hτ1 : 1 ≤ barTau) (ht : barTau ≤ t)
    (h_step : (barTau : ℝ) * L ^ 2 * effectiveStepSize H η 1 ≤ 1)
    (hα0 : 0 < effectiveStepSize H η 1)
    {V : Ω → EuclideanSpace ℝ (Fin d)} (hV_fh : FactorsHist o ((t + 1) * H) V)
    (hV_bd : ∀ ω, ‖V ω‖ ≤ driftLinearConst * effectiveStepSize H η 1 * L ^ 2 *
      (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ)) :
    ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star,
        (2 * effectiveStepSize H η 1) • V ω⟫_ℝ ∂P_meas ≤
      (effectiveStepSize H η 1 * μ_mono / 4 +
          3 * driftLinearConst * (barTau : ℝ) * L ^ 2 * effectiveStepSize H η 1 ^ 2) *
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
        (driftLinearConst + 1) * (1 / (barTau : ℝ)) *
          ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
            fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ ^ 2 ∂P_meas +
        5 * driftLinearConst ^ 2 * L ^ 4 * σ ^ 2 * effectiveStepSize H η 1 ^ 3 / μ_mono := by
  have hdl0 : 0 ≤ driftLinearConst := zero_le_one.trans one_le_driftLinearConst
  set α := effectiveStepSize H η 1
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hτ1_r : (1 : ℝ) ≤ barTau := by exact_mod_cast hτ1
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL]
  have hL2α : L ^ 2 * α ≤ 1 := by nlinarith only [hτ1_r, h_step, (by positivity : 0 ≤ L ^ 2 * α)]
  have hα1 : α ≤ 1 := by nlinarith only [hL2α, hL2, hα0]
  have hτα : (barTau : ℝ) * α ≤ 1 := by nlinarith only [h_step, hτ_pos, hα0, hL2]
  have hα2L2 : α ^ 2 * L ^ 2 ≤ 1 / (barTau : ℝ) := by
    rw [le_div_iff₀ hτ_pos]
    calc α ^ 2 * L ^ 2 * (barTau : ℝ) = ((barTau : ℝ) * L ^ 2 * α) * α := by ring
      _ ≤ 1 * 1 := mul_le_mul h_step hα1 hα0.le zero_le_one
      _ = 1 := one_mul 1
  let N := (t + 1) * H
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have htau_fh := FactorsHist.global G o H η 1 θ₀ N (t - barTau) (Nat.mul_le_mul_right H (by omega))
  refine (integral_le_add₂_const_fh ho
    (α * μ_mono / 4 + 3 * driftLinearConst * (barTau : ℝ) * L ^ 2 * α ^ 2)
    ((driftLinearConst + 1) * (1 / (barTau : ℝ)))
    (5 * driftLinearConst ^ 2 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono)
    ((htau_fh.comp (· - θ_star)).comp₂ (hV_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
    (hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2) (hg_fh.comp₂ htau_fh fun a b ↦ ‖a - b‖ ^ 2)
    fun ω ↦ ?_).trans_eq (by rw [← fedhsaMSE_def])
  set a := ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖
  set δ := ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖
  have htri : ‖fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star‖ ≤ δ + a := by
    rw [show fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star =
      (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - fedhsaGlobal G o H η 1 θ₀ t ω) +
        (fedhsaGlobal G o H η 1 θ₀ t ω - θ_star) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev])
  have hinner : ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • V ω⟫_ℝ ≤
      2 * driftLinearConst * α ^ 2 * L ^ 2 * (δ * a + a ^ 2 + a * σ + δ * σ) := by
    rw [real_inner_smul_right]
    have hcs := (real_inner_le_norm _ (V ω)).trans
      (mul_le_mul htri (hV_bd ω) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
  exact hinner.trans (markovBias_drift_cross_pt_le hdl0 hα0 hμ0 hτ_pos hτ1_r hα2L2
    (barTau_sig_le hμ0 hμ1 hα0.le hτα))

private lemma markovBias_lag_lip_le {d M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {L η : ℝ} (hL : 1 ≤ L) {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) {t barTau : ℕ} (hτ1 : 1 ≤ barTau)
    (h_step : (barTau : ℝ) * L ^ 2 * effectiveStepSize H η 1 ≤ 1)
    (hα0 : 0 < effectiveStepSize H η 1)
    {W : Ω → EuclideanSpace ℝ (Fin d)} (hW_fh : FactorsHist o ((t + 1) * H) W)
    (hW_bd : ∀ ω, ‖W ω‖ ≤ L * ‖fedhsaGlobal G o H η 1 θ₀ t ω -
      fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖) :
    ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star,
        (2 * effectiveStepSize H η 1) • W ω⟫_ℝ ∂P_meas ≤
      2 * (barTau : ℝ) * L ^ 2 * effectiveStepSize H η 1 ^ 2 *
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
        (3 / (barTau : ℝ)) *
          ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
            fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ ^ 2 ∂P_meas := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  set α := effectiveStepSize H η 1
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL]
  have h1 : (barTau : ℝ) * L * α ≤ 1 := by
    nlinarith only [h_step, hL2, (by positivity : 0 ≤ (barTau : ℝ) * α)]
  have hτL2α2_le : (barTau : ℝ) * L ^ 2 * α ^ 2 ≤ 1 / (barTau : ℝ) := by
    rw [le_div_iff₀ hτ_pos]
    calc (barTau : ℝ) * L ^ 2 * α ^ 2 * (barTau : ℝ) = ((barTau : ℝ) * L * α) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 := one_pow 2
  let N := (t + 1) * H
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have htau_fh := FactorsHist.global G o H η 1 θ₀ N (t - barTau)
    (Nat.mul_le_mul_right H (Nat.le_trans (Nat.sub_le t barTau) (Nat.le_succ t)))
  refine (integral_le_add₂_fh ho (2 * (barTau : ℝ) * L ^ 2 * α ^ 2) (3 / (barTau : ℝ))
    ((htau_fh.comp (· - θ_star)).comp₂ (hW_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
    (hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2) (hg_fh.comp₂ htau_fh fun a b ↦ ‖a - b‖ ^ 2)
    fun ω ↦ ?_).trans_eq (by rw [← fedhsaMSE_def])
  set b := ‖fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star‖
  set δ := ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖
  have hcs : ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • W ω⟫_ℝ ≤
      2 * α * L * b * δ := by
    rw [real_inner_smul_right]
    exact (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hW_bd ω) (norm_nonneg _))) (by positivity)).trans_eq (by ring)
  have hy :
      2 * α * L * b * δ ≤ (barTau : ℝ) * L ^ 2 * α ^ 2 * b ^ 2 + (1 / (barTau : ℝ)) * δ ^ 2 := by
    have hdiv := div_nonneg (sq_nonneg ((barTau : ℝ) * L * α * b - δ)) hτ_pos.le
    have hid : (barTau : ℝ) * L ^ 2 * α ^ 2 * b ^ 2 + (1 / (barTau : ℝ)) * δ ^ 2 -
          2 * α * L * b * δ = ((barTau : ℝ) * L * α * b - δ) ^ 2 / (barTau : ℝ) := by
      field_simp [hτ_pos.ne']; ring
    linarith only [hdiv, hid]
  have hb2 : b ^ 2 ≤ 2 * δ ^ 2 + 2 * ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 := by
    have htri := norm_add_sq_le_two_mul_add_sq
      (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - fedhsaGlobal G o H η 1 θ₀ t ω)
      (fedhsaGlobal G o H η 1 θ₀ t ω - θ_star)
    rwa [sub_add_sub_cancel,
      norm_sub_rev (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω)
        (fedhsaGlobal G o H η 1 θ₀ t ω)] at htri
  have hmul_b2 := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ (barTau : ℝ) * L ^ 2 * α ^ 2)
  have hcoef := mul_le_mul_of_nonneg_right hτL2α2_le (by positivity : 0 ≤ 2 * δ ^ 2)
  linarith only [hcs, hy, hmul_b2, hcoef,
    show (barTau : ℝ) * L ^ 2 * α ^ 2 *
          (2 * δ ^ 2 + 2 * ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2) =
        2 * δ ^ 2 * ((barTau : ℝ) * L ^ 2 * α ^ 2) +
          2 * (barTau : ℝ) * L ^ 2 * α ^ 2 * ‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ ^ 2 by
      ring,
    show 2 * δ ^ 2 * (1 / (barTau : ℝ)) + (1 / (barTau : ℝ)) * δ ^ 2 = (3 / (barTau : ℝ)) * δ ^ 2 by
      ring]

private lemma markovBias_F1_le {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    (θ_star : EuclideanSpace ℝ (Fin d)) {μ_mono : ℝ} (hμ0 : 0 < μ_mono) (hμ1 : μ_mono ≤ 1)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
      diffTauStepConst * (H : ℝ) * L ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀
            (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω - θ_star,
        ((2 * effectiveStepSize H η 1) / ((M : ℝ) * (H : ℝ))) •
          ∑ i : Fin M, ∑ ℓ ∈ range H,
            (G i (fedhsaGlobal G o H η 1 θ₀
                (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω)
              (o i (t * H + ℓ) ω) -
              localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀
                (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω))⟫_ℝ ∂P_meas ≤
      (24 / (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ)) *
          ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
              fedhsaGlobal G o H η 1 θ₀
                (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω‖ ^ 2 ∂P_meas +
        24 * (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 *
          effectiveStepSize H η 1 ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
        4 * L ^ 4 * noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 3 / μ_mono := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hL1 : 1 ≤ L := hG.one_le_L
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, _, hτL2α, hα1, _, _, _⟩ :=
    stepSize_props hH hL1 one_le_diffTauStepConst le_rfl barTau hη0 hη
  set α := effectiveStepSize H η 1
  set σ := noiseParam hM σ_vec θ_star
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hτ1_r : (1 : ℝ) ≤ barTau := by exact_mod_cast hτ1
  have hσ0 : 0 ≤ σ := zero_le_one.trans (one_le_noiseParam hM σ_vec θ_star)
  let N := (t + 1) * H
  have htau_fh := FactorsHist.global G o H η 1 θ₀ N (t - barTau) (Nat.mul_le_mul_right H (by omega))
  let errTau (i : Fin M) (ℓ : ℕ) (ω : Ω) :=
    G i (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω)
  have herr_fh : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N
      (fun ω ↦ ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, errTau i ℓ ω⟫_ℝ) :=
    fun i ℓ hℓ ↦ (htau_fh.comp (· - θ_star)).comp₂ (htau_fh.comp₂
      (FactorsHist.obs o N i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega))
      fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ) (⟪·, ·⟫_ℝ)
  have hpull :
      ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star,
          ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, errTau i ℓ ω⟫_ℝ ∂P_meas =
        ((2 * α) / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
          ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, errTau i ℓ ω⟫_ℝ ∂P_meas := by
    have hpt : ∀ ω : Ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star,
          ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, errTau i ℓ ω⟫_ℝ =
        ((2 * α) / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
          ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, errTau i ℓ ω⟫_ℝ := fun ω ↦ by
      rw [real_inner_smul_right, inner_sum]
      exact congrArg _ (sum_congr rfl fun i _ ↦ inner_sum _ _ _)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      integral_finsetSum univ fun i _ ↦ (FactorsHist.sum (herr_fh i)).integrable hIndep.measurable
        P_meas]
    exact congrArg _ (sum_congr rfl fun i _ ↦ integral_finsetSum (range H) fun ℓ hℓ ↦
      (herr_fh i ℓ hℓ).integrable hIndep.measurable P_meas)
  let prodTau (ω : Ω) := ‖fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star‖ *
    (‖fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star‖ + σ)
  have hcell : ∀ i : Fin M, ∀ ℓ ∈ range H,
      ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, errTau i ℓ ω⟫_ℝ ∂P_meas ≤
        4 * L * α ^ 2 * ∫ ω, prodTau ω ∂P_meas := by
    intro i ℓ _
    set m := t * H + ℓ - barTau
    have hm_add : m + barTau = t * H + ℓ := Nat.sub_add_cancel
      (((show barTau ≤ t by omega).trans (Nat.le_mul_of_pos_right t hH)).trans
        (Nat.le_add_right _ _))
    have hprefix : (t - barTau) * H ≤ m + 1 := by
      have hsub : (t - barTau) * H + barTau * H = t * H := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : barTau ≤ t)]
      have hτH : barTau ≤ barTau * H := Nat.le_mul_of_pos_right barTau hH
      omega
    obtain ⟨Ftau, hFtau⟩ := exists_fedhsaGlobal_eq_comp_historyTuple G o H η 1 θ₀ (t - barTau)
    let Y : (Fin M → Fin (m + 1) → S) → EuclideanSpace ℝ (Fin d) :=
      fun W ↦ Ftau (fun j s ↦ W j ⟨s.1, s.2.trans_le hprefix⟩)
    let X : (Fin M → Fin (m + 1) → S) → EuclideanSpace ℝ (Fin d) := fun W ↦ Y W - θ_star
    have hY_eq : ∀ ω : Ω, Y (historyTuple o (m + 1) ω) =
        fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω := fun ω ↦ by
      rw [hFtau ω]; dsimp only [Y]; congr 1; ext j s; simp [historyTuple_apply]
    have hrew : (fun ω ↦ ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, errTau i ℓ ω⟫_ℝ) =
        fun ω ↦ ⟪X (historyTuple o (m + 1) ω),
          G i (Y (historyTuple o (m + 1) ω)) (o i (m + barTau) ω) -
            localTrueOp G hP.stationaryDist i (Y (historyTuple o (m + 1) ω))⟫_ℝ := by
      ext ω; dsimp only [errTau, X]; rw [hY_eq ω, hm_add]
    rw [hrew]
    have hnb := norm_integral_inner_historyTuple_noisy_sub_localTrueOp_le hM hG hP hIndep hMC
      θ_star m barTau i X Y
    have hrew2 : (fun ω ↦ ‖X (historyTuple o (m + 1) ω)‖ *
          (‖Y (historyTuple o (m + 1) ω) - θ_star‖ + noiseParam hM σ_vec θ_star)) = prodTau := by
      ext ω; dsimp only [X, prodTau, σ]; rw [hY_eq ω]
    rw [hrew2] at hnb
    have hmix := hP.mixingConst_mul_mixingRate_pow_le_of_ge_slowestMixingTime hM
      (sq_pos_of_pos hα0) i (le_refl barTau)
    have hint_nn : 0 ≤ ∫ ω, prodTau ω ∂P_meas :=
      integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hσ0)
    exact (Real.le_norm_self _).trans (hnb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmix (by positivity)) hint_nn))
  have hF1_prod :
      ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star,
          ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, errTau i ℓ ω⟫_ℝ ∂P_meas ≤
        8 * L * α ^ 3 * ∫ ω, prodTau ω ∂P_meas := by
    rw [hpull]
    have hsum : ∑ i : Fin M, ∑ ℓ ∈ range H,
          ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, errTau i ℓ ω⟫_ℝ ∂P_meas ≤
        (M : ℝ) * (H : ℝ) * (4 * L * α ^ 2 * ∫ ω, prodTau ω ∂P_meas) :=
      (sum_le_sum fun i _ ↦ sum_le_sum (hcell i)).trans_eq (by
        simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by field_simp [hMH_pos.ne']; ring)
  have hquad : 8 * L * α ^ 3 * ∫ ω, prodTau ω ∂P_meas ≤
      12 * L * α ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t - barTau) +
        4 * L * α ^ 4 * σ ^ 2 := by
    have hint_le : ∫ ω, α * prodTau ω ∂P_meas ≤
        (3 / 2 : ℝ) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t - barTau) +
          (1 / 2 : ℝ) * α ^ 2 * σ ^ 2 :=
      (integral_le_add₁_const_fh hIndep.measurable (3 / 2 : ℝ) ((1 / 2 : ℝ) * α ^ 2 * σ ^ 2)
        ((htau_fh.comp fun a ↦ ‖a - θ_star‖ * (‖a - θ_star‖ + σ)).comp (α * ·))
        (htau_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2) fun ω ↦ by
          set b := ‖fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star‖
          have h1 := sq_nonneg (b - α * σ)
          have h2 := mul_nonneg (sub_nonneg.mpr hα1) (sq_nonneg b)
          linarith only [h1, h2, show (3 / 2 : ℝ) * b ^ 2 + (1 / 2 : ℝ) * α ^ 2 * σ ^ 2 -
              α * (b * (b + σ)) = (1 - α) * b ^ 2 + (1 / 2 : ℝ) * (b - α * σ) ^ 2 by
            ring]).trans_eq (by rw [← fedhsaMSE_def])
    calc 8 * L * α ^ 3 * ∫ ω, prodTau ω ∂P_meas
        = 8 * L * α ^ 2 * ∫ ω, α * prodTau ω ∂P_meas := by rw [integral_const_mul]; ring
      _ ≤ 8 * L * α ^ 2 * ((3 / 2 : ℝ) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t - barTau) +
            (1 / 2 : ℝ) * α ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = _ := by ring
  set d_diff := ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
    fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ ^ 2 ∂P_meas
  set dt := fedhsaMSE G o H η 1 θ₀ θ_star P_meas t
  have hD_nn : 0 ≤ d_diff := integral_nonneg fun _ ↦ sq_nonneg _
  have hdt0_le := fedhsaMSE_sub_le_two_mul_diff_add (H := H) (P_meas := P_meas) G hIndep.measurable
    η θ₀ θ_star t barTau
  have hL2 : L ≤ L ^ 2 := by nlinarith only [hL1]
  have hL2' : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  have hL4 : L ≤ L ^ 4 := by nlinarith only [hL2, hL2', hL1]
  have hLα2_inv : L * α ^ 2 ≤ 1 / (barTau : ℝ) := by
    rw [le_div_iff₀ hτ_pos]
    calc L * α ^ 2 * (barTau : ℝ) ≤ L ^ 2 * α ^ 2 * (barTau : ℝ) := by
          nlinarith only [hL2, (by positivity : 0 ≤ α ^ 2 * (barTau : ℝ))]
      _ = ((barTau : ℝ) * L ^ 2 * α) * α := by ring
      _ ≤ 1 * 1 := mul_le_mul hτL2α hα1 hα0.le zero_le_one
      _ = 1 := one_mul 1
  have hLα2_dt : L * α ^ 2 ≤ (barTau : ℝ) * L ^ 2 * α ^ 2 :=
    (by nlinarith only [hL2, sq_nonneg α] : L * α ^ 2 ≤ L ^ 2 * α ^ 2).trans
      (by nlinarith only [hτ1_r, (by positivity : 0 ≤ L ^ 2 * α ^ 2)])
  have hLα4_sig : 4 * L * α ^ 4 * σ ^ 2 ≤ 4 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by
    rw [le_div_iff₀ hμ0]
    have hα43 : α ^ 4 ≤ α ^ 3 := by
      simpa [pow_succ'] using mul_le_of_le_one_left (pow_nonneg hα0.le 3) hα1
    have h1 : 4 * L * α ^ 4 * σ ^ 2 * μ_mono ≤ 4 * L * α ^ 4 * σ ^ 2 :=
      mul_le_of_le_one_right (by positivity) hμ1
    have h4Lσ : 0 ≤ 4 * L * σ ^ 2 := by positivity
    have h4α3σ : 0 ≤ 4 * α ^ 3 * σ ^ 2 := by positivity
    have h2 : 4 * L * α ^ 4 * σ ^ 2 ≤ 4 * L * α ^ 3 * σ ^ 2 := by
      nlinarith only [hα43, h4Lσ]
    have h3 : 4 * L * α ^ 3 * σ ^ 2 ≤ 4 * L ^ 4 * α ^ 3 * σ ^ 2 := by
      nlinarith only [hL4, h4α3σ]
    linarith only [h1, h2, h3,
      show 4 * L ^ 4 * σ ^ 2 * α ^ 3 = 4 * L ^ 4 * α ^ 3 * σ ^ 2 by ring]
  have h12 := mul_le_mul_of_nonneg_left hdt0_le (by positivity : 0 ≤ 12 * L * α ^ 2)
  have h24d := mul_le_mul_of_nonneg_right hLα2_inv hD_nn
  have h24t := mul_le_mul_of_nonneg_right hLα2_dt (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t)
  calc ∫ ω, ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star,
          ((2 * α) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H, errTau i ℓ ω⟫_ℝ ∂P_meas
      ≤ 12 * L * α ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t - barTau) +
          4 * L * α ^ 4 * σ ^ 2 := hF1_prod.trans hquad
    _ ≤ 12 * L * α ^ 2 * (2 * d_diff + 2 * dt) + 4 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by
        linarith only [h12, hLα4_sig]
    _ = 24 * (L * α ^ 2 * d_diff) + 24 * (L * α ^ 2 * dt) +
          4 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by ring
    _ ≤ 24 * ((1 / (barTau : ℝ)) * d_diff) + 24 * ((barTau : ℝ) * L ^ 2 * α ^ 2 * dt) +
          4 * L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono := by linarith only [h24d, h24t]
    _ = _ := by ring

private lemma markovBias_combine_alg
    {mb d1 f1 f2 f3 e2 e3 D_diff T_mse T_s1 T_s2 dl dc vr dtau τ_r : ℝ}
    (dt C_bias α μ_mono : ℝ) (hmb : mb = d1 + f1 + f2 + f3 + e2 + e3)
    (hd1 : d1 ≤ (1 / τ_r) * D_diff + (vr / 2) * ((dc + 1) * T_mse + (dc + 1) * T_s1 + T_s2))
    (hf1 : f1 ≤ (24 / τ_r) * D_diff + 24 * T_mse + 4 * T_s1)
    (hf2 : f2 ≤ 2 * T_mse + (3 / τ_r) * D_diff) (hf3 : f3 ≤ 2 * T_mse + (3 / τ_r) * D_diff)
    (he2 : e2 ≤ (α * μ_mono / 4) * dt + 3 * dl * T_mse +
      (dl + 1) * (1 / τ_r) * D_diff + 5 * dl ^ 2 * T_s1)
    (he3 : e3 ≤ (α * μ_mono / 4) * dt + 3 * dl * T_mse +
      (dl + 1) * (1 / τ_r) * D_diff + 5 * dl ^ 2 * T_s1)
    (hdinv : (1 / τ_r) * D_diff ≤ dtau * (T_mse + T_s1 + T_s2))
    (hdl1 : 1 ≤ dl) (hdc1 : 1 ≤ dc) (hvr1 : 1 ≤ vr)
    (hC : C_bias = (33 + 2 * dl) * dtau + (vr / 2) * (dc + 1) + 28 + 16 * dl ^ 2)
    (hmse_nn : 0 ≤ T_mse) (hs1_nn : 0 ≤ T_s1) (hs2_nn : 0 ≤ T_s2) :
    mb ≤ ((α * μ_mono) / 2) * dt + C_bias * T_mse + C_bias * (T_s1 + T_s2) := by
  have hdl0 : 0 ≤ dl := zero_le_one.trans hdl1
  have hD_tot := mul_le_mul_of_nonneg_left hdinv (by positivity : 0 ≤ 33 + 2 * dl)
  have h1 := mul_le_mul_of_nonneg_right
    (by rw [hC]; nlinarith only [hdl1] : (33 + 2 * dl) * dtau + (vr / 2) * (dc + 1) + 28 + 6 * dl ≤
      C_bias) hmse_nn
  have h2 := mul_le_mul_of_nonneg_right
    (by rw [hC]; nlinarith only [hdl1] :
      (33 + 2 * dl) * dtau + (vr / 2) * (dc + 1) + 4 + 10 * dl ^ 2 ≤ C_bias) hs1_nn
  have h3 := mul_le_mul_of_nonneg_right
    (by rw [hC]; nlinarith only [hdl1, hdc1, hvr1] : (33 + 2 * dl) * dtau + vr / 2 ≤ C_bias)
    hs2_nn
  have hraw : mb ≤ ((α * μ_mono) / 2) * dt + (33 + 2 * dl) * ((1 / τ_r) * D_diff) +
      ((vr / 2) * (dc + 1) + 28 + 6 * dl) * T_mse +
      ((vr / 2) * (dc + 1) + 4 + 10 * dl ^ 2) * T_s1 + (vr / 2) * T_s2 := by
    linarith only [hmb, hd1, hf1, hf2, hf3, he2, he3,
      show (33 + 2 * dl) * ((1 / τ_r) * D_diff) =
        (1 / τ_r) * D_diff + (24 / τ_r) * D_diff + (3 / τ_r) * D_diff +
          (3 / τ_r) * D_diff + (dl + 1) * (1 / τ_r) * D_diff +
          (dl + 1) * (1 / τ_r) * D_diff by ring,
      show (vr / 2) * ((dc + 1) * T_mse + (dc + 1) * T_s1 + T_s2) =
        (vr / 2) * (dc + 1) * T_mse + (vr / 2) * (dc + 1) * T_s1 + (vr / 2) * T_s2 by ring]
  calc
    mb ≤ ((α * μ_mono) / 2) * dt + (33 + 2 * dl) * (dtau * (T_mse + T_s1 + T_s2)) +
          ((vr / 2) * (dc + 1) + 28 + 6 * dl) * T_mse +
          ((vr / 2) * (dc + 1) + 4 + 10 * dl ^ 2) * T_s1 + (vr / 2) * T_s2 := by
        linarith only [hraw, hD_tot]
    _ = ((α * μ_mono) / 2) * dt +
          ((33 + 2 * dl) * dtau + (vr / 2) * (dc + 1) + 28 + 6 * dl) * T_mse +
          ((33 + 2 * dl) * dtau + (vr / 2) * (dc + 1) + 4 + 10 * dl ^ 2) * T_s1 +
          ((33 + 2 * dl) * dtau + vr / 2) * T_s2 := by ring
    _ ≤ ((α * μ_mono) / 2) * dt + C_bias * T_mse + C_bias * T_s1 + C_bias * T_s2 := by
        linarith only [h1, h2, h3]
    _ = _ := by ring

/-- Sharp Markovian bias bound used directly in the convergence analysis: under Assumptions 1–4
and $\bar G(\theta^\star) = 0$, if $\alpha_g = 1$ and
$0 < \eta \le \frac{1}{\bar\tau \tilde C H L^2}$, then for every $t \ge 2 \bar\tau$,
$T_{\mathrm{bias}} \le (\frac{\alpha \mu}{2} + C_{\mathrm{bias}} \bar\tau L^2 \alpha^2) d_t +
C_{\mathrm{bias}} (\frac{L^4 \sigma^2 \alpha^3}{\mu} +
\frac{\bar\tau L^2 \sigma^2 \alpha^2}{M H (1 - \rho)})$. -/
theorem markovBiasTerm_le_sharp {d M H : ℕ} {S Ω : Type*}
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
    markovBiasTerm G hP o H η 1 θ₀ θ_star P_meas t ≤
      ((effectiveStepSize H η 1 * μ_mono) / 2 +
          markovBiasConst *
            ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
              L ^ 2 * effectiveStepSize H η 1 ^ 2)) *
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
      markovBiasConst *
        (L ^ 4 * noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 3 / μ_mono +
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 *
            noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  have hL1 : 1 ≤ L := hG.one_le_L
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hμ1 : μ_mono ≤ 1 := hMono.mu_le_one
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, _, hτL2α, _, _, hτα, hη_drift⟩ :=
    stepSize_props hH hL1 one_le_diffTauStepConst le_rfl barTau hη0 hη
  set α := effectiveStepSize H η 1
  set σ := noiseParam hM σ_vec θ_star
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  let N := (t + 1) * H
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have htau_fh := FactorsHist.global G o H η 1 θ₀ N (t - barTau) (Nat.mul_le_mul_right H (by omega))
  have ho_fh : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N (o i (t * H + ℓ)) := fun i ℓ hℓ ↦
    FactorsHist.obs o N i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  have hl_fh : ∀ i : Fin M, ∀ ℓ ∈ range H, FactorsHist o N (fedhsaLocal G o H η 1 θ₀ t i ℓ) :=
    fun i ℓ hℓ ↦ FactorsHist.local_ G o H η 1 θ₀ N t i ℓ
      (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)
  let c := 1 / ((M : ℝ) * (H : ℝ))
  let errLoc (ω : Ω) := c • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))
  let errTau (ω : Ω) := c • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (G i (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω) (o i (t * H + ℓ) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω))
  let V2 (ω : Ω) := c • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
      G i (fedhsaGlobal G o H η 1 θ₀ t ω) (o i (t * H + ℓ) ω))
  let V3 (ω : Ω) := c • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀ t ω) -
      localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω))
  let W2 (ω : Ω) := c • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (G i (fedhsaGlobal G o H η 1 θ₀ t ω) (o i (t * H + ℓ) ω) -
      G i (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω) (o i (t * H + ℓ) ω))
  let W3 (ω : Ω) := c • ∑ i : Fin M, ∑ ℓ ∈ range H,
    (localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω) -
      localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀ t ω))
  have herrLoc_fh : FactorsHist o N errLoc := FactorsHist.roundAvg N c fun i ℓ hℓ ↦
    (hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ
  have herrTau_fh : FactorsHist o N errTau := FactorsHist.roundAvg N c fun i ℓ hℓ ↦
    htau_fh.comp₂ (ho_fh i ℓ hℓ) fun θ s ↦ G i θ s - localTrueOp G hP.stationaryDist i θ
  have hV2_fh : FactorsHist o N V2 := FactorsHist.roundAvg N c fun i ℓ hℓ ↦
    ((hl_fh i ℓ hℓ).comp₂ (ho_fh i ℓ hℓ) (G i)).comp₂ (hg_fh.comp₂ (ho_fh i ℓ hℓ) (G i)) (· - ·)
  have hV3_fh : FactorsHist o N V3 := FactorsHist.roundAvg N c fun i ℓ hℓ ↦
    (hg_fh.comp (localTrueOp G hP.stationaryDist i)).comp₂
      ((hl_fh i ℓ hℓ).comp (localTrueOp G hP.stationaryDist i)) (· - ·)
  have hW2_fh : FactorsHist o N W2 := FactorsHist.roundAvg N c fun i ℓ hℓ ↦
    (hg_fh.comp₂ (ho_fh i ℓ hℓ) (G i)).comp₂ (htau_fh.comp₂ (ho_fh i ℓ hℓ) (G i)) (· - ·)
  have hW3_fh : FactorsHist o N W3 := FactorsHist.roundAvg N c fun i ℓ hℓ ↦
    (htau_fh.comp (localTrueOp G hP.stationaryDist i)).comp₂
      (hg_fh.comp (localTrueOp G hP.stationaryDist i)) (· - ·)
  let fnD1 (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ t ω -
    fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω, (2 * α) • errLoc ω⟫_ℝ
  let fnF1 (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • errTau ω⟫_ℝ
  let fnF2 (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • W2 ω⟫_ℝ
  let fnF3 (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • W3 ω⟫_ℝ
  let fnE2 (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • V2 ω⟫_ℝ
  let fnE3 (ω : Ω) := ⟪fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star, (2 * α) • V3 ω⟫_ℝ
  have hdecomp : markovBiasTerm G hP o H η 1 θ₀ θ_star P_meas t =
      (∫ ω, fnD1 ω ∂P_meas) + (∫ ω, fnF1 ω ∂P_meas) + (∫ ω, fnF2 ω ∂P_meas) +
        (∫ ω, fnF3 ω ∂P_meas) + (∫ ω, fnE2 ω ∂P_meas) + (∫ ω, fnE3 ω ∂P_meas) := by
    rw [markovBiasTerm_apply]
    refine integral_add6_fh hIndep.measurable
      ((hg_fh.comp₂ htau_fh (· - ·)).comp₂ (herrLoc_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
      ((htau_fh.comp (· - θ_star)).comp₂ (herrTau_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
      ((htau_fh.comp (· - θ_star)).comp₂ (hW2_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
      ((htau_fh.comp (· - θ_star)).comp₂ (hW3_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
      ((htau_fh.comp (· - θ_star)).comp₂ (hV2_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ))
      ((htau_fh.comp (· - θ_star)).comp₂ (hV3_fh.comp ((2 * α) • ·)) (⟪·, ·⟫_ℝ)) fun ω ↦ ?_
    have hvec : errLoc ω = errTau ω + W2 ω + W3 ω + V2 ω + V3 ω := by
      dsimp only [errLoc, errTau, W2, W3, V2, V3]
      rw [← smul_add, ← smul_add, ← smul_add, ← smul_add,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine congrArg (c • ·) (sum_congr rfl fun _ _ ↦ ?_)
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by abel
    have hθ : fedhsaGlobal G o H η 1 θ₀ t ω - θ_star =
        (fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω) +
          (fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω - θ_star) := by abel
    have hsm : ((2 * effectiveStepSize H η 1) / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          (G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
            localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)) =
        (2 * α) • errLoc ω := by
      dsimp only [errLoc, c, α]; rw [smul_smul]; congr 1; ring
    rw [hsm, hθ, inner_add_left]; dsimp only [fnD1, fnF1, fnF2, fnF3, fnE2, fnE3]
    rw [add_assoc, add_assoc, add_assoc, add_assoc]; congr 1
    rw [hvec, smul_add, smul_add, smul_add, smul_add,
      inner_add_right, inner_add_right, inner_add_right, inner_add_right,
      add_assoc, add_assoc, add_assoc]
  have hV_aux : ∀ i : Fin M, ∀ ℓ ∈ range H, ∀ ω : Ω,
      ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ ≤
        driftLinearConst * α * L * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ) :=
    fun i ℓ hℓ ω ↦ (norm_fedhsaLocal_sub_fedhsaGlobal_le hM hH hG o hη0.le hη_drift 1 θ₀
      θ_star t i (mem_range.mp hℓ).le ω).trans_eq
      (by dsimp only [α, σ]; rw [effectiveStepSize_apply]; ring)
  set D_diff := ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
    fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ ^ 2 ∂P_meas
  set dt := fedhsaMSE G o H η 1 θ₀ θ_star P_meas t
  set T_mse := (barTau : ℝ) * L ^ 2 * α ^ 2 * dt
  set T_s1 := L ^ 4 * σ ^ 2 * α ^ 3 / μ_mono
  set T_s2 := (barTau : ℝ) * L ^ 2 * σ ^ 2 * α ^ 2 /
    ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))
  have hD1' : ∫ ω, fnD1 ω ∂P_meas ≤ (1 / (barTau : ℝ)) * D_diff +
      (vrMarkovConst / 2) * ((driftConst + 1) * T_mse + (driftConst + 1) * T_s1 + T_s2) := by
    dsimp only [fnD1, errLoc, c]
    simp_rw [smul_smul, show (2 * α) * (1 / ((M : ℝ) * (H : ℝ))) = (2 * α) / ((M : ℝ) * (H : ℝ)) by
      ring]
    exact (markovBias_D1_le hM hH hG hP θ_star hμ0 hμ1 hIndep hMC hη0 hη θ₀ ht).trans_eq
      (by dsimp only [D_diff, T_mse, T_s1, T_s2, dt, barTau, α, σ]; ring)
  have hF1' : ∫ ω, fnF1 ω ∂P_meas ≤ (24 / (barTau : ℝ)) * D_diff + 24 * T_mse + 4 * T_s1 := by
    dsimp only [fnF1, errTau, c]
    simp_rw [smul_smul, show (2 * α) * (1 / ((M : ℝ) * (H : ℝ))) = (2 * α) / ((M : ℝ) * (H : ℝ)) by
      ring]
    exact (markovBias_F1_le hM hH hG hP θ_star hμ0 hμ1 hIndep hMC hη0 hη θ₀ ht).trans_eq
      (by dsimp only [D_diff, T_mse, T_s1, dt, barTau, α, σ]; ring)
  have hV2_bd : ∀ ω : Ω, ‖V2 ω‖ ≤
      driftLinearConst * α * L ^ 2 * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ) :=
    fun ω ↦ norm_avg_round_le hM hH _ _ fun i ℓ hℓ ↦
      calc ‖G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω) -
              G i (fedhsaGlobal G o H η 1 θ₀ t ω) (o i (t * H + ℓ) ω)‖
          ≤ L * ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ :=
            hG.lipschitz i _ _ _
        _ ≤ L * (driftLinearConst * α * L * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ)) :=
            mul_le_mul_of_nonneg_left (hV_aux i ℓ hℓ ω) hL0
        _ = driftLinearConst * α * L ^ 2 * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ) := by
            ring
  have hV3_bd : ∀ ω : Ω, ‖V3 ω‖ ≤
      driftLinearConst * α * L ^ 2 * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ) :=
    fun ω ↦ norm_avg_round_le hM hH _ _ fun i ℓ hℓ ↦
      calc ‖localTrueOp G hP.stationaryDist i (fedhsaGlobal G o H η 1 θ₀ t ω) -
              localTrueOp G hP.stationaryDist i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω)‖
          ≤ L * ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaLocal G o H η 1 θ₀ t i ℓ ω‖ :=
            norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i) _ _
        _ = L * ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ := by
            rw [norm_sub_rev]
        _ ≤ L * (driftLinearConst * α * L * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ)) :=
            mul_le_mul_of_nonneg_left (hV_aux i ℓ hℓ ω) hL0
        _ = driftLinearConst * α * L ^ 2 * (‖fedhsaGlobal G o H η 1 θ₀ t ω - θ_star‖ + σ) := by
            ring
  have hW2_bd : ∀ ω : Ω, ‖W2 ω‖ ≤ L * ‖fedhsaGlobal G o H η 1 θ₀ t ω -
      fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ :=
    fun ω ↦ norm_avg_round_le hM hH _ _ fun i _ _ ↦ hG.lipschitz i _ _ _
  have hW3_bd : ∀ ω : Ω, ‖W3 ω‖ ≤ L * ‖fedhsaGlobal G o H η 1 θ₀ t ω -
      fedhsaGlobal G o H η 1 θ₀ (t - barTau) ω‖ :=
    fun ω ↦ norm_avg_round_le hM hH _ _ fun i _ _ ↦
      (norm_localTrueOp_sub_le hG (hP.isProbDist_stationaryDist i) _ _).trans_eq
        (by rw [norm_sub_rev])
  have hE2' : ∫ ω, fnE2 ω ∂P_meas ≤ (α * μ_mono / 4) * dt + 3 * driftLinearConst * T_mse +
      (driftLinearConst + 1) * (1 / (barTau : ℝ)) * D_diff + 5 * driftLinearConst ^ 2 * T_s1 :=
    (markovBias_drift_cross_le (P_meas := P_meas) G hL1 hμ0 hμ1 hIndep.measurable θ₀ θ_star σ hτ1
      (by omega : barTau ≤ t) hτL2α hα0 hV2_fh hV2_bd).trans_eq
      (by dsimp only [T_mse, T_s1, dt, D_diff, α, σ]; ring)
  have hE3' : ∫ ω, fnE3 ω ∂P_meas ≤ (α * μ_mono / 4) * dt + 3 * driftLinearConst * T_mse +
      (driftLinearConst + 1) * (1 / (barTau : ℝ)) * D_diff + 5 * driftLinearConst ^ 2 * T_s1 :=
    (markovBias_drift_cross_le (P_meas := P_meas) G hL1 hμ0 hμ1 hIndep.measurable θ₀ θ_star σ hτ1
      (by omega : barTau ≤ t) hτL2α hα0 hV3_fh hV3_bd).trans_eq
      (by dsimp only [T_mse, T_s1, dt, D_diff, α, σ]; ring)
  have hF2' : ∫ ω, fnF2 ω ∂P_meas ≤ 2 * T_mse + (3 / (barTau : ℝ)) * D_diff :=
    (markovBias_lag_lip_le (P_meas := P_meas) G hL1 hIndep.measurable θ₀ θ_star hτ1 hτL2α hα0
      hW2_fh hW2_bd).trans_eq (by dsimp only [T_mse, dt, D_diff, α]; ring)
  have hF3' : ∫ ω, fnF3 ω ∂P_meas ≤ 2 * T_mse + (3 / (barTau : ℝ)) * D_diff :=
    (markovBias_lag_lip_le (P_meas := P_meas) G hL1 hIndep.measurable θ₀ θ_star hτ1 hτL2α hα0
      hW3_fh hW3_bd).trans_eq (by dsimp only [T_mse, dt, D_diff, α]; ring)
  have hD_inv : (1 / (barTau : ℝ)) * D_diff ≤ diffTauConst * (T_mse + T_s1 + T_s2) := by
    have hmul := mul_le_mul_of_nonneg_left (lem_diff_tau hM hH hG hP hroot hIndep hMC hη0 hη θ₀ ht)
      (by positivity : 0 ≤ 1 / (barTau : ℝ))
    have hσ_abs : (barTau : ℝ) * L ^ 4 * α ^ 4 * σ ^ 2 ≤ T_s1 :=
      (barTau_sig_le hμ0 hμ1 hα0.le hτα).trans_eq (by dsimp only [T_s1]; ring)
    have hle1 : (1 / (barTau : ℝ)) * D_diff ≤
        diffTauConst * (T_mse + (barTau : ℝ) * L ^ 4 * α ^ 4 * σ ^ 2 + T_s2) := by
      refine hmul.trans_eq ?_
      dsimp only [T_mse, T_s2, dt, barTau, α, σ]
      field_simp [hτ_pos.ne']
    exact hle1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hσ_abs) le_rfl)
      (zero_le_one.trans one_le_diffTauConst))
  have hT_mse_nn : 0 ≤ T_mse :=
    mul_nonneg (by positivity) (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t)
  have hcomb := markovBias_combine_alg dt markovBiasConst α μ_mono hdecomp hD1' hF1' hF2' hF3' hE2'
    hE3' hD_inv one_le_driftLinearConst one_le_driftConst one_le_vrMarkovConst rfl hT_mse_nn
    (by dsimp only [T_s1]; positivity) (by dsimp only [T_s2]; positivity)
  exact hcomb.trans_eq (by dsimp only [T_mse, T_s1, T_s2, dt, α, σ]; ring)

/-- Lemma 6 (`\label{lem::markov_bias}`, L1312–1320): under the assumptions of Lemma 5 and
Assumption 2 ($\mu$-one-point strong monotonicity), for $\alpha_g = 1$,
$0 < \eta \le \frac{1}{\bar\tau \tilde C H L^2}$, and all $t \ge 2 \bar\tau$,
$T_{\mathrm{bias}} \le (\frac{\alpha \mu}{2} + C_{\mathrm{bias}} (\bar\tau L^2 \alpha^2 +
\frac{L^4 \alpha^3}{\mu})) d_t + C_{\mathrm{bias}} (\frac{L^4 \sigma^2 \alpha^3}{\mu} +
\frac{\bar\tau L^2 \sigma^2 \alpha^2}{M H (1 - \rho)})$. -/
theorem lem_markov_bias {d M H : ℕ} {S Ω : Type*}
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
    markovBiasTerm G hP o H η 1 θ₀ θ_star P_meas t ≤
      ((effectiveStepSize H η 1 * μ_mono) / 2 +
          markovBiasConst *
            ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                L ^ 2 * effectiveStepSize H η 1 ^ 2 +
              L ^ 4 * effectiveStepSize H η 1 ^ 3 / μ_mono)) *
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
      markovBiasConst *
        (L ^ 4 * noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 3 / μ_mono +
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 *
            noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  set α := effectiveStepSize H η 1
  have hsharp := markovBiasTerm_le_sharp hM hH hG hP hroot hMono hIndep hMC hη0 hη θ₀ ht
  have hα0 : 0 ≤ α := by dsimp only [α]; rw [effectiveStepSize_apply, mul_one]; positivity
  have hμ0 : 0 < μ_mono := hMono.mu_pos
  have hC0 : 0 ≤ markovBiasConst := zero_le_one.trans one_le_markovBiasConst
  have hdt0 := fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t
  have hnonneg : 0 ≤ markovBiasConst * (L ^ 4 * α ^ 3 / μ_mono) *
      fedhsaMSE G o H η 1 θ₀ θ_star P_meas t := by positivity
  linarith only [hsharp, hnonneg, show ((α * μ_mono) / 2 + markovBiasConst *
      ((barTau : ℝ) * L ^ 2 * α ^ 2 + L ^ 4 * α ^ 3 / μ_mono)) *
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas t =
      ((α * μ_mono) / 2 + markovBiasConst * ((barTau : ℝ) * L ^ 2 * α ^ 2)) *
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
        markovBiasConst * (L ^ 4 * α ^ 3 / μ_mono) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t by
      ring]

/-- Universal-constant existential version of Lemma 6 (`\label{lem::markov_bias}`, L1312–1320). -/
theorem exists_universal_lem_markov_bias :
    ∃ C_bar C_bias : ℝ, 1 ≤ C_bar ∧ 1 ≤ C_bias ∧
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
        markovBiasTerm G hP o H η 1 θ₀ θ_star P_meas t ≤
          ((effectiveStepSize H η 1 * μ_mono) / 2 +
              C_bias *
                ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                    L ^ 2 * effectiveStepSize H η 1 ^ 2 +
                  L ^ 4 * effectiveStepSize H η 1 ^ 3 / μ_mono)) *
            fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
          C_bias *
            (L ^ 4 * noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 3 / μ_mono +
              (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 *
                noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 2 /
                ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  refine ⟨diffTauStepConst, markovBiasConst, one_le_diffTauStepConst, one_le_markovBiasConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star μ_mono hroot hMono o
    hIndep hMC η hη0 hη θ₀ t ht
  exact lem_markov_bias hM hH hG hP hroot hMono hIndep hMC hη0 hη θ₀ ht

/-- Claim (Informal) (Markovian Bias Control, L441–448): under the step-size regime
$\eta \le \frac{\mu}{C' \bar\tau L^2 H}$ of Theorem 2 (for any $C' \ge \tilde C$), the
Markovian bias term $T_{\mathrm{bias}}$ satisfies the bound of Lemma 6 for all $t \ge 2 \bar\tau$.
-/
theorem claim_markov_bias_control {d M H : ℕ} {S Ω : Type*}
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
    {η C' : ℝ} (hη0 : 0 < η) (hC' : diffTauStepConst ≤ C')
    (hη : η ≤ μ_mono / (C' *
      (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    markovBiasTerm G hP o H η 1 θ₀ θ_star P_meas t ≤
      ((effectiveStepSize H η 1 * μ_mono) / 2 +
          markovBiasConst *
            ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
                L ^ 2 * effectiveStepSize H η 1 ^ 2 +
              L ^ 4 * effectiveStepSize H η 1 ^ 3 / μ_mono)) *
        fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
      markovBiasConst *
        (L ^ 4 * noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 3 / μ_mono +
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) * L ^ 2 *
            noiseParam hM σ_vec θ_star ^ 2 * effectiveStepSize H η 1 ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, _, hα_mul, _, _, _, _, _⟩ := stepSize_props hH hG.one_le_L
    (one_le_diffTauStepConst.trans hC') hMono.mu_le_one barTau hη0 (hη.trans_eq (by congr 1; ring))
  set α := effectiveStepSize H η 1
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  have hL0 : 0 < L := zero_lt_one.trans_le hG.one_le_L
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hstep0 : 0 < diffTauStepConst := zero_lt_one.trans_le one_le_diffTauStepConst
  have hη_lem5 : η ≤ 1 / ((barTau : ℝ) * diffTauStepConst * (H : ℝ) * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hnn : 0 ≤ (barTau : ℝ) * L ^ 2 * α := by positivity
    calc η * ((barTau : ℝ) * diffTauStepConst * (H : ℝ) * L ^ 2)
        = diffTauStepConst * ((barTau : ℝ) * L ^ 2 * α) := by
          dsimp only [α]; rw [effectiveStepSize_apply]; ring
      _ ≤ C' * ((barTau : ℝ) * L ^ 2 * α) := mul_le_mul_of_nonneg_right hC' hnn
      _ = (barTau : ℝ) * C' * L ^ 2 * α := by ring
      _ ≤ 1 := hα_mul
  exact lem_markov_bias hM hH hG hP hroot hMono hIndep hMC hη0 hη_lem5 θ₀ ht

end MarkovianBias

end Papers.arxiv_2504_11645
