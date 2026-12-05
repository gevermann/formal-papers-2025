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

public import Papers.arxiv_2504_11645.MarkovVariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Plugged Round-Update and Delayed-Iterate Difference Bounds for `FedHSA`

Appendix C.1 delayed-iterate difference analysis (Eq. (32) and Lemma 5) for Feng Zhu,
Robert W. Heath Jr., and Aritra Mitra, *"Achieving Tighter Finite-Time Rates for Heterogeneous
Federated Stochastic Approximation under Markovian Sampling"*, `arXiv:2504.11645v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11645`:
  * `integral_drift_sum_le`, `fedhsaMSE_sub_le_two_mul_diff_add`: expected round-summed client
    drift and delayed-iterate mean-squared error triangle bounds.
  * `pluggedUpdateConst`, `one_le_pluggedUpdateConst`, `integral_avgNoisyOp_norm_sq_plugged_le`,
    `integral_roundUpdate_plugged_le`: expected squared round-update bounds with client drift
    plugged in.
  * `diffTauStepConst`, `one_le_diffTauStepConst`, `diffTauConst`, `one_le_diffTauConst`,
    `lem_diff_tau`, `exists_universal_lem_diff_tau`: delayed-iterate mean-squared difference
    bound (Lemma 5, and `\label{eqn::t'}`).

## Source correspondence

`arxiv_v1.tex`:
* Eq. (32), `\label{eqn::U2_plugged}` (L1294–1296): `pluggedUpdateConst`,
  `integral_avgNoisyOp_norm_sq_plugged_le`, `integral_roundUpdate_plugged_le`.
* Lemma 5, `\label{eqn::t'}` (L1242–1309): `diffTauStepConst`,
  `diffTauConst`, `lem_diff_tau`, `exists_universal_lem_diff_tau`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11645

open scoped BigOperators Matrix NNReal ENNReal Topology InnerProductSpace
open Filter Finset MeasureTheory ProbabilityTheory

/-! ### 0. Private finite-history and step-size helpers -/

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

private lemma integral_le_of_fh {M N : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsFiniteMeasure P_meas] {o : Fin M → ℕ → Ω → S}
    (ho : ∀ i n, Measurable (o i n)) {f g : Ω → ℝ}
    (hf : FactorsHist o N f) (hg : FactorsHist o N g) (hpt : ∀ ω, f ω ≤ g ω) :
    ∫ ω, f ω ∂P_meas ≤ ∫ ω, g ω ∂P_meas :=
  integral_mono (hf.integrable ho P_meas) (hg.integrable ho P_meas) hpt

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

end Helpers

/-- Expected round-summed client drift bound: under Assumption 1, if
$0 \le \eta \le \frac{1}{L H}$ and $\alpha_g = 1$, then
$\sum_{i=1}^M \sum_{\ell=0}^{H-1} \mathbb{E}[\|\theta_{i, \ell}^{(t)} - \bar\theta^{(t)}\|_2^2]
\le M H C_{\mathrm{drift}} L^2 \alpha^2 (d_t + \sigma^2)$. -/
theorem integral_drift_sum_le {d M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / (L * (H : ℝ)))
    (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∑ i : Fin M, ∑ ℓ ∈ range H,
        ∫ ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas ≤
      ((M : ℝ) * (H : ℝ)) * driftConst * L ^ 2 * effectiveStepSize H η 1 ^ 2 *
        (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + noiseParam hM σ_vec θ_star ^ 2) := by
  let N := (t + 1) * H
  have hg_fh := FactorsHist.global G o H η 1 θ₀ N t (Nat.mul_le_mul_right H (Nat.le_succ t))
  have hterm : ∀ i : Fin M, ∀ ℓ ∈ range H,
      ∫ ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas ≤
        driftConst * L ^ 2 * effectiveStepSize H η 1 ^ 2 *
          (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + noiseParam hM σ_vec θ_star ^ 2) := by
    intro i ℓ hℓ
    have hle := integral_le_add₁_const_fh (P_meas := P_meas) ho
      (driftConst * L ^ 2 * effectiveStepSize H η 1 ^ 2)
      (driftConst * L ^ 2 * effectiveStepSize H η 1 ^ 2 * noiseParam hM σ_vec θ_star ^ 2)
      ((FactorsHist.local_ G o H η 1 θ₀ N t i ℓ
        (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)).comp₂ hg_fh
        fun a b ↦ ‖a - b‖ ^ 2) (hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2) fun ω ↦ by
        have h1 := lem_drift hM hH hG o hη0 hη 1 θ₀ θ_star t i (mem_range.mp hℓ).le ω
        rw [show driftConst * (η ^ 2 * L ^ 2 * (H : ℝ) ^ 2) =
            driftConst * L ^ 2 * effectiveStepSize H η 1 ^ 2 by rw [effectiveStepSize_apply]; ring]
          at h1
        linarith only [h1]
    rw [← fedhsaMSE_def] at hle
    exact hle.trans_eq (by ring)
  refine (sum_le_sum fun i _ ↦ sum_le_sum (hterm i)).trans_eq ?_
  simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Delayed-iterate mean-squared error decomposition:
$d_{t - \tau} \le 2 \mathbb{E}[\|\bar\theta^{(t)} - \bar\theta^{(t - \tau)}\|_2^2] + 2 d_t$. -/
theorem fedhsaMSE_sub_le_two_mul_diff_add {d M H : ℕ} {S Ω : Type*}
    [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d))
    {o : Fin M → ℕ → Ω → S} (ho : ∀ i n, Measurable (o i n))
    (η : ℝ) (θ₀ θ_star : EuclideanSpace ℝ (Fin d)) (t τ : ℕ) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t - τ) ≤
      2 * ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ (t - τ) ω‖ ^ 2 ∂P_meas +
        2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t := by
  have hg_fh := FactorsHist.global G o H η 1 θ₀ (t * H) t (le_refl _)
  have htau_fh := FactorsHist.global G o H η 1 θ₀ (t * H) (t - τ)
    (Nat.mul_le_mul_right H (Nat.sub_le t τ))
  rw [fedhsaMSE_def]
  refine (integral_le_add₂_fh ho 2 2 (htau_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2)
    (hg_fh.comp₂ htau_fh fun a b ↦ ‖a - b‖ ^ 2) (hg_fh.comp fun a ↦ ‖a - θ_star‖ ^ 2)
    fun ω ↦ ?_).trans_eq (by rw [← fedhsaMSE_def])
  have htri := norm_add_sq_le_two_mul_add_sq
    (fedhsaGlobal G o H η 1 θ₀ (t - τ) ω - fedhsaGlobal G o H η 1 θ₀ t ω)
    (fedhsaGlobal G o H η 1 θ₀ t ω - θ_star)
  rw [sub_add_sub_cancel] at htri; rwa [norm_sub_rev (fedhsaGlobal G o H η 1 θ₀ t ω)]

/-! ### 1. Plugged expected squared round-update bounds (`\label{eqn::U2_plugged}`, L1296) -/

section PluggedRoundUpdate

/-- Universal constant $C_{U_2, \mathrm{plug}} = C_{U_2} (C_{\mathrm{drift}} + 1) \ge 1$ in
Eq. (32). -/
noncomputable def pluggedUpdateConst : ℝ := roundUpdateConst * (driftConst + 1)

theorem one_le_pluggedUpdateConst : 1 ≤ pluggedUpdateConst := by
  rw [pluggedUpdateConst]; nlinarith only [one_le_roundUpdateConst, one_le_driftConst]

private lemma plugged_inner_alg {D L α σ mse t4 dc : ℝ} (hd0 : 0 ≤ dc)
    (hD : D ≤ dc * L ^ 4 * α ^ 2 * (mse + σ ^ 2)) (hL2α2 : L ^ 2 * α ^ 2 ≤ 1)
    (hαL2 : α ^ 2 ≤ L ^ 2) (hmse : 0 ≤ mse) (ht4 : 0 ≤ t4) :
    D + L ^ 2 * mse + L ^ 2 * α ^ 4 * σ ^ 2 + t4 ≤
      (dc + 1) * (L ^ 2 * mse + L ^ 4 * α ^ 2 * σ ^ 2 + t4) := by
  have h1 : dc * L ^ 4 * α ^ 2 * mse ≤ dc * L ^ 2 * mse := by
    nlinarith only [hL2α2, (by positivity : 0 ≤ dc * (L ^ 2 * mse))]
  have h2 : L ^ 2 * α ^ 4 * σ ^ 2 ≤ L ^ 4 * α ^ 2 * σ ^ 2 := by
    nlinarith only [hαL2, (by positivity : 0 ≤ L ^ 2 * α ^ 2 * σ ^ 2)]
  nlinarith only [hD, h1, h2, hd0, ht4]

/-- Unscaled plugged expected squared round update (Eq. `\label{eqn::U2_plugged}` without the
outer $\alpha^2$ factor): under Assumptions 1, 3, and 4 and $\bar G(\theta^\star) = 0$, if
$\alpha_g = 1$, $0 < \eta \le \frac{1}{L H}$, and $t \ge \tau(\alpha^2)$, then
$\mathbb{E}[\|\frac{1}{M H}\sum_{i, \ell} G_i(\theta_{i, \ell}^{(t)}, o_{i, t H + \ell})\|_2^2]
\le C_{U_2, \mathrm{plug}} (L^2 d_t + L^4 \alpha^2 \sigma^2 + \frac{L^2 \sigma^2}{M H (1 - \rho)})$.
-/
theorem integral_avgNoisyOp_norm_sq_plugged_le {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / (L * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
        G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas ≤
      pluggedUpdateConst *
        (L ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
          L ^ 4 * effectiveStepSize H η 1 ^ 2 * noiseParam hM σ_vec θ_star ^ 2 +
          L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  have hMH_pos : (0 : ℝ) < (M : ℝ) * (H : ℝ) := mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hH)
  have hL1 : 1 ≤ L := hG.one_le_L
  set α := effectiveStepSize H η 1
  have hα0 : 0 < α := by dsimp only [α]; rw [effectiveStepSize_apply, mul_one]; positivity
  have hαL : α * L ≤ 1 := by
    have h1 := (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hL1) (Nat.cast_pos.mpr hH))).mp hη
    have heq : α * L = η * (L * (H : ℝ)) := by dsimp only [α]; rw [effectiveStepSize_apply]; ring
    exact heq ▸ h1
  have hD_sum : (L ^ 2 / ((M : ℝ) * (H : ℝ))) * ∑ i : Fin M, ∑ ℓ ∈ range H,
        ∫ ω, ‖fedhsaLocal G o H η 1 θ₀ t i ℓ ω - fedhsaGlobal G o H η 1 θ₀ t ω‖ ^ 2 ∂P_meas ≤
      driftConst * L ^ 4 * α ^ 2 *
        (fedhsaMSE G o H η 1 θ₀ θ_star P_meas t + noiseParam hM σ_vec θ_star ^ 2) :=
    (mul_le_mul_of_nonneg_left
      (integral_drift_sum_le hM hH hG hIndep.measurable hη0.le hη θ₀ θ_star t)
      (by positivity)).trans_eq (by dsimp only [α]; field_simp [hMH_pos.ne'])
  have hL2α2 : L ^ 2 * α ^ 2 ≤ 1 := by nlinarith only [hαL, (by positivity : 0 ≤ α * L)]
  have hαL2 : α ^ 2 ≤ L ^ 2 := by
    have hα1 : α ≤ 1 := by nlinarith only [hL1, hα0, hαL]
    nlinarith only [hα0, hα1, hL1]
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  have hinner := plugged_inner_alg (t4 := L ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
      ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) (zero_le_one.trans one_le_driftConst)
    hD_sum hL2α2 hαL2 (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t) (by positivity)
  exact (integral_avgNoisyOp_norm_sq_le hM hH hG hP hIndep hMC η 1 hα0.ne' θ₀ hroot ht).trans
    ((mul_le_mul_of_nonneg_left hinner (zero_le_one.trans one_le_roundUpdateConst)).trans_eq
      (by rw [pluggedUpdateConst, ← mul_assoc]))

/-- Plugged expected squared round-update bound (Eq. (32), L1296):
under Assumptions 1, 3, and 4 and $\bar G(\theta^\star) = 0$, if $\alpha_g = 1$,
$0 < \eta \le \frac{1}{L H}$, and $t \ge \tau(\alpha^2)$, then
$\mathbb{E}[U_2] = \alpha^2 \mathbb{E}[\|\frac{1}{M H}\sum_{i, \ell} G_i(\theta_{i, \ell}^{(t)},
o_{i, t H + \ell})\|_2^2] \le C_{U_2, \mathrm{plug}} (L^2 \alpha^2 d_t + L^4 \alpha^4 \sigma^2 +
\frac{L^2 \alpha^2 \sigma^2}{M H (1 - \rho)})$. -/
theorem integral_roundUpdate_plugged_le {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / (L * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0) {t : ℕ}
    (ht : hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    effectiveStepSize H η 1 ^ 2 *
        ∫ ω, ‖(1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
          G i (fedhsaLocal G o H η 1 θ₀ t i ℓ ω) (o i (t * H + ℓ) ω)‖ ^ 2 ∂P_meas ≤
      pluggedUpdateConst *
        (L ^ 2 * effectiveStepSize H η 1 ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
          L ^ 4 * effectiveStepSize H η 1 ^ 4 * noiseParam hM σ_vec θ_star ^ 2 +
          L ^ 2 * effectiveStepSize H η 1 ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) :=
  (mul_le_mul_of_nonneg_left
    (integral_avgNoisyOp_norm_sq_plugged_le hM hH hG hP hIndep hMC hη0 hη θ₀ hroot ht)
    (sq_nonneg _)).trans_eq (by ring)

end PluggedRoundUpdate

/-! ### 2. Delayed-iterate difference bound (Lemma 5, L1242–1309) -/

section DelayedDifference

/-- Universal step-size constant $\tilde C = 4 e C_{U_2, \mathrm{plug}} \ge 1$ in Lemma 5. -/
noncomputable def diffTauStepConst : ℝ := 4 * pluggedUpdateConst * Real.exp 1

theorem one_le_diffTauStepConst : 1 ≤ diffTauStepConst := by
  have h1 : 1 ≤ pluggedUpdateConst * Real.exp 1 := by
    nlinarith only [one_le_pluggedUpdateConst, Real.one_le_exp zero_le_one]
  rw [diffTauStepConst]; nlinarith only [h1]

/-- Universal output constant $\bar C \ge 1$ in Lemma 5. -/
noncomputable def diffTauConst : ℝ :=
  2 * pluggedUpdateConst * (2 * Real.exp 1 * pluggedUpdateConst + 1)

theorem one_le_diffTauConst : 1 ≤ diffTauConst := by
  have hpu := one_le_pluggedUpdateConst
  have h1 : 1 ≤ Real.exp 1 * pluggedUpdateConst := by
    nlinarith only [Real.one_le_exp zero_le_one, hpu]
  rw [diffTauConst]; nlinarith only [hpu, h1]

private lemma fedhsaMSE_succ_le_of_ge_mixingTime {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / (L * (H : ℝ)))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ m) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas (m + 1) ≤
      (1 + (1 + 2 * pluggedUpdateConst) * L ^ 2 * effectiveStepSize H η 1) *
          fedhsaMSE G o H η 1 θ₀ θ_star P_meas m +
        2 * pluggedUpdateConst *
          (L ^ 4 * effectiveStepSize H η 1 ^ 3 * noiseParam hM σ_vec θ_star ^ 2 +
            L ^ 2 * effectiveStepSize H η 1 * noiseParam hM σ_vec θ_star ^ 2 /
              ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  set α := effectiveStepSize H η 1; set σ := noiseParam hM σ_vec θ_star
  have hL1 : 1 ≤ L := hG.one_le_L
  have hα0 : 0 < α := by dsimp only [α]; rw [effectiveStepSize_apply, mul_one]; positivity
  have hα1 : α ≤ 1 := by
    have h1 := (le_div_iff₀ (mul_pos (zero_lt_one.trans_le hL1) (Nat.cast_pos.mpr hH))).mp hη
    have hαL : α * L ≤ 1 :=
      (show α * L = η * (L * (H : ℝ)) by dsimp only [α]; rw [effectiveStepSize_apply]; ring) ▸ h1
    nlinarith only [hL1, hα0, hαL]
  let N := (m + 1) * H
  let gAvg (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    G i (fedhsaLocal G o H η 1 θ₀ m i ℓ ω) (o i (m * H + ℓ) ω)
  have hgAvg_fh : FactorsHist o N (fun ω ↦ ‖gAvg ω‖ ^ 2) :=
    (FactorsHist.roundAvg N (1 / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
      (FactorsHist.local_ G o H η 1 θ₀ N m i ℓ
        (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega)).comp₂
        (FactorsHist.obs o N i (by dsimp [N]; rw [Nat.succ_mul]; have := mem_range.mp hℓ; omega))
        (G i)).comp (‖·‖ ^ 2)
  have hint_mse : fedhsaMSE G o H η 1 θ₀ θ_star P_meas (m + 1) ≤
      (1 + α) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas m + 2 * α * ∫ ω, ‖gAvg ω‖ ^ 2 ∂P_meas := by
    rw [fedhsaMSE_def]
    refine (integral_le_add₂_fh hIndep.measurable (1 + α) (2 * α)
      ((FactorsHist.global G o H η 1 θ₀ N (m + 1) (le_refl N)).comp fun a ↦ ‖a - θ_star‖ ^ 2)
      ((FactorsHist.global G o H η 1 θ₀ N m (Nat.mul_le_mul_right H (Nat.le_succ m))).comp
        fun a ↦ ‖a - θ_star‖ ^ 2) hgAvg_fh fun ω ↦ ?_).trans_eq (by rw [← fedhsaMSE_def])
    have hstep : fedhsaGlobal G o H η 1 θ₀ (m + 1) ω - θ_star =
        (fedhsaGlobal G o H η 1 θ₀ m ω - θ_star) + α • gAvg ω := by
      rw [show fedhsaGlobal G o H η 1 θ₀ (m + 1) ω - θ_star =
          (fedhsaGlobal G o H η 1 θ₀ m ω - θ_star) +
            (fedhsaGlobal G o H η 1 θ₀ (m + 1) ω - fedhsaGlobal G o H η 1 θ₀ m ω) by abel,
        fedhsaGlobal_succ_sub_effective hM hH G o η 1 θ₀ m ω]
      dsimp only [gAvg, α]; rw [smul_smul, div_eq_mul_one_div]
    rw [hstep, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow,
      real_inner_smul_right]
    have hy : 2 * ⟪fedhsaGlobal G o H η 1 θ₀ m ω - θ_star, gAvg ω⟫_ℝ ≤
        ‖fedhsaGlobal G o H η 1 θ₀ m ω - θ_star‖ ^ 2 + ‖gAvg ω‖ ^ 2 := by
      linarith only [inner_le_young (fedhsaGlobal G o H η 1 θ₀ m ω - θ_star) (gAvg ω) one_pos]
    have hα_inner : 2 * (α * ⟪fedhsaGlobal G o H η 1 θ₀ m ω - θ_star, gAvg ω⟫_ℝ) ≤
        α * (‖fedhsaGlobal G o H η 1 θ₀ m ω - θ_star‖ ^ 2 + ‖gAvg ω‖ ^ 2) := by
      nlinarith only [hy, hα0]
    have hα_sq : α ^ 2 * ‖gAvg ω‖ ^ 2 ≤ α * ‖gAvg ω‖ ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα0.le hα1)
        (sq_nonneg ‖gAvg ω‖)
    linarith only [hα_inner, hα_sq]
  have h2α := mul_le_mul_of_nonneg_left
    (integral_avgNoisyOp_norm_sq_plugged_le hM hH hG hP hIndep hMC hη0 hη θ₀ hroot hm)
    (by positivity : 0 ≤ 2 * α)
  set dt := fedhsaMSE G o H η 1 θ₀ θ_star P_meas m
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  have hdm : α * dt ≤ L ^ 2 * α * dt :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hL2, hα0])
      (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas m)
  linarith only [hint_mse, h2α, hdm,
    show 2 * α * (pluggedUpdateConst * (L ^ 2 * dt + L ^ 4 * α ^ 2 * σ ^ 2 +
        L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)))) =
      2 * pluggedUpdateConst * L ^ 2 * α * dt + 2 * pluggedUpdateConst *
        (L ^ 4 * α ^ 3 * σ ^ 2 +
          L ^ 2 * α * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) by ring,
    show (1 + (1 + 2 * pluggedUpdateConst) * L ^ 2 * α) * dt =
      dt + L ^ 2 * α * dt + 2 * pluggedUpdateConst * L ^ 2 * α * dt by ring]

private lemma fedhsaMSE_add_le_of_le_mixingTime {d M H : ℕ} {S Ω : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
      diffTauStepConst * (H : ℝ) * L ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t₀ k : ℕ}
    (ht₀ : hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t₀)
    (hk : k ≤ hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) :
    fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t₀ + k) ≤
      Real.exp 1 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ +
        2 * Real.exp 1 * pluggedUpdateConst *
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
          (L ^ 4 * effectiveStepSize H η 1 ^ 3 * noiseParam hM σ_vec θ_star ^ 2 +
            L ^ 2 * effectiveStepSize H η 1 * noiseParam hM σ_vec θ_star ^ 2 /
              ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, hα_mul, _, _, _, _, hη_drift⟩ :=
    stepSize_props hH hG.one_le_L one_le_diffTauStepConst le_rfl barTau hη0 hη
  set α := effectiveStepSize H η 1; set σ := noiseParam hM σ_vec θ_star
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  let A : ℝ := 1 + (1 + 2 * pluggedUpdateConst) * L ^ 2 * α
  let E : ℝ := 2 * pluggedUpdateConst *
    (L ^ 4 * α ^ 3 * σ ^ 2 + L ^ 2 * α * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM)))
  have hpu0 : 0 ≤ pluggedUpdateConst := zero_le_one.trans one_le_pluggedUpdateConst
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (1 + 2 * pluggedUpdateConst) * L ^ 2 * α := by positivity
    dsimp only [A]; linarith only [this]
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hE0 : 0 ≤ E := by dsimp only [E]; positivity
  have hrec : ∀ j : ℕ, fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t₀ + j) ≤
      A ^ j * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ + (∑ s ∈ range j, A ^ s) * E := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      have hstep := fedhsaMSE_succ_le_of_ge_mixingTime hM hH hG hP hroot hIndep hMC hη0 hη_drift
        θ₀ (ht₀.trans (Nat.le_add_right t₀ j))
      have hmul := mul_le_mul_of_nonneg_left ih hA0
      rw [← Nat.add_assoc]
      calc fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t₀ + j + 1)
          ≤ A * fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t₀ + j) + E := hstep
        _ ≤ A ^ (j + 1) * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ +
              (A * (∑ s ∈ range j, A ^ s) + 1) * E := by rw [pow_succ']; linarith only [hmul]
        _ = _ := by
            congr 2; rw [mul_sum, sum_range_succ' (fun s ↦ A ^ s) j, pow_zero]
            exact congrArg (· + 1) (sum_congr rfl fun s _ ↦ (pow_succ' A s).symm)
  have hrate : (1 + 2 * pluggedUpdateConst) * L ^ 2 * α ≤ 1 / (barTau : ℝ) := by
    have hstep_le : 1 + 2 * pluggedUpdateConst ≤ diffTauStepConst := by
      have he2 : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hpu := one_le_pluggedUpdateConst
      rw [diffTauStepConst]; nlinarith only [he2, hpu]
    rw [le_div_iff₀ hτ_pos]
    nlinarith only [hstep_le, hα_mul, (by positivity : 0 ≤ L ^ 2 * α * (barTau : ℝ))]
  have hA_le : A ≤ Real.exp (1 / (barTau : ℝ)) :=
    (by dsimp only [A]; linarith only [hrate] : A ≤ 1 + 1 / (barTau : ℝ)).trans
      (by linarith only [Real.add_one_le_exp (1 / (barTau : ℝ))])
  have hA_exp : A ^ barTau ≤ Real.exp 1 :=
    (pow_le_pow_left₀ hA0 hA_le barTau).trans_eq
      ((Real.exp_nat_mul _ _).symm.trans (by rw [mul_one_div_cancel hτ_pos.ne']))
  have hpow_le : ∀ j ≤ barTau, A ^ j ≤ Real.exp 1 := fun j hj ↦
    (pow_le_pow_right₀ hA1 hj).trans hA_exp
  have hsum_le : ∑ s ∈ range k, A ^ s ≤ (barTau : ℝ) * Real.exp 1 :=
    (sum_le_sum fun s hs ↦ hpow_le s ((mem_range.mp hs).le.trans hk)).trans
      (by rw [sum_const, card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Real.exp_pos 1).le)
  calc fedhsaMSE G o H η 1 θ₀ θ_star P_meas (t₀ + k)
      ≤ A ^ k * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ + (∑ s ∈ range k, A ^ s) * E := hrec k
    _ ≤ Real.exp 1 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ + ((barTau : ℝ) * Real.exp 1) * E :=
        add_le_add (mul_le_mul_of_nonneg_right (hpow_le k hk)
          (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t₀)) (mul_le_mul_of_nonneg_right hsum_le hE0)
    _ = _ := by dsimp only [E]; ring

private lemma lem_diff_tau_term_alg {u2 pu L α τ_r mse_tk mse_t0 s_sig : ℝ}
    (hpu0 : 0 ≤ pu) (hL_nn : 0 ≤ L ^ 2 * α ^ 2) (hS_nn : 0 ≤ s_sig) (hτL2α : τ_r * L ^ 2 * α ≤ 1)
    (hu2 : u2 ≤ pu * (L ^ 2 * α ^ 2 * mse_tk + α ^ 2 * s_sig))
    (ht' : mse_tk ≤ Real.exp 1 * mse_t0 + 2 * Real.exp 1 * pu * τ_r * (α * s_sig)) :
    u2 ≤ pu * Real.exp 1 * L ^ 2 * α ^ 2 * mse_t0 +
      pu * (2 * Real.exp 1 * pu + 1) * (α ^ 2 * s_sig) := by
  have h1 := mul_le_mul_of_nonneg_left ht' hL_nn
  have h2 : 2 * Real.exp 1 * pu * (L ^ 2 * α ^ 2 * (τ_r * α * s_sig)) ≤
      2 * Real.exp 1 * pu * (α ^ 2 * s_sig) := by
    have ha : L ^ 2 * α ^ 2 * (τ_r * α * s_sig) = (τ_r * L ^ 2 * α) * (α ^ 2 * s_sig) := by ring
    have h2a : L ^ 2 * α ^ 2 * (τ_r * α * s_sig) ≤ α ^ 2 * s_sig := by
      rw [ha]; exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg α) hS_nn) hτL2α
    exact mul_le_mul_of_nonneg_left h2a (by positivity)
  have h3 : L ^ 2 * α ^ 2 * mse_tk + α ^ 2 * s_sig ≤
      Real.exp 1 * L ^ 2 * α ^ 2 * mse_t0 + (2 * Real.exp 1 * pu + 1) * (α ^ 2 * s_sig) := by
    linarith only [h1, h2, show L ^ 2 * α ^ 2 * (Real.exp 1 * mse_t0 +
        2 * Real.exp 1 * pu * τ_r * (α * s_sig)) =
      Real.exp 1 * L ^ 2 * α ^ 2 * mse_t0 + 2 * Real.exp 1 * pu *
        (L ^ 2 * α ^ 2 * (τ_r * α * s_sig)) by ring]
  exact hu2.trans ((mul_le_mul_of_nonneg_left h3 hpu0).trans_eq (by ring))

private lemma lem_diff_tau_final_alg {D_diff pu A mse_t0 mse_t B C_out : ℝ}
    (hsum : D_diff ≤ pu * Real.exp 1 * A * mse_t0 + (C_out / 2) * B)
    (hdt0 : mse_t0 ≤ 2 * D_diff + 2 * mse_t)
    (hD_coef : (2 * pu * Real.exp 1) * A ≤ 1 / 2) (hcoef_le : 4 * pu * Real.exp 1 ≤ C_out)
    (hD_nn : 0 ≤ D_diff) (hpu0 : 0 ≤ pu) (hA0 : 0 ≤ A) (hmse_nn : 0 ≤ mse_t) :
    D_diff ≤ C_out * (A * mse_t + B) := by
  have h1 := mul_le_mul_of_nonneg_left hdt0 (by positivity : 0 ≤ pu * Real.exp 1 * A)
  have h2 := mul_le_mul_of_nonneg_right hD_coef hD_nn
  have h3 := mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg hA0 hmse_nn)
  linarith only [hsum, h1, h2, h3,
    show pu * Real.exp 1 * A * (2 * D_diff + 2 * mse_t) =
      ((2 * pu * Real.exp 1) * A) * D_diff + (4 * pu * Real.exp 1) * (A * mse_t) / 2 by ring,
    show C_out * (A * mse_t + B) = C_out * (A * mse_t) + C_out * B by ring]

/-- Lemma 5 (`\label{lem::diff_tau}`, L1242–1309): under Assumptions 1, 3, and 4 and
$\bar G(\theta^\star) = 0$, if $\alpha_g = 1$ and
$0 < \eta \le \frac{1}{\bar\tau \tilde C H L^2}$, then for every $t \ge 2\bar\tau$,
$\mathbb{E}[\|\bar\theta^{(t)} - \bar\theta^{(t - \bar\tau)}\|_2^2] \le
\bar C (\bar\tau^2 L^2 \alpha^2 d_t + \bar\tau^2 L^4 \alpha^4 \sigma^2 +
\frac{\bar\tau^2 L^2 \alpha^2 \sigma^2}{M H (1 - \rho)})$. -/
theorem lem_diff_tau {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (hH : 0 < H)
    {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {σ_vec : Fin M → ℝ} (hG : IsSmoothNoisyOp G L σ_vec)
    {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
    {θ_star : EuclideanSpace ℝ (Fin d)}
    (hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
    {o : Fin M → ℕ → Ω → S} (hIndep : AreAgentsIndependent o P_meas)
    (hMC : IsMarkovChainSampling hP o P_meas)
    {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
      diffTauStepConst * (H : ℝ) * L ^ 2))
    (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t) :
    ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
        fedhsaGlobal G o H η 1 θ₀
          (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω‖ ^ 2 ∂P_meas ≤
      diffTauConst *
        (((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) ^ 2 *
            L ^ 2 * effectiveStepSize H η 1 ^ 2) *
            fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) ^ 2 *
            L ^ 4 * effectiveStepSize H η 1 ^ 4 * noiseParam hM σ_vec θ_star ^ 2 +
          (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) ^ 2 *
            L ^ 2 * effectiveStepSize H η 1 ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
            ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  have h1ρ : 0 < 1 - hP.maxMixingRate hM := sub_pos.mpr (hP.maxMixingRate_mem_Ioo hM).2
  set barTau := hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)
  obtain ⟨hτ1, hα0, hα_mul, hτL2α, _, _, _, hη_drift⟩ :=
    stepSize_props hH hG.one_le_L one_le_diffTauStepConst le_rfl barTau hη0 hη
  set α := effectiveStepSize H η 1; set σ := noiseParam hM σ_vec θ_star
  have hτ_pos : (0 : ℝ) < barTau := by exact_mod_cast hτ1
  let t₀ := t - barTau
  have ht₀_add : t₀ + barTau = t := Nat.sub_add_cancel (by omega)
  have ht₀_ge : barTau ≤ t₀ := by omega
  let N := t * H
  let gAvg (m : ℕ) (ω : Ω) := (1 / ((M : ℝ) * (H : ℝ))) • ∑ i : Fin M, ∑ ℓ ∈ range H,
    G i (fedhsaLocal G o H η 1 θ₀ m i ℓ ω) (o i (m * H + ℓ) ω)
  have hgAvg_fh : ∀ k ∈ range barTau, FactorsHist o N (fun ω ↦ α ^ 2 * ‖gAvg (t₀ + k) ω‖ ^ 2) :=
    fun k hk ↦ by
      have hk_lt := mem_range.mp hk
      have hm1 : (t₀ + k + 1) * H ≤ N := Nat.mul_le_mul_right H (by omega)
      have hsucc : (t₀ + k) * H + H = (t₀ + k + 1) * H := by ring
      exact (FactorsHist.roundAvg N (1 / ((M : ℝ) * (H : ℝ))) fun i ℓ hℓ ↦
        (FactorsHist.local_ G o H η 1 θ₀ N (t₀ + k) i ℓ
          (by have := mem_range.mp hℓ; omega)).comp₂
          (FactorsHist.obs o N i (by have := mem_range.mp hℓ; omega)) (G i)).comp
        fun v ↦ α ^ 2 * ‖v‖ ^ 2
  have htel_pt : ∀ ω : Ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ t₀ ω‖ ^ 2 ≤
      (barTau : ℝ) * ∑ k ∈ range barTau, α ^ 2 * ‖gAvg (t₀ + k) ω‖ ^ 2 := fun ω ↦ by
    have htel := sum_range_sub (fun j ↦ fedhsaGlobal G o H η 1 θ₀ (t₀ + j) ω) barTau
    rw [ht₀_add, Nat.add_zero] at htel
    have hsum : fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ t₀ ω =
        ∑ k ∈ range barTau, α • gAvg (t₀ + k) ω := by
      rw [← htel]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.add_assoc, fedhsaGlobal_succ_sub_effective hM hH G o η 1 θ₀ (t₀ + k) ω]
      dsimp only [gAvg, α]; rw [smul_smul, div_eq_mul_one_div]
    rw [hsum]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (range barTau) (fun k ↦ α • gAvg (t₀ + k) ω)
    rw [card_range] at hcs
    exact hcs.trans_eq (congrArg _ (sum_congr rfl fun k _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]))
  have htel_int :
      ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ t₀ ω‖ ^ 2 ∂P_meas ≤
        (barTau : ℝ) * ∑ k ∈ range barTau, α ^ 2 * ∫ ω, ‖gAvg (t₀ + k) ω‖ ^ 2 ∂P_meas := by
    refine (integral_le_of_fh hIndep.measurable
      ((FactorsHist.global G o H η 1 θ₀ N t (le_refl N)).comp₂
        (FactorsHist.global G o H η 1 θ₀ N t₀ (Nat.mul_le_mul_right H (Nat.sub_le t barTau)))
        fun a b ↦ ‖a - b‖ ^ 2)
      ((FactorsHist.sum hgAvg_fh).comp ((barTau : ℝ) * ·)) htel_pt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (range barTau) fun k hk ↦
      (hgAvg_fh k hk).integrable hIndep.measurable P_meas]
    exact congrArg _ (sum_congr rfl fun k _ ↦ integral_const_mul _ _)
  let S_sig := L ^ 4 * α ^ 2 * σ ^ 2 +
    L ^ 2 * σ ^ 2 / ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))
  have hpu0 : 0 ≤ pluggedUpdateConst := zero_le_one.trans one_le_pluggedUpdateConst
  have hterm_le : ∀ k ∈ range barTau, α ^ 2 * ∫ ω, ‖gAvg (t₀ + k) ω‖ ^ 2 ∂P_meas ≤
      pluggedUpdateConst * Real.exp 1 * L ^ 2 * α ^ 2 * fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ +
        pluggedUpdateConst * (2 * Real.exp 1 * pluggedUpdateConst + 1) * (α ^ 2 * S_sig) :=
    fun k hk ↦ lem_diff_tau_term_alg hpu0 (by positivity) (by dsimp only [S_sig]; positivity) hτL2α
      ((integral_roundUpdate_plugged_le hM hH hG hP hIndep hMC hη0 hη_drift θ₀ hroot
        (ht₀_ge.trans (Nat.le_add_right t₀ k))).trans_eq (by dsimp only [S_sig]; ring))
      ((fedhsaMSE_add_le_of_le_mixingTime hM hH hG hP hroot hIndep hMC hη0 hη θ₀
        ht₀_ge (mem_range.mp hk).le).trans_eq (by dsimp only [S_sig]; ring))
  have hsum_bound :
      ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω - fedhsaGlobal G o H η 1 θ₀ t₀ ω‖ ^ 2 ∂P_meas ≤
        pluggedUpdateConst * Real.exp 1 * ((barTau : ℝ) ^ 2 * L ^ 2 * α ^ 2) *
            fedhsaMSE G o H η 1 θ₀ θ_star P_meas t₀ +
          (diffTauConst / 2) * ((barTau : ℝ) ^ 2 * α ^ 2 * S_sig) := by
    have hsum := sum_le_sum hterm_le; rw [sum_const, card_range, nsmul_eq_mul] at hsum
    exact htel_int.trans ((mul_le_mul_of_nonneg_left hsum hτ_pos.le).trans_eq
      (by rw [diffTauConst]; ring))
  have hD_coef : (2 * pluggedUpdateConst * Real.exp 1) * ((barTau : ℝ) ^ 2 * L ^ 2 * α ^ 2) ≤
      1 / 2 := by
    have hL0 : 0 ≤ L := zero_le_one.trans hG.one_le_L
    have hstep0 : 0 ≤ diffTauStepConst := zero_le_one.trans one_le_diffTauStepConst
    have hτLα : (barTau : ℝ) * L * α ≤ 1 / diffTauStepConst := by
      rw [le_div_iff₀ (zero_lt_one.trans_le one_le_diffTauStepConst)]
      nlinarith only [(by nlinarith only [hG.one_le_L] : L ≤ L ^ 2), hα_mul,
        mul_nonneg (mul_nonneg hτ_pos.le hα0.le) hstep0]
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hτLα 2)
      (mul_nonneg (mul_nonneg zero_le_two hpu0) (Real.exp_pos 1).le)
    have heq : (2 * pluggedUpdateConst * Real.exp 1) * (1 / diffTauStepConst) ^ 2 =
        (1 / 2) * (1 / diffTauStepConst) := by
      rw [diffTauStepConst]
      field_simp [Real.exp_ne_zero, (zero_lt_one.trans_le one_le_pluggedUpdateConst).ne']; norm_num
    have hinv := one_div_le_one_div_of_le zero_lt_one one_le_diffTauStepConst
    calc (2 * pluggedUpdateConst * Real.exp 1) * ((barTau : ℝ) ^ 2 * L ^ 2 * α ^ 2)
        = (2 * pluggedUpdateConst * Real.exp 1) * ((barTau : ℝ) * L * α) ^ 2 := by ring
      _ ≤ (1 / 2) * (1 / diffTauStepConst) := hsq.trans_eq heq
      _ ≤ (1 / 2) * 1 := by linarith only [hinv]
      _ = 1 / 2 := mul_one _
  have hcoef_le : 4 * pluggedUpdateConst * Real.exp 1 ≤ diffTauConst := by
    have hpu := one_le_pluggedUpdateConst
    have hpu_sq : pluggedUpdateConst ≤ pluggedUpdateConst ^ 2 := by nlinarith only [hpu]
    rw [diffTauConst]
    nlinarith only [hpu, hpu_sq, (Real.exp_pos 1).le]
  exact (lem_diff_tau_final_alg hsum_bound
    (fedhsaMSE_sub_le_two_mul_diff_add G hIndep.measurable η θ₀ θ_star t barTau)
    hD_coef hcoef_le (integral_nonneg fun _ ↦ sq_nonneg _) hpu0 (by positivity)
    (fedhsaMSE_nonneg G o H η 1 θ₀ θ_star P_meas t)).trans_eq (by dsimp only [S_sig]; ring)

/-- Universal-constant existential version of Lemma 5 (`\label{lem::diff_tau}`, L1242–1246). -/
theorem exists_universal_lem_diff_tau :
    ∃ C_bar C_out : ℝ, 1 ≤ C_bar ∧ 1 ≤ C_out ∧
      ∀ {d M H : ℕ} {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
        [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
        {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] (hM : 0 < M) (_hH : 0 < H)
        {G : Fin M → EuclideanSpace ℝ (Fin d) → S → EuclideanSpace ℝ (Fin d)}
        {L : ℝ} {σ_vec : Fin M → ℝ} (_hG : IsSmoothNoisyOp G L σ_vec)
        {P : Fin M → Matrix S S ℝ} (hP : IsIrreducibleAperiodicFamily P)
        {θ_star : EuclideanSpace ℝ (Fin d)}
        (_hroot : avgTrueOp G hP.stationaryDist θ_star = 0)
        {o : Fin M → ℕ → Ω → S} (_hIndep : AreAgentsIndependent o P_meas)
        (_hMC : IsMarkovChainSampling hP o P_meas)
        {η : ℝ} (_hη0 : 0 < η)
        (_hη : η ≤ 1 / ((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) *
          C_bar * (H : ℝ) * L ^ 2))
        (θ₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ}
        (_ht : 2 * hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) ≤ t),
        ∫ ω, ‖fedhsaGlobal G o H η 1 θ₀ t ω -
            fedhsaGlobal G o H η 1 θ₀
              (t - hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2)) ω‖ ^ 2 ∂P_meas ≤
          C_out *
            (((hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) ^ 2 *
                L ^ 2 * effectiveStepSize H η 1 ^ 2) *
                fedhsaMSE G o H η 1 θ₀ θ_star P_meas t +
              (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) ^ 2 *
                L ^ 4 * effectiveStepSize H η 1 ^ 4 * noiseParam hM σ_vec θ_star ^ 2 +
              (hP.slowestMixingTime hM (effectiveStepSize H η 1 ^ 2) : ℝ) ^ 2 *
                L ^ 2 * effectiveStepSize H η 1 ^ 2 * noiseParam hM σ_vec θ_star ^ 2 /
                ((M : ℝ) * (H : ℝ) * (1 - hP.maxMixingRate hM))) := by
  refine ⟨diffTauStepConst, diffTauConst, one_le_diffTauStepConst, one_le_diffTauConst, ?_⟩
  intro d M H S Ω _ _ _ _ _ _ P_meas _ hM hH G L σ_vec hG P hP θ_star hroot o hIndep hMC η hη0
    hη θ₀ t ht
  exact lem_diff_tau hM hH hG hP hroot hIndep hMC hη0 hη θ₀ ht

end DelayedDifference

end Papers.arxiv_2504_11645
