module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthias Chung, Deepanshu Verma, Max Collins, Amit N. Subrahmanya, Varuni Katti Sastry, and
Vishwas Rao, "Latent Twins", arXiv:2509.20615 (v1), https://arxiv.org/abs/2509.20615. Original
paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2509_20615.Defs
public import Papers.arxiv_2509_20615.ODEWellPosedness

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Latent Twins: End-to-End ODE Uniform Approximation Guarantees

This module formalizes Section 3.1.1(ii) (`\label{ass:encoder}`–`\label{thm:end-to-end}` and
Remarks 1–3) of Chung et al., *"Latent Twins"* (`arXiv:2509.20615v1`), under standard Lean axioms:

1. **Continuity of the exact latent flow (`continuousOn_exactLatentFlow`,
   `continuousOn_exactLatentFlow_on`)**: under Lipschitz continuity of the encoder and decoder
   and joint continuity of the ODE flow
   `Φ`, the induced exact latent evolution
   `m*(z₁, t₁, t₂) = e(Φ(t₂, t₁, d(z₁)))` is jointly continuous on
   `K × [0, T]²` both globally and when `e` is Lipschitz on the restricted invariant domain `X`.
2. **End-to-end Latent Twin ODE uniform approximation (`norm_eval_sub_flow_le`,
   `norm_eval_sub_flow_le_of_invariant`, `sSup_norm_eval_sub_flow_le_of_invariant`,
   `odeLatentTwin_uniform_approx`)**: sharp pointwise and uniform `sSup` error bounds
   `sup_{(t₁, t₂, x₁) ∈ [0, T]² × X} ‖Ψ_θ^{(t₁, x₁)}(t₂) - Φ(t₂, t₁, x₁)‖ ≤
   (1 + exp(L_G T)) ε_AE + L_d ε_map`, together with the horizon-local
   bound `(1 + exp(L_G |t₂ - t₁|)) ε_AE + L_d ε_map` (Remark 3), neighborhood autoencoder
   stability (`norm_autoencoder_sub_le_of_dist`), and the identity-autoencoder specialization
   (`norm_eval_idAutoencoder_sub_flow_le`, `sSup_norm_eval_idAutoencoder_sub_flow_le`, Remark 1).
3. **Intended-domain non-vacuity witness and sharpness counterexample
   (`odeLatentTwin_nonvacuous_witness`, `thm_end_to_end_noninvariant_counterexample`)**: a
   non-degenerate 2D rotational ODE witness on `EuclideanSpace ℝ (Fin 2)` with `d ∘ e ≠ id`,
   `m ≠ m*`, `ε_AE > 0`, and `ε_map > 0`, and a compiling counterexample demonstrating that
   domain invariance of `X` under `Φ` cannot be omitted in `\label{thm:end-to-end}`.

## Main declarations

- `Papers.arxiv_2509_20615.continuousOn_exactLatentFlow`,
  `Papers.arxiv_2509_20615.continuousOn_exactLatentFlow_on`.
- `Papers.arxiv_2509_20615.norm_eval_sub_flow_le`,
  `Papers.arxiv_2509_20615.norm_eval_sub_flow_le_of_invariant`,
  `Papers.arxiv_2509_20615.sSup_norm_eval_sub_flow_le_of_invariant`,
  `Papers.arxiv_2509_20615.odeLatentTwin_uniform_approx`,
  `Papers.arxiv_2509_20615.norm_autoencoder_sub_le_of_dist`.
- `Papers.arxiv_2509_20615.norm_eval_idAutoencoder_sub_flow_le`,
  `Papers.arxiv_2509_20615.sSup_norm_eval_idAutoencoder_sub_flow_le`.
- `Papers.arxiv_2509_20615.odeLatentTwin_nonvacuous_witness`,
  `Papers.arxiv_2509_20615.thm_end_to_end_noninvariant_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2509.20615v1`):
  - Section 3.1.1(ii), Assumptions 2–4 (`\label{ass:encoder}`, lines 428–464):
    `continuousOn_exactLatentFlow`,
    `continuousOn_exactLatentFlow_on`, `norm_autoencoder_sub_le_of_dist`.
  - Section 3.1.1(ii), Theorem 1 (`\label{thm:end-to-end}`, lines 471–555) and Remark 3
    (lines 579–582): `norm_eval_sub_flow_le`, `norm_eval_sub_flow_le_of_invariant`,
    `sSup_norm_eval_sub_flow_le_of_invariant`, `odeLatentTwin_uniform_approx`,
    `odeLatentTwin_nonvacuous_witness`, `thm_end_to_end_noninvariant_counterexample`.
  - Section 3.1.1(ii), identity-autoencoder note and Remark 1 (lines 467, 563–570):
    `norm_eval_idAutoencoder_sub_flow_le`, `sSup_norm_eval_idAutoencoder_sub_flow_le`.

## Formalization Notes

- In Section 3.1.1, Theorem 1 (`\label{thm:end-to-end}`, lines 471–555) of `arXiv:2509.20615v1`,
  the autoencoder reconstruction bound `sup_{x ∈ X} ‖d(e(x)) - x‖ ≤ ε_AE`
  and flow Lipschitz estimate are assumed on the compact set `X`, whereas proof step `(b.i)`
  (lines 522–526) applies `‖d(e(y)) - y‖ ≤ ε_AE` at `y = Φ(t₂, t₁, d(e(x₁)))` and step `(b.ii)`
  (lines 528–539) applies Grönwall Lipschitz continuity on `X` to `(d(e(x₁)), x₁)`.
  `Papers.arxiv_2509_20615.thm_end_to_end_noninvariant_counterexample` constructs a system on
  `E = Z = ℝ`, `X = [0, 1]`, `T = 1` satisfying Assumptions 1–4 (and `d(e(X)) ⊆ X`) with
  `ε_AE = ε_map = 0` where `Φ(1, 0, 1) = 2 ∉ X` and `‖Ψ_θ^{(0, 1)}(1) - Φ(1, 0, 1)‖ = 1 > 0`.
  `norm_eval_sub_flow_le`, `sSup_norm_eval_sub_flow_le_of_invariant`, and
  `odeLatentTwin_uniform_approx` establish the sharp repaired statements.
-/

public section

namespace Papers.arxiv_2509_20615

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 1. Exact Latent Flow Regularity (`ass:encoder`–`ass:decoder`) -/

section ExactLatentFlowRegularity

variable {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]

/-- Under Lipschitz continuity of `e` and `d` and joint continuity of `(t₁, t₂, x) ↦ Φ t₂ t₁ x` on
`[0, T]² × E`, the exact latent flow `(z₁, t₁, t₂) ↦ m*(z₁, t₁, t₂)` is jointly continuous on
`K × [0, T] × [0, T]` for every `K : Set Z`. -/
theorem continuousOn_exactLatentFlow (dlt : DynamicalLatentTwin E Z ℝ)
    (Φ : ℝ → ℝ → E → E) {T : ℝ} {L_e L_d : ℝ≥0} (K : Set Z)
    (he_lip : LipschitzWith L_e dlt.encode) (hd_lip : LipschitzWith L_d dlt.decode)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ Φ p.2.1 p.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ Set.univ)) :
    ContinuousOn (fun q : Z × ℝ × ℝ ↦ dlt.exactLatentFlow Φ q.1 q.2.1 q.2.2)
      (K ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
  simp only [DynamicalLatentTwin.exactLatentFlow_apply]
  have hreord : Continuous (fun q : Z × ℝ × ℝ ↦ (q.2.1, q.2.2, dlt.decode q.1)) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (hd_lip.continuous.comp continuous_fst))
  have hcomp : ContinuousOn (fun q : Z × ℝ × ℝ ↦ Φ q.2.2 q.2.1 (dlt.decode q.1))
      (K ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hΦ_cont.comp hreord.continuousOn fun _ ⟨_, ht₁, ht₂⟩ ↦ ⟨ht₁, ht₂, trivial⟩
  exact he_lip.continuous.comp_continuousOn hcomp

/-- Restricted-domain continuity of the exact latent flow when `e` is `L_e`-Lipschitz on `X`, `d` is
`L_d`-Lipschitz with `d(K) ⊆ X`, `X` is `Φ`-invariant on `[0, T]`, and `(t₁, t₂, x) ↦ Φ t₂ t₁ x` is
continuous on `[0, T]² × X`: the exact latent flow `(z₁, t₁, t₂) ↦ m*(z₁, t₁, t₂)` is jointly
continuous on `K × [0, T] × [0, T]`. -/
theorem continuousOn_exactLatentFlow_on (dlt : DynamicalLatentTwin E Z ℝ)
    (Φ : ℝ → ℝ → E → E) {X : Set E} {T : ℝ} {L_e L_d : ℝ≥0} (K : Set Z)
    (he_lip : LipschitzOnWith L_e dlt.encode X) (hd_lip : LipschitzWith L_d dlt.decode)
    (hd_mapsTo : Set.MapsTo dlt.decode K X)
    (hΦ_inv : ∀ x ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, Φ t₂ t₁ x ∈ X)
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ Φ p.2.1 p.1 p.2.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ X)) :
    ContinuousOn (fun q : Z × ℝ × ℝ ↦ dlt.exactLatentFlow Φ q.1 q.2.1 q.2.2)
      (K ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
  simp only [DynamicalLatentTwin.exactLatentFlow_apply]
  have hreord : Continuous (fun q : Z × ℝ × ℝ ↦ (q.2.1, q.2.2, dlt.decode q.1)) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (hd_lip.continuous.comp continuous_fst))
  have hcomp : ContinuousOn (fun q : Z × ℝ × ℝ ↦ Φ q.2.2 q.2.1 (dlt.decode q.1))
      (K ×ˢ Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hΦ_cont.comp hreord.continuousOn fun _ ⟨hz, ht₁, ht₂⟩ ↦ ⟨ht₁, ht₂, hd_mapsTo hz⟩
  exact he_lip.continuousOn.comp hcomp fun _ ⟨hz, ht₁, ht₂⟩ ↦
    hΦ_inv _ (hd_mapsTo hz) _ ht₁ _ ht₂

end ExactLatentFlowRegularity

/-! ### 2. End-to-End Latent Twin ODE Approximation (`thm:end-to-end`, Remarks 1 & 3) -/

section EndToEndApproximation

variable {E Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Z]

/-- Sharp pointwise error bound for a dynamical Latent Twin: when `d` is `L_d`-Lipschitz, `m`
approximates `m*` within `ε_map`, the autoencoder error `‖d(e(y)) - y‖ ≤ ε_AE` holds at both `x₁`
and `Φ(t₂, t₁, d(e(x₁)))`, and `Φ(t₂, t₁, ·)` satisfies the Grönwall Lipschitz estimate between
`d(e(x₁))` and `x₁`, we have both the horizon-local bound
`‖Ψ_θ^{(t₁, x₁)}(t₂) - Φ(t₂, t₁, x₁)‖ ≤ (1 + exp(L_G |t₂ - t₁|)) ε_AE + L_d ε_map` and the global
horizon bound `≤ (1 + exp(L_G T)) ε_AE + L_d ε_map`. -/
theorem norm_eval_sub_flow_le (dlt : DynamicalLatentTwin E Z ℝ)
    (Φ : ℝ → ℝ → E → E) {X : Set E} {T L_d L_G ε_AE ε_map : ℝ}
    (hLd : 0 ≤ L_d) (hLG : 0 ≤ L_G)
    (hd_lip : ∀ z₁ z₂ : Z, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ L_d * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ ε_map)
    (hAE_init : ∀ x₁ ∈ X, ‖dlt.autoencoder x₁ - x₁‖ ≤ ε_AE)
    (hAE_flow : ∀ x₁ ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dlt.autoencoder (Φ t₂ t₁ (dlt.autoencoder x₁)) - Φ t₂ t₁ (dlt.autoencoder x₁)‖ ≤ ε_AE)
    (hΦ_lip : ∀ x₁ ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ t₂ t₁ (dlt.autoencoder x₁) - Φ t₂ t₁ x₁‖ ≤
        Real.exp (L_G * |t₂ - t₁|) * ‖dlt.autoencoder x₁ - x₁‖)
    {x₁ : E} (hx₁ : x₁ ∈ X) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    ‖dlt.eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤
      (1 + Real.exp (L_G * |t₂ - t₁|)) * ε_AE + L_d * ε_map ∧
      ‖dlt.eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤
        (1 + Real.exp (L_G * T)) * ε_AE + L_d * ε_map := by
  have h_a :
      ‖dlt.decode (dlt.latentMap (dlt.encode x₁) t₁ t₂) -
          dlt.decode (dlt.exactLatentFlow Φ (dlt.encode x₁) t₁ t₂)‖ ≤ L_d * ε_map :=
    (hd_lip _ _).trans (mul_le_mul_of_nonneg_left (hmap (dlt.encode x₁) t₁ ht₁ t₂ ht₂) hLd)
  have h_b1 :
      ‖dlt.decode (dlt.exactLatentFlow Φ (dlt.encode x₁) t₁ t₂) -
          Φ t₂ t₁ (dlt.autoencoder x₁)‖ ≤ ε_AE := by
    simpa [DynamicalLatentTwin.exactLatentFlow_apply, DynamicalLatentTwin.autoencoder_apply] using
      hAE_flow x₁ hx₁ t₁ ht₁ t₂ ht₂
  have h_b2 :
      ‖Φ t₂ t₁ (dlt.autoencoder x₁) - Φ t₂ t₁ x₁‖ ≤
        Real.exp (L_G * |t₂ - t₁|) * ε_AE :=
    (hΦ_lip x₁ hx₁ t₁ ht₁ t₂ ht₂).trans
      (mul_le_mul_of_nonneg_left (hAE_init x₁ hx₁) (Real.exp_pos _).le)
  have hpt :
      ‖dlt.eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤
        (1 + Real.exp (L_G * |t₂ - t₁|)) * ε_AE + L_d * ε_map := by
    rw [DynamicalLatentTwin.eval_apply]
    have htri :
        ‖dlt.decode (dlt.latentMap (dlt.encode x₁) t₁ t₂) - Φ t₂ t₁ x₁‖ ≤
          ‖dlt.decode (dlt.latentMap (dlt.encode x₁) t₁ t₂) -
              dlt.decode (dlt.exactLatentFlow Φ (dlt.encode x₁) t₁ t₂)‖ +
            ‖dlt.decode (dlt.exactLatentFlow Φ (dlt.encode x₁) t₁ t₂) -
              Φ t₂ t₁ (dlt.autoencoder x₁)‖ +
            ‖Φ t₂ t₁ (dlt.autoencoder x₁) - Φ t₂ t₁ x₁‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    linarith
  have hεAE : 0 ≤ ε_AE := (norm_nonneg _).trans (hAE_init x₁ hx₁)
  have habs_le : |t₂ - t₁| ≤ T := by
    rw [abs_le]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hexp_le : Real.exp (L_G * |t₂ - t₁|) ≤ Real.exp (L_G * T) := by gcongr
  refine ⟨hpt, hpt.trans ?_⟩
  gcongr

/-- Invariant-domain specialization of `norm_eval_sub_flow_le`: when `d(e(X)) ⊆ X` and `X` is
forward/backward `Φ`-invariant on `[0, T]`, the autoencoder bound `sup_{x ∈ X} ‖d(e(x)) - x‖ ≤ ε_AE`
and flow Lipschitz bound on `X` alone suffice. -/
theorem norm_eval_sub_flow_le_of_invariant (dlt : DynamicalLatentTwin E Z ℝ)
    (Φ : ℝ → ℝ → E → E) {X : Set E} {T L_d L_G ε_AE ε_map : ℝ}
    (hLd : 0 ≤ L_d) (hLG : 0 ≤ L_G)
    (hd_lip : ∀ z₁ z₂ : Z, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ L_d * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ ε_map)
    (hAE : ∀ x ∈ X, ‖dlt.autoencoder x - x‖ ≤ ε_AE)
    (hAE_mapsTo : Set.MapsTo dlt.autoencoder X X)
    (hΦ_inv : ∀ x ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, Φ t₂ t₁ x ∈ X)
    (hΦ_lip : ∀ x ∈ X, ∀ y ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ t₂ t₁ x - Φ t₂ t₁ y‖ ≤ Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖)
    {x₁ : E} (hx₁ : x₁ ∈ X) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    ‖dlt.eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤
      (1 + Real.exp (L_G * T)) * ε_AE + L_d * ε_map :=
  (norm_eval_sub_flow_le dlt Φ hLd hLG hd_lip hmap hAE
    (fun _ hx₁ t₁ ht₁ t₂ ht₂ ↦ hAE _ (hΦ_inv _ (hAE_mapsTo hx₁) t₁ ht₁ t₂ ht₂))
    (fun _ hx₁ t₁ ht₁ t₂ ht₂ ↦ hΦ_lip _ (hAE_mapsTo hx₁) _ hx₁ t₁ ht₁ t₂ ht₂)
    hx₁ ht₁ ht₂).2

/-- Uniform supremum error bound over `[0, T]² × X` for a dynamical Latent Twin on a nonempty
`Φ`-invariant set `X`. -/
theorem sSup_norm_eval_sub_flow_le_of_invariant (dlt : DynamicalLatentTwin E Z ℝ)
    (Φ : ℝ → ℝ → E → E) {X : Set E} (hX_ne : X.Nonempty)
    {T L_d L_G ε_AE ε_map : ℝ} (hT : 0 ≤ T) (hLd : 0 ≤ L_d) (hLG : 0 ≤ L_G)
    (hd_lip : ∀ z₁ z₂ : Z, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ L_d * ‖z₁ - z₂‖)
    (hmap : ∀ z₁ : Z, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ ε_map)
    (hAE : ∀ x ∈ X, ‖dlt.autoencoder x - x‖ ≤ ε_AE)
    (hAE_mapsTo : Set.MapsTo dlt.autoencoder X X)
    (hΦ_inv : ∀ x ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, Φ t₂ t₁ x ∈ X)
    (hΦ_lip : ∀ x ∈ X, ∀ y ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖Φ t₂ t₁ x - Φ t₂ t₁ y‖ ≤ Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖) :
    sSup ((fun p : ℝ × ℝ × E ↦ ‖dlt.eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ X)) ≤
      (1 + Real.exp (L_G * T)) * ε_AE + L_d * ε_map := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  refine csSup_le ⟨_, ⟨(0, 0, x₀), ⟨left_mem_Icc.2 hT, left_mem_Icc.2 hT, hx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨t₁, t₂, x₁⟩, ⟨ht₁, ht₂, hx₁⟩, rfl⟩
  exact norm_eval_sub_flow_le_of_invariant dlt Φ hLd hLG hd_lip hmap hAE
    hAE_mapsTo hΦ_inv hΦ_lip hx₁ ht₁ ht₂

/-- End-to-end Carathéodory ODE Latent Twin uniform approximation theorem combining two-sided
Carathéodory well-posedness of `odeFlow G` with autoencoder and latent-map error bounds: there
exists `L_G > 0` on `X` such that every invariant-domain Latent Twin satisfies the uniform `sSup`
bound on `[0, T]² × X`. -/
theorem odeLatentTwin_uniform_approx [NormedSpace ℝ E] [CompleteSpace E]
    (G : E → ℝ → E) {T : ℝ} (hT : 0 ≤ T)
    (hmeas : ∀ x : E, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 T)))
    (hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
    (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 T) ∧
      ∀ x : E, ∀ t ∈ Set.Icc 0 T, ‖G x t‖ ≤ a t + b * ‖x‖)
    {X : Set E} (hX : IsCompact X) (hX_ne : X.Nonempty)
    (hΦ_inv : ∀ x ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x ∈ X) :
    ∃ L_G : ℝ, 0 < L_G ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
        ‖odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x -
            odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ y‖ ≤
          Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖) ∧
      ∀ (dlt : DynamicalLatentTwin E Z ℝ) {L_d ε_AE ε_map : ℝ},
        0 ≤ L_d →
        (∀ z₁ z₂ : Z, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ L_d * ‖z₁ - z₂‖) →
        (∀ z₁ : Z, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
          ‖dlt.latentMap z₁ t₁ t₂ -
              dlt.exactLatentFlow (odeFlow G hT hmeas hlocLip hgrowth) z₁ t₁ t₂‖ ≤ ε_map) →
        (∀ x ∈ X, ‖dlt.autoencoder x - x‖ ≤ ε_AE) →
        Set.MapsTo dlt.autoencoder X X →
        sSup ((fun p : ℝ × ℝ × E ↦
            ‖dlt.eval p.1 p.2.2 p.2.1 -
              odeFlow G hT hmeas hlocLip hgrowth p.2.1 p.1 p.2.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ X)) ≤
          (1 + Real.exp (L_G * T)) * ε_AE + L_d * ε_map := by
  obtain ⟨L, _, hLip⟩ := norm_odeFlow_sub_le_of_compact G hT hmeas hlocLip hgrowth hX
  let L_G : ℝ := max L 1
  have hLG_pos : 0 < L_G := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hLip' : ∀ x ∈ X, ∀ y ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ x -
          odeFlow G hT hmeas hlocLip hgrowth t₂ t₁ y‖ ≤
        Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖ := fun x hx y hy t₁ ht₁ t₂ ht₂ ↦ by
    refine (hLip ht₁ ht₂ x hx y hy).trans ?_
    have hexp : Real.exp (L * |t₂ - t₁|) ≤ Real.exp (L_G * |t₂ - t₁|) := by
      gcongr; exact le_max_left L 1
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  refine ⟨L_G, hLG_pos, hLip', ?_⟩
  intro dlt L_d ε_AE ε_map hLd hd_lip hmap hAE hAE_mapsTo
  exact sSup_norm_eval_sub_flow_le_of_invariant dlt (odeFlow G hT hmeas hlocLip hgrowth)
    hX_ne hT hLd hLG_pos.le hd_lip hmap hAE hAE_mapsTo hΦ_inv hLip'

/-- Neighborhood perturbation bound using the encoder Lipschitz constant `L_e`: if `e` is
`L_e`-Lipschitz, `d` is `L_d`-Lipschitz, and `y` lies within distance `δ` of a point `x ∈ X`,
then `‖d(e(y)) - y‖ ≤ (1 + L_d L_e) δ + ε_AE`. -/
theorem norm_autoencoder_sub_le_of_dist (dlt : DynamicalLatentTwin E Z ℝ)
    {X : Set E} {L_e L_d ε_AE δ : ℝ} (hLe : 0 ≤ L_e) (hLd : 0 ≤ L_d)
    (he_lip : ∀ x₁ x₂ : E, ‖dlt.encode x₁ - dlt.encode x₂‖ ≤ L_e * ‖x₁ - x₂‖)
    (hd_lip : ∀ z₁ z₂ : Z, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ L_d * ‖z₁ - z₂‖)
    (hAE : ∀ x ∈ X, ‖dlt.autoencoder x - x‖ ≤ ε_AE)
    {y x : E} (hx : x ∈ X) (hdist : ‖y - x‖ ≤ δ) :
    ‖dlt.autoencoder y - y‖ ≤ (1 + L_d * L_e) * δ + ε_AE := by
  have h1 : ‖dlt.autoencoder y - dlt.autoencoder x‖ ≤ L_d * L_e * ‖y - x‖ := by
    rw [DynamicalLatentTwin.autoencoder_apply, DynamicalLatentTwin.autoencoder_apply]
    calc
      ‖dlt.decode (dlt.encode y) - dlt.decode (dlt.encode x)‖ ≤
          L_d * ‖dlt.encode y - dlt.encode x‖ := hd_lip _ _
      _ ≤ L_d * (L_e * ‖y - x‖) := mul_le_mul_of_nonneg_left (he_lip y x) hLd
      _ = L_d * L_e * ‖y - x‖ := by ring
  have htri : ‖dlt.autoencoder y - y‖ ≤
      ‖dlt.autoencoder y - dlt.autoencoder x‖ + ‖dlt.autoencoder x - x‖ + ‖x - y‖ := by
    calc
      ‖dlt.autoencoder y - y‖ ≤
          ‖dlt.autoencoder y - dlt.autoencoder x‖ + ‖dlt.autoencoder x - y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖dlt.autoencoder y - dlt.autoencoder x‖ + (‖dlt.autoencoder x - x‖ + ‖x - y‖) := by
        gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by ring
  rw [norm_sub_rev x y] at htri
  have h2 : L_d * L_e * ‖y - x‖ ≤ L_d * L_e * δ :=
    mul_le_mul_of_nonneg_left hdist (mul_nonneg hLd hLe)
  linarith [hAE x hx]

end EndToEndApproximation

/-- Identity-autoencoder pointwise specialization: when `Z = E` and
`dlt = DynamicalLatentTwin.idAutoencoder m` (`e = id`, `d = id`), `ε_AE = 0` and `L_d = 1`, so the
error reduces directly to `ε_map`. -/
theorem norm_eval_idAutoencoder_sub_flow_le {E : Type*} [NormedAddCommGroup E]
    (m : E → ℝ → ℝ → E) (Φ : ℝ → ℝ → E → E) {T ε_map : ℝ}
    (hmap : ∀ x₁ : E, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖m x₁ t₁ t₂ - Φ t₂ t₁ x₁‖ ≤ ε_map)
    (x₁ : E) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) :
    ‖(DynamicalLatentTwin.idAutoencoder m).eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤ ε_map := by
  simpa [DynamicalLatentTwin.eval_idAutoencoder] using hmap x₁ t₁ ht₁ t₂ ht₂

/-- Identity-autoencoder uniform supremum specialization over `[0, T]² × X`:
`sup_{(t₁, t₂, x₁) ∈ [0, T]² × X} ‖(idAutoencoder m).eval t₁ x₁ t₂ - Φ t₂ t₁ x₁‖ ≤ ε_map`. -/
theorem sSup_norm_eval_idAutoencoder_sub_flow_le {E : Type*} [NormedAddCommGroup E]
    (m : E → ℝ → ℝ → E) (Φ : ℝ → ℝ → E → E) {X : Set E} (hX_ne : X.Nonempty)
    {T ε_map : ℝ} (hT : 0 ≤ T)
    (hmap : ∀ x₁ ∈ X, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖m x₁ t₁ t₂ - Φ t₂ t₁ x₁‖ ≤ ε_map) :
    sSup ((fun p : ℝ × ℝ × E ↦
        ‖(DynamicalLatentTwin.idAutoencoder m).eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
        (Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ X)) ≤ ε_map := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  refine csSup_le ⟨_, ⟨(0, 0, x₀), ⟨left_mem_Icc.2 hT, left_mem_Icc.2 hT, hx₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨t₁, t₂, x₁⟩, ⟨ht₁, ht₂, hx₁⟩, rfl⟩
  simpa [DynamicalLatentTwin.eval_idAutoencoder] using hmap x₁ hx₁ t₁ ht₁ t₂ ht₂

/-! ### 3. Intended-Domain Non-Vacuity Witness and Sharpness Counterexample -/

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for
`odeLatentTwin_uniform_approx`: a 2D rotation ODE `G(x, t) = (-x₁, x₀)` on `[0, 1]` over the
compact invariant unit disk `X = Metric.closedBall 0 1`, paired with a non-identity autoencoder
(`e(x) = (1/2) • x`, `d(z) = (9/5) • z`, `d ∘ e ≠ id`, `ε_AE = 1/10 > 0`, `L_d = 2 > 0`) and a
genuinely perturbed latent map `m(z₁, t₁, t₂) = m*(z₁, t₁, t₂) + (1/20, 0)` (`m ≠ m*`,
`ε_map = 1/20 > 0`). -/
theorem odeLatentTwin_nonvacuous_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let I : Set ℝ := Set.Icc 0 1
    let X : Set E := Metric.closedBall 0 1
    ∃ (G : E → ℝ → E)
      (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict I))
      (hlocLip : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
      (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ x, ∀ t ∈ I, ‖G x t‖ ≤ a t + b * ‖x‖)
      (Φ : ℝ → ℝ → E → E)
      (dlt : DynamicalLatentTwin E E ℝ),
      Φ = odeFlow G zero_le_one hmeas hlocLip hgrowth ∧
      IsCompact X ∧ X.Nonempty ∧
      dlt.autoencoder ≠ id ∧
      dlt.latentMap ≠ dlt.exactLatentFlow Φ ∧
      (∀ x₁ x₂, ‖dlt.encode x₁ - dlt.encode x₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖) ∧
      (∀ z₁ z₂, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ 2 * ‖z₁ - z₂‖) ∧
      (∀ z₁, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
        ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ 1 / 20) ∧
      (∀ x ∈ X, ‖dlt.autoencoder x - x‖ ≤ 1 / 10) ∧
      Set.MapsTo dlt.autoencoder X X ∧
      (∀ x ∈ X, ∀ t₁ ∈ I, ∀ t₂ ∈ I, Φ t₂ t₁ x ∈ X) ∧
      ∃ L_G : ℝ, 0 < L_G ∧
        (∀ x ∈ X, ∀ y ∈ X, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
          ‖Φ t₂ t₁ x - Φ t₂ t₁ y‖ ≤ Real.exp (L_G * |t₂ - t₁|) * ‖x - y‖) ∧
        sSup ((fun p : ℝ × ℝ × E ↦ ‖dlt.eval p.1 p.2.2 p.2.1 - Φ p.2.1 p.1 p.2.2‖) ''
            (I ×ˢ I ×ˢ X)) ≤
          (1 + Real.exp (L_G * 1)) * (1 / 10) + 2 * (1 / 20) := by
  dsimp only
  let G : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x _ ↦ WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
  have hG_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖G x 0‖ = ‖x‖ := fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; simp [G, Fin.sum_univ_two, add_comm]
  have hG_sub : ∀ x y : EuclideanSpace ℝ (Fin 2), G x 0 - G y 0 = G (x - y) 0 := fun x y ↦ by
    ext i; fin_cases i <;> simp [G]; ring
  have hcont : ∀ x : EuclideanSpace ℝ (Fin 2), ContinuousOn (fun t ↦ G x t) (Set.Icc 0 1) :=
    fun _ ↦ continuousOn_const
  have hmeas : ∀ x : EuclideanSpace ℝ (Fin 2),
      AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 1,
        LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R) := by
    intro _ _
    refine ⟨1, fun _ _ ↦ LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    change ‖G x 0 - G y 0‖ ≤ ‖x - y‖
    rw [hG_sub, hG_norm]
  have hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc 0 1, ‖G x t‖ ≤ a t + b * ‖x‖ :=
    ⟨fun _ ↦ 0, 1, zero_le_one, integrableOn_zero, fun x _ _ ↦ by
      change ‖G x 0‖ ≤ 0 + 1 * ‖x‖; rw [hG_norm, zero_add, one_mul]⟩
  let Φ := odeFlow G zero_le_one hmeas hlocLip hgrowth
  have hΦ_inv : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      Φ t₂ t₁ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx t₁ ht₁ t₂ ht₂
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Φ s t₁ x
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
      continuousOn_odeFlow_time G zero_le_one hmeas hlocLip hgrowth ht₁ x
    have hγ_deriv : ∀ s ∈ Set.Icc 0 1, HasDerivWithinAt γ (G (γ s) s) (Set.Icc 0 1) s :=
      fun s hs ↦ hasDerivWithinAt_odeFlow_of_continuousOn G zero_le_one hmeas hlocLip hgrowth hcont
        ht₁ hs x
    have hsq : ∀ r : ℝ,
        ‖γ r‖ ^ 2 = (γ r).ofLp 0 * (γ r).ofLp 0 + (γ r).ofLp 1 * (γ r).ofLp 1 := fun r ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp [sq]
    have hnsq_deriv : ∀ s ∈ Set.Icc 0 1,
        HasDerivWithinAt (fun r ↦ ‖γ r‖ ^ 2) 0 (Set.Icc 0 1) s := fun s hs ↦ by
      have hd0 : HasDerivWithinAt (fun r ↦ (γ r).ofLp 0) (-(γ s).ofLp 1) (Set.Icc 0 1) s :=
        (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ_deriv s hs)
      have hd1 : HasDerivWithinAt (fun r ↦ (γ r).ofLp 1) ((γ s).ofLp 0) (Set.Icc 0 1) s :=
        (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivWithinAt s
          (hγ_deriv s hs)
      have hsum := (hd0.mul hd0).add (hd1.mul hd1)
      rw [show -(γ s).ofLp 1 * (γ s).ofLp 0 + (γ s).ofLp 0 * -(γ s).ofLp 1 +
          ((γ s).ofLp 0 * (γ s).ofLp 1 + (γ s).ofLp 1 * (γ s).ofLp 0) = 0 by ring] at hsum
      exact hsum.congr (fun r _ ↦ hsq r) (hsq s)
    have hnsq_eq : ‖γ t₂‖ ^ 2 = ‖γ t₁‖ ^ 2 := by
      rcases le_total t₁ t₂ with hle | hle
      · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hγ_cont.norm.pow 2 |>.mono (Icc_subset_Icc ht₁.1 ht₂.2))
          (fun s hs ↦
            (hnsq_deriv s ⟨(ht₁.1.trans_lt hs.1).le, (hs.2.trans_le ht₂.2).le⟩).hasDerivAt
            (Icc_mem_nhds (ht₁.1.trans_lt hs.1) (hs.2.trans_le ht₂.2)))
          intervalIntegrable_const
        simp only [Pi.pow_apply, intervalIntegral.integral_zero] at hint; linarith
      · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
          (hγ_cont.norm.pow 2 |>.mono (Icc_subset_Icc ht₂.1 ht₁.2))
          (fun s hs ↦
            (hnsq_deriv s ⟨(ht₂.1.trans_lt hs.1).le, (hs.2.trans_le ht₁.2).le⟩).hasDerivAt
            (Icc_mem_nhds (ht₂.1.trans_lt hs.1) (hs.2.trans_le ht₁.2)))
          intervalIntegrable_const
        simp only [Pi.pow_apply, intervalIntegral.integral_zero] at hint; linarith
    have hnorm_eq : ‖γ t₂‖ = ‖x‖ := by
      rw [show γ t₁ = x from odeFlow_self G zero_le_one hmeas hlocLip hgrowth ht₁ x] at hnsq_eq
      nlinarith [norm_nonneg (γ t₂), norm_nonneg x]
    exact hnorm_eq.le.trans hx
  let δ_vec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 20, 0]
  have hδ_norm : ‖δ_vec‖ = 1 / 20 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [δ_vec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    rw [show (1 / 20 : ℝ) ^ 2 + 0 ^ 2 = (1 / 20 : ℝ) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  let dlt : DynamicalLatentTwin (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ :=
    { encode := fun x ↦ (1 / 2 : ℝ) • x
      decode := fun z ↦ (9 / 5 : ℝ) • z
      latentMap := fun z₁ t₁ t₂ ↦ (1 / 2 : ℝ) • Φ t₂ t₁ ((9 / 5 : ℝ) • z₁) + δ_vec }
  have hdlt_ae_ne : dlt.autoencoder ≠ id := fun hid ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0)
      (congrFun hid (WithLp.toLp 2 ![1, 0]))
    simp only [DynamicalLatentTwin.autoencoder_apply, dlt, id_eq, PiLp.smul_apply,
      smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at hc
    norm_num at hc
  have hdlt_map_ne : dlt.latentMap ≠ dlt.exactLatentFlow Φ := fun hmeq ↦ by
    have h0 := congrFun (congrFun (congrFun hmeq 0) 0) 0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp only [DynamicalLatentTwin.exactLatentFlow_apply, dlt, PiLp.add_apply,
      δ_vec, Fin.isValue, Matrix.cons_val_zero] at hc
    linarith
  have he_lip : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      ‖dlt.encode x₁ - dlt.encode x₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ :=
    fun x₁ x₂ ↦ by
      rw [show dlt.encode x₁ - dlt.encode x₂ = (1 / 2 : ℝ) • (x₁ - x₂) by simp [dlt, smul_sub],
        norm_smul, Real.norm_of_nonneg (by positivity)]
  have hd_lip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ 2 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    rw [show dlt.decode z₁ - dlt.decode z₂ = (9 / 5 : ℝ) • (z₁ - z₂) by simp [dlt, smul_sub],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (z₁ - z₂)]
  have hAE_eq : ∀ x : EuclideanSpace ℝ (Fin 2), dlt.autoencoder x = (9 / 10 : ℝ) • x := fun x ↦ by
    simp only [DynamicalLatentTwin.autoencoder_apply, dlt, smul_smul]; norm_num
  have hAE : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖dlt.autoencoder x - x‖ ≤ 1 / 10 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsub : dlt.autoencoder x - x = (-1 / 10 : ℝ) • x := by
      rw [hAE_eq x]; nth_rw 2 [← one_smul ℝ x]; rw [← sub_smul]; norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs]; norm_num; linarith
  have hAE_mapsTo :
      Set.MapsTo dlt.autoencoder (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [hAE_eq x, norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
  have hmap : ∀ z₁ : EuclideanSpace ℝ (Fin 2), ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ 1 / 20 := fun z₁ t₁ _ t₂ _ ↦ by
    have hsub : dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂ = δ_vec := by
      rw [DynamicalLatentTwin.exactLatentFlow_apply]
      exact add_sub_cancel_left _ _
    rw [hsub, hδ_norm]
  obtain ⟨L_G, hLG, hLip, hbound⟩ :=
    odeLatentTwin_uniform_approx (Z := EuclideanSpace ℝ (Fin 2)) G zero_le_one hmeas hlocLip
      hgrowth (ProperSpace.isCompact_closedBall 0 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      hΦ_inv
  exact ⟨G, hmeas, hlocLip, hgrowth, Φ, dlt, rfl, ProperSpace.isCompact_closedBall 0 1,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, hdlt_ae_ne, hdlt_map_ne, he_lip, hd_lip, hmap,
    hAE, hAE_mapsTo, hΦ_inv, L_G, hLG, hLip,
    hbound dlt zero_le_two hd_lip hmap hAE hAE_mapsTo⟩

/-- Sharpness counterexample demonstrating that domain invariance cannot be omitted from the
uniform Latent Twin ODE approximation bound: on `E = Z = ℝ`, `T = 1`, `G(x, t) = 1` (with
Carathéodory flow `Φ(t₂, t₁, x₁) = x₁ + (t₂ - t₁)`), compact set `X = [0, 1]`, `e(x) = x`
(`L_e = 1`), `d(z) = max 0 (min 1 z)` (`L_d = 1`, mapping `Z` into `X`), and continuous
`m = m*`, every hypothesis of Assumptions 1–4 holds both with `ε_AE = ε_map = 0` and with
strictly positive `ε_AE > 0, ε_map > 0` (`(1 + exp(1 · 1)) ε_AE + 1 · ε_map = 1 / 2`), yet `X` is
not forward `Φ`-invariant and `‖Ψ_θ^{(0, 1)}(1) - Φ(1, 0, 1)‖ = 1 > 1 / 2 > 0`. -/
theorem thm_end_to_end_noninvariant_counterexample :
    let I : Set ℝ := Set.Icc 0 1
    let ε_AE : ℝ := 1 / (4 * (1 + Real.exp 1))
    let ε_map : ℝ := 1 / 4
    ∃ (G : ℝ → ℝ → ℝ)
      (hmeas : ∀ x, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict I))
      (hlocLip : ∀ R : ℝ, 0 ≤ R →
        ∃ K : ℝ≥0, ∀ t ∈ I, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R))
      (hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a I ∧
        ∀ x, ∀ t ∈ I, ‖G x t‖ ≤ a t + b * ‖x‖)
      (Φ : ℝ → ℝ → ℝ → ℝ)
      (dlt : DynamicalLatentTwin ℝ ℝ ℝ),
      Φ = odeFlow G zero_le_one hmeas hlocLip hgrowth ∧
      IsCompact I ∧ I.Nonempty ∧ 0 < ε_AE ∧ 0 < ε_map ∧
      (∀ x y : ℝ, ‖dlt.encode x - dlt.encode y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ z₁ z₂ : ℝ, ‖dlt.decode z₁ - dlt.decode z₂‖ ≤ 1 * ‖z₁ - z₂‖) ∧
      (∀ z : ℝ, dlt.decode z ∈ I) ∧
      Continuous (fun q : ℝ × ℝ × ℝ ↦ dlt.latentMap q.1 q.2.1 q.2.2) ∧
      (∀ x ∈ I, ‖dlt.autoencoder x - x‖ ≤ 0 ∧ ‖dlt.autoencoder x - x‖ ≤ ε_AE) ∧
      Set.MapsTo dlt.autoencoder I I ∧
      (∀ z₁ : ℝ, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
        ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ 0 ∧
          ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ ε_map) ∧
      (∀ x y : ℝ, ∀ t₁ ∈ I, ∀ t₂ ∈ I,
        ‖Φ t₂ t₁ x - Φ t₂ t₁ y‖ ≤ Real.exp ((1 : ℝ) * |t₂ - t₁|) * ‖x - y‖) ∧
      (0 : ℝ) ∈ I ∧ (1 : ℝ) ∈ I ∧
      ‖dlt.eval (0 : ℝ) (1 : ℝ) (1 : ℝ) - Φ (1 : ℝ) (0 : ℝ) (1 : ℝ)‖ = 1 ∧
      (1 + Real.exp ((1 : ℝ) * 1)) * 0 + 1 * 0 <
        ‖dlt.eval (0 : ℝ) (1 : ℝ) (1 : ℝ) - Φ (1 : ℝ) (0 : ℝ) (1 : ℝ)‖ ∧
      (1 + Real.exp ((1 : ℝ) * 1)) * ε_AE + 1 * ε_map <
        ‖dlt.eval (0 : ℝ) (1 : ℝ) (1 : ℝ) - Φ (1 : ℝ) (0 : ℝ) (1 : ℝ)‖ := by
  dsimp only
  let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hcont : ∀ x : ℝ, ContinuousOn (fun t ↦ G x t) (Set.Icc 0 1) := fun _ ↦ continuousOn_const
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun t ↦ G x t) (volume.restrict (Set.Icc 0 1)) :=
    fun _ ↦ aestronglyMeasurable_const
  have hlocLip : ∀ R : ℝ, 0 ≤ R →
      ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 1, LipschitzOnWith K (fun x ↦ G x t) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨0, fun _ _ ↦ LipschitzWith.lipschitzOnWith
      (LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [G])⟩
  have hgrowth : ∃ (a : ℝ → ℝ) (b : ℝ), 0 ≤ b ∧ IntegrableOn a (Set.Icc 0 1) ∧
      ∀ x, ∀ t ∈ Set.Icc 0 1, ‖G x t‖ ≤ a t + b * ‖x‖ :=
    ⟨fun _ ↦ 1, 0, le_rfl, continuousOn_const.integrableOn_Icc, fun _ _ _ ↦ by simp [G]⟩
  let Φ := odeFlow G zero_le_one hmeas hlocLip hgrowth
  have hΦ_eq : ∀ t₂ ∈ Set.Icc 0 1, ∀ t₁ ∈ Set.Icc 0 1, ∀ x₁ : ℝ,
      Φ t₂ t₁ x₁ = x₁ + (t₂ - t₁) := fun t₂ ht₂ t₁ ht₁ x₁ ↦ by
    simpa using (eq_odeFlow_of_hasDerivWithinAt G zero_le_one hmeas hlocLip hgrowth hcont
      (by fun_prop) (fun s _ ↦ (by simpa using ((hasDerivAt_id s).sub_const t₁).const_add x₁ :
        HasDerivAt (fun r ↦ x₁ + (r - t₁)) 1 s).hasDerivWithinAt) ht₁ ht₂).symm
  let clamp01 : ℝ → ℝ := fun z ↦ max 0 (min 1 z)
  have hclamp_lip : ∀ z₁ z₂ : ℝ, ‖clamp01 z₁ - clamp01 z₂‖ ≤ 1 * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
    dsimp only [clamp01]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, max_comm 0 (min 1 z₁), max_comm 0 (min 1 z₂)]
    have hmin : |min 1 z₁ - min 1 z₂| ≤ |z₁ - z₂| := by
      have h1 : min 1 z₁ - min 1 z₂ = -(max (-z₁) (-1) - max (-z₂) (-1)) := by
        linarith [max_neg_neg 1 z₁, max_neg_neg 1 z₂, max_comm (-1) (-z₁), max_comm (-1) (-z₂)]
      rw [h1, abs_neg]
      simpa only [neg_sub_neg, abs_sub_comm z₂ z₁] using abs_max_sub_max_le_abs (-z₁) (-z₂) (-1)
    exact (abs_max_sub_max_le_abs (min 1 z₁) (min 1 z₂) 0).trans hmin
  have hclamp_mem : ∀ z : ℝ, clamp01 z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_id : ∀ x ∈ Set.Icc (0 : ℝ) 1, clamp01 x = x := fun x hx ↦ by
    simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]
  let dlt : DynamicalLatentTwin ℝ ℝ ℝ :=
    { encode := id, decode := clamp01, latentMap := fun z₁ t₁ t₂ ↦ clamp01 z₁ + (t₂ - t₁) }
  have hεAE_pos : 0 < 1 / (4 * (1 + Real.exp 1)) := by positivity
  have hAE : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ‖dlt.autoencoder x - x‖ ≤ 0 ∧ ‖dlt.autoencoder x - x‖ ≤ 1 / (4 * (1 + Real.exp 1)) :=
    fun x hx ↦ by
      have hz : ‖dlt.autoencoder x - x‖ = 0 := by
        simp [DynamicalLatentTwin.autoencoder_apply, dlt, hclamp_id x hx]
      rw [hz]; exact ⟨le_rfl, hεAE_pos.le⟩
  have hAE_mapsTo : Set.MapsTo dlt.autoencoder (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ by simpa [DynamicalLatentTwin.autoencoder_apply, dlt, hclamp_id x hx] using hx
  have hmap : ∀ z₁ : ℝ, ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ 0 ∧
        ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ ≤ 1 / 4 :=
    fun z₁ t₁ ht₁ t₂ ht₂ ↦ by
      have hz : ‖dlt.latentMap z₁ t₁ t₂ - dlt.exactLatentFlow Φ z₁ t₁ t₂‖ = 0 := by
        rw [DynamicalLatentTwin.exactLatentFlow_apply, hΦ_eq t₂ ht₂ t₁ ht₁ (dlt.decode z₁)]
        simp [dlt]
      rw [hz]; exact ⟨le_rfl, by norm_num⟩
  have hΦ_lip : ∀ x y : ℝ, ∀ t₁ ∈ Set.Icc 0 1, ∀ t₂ ∈ Set.Icc 0 1,
      ‖Φ t₂ t₁ x - Φ t₂ t₁ y‖ ≤ Real.exp ((1 : ℝ) * |t₂ - t₁|) * ‖x - y‖ :=
    fun x y t₁ ht₁ t₂ ht₂ ↦ by
      rw [hΦ_eq t₂ ht₂ t₁ ht₁ x, hΦ_eq t₂ ht₂ t₁ ht₁ y, add_sub_add_right_eq_sub]
      exact (one_mul ‖x - y‖).symm.le.trans
        (mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (norm_nonneg _))
  have heval : ‖dlt.eval 0 1 1 - Φ 1 0 1‖ = 1 := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := right_mem_Icc.2 zero_le_one
    rw [hΦ_eq 1 h1 0 h0 1]
    simp only [DynamicalLatentTwin.eval_apply, dlt, id_eq, hclamp_id 1 h1, sub_zero]
    norm_num [show clamp01 2 = 1 by norm_num [clamp01]]
  have hpos_bnd :
      (1 + Real.exp ((1 : ℝ) * 1)) * (1 / (4 * (1 + Real.exp 1))) + 1 * (1 / 4) < 1 := by
    have hne : (1 : ℝ) + Real.exp 1 ≠ 0 := by positivity
    rw [mul_one]; field_simp [hne]; norm_num
  exact ⟨G, hmeas, hlocLip, hgrowth, Φ, dlt, rfl, isCompact_Icc, ⟨0, left_mem_Icc.2 zero_le_one⟩,
    hεAE_pos, by norm_num, fun x y ↦ by simp [dlt], hclamp_lip, hclamp_mem,
    by dsimp [dlt, clamp01]; fun_prop, hAE, hAE_mapsTo, hmap, hΦ_lip,
    left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, heval,
    by rw [heval]; norm_num, by rwa [heval]⟩

end Papers.arxiv_2509_20615
