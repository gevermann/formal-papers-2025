module

public import Papers.arxiv_2512_08601.FVIComplexity
public import Papers.arxiv_2512_08601.SPPExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Markov Concentration and End-to-End Combinatorial Optimization Bridge

Formalization of Markov probability concentration (`L1305`) and end-to-end CO greedy decoding
from FVI (`L1370–1376`) in Section 4.7 of Davidovich–Shtern–Wasserkrug–Megiddo
(`arXiv:2512.08601v1`), under standard Lean axioms:

- `fvi_markov_prob_tendsto`: convergence `E[‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] → 0` yields convergence in
  probability `Pr[ε ≤ ‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] → 0`.
- `coro_fvi_high_prob_vStar_bound`: finite-horizon high-probability `V*` error bound
  `‖V_{θ̃_T} - V*‖_{τ, ∞} < ε + (1 / (1 - γ)) ‖V* - Π^σ_Θ V*‖_{τ, ∞}` with probability
  `≥ 1 - α_fail`.
- `coro_fvi_co_approx_bridge`: end-to-end Karp–Held DDP greedy solution extraction with
  probability `≥ 1 - α_fail` when `ε + err_proj / (1 - γ) ≤ eps0`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_08601

section MarkovAndCOBridge

/-- **Markov Probability Concentration (`L1305`)**: convergence `E[‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] → 0`
yields convergence in probability `Pr[ε ≤ ‖V_{θ̃_T} - Ṽ*‖_{τ, ∞}] → 0` for every `ε > 0`. -/
theorem fvi_markov_prob_tendsto {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Type*} [TopologicalSpace P] {s_infty : S} {K : ℕ}
    (scheme : ApproxScheme S s_infty P K) (B : (S → ℝ) → (S → ℝ)) (σ : PMF S)
    {τ : S → ℝ} (hτ_pos : ∀ s : S, 0 < τ s) (VtildeStar : S → ℝ) (n_seq : ℕ → ℕ)
    (est : ∀ k : ℕ, (S → ℝ) → (Fin (n_seq k) → S) → P → P) (θ₀ : P)
    (hlim : Tendsto (fun T : ℕ ↦
        ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
          tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)
          ∂fviProdMeasure σ n_seq T)
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ T : ℕ, (fviProdMeasure σ n_seq T).real
        {ω : ∀ i : Fin T, Fin (n_seq i.1) → S |
          ε ≤ tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)} ≤
        (1 / ε) * ∫ ω : ∀ i : Fin T, Fin (n_seq i.1) → S,
          tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)
          ∂fviProdMeasure σ n_seq T) ∧
      Tendsto (fun T : ℕ ↦ (fviProdMeasure σ n_seq T).real
          {ω : ∀ i : Fin T, Fin (n_seq i.1) → S |
            ε ≤ tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)})
        atTop (𝓝 0) := by
  have hbd : ∀ T : ℕ, (fviProdMeasure σ n_seq T).real
      {ω | ε ≤ tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)} ≤
      (1 / ε) * ∫ ω, tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)
        ∂fviProdMeasure σ n_seq T := fun T ↦ by
    have : IsProbabilityMeasure (fviProdMeasure σ n_seq T) :=
      fviProdMeasure_isProbability σ n_seq T
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := fviProdMeasure σ n_seq T)
      (f := fun ω ↦ tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar))
      (Eventually.of_forall fun ω ↦ tauNorm_nonneg hτ_pos _) Integrable.of_finite ε
    refine le_of_mul_le_mul_left ?_ hε
    calc
      ε * (fviProdMeasure σ n_seq T).real
          {ω | ε ≤ tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)}
          ≤ ∫ ω, tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)
              ∂fviProdMeasure σ n_seq T := by
            simpa only [measureReal_def] using hm
      _ = ε * ((1 / ε) * ∫ ω,
              tauNorm τ (scheme.val (fviTraj scheme B est θ₀ ω T) - VtildeStar)
              ∂fviProdMeasure σ n_seq T) := by
            field_simp [hε.ne']
  refine ⟨hbd, squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbd ?_⟩
  simpa [mul_zero] using hlim.const_mul (1 / ε)

/-- **High-probability `V*` bound (`L1370–1373`)**: combining `coro_fvi` (at tolerance
`α_fail * ε`) with Markov's inequality and `prop_pvi` guarantees that with probability
`≥ 1 - α_fail`, `‖V_{θ̃_T} - V*‖_{τ, ∞} < ε + (1 / (1 - γ)) ‖V* - Π^σ_Θ V*‖_{τ, ∞}`. -/
theorem coro_fvi_high_prob_vStar_bound {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S] {s_infty : S}
    {P_mdp : S → A → PMF S} {r : S → A → ℝ} {d N K : ℕ}
    (habs : IsAbsorbingState P_mdp r s_infty) (L_layer : LayeredStructure P_mdp s_infty d)
    {τ_seq : Fin (d + 2) → ℝ} (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq)
    (σ : PMF S) (hσ_pos : ∀ s ≠ s_infty, 0 < (σ s).toReal)
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    (hconv_param : Convex ℝ scheme.paramSet) (b : S → ℝ) (φ : S → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) {L : S → ℝ} (hL : IsStateLipschitz scheme L)
    {γ : ℝ} (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet P_mdp r s_infty
      (tauFn L_layer.layer τ_seq) γ)
    {ρ_init : ℝ} (hρ_nn : 0 ≤ ρ_init)
    (hρ_init : ∀ θ ∈ scheme.paramSet,
      tauNorm (tauFn L_layer.layer τ_seq) (scheme.val θ - pviLimit hcontr) ≤ ρ_init)
    (hD_pos : 0 < Metric.diam scheme.paramSet) {ε₀ δ δ_κ η ε α_fail : ℝ}
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδ_κ : 0 < δ_κ)
    (hη : 0 < η) (hη_lip : η * affineGradLip φ ≤ 1)
    (hε : 0 < ε) (hα_fail : 0 < α_fail)
    {θ₀ : EuclideanSpace ℝ (Fin N)} (hθ₀ : θ₀ ∈ scheme.paramSet) :
    let σR : S → ℝ := fun s ↦ (σ s).toReal
    let τ : S → ℝ := tauFn L_layer.layer τ_seq
    let VStar : S → ℝ := undiscOptValue habs L_layer hτ_seq hanti
    let ρ' : ℝ := (Real.sqrt ε₀ / (1 - γ)) *
      (2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ)
    let T : ℕ := fviCoroHorizon γ δ ρ_init ρ' (α_fail * ε)
    let ω : ℝ := omegaUniform habs L_layer hτ_seq hanti σ scheme L γ
    let κ_hat : ℝ := kappaUniformStar habs L_layer hτ_seq hanti σ scheme L γ + δ_κ
    let ν : ℝ := 2 + ε₀ / (16 * κ_hat * Metric.diam scheme.paramSet)
    let n_seq : ℕ → ℕ := fun t ↦ fviSampleCount N ω κ_hat ν (Metric.diam scheme.paramSet)
      (fviGeomEps ε₀ δ t)
    let c_seq : ℕ → ℕ := fun t ↦ fviPgdSteps (Metric.diam scheme.paramSet) η (fviGeomEps ε₀ δ t)
    let est : ∀ k : ℕ, (S → ℝ) → (Fin (n_seq k) → S) →
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k Vtarget samples θ_curr ↦
        PGD.pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) η θ_curr (c_seq k)
    let μT := fviProdMeasure σ n_seq T
    let err_proj : ℝ := tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar)
    μT.real {ω_s | ε ≤ tauNorm τ
        (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - pviLimit hcontr)} ≤
        α_fail ∧
      1 - α_fail ≤ μT.real {ω_s |
        tauNorm τ (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - VStar) <
          ε + (1 / (1 - γ)) * err_proj} := by
  intro σR τ VStar ρ' T ω κ_hat ν n_seq c_seq est μT err_proj
  have : IsProbabilityMeasure μT := fviProdMeasure_isProbability σ n_seq T
  have h1γ : 0 < 1 - γ := sub_pos.mpr hcontr.γ_lt_one
  have hτ_pos : ∀ s : S, 0 < τ s := tauFn_pos L_layer.layer hτ_seq
  have hcor := (coro_fvi habs L_layer hτ_seq hanti σ hσ_pos scheme hconv_param b φ haff hL hcontr
    hρ_nn hρ_init hD_pos hε₀ hδ hδ_κ hη hη_lip hθ₀).2.1 (α_fail * ε) (mul_pos hα_fail hε)
  have hmarkov : μT.real {ω_s | ε ≤ tauNorm τ
      (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - pviLimit hcontr)} ≤
      α_fail := by
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := μT)
      (f := fun ω_s ↦ tauNorm τ
        (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - pviLimit hcontr))
      (Eventually.of_forall fun ω_s ↦ tauNorm_nonneg hτ_pos _) Integrable.of_finite ε
    have hmul : ε * μT.real {ω_s | ε ≤ tauNorm τ
        (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) -
          pviLimit hcontr)} ≤ ε * α_fail := by
      linarith [hm, hcor]
    exact le_of_mul_le_mul_left hmul hε
  have hpvi := (prop_pvi scheme.valSet_nonempty scheme.isCompact_valSet
    habs L_layer hτ_seq hanti hcontr).2.2.2.1
  have hlim_vstar : tauNorm τ (pviLimit hcontr - VStar) ≤ (1 / (1 - γ)) * err_proj := by
    dsimp only [τ, VStar, σR, err_proj] at hpvi ⊢
    have heq : pviLimit hcontr - VStar =
        (pviLimit hcontr - sigmaProj σR scheme.valSet VStar) +
          (sigmaProj σR scheme.valSet VStar - VStar) := by ext s; simp
    have htri : tauNorm τ (pviLimit hcontr - VStar) ≤
        tauNorm τ (pviLimit hcontr - sigmaProj σR scheme.valSet VStar) + err_proj := by
      rw [heq]
      exact (tauNorm_add_le hτ_pos _ _).trans_eq
        (congrArg (_ + ·) (tauNorm_sub_comm τ (sigmaProj σR scheme.valSet VStar) VStar))
    dsimp only [τ, VStar, σR, err_proj] at htri
    refine htri.trans ?_
    calc
      tauNorm (tauFn L_layer.layer τ_seq)
          (pviLimit hcontr -
            sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
              (undiscOptValue habs L_layer hτ_seq hanti)) +
          tauNorm (tauFn L_layer.layer τ_seq)
            (undiscOptValue habs L_layer hτ_seq hanti -
              sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
                (undiscOptValue habs L_layer hτ_seq hanti))
          ≤ (γ / (1 - γ)) * tauNorm (tauFn L_layer.layer τ_seq)
              (undiscOptValue habs L_layer hτ_seq hanti -
                sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
                  (undiscOptValue habs L_layer hτ_seq hanti)) +
            tauNorm (tauFn L_layer.layer τ_seq)
              (undiscOptValue habs L_layer hτ_seq hanti -
                sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
                  (undiscOptValue habs L_layer hτ_seq hanti)) :=
            add_le_add hpvi le_rfl
      _ = (1 / (1 - γ)) * tauNorm (tauFn L_layer.layer τ_seq)
              (undiscOptValue habs L_layer hτ_seq hanti -
                sigmaProj (fun s ↦ (σ s).toReal) scheme.valSet
                  (undiscOptValue habs L_layer hτ_seq hanti)) := by
            field_simp [h1γ.ne']; ring
  let B := {ω_s : ∀ i : Fin T, Fin (n_seq i.1) → S |
    ε ≤ tauNorm τ (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) -
      pviLimit hcontr)}
  let G := {ω_s : ∀ i : Fin T, Fin (n_seq i.1) → S |
    tauNorm τ (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - VStar) <
      ε + (1 / (1 - γ)) * err_proj}
  have hsub : Bᶜ ⊆ G := fun ω_s hω_s ↦ by
    have hlt : tauNorm τ
        (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - pviLimit hcontr) < ε :=
      lt_of_not_ge hω_s
    have htri : tauNorm τ
        (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - VStar) ≤
        tauNorm τ
          (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - pviLimit hcontr) +
        tauNorm τ (pviLimit hcontr - VStar) := by
      have heq : scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - VStar =
          (scheme.val (fviTraj scheme (undiscBellman P_mdp r) est θ₀ ω_s T) - pviLimit hcontr) +
            (pviLimit hcontr - VStar) := by ext s; simp
      rw [heq]; exact tauNorm_add_le hτ_pos _ _
    exact htri.trans_lt (add_lt_add_of_lt_of_le hlt hlim_vstar)
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hcompl : μT.real Bᶜ = 1 - μT.real B := by
    have hadd := measureReal_add_measureReal_compl (μ := μT) hB_meas
    rw [probReal_univ] at hadd
    linarith
  have hgood_prob : 1 - α_fail ≤ μT.real G := by
    calc
      1 - α_fail ≤ 1 - μT.real B := by linarith
      _ = μT.real Bᶜ := hcompl.symm
      _ ≤ μT.real G := measureReal_mono hsub
  exact ⟨hmarkov, hgood_prob⟩

/-- **End-to-End CO Solution Extraction Bridge (`L1376`)**:
joining `coro_fvi_high_prob_vStar_bound` with `thm_approximation` and `prop_VStar_co_problem`,
for any Karp–Held CO MDP `(P, r)` and approximation scheme with expressivity gap satisfying
`ε + (1 / (1 - γ)) ‖V* - Π^σ_Θ V*‖_{τ, ∞} ≤ eps0`, FVI outputs a parameter `θ̃_T` such that with
probability `≥ 1 - α_fail`, any greedy policy `π` w.r.t. `V_{θ̃_T}` decodes a feasible CO
solution `y ∈ P.feasible` with optimality gap `≤ 2 (ε + err_proj / (1 - γ)) τ₀ (d_Π + 1)`. -/
theorem coro_fvi_co_approx_bridge {C A : Type*} [Nonempty A] (P : DDP C A)
    (r : List A → List A → Prop) (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (hpart : HasPartialToFeasible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (M : ℝ) (c : C)
    (hM_co : ∀ z ∉ P.stateInfty, khExtension P r hKH z c - M ≤ P.optVal hfin c)
    (hM_feas : ∀ s ≠ khStateInfty P r hfin, s ∉ (khSDP P r hKH).final → ∀ a' : A,
      (khSDP P r hKH).step s a' ≠ khStateInfty P r hfin →
      0 < M + modifiedReward P r hfin hKH M s a' c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step s a') c)
    {τ_seq : Fin (P.depth hfin + 2) → ℝ} (hτ_seq : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq)
    [Fintype (Quot r)] [DecidableEq (Quot r)] [Fintype A]
    [MeasurableSpace (Quot r)] [MeasurableSingletonClass (Quot r)]
    (σ : PMF (Quot r)) (hσ_pos : ∀ s ≠ khStateInfty P r hfin, 0 < (σ s).toReal)
    {N K : ℕ}
    (scheme : ApproxScheme (Quot r) (khStateInfty P r hfin) (EuclideanSpace ℝ (Fin N)) K)
    (hconv_param : Convex ℝ scheme.paramSet)
    (b : Quot r → ℝ) (φ : Quot r → EuclideanSpace ℝ (Fin N))
    (haff : ∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫)
    {L : Quot r → ℝ} (hL : IsStateLipschitz scheme L) {γ : ℝ}
    (hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet
      (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
      (khStateInfty P r hfin) (tauFn (khLayer P r hfin hKH hext) τ_seq) γ)
    {ρ_init : ℝ} (hρ_nn : 0 ≤ ρ_init)
    (hρ_init : ∀ θ ∈ scheme.paramSet,
      tauNorm (tauFn (khLayer P r hfin hKH hext) τ_seq) (scheme.val θ - pviLimit hcontr) ≤ ρ_init)
    (hD_pos : 0 < Metric.diam scheme.paramSet) {ε₀ δ δ_κ η : ℝ}
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδ_κ : 0 < δ_κ)
    (hη : 0 < η) (hη_lip : η * affineGradLip φ ≤ 1)
    {θ₀ : EuclideanSpace ℝ (Fin N)} (hθ₀ : θ₀ ∈ scheme.paramSet) :
    let σR : Quot r → ℝ := fun s ↦ (σ s).toReal
    let τ : Quot r → ℝ := tauFn (khLayer P r hfin hKH hext) τ_seq
    let VStar : Quot r → ℝ := fun s ↦ coOptValue P r hfin hKH M s c
    let ρ' : ℝ := (Real.sqrt ε₀ / (1 - γ)) *
      (2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ)
    let ω : ℝ := omegaUniform (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
      (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti σ scheme L γ
    let κ_hat : ℝ := kappaUniformStar (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
      (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti σ scheme L γ + δ_κ
    let ν : ℝ := 2 + ε₀ / (16 * κ_hat * Metric.diam scheme.paramSet)
    let n_seq : ℕ → ℕ := fun t ↦ fviSampleCount N ω κ_hat ν (Metric.diam scheme.paramSet)
      (fviGeomEps ε₀ δ t)
    let c_seq : ℕ → ℕ := fun t ↦ fviPgdSteps (Metric.diam scheme.paramSet) η (fviGeomEps ε₀ δ t)
    let est : ∀ k : ℕ, (Quot r → ℝ) → (Fin (n_seq k) → Quot r) →
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun k Vtarget samples θ_curr ↦
        PGD.pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) η θ_curr (c_seq k)
    let err_proj : ℝ := tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar)
    ∃ eps0 > (0 : ℝ), ∀ {ε α_fail : ℝ}, 0 < ε → 0 < α_fail →
      let T : ℕ := fviCoroHorizon γ δ ρ_init ρ' (α_fail * ε)
      let ε_tot : ℝ := ε + (1 / (1 - γ)) * err_proj
      ε_tot ≤ eps0 →
      1 - α_fail ≤ (fviProdMeasure σ n_seq T).real
        {ω_s : ∀ i : Fin T, Fin (n_seq i.1) → Quot r |
          let V_out := scheme.val
            (fviTraj scheme (undiscBellman (detTrans (khSDP P r hKH).step)
              (fun s a ↦ modifiedReward P r hfin hKH M s a c)) est θ₀ ω_s T)
          ∀ π : Quot r → A,
            IsGreedyPolicy (detTrans (khSDP P r hKH).step)
              (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V_out π →
            let k := firstHitStep P r hfin hKH hs_inf hext π
            let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
            y ∈ P.feasible ∧
              P.optVal hfin c ≤ 2 * ε_tot * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c} := by
  intro σR τ VStar ρ' ω κ_hat ν n_seq c_seq est err_proj
  obtain ⟨eps0, heps0, happrox⟩ := thm_approximation P r hfin hKH hs_inf hext hpart h_nil M c
    hM_co hM_feas hτ_seq
  refine ⟨eps0, heps0, ?_⟩
  intro ε α_fail hε hα_fail T ε_tot hle
  have hco_eq : VStar =
      undiscOptValue (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
        (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti := by
    have h1 := coOptValue_eq_undiscOptValue P r hfin hKH hs_inf hext M c hτ_seq hanti
    have heq_u :
        @undiscOptValue (Quot r) A (@Fintype.ofFinite (Quot r) hKH.1.2.1) P.fintypeA _
          (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
          (khStateInfty P r hfin) (P.depth hfin)
          (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
          (khLayeredStructure P r hfin hKH hext hs_inf) τ_seq hτ_seq hanti =
        undiscOptValue (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
          (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti := by
      congr 1 <;> exact Subsingleton.elim _ _
    exact h1.trans heq_u
  have hhp := (coro_fvi_high_prob_vStar_bound
    (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
    (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti σ hσ_pos scheme hconv_param b φ
    haff hL hcontr hρ_nn hρ_init hD_pos hε₀ hδ hδ_κ hη hη_lip hε hα_fail hθ₀).2
  rw [← hco_eq] at hhp
  have htau_congr :
      @IsTauApprox (Quot r) (@Fintype.ofFinite (Quot r) hKH.1.2.1) =
        @IsTauApprox (Quot r) inferInstance := by
    congr 1; exact Subsingleton.elim _ _
  have hgreedy_congr :
      @IsGreedyPolicy (Quot r) A (@Fintype.ofFinite (Quot r) hKH.1.2.1) P.fintypeA _ =
        @IsGreedyPolicy (Quot r) A inferInstance inferInstance _ := by
    congr 1 <;> exact Subsingleton.elim _ _
  have hsub :
      {ω_s : ∀ i : Fin T, Fin (n_seq i.1) → Quot r |
          tauNorm τ
            (scheme.val (fviTraj scheme (undiscBellman (detTrans (khSDP P r hKH).step)
              (fun s a ↦ modifiedReward P r hfin hKH M s a c)) est θ₀ ω_s T) - VStar) <
          ε_tot} ⊆
        {ω_s : ∀ i : Fin T, Fin (n_seq i.1) → Quot r |
          let V_out := scheme.val (fviTraj scheme (undiscBellman (detTrans (khSDP P r hKH).step)
            (fun s a ↦ modifiedReward P r hfin hKH M s a c)) est θ₀ ω_s T)
          ∀ π : Quot r → A,
            IsGreedyPolicy (detTrans (khSDP P r hKH).step)
              (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V_out π →
            let k := firstHitStep P r hfin hKH hs_inf hext π
            let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
            y ∈ P.feasible ∧
              P.optVal hfin c ≤ 2 * ε_tot * τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c} := by
    intro ω_s hlt π hgreedy
    have hV0 : scheme.val (fviTraj scheme (undiscBellman (detTrans (khSDP P r hKH).step)
        (fun s a ↦ modifiedReward P r hfin hKH M s a c)) est θ₀ ω_s T) (khStateInfty P r hfin) =
        0 :=
      scheme.val_apply_self _
    have hε_tot_pos : 0 < ε_tot :=
      add_pos_of_pos_of_nonneg hε
        (mul_nonneg (div_nonneg zero_le_one (sub_pos.mpr hcontr.γ_lt_one).le)
          (tauNorm_nonneg (tauFn_pos _ hτ_seq) _))
    exact happrox _ _ π hV0
      (by rw [htau_congr]; exact ⟨hε_tot_pos, hlt⟩) hle
      (by rw [hgreedy_congr]; exact hgreedy)
  have : IsProbabilityMeasure (fviProdMeasure σ n_seq T) :=
    fviProdMeasure_isProbability σ n_seq T
  exact hhp.trans
    (measureReal_mono hsub (@measure_ne_top _ _ (fviProdMeasure σ n_seq T) inferInstance _))

end MarkovAndCOBridge

/-! ### Joint Non-Vacuity Witness on a Non-Degenerate CO DDP Instance -/

section NonVacuityWitness

private lemma nvHv : (0 : Fin 2) ≠ 1 := by decide
private abbrev nvDDP := sppDDP (Fin 2) 0 1 nvHv
private abbrev nvRel := sppRel (1 : Fin 2) 1
private lemma nvFin : nvDDP.IsFinite := sppDDP_isFinite (Fin 2) 0 1 nvHv
private lemma nvKH : IsKHCompatible nvDDP nvRel := sppRel_isKHCompatible 0 1 nvHv
private lemma nvInf : PreservesStateInfty nvDDP nvRel := sppRel_preservesStateInfty 0 1 nvHv
private lemma nvExt : HasBoundedObjectiveExtension nvDDP nvFin :=
  spp_hasBoundedObjectiveExtension 0 1 nvHv
private lemma nvPart : HasPartialToFeasible nvDDP nvRel := spp_hasPartialToFeasible 0 1 nvHv
private lemma nvNil : ([] : List (Fin 2)) ∈ nvDDP.feasible → ∀ c, nvDDP.obj [] c = 0 :=
  spp_nil_obj 0 1 nvHv

private noncomputable local instance instFintypeQuotNvRel : Fintype (Quot nvRel) :=
  @Fintype.ofFinite _ nvKH.1.2.1
private noncomputable local instance instDecidableEqQuotNvRel : DecidableEq (Quot nvRel) :=
  Classical.decEq _
private local instance instMeasurableSpaceQuotNvRel : MeasurableSpace (Quot nvRel) := ⊤
private local instance instMeasurableSingletonClassQuotNvRel :
    MeasurableSingletonClass (Quot nvRel) := ⟨fun _ ↦ trivial⟩

private def nvS0 : Quot nvRel := Quot.mk nvRel []
private def nvS1 : Quot nvRel := Quot.mk nvRel [1]
private noncomputable abbrev nvSinf : Quot nvRel := khStateInfty nvDDP nvRel nvFin

private lemma nvS0_ne_nvSinf : nvS0 ≠ nvSinf := by
  change Quot.mk nvRel [] ≠ khStateInfty nvDDP nvRel nvFin
  rw [ne_eq, eq_khStateInfty_iff nvDDP nvRel nvFin nvKH nvInf []]
  exact nvDDP.nil_not_mem_stateInfty

private lemma nvS1_ne_nvSinf : nvS1 ≠ nvSinf := by
  change Quot.mk nvRel [1] ≠ khStateInfty nvDDP nvRel nvFin
  rw [ne_eq, eq_khStateInfty_iff nvDDP nvRel nvFin nvKH nvInf [1],
    sppDDP_mem_stateInfty_iff 0 1 nvHv]
  decide

private lemma nvS0_ne_nvS1 : nvS0 ≠ nvS1 := by
  intro h
  have hrel : nvRel [] [1] := Quotient.exact (s := ⟨nvRel, nvKH.1.1.1⟩) h
  rcases hrel with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1

private lemma nv_quot_cases (s : Quot nvRel) : s = nvS0 ∨ s = nvS1 ∨ s = nvSinf := by
  refine Quot.inductionOn s fun x ↦ ?_
  cases x with
  | nil => exact Or.inl rfl
  | cons a xs =>
    cases xs with
    | nil =>
      fin_cases a
      · refine Or.inr (Or.inr ?_)
        change Quot.mk nvRel [0] = khStateInfty nvDDP nvRel nvFin
        exact (eq_khStateInfty_iff nvDDP nvRel nvFin nvKH nvInf [0]).mpr
          ((sppDDP_mem_stateInfty_iff 0 1 nvHv [0]).mpr (Or.inr ⟨by decide, by decide⟩))
      · exact Or.inr (Or.inl rfl)
    | cons b ys =>
      refine Or.inr (Or.inr ?_)
      change Quot.mk nvRel (a :: b :: ys) = khStateInfty nvDDP nvRel nvFin
      exact (eq_khStateInfty_iff nvDDP nvRel nvFin nvKH nvInf _).mpr
        ((sppDDP_mem_stateInfty_iff 0 1 nvHv (a :: b :: ys)).mpr (Or.inl (by simp)))

private lemma nv_sum_quot (f : Quot nvRel → ℝ) :
    ∑ s : Quot nvRel, f s = f nvS0 + f nvS1 + f nvSinf := by
  have huniv : (Finset.univ : Finset (Quot nvRel)) = {nvS0, nvS1, nvSinf} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact nv_quot_cases s
  rw [huniv, Finset.sum_insert (by simp [nvS0_ne_nvS1, nvS0_ne_nvSinf]),
    Finset.sum_insert (by simp [nvS1_ne_nvSinf]), Finset.sum_singleton]
  ring

private def nvCost : {c : Fin 2 → Fin 2 → ℝ // (∀ i j, 0 ≤ c i j) ∧ c 1 1 = 0} :=
  ⟨fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0,
    fun i j ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩

private lemma nvFeasible_eq_singleton {x : List (Fin 2)} (hx : x ∈ nvDDP.feasible) :
    x = [1] := by
  rcases (sppDDP_feasible_iff (0 : Fin 2) 1 nvHv x).mp hx with ⟨hpos, hle, hlast⟩
  cases x with
  | nil => simp at hpos
  | cons a xs =>
    cases xs with
    | nil =>
      have ha : a = 1 := by simpa using hlast
      subst ha; rfl
    | cons _ _ => simp at hle

private lemma nvOptVal_eq : nvDDP.optVal nvFin nvCost = -1 := by
  have hmem : ([1] : List (Fin 2)) ∈ nvDDP.feasible :=
    (sppDDP_feasible_iff (0 : Fin 2) 1 nvHv [1]).mpr ⟨by simp, by simp, by simp⟩
  have hobj : nvDDP.obj [1] nvCost = -1 := by
    simp [sppDDP_obj, nvCost]
  refine le_antisymm ?_ (hobj ▸ nvDDP.obj_le_optVal nvFin hmem nvCost)
  obtain ⟨x, hx, hopt⟩ := nvDDP.exists_optVal_mem nvFin nvCost
  rw [← hopt, nvFeasible_eq_singleton hx, hobj]

private lemma nv_khExtension_nil : khExtension nvDDP nvRel nvKH [] nvCost = 0 := by
  rw [← khSDP_rewardStar_s0 nvDDP nvRel nvKH nvNil [] nvCost, SDP.rewardStar_nil]

private lemma nv_khExtension_one : khExtension nvDDP nvRel nvKH [1] nvCost = -1 := by
  have hmem : ([1] : List (Fin 2)) ∈ nvDDP.feasible :=
    (sppDDP_feasible_iff (0 : Fin 2) 1 nvHv [1]).mpr ⟨by simp, by simp, by simp⟩
  rw [← khSDP_rewardStar_s0 nvDDP nvRel nvKH nvNil [1] nvCost,
    ← (khSDP_represents nvDDP nvRel nvKH nvNil).2 [1] hmem nvCost]
  simp [sppDDP_obj, nvCost]

private lemma nvM_co :
    ∀ z ∉ nvDDP.stateInfty, khExtension nvDDP nvRel nvKH z nvCost - 3 ≤
      nvDDP.optVal nvFin nvCost := by
  intro z hz
  rw [sppDDP_mem_stateInfty_iff 0 1 nvHv] at hz
  push Not at hz
  have hlen : z.length ≤ 1 := by simpa using hz.1
  cases z with
  | nil => rw [nv_khExtension_nil, nvOptVal_eq]; norm_num
  | cons a xs =>
    cases xs with
    | nil =>
      have hcard : ([a] : List (Fin 2)).length = Fintype.card (Fin 2) - 1 := by simp
      have ha : a = 1 := by
        have hlast := hz.2 hcard
        simpa using hlast
      subst ha
      rw [nv_khExtension_one, nvOptVal_eq]; norm_num
    | cons _ _ => simp at hlen

private lemma nvStep_s0_1 : (khSDP nvDDP nvRel nvKH).step nvS0 1 = nvS1 := rfl

private lemma nvStep_s0_0 : (khSDP nvDDP nvRel nvKH).step nvS0 0 = nvSinf := by
  change (khSDP nvDDP nvRel nvKH).step (Quot.mk nvRel []) 0 = khStateInfty nvDDP nvRel nvFin
  rw [khSDP_step_mk, List.nil_append, eq_khStateInfty_iff nvDDP nvRel nvFin nvKH nvInf,
    sppDDP_mem_stateInfty_iff 0 1 nvHv]
  right; decide

private lemma nvStep_s1 (a : Fin 2) : (khSDP nvDDP nvRel nvKH).step nvS1 a = nvSinf := by
  change (khSDP nvDDP nvRel nvKH).step (Quot.mk nvRel [1]) a = khStateInfty nvDDP nvRel nvFin
  rw [khSDP_step_mk, eq_khStateInfty_iff nvDDP nvRel nvFin nvKH nvInf,
    sppDDP_mem_stateInfty_iff 0 1 nvHv]
  left; simp

private lemma nvS1_mem_final : nvS1 ∈ (khSDP nvDDP nvRel nvKH).final :=
  ⟨[1], (sppDDP_feasible_iff (0 : Fin 2) 1 nvHv [1]).mpr ⟨by simp, by simp, by simp⟩, rfl⟩

private lemma nvS0_notMem_final : nvS0 ∉ (khSDP nvDDP nvRel nvKH).final := by
  intro hmem
  have htr : (khSDP nvDDP nvRel nvKH).transStar (khSDP nvDDP nvRel nvKH).s0 [] ∈
      (khSDP nvDDP nvRel nvKH).final := hmem
  have hfea : ([] : List (Fin 2)) ∈ nvDDP.feasible :=
    ((khSDP_represents nvDDP nvRel nvKH nvNil).1 []).mpr htr
  have hpos := ((sppDDP_feasible_iff (0 : Fin 2) 1 nvHv []).mp hfea).1
  simp at hpos

private lemma nvMod_s0_0 : modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 0 nvCost = -3 :=
  modifiedReward_of_not_final_hit nvDDP nvRel nvFin nvKH 3 nvS0_notMem_final nvS0_ne_nvSinf
    nvStep_s0_0 nvCost

private lemma nvMod_s0_1 : modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 1 nvCost = -1 := by
  rw [modifiedReward_eq_khIncrReward_of_step_ne nvDDP nvRel nvFin nvKH 3
    (nvStep_s0_1.symm ▸ nvS1_ne_nvSinf) nvCost]
  change khIncrReward nvDDP nvRel nvKH (Quot.mk nvRel []) 1 nvCost = -1
  rw [khIncrReward_mk, List.nil_append, nv_khExtension_one, nv_khExtension_nil]; norm_num

private lemma nvMod_s1 (a : Fin 2) :
    modifiedReward nvDDP nvRel nvFin nvKH 3 nvS1 a nvCost = 0 := by
  rw [modifiedReward_eq_khIncrReward_of_final nvDDP nvRel nvFin nvKH 3 nvS1_mem_final a nvCost]
  exact khIncrReward_eq_zero_of_mem_stateInfty nvDDP nvRel nvKH a
    ((sppDDP_mem_stateInfty_iff 0 1 nvHv [1, a]).mpr (Or.inl (by simp))) nvCost

private lemma nvMod_sinf (a : Fin 2) :
    modifiedReward nvDDP nvRel nvFin nvKH 3 nvSinf a nvCost = 0 :=
  (modifiedReward_isAbsorbingState nvDDP nvRel nvFin nvKH nvInf 3 nvCost a).2

private lemma nvCoOpt_s1 : coOptValue nvDDP nvRel nvFin nvKH 3 nvS1 nvCost = 0 := by
  rw [prop_VStar_functional_equations nvDDP nvRel nvFin nvKH nvInf nvExt 3 nvCost nvS1,
    ite_eq_right nvS1_ne_nvSinf]
  have hconst : ∀ a : Fin 2, modifiedReward nvDDP nvRel nvFin nvKH 3 nvS1 a nvCost +
      coOptValue nvDDP nvRel nvFin nvKH 3 ((khSDP nvDDP nvRel nvKH).step nvS1 a) nvCost = 0 :=
    fun a ↦ by
      rw [nvMod_s1 a, nvStep_s1 a,
        coOptValue_stateInfty nvDDP nvRel nvFin nvKH nvInf nvExt 3 nvCost, add_zero]
  simp_rw [hconst]
  exact Finset.sup'_const _ 0

private lemma nvCoOpt_s0 : coOptValue nvDDP nvRel nvFin nvKH 3 nvS0 nvCost = -1 := by
  calc
    coOptValue nvDDP nvRel nvFin nvKH 3 nvS0 nvCost
        = nvDDP.optVal nvFin nvCost :=
          prop_VStar_co_problem nvDDP nvRel nvFin nvKH nvInf nvExt nvNil 3 nvCost nvM_co
    _ = -1 := nvOptVal_eq

private lemma nvM_feas :
    ∀ s ≠ nvSinf, s ∉ (khSDP nvDDP nvRel nvKH).final → ∀ a' : Fin 2,
      (khSDP nvDDP nvRel nvKH).step s a' ≠ nvSinf →
      0 < 3 + modifiedReward nvDDP nvRel nvFin nvKH 3 s a' nvCost +
        coOptValue nvDDP nvRel nvFin nvKH 3 ((khSDP nvDDP nvRel nvKH).step s a') nvCost := by
  intro s hs hnf a' hstep
  rcases nv_quot_cases s with rfl | rfl | rfl
  · fin_cases a'
    · exact False.elim (hstep nvStep_s0_0)
    · change 0 < 3 + modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 1 nvCost +
        coOptValue nvDDP nvRel nvFin nvKH 3 ((khSDP nvDDP nvRel nvKH).step nvS0 1) nvCost
      rw [nvMod_s0_1, nvStep_s0_1, nvCoOpt_s1]; norm_num
  · exact False.elim (hnf nvS1_mem_final)
  · exact False.elim (hs rfl)

private noncomputable def nvSigma : PMF (Quot nvRel) :=
  (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)).map
    (fun b : Bool ↦ if b then nvS0 else nvS1)

private lemma nvSigma_apply (b : Bool) :
    (nvSigma (if b then nvS0 else nvS1)).toReal = 1 / 2 := by
  dsimp only [nvSigma]
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b
  · simp [nvS0_ne_nvS1.symm, ENNReal.toReal_inv]
  · simp [nvS0_ne_nvS1, ENNReal.toReal_inv]

private lemma nvSigma_s0 : (nvSigma nvS0).toReal = 1 / 2 := by
  simpa using nvSigma_apply true

private lemma nvSigma_s1 : (nvSigma nvS1).toReal = 1 / 2 := by
  simpa using nvSigma_apply false

private lemma nvSigma_sinf : (nvSigma nvSinf).toReal = 0 := by
  dsimp only [nvSigma]
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [nvS0_ne_nvSinf.symm, nvS1_ne_nvSinf.symm]

private noncomputable def nvScheme :
    ApproxScheme (Quot nvRel) nvSinf (EuclideanSpace ℝ (Fin 1)) 1 where
  features s _ := @ite ℝ (s = nvS0) (Classical.propDecidable _) 1 0
  paramSet := {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-2 : ℝ) 2}
  paramSet_nonempty := ⟨0, by simp⟩
  isCompact_paramSet := by
    have heq : {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-2 : ℝ) 2} =
        (fun t : ℝ ↦ WithLp.toLp 2 ![t]) '' Set.Icc (-2 : ℝ) 2 := by
      ext θ; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨θ 0, h, by ext i; fin_cases i; rfl⟩,
        by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
    rw [heq]
    exact isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id))
  eval x θ := x 0 * θ 0
  continuous_eval := ((continuous_apply 0).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)

private noncomputable def nvPhi : Quot nvRel → EuclideanSpace ℝ (Fin 1) :=
  fun s ↦ WithLp.toLp 2 ![@ite ℝ (s = nvS0) (Classical.propDecidable _) 1 0]

private noncomputable def nvL : Quot nvRel → ℝ :=
  fun s ↦ @ite ℝ (s = nvS0) (Classical.propDecidable _) 1 0

private def nvTauSeq :
    Fin (nvDDP.depth nvFin + 2) → ℝ :=
  fun i ↦ if i.1 = 0 then 4 else if i.1 = 1 then 2 else 1

private lemma nvTauSeq_valid : IsValidWeightSeq nvTauSeq := by
  have hdep : nvDDP.depth nvFin = 1 := sppDDP_depth (Fin 2) 0 1 nvHv
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · dsimp only [nvTauSeq]; split_ifs <;> norm_num
  · rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    have hvle : vi ≤ vj := hij
    rw [hdep] at hvi hvj
    dsimp only [nvTauSeq]
    by_cases hi0 : vi = 0
    · simp only [hi0, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hi1 : vi = 1
      · have hj0 : vj ≠ 0 := by omega
        simp only [hi1, hj0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; split_ifs <;> norm_num
      · have hi2 : vi = 2 := by omega
        have hj2 : vj = 2 := by omega
        simp [hi2, hj2]

private lemma nvTauSeq_strictAnti : StrictAnti nvTauSeq := by
  have hdep : nvDDP.depth nvFin = 1 := sppDDP_depth (Fin 2) 0 1 nvHv
  intro i j hij
  rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
  have hvlt : vi < vj := hij
  rw [hdep] at hvi hvj
  dsimp only [nvTauSeq]
  by_cases hi0 : vi = 0
  · have hj0 : vj ≠ 0 := by omega
    simp only [hi0, hj0, ↓reduceIte]; split_ifs <;> norm_num
  · have hi1 : vi = 1 := by omega
    have hj2 : vj = 2 := by omega
    simp [hi1, hj2]

private lemma nvLayer_s0 :
    tauFn (khLayer nvDDP nvRel nvFin nvKH nvExt) nvTauSeq nvS0 = 4 := by
  have hlen : (khLayer nvDDP nvRel nvFin nvKH nvExt nvS0 : ℕ) = 0 := by
    simpa [nvS0] using
      khLayer_mk_of_not_mem_stateInfty nvDDP nvRel nvFin nvKH nvExt nvDDP.nil_not_mem_stateInfty
  rw [tauFn_apply]; simp [nvTauSeq, hlen]

private lemma nvLayer_s1 :
    tauFn (khLayer nvDDP nvRel nvFin nvKH nvExt) nvTauSeq nvS1 = 2 := by
  have hnin : ([1] : List (Fin 2)) ∉ nvDDP.stateInfty := by
    rw [sppDDP_mem_stateInfty_iff 0 1 nvHv]; decide
  have hlen : (khLayer nvDDP nvRel nvFin nvKH nvExt nvS1 : ℕ) = 1 := by
    simpa [nvS1] using khLayer_mk_of_not_mem_stateInfty nvDDP nvRel nvFin nvKH nvExt hnin
  rw [tauFn_apply]; simp [nvTauSeq, hlen]

private lemma nvLayer_sinf :
    tauFn (khLayer nvDDP nvRel nvFin nvKH nvExt) nvTauSeq nvSinf = 1 := by
  have hdep : nvDDP.depth nvFin = 1 := sppDDP_depth (Fin 2) 0 1 nvHv
  have hlast := ((khLayeredStructure nvDDP nvRel nvFin nvKH nvExt nvInf).layer_eq_last_iff
    nvSinf).mpr rfl
  have hval : (khLayer nvDDP nvRel nvFin nvKH nvExt nvSinf : ℕ) = nvDDP.depth nvFin + 1 := by
    change ((khLayeredStructure nvDDP nvRel nvFin nvKH nvExt nvInf).layer nvSinf : ℕ) = _
    rw [hlast, Fin.val_last]
  rw [tauFn_apply]; simp [nvTauSeq, hval, hdep]

private lemma nv_sq_clamp_le {a b : ℝ} (x θ : ℝ) (hθ : θ ∈ Set.Icc a b) :
    (max a (min b x) - x) ^ 2 ≤ (θ - x) ^ 2 := by
  have hdist : |max a (min b x) - x| ≤ |θ - x| := by
    rcases le_total x a with hxa | hxa
    · rw [min_eq_right (hxa.trans (hθ.1.trans hθ.2)), max_eq_left hxa,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
    · rcases le_total x b with hxb | hxb
      · rw [min_eq_right hxb, max_eq_right hxa, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hxb, max_eq_right (hθ.1.trans hθ.2), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
  nlinarith [sq_abs (max a (min b x) - x), sq_abs (θ - x),
    abs_nonneg (max a (min b x) - x), abs_nonneg (θ - x)]

private lemma nv_clamp_lipschitz (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmax : ∀ c u v : ℝ, max c u - max c v ≤ |u - v| := fun c u v ↦ by
    have h1 : max c u ≤ max c v + |u - v| := max_le
      (by linarith [le_max_left c v, abs_nonneg (u - v)])
      (by linarith [le_max_right c v, le_abs_self (u - v)])
    linarith
  have hmin : ∀ c u v : ℝ, min c u - min c v ≤ |u - v| := fun c u v ↦ by
    rcases le_total c v with h | h
    · rw [min_eq_left h]; linarith [min_le_left c u, abs_nonneg (u - v)]
    · rw [min_eq_right h]; linarith [min_le_right c u, le_abs_self (u - v)]
  have h1 := hmax a (min b x) (min b y)
  have h2 := hmax a (min b y) (min b x)
  have h3 : |min b x - min b y| ≤ |x - y| :=
    abs_sub_le_iff.mpr ⟨hmin b x y, by rw [abs_sub_comm]; exact hmin b y x⟩
  have h3' : |min b y - min b x| ≤ |y - x| := by
    rw [abs_sub_comm y x, abs_sub_comm (min b y)]; exact h3
  exact abs_sub_le_iff.mpr ⟨h1.trans h3, by rw [abs_sub_comm]; exact h2.trans h3'⟩

private lemma nvScheme_val (θ : EuclideanSpace ℝ (Fin 1)) (s : Quot nvRel) :
    nvScheme.val θ s = if s = nvS0 then θ 0 else 0 := by
  rcases nv_quot_cases s with rfl | rfl | rfl
  · rw [nvScheme.val_apply_ne θ nvS0_ne_nvSinf]
    simp [nvScheme]
  · rw [nvScheme.val_apply_ne θ nvS1_ne_nvSinf]
    simp [nvScheme, nvS0_ne_nvS1.symm]
  · rw [nvScheme.val_apply_self θ]
    simp [nvS0_ne_nvSinf.symm]

private lemma nv_sigmaProj_eq (U : Quot nvRel → ℝ) :
    sigmaProj (fun s ↦ (nvSigma s).toReal) nvScheme.valSet U =
      fun s ↦ if s = nvS0 then max (-2) (min 2 (U nvS0)) else 0 := by
  let σR : Quot nvRel → ℝ := fun s ↦ (nvSigma s).toReal
  have hσ_nn : ∀ s, 0 ≤ σR s := fun _ ↦ ENNReal.toReal_nonneg
  have hσ_pos : ∀ s ≠ nvSinf, 0 < σR s := fun s hs ↦ by
    rcases nv_quot_cases s with rfl | rfl | rfl
    · rw [show σR nvS0 = 1 / 2 from nvSigma_s0]; norm_num
    · rw [show σR nvS1 = 1 / 2 from nvSigma_s1]; norm_num
    · exact False.elim (hs rfl)
  have hconv_val : Convex ℝ nvScheme.valSet := by
    rintro _ ⟨θ₁, hθ₁, rfl⟩ _ ⟨θ₂, hθ₂, rfl⟩ a b ha hb hab
    refine ⟨a • θ₁ + b • θ₂, ?_, ?_⟩
    · simp only [nvScheme, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hθ₁ hθ₂ ⊢
      exact ⟨by nlinarith [hθ₁.1, hθ₂.1], by nlinarith [hθ₁.2, hθ₂.2]⟩
    · ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nvScheme_val]
      split_ifs <;> simp
  let p : Quot nvRel → ℝ := fun s ↦ if s = nvS0 then max (-2) (min 2 (U nvS0)) else 0
  have hp_mem : p ∈ nvScheme.valSet := by
    refine ⟨WithLp.toLp 2 ![p nvS0], ?_, ?_⟩
    · change (WithLp.toLp 2 ![p nvS0]) 0 ∈ Set.Icc (-2 : ℝ) 2
      simp only [Matrix.cons_val_zero, Set.mem_Icc, p, reduceIte]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · ext s; simp only [nvScheme_val, p]
      split_ifs <;> simp
  have hp_min : IsMinOn (fun V ↦ sigmaNorm σR (V - U)) nvScheme.valSet p := by
    rintro V ⟨θ, hθ, rfl⟩
    refine (sq_le_sq₀ (sigmaNorm_nonneg _ _) (sigmaNorm_nonneg _ _)).mp ?_
    rw [sigmaNorm_sq hσ_nn, sigmaNorm_sq hσ_nn, nv_sum_quot, nv_sum_quot]
    have h0 := nv_sq_clamp_le (U nvS0) (θ 0) hθ
    simp only [Pi.sub_apply, nvScheme_val, p, reduceIte, ite_eq_right nvS0_ne_nvS1.symm,
      ite_eq_right nvS0_ne_nvSinf.symm, show σR nvS0 = 1 / 2 from nvSigma_s0,
      show σR nvS1 = 1 / 2 from nvSigma_s1, show σR nvSinf = 0 from nvSigma_sinf]
    linarith
  exact (eq_sigmaProj_of_isMinOn hσ_nn hσ_pos nvScheme.valSet_nonempty nvScheme.isCompact_valSet
    hconv_val nvScheme.valSet_subset_V0Space hp_mem hp_min).symm

/-- Bundled joint non-vacuity property for `coro_fvi`, `coro_fvi_high_prob_vStar_bound`, and
`coro_fvi_co_approx_bridge` on a finite Karp–Held CO DDP `(P, r)`. -/
def CoFviBridgeWitnessProp {C A : Type*} [Nonempty A] [Fintype A]
    (P : DDP C A) (r : List A → List A → Prop)
    (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    [Fintype (Quot r)] [DecidableEq (Quot r)] [MeasurableSpace (Quot r)] : Prop :=
  HasPartialToFeasible P r ∧ (([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) ∧
  ∃ (M : ℝ) (c : C)
    (τ_seq : Fin (P.depth hfin + 2) → ℝ)
    (hτ_seq : IsValidWeightSeq τ_seq) (hanti : StrictAnti τ_seq)
    (σ : PMF (Quot r))
    (scheme : ApproxScheme (Quot r) (khStateInfty P r hfin) (EuclideanSpace ℝ (Fin 1)) 1)
    (b : Quot r → ℝ) (φ : Quot r → EuclideanSpace ℝ (Fin 1)) (L : Quot r → ℝ)
    (γ ρ_init ε₀ δ δ_κ η ε α_fail : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1)),
    let τ : Quot r → ℝ := tauFn (khLayer P r hfin hKH hext) τ_seq
    let VStar : Quot r → ℝ := fun s ↦ coOptValue P r hfin hKH M s c
    (∀ s ≠ khStateInfty P r hfin, 0 < (σ s).toReal) ∧
      Convex ℝ scheme.paramSet ∧
      (∀ θ s, scheme.val θ s = b s + ⟪φ s, θ⟫) ∧
      IsStateLipschitz scheme L ∧
      (∀ z ∉ P.stateInfty, khExtension P r hKH z c - M ≤ P.optVal hfin c) ∧
      (∀ s ≠ khStateInfty P r hfin, s ∉ (khSDP P r hKH).final → ∀ a' : A,
        (khSDP P r hKH).step s a' ≠ khStateInfty P r hfin →
        0 < M + modifiedReward P r hfin hKH M s a' c +
          coOptValue P r hfin hKH M ((khSDP P r hKH).step s a') c) ∧
      0 < γ ∧ γ < 1 ∧ (∃ s, L s ≠ 0) ∧ 0 < Metric.diam scheme.paramSet ∧
      (∃ s, VStar s ≠ 0) ∧ P.optVal hfin c ≠ 0 ∧
      (∃ hcontr : IsContractivePVI (fun s ↦ (σ s).toReal) scheme.valSet
          (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
          (khStateInfty P r hfin) τ γ,
        (∀ θ ∈ scheme.paramSet, tauNorm τ (scheme.val θ - pviLimit hcontr) ≤ ρ_init) ∧
        (0 < ε₀ ∧ 0 < δ ∧ 0 < δ_κ ∧ 0 < η ∧ η * affineGradLip φ ≤ 1 ∧ 0 < ε ∧
          0 < α_fail ∧ 0 ≤ ρ_init ∧ θ₀ ∈ scheme.paramSet) ∧
        (let σR : Quot r → ℝ := fun s ↦ (σ s).toReal
         let ρ' : ℝ := (Real.sqrt ε₀ / (1 - γ)) *
           (2 * tauNorm τ L * Metric.diam scheme.paramSet + 1 / cSigmaTau σR τ)
         let T : ℕ := fviCoroHorizon γ δ ρ_init ρ' (α_fail * ε)
         let ω : ℝ := omegaUniform
           (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
           (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti σ scheme L γ
         let κ_hat : ℝ := kappaUniformStar
           (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
           (khLayeredStructure P r hfin hKH hext hs_inf) hτ_seq hanti σ scheme L γ + δ_κ
         let ν : ℝ := 2 + ε₀ / (16 * κ_hat * Metric.diam scheme.paramSet)
         let n_seq : ℕ → ℕ := fun t ↦ fviSampleCount 1 ω κ_hat ν (Metric.diam scheme.paramSet)
           (fviGeomEps ε₀ δ t)
         let c_seq : ℕ → ℕ := fun t ↦ fviPgdSteps (Metric.diam scheme.paramSet) η
           (fviGeomEps ε₀ δ t)
         let est : ∀ k : ℕ, (Quot r → ℝ) → (Fin (n_seq k) → Quot r) →
             EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
           fun k Vtarget samples θ_curr ↦
             PGD.pgdIter scheme.paramSet (fviLossEmpGrad scheme φ Vtarget samples) η θ_curr
               (c_seq k)
         tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar) = 0 ∧
         (fviProdMeasure σ n_seq T).real
           {ω_s | ε ≤ tauNorm τ
             (scheme.val (fviTraj scheme
               (undiscBellman (detTrans (khSDP P r hKH).step)
                 (fun s a ↦ modifiedReward P r hfin hKH M s a c))
               est θ₀ ω_s T) - pviLimit hcontr)} ≤ α_fail ∧
         1 - α_fail ≤ (fviProdMeasure σ n_seq T).real
           {ω_s : ∀ i : Fin T, Fin (n_seq i.1) → Quot r |
             let V_out := scheme.val (fviTraj scheme
               (undiscBellman (detTrans (khSDP P r hKH).step)
                 (fun s a ↦ modifiedReward P r hfin hKH M s a c))
               est θ₀ ω_s T)
             ∀ π : Quot r → A,
               IsGreedyPolicy (detTrans (khSDP P r hKH).step)
                 (fun s a ↦ modifiedReward P r hfin hKH M s a c) 1 V_out π →
               let k := firstHitStep P r hfin hKH hs_inf hext π
               let y := policyActions (khSDP P r hKH).step (khSDP P r hKH).s0 π k
               y ∈ P.feasible ∧
                 P.optVal hfin c ≤
                   2 * (ε + (1 / (1 - γ)) *
                       tauNorm τ (VStar - sigmaProj σR scheme.valSet VStar)) *
                     τ_seq 0 * (P.depth hfin + 1 : ℝ) + P.obj y c}))

/-- **Joint Non-Vacuity Witness**: concrete non-degenerate instantiation of `coro_fvi`,
`coro_fvi_high_prob_vStar_bound`, and `coro_fvi_co_approx_bridge` on `sppDDP (Fin 2) 0 1` with
contraction factor `γ = 1 / 2 ∈ (0, 1)`, non-zero statewise Lipschitz constant `L nvS0 = 1 ≠ 0`,
non-degenerate parameter diameter `diam Θ = 4 > 0`, non-zero optimal value `V*(s₀) = -1 ≠ 0`,
and exact representation `err_proj = 0`, unconditionally triggering feasible CO greedy decoding. -/
theorem co_fvi_bridge_joint_nonvacuity :
    ∃ (C A : Type) (instNE : Nonempty A) (instFA : Fintype A)
      (P : DDP C A) (r : List A → List A → Prop)
      (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
      (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
      (instF : Fintype (Quot r)) (instD : DecidableEq (Quot r))
      (instM : MeasurableSpace (Quot r)),
      @CoFviBridgeWitnessProp C A instNE instFA P r hfin hKH hs_inf hext
        instF instD instM := by
  let σR : Quot nvRel → ℝ := fun s ↦ (nvSigma s).toReal
  let τ : Quot nvRel → ℝ := tauFn (khLayer nvDDP nvRel nvFin nvKH nvExt) nvTauSeq
  have hτ_pos : ∀ s, 0 < τ s := tauFn_pos _ nvTauSeq_valid
  have hσ_pos : ∀ s ≠ nvSinf, 0 < σR s := fun s hs ↦ by
    rcases nv_quot_cases s with rfl | rfl | rfl
    · rw [show σR nvS0 = 1 / 2 from nvSigma_s0]; norm_num
    · rw [show σR nvS1 = 1 / 2 from nvSigma_s1]; norm_num
    · exact False.elim (hs rfl)
  have hconv_param : Convex ℝ nvScheme.paramSet := by
    intro x hx y hy u v hu hv huv
    simp only [nvScheme, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have haff : ∀ θ s, nvScheme.val θ s = (0 : ℝ) + ⟪nvPhi s, θ⟫ := fun θ s ↦ by
    rw [zero_add, nvScheme_val, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [nvPhi, PiLp.toLp_apply, Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
    split_ifs <;> ring
  have hL : IsStateLipschitz nvScheme nvL := by
    refine ⟨fun s ↦ by dsimp only [nvL]; split_ifs <;> norm_num, ?_, fun s ↦ ?_⟩
    · dsimp only [nvL]; rw [ite_eq_right nvS0_ne_nvSinf.symm]
    · intro θ _ θ' _
      rw [nvScheme_val, nvScheme_val, dist_eq_norm]
      have hnorm : ‖θ - θ'‖ = |θ 0 - θ' 0| := by
        have hsq : ‖θ - θ'‖ ^ 2 = |θ 0 - θ' 0| ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs]
        nlinarith [norm_nonneg (θ - θ'), abs_nonneg (θ 0 - θ' 0)]
      dsimp only [nvL]; split_ifs <;> simp [hnorm]
  have hcontr : IsContractivePVI σR nvScheme.valSet (detTrans (khSDP nvDDP nvRel nvKH).step)
      (fun s a ↦ modifiedReward nvDDP nvRel nvFin nvKH 3 s a nvCost) nvSinf τ (1 / 2) := by
    refine IsContractivePVI.of_subset_V0Space nvScheme.valSet_nonempty nvScheme.isCompact_valSet
      nvScheme.valSet_subset_V0Space hτ_pos (by norm_num) (by norm_num) fun V₁ hV₁ V₂ hV₂ ↦ ?_
    rw [pviOp_apply, pviOp_apply, nv_sigmaProj_eq, nv_sigmaProj_eq]
    have hBV : ∀ (V : Quot nvRel → ℝ), V ∈ V0Space (Quot nvRel) nvSinf →
        undiscBellman (detTrans (khSDP nvDDP nvRel nvKH).step)
          (fun s a ↦ modifiedReward nvDDP nvRel nvFin nvKH 3 s a nvCost) V nvS0 =
          max (-3 : ℝ) (-1 + V nvS1) := fun V hV ↦ by
      rw [detUndiscBellman_apply]
      have h0 : modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 0 nvCost +
          V ((khSDP nvDDP nvRel nvKH).step nvS0 0) = -3 := by
        rw [nvMod_s0_0, nvStep_s0_0, (mem_V0Space_iff nvSinf V).mp hV, add_zero]
      have h1 : modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 1 nvCost +
          V ((khSDP nvDDP nvRel nvKH).step nvS0 1) = -1 + V nvS1 := by
        rw [nvMod_s0_1, nvStep_s0_1]
      refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) (max_le_iff.mpr ?_)
      · fin_cases a
        · change modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 0 nvCost +
            V ((khSDP nvDDP nvRel nvKH).step nvS0 0) ≤ _
          rw [h0]; exact le_max_left _ _
        · change modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 1 nvCost +
            V ((khSDP nvDDP nvRel nvKH).step nvS0 1) ≤ _
          rw [h1]; exact le_max_right _ _
      · exact ⟨h0 ▸ Finset.le_sup' (fun a : Fin 2 ↦ modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 a
            nvCost + V ((khSDP nvDDP nvRel nvKH).step nvS0 a)) (Finset.mem_univ 0),
          h1 ▸ Finset.le_sup' (fun a : Fin 2 ↦ modifiedReward nvDDP nvRel nvFin nvKH 3 nvS0 a
            nvCost + V ((khSDP nvDDP nvRel nvKH).step nvS0 a)) (Finset.mem_univ 1)⟩
    refine (tauNorm_le_iff τ _ (mul_nonneg (by norm_num) (tauNorm_nonneg hτ_pos _))).mpr
      fun s ↦ ?_
    rcases nv_quot_cases s with rfl | rfl | rfl
    · simp only [Pi.sub_apply, reduceIte]
      rw [hBV V₁ hV₁, hBV V₂ hV₂, show τ nvS0 = 4 from nvLayer_s0]
      have hc1 := nv_clamp_lipschitz (-2) 2 (max (-3 : ℝ) (-1 + V₁ nvS1))
        (max (-3 : ℝ) (-1 + V₂ nvS1))
      have hm1 : |max (-3 : ℝ) (-1 + V₁ nvS1) - max (-3 : ℝ) (-1 + V₂ nvS1)| ≤
          |V₁ nvS1 - V₂ nvS1| := by
        have hle_max : ∀ u v : ℝ, max (-3 : ℝ) (-1 + u) - max (-3 : ℝ) (-1 + v) ≤ |u - v| :=
          fun u v ↦ by
            have hub : max (-3 : ℝ) (-1 + u) ≤ max (-3 : ℝ) (-1 + v) + |u - v| :=
              max_le
                (by linarith [le_max_left (-3 : ℝ) (-1 + v), abs_nonneg (u - v)])
                (by
                  have h1 := le_max_right (-3 : ℝ) (-1 + v)
                  have h2 := le_abs_self (u - v)
                  linarith)
            linarith
        exact abs_sub_le_iff.mpr ⟨hle_max (V₁ nvS1) (V₂ nvS1),
          by rw [abs_sub_comm]; exact hle_max (V₂ nvS1) (V₁ nvS1)⟩
      have hs1 := abs_div_tau_le_tauNorm τ (V₁ - V₂) nvS1
      rw [Pi.sub_apply, show τ nvS1 = 2 from nvLayer_s1] at hs1
      linarith [hc1.trans hm1]
    · simp only [Pi.sub_apply, nvS0_ne_nvS1.symm, ↓reduceIte, sub_self, abs_zero, zero_div]
      exact mul_nonneg (by norm_num) (tauNorm_nonneg hτ_pos _)
    · simp only [Pi.sub_apply, nvS0_ne_nvSinf.symm, ↓reduceIte, sub_self, abs_zero, zero_div]
      exact mul_nonneg (by norm_num) (tauNorm_nonneg hτ_pos _)
  have hVStar_eq : (fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost) =
      fun s ↦ if s = nvS0 then (-1 : ℝ) else 0 := by
    ext s; rcases nv_quot_cases s with rfl | rfl | rfl
    · simp [nvCoOpt_s0]
    · simp [nvCoOpt_s1, nvS0_ne_nvS1.symm]
    · simp [coOptValue_stateInfty nvDDP nvRel nvFin nvKH nvInf nvExt 3 nvCost, nvS0_ne_nvSinf.symm]
  have hpviLim : pviLimit hcontr = fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost := by
    symm; refine pviLimit_unique hcontr (by
      rw [mem_V0Space_iff]; exact coOptValue_stateInfty nvDDP nvRel nvFin nvKH nvInf nvExt 3 nvCost)
      ?_
    rw [pviOp_apply]
    have hBV : undiscBellman (detTrans (khSDP nvDDP nvRel nvKH).step)
        (fun s a ↦ modifiedReward nvDDP nvRel nvFin nvKH 3 s a nvCost)
        (fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost) =
        fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost :=
      undiscBellman_coOptValue nvDDP nvRel nvFin nvKH nvInf nvExt 3 nvCost
    rw [hBV, hVStar_eq, nv_sigmaProj_eq]
    ext s; simp only [reduceIte]
    split_ifs <;> norm_num
  have hVStar_mem : (fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost) ∈ nvScheme.valSet := by
    refine ⟨WithLp.toLp 2 ![(-1 : ℝ)], by simp [nvScheme]; norm_num, ?_⟩
    rw [hVStar_eq]; ext s; rw [nvScheme_val]; split_ifs <;> simp
  have herr_proj : tauNorm τ ((fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost) -
      sigmaProj σR nvScheme.valSet (fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s nvCost)) = 0 := by
    rw [sigmaProj_eq_self σR hVStar_mem, sub_self, (tauNorm_eq_zero_iff hτ_pos 0).mpr rfl]
  have hρ_init : ∀ θ ∈ nvScheme.paramSet, tauNorm τ (nvScheme.val θ - pviLimit hcontr) ≤ 1 := by
    intro θ hθ
    rw [hpviLim, hVStar_eq]
    refine (tauNorm_le_iff τ _ zero_le_one).mpr fun s ↦ ?_
    rcases nv_quot_cases s with rfl | rfl | rfl
    · simp only [Pi.sub_apply, nvScheme_val, reduceIte, show τ nvS0 = 4 from nvLayer_s0]
      simp only [nvScheme, Set.mem_ofPred_eq, Set.mem_Icc] at hθ
      rw [div_le_one (by norm_num), abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    · simp only [Pi.sub_apply, nvScheme_val, nvS0_ne_nvS1.symm, ↓reduceIte, sub_self,
        abs_zero, zero_div, zero_le_one]
    · simp only [Pi.sub_apply, nvScheme_val, nvS0_ne_nvSinf.symm, ↓reduceIte, sub_self,
        abs_zero, zero_div, zero_le_one]
  have hdiam_pos : 0 < Metric.diam nvScheme.paramSet := by
    have hx : WithLp.toLp 2 ![(-2 : ℝ)] ∈ nvScheme.paramSet := by simp [nvScheme]
    have hy : WithLp.toLp 2 ![(2 : ℝ)] ∈ nvScheme.paramSet := by simp [nvScheme]
    have hdist : dist (WithLp.toLp 2 ![(-2 : ℝ)]) (WithLp.toLp 2 ![(2 : ℝ)]) = 4 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
      simp only [Real.dist_eq, Matrix.cons_val_zero, sq_abs]
      rw [show ((-2 : ℝ) - 2) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hle := Metric.dist_le_diam_of_mem nvScheme.isCompact_paramSet.isBounded hx hy
    linarith
  let η : ℝ := 1 / (affineGradLip nvPhi + 1)
  have hη_pos : 0 < η := one_div_pos.mpr (by linarith [affineGradLip_nonneg nvPhi])
  have hη_lip : η * affineGradLip nvPhi ≤ 1 := by
    dsimp only [η]
    rw [one_div_mul_eq_div, div_le_one (by linarith [affineGradLip_nonneg nvPhi])]
    linarith
  have hθ₀ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nvScheme.paramSet := by simp [nvScheme]
  obtain ⟨eps0, heps0, hbridge⟩ := coro_fvi_co_approx_bridge nvDDP nvRel nvFin nvKH nvInf nvExt
    nvPart nvNil 3 nvCost nvM_co nvM_feas nvTauSeq_valid nvTauSeq_strictAnti nvSigma hσ_pos
    nvScheme hconv_param (fun _ ↦ 0) nvPhi haff hL hcontr zero_le_one hρ_init hdiam_pos
    one_pos one_pos one_pos hη_pos hη_lip hθ₀
  let ε : ℝ := eps0 / 2
  have hε_pos : 0 < ε := half_pos heps0
  have hα_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhp := (coro_fvi_high_prob_vStar_bound
    (modifiedReward_isAbsorbingState nvDDP nvRel nvFin nvKH nvInf 3 nvCost)
    (khLayeredStructure nvDDP nvRel nvFin nvKH nvExt nvInf) nvTauSeq_valid nvTauSeq_strictAnti
    nvSigma hσ_pos nvScheme hconv_param (fun _ ↦ 0) nvPhi haff hL hcontr zero_le_one hρ_init
    hdiam_pos one_pos one_pos one_pos hη_pos hη_lip hε_pos hα_pos hθ₀).1
  have hbr := hbridge hε_pos hα_pos (by
    change ε + (1 / (1 - (1 / 2 : ℝ))) * tauNorm τ ((fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3
      s nvCost) - sigmaProj σR nvScheme.valSet (fun s ↦ coOptValue nvDDP nvRel nvFin nvKH 3 s
      nvCost)) ≤ eps0
    rw [herr_proj, mul_zero, add_zero]; dsimp only [ε]; linarith)
  exact ⟨{c : Fin 2 → Fin 2 → ℝ // (∀ i j, 0 ≤ c i j) ∧ c 1 1 = 0}, Fin 2, inferInstance,
    inferInstance, nvDDP, nvRel, nvFin, nvKH, nvInf, nvExt,
    instFintypeQuotNvRel, instDecidableEqQuotNvRel, instMeasurableSpaceQuotNvRel,
    nvPart, nvNil, 3, nvCost, nvTauSeq, nvTauSeq_valid,
    nvTauSeq_strictAnti, nvSigma, nvScheme, (fun _ ↦ 0), nvPhi, nvL, 1 / 2, 1, 1, 1, 1, η, ε,
    1 / 2, 0, hσ_pos, hconv_param, haff, hL, nvM_co, nvM_feas,
    by norm_num, by norm_num, ⟨nvS0, by simp [nvL]⟩, hdiam_pos,
    ⟨nvS0, by dsimp only; rw [nvCoOpt_s0]; norm_num⟩, by rw [nvOptVal_eq]; norm_num,
    hcontr, hρ_init, ⟨one_pos, one_pos, one_pos, hη_pos, hη_lip, hε_pos, hα_pos, zero_le_one, hθ₀⟩,
    herr_proj, hhp, hbr⟩

end NonVacuityWitness

end Papers.arxiv_2512_08601

end
