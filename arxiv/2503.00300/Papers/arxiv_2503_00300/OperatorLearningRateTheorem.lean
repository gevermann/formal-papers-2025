module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.OperatorLearningRate

/-!
# Operator Learning Generalization Error Theorem

Formalizes Theorem 4.3 (`\label{OL_error}`, Eq. (21)–(22)) of Chunyang Liao, Deanna Needell, and
Hayden Schaeffer, *Cauchy Random Features for Operator Learning in Sobolev Space*
(`arXiv:2503.00300v2`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The probabilistic nonlinear non-vacuity witness lives in
`Papers.arxiv_2503_00300.OperatorLearningRateWitness`.

1. **Operator generalization error (`Theorem 4.3`, Part 1, Eq. (21))**: combines the approximation
   error decomposition (`norm_sub_rfOperatorSurrogate_reduced_le`, Lemma 4.1) and the estimation
   error bound (`probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event`, Lemma 4.2) in
   random-encoder-on-event (`probReal_norm_sub_rfOperator_gt_le_of_family_on_event`) and
   deterministic-encoder-on-event (`probReal_norm_sub_rfOperator_gt_le_on_event`) forms, with
   failure probability at most `δ`.
2. **Explicit convergence rate (`Theorem 4.3`, Part 2, Eq. (22))**: defines `opRateConst` and
   `opRateBound` using `δ_rf = δ / (M + 2)` in the `M + 2` random-feature concentration bounds
   while sharing the three Gram concentration tail events (`Ex, Ey, Eu` of probability at most
   `δ / 2` each), proving `probReal_norm_sub_rfOperator_rate_gt_le_on_event` and its asymptotic
   Big-O constant form `exists_const_probReal_norm_sub_rfOperator_rate_gt_le` with failure
   probability at most `9 / 2 * δ ≤ 6 * δ`.

## Main declarations

- `Papers.arxiv_2503_00300.probReal_norm_sub_rfOperator_gt_le_of_family_on_event`,
  `Papers.arxiv_2503_00300.probReal_norm_sub_rfOperator_gt_le_on_event`
- `Papers.arxiv_2503_00300.opRateConst`,
  `Papers.arxiv_2503_00300.opRateBound`,
  `Papers.arxiv_2503_00300.probReal_norm_sub_rfOperator_rate_gt_le_on_event`,
  `Papers.arxiv_2503_00300.exists_const_probReal_norm_sub_rfOperator_rate_gt_le`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:Operator}`,
  Theorem `\ref{OL_error}` (Eq. (21)–(22)): all declarations above.

## Formalization notes

- In Theorem `\ref{OL_error}` (`Eq. (21)`–`(22)`), the pseudoinverse denominator `1 - η` is
  sharpened to `1 - 2 * η` (`η ∈ (0, 1/2)`), and Eq. (22) splits the ambient dimension `d` into
  input/output dimensions `d_u, d_v` while explicitly stating measurable `F(ρ)` membership and
  independence for the random intermediate target `v = G (R_u (S_u u))`.
- The random-feature Lipschitz conditions (`IsComponentLipschitzOnReal` for the surrogate maps and
  `IsLipschitzOnSet` for the `bestRFModel - trainedRFModel` differences) depend on the unbounded
  Cauchy random frequencies `ω` and are kept inside the failure event (`*_on_event`) rather than
  assumed uniformly over `Ω`. See `Papers/arxiv_2503_00300/README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2503_00300

/-! ### Theorem 4.3 Part 1: Operator generalization error bound (Eq. (21)) -/

section Theorem43Part1

/-- **Theorem 4.3 (`OL_error`, Part 1, Eq. (21), random encoder on Lipschitz event).**
Combines Lemma 4.1 (`norm_sub_rfOperatorSurrogate_reduced_le`) and Lemma 4.2
(`probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event`) while keeping the
component-wise real-subspace Lipschitz conditions `IsComponentLipschitzOnReal` inside the event. -/
theorem probReal_norm_sub_rfOperator_gt_le_of_family_on_event
    {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup U]
    {d_v M N n m : ℕ} {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    {K_y K_u δ η L_G : ℝ} {γ_y γ_u : ℝ≥0} (hM : 0 < M) (hN : 0 < N) (hKy : 0 < K_y)
    (hKu : 0 < K_u) (hγy : γ_y ≠ 0) (hγu : γ_u ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G) (ys : Fin m → Fin d_v → ℝ) (hsep_y : IsSeparatedPoints K_y ys)
    (hcondNy : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγy : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ)) {ωs_y : Fin N → Ω → Fin d_v → ℝ}
    (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    {G : U → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)}
    (hG : IsLipschitzOperator L_G G) (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : Ω → EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U)
    (v_train : Fin M → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V))
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ur : Fin M → Fin n → ℝ)
    (hur_eq : ∀ (ℓ : Fin M) (i : Fin n), (S_u (u_train ℓ)).ofLp i = (ur ℓ i : ℂ))
    (hsep_u : IsSeparatedPoints K_u ur)
    (hcondNu : 56 * η⁻¹ ^ 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ))
    (hcondγu : K_u⁻¹ * Real.log ((M : ℝ) / η) ≤ (γ_u : ℝ)) {ωs_u : Fin N → Ω → Fin n → ℝ}
    (hind_u : iIndepFun ωs_u P)
    (hlaw_u : ∀ k : Fin N, HasLaw (ωs_u k) (tensorCauchyMeasure n γ_u) P)
    {U_set : Set (EuclideanSpace ℂ (Fin n))} (hU : IsCompact U_set) {u : U}
    (hu_mem : S_u u ∈ U_set) (hu_real : ∀ i : Fin n, ((S_u u).ofLp i).im = 0)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j) :
    P.real {ω |
      L_G * ‖u - R_u ω (S_u u)‖ +
        ‖G (R_u ω (S_u u)) -
          rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin (S_v (G (R_u ω (S_u u))))‖ +
        Real.sqrt (volume.real D_V / (1 - 2 * η)) *
          (2 * Real.sqrt m * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
            (⨆ j : Fin m, (L j + L_bar j)) +
          Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η) *
            (⨆ ℓ : Fin M, ‖u_train ℓ - R_u ω (S_u (u_train ℓ))‖)) <
      ‖G u -
        rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ∧
      IsComponentLipschitzOnReal L (reducedOperatorMap G S_v (R_u ω)) ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_u S_v (R_u ω) u_train (fun k ↦ ωs_u k ω)))} ≤ δ := by
  have : IsProbabilityMeasure P := (hlaw_y ⟨0, hN⟩).isProbabilityMeasure
  refine le_trans ?_
    (probReal_norm_rfOperator_reduced_sub_hat_gt_le_of_family_on_event hD_fin hM hN hKy hKu
      hγy hγu hδ0 hδ1 hη0 hη1 hLG ys hsep_y hcondNy hcondγy hind_y hlaw_y hG S_u S_v R_u
      u_train v_train hv_train ur hur_eq hsep_u hcondNu hcondγu hind_u hlaw_u hU hu_mem hu_real
      hL_nn hL_bar_nn)
  refine measureReal_mono fun ω ⟨hω, h1, h2⟩ ↦ ⟨?_, h1, h2⟩
  have htri := norm_sub_le_norm_sub_add_norm_sub (G u)
    (rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
      (reducedOperatorMap G S_v (R_u ω)) S_u u)
    (rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
      (vecRFModel (fun k ↦ ωs_u k ω)
        (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u)
  have happ := norm_sub_rfOperatorSurrogate_reduced_le hG S_u S_v (R_u ω)
    (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin) u
  linarith

/-- **Theorem 4.3 (`OL_error`, Part 1, Eq. (21), deterministic encoder `R_u` on Lipschitz event).**
Specialization of `probReal_norm_sub_rfOperator_gt_le_of_family_on_event` to a deterministic encoder
`R_u : EuclideanSpace ℂ (Fin n) → U` satisfying `hf`, keeping the random model Lipschitz condition
`IsComponentLipschitzOnReal L_bar (vecRFModel ...)` inside the event. -/
theorem probReal_norm_sub_rfOperator_gt_le_on_event
    {Ω U : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddCommGroup U]
    {d_v M N n m : ℕ} {D_V : Set (Fin d_v → ℝ)} (hD_fin : volume D_V ≠ ⊤)
    {K_y K_u δ η L_G : ℝ} {γ_y γ_u : ℝ≥0} (hM : 0 < M) (hN : 0 < N) (hKy : 0 < K_y)
    (hKu : 0 < K_u) (hγy : γ_y ≠ 0) (hγu : γ_u ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η)
    (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G) (ys : Fin m → Fin d_v → ℝ) (hsep_y : IsSeparatedPoints K_y ys)
    (hcondNy : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγy : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ)) {ωs_y : Fin N → Ω → Fin d_v → ℝ}
    (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    {G : U → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)}
    (hG : IsLipschitzOperator L_G G) (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (R_u : EuclideanSpace ℂ (Fin n) → U) (u_train : Fin M → U)
    (v_train : Fin M → Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V))
    (hv_train : ∀ ℓ : Fin M, v_train ℓ = G (u_train ℓ)) (ur : Fin M → Fin n → ℝ)
    (hur_eq : ∀ (ℓ : Fin M) (i : Fin n), (S_u (u_train ℓ)).ofLp i = (ur ℓ i : ℂ))
    (hsep_u : IsSeparatedPoints K_u ur)
    (hcondNu : 56 * η⁻¹ ^ 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ))
    (hcondγu : K_u⁻¹ * Real.log ((M : ℝ) / η) ≤ (γ_u : ℝ)) {ωs_u : Fin N → Ω → Fin n → ℝ}
    (hind_u : iIndepFun ωs_u P)
    (hlaw_u : ∀ k : Fin N, HasLaw (ωs_u k) (tensorCauchyMeasure n γ_u) P)
    {U_set : Set (EuclideanSpace ℂ (Fin n))} (hU : IsCompact U_set) {u : U}
    (hu_mem : S_u u ∈ U_set) (hu_real : ∀ i : Fin n, ((S_u u).ofLp i).im = 0)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j)
    (hf : IsComponentLipschitzOnReal L (reducedOperatorMap G S_v R_u)) :
    P.real {ω |
      L_G * ‖u - R_u (S_u u)‖ +
        ‖G (R_u (S_u u)) -
          rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin (S_v (G (R_u (S_u u))))‖ +
        Real.sqrt (volume.real D_V / (1 - 2 * η)) *
          (2 * Real.sqrt m * euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ)) *
            (⨆ j : Fin m, (L j + L_bar j)) +
          Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η) *
            (⨆ ℓ : Fin M, ‖u_train ℓ - R_u (S_u (u_train ℓ))‖)) <
      ‖G u -
        rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_u S_v R_u u_train (fun k ↦ ωs_u k ω)))} ≤ δ := by
  have : IsProbabilityMeasure P := (hlaw_y ⟨0, hN⟩).isProbabilityMeasure
  refine le_trans ?_
    (probReal_norm_sub_rfOperator_gt_le_of_family_on_event hD_fin hM hN hKy hKu hγy hγu hδ0
      hδ1 hη0 hη1 hLG ys hsep_y hcondNy hcondγy hind_y hlaw_y hG S_u S_v (fun _ ↦ R_u) u_train
      v_train hv_train ur hur_eq hsep_u hcondNu hcondγu hind_u hlaw_u hU hu_mem hu_real hL_nn
      hL_bar_nn)
  exact measureReal_mono fun ω ⟨hω, hf_bar⟩ ↦ ⟨hω, hf, hf_bar⟩

end Theorem43Part1

/-! ### Theorem 4.3 Part 2: Explicit convergence rate (Eq. (22)) -/

section Theorem43Part2

/-- Explicit rate prefactor `C` in Theorem 4.3 Part 2 (Eq. (22)), independent of `N`, `h_X`,
`h_Y`, `h_u`, the separation distances `K_x, K_y, K_u`, and the Cauchy scales `γ_x, γ_y, γ_u`.
Rescales non-Gram concentration tolerances to `δ / (M + 2)` so the overall union bound stays
at most `9 / 2 * δ ≤ 6 * δ`. -/
@[expose] noncomputable def opRateConst (d_u d_v n m M : ℕ)
    (vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL : ℝ) : ℝ :=
  let δ_rf := δ / ((M : ℝ) + 2)
  let K_fac := Real.sqrt (vol_V / (1 - 2 * η)) *
    (Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η))
  let A_N := L_G * Real.sqrt (cauchyRateCoeffN vol_U B_u δ_rf) +
    Real.sqrt (cauchyRateCoeffN vol_V B_v δ_rf) +
    K_fac * Real.sqrt (cauchyRateCoeffN vol_U B_tr δ_rf)
  let A_X2 := L_G * Real.sqrt (cauchyRateCoeffH2 vol_U L_u) +
    K_fac * Real.sqrt (cauchyRateCoeffH2 vol_U L_tr)
  let A_Xd := L_G * Real.sqrt (cauchyRateCoeffHd d_u n B_u δ_rf η) +
    K_fac * Real.sqrt (cauchyRateCoeffHd d_u n B_tr δ_rf η)
  let A_Y2 := Real.sqrt (cauchyRateCoeffH2 vol_V L_v)
  let A_Yd := Real.sqrt (cauchyRateCoeffHd d_v m B_v δ_rf η)
  let A_hu := Real.sqrt (vol_V / (1 - 2 * η)) * (2 * Real.sqrt m * sumL)
  A_N + A_X2 + A_Xd + A_Y2 + A_Yd + A_hu

/-- Definitional expansion of `opRateConst`. -/
theorem opRateConst_def (d_u d_v n m M : ℕ)
    (vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL : ℝ) :
    opRateConst d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL =
      (L_G * Real.sqrt (cauchyRateCoeffN vol_U B_u (δ / ((M : ℝ) + 2))) +
        Real.sqrt (cauchyRateCoeffN vol_V B_v (δ / ((M : ℝ) + 2))) +
        (Real.sqrt (vol_V / (1 - 2 * η)) *
          (Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η))) *
          Real.sqrt (cauchyRateCoeffN vol_U B_tr (δ / ((M : ℝ) + 2)))) +
      (L_G * Real.sqrt (cauchyRateCoeffH2 vol_U L_u) +
        (Real.sqrt (vol_V / (1 - 2 * η)) *
          (Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η))) *
          Real.sqrt (cauchyRateCoeffH2 vol_U L_tr)) +
      (L_G * Real.sqrt (cauchyRateCoeffHd d_u n B_u (δ / ((M : ℝ) + 2)) η) +
        (Real.sqrt (vol_V / (1 - 2 * η)) *
          (Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η))) *
          Real.sqrt (cauchyRateCoeffHd d_u n B_tr (δ / ((M : ℝ) + 2)) η)) +
      Real.sqrt (cauchyRateCoeffH2 vol_V L_v) +
      Real.sqrt (cauchyRateCoeffHd d_v m B_v (δ / ((M : ℝ) + 2)) η) +
      Real.sqrt (vol_V / (1 - 2 * η)) * (2 * Real.sqrt m * sumL) := rfl

/-- Nonnegativity of `opRateConst` under the standing positivity hypotheses. -/
theorem opRateConst_nonneg (d_u d_v n m M : ℕ)
    {vol_U vol_V : ℝ} (B_u B_v B_tr : ℝ) {δ η L_G normSv : ℝ} (L_u L_v L_tr : ℝ) {sumL : ℝ}
    (hvolU : 0 ≤ vol_U) (hvolV : 0 ≤ vol_V) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G) (hSv : 0 ≤ normSv) (hsumL : 0 ≤ sumL) :
    0 ≤ opRateConst d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL := by
  have h1m2η : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hδrf0 : 0 < δ / ((M : ℝ) + 2) := div_pos hδ0 hM2
  have hδrf1 : δ / ((M : ℝ) + 2) < 1 :=
    (div_lt_one hM2).mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have := cauchyRateCoeffN_nonneg hvolU B_u (δ / ((M : ℝ) + 2))
  have := cauchyRateCoeffN_nonneg hvolV B_v (δ / ((M : ℝ) + 2))
  have := cauchyRateCoeffN_nonneg hvolU B_tr (δ / ((M : ℝ) + 2))
  have := cauchyRateCoeffH2_nonneg hvolU L_u
  have := cauchyRateCoeffH2_nonneg hvolU L_tr
  have := cauchyRateCoeffH2_nonneg hvolV L_v
  have := cauchyRateCoeffHd_nonneg d_u n B_u hδrf0 hδrf1 hη0 hη1
  have := cauchyRateCoeffHd_nonneg d_u n B_tr hδrf0 hδrf1 hη0 hη1
  have := cauchyRateCoeffHd_nonneg d_v m B_v hδrf0 hδrf1 hη0 hη1
  rw [opRateConst_def]; positivity

/-- Explicit operator-learning rate bound in Theorem 4.3 Part 2 (Eq. (22)):
`opRateConst * ((√N)⁻¹ + h_X + h_X^{d_u/2} + h_Y + h_Y^{d_v/2} + h_u)`. -/
@[expose] noncomputable def opRateBound (d_u d_v n m M : ℕ)
    (vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL : ℝ)
    (N : ℕ) (h_X h_Y h_u : ℝ) : ℝ :=
  opRateConst d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL *
    ((Real.sqrt N)⁻¹ + h_X + h_X ^ ((d_u : ℝ) / 2) + h_Y + h_Y ^ ((d_v : ℝ) / 2) + h_u)

/-- Definitional expansion of `opRateBound`. -/
theorem opRateBound_def (d_u d_v n m M : ℕ)
    (vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL : ℝ)
    (N : ℕ) (h_X h_Y h_u : ℝ) :
    opRateBound d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL
        N h_X h_Y h_u =
      opRateConst d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL *
        ((Real.sqrt N)⁻¹ + h_X + h_X ^ ((d_u : ℝ) / 2) + h_Y + h_Y ^ ((d_v : ℝ) / 2) + h_u) :=
  rfl

/-- Nonnegativity of `opRateBound`. -/
theorem opRateBound_nonneg (d_u d_v n m M : ℕ)
    {vol_U vol_V : ℝ} (B_u B_v B_tr : ℝ) {δ η L_G normSv : ℝ} (L_u L_v L_tr : ℝ) {sumL : ℝ}
    (hvolU : 0 ≤ vol_U) (hvolV : 0 ≤ vol_V) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G) (hSv : 0 ≤ normSv) (hsumL : 0 ≤ sumL)
    (N : ℕ) {h_X h_Y h_u : ℝ} (hhX : 0 ≤ h_X) (hhY : 0 ≤ h_Y) (hhu : 0 ≤ h_u) :
    0 ≤ opRateBound d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL
      N h_X h_Y h_u := by
  rw [opRateBound_def]
  have := opRateConst_nonneg d_u d_v n m M B_u B_v B_tr L_u L_v L_tr
    hvolU hvolV hδ0 hδ1 hη0 hη1 hLG hSv hsumL
  have := Real.rpow_nonneg hhX ((d_u : ℝ) / 2)
  have := Real.rpow_nonneg hhY ((d_v : ℝ) / 2)
  positivity

private lemma deterministic_rate_assembly {d_u d_v n m M N : ℕ}
    {vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL h_X h_Y h_u : ℝ}
    (hvolU : 0 ≤ vol_U) (hvolV : 0 ≤ vol_V) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G) (hSv : 0 ≤ normSv) (hsumL : 0 ≤ sumL)
    (hhX : 0 ≤ h_X) (hhY : 0 ≤ h_Y) (hhu : 0 ≤ h_u) {err_u err_v err_tr err_tot : ℝ}
    (h_part1 : err_tot ≤ L_G * err_u + err_v + Real.sqrt (vol_V / (1 - 2 * η)) *
      (2 * Real.sqrt m * h_u * sumL +
        Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η) * err_tr))
    (h_u_bd : err_u ≤ cauchyRateBound d_u n vol_U B_u (δ / ((M : ℝ) + 2)) η L_u N h_X)
    (h_v_bd : err_v ≤ cauchyRateBound d_v m vol_V B_v (δ / ((M : ℝ) + 2)) η L_v N h_Y)
    (h_tr_bd : err_tr ≤ cauchyRateBound d_u n vol_U B_tr (δ / ((M : ℝ) + 2)) η L_tr N h_X) :
    err_tot ≤ opRateBound d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv
      L_u L_v L_tr sumL N h_X h_Y h_u := by
  have h1m2η : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hδrf0 : 0 < δ / ((M : ℝ) + 2) := div_pos hδ0 hM2
  have hδrf1 : δ / ((M : ℝ) + 2) < 1 :=
    (div_lt_one hM2).mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
  set δ_rf : ℝ := δ / ((M : ℝ) + 2)
  set K_fac := Real.sqrt (vol_V / (1 - 2 * η)) *
    (Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η))
  set A_N := L_G * Real.sqrt (cauchyRateCoeffN vol_U B_u δ_rf) +
    Real.sqrt (cauchyRateCoeffN vol_V B_v δ_rf) +
    K_fac * Real.sqrt (cauchyRateCoeffN vol_U B_tr δ_rf)
  set A_X2 := L_G * Real.sqrt (cauchyRateCoeffH2 vol_U L_u) +
    K_fac * Real.sqrt (cauchyRateCoeffH2 vol_U L_tr)
  set A_Xd := L_G * Real.sqrt (cauchyRateCoeffHd d_u n B_u δ_rf η) +
    K_fac * Real.sqrt (cauchyRateCoeffHd d_u n B_tr δ_rf η)
  set A_Y2 := Real.sqrt (cauchyRateCoeffH2 vol_V L_v)
  set A_Yd := Real.sqrt (cauchyRateCoeffHd d_v m B_v δ_rf η)
  set A_hu := Real.sqrt (vol_V / (1 - 2 * η)) * (2 * Real.sqrt m * sumL)
  set C := opRateConst d_u d_v n m M vol_U vol_V B_u B_v B_tr δ η L_G normSv L_u L_v L_tr sumL
  have hC_eq : C = A_N + A_X2 + A_Xd + A_Y2 + A_Yd + A_hu := opRateConst_def ..
  have hK : 0 ≤ K_fac := by dsimp only [K_fac]; positivity
  have hA_N : 0 ≤ A_N := by
    have := cauchyRateCoeffN_nonneg hvolU B_u δ_rf
    have := cauchyRateCoeffN_nonneg hvolV B_v δ_rf
    have := cauchyRateCoeffN_nonneg hvolU B_tr δ_rf; dsimp only [A_N]; positivity
  have hA_X2 : 0 ≤ A_X2 := by
    have := cauchyRateCoeffH2_nonneg hvolU L_u; have := cauchyRateCoeffH2_nonneg hvolU L_tr
    dsimp only [A_X2]; positivity
  have hA_Xd : 0 ≤ A_Xd := by
    have := cauchyRateCoeffHd_nonneg d_u n B_u hδrf0 hδrf1 hη0 hη1
    have := cauchyRateCoeffHd_nonneg d_u n B_tr hδrf0 hδrf1 hη0 hη1; dsimp only [A_Xd]; positivity
  have hA_Y2 : 0 ≤ A_Y2 := Real.sqrt_nonneg _
  have hA_Yd : 0 ≤ A_Yd := Real.sqrt_nonneg _
  have hA_hu : 0 ≤ A_hu := by dsimp only [A_hu]; positivity
  have hcomb : err_tot ≤ A_N * (Real.sqrt N)⁻¹ + A_X2 * h_X + A_Xd * h_X ^ ((d_u : ℝ) / 2) +
      A_Y2 * h_Y + A_Yd * h_Y ^ ((d_v : ℝ) / 2) + A_hu * h_u := by
    have := mul_le_mul_of_nonneg_left h_u_bd hLG
    have := mul_le_mul_of_nonneg_left h_tr_bd hK
    have hexp : Real.sqrt (vol_V / (1 - 2 * η)) * (2 * Real.sqrt m * h_u * sumL +
        Real.sqrt 2 * normSv * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η) * err_tr) =
        A_hu * h_u + K_fac * err_tr := by dsimp only [A_hu, K_fac]; ring
    have hreg : L_G * cauchyRateBound d_u n vol_U B_u δ_rf η L_u N h_X +
        cauchyRateBound d_v m vol_V B_v δ_rf η L_v N h_Y + A_hu * h_u +
        K_fac * cauchyRateBound d_u n vol_U B_tr δ_rf η L_tr N h_X =
        A_N * (Real.sqrt N)⁻¹ + A_X2 * h_X + A_Xd * h_X ^ ((d_u : ℝ) / 2) +
          A_Y2 * h_Y + A_Yd * h_Y ^ ((d_v : ℝ) / 2) + A_hu * h_u := by
      simp only [cauchyRateBound_def, A_N, A_X2, A_Xd, A_Y2, A_Yd]; ring
    linarith
  have := mul_le_mul_of_nonneg_right (show A_N ≤ C by rw [hC_eq]; linarith)
    (inv_nonneg.mpr (Real.sqrt_nonneg N))
  have := mul_le_mul_of_nonneg_right (show A_X2 ≤ C by rw [hC_eq]; linarith) hhX
  have := mul_le_mul_of_nonneg_right (show A_Xd ≤ C by rw [hC_eq]; linarith)
    (Real.rpow_nonneg hhX ((d_u : ℝ) / 2))
  have := mul_le_mul_of_nonneg_right (show A_Y2 ≤ C by rw [hC_eq]; linarith) hhY
  have := mul_le_mul_of_nonneg_right (show A_Yd ≤ C by rw [hC_eq]; linarith)
    (Real.rpow_nonneg hhY ((d_v : ℝ) / 2))
  have := mul_le_mul_of_nonneg_right (show A_hu ≤ C by rw [hC_eq]; linarith) hhu
  rw [opRateBound_def]; linarith

/-- **Theorem 4.3 (`OL_error`, Part 2, Eq. (22), on Lipschitz event).**
Shares the three Gram concentration tail events (`Ex, Ey, Eu`, each of probability at most `δ / 2`)
and evaluates the `M + 2` approximation/decay/collocation bounds at `δ_rf = δ / (M + 2)`, yielding
total failure probability at most `9 / 2 * δ ≤ 6 * δ`. -/
theorem probReal_norm_sub_rfOperator_rate_gt_le_on_event
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d_u d_v n m M N : ℕ}
    {D_U : Set (Fin d_u → ℝ)} (hDu : IsCompact D_U) (hDu_meas : MeasurableSet D_U)
    {D_V : Set (Fin d_v → ℝ)} (hDv : IsCompact D_V) (hDv_meas : MeasurableSet D_V)
    {B_u B_v B_tr K_x K_y K_u δ η L_G L_u L_v L_tr : ℝ} {γ_x γ_y γ_u : ℝ≥0}
    (hn : 0 < n) (hm : 0 < m) (hM : 0 < M) (hN : 0 < N) (hKx : 0 < K_x) (hKy : 0 < K_y)
    (hKu : 0 < K_u) (hγx : γ_x ≠ 0) (hγy : γ_y ≠ 0) (hγu : γ_u ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 < η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G) (hLu : 0 ≤ L_u) (hLv : 0 ≤ L_v)
    (hLtr : 0 ≤ L_tr) (xs : Fin n → Fin d_u → ℝ) (hxs : ∀ i : Fin n, xs i ∈ D_U)
    (hsep_x : IsSeparatedPoints K_x xs) (ys : Fin m → Fin d_v → ℝ) (hys : ∀ j : Fin m, ys j ∈ D_V)
    (hsep_y : IsSeparatedPoints K_y ys)
    (hcondNx : 56 * η⁻¹ ^ 2 * (n : ℝ) * Real.log (2 * (n : ℝ) / δ) ≤ (N : ℝ))
    (hcondγx : K_x⁻¹ * Real.log ((n : ℝ) / η) ≤ (γ_x : ℝ))
    (hcondNy : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
    (hcondγy : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ))
    (hcondNu : 56 * η⁻¹ ^ 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ))
    (hcondγu : K_u⁻¹ * Real.log ((M : ℝ) / η) ≤ (γ_u : ℝ))
    {ωs_x : Fin N → Ω → Fin d_u → ℝ} {ωs_y : Fin N → Ω → Fin d_v → ℝ}
    {ωs_u : Fin N → Ω → Fin n → ℝ} (hind_x : iIndepFun ωs_x P)
    (hlaw_x : ∀ k : Fin N, HasLaw (ωs_x k) (tensorCauchyMeasure d_u γ_x) P)
    (hind_y : iIndepFun ωs_y P)
    (hlaw_y : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
    (h_indep_xy : IndepFun (fun ω k ↦ ωs_x k ω) (fun ω k ↦ ωs_y k ω) P)
    (hind_u : iIndepFun ωs_u P)
    (hlaw_u : ∀ k : Fin N, HasLaw (ωs_u k) (tensorCauchyMeasure n γ_u) P)
    {G : Lp ℂ 2 ((volume : Measure (Fin d_u → ℝ)).restrict D_U) →
      Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)} (hG : IsLipschitzOperator L_G G)
    (S_u : Lp ℂ 2 ((volume : Measure (Fin d_u → ℝ)).restrict D_U) → EuclideanSpace ℂ (Fin n))
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (u_spec : CauchyFeatureSpec d_u γ_x) (hu_B : rhoNormSq d_u γ_x u_spec.fourierDensity ≤ B_u ^ 2)
    (hu_su : S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) = pointEvalSample xs u_spec)
    (v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y)
    (hv_fHat_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω'))
    (hv_B : ∀ ξ : Fin N → Fin d_u → ℝ, rhoNormSq d_v γ_y (v_of ξ).fourierDensity ≤ B_v ^ 2)
    (hv_eq : ∀ ξ : Fin N → Fin d_u → ℝ,
      G (rfRecoveryLp xs ξ hDu.measure_lt_top.ne (pointEvalSample xs u_spec)) =
        cauchySpecLp (v_of ξ) hDv.measure_lt_top.ne)
    (hv_sv : ∀ ξ : Fin N → Fin d_u → ℝ,
      S_v (cauchySpecLp (v_of ξ) hDv.measure_lt_top.ne) = pointEvalSample ys (v_of ξ))
    (u_train_spec : Fin M → CauchyFeatureSpec d_u γ_x)
    (htr_B : ∀ ℓ : Fin M, rhoNormSq d_u γ_x (u_train_spec ℓ).fourierDensity ≤ B_tr ^ 2)
    (htr_su : ∀ ℓ : Fin M, S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne) =
      pointEvalSample xs (u_train_spec ℓ)) (ur : Fin M → Fin n → ℝ)
    (hur_eq : ∀ (ℓ : Fin M) (i : Fin n),
      (S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne)).ofLp i = (ur ℓ i : ℂ))
    (hsep_u : IsSeparatedPoints K_u ur) {U_set : Set (EuclideanSpace ℂ (Fin n))}
    (hU : IsCompact U_set) (hu_mem : S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) ∈ U_set)
    (hu_real : ∀ i : Fin n, ((S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne)).ofLp i).im = 0)
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j) :
    let u := cauchySpecLp u_spec hDu.measure_lt_top.ne
    let u_train := fun ℓ : Fin M ↦ cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne
    let v_train := fun ℓ : Fin M ↦ G (u_train ℓ)
    P.real {ω |
      opRateBound d_u d_v n m M (volume.real D_U) (volume.real D_V) B_u B_v B_tr δ η L_G ‖S_v‖
        L_u L_v L_tr (⨆ j : Fin m, (L j + L_bar j)) N (fillInDistance D_U xs)
        (fillInDistance D_V ys) (euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ))) <
      ‖G u -
        rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ∧
      IsComponentLipschitzOnReal L
        (reducedOperatorMap G S_v (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne)) ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_u S_v
            (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne)
            u_train (fun k ↦ ωs_u k ω))) ∧
      IsLipschitzOnSet D_U L_u (fun x ↦
        bestRFModel d_u γ_x u_spec.fourierDensity
          (Real.sqrt (rhoNormSq d_u γ_x u_spec.fourierDensity) * Real.sqrt N) N
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_spec (xs i))) x) ∧
      IsLipschitzOnSet D_V L_v (fun y ↦
        bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N) N
          (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y) ∧
      ∀ ℓ : Fin M, IsLipschitzOnSet D_U L_tr (fun x ↦
        bestRFModel d_u γ_x (u_train_spec ℓ).fourierDensity
          (Real.sqrt (rhoNormSq d_u γ_x (u_train_spec ℓ).fourierDensity) * Real.sqrt N) N
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_train_spec ℓ (xs i))) x)} ≤ 6 * δ := by
  have : IsProbabilityMeasure P := hind_x.isProbabilityMeasure
  have hη_lt1 : η < 1 := by linarith
  have hM2_pos : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  set δ_rf : ℝ := δ / ((M : ℝ) + 2)
  have hδrf0 : 0 < δ_rf := div_pos hδ0 hM2_pos
  have hδrf1 : δ_rf < 1 :=
    (div_lt_one hM2_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
  let u := cauchySpecLp u_spec hDu.measure_lt_top.ne
  let u_train := fun ℓ : Fin M ↦ cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne
  let v_train := fun ℓ : Fin M ↦ G (u_train ℓ)
  let R_u : Ω → EuclideanSpace ℂ (Fin n) →
      Lp ℂ 2 ((volume : Measure (Fin d_u → ℝ)).restrict D_U) :=
    fun ω ↦ rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne
  let h_X := fillInDistance D_U xs; let h_Y := fillInDistance D_V ys
  let h_u := euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ))
  let sumL := ⨆ j : Fin m, (L j + L_bar j)
  let Ey : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
      (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1)}
  let Eu : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix ur (fun k ↦ ωs_u k ω) *
      (randomFeatureMatrix ur (fun k ↦ ωs_u k ω)).conjTranspose) - 1)}
  let Ex : Set Ω := {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
    (randomFeatureMatrix xs (fun k ↦ ωs_x k ω) *
      (randomFeatureMatrix xs (fun k ↦ ωs_x k ω)).conjTranspose) - 1)}
  let E_u : Set Ω := {ω |
    cauchyRateBound d_u n (volume.real D_U) B_u δ_rf η L_u N h_X <
      ‖u - rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne
        (pointEvalSample xs u_spec)‖ ∧
    matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs_x k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs_x k ω)).conjTranspose) - 1) ≤ 2 * η ∧
    IsLipschitzOnSet D_U L_u (fun x ↦
      bestRFModel d_u γ_x u_spec.fourierDensity
        (Real.sqrt (rhoNormSq d_u γ_x u_spec.fourierDensity) * Real.sqrt N) N
        (fun k ↦ ωs_x k ω) x -
      trainedRFModel (fun k ↦ ωs_x k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
          (fun i ↦ u_spec (xs i))) x)}
  let E_v : Set Ω := {ω |
    cauchyRateBound d_v m (volume.real D_V) B_v δ_rf η L_v N h_Y <
      ‖cauchySpecLp (v_of (fun k ↦ ωs_x k ω)) hDv.measure_lt_top.ne -
        rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne
          (pointEvalSample ys (v_of (fun k ↦ ωs_x k ω)))‖ ∧
    matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys (fun k ↦ ωs_y k ω) *
        (randomFeatureMatrix ys (fun k ↦ ωs_y k ω)).conjTranspose) - 1) ≤ 2 * η ∧
    IsLipschitzOnSet D_V L_v (fun y ↦
      bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
        (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N) N
        (fun k ↦ ωs_y k ω) y -
      trainedRFModel (fun k ↦ ωs_y k ω)
        (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
          (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y)}
  let E_tr : Fin M → Set Ω := fun ℓ ↦ {ω |
    cauchyRateBound d_u n (volume.real D_U) B_tr δ_rf η L_tr N h_X <
      ‖u_train ℓ - rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne
        (pointEvalSample xs (u_train_spec ℓ))‖ ∧
    matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs_x k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs_x k ω)).conjTranspose) - 1) ≤ 2 * η ∧
    IsLipschitzOnSet D_U L_tr (fun x ↦
      bestRFModel d_u γ_x (u_train_spec ℓ).fourierDensity
        (Real.sqrt (rhoNormSq d_u γ_x (u_train_spec ℓ).fourierDensity) * Real.sqrt N) N
        (fun k ↦ ωs_x k ω) x -
      trainedRFModel (fun k ↦ ωs_x k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
          (fun i ↦ u_train_spec ℓ (xs i))) x)}
  have hsumL_nn : 0 ≤ sumL :=
    (add_nonneg (hL_nn ⟨0, hm⟩) (hL_bar_nn ⟨0, hm⟩)).trans
      (le_ciSup (Finite.bddAbove_range (fun j ↦ L j + L_bar j)) ⟨0, hm⟩)
  have hP_y : P.real Ey ≤ δ / 2 :=
    probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hKy hγy hδ0 hδ1 hη0 hη_lt1
      hsep_y hcondNy hcondγy hind_y hlaw_y
  have hP_u_gram : P.real Eu ≤ δ / 2 :=
    probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hKu hγu hδ0 hδ1 hη0 hη_lt1
      hsep_u hcondNu hcondγu hind_u hlaw_u
  have hP_x : P.real Ex ≤ δ / 2 :=
    probReal_randomFeatureGram_sub_one_gt_le_half_of_fiftySix hN hKx hγx hδ0 hδ1 hη0 hη_lt1
      hsep_x hcondNx hcondγx hind_x hlaw_x
  have hP_u : P.real E_u ≤ 3 * δ_rf :=
    probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_good_gram u_spec hDu hDu_meas hu_B
      hn hN hδrf0 hδrf1 hη0 hη1 hLu xs hxs hind_x hlaw_x
  have hx_aemeas : AEMeasurable (fun ω k ↦ ωs_x k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlaw_x k).aemeasurable
  have hP_v : P.real E_v ≤ 3 * δ_rf :=
    probReal_norm_vSpec_sub_rfRecovery_gt_le_on_good_gram v_of hv_fHat_meas hDv hDv_meas hv_B
      hm hN hδrf0 hδrf1 hη0 hη1 hLv ys hys hx_aemeas hind_y hlaw_y h_indep_xy
  have hP_tr_each : ∀ ℓ : Fin M, P.real (E_tr ℓ) ≤ 3 * δ_rf := fun ℓ ↦
    probReal_norm_cauchySpecLp_sub_rfRecovery_gt_le_on_good_gram (u_train_spec ℓ) hDu hDu_meas
      (htr_B ℓ) hn hN hδrf0 hδrf1 hη0 hη1 hLtr xs hxs hind_x hlaw_x
  have hP_tr : P.real (⋃ ℓ : Fin M, E_tr ℓ) ≤ 3 * (M : ℝ) * δ_rf := by
    refine (measureReal_iUnion_fintype_le E_tr).trans ?_
    refine (Finset.sum_le_sum fun ℓ _ ↦ hP_tr_each ℓ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hA_eq : ∀ ω : Ω,
      complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) (fun k ↦ ωs_u k ω) =
        randomFeatureMatrix ur (fun k ↦ ωs_u k ω) := fun ω ↦ by
    have hfun : (fun (ℓ : Fin M) (i : Fin n) ↦ (S_u (u_train ℓ)).ofLp i) =
        fun (ℓ : Fin M) (i : Fin n) ↦ (ur ℓ i : ℂ) :=
      funext fun ℓ ↦ funext fun i ↦ hur_eq ℓ i
    rw [hfun, complexFeatureMatrix_ofReal]
  have hu_train_real : ∀ (ℓ : Fin M) (i : Fin n), ((S_u (u_train ℓ)).ofLp i).im = 0 :=
    fun ℓ i ↦ by rw [hur_eq]; simp
  refine (measureReal_mono (μ := P)
      (s₂ := Ey ∪ (Eu ∪ (Ex ∪ (E_u ∪ (E_v ∪ ⋃ ℓ : Fin M, E_tr ℓ))))) ?_).trans ?_
  · intro ω ⟨hlt, hf_ω, hf_bar_ω, hlu_ω, hlv_ω, hltr_ω⟩
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt,
      Ey, Eu, Ex, E_u, E_v, E_tr] at hnot
    rcases hnot with ⟨hgy, hgu, hgx, hu_ok, hv_ok, htr_ok⟩
    have hgu' : matrixL2Norm ((N : ℂ)⁻¹ •
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) (fun k ↦ ωs_u k ω) *
          (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i)
            (fun k ↦ ωs_u k ω)).conjTranspose) - 1) ≤ 2 * η := by
      rw [hA_eq ω]; exact hgu
    have hop' : ‖G u -
        rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ≤
        L_G * ‖u - R_u ω (S_u u)‖ +
          ‖G (R_u ω (S_u u)) -
            rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne (S_v (G (R_u ω (S_u u))))‖ +
          Real.sqrt (volume.real D_V / (1 - 2 * η)) *
            (2 * Real.sqrt m * h_u * sumL +
              Real.sqrt 2 * ‖S_v‖ * L_G * Real.sqrt M / Real.sqrt (1 - 2 * η) *
                (⨆ ℓ : Fin M, ‖u_train ℓ - R_u ω (S_u (u_train ℓ))‖)) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (G u)
        (rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne)
          (reducedOperatorMap G S_v (R_u ω)) S_u u)
        (rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u)
      have happ := norm_sub_rfOperatorSurrogate_reduced_le hG S_u S_v (R_u ω)
        (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne) u
      have hest := norm_rfOperator_reduced_sub_hat_le hDv.measure_lt_top.ne ys
        (fun k ↦ ωs_y k ω) hLG hη1 hG S_u S_v (R_u ω) hM u_train v_train
        (fun _ ↦ rfl) (fun k ↦ ωs_u k ω) hU hu_mem hL_nn hL_bar_nn hf_ω hf_bar_ω hu_real
        hu_train_real hgy hgu'
      linarith
    have hu' := not_lt.mp fun hgt ↦ hu_ok ⟨hgt, hgx, hlu_ω⟩
    rw [← hu_su] at hu'
    have hv' := not_lt.mp fun hgt ↦ hv_ok ⟨hgt, hgy, hlv_ω⟩
    rw [← hv_sv (fun k ↦ ωs_x k ω), ← hv_eq (fun k ↦ ωs_x k ω), ← hu_su] at hv'
    have htr' : (⨆ ℓ : Fin M, ‖u_train ℓ - R_u ω (S_u (u_train ℓ))‖) ≤
        cauchyRateBound d_u n (volume.real D_U) B_tr δ_rf η L_tr N h_X := by
      have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      refine ciSup_le fun ℓ ↦ ?_
      rw [htr_su ℓ]
      exact not_lt.mp fun hgt ↦ htr_ok ℓ ⟨hgt, hgx, hltr_ω ℓ⟩
    have hdet := deterministic_rate_assembly (vol_U := volume.real D_U) (vol_V := volume.real D_V)
      measureReal_nonneg measureReal_nonneg hδ0 hδ1 hη0.le hη1 hLG (norm_nonneg S_v) hsumL_nn
      (fillInDistance_nonneg D_U xs) (fillInDistance_nonneg D_V ys)
      (euclidFillInDistance_nonneg hM hU _) hop' hu' hv' htr'
    exact absurd hlt (not_lt_of_ge hdet)
  · have hu1 := measureReal_union_le (μ := P) Ey (Eu ∪ (Ex ∪ (E_u ∪ (E_v ∪ ⋃ ℓ : Fin M, E_tr ℓ))))
    have hu2 := measureReal_union_le (μ := P) Eu (Ex ∪ (E_u ∪ (E_v ∪ ⋃ ℓ : Fin M, E_tr ℓ)))
    have hu3 := measureReal_union_le (μ := P) Ex (E_u ∪ (E_v ∪ ⋃ ℓ : Fin M, E_tr ℓ))
    have hu4 := measureReal_union_le (μ := P) E_u (E_v ∪ ⋃ ℓ : Fin M, E_tr ℓ)
    have hu5 := measureReal_union_le (μ := P) E_v (⋃ ℓ : Fin M, E_tr ℓ)
    have hsum_rf : 3 * δ_rf + 3 * δ_rf + 3 * (M : ℝ) * δ_rf = 3 * δ := by
      dsimp only [δ_rf]; field_simp [hM2_pos.ne']; ring
    linarith

/-- **Theorem 4.3 (`OL_error`, Part 2, Eq. (22), asymptotic Big-O constant form).**
There exists a positive constant `C = max 1 (opRateConst ...)` independent of `N`, `K_x`, `K_y`,
`K_u`, `γ_x`, `γ_y`, `γ_u`, `xs`, `ys`, `u_spec`, `v_of`, `u_train_spec`, `ur`, `U_set`, `S_u`,
`ωs_x`, `ωs_y`, `ωs_u`, and `ω` such that the bad-or-rate-exceeded event has failure probability
at most `6 * δ`. -/
theorem exists_const_probReal_norm_sub_rfOperator_rate_gt_le
    {d_u d_v n m M : ℕ}
    {D_U : Set (Fin d_u → ℝ)} (hDu : IsCompact D_U) (hDu_meas : MeasurableSet D_U)
    {D_V : Set (Fin d_v → ℝ)} (hDv : IsCompact D_V) (hDv_meas : MeasurableSet D_V)
    {B_u B_v B_tr δ η L_G L_u L_v L_tr : ℝ} (hn : 0 < n) (hm : 0 < m) (hM : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hη0 : 0 < η) (hη1 : 2 * η < 1) (hLG : 0 ≤ L_G)
    (hLu : 0 ≤ L_u) (hLv : 0 ≤ L_v) (hLtr : 0 ≤ L_tr)
    (S_v : Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin m))
    {L L_bar : Fin m → ℝ} (hL_nn : ∀ j, 0 ≤ L j) (hL_bar_nn : ∀ j, 0 ≤ L_bar j) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {N : ℕ} {K_x K_y K_u : ℝ} {γ_x γ_y γ_u : ℝ≥0}
      (_ : 0 < N) (_ : 0 < K_x) (_ : 0 < K_y) (_ : 0 < K_u)
      (_ : γ_x ≠ 0) (_ : γ_y ≠ 0) (_ : γ_u ≠ 0)
      {xs : Fin n → Fin d_u → ℝ} (_ : ∀ i : Fin n, xs i ∈ D_U) (_ : IsSeparatedPoints K_x xs)
      {ys : Fin m → Fin d_v → ℝ} (_ : ∀ j : Fin m, ys j ∈ D_V) (_ : IsSeparatedPoints K_y ys)
      (_ : 56 * η⁻¹ ^ 2 * (n : ℝ) * Real.log (2 * (n : ℝ) / δ) ≤ (N : ℝ))
      (_ : K_x⁻¹ * Real.log ((n : ℝ) / η) ≤ (γ_x : ℝ))
      (_ : 56 * η⁻¹ ^ 2 * (m : ℝ) * Real.log (2 * (m : ℝ) / δ) ≤ (N : ℝ))
      (_ : K_y⁻¹ * Real.log ((m : ℝ) / η) ≤ (γ_y : ℝ))
      (_ : 56 * η⁻¹ ^ 2 * (M : ℝ) * Real.log (2 * (M : ℝ) / δ) ≤ (N : ℝ))
      (_ : K_u⁻¹ * Real.log ((M : ℝ) / η) ≤ (γ_u : ℝ))
      {ωs_x : Fin N → Ω → Fin d_u → ℝ} {ωs_y : Fin N → Ω → Fin d_v → ℝ}
      {ωs_u : Fin N → Ω → Fin n → ℝ} (_ : iIndepFun ωs_x P)
      (_ : ∀ k : Fin N, HasLaw (ωs_x k) (tensorCauchyMeasure d_u γ_x) P) (_ : iIndepFun ωs_y P)
      (_ : ∀ k : Fin N, HasLaw (ωs_y k) (tensorCauchyMeasure d_v γ_y) P)
      (_ : IndepFun (fun ω k ↦ ωs_x k ω) (fun ω k ↦ ωs_y k ω) P) (_ : iIndepFun ωs_u P)
      (_ : ∀ k : Fin N, HasLaw (ωs_u k) (tensorCauchyMeasure n γ_u) P)
      {G : Lp ℂ 2 ((volume : Measure (Fin d_u → ℝ)).restrict D_U) →
        Lp ℂ 2 ((volume : Measure (Fin d_v → ℝ)).restrict D_V)} (_ : IsLipschitzOperator L_G G)
      {S_u : Lp ℂ 2 ((volume : Measure (Fin d_u → ℝ)).restrict D_U) → EuclideanSpace ℂ (Fin n)}
      {u_spec : CauchyFeatureSpec d_u γ_x} (_ : rhoNormSq d_u γ_x u_spec.fourierDensity ≤ B_u ^ 2)
      (_ : S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) = pointEvalSample xs u_spec)
      {v_of : (Fin N → Fin d_u → ℝ) → CauchyFeatureSpec d_v γ_y}
      (_ : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω'))
      (_ : ∀ ξ : Fin N → Fin d_u → ℝ, rhoNormSq d_v γ_y (v_of ξ).fourierDensity ≤ B_v ^ 2)
      (_ : ∀ ξ : Fin N → Fin d_u → ℝ,
        G (rfRecoveryLp xs ξ hDu.measure_lt_top.ne (pointEvalSample xs u_spec)) =
          cauchySpecLp (v_of ξ) hDv.measure_lt_top.ne)
      (_ : ∀ ξ : Fin N → Fin d_u → ℝ,
        S_v (cauchySpecLp (v_of ξ) hDv.measure_lt_top.ne) = pointEvalSample ys (v_of ξ))
      {u_train_spec : Fin M → CauchyFeatureSpec d_u γ_x}
      (_ : ∀ ℓ : Fin M, rhoNormSq d_u γ_x (u_train_spec ℓ).fourierDensity ≤ B_tr ^ 2)
      (_ : ∀ ℓ : Fin M, S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne) =
        pointEvalSample xs (u_train_spec ℓ)) {ur : Fin M → Fin n → ℝ}
      (_ : ∀ (ℓ : Fin M) (i : Fin n),
        (S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne)).ofLp i = (ur ℓ i : ℂ))
      (_ : IsSeparatedPoints K_u ur) {U_set : Set (EuclideanSpace ℂ (Fin n))}
      (_ : IsCompact U_set) (_ : S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) ∈ U_set)
      (_ : ∀ i : Fin n, ((S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne)).ofLp i).im = 0),
      let u := cauchySpecLp u_spec hDu.measure_lt_top.ne
      let u_train := fun ℓ : Fin M ↦ cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne
      let v_train := fun ℓ : Fin M ↦ G (u_train ℓ)
      P.real {ω |
        C * ((Real.sqrt N)⁻¹ + fillInDistance D_U xs +
          fillInDistance D_U xs ^ ((d_u : ℝ) / 2) + fillInDistance D_V ys +
          fillInDistance D_V ys ^ ((d_v : ℝ) / 2) +
          euclidFillInDistance U_set (fun ℓ ↦ S_u (u_train ℓ))) <
        ‖G u -
          rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne)
            (vecRFModel (fun k ↦ ωs_u k ω)
              (hatCoeffMatrix S_u S_v u_train v_train (fun k ↦ ωs_u k ω))) S_u u‖ ∧
        IsComponentLipschitzOnReal L
          (reducedOperatorMap G S_v (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne)) ∧
        IsComponentLipschitzOnReal L_bar
          (vecRFModel (fun k ↦ ωs_u k ω)
            (barCoeffMatrix G S_u S_v
              (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne)
              u_train (fun k ↦ ωs_u k ω))) ∧
        IsLipschitzOnSet D_U L_u (fun x ↦
          bestRFModel d_u γ_x u_spec.fourierDensity
            (Real.sqrt (rhoNormSq d_u γ_x u_spec.fourierDensity) * Real.sqrt N) N
            (fun k ↦ ωs_x k ω) x -
          trainedRFModel (fun k ↦ ωs_x k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
              (fun i ↦ u_spec (xs i))) x) ∧
        IsLipschitzOnSet D_V L_v (fun y ↦
          bestRFModel d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity
            (Real.sqrt (rhoNormSq d_v γ_y (v_of (fun k ↦ ωs_x k ω)).fourierDensity) * Real.sqrt N)
            N (fun k ↦ ωs_y k ω) y -
          trainedRFModel (fun k ↦ ωs_y k ω)
            (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
              (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y) ∧
        ∀ ℓ : Fin M, IsLipschitzOnSet D_U L_tr (fun x ↦
          bestRFModel d_u γ_x (u_train_spec ℓ).fourierDensity
            (Real.sqrt (rhoNormSq d_u γ_x (u_train_spec ℓ).fourierDensity) * Real.sqrt N) N
            (fun k ↦ ωs_x k ω) x -
          trainedRFModel (fun k ↦ ωs_x k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
              (fun i ↦ u_train_spec ℓ (xs i))) x)} ≤ 6 * δ := by
  let C₀ := opRateConst d_u d_v n m M (volume.real D_U) (volume.real D_V) B_u B_v B_tr δ η
    L_G ‖S_v‖ L_u L_v L_tr (⨆ j : Fin m, (L j + L_bar j))
  refine ⟨max 1 C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Ω _ P N K_x K_y K_u γ_x γ_y γ_u hN hKx hKy hKu hγx hγy hγu xs hxs hsep_x ys hys hsep_y
    hcondNx hcondγx hcondNy hcondγy hcondNu hcondγu ωs_x ωs_y ωs_u hind_x hlaw_x hind_y hlaw_y
    h_indep_xy hind_u hlaw_u G hG S_u u_spec hu_B hu_su v_of hv_fHat_meas hv_B hv_eq hv_sv
    u_train_spec htr_B htr_su ur hur_eq hsep_u U_set hU hu_mem hu_real
  have : IsProbabilityMeasure P := hind_x.isProbabilityMeasure
  refine le_trans ?_
    (probReal_norm_sub_rfOperator_rate_gt_le_on_event hDu hDu_meas hDv hDv_meas hn hm hM hN hKx hKy
      hKu hγx hγy hγu hδ0 hδ1 hη0 hη1 hLG hLu hLv hLtr xs hxs hsep_x ys hys hsep_y hcondNx
      hcondγx hcondNy hcondγy hcondNu hcondγu hind_x hlaw_x hind_y hlaw_y h_indep_xy hind_u hlaw_u
      hG S_u S_v u_spec hu_B hu_su v_of hv_fHat_meas hv_B hv_eq hv_sv u_train_spec htr_B htr_su
      ur hur_eq hsep_u hU hu_mem hu_real hL_nn hL_bar_nn)
  refine measureReal_mono fun ω ⟨hlt, h1, h2, h3, h4, h5⟩ ↦ ⟨?_, h1, h2, h3, h4, h5⟩
  have hrate_nonneg : 0 ≤ (Real.sqrt N)⁻¹ + fillInDistance D_U xs +
      fillInDistance D_U xs ^ ((d_u : ℝ) / 2) + fillInDistance D_V ys +
      fillInDistance D_V ys ^ ((d_v : ℝ) / 2) +
      euclidFillInDistance U_set
        (fun ℓ ↦ S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne)) := by
    have := inv_nonneg.mpr (Real.sqrt_nonneg N)
    have := fillInDistance_nonneg D_U xs
    have := fillInDistance_nonneg D_V ys
    have := Real.rpow_nonneg (fillInDistance_nonneg D_U xs) ((d_u : ℝ) / 2)
    have := Real.rpow_nonneg (fillInDistance_nonneg D_V ys) ((d_v : ℝ) / 2)
    have := euclidFillInDistance_nonneg hM hU
      (fun ℓ ↦ S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne))
    linarith
  rw [opRateBound_def]
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) hrate_nonneg).trans_lt hlt

end Theorem43Part2

end Papers.arxiv_2503_00300
