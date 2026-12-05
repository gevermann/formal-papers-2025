module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panayotis P. Papavassilopoulos, Grani A.
   Hanasusanto, Yijie Wang, "A Distributionally Robust Optimization Approach to Quick Response
   Models under Demand Uncertainty", arXiv:2508.00541, https://arxiv.org/abs/2508.00541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.WassersteinDRO.TransportDuality
public import Papers.arxiv_2508_00541.Model

import Mathlib.Basic.Real.Basic

/-!
# Type-2 Wasserstein DRO Second-Order Cone Reformulation

This module formalizes the tractable second-order cone program (SOCP) reformulation of the
data-driven type-2 Wasserstein distributionally robust quick-response model for `arXiv:2508.00541`:

1. Epigraphical and quadratic-interval conic duality equivalence characterizing
   `wassersteinSOCPConstraints` in terms of samplewise infima of quadratically regularized profit
   over `Set.Icc yl yu`, together with weak conic duality (`wassersteinSOCPObj_le_worstCaseProfit`)
   for all radii `0 ≤ ε`.
2. Fixed-policy strong conic duality and finite dual multiplier attainment
   (`isGreatest_wassersteinSOCPObj_fixed_policy`) for strictly positive radii `0 < ε`, as well as
   the all-radius supremum identity (`worstCaseProfit_wassersteinBall2_eq_sSup_socp` for all
   `0 ≤ ε`) and empirical sample-average reduction (`worstCaseProfit_wassersteinBall2_zero_eq`) at
   `ε = 0`.
3. Joint policy-and-dual SOCP equivalence over `intervalPolicySet yl yu`, `demandPolicySet p yl yu`,
   and arbitrary nonempty compact feasible policy sets (`wasserstein_dro_sSup_eq_socp` for all
   `0 ≤ ε`, and `wasserstein_dro_equiv_socp` with joint primal-dual optimal attainment for `0 < ε`).
4. A concrete zero-radius (`ε = 0`) counterexample
   (`wasserstein_socp_zero_radius_no_attainment_counterexample`) demonstrating that finite dual
   multipliers need not attain the supremum when `ε = 0`, together with a non-degenerate positive-
   radius witness (`exists_wasserstein_socp_positive_radius_witness`).

All declarations live in `namespace Papers.arxiv_2508_00541` under standard Lean axioms.

## Main declarations

- **Epigraphical conic characterization and weak duality**:
  `wassersteinSOCPConstraints_iff_forall_le_sInf`, `wassersteinSOCPObj_le_expectedProfit`,
  `wassersteinSOCPObj_le_worstCaseProfit`.
- **Fixed-policy strong conic duality and zero-radius supremum**:
  `isGreatest_wassersteinSOCPObj_fixed_policy`, `worstCaseProfit_wassersteinBall2_zero_eq`,
  `worstCaseProfit_wassersteinBall2_eq_sSup_socp`.
- **Joint policy-and-dual SOCP equivalence**:
  `continuousOn_worstCaseProfit_wassersteinBall2`, `wasserstein_dro_sSup_eq_socp_on_set`,
  `wasserstein_dro_sSup_eq_socp`, `wasserstein_dro_sSup_eq_socp_demandPolicySet`,
  `wasserstein_dro_equiv_socp_on_set`, `wasserstein_dro_equiv_socp`,
  `wasserstein_dro_equiv_socp_demandPolicySet`.
- **Zero-radius sharpness and positive-radius witness**:
  `wasserstein_socp_zero_radius_no_attainment_counterexample`,
  `exists_wasserstein_socp_positive_radius_witness`.

## Source correspondence

In `main.tex` (`arXiv:2508.00541`):
- `\label{sec:DRO}`, `\eqref{eq:Wasserstein}`, `\eqref{eq:SOCP}`,
  `\eqref{eq:robust_constraint_1}`: `wassersteinSOCPConstraints_iff_forall_le_sInf`,
  `wassersteinSOCPObj_le_worstCaseProfit`, `isGreatest_wassersteinSOCPObj_fixed_policy`,
  `worstCaseProfit_wassersteinBall2_eq_sSup_socp`, `wasserstein_dro_sSup_eq_socp`,
  `wasserstein_dro_equiv_socp`.

## Formalization Notes

In `\label{thm:Wasserstein}` (`\eqref{eq:SOCP}`), optimal-value (`sSup`) equivalence between the
empirical type-2 Wasserstein DRO problem and the SOCP holds for all `0 ≤ ε`
(`wasserstein_dro_sSup_eq_socp`), whereas attainment of the dual supremum by finite multipliers
`(lam, γ, θ, η, φ, ψ)` (`IsGreatest`) requires `0 < ε` (`wasserstein_dro_equiv_socp`); at `ε = 0`,
`wasserstein_socp_zero_radius_no_attainment_counterexample` exhibits strictly valid parameters under
which every SOCP-feasible tuple satisfies `wassersteinSOCPObj 0 lam γ < worstCaseProfit`. See
`README.md#formalization-notes` for full details.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2508_00541

/-! ### 1. Epigraphical Conic Characterization and Weak Conic Duality -/

private lemma ae_mem_Icc_of_compl_eq_zero {yl yu : ℝ} {Q : MeasureTheory.Measure ℝ}
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) : ∀ᵐ y ∂Q, y ∈ Set.Icc yl yu := by
  rwa [MeasureTheory.ae_iff]

private lemma integrable_of_continuous_of_compl_Icc_eq_zero {yl yu : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {Q : MeasureTheory.Measure ℝ} [MeasureTheory.IsFiniteMeasure Q]
    (hsupp : Q (Set.Icc yl yu)ᶜ = 0) : MeasureTheory.Integrable f Q := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) hf.continuousOn
  refine MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy using hC y hy

private lemma uniformProbMeasure_compl_Icc_eq_zero {N : ℕ} {yl yu : ℝ} {yHat : Fin N → ℝ}
    (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu) :
    MeasureTheory.uniformProbMeasure yHat (Set.Icc yl yu)ᶜ = 0 := by
  rw [MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : yHat i ∉ (Set.Icc yl yu)ᶜ := fun h ↦ h (hyHat i)
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma uniformProbMeasure_mem_wassersteinBall2 {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu) (ε : ℝ) :
    MeasureTheory.uniformProbMeasure yHat ∈ wassersteinBall2 yl yu yHat ε := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have _ : MeasureTheory.IsProbabilityMeasure (MeasureTheory.uniformProbMeasure yHat) :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure yHat
  rw [wassersteinBall2_def]
  exact ChanceConstrained.self_mem_wassersteinAmbiguityBall 2 (Set.Icc yl yu)
    (MeasureTheory.uniformProbMeasure yHat) ε (uniformProbMeasure_compl_Icc_eq_zero hyHat)

private lemma dist_rpow_two_eq_sub_sq (a z : ℝ) :
    dist a z ^ (2 : ℝ≥0∞).toReal = (z - a) ^ 2 := by
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.dist_eq, sq_abs]; ring

private lemma bddAbove_sub_dist_sq_Icc {f : ℝ → ℝ} (hf : Continuous f) (yl yu yi lam : ℝ) :
    BddAbove ((fun z : ℝ ↦ f z - lam * dist yi z ^ (2 : ℝ≥0∞).toReal) '' Set.Icc yl yu) :=
  (isCompact_Icc.image ((by fun_prop : Continuous (fun z : ℝ ↦ f z - lam * (z - yi) ^ 2)).congr
    fun z ↦ by rw [dist_rpow_two_eq_sub_sq])).bddAbove

private lemma wassersteinPowerDualObj_two_eq {N : ℕ} (yl yu : ℝ) (yHat : Fin N → ℝ)
    (ε : ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    Optimization.wassersteinPowerDualObj 2 (Set.Icc yl yu) yHat
        (fun _ : Fin N ↦ (Fintype.card (Fin N) : ℝ)⁻¹) ε f lam =
      ε ^ 2 * lam + (N : ℝ)⁻¹ *
        ∑ i : Fin N, sSup ((fun z : ℝ ↦ f z - lam * (z - yHat i) ^ 2) '' Set.Icc yl yu) := by
  rw [Optimization.wassersteinPowerDualObj_apply, ENNReal.toReal_ofNat, Real.rpow_two,
    Fintype.card_fin, ← Finset.mul_sum]
  have hsum : (∑ i : Fin N,
      sSup ((fun z : ℝ ↦ f z - lam * dist (yHat i) z ^ (2 : ℝ)) '' Set.Icc yl yu)) =
      ∑ i : Fin N, sSup ((fun z : ℝ ↦ f z - lam * (z - yHat i) ^ 2) '' Set.Icc yl yu) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ext v; refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    dsimp only; rw [Real.rpow_two, Real.dist_eq, sq_abs]; ring_nf
  rw [hsum]; ring

private lemma sSup_neg_sub_quad_eq_neg_sInf {yl yu : ℝ} (f : ℝ → ℝ) (lam yi : ℝ) :
    sSup ((fun z : ℝ ↦ -f z - lam * (z - yi) ^ 2) '' Set.Icc yl yu) =
      -sInf ((fun z : ℝ ↦ f z + lam * (z - yi) ^ 2) '' Set.Icc yl yu) := by
  have himg : (fun z : ℝ ↦ -f z - lam * (z - yi) ^ 2) '' Set.Icc yl yu =
      Neg.neg '' ((fun z : ℝ ↦ f z + lam * (z - yi) ^ 2) '' Set.Icc yl yu) := by
    ext v; simp only [Set.mem_image]
    exact ⟨fun ⟨z, hz, hv⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, by linarith⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hv⟩ ↦ ⟨z, hz, by linarith⟩⟩
  rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]

private lemma le_sInf_profitFun_add_quad_iff {yl yu p c_m c δ x q yi γi lam : ℝ}
    (hy : yl ≤ yu) (hyi : yi ∈ Set.Icc yl yu) (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p)
    (hqx : q ≤ x) (hlam : 0 ≤ lam) :
    γi ≤ sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yi) ^ 2) '' Set.Icc yl yu) ↔
      γi ≤ profitPiece3 p c_m c δ x q ∧
      (∃ θi ≥ 0, ∃ ηi ≥ 0,
        socPoint2 (lam * yi ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi + lam)
          (p * (1 - p) - θi + ηi - 2 * lam * yi)
          (lam * yi ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        0 ≤ lam * yi ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi) ∧
      (∃ φi ≥ 0, ∃ ψi ≥ 0,
        socPoint2 (lam * yi ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi + lam)
          ((p - (c + δ)) * (1 - p) - φi + ψi - 2 * lam * yi)
          (lam * yi ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi - lam) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        0 ≤ lam * yi ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi) := by
  let h₀ : ℝ → ℝ := fun z ↦ profitFun p c_m c δ x q z + lam * (z - yi) ^ 2
  let h₁ : ℝ → ℝ := fun z ↦ (p * (1 - p)) * z + (-c_m * x - c * q) + lam * (z - yi) ^ 2
  let h₂ : ℝ → ℝ := fun z ↦
    ((p - (c + δ)) * (1 - p)) * z + (-c_m * x + δ * q) + lam * (z - yi) ^ 2
  have hsoc₁ := le_csInf_quad_Icc_iff_soc (yl := yl) (yu := yu) (slope := p * (1 - p))
    (constPart := -c_m * x - c * q) (yi := yi) (γi := γi) (lam := lam) hy hlam
  have hsoc₂ := le_csInf_quad_Icc_iff_soc (yl := yl) (yu := yu)
    (slope := (p - (c + δ)) * (1 - p)) (constPart := -c_m * x + δ * q)
    (yi := yi) (γi := γi) (lam := lam) hy hlam
  simp only [show ∀ θi ηi : ℝ, lam * yi ^ 2 + (-c_m * x - c * q) + θi * yl - ηi * yu - γi =
    lam * yi ^ 2 - c_m * x - c * q + θi * yl - ηi * yu - γi from fun _ _ ↦ by ring] at hsoc₁
  simp only [show ∀ φi ψi : ℝ, lam * yi ^ 2 + (-c_m * x + δ * q) + φi * yl - ψi * yu - γi =
    lam * yi ^ 2 - c_m * x + δ * q + φi * yl - ψi * yu - γi from fun _ _ ↦ by ring] at hsoc₂
  rw [← hsoc₁, ← hsoc₂,
    le_csInf_iff (isCompact_Icc.image (by fun_prop : Continuous h₀)).bddBelow
      ((Set.nonempty_Icc.mpr hy).image h₀),
    le_csInf_iff (isCompact_Icc.image (by fun_prop : Continuous h₁)).bddBelow
      ((Set.nonempty_Icc.mpr hy).image h₁),
    le_csInf_iff (isCompact_Icc.image (by fun_prop : Continuous h₂)).bddBelow
      ((Set.nonempty_Icc.mpr hy).image h₂)]
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · have h_at := hall _ ⟨yi, hyi, rfl⟩
      dsimp only [h₀] at h_at
      rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply] at h_at
      have hle := (min_le_right (profitPiece1 p c_m c x q yi)
        (min (profitPiece2 p c_m c δ x q yi) (profitPiece3 p c_m c δ x q))).trans
        (min_le_right _ _)
      linarith
    · rintro _ ⟨z, hz, rfl⟩
      have h_at := hall _ ⟨z, hz, rfl⟩
      dsimp only [h₀, h₁] at h_at ⊢
      rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply] at h_at
      have hle : γi ≤ profitPiece1 p c_m c x q z + lam * (z - yi) ^ 2 := by
        linarith [min_le_left (profitPiece1 p c_m c x q z)
          (min (profitPiece2 p c_m c δ x q z) (profitPiece3 p c_m c δ x q))]
      rw [profitPiece1_apply, realizedDemand_apply] at hle
      linarith [show p * ((1 - p) * z) = p * (1 - p) * z by ring]
    · rintro _ ⟨z, hz, rfl⟩
      have h_at := hall _ ⟨z, hz, rfl⟩
      dsimp only [h₀, h₂] at h_at ⊢
      rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply] at h_at
      have hle : γi ≤ profitPiece2 p c_m c δ x q z + lam * (z - yi) ^ 2 := by
        linarith [(min_le_right (profitPiece1 p c_m c x q z)
          (min (profitPiece2 p c_m c δ x q z) (profitPiece3 p c_m c δ x q))).trans
          (min_le_left _ _)]
      rw [profitPiece2_apply, realizedDemand_apply] at hle
      linarith [show (p - (c + δ)) * ((1 - p) * z) = (p - (c + δ)) * (1 - p) * z by ring]
  · rintro ⟨h₃, hall₁, hall₂⟩ _ ⟨z, hz, rfl⟩
    have h₁_at := hall₁ _ ⟨z, hz, rfl⟩
    have h₂_at := hall₂ _ ⟨z, hz, rfl⟩
    dsimp only [h₀, h₁, h₂] at h₁_at h₂_at ⊢
    rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitMin3_apply]
    have hquad_nn : 0 ≤ lam * (z - yi) ^ 2 := mul_nonneg hlam (sq_nonneg _)
    have hp₁ : γi - lam * (z - yi) ^ 2 ≤ profitPiece1 p c_m c x q z := by
      rw [profitPiece1_apply, realizedDemand_apply]
      linarith [show p * ((1 - p) * z) = p * (1 - p) * z by ring]
    have hp₂ : γi - lam * (z - yi) ^ 2 ≤ profitPiece2 p c_m c δ x q z := by
      rw [profitPiece2_apply, realizedDemand_apply]
      linarith [show (p - (c + δ)) * ((1 - p) * z) = (p - (c + δ)) * (1 - p) * z by ring]
    linarith [le_min hp₁ (le_min hp₂ (by linarith : γi - lam * (z - yi) ^ 2 ≤
      profitPiece3 p c_m c δ x q))]

/-- Conic epigraphical characterization of `wassersteinSOCPConstraints`: when `yl ≤ yu`,
`yHat i ∈ Set.Icc yl yu`, `0 ≤ c + δ`, `c + δ ≤ p`, and `q ≤ x`, auxiliary conic multipliers
`θ, η, φ, ψ` exist satisfying `wassersteinSOCPConstraints` if and only if `0 ≤ lam` and each `γ i`
bounds the quadratically regularized profit `z ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2`
from below on `Set.Icc yl yu`. -/
theorem wassersteinSOCPConstraints_iff_forall_le_sInf {N : ℕ}
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ x q lam : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hqx : q ≤ x)
    {γ : Fin N → ℝ} :
    (∃ θ η φ ψ : Fin N → ℝ,
        wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ) ↔
      0 ≤ lam ∧ ∀ i : Fin N,
        γ i ≤ sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) ''
          Set.Icc yl yu) := by
  constructor
  · rintro ⟨θ, η, φ, ψ, hcons⟩
    rw [wassersteinSOCPConstraints_iff] at hcons
    obtain ⟨hlam, hθ, hη, hφ, hψ, hsoc₁, hnn₁, hsoc₂, hnn₂, hγ₃⟩ := hcons
    refine ⟨hlam, fun i ↦ (le_sInf_profitFun_add_quad_iff hy (hyHat i) hcδ hp_c hqx hlam).mpr ?_⟩
    exact ⟨hγ₃ i, ⟨θ i, hθ i, η i, hη i, hsoc₁ i, hnn₁ i⟩,
      ⟨φ i, hφ i, ψ i, hψ i, hsoc₂ i, hnn₂ i⟩⟩
  · rintro ⟨hlam, hγ⟩
    have hall := fun i ↦
      (le_sInf_profitFun_add_quad_iff hy (hyHat i) hcδ hp_c hqx hlam).mp (hγ i)
    choose θ hθ_ex using fun i ↦ (hall i).2.1
    choose η hη_spec using fun i ↦ (hθ_ex i).2
    choose φ hφ_ex using fun i ↦ (hall i).2.2
    choose ψ hψ_spec using fun i ↦ (hφ_ex i).2
    refine ⟨θ, η, φ, ψ, ?_⟩
    rw [wassersteinSOCPConstraints_iff]
    exact ⟨hlam, fun i ↦ (hθ_ex i).1, fun i ↦ (hη_spec i).1, fun i ↦ (hφ_ex i).1,
      fun i ↦ (hψ_spec i).1, fun i ↦ (hη_spec i).2.1, fun i ↦ (hη_spec i).2.2,
      fun i ↦ (hψ_spec i).2.1, fun i ↦ (hψ_spec i).2.2, fun i ↦ (hall i).1⟩

/-- Pointwise weak conic duality across `wassersteinBall2 yl yu yHat ε` for all `0 ≤ ε`: every
SOCP-feasible tuple `(lam, γ, θ, η, φ, ψ)` yields a lower bound `wassersteinSOCPObj ε lam γ` on
`expectedProfit p c_m c δ x q Q` for every distribution `Q ∈ wassersteinBall2 yl yu yHat ε`. -/
theorem wassersteinSOCPObj_le_expectedProfit {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε x q lam : ℝ} {γ θ η φ ψ : Fin N → ℝ}
    (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε) (hqx : q ≤ x)
    (hcons : wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ)
    {Q : MeasureTheory.Measure ℝ} (hQ : Q ∈ wassersteinBall2 yl yu yHat ε) :
    wassersteinSOCPObj ε lam γ ≤ expectedProfit p c_m c δ x q Q := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  obtain ⟨hlam, hγ⟩ :=
    (wassersteinSOCPConstraints_iff_forall_le_sInf hy hyHat hcδ hp_c hqx).mp ⟨θ, η, φ, ψ, hcons⟩
  let w : Fin N → ℝ := fun _ ↦ (Fintype.card (Fin N) : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
  let c₂ : ℝ × ℝ → ℝ := fun z ↦ (z.2 - z.1) ^ 2
  have hc₂_meas : Measurable c₂ := by dsimp only [c₂]; fun_prop
  have hc₂_nn : ∀ a b : ℝ, 0 ≤ c₂ (a, b) := fun a b ↦ sq_nonneg (b - a)
  have hQ_prob : MeasureTheory.IsProbabilityMeasure Q := (mem_wassersteinBall2_iff.mp hQ).1
  have hQ_supp : Q (Set.Icc yl yu)ᶜ = 0 := (mem_wassersteinBall2_iff.mp hQ).2.1
  have hQ_trans : Q ∈ Optimization.transportAmbiguityBall (fun z ↦ ENNReal.ofReal (c₂ z))
      (Set.Icc yl yu) (MeasureTheory.finiteProbMeasure yHat w) (ε ^ 2) := by
    have hcost : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (c₂ z)) =
        fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
      funext z
      have hsq : c₂ z = dist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := (dist_rpow_two_eq_sub_sq z.1 z.2).symm
      rw [hsq, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), edist_dist]
    have hrad : (ε ^ 2) ^ (2 : ℝ≥0∞).toReal⁻¹ = ε := by
      rw [ENNReal.toReal_ofNat, ← Real.rpow_natCast ε 2, Nat.cast_ofNat,
        ← Real.rpow_mul hε, mul_inv_cancel₀ two_ne_zero, Real.rpow_one]
    rw [hcost, Optimization.transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
      two_ne_zero ENNReal.ofNat_ne_top _ _ (sq_nonneg ε), hrad,
      ← MeasureTheory.uniformProbMeasure_def, ← wassersteinBall2_def]
    exact hQ
  let fneg : ℝ → ℝ := fun z ↦ -profitFun p c_m c δ x q z
  have hfneg_cont : Continuous fneg := (continuous_profitFun p c_m c δ x q).neg
  have hfneg_int : MeasureTheory.Integrable fneg Q :=
    integrable_of_continuous_of_compl_Icc_eq_zero hfneg_cont hQ_supp
  have hbdd : ∀ i : Fin N, w i ≠ 0 →
      BddAbove ((fun z : ℝ ↦ fneg z - lam * c₂ (yHat i, z)) '' Set.Icc yl yu) :=
    fun i _ ↦ (isCompact_Icc.image (by dsimp only [fneg, c₂]; fun_prop)).bddAbove
  have hweak := Optimization.integral_le_generalTransportDualObj hc₂_meas hc₂_nn hw
    (sq_nonneg ε) hQ_trans hfneg_int hlam hbdd
  rw [Optimization.generalTransportDualObj_apply] at hweak
  have hint_neg : ∫ z, fneg z ∂Q = -expectedProfit p c_m c δ x q Q := by
    rw [expectedProfit_apply]; dsimp only [fneg]; exact MeasureTheory.integral_neg _
  have hsum_le : ∑ i : Fin N, w i *
        sSup ((fun z : ℝ ↦ fneg z - lam * c₂ (yHat i, z)) '' Set.Icc yl yu) ≤
      -(N : ℝ)⁻¹ * ∑ i : Fin N, γ i := by
    dsimp only [w, fneg, c₂]
    simp only [Fintype.card_fin, sSup_neg_sub_quad_eq_neg_sInf, ← Finset.mul_sum,
      Finset.sum_neg_distrib]
    have hγ_sum : ∑ i : Fin N, γ i ≤ ∑ i : Fin N,
        sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) '' Set.Icc yl yu) :=
      Finset.sum_le_sum fun i _ ↦ hγ i
    linarith [mul_le_mul_of_nonneg_left hγ_sum (inv_nonneg.mpr (Nat.cast_nonneg N))]
  rw [hint_neg] at hweak
  rw [wassersteinSOCPObj_apply]
  linarith

/-- Weak conic duality for all radii `0 ≤ ε`: for `0 < N`, `yl ≤ yu`, `yHat i ∈ Set.Icc yl yu`,
`0 ≤ c + δ`, `c + δ ≤ p`, `0 ≤ ε`, and `q ≤ x`, any SOCP-feasible tuple `(lam, γ, θ, η, φ, ψ)`
bounds `worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q` from below. -/
theorem wassersteinSOCPObj_le_worstCaseProfit {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε x q lam : ℝ} {γ θ η φ ψ : Fin N → ℝ}
    (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε) (hqx : q ≤ x)
    (hcons : wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ) :
    wassersteinSOCPObj ε lam γ ≤
      worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q := by
  rw [worstCaseProfit_apply]
  refine le_csInf (Set.Nonempty.image _ ⟨_, uniformProbMeasure_mem_wassersteinBall2 hN hyHat ε⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact wassersteinSOCPObj_le_expectedProfit hN hy hyHat hcδ hp_c hε hqx hcons hQ

/-! ### 2. Fixed-Policy Strong Conic Duality and All-Radius Supremum Identity -/

/-- Fixed-policy strong conic duality and dual attainment for strictly positive radius `0 < ε`:
when `0 < N`, `yl ≤ yu`, `yHat i ∈ Set.Icc yl yu`, `0 ≤ c + δ`, `c + δ ≤ p`, `0 < ε`, and `q ≤ x`,
the worst-case expected profit over `wassersteinBall2 yl yu yHat ε` is the greatest value attained
by `wassersteinSOCPObj ε lam γ` over `wassersteinSOCPConstraints`. -/
theorem isGreatest_wassersteinSOCPObj_fixed_policy {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε x q : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 < ε) (hqx : q ≤ x) :
    IsGreatest {v : ℝ | ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ}
      (worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q) := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine ⟨?_, ?_⟩
  · let fneg : ℝ → ℝ := fun z ↦ -profitFun p c_m c δ x q z
    have hfneg_cont : Continuous fneg := (continuous_profitFun p c_m c δ x q).neg
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc yl yu) hfneg_cont.continuousOn
    obtain ⟨lam₀, hlam₀, _, _, hdual_eq⟩ :=
      Optimization.exists_isLeast_wassersteinPowerDualObj_of_pos_of_boundedOn
        (p := 2) two_ne_zero ENNReal.ofNat_ne_top hyHat
        (MeasureTheory.isWeightVec_uniform (ι := Fin N)) hε hfneg_cont.measurable
        (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM z hz)
    rw [← MeasureTheory.uniformProbMeasure_def, ← wassersteinBall2_def] at hdual_eq
    have hsup_neg : sSup ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ z, fneg z ∂Q) ''
          wassersteinBall2 yl yu yHat ε) =
        -worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q := by
      rw [worstCaseProfit_apply, expectedProfit_def]
      have himg : (fun Q : MeasureTheory.Measure ℝ ↦ ∫ z, fneg z ∂Q) ''
            wassersteinBall2 yl yu yHat ε =
          Neg.neg '' ((fun Q : MeasureTheory.Measure ℝ ↦ ∫ z, profitFun p c_m c δ x q z ∂Q) ''
            wassersteinBall2 yl yu yHat ε) := by
        ext v; simp [fneg, MeasureTheory.integral_neg, neg_eq_iff_eq_neg]
      rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]
    let γ₀ : Fin N → ℝ := fun i ↦
      sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam₀ * (z - yHat i) ^ 2) '' Set.Icc yl yu)
    obtain ⟨θ₀, η₀, φ₀, ψ₀, hcons₀⟩ :=
      (wassersteinSOCPConstraints_iff_forall_le_sInf hy hyHat hcδ hp_c hqx).mpr
        ⟨hlam₀, fun _ ↦ le_rfl⟩
    refine ⟨lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hcons₀, ?_⟩
    rw [hsup_neg, wassersteinPowerDualObj_two_eq] at hdual_eq
    have hsum : (∑ i : Fin N,
        sSup ((fun z : ℝ ↦ fneg z - lam₀ * (z - yHat i) ^ 2) '' Set.Icc yl yu)) =
        -∑ i : Fin N, γ₀ i := by
      simp only [fneg, sSup_neg_sub_quad_eq_neg_sInf, γ₀, Finset.sum_neg_distrib]
    rw [hsum] at hdual_eq
    rw [wassersteinSOCPObj_apply]
    linarith
  · rintro _ ⟨lam, γ, θ, η, φ, ψ, hcons, rfl⟩
    exact wassersteinSOCPObj_le_worstCaseProfit hN hy hyHat hcδ hp_c hε.le hqx hcons

private lemma exists_socp_zero_radius_approx {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ x q δ₀ : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hqx : q ≤ x) (hδ₀ : 0 < δ₀) :
    ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
      wassersteinSOCPObj 0 lam γ =
        (N : ℝ)⁻¹ * (∑ i : Fin N, profitFun p c_m c δ x q (yHat i)) - δ₀ := by
  let L : ℝ := |p * (1 - p)| + |(p - (c + δ)) * (1 - p)|
  let lam : ℝ := L ^ 2 / (4 * δ₀) + 1
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hdisc_L : L ^ 2 ≤ 4 * lam * δ₀ := by
    have h1 : 4 * (L ^ 2 / (4 * δ₀)) * δ₀ = L ^ 2 := by field_simp [hδ₀.ne']
    dsimp only [lam]; linarith
  let γ : Fin N → ℝ := fun i ↦ profitFun p c_m c δ x q (yHat i) - δ₀
  have hγ_le : ∀ i : Fin N,
      γ i ≤ sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + lam * (z - yHat i) ^ 2) ''
        Set.Icc yl yu) := by
    intro i
    refine le_csInf ((Set.nonempty_Icc.mpr hy).image _) ?_
    rintro _ ⟨z, _, rfl⟩
    dsimp only [γ]
    rw [profitFun_eq_profitMin3 hqx hcδ hp_c, profitFun_eq_profitMin3 hqx hcδ hp_c,
      profitMin3_apply, profitMin3_apply]
    have hm₁ := min_le_left (profitPiece1 p c_m c x q (yHat i))
      (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q))
    have hm₂ := (min_le_right (profitPiece1 p c_m c x q (yHat i))
      (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q))).trans
      (min_le_left _ _)
    have hm₃ := (min_le_right (profitPiece1 p c_m c x q (yHat i))
      (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q))).trans
      (min_le_right _ _)
    have hb₁ : profitPiece1 p c_m c x q (yHat i) - δ₀ - lam * (z - yHat i) ^ 2 ≤
        profitPiece1 p c_m c x q z := by
      have ha₁ : |p * (1 - p)| ≤ L := by
        dsimp only [L]; linarith [abs_nonneg ((p - (c + δ)) * (1 - p))]
      have ha₁_sq : (p * (1 - p)) ^ 2 ≤ 4 * lam * δ₀ :=
        ((sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ L)] using ha₁)).trans hdisc_L)
      have hquad : 0 ≤ 4 * lam *
          (p * (1 - p) * (z - yHat i) + lam * (z - yHat i) ^ 2 + δ₀) := by
        nlinarith [sq_nonneg (2 * lam * (z - yHat i) + p * (1 - p))]
      have hpos : 0 ≤ p * (1 - p) * (z - yHat i) + lam * (z - yHat i) ^ 2 + δ₀ := by nlinarith
      rw [profitPiece1_apply, profitPiece1_apply, realizedDemand_apply, realizedDemand_apply]
      linarith
    have hb₂ : profitPiece2 p c_m c δ x q (yHat i) - δ₀ - lam * (z - yHat i) ^ 2 ≤
        profitPiece2 p c_m c δ x q z := by
      have ha₂ : |(p - (c + δ)) * (1 - p)| ≤ L := by
        dsimp only [L]; linarith [abs_nonneg (p * (1 - p))]
      have ha₂_sq : ((p - (c + δ)) * (1 - p)) ^ 2 ≤ 4 * lam * δ₀ :=
        ((sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : 0 ≤ L)] using ha₂)).trans hdisc_L)
      have hquad : 0 ≤ 4 * lam *
          ((p - (c + δ)) * (1 - p) * (z - yHat i) + lam * (z - yHat i) ^ 2 + δ₀) := by
        nlinarith [sq_nonneg (2 * lam * (z - yHat i) + (p - (c + δ)) * (1 - p))]
      have hpos : 0 ≤ (p - (c + δ)) * (1 - p) * (z - yHat i) + lam * (z - yHat i) ^ 2 + δ₀ := by
        nlinarith
      rw [profitPiece2_apply, profitPiece2_apply, realizedDemand_apply, realizedDemand_apply]
      linarith
    have hb₃ : profitPiece3 p c_m c δ x q - δ₀ - lam * (z - yHat i) ^ 2 ≤
        profitPiece3 p c_m c δ x q := by
      nlinarith [sq_nonneg (z - yHat i)]
    have hc₁ : min (profitPiece1 p c_m c x q (yHat i))
          (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q)) - δ₀ -
            lam * (z - yHat i) ^ 2 ≤ profitPiece1 p c_m c x q z := by linarith
    have hc₂ : min (profitPiece1 p c_m c x q (yHat i))
          (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q)) - δ₀ -
            lam * (z - yHat i) ^ 2 ≤ profitPiece2 p c_m c δ x q z := by linarith
    have hc₃ : min (profitPiece1 p c_m c x q (yHat i))
          (min (profitPiece2 p c_m c δ x q (yHat i)) (profitPiece3 p c_m c δ x q)) - δ₀ -
            lam * (z - yHat i) ^ 2 ≤ profitPiece3 p c_m c δ x q := by linarith
    linarith [le_min hc₁ (le_min hc₂ hc₃)]
  obtain ⟨θ, η, φ, ψ, hcons⟩ :=
    (wassersteinSOCPConstraints_iff_forall_le_sInf hy hyHat hcδ hp_c hqx).mpr ⟨hlam_pos.le, hγ_le⟩
  refine ⟨lam, γ, θ, η, φ, ψ, hcons, ?_⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [wassersteinSOCPObj_apply]
  simp only [γ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN_ne]
  ring

private lemma bddBelow_expectedProfit_of_supported {yl yu : ℝ} (p c_m c δ x q : ℝ)
    {P : Set (MeasureTheory.Measure ℝ)}
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    BddBelow ((fun Q : MeasureTheory.Measure ℝ ↦ expectedProfit p c_m c δ x q Q) '' P) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc yl yu) (continuous_profitFun p c_m c δ x q).continuousOn
  refine ⟨-M, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨hprob, hsupp⟩ := hP Q hQ
  dsimp only
  rw [expectedProfit_apply, ← show ∫ _ : ℝ, (-M) ∂Q = -M by simp]
  refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
    (integrable_of_continuous_of_compl_Icc_eq_zero (continuous_profitFun p c_m c δ x q) hsupp) ?_
  filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
  exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hM y hy)).1

/-- At radius `ε = 0`, `worstCaseProfit` over `wassersteinBall2 yl yu yHat 0` reduces to the
empirical sample-average profit `(N : ℝ)⁻¹ * ∑ i, profitFun p c_m c δ x q (yHat i)` whenever
`0 < N`, `yl ≤ yu`, `yHat i ∈ Set.Icc yl yu`, `0 ≤ c + δ`, `c + δ ≤ p`, and `q ≤ x`. -/
theorem worstCaseProfit_wassersteinBall2_zero_eq {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ x q : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hqx : q ≤ x) :
    worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat 0) x q =
      (N : ℝ)⁻¹ * ∑ i : Fin N, profitFun p c_m c δ x q (yHat i) := by
  have hle : worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat 0) x q ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, profitFun p c_m c δ x q (yHat i) := by
    have hmem := uniformProbMeasure_mem_wassersteinBall2 hN hyHat 0
    have hbdd := bddBelow_expectedProfit_of_supported (yl := yl) (yu := yu)
      (P := wassersteinBall2 yl yu yHat 0) p c_m c δ x q
      fun Q hQ ↦ ⟨(mem_wassersteinBall2_iff.mp hQ).1, (mem_wassersteinBall2_iff.mp hQ).2.1⟩
    calc worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat 0) x q
        ≤ expectedProfit p c_m c δ x q (MeasureTheory.uniformProbMeasure yHat) := by
          rw [worstCaseProfit_apply]; exact csInf_le hbdd ⟨_, hmem, rfl⟩
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, profitFun p c_m c δ x q (yHat i) := by
          rw [expectedProfit_apply, MeasureTheory.integral_uniformProbMeasure, Fintype.card_fin,
            smul_eq_mul]
  refine le_antisymm hle (le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_)
  obtain ⟨lam, γ, θ, η, φ, ψ, hcons, hobj⟩ :=
    exists_socp_zero_radius_approx hN hy hyHat hcδ hp_c hqx hδ₀
  have hweak := wassersteinSOCPObj_le_worstCaseProfit hN hy hyHat hcδ hp_c le_rfl hqx hcons
  linarith

/-- All-radius fixed-policy supremum identity (`0 ≤ ε`): for `0 < N`, `yl ≤ yu`,
`yHat i ∈ Set.Icc yl yu`, `0 ≤ c + δ`, `c + δ ≤ p`, `0 ≤ ε`, and `q ≤ x`, `worstCaseProfit` over
`wassersteinBall2 yl yu yHat ε` equals the supremum of `wassersteinSOCPObj ε lam γ` over
`wassersteinSOCPConstraints`. -/
theorem worstCaseProfit_wassersteinBall2_eq_sSup_socp {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε x q : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε) (hqx : q ≤ x) :
    worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) x q =
      sSup {v : ℝ | ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ} := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · let S₀ := {v : ℝ | ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ ∧
      v = wassersteinSOCPObj 0 lam γ}
    obtain ⟨lam₁, γ₁, θ₁, η₁, φ₁, ψ₁, hcons₁, _⟩ :=
      exists_socp_zero_radius_approx hN hy hyHat hcδ hp_c hqx zero_lt_one
    have hne : S₀.Nonempty := ⟨_, lam₁, γ₁, θ₁, η₁, φ₁, ψ₁, hcons₁, rfl⟩
    have hub : ∀ v ∈ S₀, v ≤ worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat 0) x q := by
      rintro _ ⟨lam, γ, θ, η, φ, ψ, hcons, rfl⟩
      exact wassersteinSOCPObj_le_worstCaseProfit hN hy hyHat hcδ hp_c le_rfl hqx hcons
    have hbdd : BddAbove S₀ := ⟨_, hub⟩
    refine le_antisymm ?_ (csSup_le hne hub)
    rw [worstCaseProfit_wassersteinBall2_zero_eq hN hy hyHat hcδ hp_c hqx]
    refine le_of_forall_pos_le_add fun δ₀ hδ₀ ↦ ?_
    obtain ⟨lam, γ, θ, η, φ, ψ, hcons, hobj⟩ :=
      exists_socp_zero_radius_approx hN hy hyHat hcδ hp_c hqx hδ₀
    have hle_sup : wassersteinSOCPObj 0 lam γ ≤ sSup S₀ :=
      le_csSup hbdd ⟨lam, γ, θ, η, φ, ψ, hcons, rfl⟩
    linarith
  · exact (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε_pos hqx).csSup_eq.symm

/-! ### 3. Joint Policy-and-Dual Second-Order Cone Equivalence -/

private lemma profitMin3_le_add (p c_m c δ x₁ q₁ x₂ q₂ y : ℝ) :
    profitMin3 p c_m c δ x₁ q₁ y ≤ profitMin3 p c_m c δ x₂ q₂ y +
      ((|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂|) := by
  let B : ℝ := (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂|
  have hm₁ := min_le_left (profitPiece1 p c_m c x₁ q₁ y)
    (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁))
  have hm₂ := (min_le_right (profitPiece1 p c_m c x₁ q₁ y)
    (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁))).trans (min_le_left _ _)
  have hm₃ := (min_le_right (profitPiece1 p c_m c x₁ q₁ y)
    (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁))).trans (min_le_right _ _)
  have hd₁ : profitPiece1 p c_m c x₁ q₁ y - profitPiece1 p c_m c x₂ q₂ y ≤ B := by
    have heq : profitPiece1 p c_m c x₁ q₁ y - profitPiece1 p c_m c x₂ q₂ y =
        -c_m * (x₁ - x₂) + -(c * (q₁ - q₂)) := by
      rw [profitPiece1_apply, profitPiece1_apply]; ring
    calc profitPiece1 p c_m c x₁ q₁ y - profitPiece1 p c_m c x₂ q₂ y
        ≤ |-c_m * (x₁ - x₂) + -(c * (q₁ - q₂))| := heq ▸ le_abs_self _
      _ ≤ |-c_m * (x₁ - x₂)| + |-(c * (q₁ - q₂))| := abs_add_le _ _
      _ = |c_m| * |x₁ - x₂| + |c| * |q₁ - q₂| := by simp [abs_mul]
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg (p - (c + δ) - c_m),
          abs_nonneg (x₁ - x₂), abs_nonneg δ, abs_nonneg (q₁ - q₂)]
  have hd₂ : profitPiece2 p c_m c δ x₁ q₁ y - profitPiece2 p c_m c δ x₂ q₂ y ≤ B := by
    have heq : profitPiece2 p c_m c δ x₁ q₁ y - profitPiece2 p c_m c δ x₂ q₂ y =
        -c_m * (x₁ - x₂) + δ * (q₁ - q₂) := by
      rw [profitPiece2_apply, profitPiece2_apply]; ring
    calc profitPiece2 p c_m c δ x₁ q₁ y - profitPiece2 p c_m c δ x₂ q₂ y
        ≤ |-c_m * (x₁ - x₂) + δ * (q₁ - q₂)| := heq ▸ le_abs_self _
      _ ≤ |-c_m * (x₁ - x₂)| + |δ * (q₁ - q₂)| := abs_add_le _ _
      _ = |c_m| * |x₁ - x₂| + |δ| * |q₁ - q₂| := by simp [abs_mul]
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg (p - (c + δ) - c_m),
          abs_nonneg (x₁ - x₂), abs_nonneg c, abs_nonneg (q₁ - q₂)]
  have hd₃ : profitPiece3 p c_m c δ x₁ q₁ - profitPiece3 p c_m c δ x₂ q₂ ≤ B := by
    have heq : profitPiece3 p c_m c δ x₁ q₁ - profitPiece3 p c_m c δ x₂ q₂ =
        (p - (c + δ) - c_m) * (x₁ - x₂) + δ * (q₁ - q₂) := by
      rw [profitPiece3_apply, profitPiece3_apply]; ring
    calc profitPiece3 p c_m c δ x₁ q₁ - profitPiece3 p c_m c δ x₂ q₂
        ≤ |(p - (c + δ) - c_m) * (x₁ - x₂) + δ * (q₁ - q₂)| := heq ▸ le_abs_self _
      _ ≤ |(p - (c + δ) - c_m) * (x₁ - x₂)| + |δ * (q₁ - q₂)| := abs_add_le _ _
      _ = |p - (c + δ) - c_m| * |x₁ - x₂| + |δ| * |q₁ - q₂| := by simp [abs_mul]
      _ ≤ B := by dsimp only [B]; nlinarith [abs_nonneg c_m,
          abs_nonneg (x₁ - x₂), abs_nonneg c, abs_nonneg (q₁ - q₂)]
  rw [profitMin3_apply, profitMin3_apply]
  have hb₁ : min (profitPiece1 p c_m c x₁ q₁ y)
      (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁)) - B ≤
    profitPiece1 p c_m c x₂ q₂ y := by linarith
  have hb₂ : min (profitPiece1 p c_m c x₁ q₁ y)
      (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁)) - B ≤
    profitPiece2 p c_m c δ x₂ q₂ y := by linarith
  have hb₃ : min (profitPiece1 p c_m c x₁ q₁ y)
      (min (profitPiece2 p c_m c δ x₁ q₁ y) (profitPiece3 p c_m c δ x₁ q₁)) - B ≤
    profitPiece3 p c_m c δ x₂ q₂ := by linarith
  dsimp only [B] at hb₁ hb₂ hb₃
  linarith [le_min hb₁ (le_min hb₂ hb₃)]

private lemma worstCaseProfit_sub_le {yl yu p c_m c δ x₁ q₁ x₂ q₂ : ℝ}
    (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (h₁ : q₁ ≤ x₁) (h₂ : q₂ ≤ x₂)
    {P : Set (MeasureTheory.Measure ℝ)} (hPne : P.Nonempty)
    (hP : ∀ Q ∈ P, MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0) :
    worstCaseProfit p c_m c δ P x₁ q₁ - worstCaseProfit p c_m c δ P x₂ q₂ ≤
      (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂| := by
  let B : ℝ := (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₂| + (|c| + |δ|) * |q₁ - q₂|
  suffices h : worstCaseProfit p c_m c δ P x₁ q₁ - B ≤ worstCaseProfit p c_m c δ P x₂ q₂ by
    dsimp only [B] at h; linarith
  have hbdd₁ := bddBelow_expectedProfit_of_supported (yl := yl) (yu := yu) p c_m c δ x₁ q₁ hP
  rw [worstCaseProfit_apply p c_m c δ P x₂ q₂]
  refine le_csInf (hPne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨hprob, hsupp⟩ := hP Q hQ
  dsimp only
  have hQ₁ : worstCaseProfit p c_m c δ P x₁ q₁ ≤ expectedProfit p c_m c δ x₁ q₁ Q := by
    rw [worstCaseProfit_apply]; exact csInf_le hbdd₁ ⟨Q, hQ, rfl⟩
  have hint₁ := integrable_of_continuous_of_compl_Icc_eq_zero
    (continuous_profitFun p c_m c δ x₁ q₁) hsupp
  have hint₂ := integrable_of_continuous_of_compl_Icc_eq_zero
    (continuous_profitFun p c_m c δ x₂ q₂) hsupp
  have hdiff : expectedProfit p c_m c δ x₁ q₁ Q - B ≤ expectedProfit p c_m c δ x₂ q₂ Q := by
    rw [expectedProfit_apply, expectedProfit_apply, ← show ∫ _ : ℝ, B ∂Q = B by simp,
      ← MeasureTheory.integral_sub hint₁ (MeasureTheory.integrable_const B)]
    refine MeasureTheory.integral_mono_ae (hint₁.sub (MeasureTheory.integrable_const B)) hint₂ ?_
    filter_upwards with y
    rw [profitFun_eq_profitMin3 h₁ hcδ hp_c, profitFun_eq_profitMin3 h₂ hcδ hp_c]
    have hpt := profitMin3_le_add p c_m c δ x₁ q₁ x₂ q₂ y
    dsimp only [B]; linarith
  linarith

/-- Continuity of `worstCaseProfit` over `wassersteinBall2 yl yu yHat ε` across the feasible policy
half-plane `{xq : ℝ × ℝ | xq.2 ≤ xq.1}` when `0 < N`, `yHat i ∈ Set.Icc yl yu`, `0 ≤ c + δ`, and
`c + δ ≤ p`. -/
theorem continuousOn_worstCaseProfit_wassersteinBall2 {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (ε : ℝ) :
    ContinuousOn
      (fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) xq.1 xq.2)
      {xq : ℝ × ℝ | xq.2 ≤ xq.1} := by
  have hPne : (wassersteinBall2 yl yu yHat ε).Nonempty :=
    ⟨_, uniformProbMeasure_mem_wassersteinBall2 hN hyHat ε⟩
  have hPsupp : ∀ Q ∈ wassersteinBall2 yl yu yHat ε,
      MeasureTheory.IsProbabilityMeasure Q ∧ Q (Set.Icc yl yu)ᶜ = 0 :=
    fun Q hQ ↦ ⟨(mem_wassersteinBall2_iff.mp hQ).1, (mem_wassersteinBall2_iff.mp hQ).2.1⟩
  let L : ℝ := (|c_m| + |p - (c + δ) - c_m|) + (|c| + |δ|) + 1
  have hL : 0 < L := by positivity
  rw [Metric.continuousOn_iff]
  intro ⟨x₀, q₀⟩ h₀ ε₀ hε₀
  refine ⟨ε₀ / L, div_pos hε₀ hL, fun ⟨x₁, q₁⟩ h₁ hdist ↦ ?_⟩
  dsimp only at h₀ h₁ ⊢
  rw [Real.dist_eq, abs_lt]
  rw [Prod.dist_eq] at hdist
  have hdx : |x₁ - x₀| ≤ max (dist x₁ x₀) (dist q₁ q₀) := by
    simpa only [Real.dist_eq] using le_max_left (dist x₁ x₀) (dist q₁ q₀)
  have hdq : |q₁ - q₀| ≤ max (dist x₁ x₀) (dist q₁ q₀) := by
    simpa only [Real.dist_eq] using le_max_right (dist x₁ x₀) (dist q₁ q₀)
  have hub := worstCaseProfit_sub_le (c_m := c_m) hcδ hp_c h₁ h₀ hPne hPsupp
  have hlb := worstCaseProfit_sub_le (c_m := c_m) hcδ hp_c h₀ h₁ hPne hPsupp
  rw [abs_sub_comm x₀ x₁, abs_sub_comm q₀ q₁] at hlb
  have hmul : max (dist x₁ x₀) (dist q₁ q₀) * L < ε₀ := (lt_div_iff₀ hL).mp hdist
  have hbound : (|c_m| + |p - (c + δ) - c_m|) * |x₁ - x₀| + (|c| + |δ|) * |q₁ - q₀| ≤
      max (dist x₁ x₀) (dist q₁ q₀) * L := by
    dsimp only [L]
    nlinarith [abs_nonneg c_m, abs_nonneg (p - (c + δ) - c_m), abs_nonneg c, abs_nonneg δ,
      abs_nonneg (x₁ - x₀)]
  exact ⟨by linarith, by linarith⟩

private lemma isCompact_intervalPolicySet (a b : ℝ) : IsCompact (intervalPolicySet a b) := by
  have heq : intervalPolicySet a b =
      (Set.Icc a b ×ˢ Set.Icc a b) ∩ {xq : ℝ × ℝ | xq.2 ≤ xq.1} := by
    ext ⟨x, q⟩
    simp only [mem_intervalPolicySet_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_snd continuous_fst)

private lemma exists_socp_feasible_of_le {N : ℕ} {yl yu : ℝ} (hy : yl ≤ yu)
    {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ x q : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hqx : q ≤ x) :
    ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat x q lam γ θ η φ ψ := by
  let γ₀ : Fin N → ℝ := fun i ↦
    sInf ((fun z : ℝ ↦ profitFun p c_m c δ x q z + 0 * (z - yHat i) ^ 2) '' Set.Icc yl yu)
  obtain ⟨θ, η, φ, ψ, hcons⟩ :=
    (wassersteinSOCPConstraints_iff_forall_le_sInf hy hyHat hcδ hp_c hqx).mpr
      ⟨le_rfl, fun _ ↦ le_rfl⟩
  exact ⟨0, γ₀, θ, η, φ, ψ, hcons⟩

/-- Optimal-value (`sSup`) equivalence between the empirical type-2 Wasserstein DRO problem and
the joint SOCP over any nonempty compact policy set `S ⊆ {xq | xq.2 ≤ xq.1}` for all radii
`0 ≤ ε`. -/
theorem wasserstein_dro_sSup_eq_socp_on_set {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε)
    {S : Set (ℝ × ℝ)} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hSsub : S ⊆ {xq : ℝ × ℝ | xq.2 ≤ xq.1}) :
    sSup ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) xq.1 xq.2) '' S) =
      sSup {v : ℝ | ∃ xq ∈ S, ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ} := by
  let objDRO := fun xq : ℝ × ℝ ↦
    worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) xq.1 xq.2
  let valsSOCP := {v : ℝ | ∃ xq ∈ S, ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
    wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
    v = wassersteinSOCPObj ε lam γ}
  have hA_bdd : BddAbove (objDRO '' S) :=
    (hScomp.image_of_continuousOn
      ((continuousOn_worstCaseProfit_wassersteinBall2 hN hyHat hcδ hp_c ε).mono hSsub)).bddAbove
  obtain ⟨xq₀, hxq₀⟩ := hSne
  obtain ⟨lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hcons₀⟩ :=
    exists_socp_feasible_of_le hy hyHat hcδ hp_c (hSsub hxq₀)
  have hB_ne : valsSOCP.Nonempty := ⟨_, xq₀, hxq₀, lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hcons₀, rfl⟩
  have hB_le_supA : ∀ v ∈ valsSOCP, v ≤ sSup (objDRO '' S) := by
    rintro _ ⟨xq, hxq, lam, γ, θ, η, φ, ψ, hcons, rfl⟩
    exact (wassersteinSOCPObj_le_worstCaseProfit hN hy hyHat hcδ hp_c hε (hSsub hxq) hcons).trans
      (le_csSup hA_bdd ⟨xq, hxq, rfl⟩)
  have hB_bdd : BddAbove valsSOCP := ⟨sSup (objDRO '' S), hB_le_supA⟩
  refine le_antisymm (csSup_le ⟨_, xq₀, hxq₀, rfl⟩ ?_) (csSup_le hB_ne hB_le_supA)
  rintro _ ⟨xq, hxq, rfl⟩
  dsimp only [objDRO]
  rw [worstCaseProfit_wassersteinBall2_eq_sSup_socp hN hy hyHat hcδ hp_c hε (hSsub hxq)]
  obtain ⟨lam₁, γ₁, θ₁, η₁, φ₁, ψ₁, hcons₁⟩ :=
    exists_socp_feasible_of_le hy hyHat hcδ hp_c (hSsub hxq)
  exact csSup_le_csSup hB_bdd ⟨_, lam₁, γ₁, θ₁, η₁, φ₁, ψ₁, hcons₁, rfl⟩
    fun _ ⟨lam, γ, θ, η, φ, ψ, hcons, hv⟩ ↦ ⟨xq, hxq, lam, γ, θ, η, φ, ψ, hcons, hv⟩

/-- Optimal-value (`sSup`) equivalence between the empirical type-2 Wasserstein DRO problem and
the joint SOCP over `intervalPolicySet yl yu` for all radii `0 ≤ ε`. -/
theorem wasserstein_dro_sSup_eq_socp {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε) :
    sSup ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) xq.1 xq.2) ''
        intervalPolicySet yl yu) =
      sSup {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          v = wassersteinSOCPObj ε lam γ} :=
  wasserstein_dro_sSup_eq_socp_on_set hN hy hyHat hcδ hp_c hε (intervalPolicySet_nonempty hy)
    (isCompact_intervalPolicySet yl yu) fun _ hxq ↦ (mem_intervalPolicySet_iff.mp hxq).2.2

/-- Optimal-value (`sSup`) equivalence between the empirical type-2 Wasserstein DRO problem and
the joint SOCP over `demandPolicySet p yl yu` for `p ≤ 1` and all radii `0 ≤ ε`. -/
theorem wasserstein_dro_sSup_eq_socp_demandPolicySet {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hp1 : p ≤ 1) (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 ≤ ε) :
    sSup ((fun xq : ℝ × ℝ ↦
        worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat ε) xq.1 xq.2) ''
        demandPolicySet p yl yu) =
      sSup {v : ℝ | ∃ xq ∈ demandPolicySet p yl yu,
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          v = wassersteinSOCPObj ε lam γ} := by
  rw [demandPolicySet_def]
  exact wasserstein_dro_sSup_eq_socp_on_set hN hy hyHat hcδ hp_c hε
    (intervalPolicySet_nonempty (realizedDemand_mono hp1 hy))
    (isCompact_intervalPolicySet _ _) fun _ hxq ↦ (mem_intervalPolicySet_iff.mp hxq).2.2

/-- Full equivalence and joint primal-dual optimal attainment between the empirical type-2
Wasserstein DRO problem and the second-order cone program over any nonempty compact policy set
`S ⊆ {xq | xq.2 ≤ xq.1}` when `0 < N`, `yl ≤ yu`, `yHat i ∈ Set.Icc yl yu`, `0 ≤ c + δ`,
`c + δ ≤ p`, and `0 < ε`. -/
theorem wasserstein_dro_equiv_socp_on_set {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 < ε)
    {S : Set (ℝ × ℝ)} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hSsub : S ⊆ {xq : ℝ × ℝ | xq.2 ≤ xq.1}) :
    let P := wassersteinBall2 yl yu yHat ε
    let objDRO := fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2
    let valsSOCP := {v : ℝ | ∃ xq ∈ S,
      ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ}
    sSup (objDRO '' S) = sSup valsSOCP ∧
    (∀ v : ℝ, IsGreatest (objDRO '' S) v ↔ IsGreatest valsSOCP v) ∧
    (∀ xq ∈ S,
      IsGreatest (objDRO '' S) (objDRO xq) ↔
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) ∧
    (∃ xq ∈ S, ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
      objDRO xq = wassersteinSOCPObj ε lam γ ∧
      IsGreatest (objDRO '' S) (objDRO xq) ∧
      IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) := by
  intro P objDRO valsSOCP
  have hAB : objDRO '' S ⊆ valsSOCP := by
    rintro _ ⟨xq, hxq, rfl⟩
    obtain ⟨lam, γ, θ, η, φ, ψ, hsocp, hval⟩ :=
      (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε (hSsub hxq)).1
    exact ⟨xq, hxq, lam, γ, θ, η, φ, ψ, hsocp, hval⟩
  have hBA : ∀ v ∈ valsSOCP, ∃ u ∈ objDRO '' S, v ≤ u := by
    rintro _ ⟨xq, hxq, lam, γ, θ, η, φ, ψ, hsocp, rfl⟩
    exact ⟨objDRO xq, ⟨xq, hxq, rfl⟩,
      wassersteinSOCPObj_le_worstCaseProfit hN hy hyHat hcδ hp_c hε.le (hSsub hxq) hsocp⟩
  have hsup_eq : sSup (objDRO '' S) = sSup valsSOCP :=
    wasserstein_dro_sSup_eq_socp_on_set hN hy hyHat hcδ hp_c hε.le hSne hScomp hSsub
  have hgreat_iff : ∀ v : ℝ, IsGreatest (objDRO '' S) v ↔ IsGreatest valsSOCP v :=
    fun v ↦ ⟨fun ⟨hv, hmax⟩ ↦
      ⟨hAB hv, fun w hw ↦ let ⟨u, hu, hwu⟩ := hBA w hw; hwu.trans (hmax hu)⟩,
      fun ⟨hv, hmax⟩ ↦ let ⟨u, hu, hvu⟩ := hBA v hv
        ⟨le_antisymm (hmax (hAB hu)) hvu ▸ hu, fun w hw ↦ hmax (hAB hw)⟩⟩
  have hopt_iff : ∀ xq ∈ S,
      IsGreatest (objDRO '' S) (objDRO xq) ↔
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ) := by
    intro xq hxq
    constructor
    · intro hgreat
      obtain ⟨lam, γ, θ, η, φ, ψ, hsocp, hval⟩ :=
        (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε (hSsub hxq)).1
      exact ⟨lam, γ, θ, η, φ, ψ, hsocp, hval ▸ (hgreat_iff (objDRO xq)).mp hgreat⟩
    · rintro ⟨lam, γ, θ, η, φ, ψ, hsocp, hgreat⟩
      have hle₁ :=
        wassersteinSOCPObj_le_worstCaseProfit hN hy hyHat hcδ hp_c hε.le (hSsub hxq) hsocp
      have hle₂ : objDRO xq ≤ wassersteinSOCPObj ε lam γ := hgreat.2 (hAB ⟨xq, hxq, rfl⟩)
      have heq_val : objDRO xq = wassersteinSOCPObj ε lam γ := le_antisymm hle₂ hle₁
      exact (hgreat_iff (objDRO xq)).mpr (heq_val ▸ hgreat)
  obtain ⟨xq₀, hxq₀_mem, hxq₀_max⟩ := hScomp.exists_isMaxOn hSne
    ((continuousOn_worstCaseProfit_wassersteinBall2 hN hyHat hcδ hp_c ε).mono hSsub)
  have hgreat_dro : IsGreatest (objDRO '' S) (objDRO xq₀) :=
    ⟨⟨xq₀, hxq₀_mem, rfl⟩, by rintro _ ⟨xq, hxq, rfl⟩; exact hxq₀_max hxq⟩
  obtain ⟨lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hsocp₀, hval₀⟩ :=
    (isGreatest_wassersteinSOCPObj_fixed_policy hN hy hyHat hcδ hp_c hε (hSsub hxq₀_mem)).1
  exact ⟨hsup_eq, hgreat_iff, hopt_iff, xq₀, hxq₀_mem, lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hsocp₀, hval₀,
    hgreat_dro, hval₀ ▸ (hgreat_iff (objDRO xq₀)).mp hgreat_dro⟩

/-- Second-order cone program equivalence for the empirical type-2 Wasserstein DRO quick-response
problem over `intervalPolicySet yl yu` when `0 < N`, `yl ≤ yu`, `yHat i ∈ Set.Icc yl yu`,
`0 ≤ c + δ`, `c + δ ≤ p`, and `0 < ε`:
(1) the optimal values (`sSup`) of both problems coincide;
(2) optimal-value attainment (`IsGreatest`) coincides;
(3) optimal policies `xq ∈ intervalPolicySet yl yu` correspond to optimal SOCP solutions;
(4) joint primal-dual optimal solutions `(xq, lam, γ, θ, η, φ, ψ)` exist unconditionally. -/
theorem wasserstein_dro_equiv_socp {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 < ε) :
    let P := wassersteinBall2 yl yu yHat ε
    let objDRO := fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2
    let valsSOCP := {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
      ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ}
    sSup (objDRO '' intervalPolicySet yl yu) = sSup valsSOCP ∧
    (∀ v : ℝ, IsGreatest (objDRO '' intervalPolicySet yl yu) v ↔ IsGreatest valsSOCP v) ∧
    (∀ xq ∈ intervalPolicySet yl yu,
      IsGreatest (objDRO '' intervalPolicySet yl yu) (objDRO xq) ↔
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) ∧
    (∃ xq ∈ intervalPolicySet yl yu, ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
      objDRO xq = wassersteinSOCPObj ε lam γ ∧
      IsGreatest (objDRO '' intervalPolicySet yl yu) (objDRO xq) ∧
      IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) :=
  wasserstein_dro_equiv_socp_on_set hN hy hyHat hcδ hp_c hε (intervalPolicySet_nonempty hy)
    (isCompact_intervalPolicySet yl yu) fun _ hxq ↦ (mem_intervalPolicySet_iff.mp hxq).2.2

/-- Second-order cone program equivalence for the empirical type-2 Wasserstein DRO quick-response
problem over the demand-scaled policy set `demandPolicySet p yl yu` when `0 < N`, `yl ≤ yu`,
`yHat i ∈ Set.Icc yl yu`, `p ≤ 1`, `0 ≤ c + δ`, `c + δ ≤ p`, and `0 < ε`. -/
theorem wasserstein_dro_equiv_socp_demandPolicySet {N : ℕ} (hN : 0 < N)
    {yl yu : ℝ} (hy : yl ≤ yu) {yHat : Fin N → ℝ} (hyHat : ∀ i, yHat i ∈ Set.Icc yl yu)
    {p c_m c δ ε : ℝ} (hp1 : p ≤ 1) (hcδ : 0 ≤ c + δ) (hp_c : c + δ ≤ p) (hε : 0 < ε) :
    let P := wassersteinBall2 yl yu yHat ε
    let objDRO := fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2
    let valsSOCP := {v : ℝ | ∃ xq ∈ demandPolicySet p yl yu,
      ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ}
    sSup (objDRO '' demandPolicySet p yl yu) = sSup valsSOCP ∧
    (∀ v : ℝ, IsGreatest (objDRO '' demandPolicySet p yl yu) v ↔ IsGreatest valsSOCP v) ∧
    (∀ xq ∈ demandPolicySet p yl yu,
      IsGreatest (objDRO '' demandPolicySet p yl yu) (objDRO xq) ↔
        ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
          wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
          IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) ∧
    (∃ xq ∈ demandPolicySet p yl yu, ∃ (lam : ℝ) (γ θ η φ ψ : Fin N → ℝ),
      wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
      objDRO xq = wassersteinSOCPObj ε lam γ ∧
      IsGreatest (objDRO '' demandPolicySet p yl yu) (objDRO xq) ∧
      IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ)) := by
  have hcomp : IsCompact (demandPolicySet p yl yu) := by
    rw [demandPolicySet_def]; exact isCompact_intervalPolicySet _ _
  have hne : (demandPolicySet p yl yu).Nonempty := by
    rw [demandPolicySet_def]; exact intervalPolicySet_nonempty (realizedDemand_mono hp1 hy)
  exact wasserstein_dro_equiv_socp_on_set hN hy hyHat hcδ hp_c hε hne hcomp
    fun _ hxq ↦ (mem_demandPolicySet_iff.mp hxq).2.2

/-! ### 4. Zero-Radius Non-Attainment Counterexample and Positive-Radius Witness -/

/-- Sharpness of `0 < ε` for finite dual attainment: at `yl = 1`, `yu = 3`, `N = 1`, `yHat 0 = 2`,
`p = 3 / 5`, `c_m = 1 / 10`, `c = 1 / 10`, `δ = 1 / 10`, and `(x, q) = (1, 1) ∈
intervalPolicySet yl yu`, all standing model assumptions hold and `sSup` equality holds at `ε = 0`,
yet for every policy `(x', q') ∈ intervalPolicySet yl yu` (including `(1, 1)`) and every
SOCP-feasible tuple `(lam, γ, θ, η, φ, ψ)`, `wassersteinSOCPObj 0 lam γ` is strictly smaller than
`worstCaseProfit p c_m c δ (wassersteinBall2 yl yu yHat 0) x' q'`; in particular, neither the
fixed-policy SOCP nor the joint SOCP attains its supremum `7 / 25` at any finite multiplier. -/
theorem wasserstein_socp_zero_radius_no_attainment_counterexample :
    let yl : ℝ := 1
    let yu : ℝ := 3
    let yHat : Fin 1 → ℝ := fun _ ↦ 2
    let p : ℝ := 3 / 5
    let c_m : ℝ := 1 / 10
    let c : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let x : ℝ := 1
    let q : ℝ := 1
    let P₀ := wassersteinBall2 yl yu yHat 0
    let objDRO := fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P₀ xq.1 xq.2
    let valsSOCP := {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
      ∃ (lam : ℝ) (γ θ η φ ψ : Fin 1 → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj 0 lam γ}
    0 < yl ∧ yl < yu ∧ yHat 0 = (yl + yu) / 2 ∧ (∀ i, yHat i ∈ Set.Ioo yl yu) ∧
      p ∈ Set.Ioo 0 1 ∧ 0 < c_m ∧ 0 < c ∧ 0 < δ ∧ c + δ + c_m < p ∧
      (x, q) ∈ intervalPolicySet yl yu ∧ realizedDemand p (yHat 0) < q ∧
      worstCaseProfit p c_m c δ P₀ x q = 7 / 25 ∧
      IsGreatest (objDRO '' intervalPolicySet yl yu) (7 / 25) ∧
      sSup valsSOCP = 7 / 25 ∧
      (∀ xq ∈ intervalPolicySet yl yu, ∀ (lam : ℝ) (γ θ η φ ψ : Fin 1 → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ →
          wassersteinSOCPObj 0 lam γ < worstCaseProfit p c_m c δ P₀ xq.1 xq.2) ∧
      ¬ ∃ v : ℝ, IsGreatest valsSOCP v := by
  dsimp only
  let yHat : Fin 1 → ℝ := fun _ ↦ 2
  have hyHat_Icc : ∀ i : Fin 1, yHat i ∈ Set.Icc (1 : ℝ) 3 := fun _ ↦ by norm_num [yHat]
  have hwcp_formula : ∀ x' q' : ℝ, 1 ≤ q' → q' ≤ x' →
      worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
        (wassersteinBall2 1 3 yHat 0) x' q' = 12 / 25 - x' / 10 - q' / 10 := by
    intro x' q' hq1 hqx'
    rw [worstCaseProfit_wassersteinBall2_zero_eq Nat.one_pos (by norm_num) hyHat_Icc
      (by norm_num) (by norm_num) hqx']
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, yHat]
    have hd : realizedDemand (3 / 5) 2 ≤ q' := by rw [realizedDemand_apply]; linarith
    rw [profitFun_of_le hqx' hd, profitPiece1_apply, realizedDemand_apply]
    ring
  have hwcp_one : worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
      (wassersteinBall2 1 3 yHat 0) 1 1 = 7 / 25 := by
    rw [hwcp_formula 1 1 le_rfl le_rfl]; norm_num
  have hmem_one : ((1 : ℝ), (1 : ℝ)) ∈ intervalPolicySet 1 3 := by
    rw [mem_intervalPolicySet_iff]; norm_num
  have hgreat_dro : IsGreatest
      ((fun xq : ℝ × ℝ ↦ worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
        (wassersteinBall2 1 3 yHat 0) xq.1 xq.2) '' intervalPolicySet 1 3) (7 / 25) := by
    refine ⟨⟨(1, 1), hmem_one, hwcp_one⟩, ?_⟩
    rintro _ ⟨⟨x', q'⟩, hxq', rfl⟩
    rw [mem_intervalPolicySet_iff] at hxq'
    dsimp only at hxq' ⊢
    rw [hwcp_formula x' q' hxq'.2.1.1 hxq'.2.2]
    linarith [hxq'.1.1, hxq'.2.1.1]
  have hsup_socp : sSup {v : ℝ | ∃ xq ∈ intervalPolicySet 1 3,
      ∃ (lam : ℝ) (γ θ η φ ψ : Fin 1 → ℝ),
        wassersteinSOCPConstraints (3 / 5) (1 / 10) (1 / 10) (1 / 10) 1 3 yHat
          xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj 0 lam γ} = 7 / 25 := by
    rw [← wasserstein_dro_sSup_eq_socp Nat.one_pos (by norm_num) hyHat_Icc
      (by norm_num) (by norm_num) le_rfl, hgreat_dro.csSup_eq]
  have hstrict : ∀ xq ∈ intervalPolicySet (1 : ℝ) 3, ∀ (lam : ℝ) (γ θ η φ ψ : Fin 1 → ℝ),
      wassersteinSOCPConstraints (3 / 5) (1 / 10) (1 / 10) (1 / 10) 1 3 yHat
        xq.1 xq.2 lam γ θ η φ ψ →
      wassersteinSOCPObj 0 lam γ <
        worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
          (wassersteinBall2 1 3 yHat 0) xq.1 xq.2 := by
    rintro ⟨x', q'⟩ hxq' lam γ θ η φ ψ hcons
    rw [mem_intervalPolicySet_iff] at hxq'
    dsimp only at hxq' hcons ⊢
    obtain ⟨hlam, hγ⟩ :=
      (wassersteinSOCPConstraints_iff_forall_le_sInf (by norm_num) hyHat_Icc
        (by norm_num) (by norm_num) hxq'.2.2).mp ⟨θ, η, φ, ψ, hcons⟩
    let t : ℝ := min 1 (3 / (25 * (lam + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by norm_num) (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ 3 / (25 * (lam + 1)) := min_le_right _ _
    have hlam_t : lam * t ≤ 3 / 25 := by
      have hpos : 0 < 25 * (lam + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp ht_le_div
      nlinarith
    have hz_mem : 2 - t ∈ Set.Icc (1 : ℝ) 3 := ⟨by linarith, by linarith⟩
    have h_sInf_le : sInf ((fun z : ℝ ↦ profitFun (3 / 5) (1 / 10) (1 / 10) (1 / 10) x' q' z +
          lam * (z - yHat 0) ^ 2) '' Set.Icc 1 3) ≤
        profitFun (3 / 5) (1 / 10) (1 / 10) (1 / 10) x' q' (2 - t) +
          lam * ((2 - t) - yHat 0) ^ 2 :=
      csInf_le (isCompact_Icc.image (by fun_prop)).bddBelow ⟨2 - t, hz_mem, rfl⟩
    have hpf_le : profitFun (3 / 5) (1 / 10) (1 / 10) (1 / 10) x' q' (2 - t) ≤
        profitPiece1 (3 / 5) (1 / 10) (1 / 10) x' q' (2 - t) := by
      rw [profitFun_eq_profitMin3 hxq'.2.2 (by norm_num) (by norm_num), profitMin3_apply]
      exact min_le_left _ _
    have hp1_val : profitPiece1 (3 / 5) (1 / 10) (1 / 10) x' q' (2 - t) =
        (12 / 25 - x' / 10 - q' / 10) - (6 / 25) * t := by
      rw [profitPiece1_apply, realizedDemand_apply]; ring
    have hγ0_le : γ 0 ≤ (12 / 25 - x' / 10 - q' / 10) - t * (6 / 25 - lam * t) := by
      have h0 := (hγ 0).trans h_sInf_le
      dsimp only [yHat] at h0
      rw [show ((2 - t) - 2) ^ 2 = t ^ 2 by ring] at h0
      nlinarith [hpf_le, hp1_val]
    have hgap_pos : 0 < t * (6 / 25 - lam * t) := mul_pos ht_pos (by linarith)
    rw [wassersteinSOCPObj_apply, hwcp_formula x' q' hxq'.2.1.1 hxq'.2.2]
    simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num [yHat], fun _ ↦ by norm_num [yHat],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmem_one,
    by rw [realizedDemand_apply]; norm_num [yHat], hwcp_one, hgreat_dro, hsup_socp, hstrict, ?_⟩
  rintro ⟨v, hv_mem, hv_ub⟩
  have hv_eq : v = 7 / 25 := by
    have hcsup := IsGreatest.csSup_eq ⟨hv_mem, hv_ub⟩
    linarith
  rcases hv_mem with ⟨xq, hxq, lam, γ, θ, η, φ, ψ, hcons, hveq⟩
  have hlt := hstrict xq hxq lam γ θ η φ ψ hcons
  have hle_max : worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
      (wassersteinBall2 1 3 yHat 0) xq.1 xq.2 ≤ 7 / 25 :=
    hgreat_dro.2 ⟨xq, hxq, rfl⟩
  linarith

/-- Non-degenerate positive-radius sanity witness: at `N = 2`, `yl = 1`, `yu = 3`,
`yHat = ![1, 3]`, `p = 3 / 5`, `c_m = 1 / 10`, `c = 1 / 10`, `δ = 1 / 10`, and `ε = 1 / 2`, all
standing model assumptions hold, `wassersteinBall2 yl yu yHat ε` contains at least two distinct
probability distributions, and there exists a joint primal-dual optimal solution `(xq, lam, γ, θ,
η, φ, ψ)` attaining a strictly positive optimal worst-case profit (`≥ 1 / 25 > 0`). -/
theorem exists_wasserstein_socp_positive_radius_witness :
    let yl : ℝ := 1
    let yu : ℝ := 3
    let yHat : Fin 2 → ℝ := ![1, 3]
    let p : ℝ := 3 / 5
    let c_m : ℝ := 1 / 10
    let c : ℝ := 1 / 10
    let δ : ℝ := 1 / 10
    let ε : ℝ := 1 / 2
    let P := wassersteinBall2 yl yu yHat ε
    let objDRO := fun xq : ℝ × ℝ ↦ worstCaseProfit p c_m c δ P xq.1 xq.2
    let valsSOCP := {v : ℝ | ∃ xq ∈ intervalPolicySet yl yu,
      ∃ (lam : ℝ) (γ θ η φ ψ : Fin 2 → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        v = wassersteinSOCPObj ε lam γ}
    0 < yl ∧ yl < yu ∧ (∀ i, yHat i ∈ Set.Icc yl yu) ∧
      p ∈ Set.Ioo 0 1 ∧ 0 < c_m ∧ 0 < c ∧ 0 < δ ∧ c + δ + c_m < p ∧ 0 < ε ∧
      (∃ Q₁ ∈ P, ∃ Q₂ ∈ P, Q₁ ≠ Q₂) ∧
      ∃ xq ∈ intervalPolicySet yl yu, ∃ (lam : ℝ) (γ θ η φ ψ : Fin 2 → ℝ),
        wassersteinSOCPConstraints p c_m c δ yl yu yHat xq.1 xq.2 lam γ θ η φ ψ ∧
        objDRO xq = wassersteinSOCPObj ε lam γ ∧
        0 < objDRO xq ∧
        IsGreatest (objDRO '' intervalPolicySet yl yu) (objDRO xq) ∧
        IsGreatest valsSOCP (wassersteinSOCPObj ε lam γ) := by
  dsimp only
  let yHat : Fin 2 → ℝ := ![1, 3]
  let yAlt : Fin 2 → ℝ := ![3 / 2, 3]
  have hyHat : ∀ i : Fin 2, yHat i ∈ Set.Icc (1 : ℝ) 3 := fun i ↦ by
    fin_cases i <;> norm_num [yHat]
  have hyAlt : ∀ i : Fin 2, yAlt i ∈ Set.Icc (1 : ℝ) 3 := fun i ↦ by
    fin_cases i <;> norm_num [yAlt]
  have hQ₁_mem : MeasureTheory.uniformProbMeasure yHat ∈ wassersteinBall2 1 3 yHat (1 / 2) :=
    uniformProbMeasure_mem_wassersteinBall2 (by decide) hyHat (1 / 2)
  have hQ₂_mem : MeasureTheory.uniformProbMeasure yAlt ∈ wassersteinBall2 1 3 yHat (1 / 2) := by
    rw [mem_wassersteinBall2_iff]
    refine ⟨MeasureTheory.isProbabilityMeasure_uniformProbMeasure yAlt,
      uniformProbMeasure_compl_Icc_eq_zero hyAlt, ?_⟩
    let w : Fin 2 → ℝ := fun _ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹
    have hw_nn : ∀ i : Fin 2, 0 ≤ w i := fun _ ↦ by dsimp only [w]; norm_num
    have hdiag := MeasureTheory.isDiscreteCoupling_diag hw_nn
    have hrpow := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top yAlt yHat hdiag
    rw [ENNReal.toReal_ofNat] at hrpow
    rw [MeasureTheory.uniformProbMeasure_def, MeasureTheory.uniformProbMeasure_def]
    have hrhs_le : (∑ i : Fin 2, ∑ j : Fin 2,
          ENNReal.ofReal (if i = j then w i else 0) * edist (yAlt i) (yHat j) ^ (2 : ℝ)) ≤
        ENNReal.ofReal (1 / 2) ^ (2 : ℝ) := by
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, one_ne_zero,
        ENNReal.ofReal_zero, zero_mul, zero_add, w, Fintype.card_fin, yAlt, yHat,
        Matrix.cons_val_zero, Matrix.cons_val_one, edist_dist, Real.dist_eq, ENNReal.rpow_two]
      have hd0 : |(3 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
      have hd1 : |(3 : ℝ) - 3| = 0 := by norm_num
      norm_num [hd0, hd1, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    have hle_sq := hrpow.trans hrhs_le
    calc TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure yAlt w)
          (MeasureTheory.finiteProbMeasure yHat w)
        = (TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure yAlt w)
            (MeasureTheory.finiteProbMeasure yHat w) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
      _ ≤ (ENNReal.ofReal (1 / 2) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow hle_sq (by norm_num)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  have hQ_ne : MeasureTheory.uniformProbMeasure yHat ≠ MeasureTheory.uniformProbMeasure yAlt := by
    intro heq
    have hval := congrArg (fun μ : MeasureTheory.Measure ℝ ↦ μ {(1 : ℝ)}) heq
    simp only [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fin.sum_univ_two,
      Fin.isValue, Fintype.card_fin, yHat, yAlt, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
    have hm1 : (1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) := rfl
    have hnot₁ : (3 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by norm_num
    have hnot₂ : (3 / 2 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by norm_num
    rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hnot₁,
      Set.indicator_of_notMem hnot₂] at hval
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero] at hval
    have hle := ENNReal.ofReal_eq_zero.mp hval
    norm_num at hle
  obtain ⟨_, _, _, xq₀, hxq₀, lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hcons₀, hval₀, hgreat_dro,
      hgreat_socp⟩ :=
    wasserstein_dro_equiv_socp (N := 2) (by decide) (yl := 1) (yu := 3) (by norm_num) hyHat
      (p := 3 / 5) (c_m := 1 / 10) (c := 1 / 10) (δ := 1 / 10) (ε := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hpos_one : (0 : ℝ) < worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
      (wassersteinBall2 1 3 yHat (1 / 2)) 1 1 := by
    have hle_wcp : (1 / 25 : ℝ) ≤ worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
        (wassersteinBall2 1 3 yHat (1 / 2)) 1 1 := by
      rw [worstCaseProfit_apply]
      refine le_csInf (Set.Nonempty.image _ ⟨_, hQ₁_mem⟩) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      obtain ⟨hprob, hsupp, _⟩ := mem_wassersteinBall2_iff.mp hQ
      dsimp only
      rw [expectedProfit_apply, ← show ∫ _ : ℝ, (1 / 25 : ℝ) ∂Q = 1 / 25 by simp]
      refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
        (integrable_of_continuous_of_compl_Icc_eq_zero
          (continuous_profitFun (3 / 5) (1 / 10) (1 / 10) (1 / 10) 1 1) hsupp) ?_
      filter_upwards [ae_mem_Icc_of_compl_eq_zero hsupp] with y hy
      rw [profitFun_eq_profitMin3 le_rfl (by norm_num) (by norm_num), profitMin3_apply,
        profitPiece1_apply, profitPiece2_apply, profitPiece3_apply, realizedDemand_apply]
      exact le_min (by linarith [hy.1]) (le_min (by linarith [hy.1]) (by norm_num))
    linarith
  have hpos_opt : (0 : ℝ) < worstCaseProfit (3 / 5) (1 / 10) (1 / 10) (1 / 10)
      (wassersteinBall2 1 3 yHat (1 / 2)) xq₀.1 xq₀.2 :=
    hpos_one.trans_le (hgreat_dro.2 ⟨(1, 1), by rw [mem_intervalPolicySet_iff]; norm_num, rfl⟩)
  exact ⟨by norm_num, by norm_num, hyHat, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ⟨_, hQ₁_mem, _, hQ₂_mem, hQ_ne⟩,
    xq₀, hxq₀, lam₀, γ₀, θ₀, η₀, φ₀, ψ₀, hcons₀, hval₀, hpos_opt, hgreat_dro, hgreat_socp⟩

end Papers.arxiv_2508_00541
