module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.Lemma2Bound
public import Papers.arxiv_2504_12650.SdeInvariance

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Papers.arxiv_2504_12650.SdeExtension

/-!
# Strong Convergence of the S-TaSP Scheme on $\mathrm{SO}(n)$ (Lemma 2 & Theorem 2)

This module proves the main strong convergence results of the paper, combining global strong
existence and pathwise uniqueness on $\mathrm{SO}(n)$ (`SdeInvariance`) with the Euler–Itô vs.
strong solution error bound (`Lemma2Bound`) and the S-TaSP vs. Euler–Itô error bound
(`Lemma1Bound`):

* `Papers.arxiv_2504_12650.lemma2_eulerIto_sub_sol_bound`: unconditional **Lemma 2**
  (`main_new.tex`, `lines 262–268`) on the ambient null augmentation `ℱ.ambientNullAugmentation P`,
  establishing existence and uniqueness of the strong solution $R(t)$ on $\mathrm{SO}(n)$ together
  with $\mathbb{E}[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2] \le
  C_{\mathrm{lem2}}\, \delta^{1-\epsilon}$.
* `Papers.arxiv_2504_12650.lemma2_eulerIto_sub_sol_bound_of_nullComplete`: unconditional
  **Lemma 2** directly on `ℱ` when `ℱ` contains all ambient-measurable $P$-null sets.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_of_solution`: **Theorem 2**
  (`main_new.tex`, `lines 270–276`) given any strong solution $R(t)$ of `Eq. (2)`, bounding
  $\mathbb{E}[\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2] \le C_{\mathrm{thm2}}\,
  \delta^{1-\epsilon}$.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence`: unconditional **Theorem 2**
  (`main_new.tex`, `lines 270–276`) on `ℱ.ambientNullAugmentation P`, establishing existence and
  uniqueness of the strong solution $R(t)$ on $\mathrm{SO}(n)$ and strong convergence of the S-TaSP
  scheme with order $\frac{1-\epsilon}{2}$ for every $\epsilon \in (0, 1)$.
* `Papers.arxiv_2504_12650.theorem2_tasp_strong_convergence_of_nullComplete`: unconditional
  **Theorem 2** directly on `ℱ` when `ℱ` contains all ambient-measurable $P$-null sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section MainConvergenceProofs

/-- Unconditional **Lemma 2** (`main_new.tex`, `lines 262–268`): under `Assumptions 1 and 2`
(`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`) and the skew-symmetry condition
(`IsSkewTangentCoeff`), there exists a pathwise unique strong solution $R(t)$ of `Eq. (2)` on
$\mathrm{SO}(n)$ (adapted to `ℱ.ambientNullAugmentation P`) such that for every
$\epsilon \in (0, 1)$, there exists $C_{\mathrm{lem2}} \ge 0$ independent of $M \ge 1$ with
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|R_\delta(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{lem2}}\, \delta^{1 - \epsilon}.$$ -/
theorem lemma2_eulerIto_sub_sol_bound {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_lem2 : ℝ, 0 ≤ C_lem2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_lem2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, lemma2_eulerIto_sub_sol_bound_of_solution
    hW.ambientNullAugmentation hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- Unconditional **Lemma 2** (`main_new.tex`, `lines 262–268`) directly on `ℱ` when `ℱ` contains
all ambient-measurable $P$-null sets. -/
theorem lemma2_eulerIto_sub_sol_bound_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution ℱ W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_lem2 : ℝ, 0 ≤ C_lem2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_lem2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_of_nullComplete hℱ_null hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, lemma2_eulerIto_sub_sol_bound_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- **Theorem 2** (`main_new.tex`, `lines 270–276`) given a strong solution $R(t)$ of `Eq. (2)`:
under `Assumptions 1 and 2` (`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`) and the
skew-symmetry condition (`IsSkewTangentCoeff`), for every $\epsilon \in (0, 1)$, there exists an
explicit constant $C_{\mathrm{thm2}} \ge 0$ independent of $M \ge 1$ such that the continuous-time
S-TaSP approximation $\hat{R}(t)$ and $R(t)$ satisfy
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{thm2}}\, \delta^{1 - \epsilon}.$$ -/
theorem theorem2_tasp_strong_convergence_of_solution
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
      Integrable (fun ω ↦ sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
        C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨C_lem1, hC_lem1_nn, hlem1⟩ := lemma1_tasp_sub_eulerIto_bound
    hW hcont hSkew hLip hC R₀ hT hε0 hε1
  obtain ⟨C_lem2, hC_lem2_nn, hlem2⟩ := lemma2_eulerIto_sub_sol_bound_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1
  refine ⟨2 * (C_lem1 + C_lem2), by positivity, fun {M} hM ↦ ?_⟩
  let S₁ (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2) '' Set.Icc 0 T)
  let S₂ (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖eulerItoGridProcess BoI B R₀ T M W t ω -
      (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)
  let S_tot (ω : Ω) : ℝ := sSup ((fun t ↦
    ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
      (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)
  let BoI' := mcShaneClampMatrix
    (fun Q : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ BoI Q) C L
  let B' := fun j : Fin d ↦ mcShaneClampMatrix
    (fun Q : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦ B j Q) C L
  have hBoI_eq : ∀ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      BoI' (Q : Matrix (Fin n) (Fin n) ℝ) = BoI Q :=
    fun Q ↦ mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 hC.2.1 hLip.2.1 Q
  have hB_eq : ∀ (j : Fin d) (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ),
      B' j (Q : Matrix (Fin n) (Fin n) ℝ) = B j Q :=
    fun j Q ↦ mcShaneClampMatrix_eq_on_SO hC.1 hLip.1 (hC.2.2 j) (hLip.2.2 j) Q
  have hBoI'_meas : Measurable BoI' := measurable_mcShaneClampMatrix _ C hLip.1
  have hB'_meas : ∀ j : Fin d, Measurable (B' j) :=
    fun j ↦ measurable_mcShaneClampMatrix _ C hLip.1
  have hRk_meas : ∀ k, Measurable (fun ω ↦
      (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) := fun k ↦ by
    have heq : (fun ω ↦ (taspIterate BoI B R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ)) =
        fun ω ↦ (taspIterate BoI' B' R₀ T M W k ω : Matrix (Fin n) (Fin n) ℝ) := by
      funext ω
      exact congrArg Subtype.val (taspIterate_eq_of_eq_on_SO hBoI_eq hB_eq R₀ T M W k ω).symm
    rw [heq]
    exact measurable_taspIterate_omega hW hBoI'_meas hB'_meas R₀ hT.le M k
  have hR_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ (R u ω : Matrix (Fin n) (Fin n) ℝ)) :=
    fun u ↦ (hR.adapted u).mono (ℱ.le u) le_rfl
  have hStot_meas : Measurable S_tot :=
    measurable_sSup_taspTraj_sub_sol R₀ hR_meas hR.continuous_paths hT hM W hRk_meas
  have hStot_bounds : ∀ ω : Ω, 0 ≤ S_tot ω ∧ S_tot ω ≤ 2 * S₁ ω + 2 * S₂ ω := by
    intro ω
    have hbdd_tot : BddAbove ((fun t ↦
        ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) := by
      refine ⟨(2 * Real.sqrt n) ^ 2, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      have h1 : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n :=
        frobenius_norm_specialOrthogonalGroup _
      have h2 : ‖(R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ = Real.sqrt n :=
        frobenius_norm_specialOrthogonalGroup _
      have hdiff : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 2 * Real.sqrt n :=
        (norm_sub_le _ _).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hnn : 0 ≤ S_tot ω :=
      (sq_nonneg _).trans (le_csSup hbdd_tot ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
    have hle : S_tot ω ≤ 2 * S₁ ω + 2 * S₂ ω := by
      refine csSup_le ⟨_, 0, ⟨le_rfl, hT.le⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have htri : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ≤
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ +
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          ((taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω)
          (eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ))
      have hsq : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤
          2 * ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 +
          2 * ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            eulerItoGridProcess BoI B R₀ T M W t ω‖ -
          ‖eulerItoGridProcess BoI B R₀ T M W t ω -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖)]
      have h1 : ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
          eulerItoGridProcess BoI B R₀ T M W t ω‖ ^ 2 ≤ S₁ ω :=
        le_csSup (bddAbove_taspTraj_sub_eulerIto_sq hcont hC R₀ hT hM ω) ⟨t, ht, rfl⟩
      have h2 : ‖eulerItoGridProcess BoI B R₀ T M W t ω -
          (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ S₂ ω := by
        refine le_csSup ?_ ⟨t, ht, rfl⟩
        refine ⟨2 * (2 * Real.sqrt n + ((M : ℝ) + 1) * taspStepSize T M *
            (Real.sqrt n * C)) ^ 2 +
          2 * ((2 * ((M : ℝ) + 1) * Real.sqrt n * C) ^ 2 * (d : ℝ)) *
            ∑ j : Fin d, (incrementRunningMaxAbs (W j) 0 (Real.toNNReal T) ω) ^ 2, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        exact frobenius_norm_sq_eulerIto_sub_sol_le hcont hC R₀ R hT hM hv.1 hv.2 ω
      linarith
    exact ⟨hnn, hle⟩
  have hint_dom : Integrable (fun ω ↦ 2 * S₁ ω + 2 * S₂ ω) P :=
    ((hlem1 hM).1.const_mul 2).add ((hlem2 hM).1.const_mul 2)
  have hint_tot : Integrable S_tot P :=
    hint_dom.mono' hStot_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hStot_bounds ω).1]
        exact (hStot_bounds ω).2)
  refine ⟨hint_tot, ?_⟩
  change ∫ ω, S_tot ω ∂P ≤ 2 * (C_lem1 + C_lem2) * (taspStepSize T M) ^ (1 - ε)
  calc
    ∫ ω, S_tot ω ∂P ≤ ∫ ω, (2 * S₁ ω + 2 * S₂ ω) ∂P :=
      integral_mono hint_tot hint_dom fun ω ↦ (hStot_bounds ω).2
    _ = 2 * ∫ ω, S₁ ω ∂P + 2 * ∫ ω, S₂ ω ∂P := by
      rw [integral_add ((hlem1 hM).1.const_mul 2) ((hlem2 hM).1.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C_lem1 * (taspStepSize T M) ^ (1 - ε)) +
          2 * (C_lem2 * (taspStepSize T M) ^ (1 - ε)) := by
      have h1 := (hlem1 hM).2
      have h2 := (hlem2 hM).2
      linarith
    _ = 2 * (C_lem1 + C_lem2) * (taspStepSize T M) ^ (1 - ε) := by ring

/-- Unconditional **Theorem 2** (`main_new.tex`, `lines 270–276`): under `Assumptions 1 and 2`
(`IsFrobeniusLipschitzCoeff` and `IsFrobeniusBoundedCoeff`) and the skew-symmetry condition
(`IsSkewTangentCoeff`), there exists a pathwise unique strong solution $R(t)$ of `Eq. (2)` on
$\mathrm{SO}(n)$ (adapted to `ℱ.ambientNullAugmentation P`) such that for every
$\epsilon \in (0, 1)$, there exists $C_{\mathrm{thm2}} \ge 0$ independent of $M \ge 1$ with
$$\mathbb{E}\left[\sup_{0 \le t \le T} \|\hat{R}(t) - R(t)\|_F^2\right]
  \le C_{\mathrm{thm2}}\, \delta^{1 - \epsilon}.$$ -/
theorem theorem2_tasp_strong_convergence {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, theorem2_tasp_strong_convergence_of_solution
    hW.ambientNullAugmentation hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

/-- Unconditional **Theorem 2** (`main_new.tex`, `lines 270–276`) directly on `ℱ` when `ℱ` contains
all ambient-measurable $P$-null sets. -/
theorem theorem2_tasp_strong_convergence_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) ∧
      (∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution ℱ W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω) ∧
      ∃ C_thm2 : ℝ, 0 ≤ C_thm2 ∧ ∀ {M : ℕ}, 1 ≤ M →
        Integrable (fun ω ↦ sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦
          ‖(taspTraj BoI B R₀ T M W t ω : Matrix (Fin n) (Fin n) ℝ) -
            (R (Real.toNNReal t) ω : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2) '' Set.Icc 0 T) ∂P ≤
          C_thm2 * (taspStepSize T M) ^ (1 - ε) := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_of_nullComplete hℱ_null hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, huniq, theorem2_tasp_strong_convergence_of_solution
    hW hcont hSkew hLip hC R₀ hR hT hε0 hε1⟩

end MainConvergenceProofs

end Papers.arxiv_2504_12650
