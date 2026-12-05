module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei,
   "Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
   Data", arXiv:2512.24056 (v1), https://arxiv.org/abs/2512.24056v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_24056/README.md.
-/

public import Papers.arxiv_2512_24056.ExpectedBias

/-!
# Expected TD-PMD with Constant Step Size

Formalizes the bias component bounds and constant-step-size sample complexity theorem in Section 3.1
of *Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov
Data* (`arXiv:2512.24056v1`):

- **Pathwise bias component bounds**: `sum_abs_expectedBiasC_le`, `sum_abs_expectedBiasD_le`,
  `sum_abs_expectedBiasE_le`.
- **Expected noise bias bound**:
  `sum_abs_expVal_expectedBiasF_le`.
- **Constant-step-size convergence theorem**:
  `expected_td_pmd_constant_step_size`.

## Source correspondence

- `manuscript.tex`:
  - Lemma `\label{lem:expected-CjkDjk-bounds}`: `sum_abs_expectedBiasC_le`,
    `sum_abs_expectedBiasD_le`.
  - Lemma `\label{lem:expected-Ejk-bounds}`: `sum_abs_expectedBiasE_le`.
  - Lemma `\label{lem:expected-Fjk-bounds}`: `sum_abs_expVal_expectedBiasF_le`.
  - Theorem `\label{thm:Expected-TD-AC-PMD:constant-step-size}`:
    `expected_td_pmd_constant_step_size`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24056

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset ProbabilityTheory Set

section ExpectedConstantSection

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
variable [DecidableEq S] [DecidableEq A]

private lemma norm_policyProb_expectedPi_succ_sub_le (M : FiniteMDP S A) {mir : MirrorMap A}
    {p : ℝ≥0∞} {lam : ℝ} (hMir : IsStronglyConvexMirrorMap mir p lam)
    (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    {k : ℕ} (j : Fin k) (t : ExpectedTrace S A B k) :
    ‖policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
        (t.truncate (Nat.succ_le_of_lt j.2))) -
      policyProb (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
        (t.truncate (Nat.le_of_lt j.2)))‖ ≤
      (Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η := by
  let t_prev := t.truncate (Nat.le_of_lt j.2)
  let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  have hπ_succ : expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
      (t.truncate (Nat.succ_le_of_lt j.2)) = policyMirrorStep mir η Q_prev π_prev :=
    expectedPi_truncate_succ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c (Nat.succ_le_of_lt j.2) t
  have hπ_rint : ∀ s, pmfToVec (π_prev s) ∈ mir.rintDom :=
    expectedPi_mem_rintDom M mir π₀ hπ₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
  have hshift := norm_policyMirrorStep_sub_le hMir hη Q_prev π_prev hπ_rint
  have hQ_mem := expectedTrace_Q_mem_Icc M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
    (fun _ ↦ ⟨hα0, hα1⟩) hc0 hc1 t_prev
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q_prev (s, a))) ≤
      (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_
    calc vecL1Norm (fun a ↦ Q_prev (s, a))
        = ∑ a : A, Q_prev (s, a) := by
          rw [vecL1Norm_def]
          exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hQ_mem (s, a)).1
      _ ≤ ∑ _a : A, (1 - M.γ)⁻¹ := Finset.sum_le_sum fun a _ ↦ (hQ_mem (s, a)).2
      _ = (Fintype.card A : ℝ) * (1 - M.γ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  rw [hπ_succ]
  calc ‖policyProb (policyMirrorStep mir η Q_prev π_prev) - policyProb π_prev‖
      ≤ (Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ vecL1Norm (fun a ↦ Q_prev (s, a)))) /
          lam * η := hshift
    _ ≤ ((Fintype.card A : ℝ) * (1 - M.γ)⁻¹) / lam * η := by
        gcongr
        exact hMir.lam_pos.le
    _ = (Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η := by
        field_simp [h1γ.ne', hMir.lam_pos.ne']

omit [Nonempty S] in
private lemma norm_policyQ_sub_expectedQ_le (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (η : ℝ)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    {m : ℕ} (tm : ExpectedTrace S A B m) :
    ‖policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm) -
      expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm‖ ≤ (1 - M.γ)⁻¹ := by
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hQ_mem := expectedTrace_Q_mem_Icc M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c
    (fun _ ↦ ⟨hα0, hα1⟩) hc0 hc1 tm
  rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr h1γ.le)]
  intro sa
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hp1 := policyQ_nonneg M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm) sa
  have hp2 := policyQ_le_inv_one_sub M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c tm) sa
  constructor <;> linarith [(hQ_mem sa).1, (hQ_mem sa).2]

omit [DecidableEq A] in
private lemma expectedContraction_bounds (M : FiniteMDP S A) {πb : S → PMF A}
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let σ_min := minBehaviorSAProb M πb hErg
    let q := 1 - α * (1 - M.γ) * σ_min
    0 < 1 - M.γ ∧ 0 < σ_min ∧ σ_min ≤ 1 ∧ 0 ≤ q ∧ q < 1 := by
  intro σ_min q
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hσ_pos : 0 < σ_min := minBehaviorSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minBehaviorSAProb_le_one M πb hErg
  have hq0 : 0 ≤ q := by
    have h1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
    have h2 : α * (1 - M.γ) * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
    dsimp [q]; linarith
  have hq1 : q < 1 := by
    have : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_pos
    dsimp [q]; linarith
  exact ⟨h1γ, hσ_pos, hσ_le1, hq0, hq1⟩

/-- **Lemma `\label{lem:expected-CjkDjk-bounds}` (Part 1, $C_j^{(k)}$)**:
$\sum_{j=0}^{k-1} |C_{j+1}^{(k)}| \le \frac{2\gamma |\mathcal{A}|^2 \eta}
{\alpha \lambda \tilde\sigma_b (1-\gamma)^4}$. -/
theorem sum_abs_expectedBiasC_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ExpectedTrace S A B k) :
    ∑ j : Fin k, |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
      2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η /
        (α * lam * minBehaviorSAProb M πb hErg * (1 - M.γ) ^ 4) := by
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := expectedContraction_bounds M hExp hErg hα0 hα1
  have hterm : ∀ j : Fin k,
      |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
        (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) * q ^ (k - 1 - j.1) := by
    intro j
    let t_prev := t.truncate (Nat.le_of_lt j.2)
    let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
    let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
    let A_curr := weightedBellmanMatrix M σ α π_curr
    have hA : matInfNorm A_curr ≤ q :=
      matInfNorm_expectedWeightedBellmanMatrix_le M hExp hErg hα0.le hα1 π_curr
    have hpow : matInfNorm (A_curr ^ (k - j.1)) ≤ q ^ (k - j.1) :=
      (matInfNorm_pow_le A_curr (k - j.1)).trans
        (pow_le_pow_left₀ (matInfNorm_nonneg A_curr) hA (k - j.1))
    have hpow_le : q ^ (k - j.1) ≤ q ^ (k - 1 - j.1) := by
      have heq : k - j.1 = (k - 1 - j.1) + 1 := by omega
      rw [heq, pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hq0 _) hq1.le
    have hLip : ‖policyQ M π_curr - policyQ M π_prev‖ ≤
        M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 * ‖policyProb π_curr - policyProb π_prev‖ :=
      norm_policyQ_sub_le M π_curr π_prev
    have hshift := norm_policyProb_expectedPi_succ_sub_le M hMir π₀ hπ₀ s₀ hα0.le hα1 hη B c
      hc0 hc1 j t
    have hQdiff : ‖policyQ M π_curr - policyQ M π_prev‖ ≤
        M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) := by
      calc ‖policyQ M π_curr - policyQ M π_prev‖
          ≤ M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 * ‖policyProb π_curr - policyProb π_prev‖ :=
            hLip
        _ ≤ M.γ * (Fintype.card A : ℝ) / (1 - M.γ) ^ 2 *
              ((Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η) := by
            gcongr
            exact div_nonneg (mul_nonneg M.gamma_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
        _ = M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) := by
            field_simp [h1γ.ne', hMir.lam_pos.ne']
    have hQdiff_nn : 0 ≤ M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) :=
      div_nonneg (mul_nonneg (mul_nonneg M.gamma_nonneg (sq_nonneg _)) hη)
        (mul_nonneg hMir.lam_pos.le (pow_nonneg h1γ.le 3))
    rw [expectedBiasC_def]
    calc |dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr)))
            (policyQ M π_curr - policyQ M π_prev)|
        ≤ vecL1Norm ((A_curr ^ (k - j.1))ᵀ *ᵥ
              (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr))) *
            ‖policyQ M π_curr - policyQ M π_prev‖ :=
          abs_dotProduct_le_vecL1Norm_mul_norm _ _
      _ ≤ (matInfNorm (A_curr ^ (k - j.1)) *
            vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_curr))) *
            ‖policyQ M π_curr - policyQ M π_prev‖ :=
          mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _)
      _ ≤ (q ^ (k - 1 - j.1) * 2) *
            (M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) := by
          refine mul_le_mul (mul_le_mul (hpow.trans hpow_le)
            (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π_curr)
            (vecL1Norm_nonneg _) (pow_nonneg hq0 _)) hQdiff (norm_nonneg _)
            (mul_nonneg (pow_nonneg hq0 _) zero_le_two)
      _ = (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
            q ^ (k - 1 - j.1) := by ring
  have hgeom : ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ (α * (1 - M.γ) * σ_min)⁻¹ :=
    sum_fin_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpref_nn : 0 ≤ 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two M.gamma_nonneg) (sq_nonneg _)) hη)
      (mul_nonneg hMir.lam_pos.le (pow_nonneg h1γ.le 3))
  calc ∑ j : Fin k, |expectedBiasC M mir πb π₀ hErg s₀ α η B c π_star s j t|
      ≤ ∑ j : Fin k, (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
          q ^ (k - 1 - j.1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
          ∑ j : Fin k, q ^ (k - 1 - j.1) := (Finset.mul_sum ..).symm
    _ ≤ (2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 3)) *
          (α * (1 - M.γ) * σ_min)⁻¹ := mul_le_mul_of_nonneg_left hgeom hpref_nn
    _ = 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 4) := by
        field_simp [hα0.ne', hMir.lam_pos.ne', hσ_pos.ne', h1γ.ne']

/-- **Lemma `\label{lem:expected-CjkDjk-bounds}` (Part 2, $D_j^{(k)}$)**:
$\sum_{j=0}^{k-1} |D_{j+1}^{(k)}| \le \frac{|\mathcal{A}|^2 \eta}
{\alpha \lambda \tilde\sigma_b (1-\gamma)^3}$. -/
theorem sum_abs_expectedBiasD_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    (s : S) (k : ℕ) (t : ExpectedTrace S A B k) :
    ∑ j : Fin k, |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t| ≤
      (Fintype.card A : ℝ) ^ 2 * η /
        (α * lam * minBehaviorSAProb M πb hErg * (1 - M.γ) ^ 3) := by
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := expectedContraction_bounds M hExp hErg hα0 hα1
  have hterm : ∀ j : Fin k,
      |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t| ≤
        ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) * q ^ (k - 1 - j.1) := by
    intro j
    let t_prev := t.truncate (Nat.le_of_lt j.2)
    let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
    let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
    let A_curr := weightedBellmanMatrix M σ α π_curr
    have hA : matInfNorm A_curr ≤ q :=
      matInfNorm_expectedWeightedBellmanMatrix_le M hExp hErg hα0.le hα1 π_curr
    have hpow : matInfNorm (A_curr ^ (k - j.1)) ≤ q ^ (k - j.1) :=
      (matInfNorm_pow_le A_curr (k - j.1)).trans
        (pow_le_pow_left₀ (matInfNorm_nonneg A_curr) hA (k - j.1))
    have hpow_le : q ^ (k - j.1) ≤ q ^ (k - 1 - j.1) := by
      have heq : k - j.1 = (k - 1 - j.1) + 1 := by omega
      rw [heq, pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hq0 _) hq1.le
    have hshift : ‖policyProb π_prev - policyProb π_curr‖ ≤
        (Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η := by
      rw [norm_sub_rev]
      exact norm_policyProb_expectedPi_succ_sub_le M hMir π₀ hπ₀ s₀ hα0.le hα1 hη B c hc0 hc1 j t
    have hl1 : vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)) ≤
        (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)) := by
      calc vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr))
          ≤ (Fintype.card A : ℝ) * ‖policyProb π_prev - policyProb π_curr‖ :=
            vecL1Norm_stateSliceIdemMat_mulVec_sub_le_card_mul_norm s π_prev π_curr
        _ ≤ (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η) :=
            mul_le_mul_of_nonneg_left hshift (Nat.cast_nonneg _)
        _ = (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)) := by ring
    have hQdiff : ‖policyQ M π_prev - Q_prev‖ ≤ (1 - M.γ)⁻¹ :=
      norm_policyQ_sub_expectedQ_le M mir π₀ s₀ hα0.le hα1 η B c hc0 hc1 t_prev
    rw [expectedBiasD_def]
    calc |dotProduct ((A_curr ^ (k - j.1))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr)))
            (policyQ M π_prev - Q_prev)|
        ≤ vecL1Norm ((A_curr ^ (k - j.1))ᵀ *ᵥ
              (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          abs_dotProduct_le_vecL1Norm_mul_norm _ _
      _ ≤ (matInfNorm (A_curr ^ (k - j.1)) *
            vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_prev - policyProb π_curr))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _)
      _ ≤ (q ^ (k - 1 - j.1) * ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)))) *
            (1 - M.γ)⁻¹ := by
          refine mul_le_mul (mul_le_mul (hpow.trans hpow_le) hl1
            (vecL1Norm_nonneg _) (pow_nonneg hq0 _)) hQdiff (norm_nonneg _)
            (mul_nonneg (pow_nonneg hq0 _) (div_nonneg (mul_nonneg (sq_nonneg _) hη)
              (mul_nonneg hMir.lam_pos.le h1γ.le)))
      _ = ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) * q ^ (k - 1 - j.1) := by
          field_simp [h1γ.ne', hMir.lam_pos.ne']
  have hgeom : ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ (α * (1 - M.γ) * σ_min)⁻¹ :=
    sum_fin_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpref_nn : 0 ≤ (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hη) (mul_nonneg hMir.lam_pos.le (sq_nonneg _))
  calc ∑ j : Fin k, |expectedBiasD M mir πb π₀ hErg s₀ α η B c s j t|
      ≤ ∑ j : Fin k, ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          q ^ (k - 1 - j.1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          ∑ j : Fin k, q ^ (k - 1 - j.1) := (Finset.mul_sum ..).symm
    _ ≤ ((Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          (α * (1 - M.γ) * σ_min)⁻¹ := mul_le_mul_of_nonneg_left hgeom hpref_nn
    _ = (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 3) := by
        field_simp [hα0.ne', hMir.lam_pos.ne', hσ_pos.ne', h1γ.ne']

/-- **Lemma `\label{lem:expected-Ejk-bounds}`**:
$\sum_{j=0}^{k-1} |E_{j+1}^{(k)}| \le \frac{2\gamma |\mathcal{A}|^2 \eta}
{\alpha \lambda \tilde\sigma_b^2 (1-\gamma)^4}$. -/
theorem sum_abs_expectedBiasE_le (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞} {lam : ℝ}
    (hMir : IsStronglyConvexMirrorMap mir p lam) {πb : S → PMF A} (π₀ : S → PMF A)
    (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ)
    (hc0 : ∀ m t, 0 ≤ c m t) (hc1 : ∀ m, ∑ t, c m t = 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) (t : ExpectedTrace S A B k) :
    ∑ j : Fin k, |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
      2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η /
        (α * lam * minBehaviorSAProb M πb hErg ^ 2 * (1 - M.γ) ^ 4) := by
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  have hlam0 : 0 < lam := hMir.lam_pos
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := expectedContraction_bounds M hExp hErg hα0 hα1
  have hterm : ∀ j : Fin k,
      |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t| ≤
        (2 * α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) := by
    intro j
    let t_prev := t.truncate (Nat.le_of_lt j.2)
    let t_curr := t.truncate (Nat.succ_le_of_lt j.2)
    let π_prev := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_prev
    let π_curr := expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) B c t_curr
    let A_prev := weightedBellmanMatrix M σ α π_prev
    let A_curr := weightedBellmanMatrix M σ α π_curr
    have hA_prev : matInfNorm A_prev ≤ q :=
      matInfNorm_expectedWeightedBellmanMatrix_le M hExp hErg hα0.le hα1 π_prev
    have hA_curr : matInfNorm A_curr ≤ q :=
      matInfNorm_expectedWeightedBellmanMatrix_le M hExp hErg hα0.le hα1 π_curr
    have hpow_diff : matInfNorm (A_curr ^ (k - j.1) - A_prev ^ (k - j.1)) ≤
        ((k - j.1 : ℕ) : ℝ) * q ^ (k - j.1 - 1) * matInfNorm (A_curr - A_prev) :=
      matInfNorm_pow_sub_pow_le hq0 hA_curr hA_prev (k - j.1) (by omega)
    have hAdiff_eq : A_curr - A_prev =
        α • (Matrix.diagonal σ * (M.γ •
          (stateActionTransitionMatrix M π_curr - stateActionTransitionMatrix M π_prev))) := by
      have h := weightedBellmanMatrix_sub_weightedBellmanMatrix M σ σ α π_curr π_prev
      rw [sub_self] at h
      have h0 : Matrix.diagonal (0 : S × A → ℝ) = 0 := Matrix.diagonal_zero
      rwa [h0, Matrix.zero_mul, zero_add] at h
    have hdiag_le : matInfNorm (Matrix.diagonal σ) ≤ 1 := by
      refine (matInfNorm_diagonal_le σ).trans ?_
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro sa
      rw [Real.norm_eq_abs, abs_of_nonneg
        ((isProbDist_behaviorStateActionDist M πb hErg).nonneg sa)]
      exact behaviorStateActionDist_le_one M πb hErg sa
    have hshift := norm_policyProb_expectedPi_succ_sub_le M hMir π₀ hπ₀ s₀ hα0.le hα1 hη B c
      hc0 hc1 j t
    have hAdiff : matInfNorm (A_curr - A_prev) ≤
        α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)) := by
      rw [hAdiff_eq, matInfNorm_smul, abs_of_pos hα0]
      calc α * matInfNorm (Matrix.diagonal σ *
              (M.γ • (stateActionTransitionMatrix M π_curr -
                stateActionTransitionMatrix M π_prev)))
          ≤ α * (matInfNorm (Matrix.diagonal σ) *
              matInfNorm (M.γ • (stateActionTransitionMatrix M π_curr -
                stateActionTransitionMatrix M π_prev))) :=
            mul_le_mul_of_nonneg_left (matInfNorm_mul_le _ _) hα0.le
        _ ≤ α * (1 * (M.γ * ((Fintype.card A : ℝ) *
              ‖policyProb π_curr - policyProb π_prev‖))) := by
            rw [matInfNorm_smul, abs_of_nonneg M.gamma_nonneg]
            refine mul_le_mul_of_nonneg_left (mul_le_mul hdiag_le
              (mul_le_mul_of_nonneg_left
                (matInfNorm_stateActionTransitionMatrix_sub_le M π_curr π_prev) M.gamma_nonneg)
              (mul_nonneg M.gamma_nonneg (matInfNorm_nonneg _)) zero_le_one) hα0.le
        _ ≤ α * (1 * (M.γ * ((Fintype.card A : ℝ) *
              ((Fintype.card A : ℝ) / (lam * (1 - M.γ)) * η)))) := by
            gcongr
        _ = α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)) := by ring
    have hcast : ((k - j.1 : ℕ) : ℝ) = (↑(k - 1 - j.1) + 1 : ℝ) := by
      have h1 : k - j.1 = k - 1 - j.1 + 1 := by omega
      rw [h1, Nat.cast_add, Nat.cast_one]
    have hexp1 : k - j.1 - 1 = k - 1 - j.1 := by omega
    have hQdiff : ‖policyQ M π_prev - Q_prev‖ ≤ (1 - M.γ)⁻¹ :=
      norm_policyQ_sub_expectedQ_le M mir π₀ s₀ hα0.le hα1 η B c hc0 hc1 t_prev
    rw [expectedBiasE_def]
    calc |dotProduct (((A_curr ^ (k - j.1) - A_prev ^ (k - j.1)))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev)))
            (policyQ M π_prev - Q_prev)|
        ≤ vecL1Norm (((A_curr ^ (k - j.1) - A_prev ^ (k - j.1)))ᵀ *ᵥ
              (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          abs_dotProduct_le_vecL1Norm_mul_norm _ _
      _ ≤ (matInfNorm (A_curr ^ (k - j.1) - A_prev ^ (k - j.1)) *
            vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_prev))) *
            ‖policyQ M π_prev - Q_prev‖ :=
          mul_le_mul_of_nonneg_right (vecL1Norm_transpose_mulVec_le _ _) (norm_nonneg _)
      _ ≤ (((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1) *
              (α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ)))) * 2) *
            (1 - M.γ)⁻¹ := by
          refine mul_le_mul (mul_le_mul ?_
            (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π_prev)
            (vecL1Norm_nonneg _) ?_) hQdiff (norm_nonneg _) ?_
          · rw [← hcast, ← hexp1]
            exact hpow_diff.trans (mul_le_mul_of_nonneg_left hAdiff
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)))
          · positivity
          · positivity
      _ = (2 * α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
            ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) := by
          field_simp [h1γ.ne', hlam0.ne']
  have hgeom : ∑ j : Fin k, ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) ≤
      (α * (1 - M.γ) * σ_min)⁻¹ ^ 2 :=
    sum_fin_succ_mul_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpref_nn : 0 ≤ 2 * α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2) := by
    positivity
  calc ∑ j : Fin k, |expectedBiasE M mir πb π₀ hErg s₀ α η B c π_star s j t|
      ≤ ∑ j : Fin k, (2 * α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (2 * α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          ∑ j : Fin k, ((↑(k - 1 - j.1) + 1 : ℝ) * q ^ (k - 1 - j.1)) :=
        (Finset.mul_sum ..).symm
    _ ≤ (2 * α * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (lam * (1 - M.γ) ^ 2)) *
          (α * (1 - M.γ) * σ_min)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_left hgeom hpref_nn
    _ = 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
        field_simp [hα0.ne', hMir.lam_pos.ne', hσ_pos.ne', h1γ.ne']

/-- **Lemma `\label{lem:expected-Fjk-bounds}`**:
with $B_k = B > 0$ and weights $c_t^k = \mathrm{avgWeight}\ B\ \vartheta\ t$,
$\sum_{j=0}^{k-1} |\mathbb{E}[F_{j+1}^{(k)}]| \le \frac{2}{(1-\gamma)\tilde\sigma_b}
\Psi(B, \vartheta, m_b, \kappa_b)$. -/
theorem sum_abs_expVal_expectedBiasF_le (M : FiniteMDP S A) (mir : MirrorMap A)
    {πb : S → PMF A} (π₀ : S → PMF A)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s' : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s') (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (η : ℝ)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_star : S → PMF A) (s : S) (k : ℕ) :
    ∑ j : Fin k, |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) k)
      (fun t ↦ expectedBiasF M mir πb π₀ hErg s₀ α η (fun _ ↦ B) (fun _ ↦ avgWeight B ϑ)
        π_star s j t)| ≤
      2 / ((1 - M.γ) * minBehaviorSAProb M πb hErg) * errorControlPsi M.γ B ϑ m κ := by
  let Bfn : ℕ → ℕ := fun _ ↦ B
  let cfn : ∀ m : ℕ, Fin (Bfn m) → ℝ := fun _ ↦ avgWeight B ϑ
  let σ := behaviorStateActionDist M πb hErg
  let σ_min := minBehaviorSAProb M πb hErg
  let q : ℝ := 1 - α * (1 - M.γ) * σ_min
  obtain ⟨h1γ, hσ_pos, _, hq0, hq1⟩ := expectedContraction_bounds M hExp hErg hα0 hα1
  have hc0 : ∀ m t, 0 ≤ cfn m t := fun _ t ↦ avgWeight_nonneg hϑ0 t
  have hc1 : ∀ m, ∑ t, cfn m t = 1 := fun _ ↦ sum_avgWeight_eq_one hB hϑ0
  have hterm : ∀ j : Fin k,
      |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k)
          (fun t ↦ expectedBiasF M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t)| ≤
        2 * α * errorControlPsi M.γ B ϑ m κ * q ^ (k - 1 - j.1) := by
    intro j
    let f_j : ExpectedTrace S A Bfn (j.1 + 1) → ℝ := fun t_j1 ↦
      match t_j1 with
      | .step prev traj _ =>
        let π_next := policyMirrorStep mir η
          (expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
          (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
        let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev
        let A_next := weightedBellmanMatrix M σ α π_next
        dotProduct
          ((A_next ^ (k - (j.1 + 1)))ᵀ *ᵥ
            (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_next)))
          (α • expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) traj)
    have h_eq_trunc : (fun t : ExpectedTrace S A Bfn k ↦
          expectedBiasF M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t) =
        fun t ↦ f_j (t.truncate (Nat.succ_le_of_lt j.2)) := by
      ext t
      rw [expectedBiasF_def]
      cases ht : t.truncate (Nat.succ_le_of_lt j.2) with
      | step prev traj sEnd =>
        have hprev : t.truncate (Nat.le_of_lt j.2) = prev := by
          rw [← ExpectedTrace.truncate_trans (Nat.le_succ j.1) (Nat.succ_le_of_lt j.2) t, ht,
            ExpectedTrace.truncate_step_le (le_refl j.1), ExpectedTrace.truncate_refl]
        have hπ : expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn (.step prev traj sEnd) =
            policyMirrorStep mir η
              (expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
              (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev) := rfl
        rw [hprev, expectedLastTraj_step, hπ]
        rfl
    rw [h_eq_trunc, expVal_expectedTracePMF_truncate M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η)
      Bfn cfn (Nat.succ_le_of_lt j.2) f_j]
    have htr := finite_support_expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn j.1
    rw [expectedTracePMF_succ, expVal_bind htr (fun prev _ ↦
      finite_support_bind (finite_support_of_finite _) fun _ _ ↦ finite_support_pure _)]
    have hinner : ∀ prev : ExpectedTrace S A Bfn j.1,
        |expVal ((expectedRollout M πb
            (expectedCurState M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev) B).bind
            fun r ↦ PMF.pure (ExpectedTrace.step prev r.1 r.2)) f_j| ≤
          2 * α * errorControlPsi M.γ B ϑ m κ * q ^ (k - 1 - j.1) := by
      intro prev
      rw [expVal_bind (finite_support_of_finite _) (fun _ _ ↦ finite_support_pure _)]
      simp only [expVal_pure, f_j]
      let π_next := policyMirrorStep mir η
        (expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
        (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev)
      let Q_prev := expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev
      let A_next := weightedBellmanMatrix M σ α π_next
      let v := (A_next ^ (k - (j.1 + 1)))ᵀ *ᵥ
        (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_next))
      let s_cur := expectedCurState M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn prev
      let roll := expectedRollout M πb s_cur B
      have hroll : roll.support.Finite := finite_support_of_finite roll
      have hexp_eq : expVal roll (fun r ↦
            dotProduct v (α • expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) r.1)) =
          α * dotProduct v (fun sa ↦ expVal roll (fun r ↦
            expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) r.1 sa)) := by
        have hdot : ∀ r : (Fin B → S × A × S) × S,
            dotProduct v (α • expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) r.1) =
              α * ∑ sa : S × A, v sa *
                expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) r.1 sa := by
          intro r
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun sa _ ↦ by ring
        simp_rw [hdot]
        rw [expVal_mul_left hroll, expVal_sum hroll]
        congr 1
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun sa _ ↦ expVal_mul_left hroll (v sa) _
      rw [hexp_eq, abs_mul, abs_of_pos hα0]
      have hQ_mem := expectedTrace_Q_mem_Icc M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
        (fun _ ↦ ⟨hα0.le, hα1⟩) hc0 hc1 prev
      have hnoise := expectedStochNoise_conditional_norm_le M hErg hm hκ hmix hB hϑ0 hϑ1
        π_next hQ_mem s_cur
      have hA : matInfNorm A_next ≤ q :=
        matInfNorm_expectedWeightedBellmanMatrix_le M hExp hErg hα0.le hα1 π_next
      have hpow : matInfNorm (A_next ^ (k - (j.1 + 1))) ≤ q ^ (k - 1 - j.1) := by
        have hexp : k - (j.1 + 1) = k - 1 - j.1 := by omega
        rw [hexp]
        exact (matInfNorm_pow_le A_next _).trans
          (pow_le_pow_left₀ (matInfNorm_nonneg A_next) hA _)
      have hv_le : vecL1Norm v ≤ 2 * q ^ (k - 1 - j.1) := by
        calc vecL1Norm v
            ≤ matInfNorm (A_next ^ (k - (j.1 + 1))) *
                vecL1Norm (stateSliceIdemMat s *ᵥ (policyProb π_star - policyProb π_next)) :=
              vecL1Norm_transpose_mulVec_le _ _
          _ ≤ q ^ (k - 1 - j.1) * 2 :=
              mul_le_mul hpow (vecL1Norm_stateSliceIdemMat_mulVec_sub_le_two s π_star π_next)
                (vecL1Norm_nonneg _) (pow_nonneg hq0 _)
          _ = 2 * q ^ (k - 1 - j.1) := by ring
      have hpsi_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
        errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
      calc α * |dotProduct v (fun sa ↦ expVal roll (fun r ↦
                expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) r.1 sa))|
          ≤ α * (vecL1Norm v * ‖fun sa ↦ expVal roll (fun r ↦
                expectedStochNoise M σ π_next Q_prev (avgWeight B ϑ) r.1 sa)‖) :=
            mul_le_mul_of_nonneg_left (abs_dotProduct_le_vecL1Norm_mul_norm _ _) hα0.le
        _ ≤ α * ((2 * q ^ (k - 1 - j.1)) * errorControlPsi M.γ B ϑ m κ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hv_le hnoise (norm_nonneg _)
              (mul_nonneg zero_le_two (pow_nonneg hq0 _))) hα0.le
        _ = 2 * α * errorControlPsi M.γ B ϑ m κ * q ^ (k - 1 - j.1) := by ring
    refine (abs_expVal_le htr _).trans ?_
    refine (expVal_mono_of_le htr fun prev ↦ hinner prev).trans_eq (expVal_const htr _)
  have hgeom : ∑ j : Fin k, q ^ (k - 1 - j.1) ≤ (α * (1 - M.γ) * σ_min)⁻¹ :=
    sum_fin_pow_reflect_le hq0 hq1 (by dsimp [q]; ring)
  have hpsi_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
    errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
  have hpref_nn : 0 ≤ 2 * α * errorControlPsi M.γ B ϑ m κ := by positivity
  calc ∑ j : Fin k, |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k)
          (fun t ↦ expectedBiasF M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t)|
      ≤ ∑ j : Fin k, (2 * α * errorControlPsi M.γ B ϑ m κ) * q ^ (k - 1 - j.1) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (2 * α * errorControlPsi M.γ B ϑ m κ) * ∑ j : Fin k, q ^ (k - 1 - j.1) :=
        (Finset.mul_sum ..).symm
    _ ≤ (2 * α * errorControlPsi M.γ B ϑ m κ) * (α * (1 - M.γ) * σ_min)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom hpref_nn
    _ = 2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ := by
        field_simp [hα0.ne', h1γ.ne', hσ_pos.ne']

omit [Fintype S] [Nonempty S] in
private lemma expectedPi_zero_step_eq_init (M : FiniteMDP S A) (mir : MirrorMap A)
    (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom) (s₀ : S) (α : ℕ → ℝ)
    (B : ℕ → ℕ) (c : ∀ m, Fin (B m) → ℝ) :
    ∀ {k : ℕ} (t : ExpectedTrace S A B k),
      expectedPi M mir π₀ s₀ α (fun _ ↦ 0) B c t = π₀ := by
  intro k t
  induction t with
  | init => rfl
  | @step m prev traj sEnd ih =>
    rw [expectedPi_step_eq, ih]
    ext s a
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ← policyProb_apply, policyProb_policyMirrorStep,
      pmdUpdate_zero_eq_self mir ⟨hπ₀ s, pmfToVec_mem_simplex (π₀ s)⟩, pmfToVec_apply]

/-- **Theorem `\label{thm:Expected-TD-AC-PMD:constant-step-size}`**: sample-complexity error
bound for Expected TD-PMD with constant step size
$\eta = \sqrt{\frac{\alpha\lambda\tilde\sigma_b^2(1-\gamma)^4 \|D^{\pi^*}_{\pi_0}\|_\infty}
{6|\mathcal{A}|^2(K+1)}}$, $\alpha \in (0, 1]$, $B_k = B > 0$, and weights
$c_t^k = \mathrm{avgWeight}\ B\ \vartheta\ t$ ($\vartheta \in [0, 1]$). -/
theorem expected_td_pmd_constant_step_size (M : FiniteMDP S A) {mir : MirrorMap A} {p : ℝ≥0∞}
    {lam : ℝ} (hMir : IsStronglyConvexMirrorMap mir p lam)
    {πb : S → PMF A} (π₀ : S → PMF A) (hπ₀ : ∀ s, pmfToVec (π₀ s) ∈ mir.rintDom)
    (hExp : HasBehaviorExploration πb) (hErg : (stateTransitionMatrix M πb).IsPrimitive)
    {m κ : ℝ} (hm : 0 < m) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : ∀ s : S, ∀ t : ℕ,
      tvDistVec (((stateTransitionMatrix M πb) ^ t) s) (stationaryStateDist M πb hErg) ≤ m * κ ^ t)
    (s₀ : S) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {B : ℕ} (hB : 0 < B) {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (π_star : S → PMF A) (hπ_star : IsOptimalPolicy M π_star)
    {μ : S → ℝ} (hμ : IsProbDist μ) (K : ℕ) :
    let σ_min := minBehaviorSAProb M πb hErg
    let D₀ := maxBregmanDiv mir π_star π₀
    let η := Real.sqrt (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 * D₀ /
      (6 * (Fintype.card A : ℝ) ^ 2 * ((K : ℝ) + 1)))
    expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
        (fun _ ↦ avgWeight B ϑ) K) (fun t ↦
      expVal (uniformPMF (Fin (K + 1))) (fun k ↦
        dotProduct μ (optV M -
          policyV M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) (fun _ ↦ B)
            (fun _ ↦ avgWeight B ϑ) (t.truncate (Nat.le_of_lt_succ k.2)))))) ≤
      ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) +
      2 / Real.sqrt ((K : ℝ) + 1) *
        Real.sqrt (6 * (Fintype.card A : ℝ) ^ 2 * D₀ /
          (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) +
      2 / (σ_min * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ := by
  intro σ_min D₀ η
  let Bfn : ℕ → ℕ := fun _ ↦ B
  let cfn : ∀ m : ℕ, Fin (Bfn m) → ℝ := fun _ ↦ avgWeight B ϑ
  let d_star := stateVisitation M π_star μ
  have hd_star : IsProbDist d_star := isProbDist_stateVisitation M π_star hμ
  have h1γ : 0 < 1 - M.γ := sub_pos.mpr M.gamma_lt_one
  have hγ0 : 0 ≤ M.γ := M.gamma_nonneg
  have hlam0 : 0 < lam := hMir.lam_pos
  have hσ_pos : 0 < σ_min := minBehaviorSAProb_pos M hExp hErg
  have hσ_le1 : σ_min ≤ 1 := minBehaviorSAProb_le_one M πb hErg
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hD₀_nn : 0 ≤ D₀ := maxBregmanDiv_nonneg mir π_star π₀ hπ₀
  have hpsi_nn : 0 ≤ errorControlPsi M.γ B ϑ m κ :=
    errorControlPsi_nonneg M.gamma_lt_one B hϑ0 hm hκ
  have hc0 : ∀ m t, 0 ≤ cfn m t := fun _ t ↦ avgWeight_nonneg hϑ0 t
  have hc1 : ∀ m, ∑ t, cfn m t = 1 := fun _ ↦ sum_avgWeight_eq_one hB hϑ0
  by_cases hD₀_zero : D₀ = 0
  · have hη_eq : η = 0 := by simp [η, hD₀_zero]
    have hπ_eq : ∀ s, pmfToVec (π_star s) = pmfToVec (π₀ s) := by
      intro s; by_contra hne
      have hb_pos : 0 < bregmanDiv mir (pmfToVec (π_star s)) (pmfToVec (π₀ s)) :=
        bregmanDiv_pos_of_ne mir (pmfToVec_mem_simplex _) ⟨hπ₀ s, pmfToVec_mem_simplex _⟩ hne
      linarith [le_maxBregmanDiv mir π_star π₀ s]
    have hπ_fun : π₀ = π_star := by
      ext s a
      have h := congrFun (hπ_eq s) a
      simp only [pmfToVec_apply] at h
      exact ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) |>.mp h.symm
    have htr_fin := finite_support_expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η)
      Bfn cfn K
    have hlhs0 : expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn K)
        (fun t ↦ expVal (uniformPMF (Fin (K + 1))) (fun k ↦
          dotProduct μ (optV M -
            policyV M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
              (t.truncate (Nat.le_of_lt_succ k.2)))))) = 0 := by
      have hcon : ∀ t : ExpectedTrace S A Bfn K,
          expVal (uniformPMF (Fin (K + 1))) (fun k ↦
            dotProduct μ (optV M -
              policyV M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
                (t.truncate (Nat.le_of_lt_succ k.2))))) = 0 := by
        intro t; rw [expVal_uniformPMF]
        have hzero_k : ∀ k : Fin (K + 1), dotProduct μ (optV M -
            policyV M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn
              (t.truncate (Nat.le_of_lt_succ k.2)))) = 0 := fun k ↦ by
          rw [hη_eq, expectedPi_zero_step_eq_init M mir π₀ hπ₀ s₀ (fun _ ↦ α) Bfn cfn,
            ← hπ_star.policyV_eq, hπ_fun, sub_self, dotProduct_zero]
        simp [hzero_k]
      simp_rw [hcon]; exact expVal_const htr_fin 0
    rw [hlhs0]; positivity
  · have hD₀_pos : 0 < D₀ := lt_of_le_of_ne hD₀_nn (Ne.symm hD₀_zero)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hLX := expected_lan_xiao_bound M hMir πb π₀ hπ₀ s₀ hη_pos (fun _ ↦ α) Bfn cfn
      π_star hμ K
    simp_rw [hπ_star.policyV_eq] at hLX
    have hvar : ∀ k : ℕ,
        expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
          ‖expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk -
            policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk)‖ ^ 2) ≤
          (1 - M.γ)⁻¹ ^ 2 := by
      intro k
      have hfk := finite_support_expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η)
        Bfn cfn k
      refine (expVal_mono_of_le hfk fun tk ↦ ?_).trans_eq (expVal_const hfk _)
      have hn := norm_policyQ_sub_expectedQ_le M mir π₀ s₀ hα0.le hα1 η Bfn cfn hc0 hc1 tk
      rw [norm_sub_rev] at hn
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hvar_sum :
        ((K : ℝ) + 1)⁻¹ * (η * (Fintype.card A : ℝ) ^ 2 / (2 * (1 - M.γ) ^ 2 * lam)) *
          ∑ k ∈ Finset.range (K + 1),
            expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
              ‖expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk -
                policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk)‖ ^ 2) ≤
          (Fintype.card A : ℝ) ^ 2 * η / (α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5) := by
      have hsum_le : ∑ k ∈ Finset.range (K + 1),
          expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
            ‖expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk -
              policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk)‖ ^ 2) ≤
          ((K : ℝ) + 1) * (1 - M.γ)⁻¹ ^ 2 :=
        (Finset.sum_le_sum fun k _ ↦ hvar k).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      have hcoef_nn : 0 ≤ ((K : ℝ) + 1)⁻¹ *
          (η * (Fintype.card A : ℝ) ^ 2 / (2 * (1 - M.γ) ^ 2 * lam)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
      have hid : ((K : ℝ) + 1)⁻¹ * (η * (Fintype.card A : ℝ) ^ 2 / (2 * (1 - M.γ) ^ 2 * lam)) *
            (((K : ℝ) + 1) * (1 - M.γ)⁻¹ ^ 2) =
          (Fintype.card A : ℝ) ^ 2 * η / (2 * lam * (1 - M.γ) ^ 4) := by
        field_simp [hK1.ne', h1γ.ne', hlam0.ne']
      have hden_le : α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5 ≤ 2 * lam * (1 - M.γ) ^ 4 := by
        have hsmall : α * σ_min ^ 2 * (1 - M.γ) ≤ 1 := by
          have h1 : α * σ_min ^ 2 ≤ 1 * 1 ^ 2 :=
            mul_le_mul hα1 (pow_le_pow_left₀ hσ_pos.le hσ_le1 2) (sq_nonneg _) zero_le_one
          have h2 : 1 - M.γ ≤ 1 := by linarith
          nlinarith
        have hpos : 0 ≤ lam * (1 - M.γ) ^ 4 := by positivity
        calc α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5
            = (α * σ_min ^ 2 * (1 - M.γ)) * (lam * (1 - M.γ) ^ 4) := by ring
          _ ≤ 1 * (lam * (1 - M.γ) ^ 4) := mul_le_mul_of_nonneg_right hsmall hpos
          _ ≤ 2 * lam * (1 - M.γ) ^ 4 := by linarith
      exact h1.trans (hid.le.trans (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hden_le))
    have hbias_k : ∀ k : ℕ, ∀ s : S,
        |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
          ∑ a : A, ((π_star s a).toReal -
            (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk s a).toReal) *
            (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk) (s, a) -
              expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk (s, a)))| ≤
          2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k +
            5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ := by
      intro k s
      have hfk := finite_support_expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η)
        Bfn cfn k
      have hdec := expected_bias_decomposition M mir πb π₀ hErg s₀ α η Bfn cfn π_star s k
      have hB0 : |expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k)
            (fun t ↦ expectedBiasB M mir πb π₀ hErg s₀ α η Bfn cfn π_star s (Nat.zero_le k) t)| ≤
          2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k :=
        (abs_expVal_le hfk _).trans ((expVal_mono_of_le hfk fun t ↦
          abs_expectedBiasB_zero_le M mir π₀ hExp hErg s₀ hα0.le hα1 η Bfn cfn π_star s k t
            ).trans_eq (expVal_const hfk _))
      have hCDE : ∑ j : Fin k,
            expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun t ↦
              |expectedBiasC M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t| +
              |expectedBiasD M mir πb π₀ hErg s₀ α η Bfn cfn s j t| +
              |expectedBiasE M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t|) ≤
          5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
        have hswap : ∑ j : Fin k,
            expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun t ↦
              |expectedBiasC M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t| +
              |expectedBiasD M mir πb π₀ hErg s₀ α η Bfn cfn s j t| +
              |expectedBiasE M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t|) =
            expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun t ↦
              ∑ j : Fin k, |expectedBiasC M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t| +
              ∑ j : Fin k, |expectedBiasD M mir πb π₀ hErg s₀ α η Bfn cfn s j t| +
              ∑ j : Fin k, |expectedBiasE M mir πb π₀ hErg s₀ α η Bfn cfn π_star s j t|) := by
          rw [← expVal_sum hfk]; congr 1; ext t; simp only [Finset.sum_add_distrib]
        rw [hswap]
        refine (expVal_mono_of_le hfk fun t ↦ ?_).trans_eq (expVal_const hfk _)
        have hC := sum_abs_expectedBiasC_le M hMir π₀ hπ₀ hExp hErg s₀ hα0 hα1 hη_pos.le
          Bfn cfn hc0 hc1 π_star s k t
        have hD := sum_abs_expectedBiasD_le M hMir π₀ hπ₀ hExp hErg s₀ hα0 hα1 hη_pos.le
          Bfn cfn hc0 hc1 s k t
        have hE := sum_abs_expectedBiasE_le M hMir π₀ hπ₀ hExp hErg s₀ hα0 hα1 hη_pos.le
          Bfn cfn hc0 hc1 π_star s k t
        have hC_le : 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η /
              (α * lam * σ_min * (1 - M.γ) ^ 4) ≤
            2 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
          have hnum : 2 * M.γ * ((Fintype.card A : ℝ) ^ 2 * η) ≤
              2 * ((Fintype.card A : ℝ) ^ 2 * η) :=
            mul_le_mul_of_nonneg_right (by linarith [M.gamma_lt_one]) (by positivity)
          have hden : α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 ≤ α * lam * σ_min * (1 - M.γ) ^ 4 := by
            have hsq : σ_min ^ 2 ≤ σ_min := by nlinarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity))
              (by positivity)
          exact div_le_div₀ (by positivity) (by linarith only [hnum]) (by positivity) hden
        have hD_le : (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min * (1 - M.γ) ^ 3) ≤
            (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
          have h1 : σ_min * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
          have hden : α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4 ≤ α * lam * σ_min * (1 - M.γ) ^ 3 := by
            calc α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4
                = (α * lam * σ_min * (1 - M.γ) ^ 3) * (σ_min * (1 - M.γ)) := by ring
              _ ≤ (α * lam * σ_min * (1 - M.γ) ^ 3) * 1 :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = α * lam * σ_min * (1 - M.γ) ^ 3 := mul_one _
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        have hE_le : 2 * M.γ * (Fintype.card A : ℝ) ^ 2 * η /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) ≤
            2 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnum : 2 * M.γ * ((Fintype.card A : ℝ) ^ 2 * η) ≤
              2 * ((Fintype.card A : ℝ) ^ 2 * η) :=
            mul_le_mul_of_nonneg_right (by linarith [M.gamma_lt_one]) (by positivity)
          linarith only [hnum]
        have hsum5 :
            2 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            2 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) =
            5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) := by ring
        linarith only [hC, hD, hE, hC_le, hD_le, hE_le, hsum5]
      have hF := sum_abs_expVal_expectedBiasF_le M mir π₀ hExp hErg hm hκ hmix s₀ hα0 hα1 η
        hB hϑ0 hϑ1 π_star s k
      linarith only [hdec, hB0, hCDE, hF]
    have hbias_sum :
        ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ *
          ∑ k ∈ Finset.range (K + 1),
            expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
              dotProduct d_star (fun s ↦
                ∑ a : A, ((π_star s a).toReal -
                  (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk s a).toReal) *
                  (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk) (s, a) -
                    expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk (s, a)))) ≤
          ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3)) +
            5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) +
            2 / (σ_min * (1 - M.γ) ^ 2) * errorControlPsi M.γ B ϑ m κ := by
      have hterm_k : ∀ k : ℕ,
          expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
            dotProduct d_star (fun s ↦
              ∑ a : A, ((π_star s a).toReal -
                (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk s a).toReal) *
                (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk) (s, a) -
                  expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk (s, a)))) ≤
          2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k +
            5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
            2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ := by
        intro k
        have hfk := finite_support_expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η)
          Bfn cfn k
        have hdot_eq : expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k)
            (fun tk ↦ dotProduct d_star (fun s ↦
              ∑ a : A, ((π_star s a).toReal -
                (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk s a).toReal) *
                (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk) (s, a) -
                  expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk (s, a)))) =
            ∑ s : S, d_star s * expVal (expectedTracePMF M mir πb π₀ s₀
              (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
              ∑ a : A, ((π_star s a).toReal -
                (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk s a).toReal) *
                (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk) (s, a) -
                  expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk (s, a))) := by
          simp only [dotProduct]; rw [expVal_sum hfk]
          refine Finset.sum_congr rfl fun s _ ↦ expVal_mul_left hfk (d_star s) _
        rw [hdot_eq]
        calc ∑ s : S, d_star s * _
            ≤ ∑ s : S, d_star s * (2 * (1 - M.γ)⁻¹ * (1 - α * (1 - M.γ) * σ_min) ^ k +
                5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
                2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ) :=
              Finset.sum_le_sum fun s _ ↦
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbias_k k s)) (hd_star.nonneg s)
          _ = _ := by rw [← Finset.sum_mul, hd_star.sum_eq_one, one_mul]
      let q : ℝ := 1 - α * (1 - M.γ) * σ_min
      have hq0 : 0 ≤ q := by
        have h1 : α * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
        have h2 : α * (1 - M.γ) * σ_min ≤ 1 * 1 := mul_le_mul h1 hσ_le1 hσ_pos.le zero_le_one
        dsimp [q]; linarith
      have hq1 : q < 1 := by
        have : 0 < α * (1 - M.γ) * σ_min := mul_pos (mul_pos hα0 h1γ) hσ_pos
        dsimp [q]; linarith
      have hgeom : ∑ k ∈ Finset.range (K + 1), q ^ k ≤ (α * (1 - M.γ) * σ_min)⁻¹ := by
        have hsub : 1 - q = α * (1 - M.γ) * σ_min := by dsimp [q]; ring
        simpa [hsub] using sum_range_pow_le_inv_one_sub hq0 hq1 (K + 1)
      have hsum_range : ∑ k ∈ Finset.range (K + 1),
            expVal (expectedTracePMF M mir πb π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn k) (fun tk ↦
              dotProduct d_star (fun s ↦
                ∑ a : A, ((π_star s a).toReal -
                  (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk s a).toReal) *
                  (policyQ M (expectedPi M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk) (s, a) -
                    expectedQ M mir π₀ s₀ (fun _ ↦ α) (fun _ ↦ η) Bfn cfn tk (s, a)))) ≤
          2 * (1 - M.γ)⁻¹ * (α * (1 - M.γ) * σ_min)⁻¹ +
            ((K : ℝ) + 1) *
              (5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
               2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ) := by
        calc ∑ k ∈ Finset.range (K + 1), _
            ≤ ∑ k ∈ Finset.range (K + 1),
                (2 * (1 - M.γ)⁻¹ * q ^ k +
                  (5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
                   2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have htk := hterm_k k
              dsimp only [q]
              linarith only [htk]
          _ = 2 * (1 - M.γ)⁻¹ * ∑ k ∈ Finset.range (K + 1), q ^ k +
                ((K : ℝ) + 1) *
                  (5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 4) +
                   2 / ((1 - M.γ) * σ_min) * errorControlPsi M.γ B ϑ m κ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          _ ≤ _ := by gcongr
      have hscale := mul_le_mul_of_nonneg_left hsum_range (by positivity :
        0 ≤ ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹)
      refine hscale.trans_eq ?_
      field_simp [hK1.ne', h1γ.ne', hα0.ne', hσ_pos.ne', hlam0.ne']
      ring
    have hinv_le : ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 ≤
        ((K : ℝ) + 1)⁻¹ * (1 / (α * σ_min * (1 - M.γ) ^ 3)) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hK1.le)
      have h1 : α * σ_min ≤ 1 * 1 := mul_le_mul hα1 hσ_le1 hσ_pos.le zero_le_one
      have h2 : α * σ_min * (1 - M.γ) ≤ 1 := by nlinarith [M.gamma_nonneg]
      rw [inv_pow, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc α * σ_min * (1 - M.γ) ^ 3 = (α * σ_min * (1 - M.γ)) * (1 - M.γ) ^ 2 := by ring
        _ ≤ 1 * (1 - M.γ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (1 - M.γ) ^ 2 := one_mul _
    have hopt_id :
        ((K : ℝ) + 1)⁻¹ * (D₀ / (η * (1 - M.γ))) +
          6 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) =
        2 / Real.sqrt ((K : ℝ) + 1) *
          Real.sqrt (6 * (Fintype.card A : ℝ) ^ 2 * D₀ /
            (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) := by
      let C₁ : ℝ := D₀ / ((1 - M.γ) * ((K : ℝ) + 1))
      let C₂ : ℝ := 6 * (Fintype.card A : ℝ) ^ 2 / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5)
      have hC₁ : 0 < C₁ := by positivity
      have hC₂ : 0 < C₂ := by positivity
      have hη_sq : η ^ 2 = C₁ / C₂ := by
        rw [Real.sq_sqrt (by positivity)]; dsimp [C₁, C₂]
        field_simp [hK1.ne', h1γ.ne', hα0.ne', hlam0.ne', hσ_pos.ne', hcard.ne']
      have hC₁C₂ : C₁ / η + C₂ * η = 2 * Real.sqrt (C₁ * C₂) := by
        have h1 : C₁ = η ^ 2 * C₂ := by rw [hη_sq]; field_simp [hC₂.ne']
        have h2 : C₁ * C₂ = (η * C₂) ^ 2 := by rw [h1]; ring
        rw [h2, Real.sqrt_sq (mul_nonneg hη_pos.le hC₂.le), h1]
        field_simp [hη_pos.ne']; ring
      have hL : ((K : ℝ) + 1)⁻¹ * (D₀ / (η * (1 - M.γ))) +
            6 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) =
          C₁ / η + C₂ * η := by
        dsimp [C₁, C₂]
        field_simp [hK1.ne', h1γ.ne', hη_pos.ne', hα0.ne', hlam0.ne', hσ_pos.ne']
      have hR : 2 / Real.sqrt ((K : ℝ) + 1) *
            Real.sqrt (6 * (Fintype.card A : ℝ) ^ 2 * D₀ /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6)) =
          2 * Real.sqrt (C₁ * C₂) := by
        have hprod : 6 * (Fintype.card A : ℝ) ^ 2 * D₀ /
              (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 6) =
            ((K : ℝ) + 1) * (C₁ * C₂) := by
          dsimp [C₁, C₂]; field_simp [hK1.ne', h1γ.ne', hα0.ne', hlam0.ne', hσ_pos.ne']
        rw [hprod, Real.sqrt_mul hK1.le, mul_div_assoc', ← mul_assoc,
          div_mul_cancel₀ 2 (Real.sqrt_pos.mpr hK1).ne']
      rw [hL, hR, hC₁C₂]
    have hcomb := hLX.trans (add_le_add (add_le_add le_rfl hvar_sum) hbias_sum)
    have h3 : ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 +
          ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3)) ≤
        ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) := by
      calc ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 +
            ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3))
          ≤ ((K : ℝ) + 1)⁻¹ * (1 / (α * σ_min * (1 - M.γ) ^ 3)) +
            ((K : ℝ) + 1)⁻¹ * (2 / (α * σ_min * (1 - M.γ) ^ 3)) := by gcongr
        _ = ((K : ℝ) + 1)⁻¹ * (3 / (α * σ_min * (1 - M.γ) ^ 3)) := by ring
    have h6 : (Fintype.card A : ℝ) ^ 2 * η / (α * σ_min ^ 2 * lam * (1 - M.γ) ^ 5) +
          5 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) =
        6 * (Fintype.card A : ℝ) ^ 2 * η / (α * lam * σ_min ^ 2 * (1 - M.γ) ^ 5) := by ring
    have hsplit_d : ((K : ℝ) + 1)⁻¹ * (maxBregmanDiv mir π_star π₀ / (η * (1 - M.γ)) +
          (1 - M.γ)⁻¹ ^ 2) =
        ((K : ℝ) + 1)⁻¹ * (D₀ / (η * (1 - M.γ))) + ((K : ℝ) + 1)⁻¹ * (1 - M.γ)⁻¹ ^ 2 := by
      dsimp only [D₀]; ring
    linarith only [hcomb, h3, h6, hsplit_d, hopt_id]

end ExpectedConstantSection

end Papers.arxiv_2512_24056
