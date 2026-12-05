module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Belal A. Alashqar,
   Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev, "Mirror Descent Methods with Weighting
   Scheme for Outputs for Constrained Variational Inequality Problems", arXiv:2501.04034,
   https://arxiv.org/abs/2501.04034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_04034.Defs

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize

/-!
# Weighted Mirror Descent for Constrained Variational Inequalities

Formalization of Algorithm 1, the one-step Bregman mirror descent inequality, the general weighted
gap estimate, and the convergence rate corollaries (`m = -1`, `m = 0`, `m ≥ 1`) from Section 3 of
Alkousa, Alashqar, Stonyakin, Nabhani, and Ablaev (`arXiv:2501.04034`), proved under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `mirrorDescentIter`: Bregman mirror descent iterate sequence, with domain membership
  `mirrorDescentIter_mem`.
- `Papers.arxiv_2501_04034.weightedAvg`: step-size-weighted ergodic output sequence, with
  `weightedAvg_mem` and `weightedAvg_sub_apply`.
- `Papers.arxiv_2501_04034.mirrorDescentStepRule`: non-adaptive step size
  `√(2σ) / (L_F √k)`, with positivity and monotonicity.
- `Papers.arxiv_2501_04034.mirrorDescent_one_step`: one-step Bregman mirror descent inequality.
- `Papers.arxiv_2501_04034.mirrorDescent_main_ineq`: general weighted gap bound for `m ≥ -1`.
- `Papers.arxiv_2501_04034.corollary_mirror_m_minus1`,
  `Papers.arxiv_2501_04034.corollary_mirror_m_0`,
  `Papers.arxiv_2501_04034.corollary_mirror_m_all`: convergence rate corollaries for `m = -1`,
  `m = 0`, and `m ≥ 1`.
- `Papers.arxiv_2501_04034.mirrorDescent_joint_nonvacuity_witness`: non-degenerate witness on
  `EuclideanSpace ℝ (Fin 2)` jointly satisfying the theorem and corollary hypotheses.

## Source correspondence

Read against `main_old.tex` (`arXiv:2501.04034`, lines 201–435):
Algorithm 1, one-step bound, Theorem
`theo_main_ineq_mirror_desc`, step rule,
and Corollaries `corollary_mirror_m_minus1`, `corollary_mirror_m_0`, and `corollary_mirror_m_all`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2501_04034

section Algorithm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterates of Algorithm 1 (mirror descent for constrained variational inequalities): starts at
`x₁` for indices `0` and `1`, and updates `x (k + 1) = bregmanProx Q ψ (F (x k)) (1 / γ k) (x k)`
for `k ≥ 1`. -/
noncomputable def mirrorDescentIter (Q : Set E) (ψ : E → ℝ) (F : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) : ℕ → E
  | 0 => x₁
  | 1 => x₁
  | n + 2 =>
    Optimization.bregmanProx Q ψ (F (mirrorDescentIter Q ψ F γ x₁ (n + 1)))
      (1 / γ (n + 1)) (mirrorDescentIter Q ψ F γ x₁ (n + 1))

/-- Base value at index `0` for `mirrorDescentIter`. -/
@[simp]
theorem mirrorDescentIter_zero (Q : Set E) (ψ : E → ℝ) (F : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) :
    mirrorDescentIter Q ψ F γ x₁ 0 = x₁ := (rfl)

/-- Initial iterate `x¹ = x₁` at index `1` for `mirrorDescentIter`. -/
@[simp]
theorem mirrorDescentIter_one (Q : Set E) (ψ : E → ℝ) (F : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) :
    mirrorDescentIter Q ψ F γ x₁ 1 = x₁ := (rfl)

/-- Recursive step of `mirrorDescentIter` at index `n + 2`. -/
theorem mirrorDescentIter_add_two (Q : Set E) (ψ : E → ℝ) (F : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) (n : ℕ) :
    mirrorDescentIter Q ψ F γ x₁ (n + 2) =
      Optimization.bregmanProx Q ψ (F (mirrorDescentIter Q ψ F γ x₁ (n + 1)))
        (1 / γ (n + 1)) (mirrorDescentIter Q ψ F γ x₁ (n + 1)) := (rfl)

/-- Recursive step of `mirrorDescentIter` for any index `k ≥ 1`. -/
theorem mirrorDescentIter_succ (Q : Set E) (ψ : E → ℝ) (F : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    mirrorDescentIter Q ψ F γ x₁ (k + 1) =
      Optimization.bregmanProx Q ψ (F (mirrorDescentIter Q ψ F γ x₁ k))
        (1 / γ k) (mirrorDescentIter Q ψ F γ x₁ k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Every iterate of `mirrorDescentIter` remains in `Q` when `x₁ ∈ Q`, `Q` is compact, and `ψ`
is continuous on `Q`. -/
theorem mirrorDescentIter_mem {Q : Set E} {ψ : E → ℝ} {F : E → StrongDual ℝ E} {γ : ℕ → ℝ}
    {x₁ : E} (hx₁ : x₁ ∈ Q) (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q) (k : ℕ) :
    mirrorDescentIter Q ψ F γ x₁ k ∈ Q := by
  cases k with
  | zero => exact hx₁
  | succ m =>
    cases m with
    | zero => exact hx₁
    | succ n =>
      rw [mirrorDescentIter_add_two]
      exact Optimization.bregmanProx_mem _ _ _ hQ_comp ⟨x₁, hx₁⟩ hψ_cont

/-- Step-size-weighted ergodic average `(∑ k ∈ I, (γ k) ^ (-m))⁻¹ • ∑ k ∈ I, (γ k) ^ (-m) • x k`.
-/
noncomputable def weightedAvg (I : Finset ℕ) (γ : ℕ → ℝ) (m : ℝ) (x : ℕ → E) : E :=
  (∑ k ∈ I, (γ k) ^ (-m))⁻¹ • ∑ k ∈ I, (γ k) ^ (-m) • x k

/-- Definitional unfolding of `weightedAvg`. -/
theorem weightedAvg_def (I : Finset ℕ) (γ : ℕ → ℝ) (m : ℝ) (x : ℕ → E) :
    weightedAvg I γ m x = (∑ k ∈ I, (γ k) ^ (-m))⁻¹ • ∑ k ∈ I, (γ k) ^ (-m) • x k := (rfl)

/-- On a convex set `Q`, `weightedAvg` of iterates in `Q` with positive step sizes over a
nonempty index set `I` lies in `Q`. -/
theorem weightedAvg_mem {I : Finset ℕ} (hI : I.Nonempty) {γ : ℕ → ℝ} (hγ : ∀ k ∈ I, 0 < γ k)
    (m : ℝ) {Q : Set E} (hQ : Convex ℝ Q) {x : ℕ → E} (hx : ∀ k ∈ I, x k ∈ Q) :
    weightedAvg I γ m x ∈ Q := by
  rw [weightedAvg_def]
  have hpos : ∀ k ∈ I, 0 < (γ k) ^ (-m) := fun k hk ↦ Real.rpow_pos_of_pos (hγ k hk) (-m)
  exact hQ.centerMass_mem (fun k hk ↦ (hpos k hk).le) (Finset.sum_pos hpos hI) hx

/-- Evaluation of `F x` on `weightedAvg I γ m xHat - x` whenever the total weight is nonzero. -/
theorem weightedAvg_sub_apply {I : Finset ℕ} {γ : ℕ → ℝ} {m : ℝ}
    (hsum : ∑ k ∈ I, (γ k) ^ (-m) ≠ 0) (xHat : ℕ → E) (F : E → StrongDual ℝ E) (x : E) :
    F x (weightedAvg I γ m xHat - x) =
      (∑ k ∈ I, (γ k) ^ (-m))⁻¹ * ∑ k ∈ I, (γ k) ^ (-m) * F x (xHat k - x) := by
  let S : ℝ := ∑ k ∈ I, (γ k) ^ (-m)
  have hdiff : weightedAvg I γ m xHat - x = S⁻¹ • ∑ k ∈ I, (γ k) ^ (-m) • (xHat k - x) := by
    rw [weightedAvg_def]
    have hx_eq : x = S⁻¹ • ∑ k ∈ I, (γ k) ^ (-m) • x := by
      rw [← Finset.sum_smul]
      change x = S⁻¹ • (S • x)
      rw [smul_smul, inv_mul_cancel₀ hsum, one_smul]
    nth_rw 1 [hx_eq]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (S⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm)
  rw [hdiff, map_smul, smul_eq_mul, map_sum]
  exact congrArg (S⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul])

/-- Non-adaptive time-varying step size rule `γ k = √(2σ) / (L_F √k)`. -/
noncomputable def mirrorDescentStepRule (σ L_F : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * σ) / (L_F * Real.sqrt k)

/-- Definitional unfolding of `mirrorDescentStepRule`. -/
theorem mirrorDescentStepRule_def (σ L_F : ℝ) :
    mirrorDescentStepRule σ L_F = fun k : ℕ ↦ Real.sqrt (2 * σ) / (L_F * Real.sqrt k) := (rfl)

/-- Pointwise evaluation of `mirrorDescentStepRule`. -/
@[simp]
theorem mirrorDescentStepRule_apply (σ L_F : ℝ) (k : ℕ) :
    mirrorDescentStepRule σ L_F k = Real.sqrt (2 * σ) / (L_F * Real.sqrt k) := (rfl)

/-- Positivity of `mirrorDescentStepRule σ L_F k` for `0 < σ`, `0 < L_F`, and `1 ≤ k`. -/
theorem mirrorDescentStepRule_pos {σ L_F : ℝ} (hσ : 0 < σ) (hL : 0 < L_F) {k : ℕ} (hk : 1 ≤ k) :
    0 < mirrorDescentStepRule σ L_F k := by
  have hk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  rw [mirrorDescentStepRule_apply]
  positivity

/-- Antitonicity of `mirrorDescentStepRule σ L_F` on indices `≥ 1`. -/
theorem mirrorDescentStepRule_antitone {L_F : ℝ} (σ : ℝ) (hL : 0 < L_F) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    mirrorDescentStepRule σ L_F k ≤ mirrorDescentStepRule σ L_F j := by
  have hj_pos : (0 : ℝ) < L_F * Real.sqrt j :=
    mul_pos hL (Real.sqrt_pos.mpr (by exact_mod_cast hj))
  rw [mirrorDescentStepRule_apply, mirrorDescentStepRule_apply]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hj_pos
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hjk)) hL.le)

end Algorithm

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **One-step mirror descent inequality**: for `k ≥ 1`, `0 < γ k`, and `x ∈ Q`,
`F (seq k) (seq k - x) ≤ (γ k)⁻¹ * (D_ψ(x, seq k) - D_ψ(x, seq (k + 1))) +`
`γ k / (2σ) * ‖F (seq k)‖ ^ 2`. -/
theorem mirrorDescent_one_step {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {F : E → StrongDual ℝ E} {γ : ℕ → ℝ}
    {x₁ : E} (hx₁ : x₁ ∈ Q) {k : ℕ} (hγ : 0 < γ k) (hk : 1 ≤ k) {x : E} (hx : x ∈ Q) :
    let seq := mirrorDescentIter Q ψ F γ x₁
    F (seq k) (seq k - x) ≤
      (γ k)⁻¹ * (bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))) +
        γ k / (2 * σ) * ‖F (seq k)‖ ^ 2 := by
  intro seq
  have hk0 := mirrorDescentIter_mem (F := F) (γ := γ) hx₁ hQ_comp hψ_cont k
  have hk1 := mirrorDescentIter_mem (F := F) (γ := γ) hx₁ hQ_comp hψ_cont (k + 1)
  have hmin :
      IsMinOn (Optimization.bregmanProxObj ψ (F (seq k)) (1 / γ k) (seq k)) Q (seq (k + 1)) := by
    change IsMinOn (Optimization.bregmanProxObj ψ (F (seq k)) (1 / γ k) (seq k)) Q
      (mirrorDescentIter Q ψ F γ x₁ (k + 1))
    rw [mirrorDescentIter_succ Q ψ F γ x₁ hk]
    exact Optimization.isMinOn_bregmanProx _ _ _ hQ_comp ⟨x₁, hx₁⟩ hψ_cont
  have hstep := Optimization.bregman_prox_mirror_step_le hψ_sc hσ (one_div_pos.mpr hγ)
    hk1 hk0 hx hmin (hψ_diff _ hk1) (hψ_diff _ hk0)
  have h2 : ‖F (seq k)‖ ^ 2 / (2 * σ * (γ k)⁻¹) = γ k / (2 * σ) * ‖F (seq k)‖ ^ 2 := by
    have hγ0 : γ k ≠ 0 := hγ.ne'
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp
  rwa [one_div, h2] at hstep

/-- **Main mirror descent inequality** (`theo_main_ineq_mirror_desc`): for a continuous,
`δ`-monotone operator `F` on compact `Q` with `σ`-strongly convex prox-function `ψ` whose Bregman
divergence is bounded by `R` on `Q`, non-increasing positive step sizes `γ`, and `m ≥ -1`,
`Gap(weightedAvg (Icc 1 N) γ m seq)` obeys the weighted step-size bound. -/
theorem mirrorDescent_main_ineq {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {F : E → StrongDual ℝ E}
    (hF_cont : ContinuousOn F Q) {δ : ℝ} (hF_mono : IsDeltaMonotoneOn Q δ F) {x₁ : E}
    (hx₁ : x₁ ∈ Q) {N : ℕ} {γ : ℕ → ℝ} (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k)
    (hγ_anti : ∀ k ∈ Finset.Icc 1 (N - 1), γ (k + 1) ≤ γ k) {m : ℝ} (hm : -1 ≤ m)
    (hN : 1 ≤ N) :
    let seq := mirrorDescentIter Q ψ F γ x₁
    restrictedGap Q F (weightedAvg (Finset.Icc 1 N) γ m seq) ≤
      (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ *
          (R / (γ N) ^ (m + 1) +
            (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1)) +
        δ := by
  intro seq
  have hI_ne : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  let S : ℝ := ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k hk ↦ Real.rpow_pos_of_pos (hγ_pos k hk) (-m)) hI_ne
  rw [restrictedGap_le_iff hQ_comp ⟨x₁, hx₁⟩ hF_cont]
  intro x hx
  have hseq_mem : ∀ k : ℕ, seq k ∈ Q := mirrorDescentIter_mem hx₁ hQ_comp hψ_cont
  have hterm :
      ∀ k ∈ Finset.Icc 1 N,
        (γ k) ^ (-m) * F x (seq k - x) ≤
          (γ k) ^ (-(m + 1)) *
              (bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))) +
            (2 * σ)⁻¹ * (‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1)) +
            (γ k) ^ (-m) * δ := by
    intro k hk
    have hγk : 0 < γ k := hγ_pos k hk
    have h1 := mirrorDescent_one_step (F := F) hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁ hγk
      (Finset.mem_Icc.mp hk).1 hx
    have h2 : F x (seq k - x) - δ ≤ F (seq k) (seq k - x) := hF_mono.sub_le hx (hseq_mem k)
    have h3 :
        F x (seq k - x) ≤
          (γ k)⁻¹ * (bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))) +
            γ k / (2 * σ) * ‖F (seq k)‖ ^ 2 + δ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hγk (-m)).le
    have hw_inv : (γ k) ^ (-m) * (γ k)⁻¹ = (γ k) ^ (-(m + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hγk]; congr 1; ring
    have hw_quad :
        (γ k) ^ (-m) * (γ k / (2 * σ) * ‖F (seq k)‖ ^ 2) =
          (2 * σ)⁻¹ * (‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1)) := by
      have hpow : (γ k) ^ (-m) * γ k = (γ k) ^ (-(m - 1)) := by
        nth_rw 2 [← Real.rpow_one (γ k)]; rw [← Real.rpow_add hγk]; congr 1; ring
      calc
        (γ k) ^ (-m) * (γ k / (2 * σ) * ‖F (seq k)‖ ^ 2)
            = (2 * σ)⁻¹ * (‖F (seq k)‖ ^ 2 * ((γ k) ^ (-m) * γ k)) := by ring
        _ = (2 * σ)⁻¹ * (‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1)) := by
            rw [hpow, Real.rpow_neg hγk.le, div_eq_mul_inv]
    rw [mul_add, mul_add, ← mul_assoc, hw_inv, hw_quad] at hmul
    exact hmul
  have htel :
      ∑ k ∈ Finset.Icc 1 N,
          (γ k) ^ (-(m + 1)) *
            (bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))) ≤
        R / (γ N) ^ (m + 1) := by
    cases N with
    | zero => omega
    | succ n =>
      let A : ℕ → ℝ := fun t ↦ (γ (t + 1)) ^ (-(m + 1))
      let B : ℕ → ℝ := fun t ↦ bregmanDivergence ψ x (seq (t + 1))
      have hA_nonneg : 0 ≤ A 0 :=
        Real.rpow_nonneg (hγ_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩)).le _
      have hA_mono : ∀ i < n, A i ≤ A (i + 1) := by
        intro i hi
        have hanti := hγ_anti (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hpos_i1 : 0 < γ (i + 2) := hγ_pos (i + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        dsimp [A]
        rw [Real.rpow_neg (hpos_i1.le.trans hanti), Real.rpow_neg hpos_i1.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos_i1 _)
          (Real.rpow_le_rpow hpos_i1.le hanti (by linarith))
      have hB_last : 0 ≤ B (n + 1) := by
        have hqb := bregmanDivergence_ge_strongConvex hψ_sc hx (hseq_mem (n + 2))
          (hψ_diff _ (hseq_mem (n + 2)))
        exact (by positivity : 0 ≤ σ / 2 * ‖seq (n + 2) - x‖ ^ 2).trans hqb
      have habel := Optimization.sum_mul_sub_le_mul_of_bdd hA_nonneg hA_mono hB_last
        (fun t _ ↦ hR_bd x hx (seq (t + 1)) (hseq_mem (t + 1)))
      have hsum_eq :
          ∑ k ∈ Finset.Icc 1 (n + 1),
              (γ k) ^ (-(m + 1)) *
                (bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))) =
            ∑ t ∈ Finset.range (n + 1), A t * (B t - B (t + 1)) := by
        have hIcc : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range]
        simp only [A, B, add_comm 1, add_assoc]
        rfl
      have hrhs : A n * R = R / (γ (n + 1)) ^ (m + 1) := by
        dsimp [A]
        rw [Real.rpow_neg (hγ_pos (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le,
          div_eq_mul_inv, mul_comm]
      rw [hsum_eq, ← hrhs]
      exact habel
  have hsum_le := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_le
  have htot :
      ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) * F x (seq k - x) ≤
        R / (γ N) ^ (m + 1) +
          (2 * σ)⁻¹ * (∑ k ∈ Finset.Icc 1 N, ‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1)) +
          S * δ := by
    linarith [hsum_le, htel]
  rw [weightedAvg_sub_apply hS_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hS_pos.le)
  have hcancel : S⁻¹ * (S * δ) = δ := inv_mul_cancel_left₀ hS_pos.ne' δ
  rw [mul_add, hcancel] at hmul
  exact hmul

/-- Membership of the weighted mirror descent output in `Q` for `1 ≤ N` and positive step sizes.
-/
theorem weightedAvg_mirrorDescentIter_mem {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ)
    {F : E → StrongDual ℝ E} {x₁ : E} (hx₁ : x₁ ∈ Q) {N : ℕ} {γ : ℕ → ℝ}
    (hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < γ k) (m : ℝ) (hN : 1 ≤ N) :
    weightedAvg (Finset.Icc 1 N) γ m (mirrorDescentIter Q ψ F γ x₁) ∈ Q :=
  weightedAvg_mem ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ hγ_pos m hψ_sc.1
    fun k _ ↦ mirrorDescentIter_mem hx₁ hQ_comp hψ_cont k

end MainTheorem

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma mirrorDescent_stepRule_rpow_ineq {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {F : E → StrongDual ℝ E}
    (hF_cont : ContinuousOn F Q) {δ : ℝ} (hF_mono : IsDeltaMonotoneOn Q δ F) {L_F : ℝ}
    (hL : 0 < L_F) (hF_bdd : IsBoundedOpOn Q L_F F) {x₁ : E} (hx₁ : x₁ ∈ Q) {m : ℝ}
    (hm : -1 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    let γ := mirrorDescentStepRule σ L_F
    let seq := mirrorDescentIter Q ψ F γ x₁
    restrictedGap Q F (weightedAvg (Finset.Icc 1 N) γ m seq) ≤
      L_F / Real.sqrt (2 * σ) * (∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m)⁻¹ *
          (R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) +
        δ := by
  intro γ seq
  have hmain := mirrorDescent_main_ineq hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hF_cont hF_mono hx₁
    (fun _ hk ↦ mirrorDescentStepRule_pos hσ hL (Finset.mem_Icc.mp hk).1)
    (fun k hk ↦ mirrorDescentStepRule_antitone σ hL (Finset.mem_Icc.mp hk).1 (Nat.le_succ k))
    hm hN
  dsimp only at hmain
  let c : ℝ := Real.sqrt (2 * σ) / L_F
  have hc_pos : 0 < c := by positivity
  have hc_inv : c⁻¹ = c ^ (-1 : ℝ) := (Real.rpow_neg_one c).symm
  have hγ_rpow :
      ∀ {k : ℕ} (hk : 1 ≤ k) (p : ℝ), (γ k) ^ (-p) = c ^ (-p) * (Real.sqrt k) ^ p := by
    intro k hk p
    have hsk_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have hγ_eq : γ k = c * (Real.sqrt k)⁻¹ := by
      dsimp [γ, c]
      rw [mirrorDescentStepRule_apply, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [hγ_eq, Real.mul_rpow hc_pos.le (inv_nonneg.mpr hsk_pos.le), ← Real.rpow_neg_one,
      ← Real.rpow_mul hsk_pos.le, neg_one_mul, neg_neg]
  have hden_eq :
      ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) =
        c ^ (-m) * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ hγ_rpow (Finset.mem_Icc.mp hk).1 m
  have hR_eq :
      R / (γ N) ^ (m + 1) = c ^ (-m) * (c⁻¹ * (R * (Real.sqrt N) ^ (m + 1))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (mirrorDescentStepRule_pos hσ hL hN).le,
      hγ_rpow hN (m + 1)]
    have hc_add : c ^ (-(m + 1)) = c ^ (-m) * c⁻¹ := by
      rw [hc_inv, ← Real.rpow_add hc_pos]; congr 1; ring
    rw [hc_add]; ring
  have hquad_le :
      (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1) ≤
        c ^ (-m) * (c⁻¹ * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) := by
    have hcoef : (2 * σ)⁻¹ * L_F ^ 2 * c ^ (-(m - 1)) = c ^ (-m) * c⁻¹ := by
      have hc2 : (2 * σ)⁻¹ * L_F ^ 2 = c ^ (-2 : ℝ) := by
        have hsq : Real.sqrt (2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt (by positivity)
        rw [Real.rpow_neg hc_pos.le, Real.rpow_two]
        dsimp [c]; rw [div_pow, hsq, inv_div, div_eq_mul_inv, mul_comm]
      rw [hc2, hc_inv, ← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos]; congr 1; ring
    have hterm :
        ∀ k ∈ Finset.Icc 1 N,
          (2 * σ)⁻¹ * (‖F (seq k)‖ ^ 2 / (γ k) ^ (m - 1)) ≤
            c ^ (-m) * c⁻¹ * (Real.sqrt k) ^ (m - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hFn_sq : ‖F (seq k)‖ ^ 2 ≤ L_F ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (F (seq k)), hL])
          (hF_bdd.norm_le (mirrorDescentIter_mem hx₁ hQ_comp hψ_cont k))
      rw [div_eq_mul_inv, ← Real.rpow_neg (mirrorDescentStepRule_pos hσ hL hk1).le,
        hγ_rpow hk1 (m - 1)]
      calc
        (2 * σ)⁻¹ * (‖F (seq k)‖ ^ 2 * (c ^ (-(m - 1)) * (Real.sqrt k) ^ (m - 1)))
            ≤ (2 * σ)⁻¹ * (L_F ^ 2 * (c ^ (-(m - 1)) * (Real.sqrt k) ^ (m - 1))) := by gcongr
        _ = c ^ (-m) * c⁻¹ * (Real.sqrt k) ^ (m - 1) := by rw [← hcoef]; ring
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, mul_assoc])
  have hden_pos : 0 < ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) :=
    Finset.sum_pos
      (fun k hk ↦
        Real.rpow_pos_of_pos (mirrorDescentStepRule_pos hσ hL (Finset.mem_Icc.mp hk).1) _)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hmul :=
    mul_le_mul_of_nonneg_left (add_le_add hR_eq.le hquad_le) (inv_nonneg.mpr hden_pos.le)
  have hcm0 : c ^ (-m) ≠ 0 := (Real.rpow_pos_of_pos hc_pos (-m)).ne'
  have heq :
      (∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m))⁻¹ *
          (c ^ (-m) * (c⁻¹ * (R * (Real.sqrt N) ^ (m + 1))) +
            c ^ (-m) * (c⁻¹ * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1))) =
        L_F / Real.sqrt (2 * σ) * (∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m)⁻¹ *
          (R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) := by
    rw [hden_eq, mul_inv, ← mul_add, ← mul_add]
    have hc_eq : c⁻¹ = L_F / Real.sqrt (2 * σ) := inv_div _ _
    rw [← hc_eq]
    calc
      (c ^ (-m))⁻¹ * (∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m)⁻¹ *
          (c ^ (-m) * (c⁻¹ * (R * (Real.sqrt N) ^ (m + 1) +
            ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1))))
          = ((c ^ (-m))⁻¹ * c ^ (-m)) * (c⁻¹ * (∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m)⁻¹ *
              (R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1))) := by
            ring
      _ = c⁻¹ * (∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m)⁻¹ *
            (R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) := by
          rw [inv_mul_cancel₀ hcm0, one_mul]
  linarith [hmain, hmul, heq]

/-- **Suboptimal convergence rate for `m = -1`** (`corollary_mirror_m_minus1`): with
`γ k = √(2σ) / (L_F √k)`, `Gap(xHat) ≤ L_F (1 + R + log N) / √σ * (√N)⁻¹ + δ`. -/
theorem corollary_mirror_m_minus1 {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {F : E → StrongDual ℝ E}
    (hF_cont : ContinuousOn F Q) {δ : ℝ} (hF_mono : IsDeltaMonotoneOn Q δ F) {L_F : ℝ}
    (hL : 0 < L_F) (hF_bdd : IsBoundedOpOn Q L_F F) {x₁ : E} (hx₁ : x₁ ∈ Q) {N : ℕ}
    (hN : 1 ≤ N) :
    let γ := mirrorDescentStepRule σ L_F
    let seq := mirrorDescentIter Q ψ F γ x₁
    restrictedGap Q F (weightedAvg (Finset.Icc 1 N) γ (-1) seq) ≤
      L_F * (1 + R + Real.log N) / Real.sqrt σ * (Real.sqrt N)⁻¹ + δ := by
  intro γ seq
  have hR_nonneg : 0 ≤ R := by simpa [bregmanDivergence_self] using hR_bd x₁ hx₁ x₁ hx₁
  have hbase := mirrorDescent_stepRule_rpow_ineq hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hF_cont
    hF_mono hL hF_bdd hx₁ (le_rfl : (-1 : ℝ) ≤ -1) hN
  dsimp only at hbase
  have hsN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hden_eq : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (-1 : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ ↦ Real.rpow_neg_one _
  have hnum_eq :
      R * (Real.sqrt N) ^ ((-1 : ℝ) + 1) +
          ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ ((-1 : ℝ) - 1) =
        R + ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
    rw [neg_add_cancel, Real.rpow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num,
      Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hden_lb : Real.sqrt N / Real.sqrt 2 ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ := by
    rw [div_le_iff₀ hs2_pos]
    nlinarith [sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one hN,
      two_mul_sqrt_sub_le_sum_inv_sqrt N, hs2_pos]
  have hnum_ub : R + ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + R + Real.log N := by
    linarith [sum_Icc_inv_le_one_add_log N]
  have hprod := mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_anti₀ (div_pos hsN_pos hs2_pos) hden_lb) hnum_ub
      (add_nonneg hR_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity))
      (inv_nonneg.mpr (div_pos hsN_pos hs2_pos).le))
    (by positivity : 0 ≤ L_F / Real.sqrt (2 * σ))
  have hrhs_eq :
      L_F / Real.sqrt (2 * σ) * ((Real.sqrt N / Real.sqrt 2)⁻¹ * (1 + R + Real.log N)) =
        L_F * (1 + R + Real.log N) / Real.sqrt σ * (Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_mul zero_le_two σ]
    have hs2 := hs2_pos.ne'; have hsσ := (Real.sqrt_pos.mpr hσ).ne'; have hsN := hsN_pos.ne'
    field_simp
  rw [hden_eq, hnum_eq] at hbase
  linarith [hbase, hprod, hrhs_eq]

/-- **Optimal convergence rate for `m = 0`** (`corollary_mirror_m_0`): with
`γ k = √(2σ) / (L_F √k)`, `Gap(xBar) ≤ L_F (2 + R) / √(2σ) * (√N)⁻¹ + δ`. -/
theorem corollary_mirror_m_0 {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {F : E → StrongDual ℝ E}
    (hF_cont : ContinuousOn F Q) {δ : ℝ} (hF_mono : IsDeltaMonotoneOn Q δ F) {L_F : ℝ}
    (hL : 0 < L_F) (hF_bdd : IsBoundedOpOn Q L_F F) {x₁ : E} (hx₁ : x₁ ∈ Q) {N : ℕ}
    (hN : 1 ≤ N) :
    let γ := mirrorDescentStepRule σ L_F
    let seq := mirrorDescentIter Q ψ F γ x₁
    restrictedGap Q F (weightedAvg (Finset.Icc 1 N) γ 0 seq) ≤
      L_F * (2 + R) / Real.sqrt (2 * σ) * (Real.sqrt N)⁻¹ + δ := by
  intro γ seq
  have hbase := mirrorDescent_stepRule_rpow_ineq hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hF_cont
    hF_mono hL hF_bdd hx₁ (by norm_num : (-1 : ℝ) ≤ 0) hN
  dsimp only at hbase
  have hden_eq : ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (0 : ℝ) = N := by
    simp [Real.rpow_zero, Finset.sum_const, Nat.card_Icc]
  have hnum_eq : R * (Real.sqrt N) ^ ((0 : ℝ) + 1) +
      ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ ((0 : ℝ) - 1) =
      R * Real.sqrt N + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ := by
    rw [zero_add, Real.rpow_one, zero_sub]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Real.rpow_neg_one _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hnum_ub :
      R * Real.sqrt N + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k)⁻¹ ≤ (2 + R) * Real.sqrt N := by
    linarith [sum_inv_sqrt_le_two_mul_sqrt N]
  have hprod := mul_le_mul_of_nonneg_left hnum_ub
    (by positivity : 0 ≤ L_F / Real.sqrt (2 * σ) * (N : ℝ)⁻¹)
  have hrhs_eq : L_F / Real.sqrt (2 * σ) * (N : ℝ)⁻¹ * ((2 + R) * Real.sqrt N) =
      L_F * (2 + R) / Real.sqrt (2 * σ) * (Real.sqrt N)⁻¹ := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
    have hsN := hsN_pos.ne'; have hN0 := hN_pos.ne'
    field_simp; rw [hsq]; ring
  rw [hden_eq, hnum_eq] at hbase
  linarith [hbase, hprod, hrhs_eq]

/-- **Optimal convergence rate for `m ≥ 1`** (`corollary_mirror_m_all`): with
`γ k = √(2σ) / (L_F √k)`, `Gap(xHat) ≤ L_F (m + 2) (1 + R) / (2 √(2σ)) * (√N)⁻¹ + δ`. -/
theorem corollary_mirror_m_all {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {F : E → StrongDual ℝ E}
    (hF_cont : ContinuousOn F Q) {δ : ℝ} (hF_mono : IsDeltaMonotoneOn Q δ F) {L_F : ℝ}
    (hL : 0 < L_F) (hF_bdd : IsBoundedOpOn Q L_F F) {x₁ : E} (hx₁ : x₁ ∈ Q) {m : ℝ}
    (hm : 1 ≤ m) {N : ℕ} (hN : 1 ≤ N) :
    let γ := mirrorDescentStepRule σ L_F
    let seq := mirrorDescentIter Q ψ F γ x₁
    restrictedGap Q F (weightedAvg (Finset.Icc 1 N) γ m seq) ≤
      L_F * (m + 2) * (1 + R) / (2 * Real.sqrt (2 * σ)) * (Real.sqrt N)⁻¹ + δ := by
  intro γ seq
  have hR_nonneg : 0 ≤ R := by simpa [bregmanDivergence_self] using hR_bd x₁ hx₁ x₁ hx₁
  have hbase := mirrorDescent_stepRule_rpow_ineq hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hF_cont
    hF_mono hL hF_bdd hx₁ (by linarith : -1 ≤ m) hN
  dsimp only at hbase
  have hsN_pos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hden_lb_pos : 0 < 2 * (Real.sqrt N) ^ (m + 2) / (m + 2) := by positivity
  have hden_lb := two_div_add_two_mul_rpow_le_sum_sqrt_rpow (by linarith : 0 ≤ m) N
  have hnum_ub : R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤
      (1 + R) * (Real.sqrt N) ^ (m + 1) := by linarith [sum_sqrt_rpow_sub_one_le hm hN]
  have hprod := mul_le_mul_of_nonneg_left
    (mul_le_mul (inv_anti₀ hden_lb_pos hden_lb) hnum_ub
      (add_nonneg (mul_nonneg hR_nonneg (Real.rpow_nonneg hsN_pos.le _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      (inv_nonneg.mpr hden_lb_pos.le))
    (by positivity : 0 ≤ L_F / Real.sqrt (2 * σ))
  have hrhs_eq :
      L_F / Real.sqrt (2 * σ) *
          ((2 * (Real.sqrt N) ^ (m + 2) / (m + 2))⁻¹ * ((1 + R) * (Real.sqrt N) ^ (m + 1))) =
        L_F * (m + 2) * (1 + R) / (2 * Real.sqrt (2 * σ)) * (Real.sqrt N)⁻¹ := by
    have hpowN : (Real.sqrt N) ^ (m + 2) = (Real.sqrt N) ^ (m + 1) * Real.sqrt N := by
      calc
        (Real.sqrt N) ^ (m + 2) = (Real.sqrt N) ^ ((m + 1) + 1) := by ring_nf
        _ = (Real.sqrt N) ^ (m + 1) * (Real.sqrt N) ^ (1 : ℝ) := Real.rpow_add hsN_pos _ _
        _ = (Real.sqrt N) ^ (m + 1) * Real.sqrt N := by rw [Real.rpow_one]
    have hpm1 := (Real.rpow_pos_of_pos hsN_pos (m + 1)).ne'
    have hsN := hsN_pos.ne'; have hm2 : m + 2 ≠ 0 := by linarith
    have hs2σ := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)).ne'
    rw [hpowN]; field_simp
  linarith [hbase, hprod, hrhs_eq]

end Corollaries

section Witness

/-- Skew-symmetric planar `π / 2`-rotation operator `x ↦ ⟪(x 1, -x 0), ·⟫` on
`EuclideanSpace ℝ (Fin 2)` used for the joint non-vacuity witness. -/
noncomputable def planarRotDual :
    EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun x ↦
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, -x 0])

/-- Definitional unfolding of `planarRotDual`. -/
theorem planarRotDual_def :
    planarRotDual = fun x ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, -x 0]) := (rfl)

/-- Pointwise evaluation of `planarRotDual`. -/
@[simp]
theorem planarRotDual_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    planarRotDual x y = x 1 * y 0 - x 0 * y 1 := by
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, -x 0]) y = _
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [EuclideanSpace.equiv, RCLike.inner_apply, conj_trivial]
  ring

/-- **Joint non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with `Q = closedBall 0 1`,
`ψ z = (1 / 2) * ‖z‖ ^ 2`, `σ = 1`, `R = 2`, `F = planarRotDual`, `L_F = 1`, `δ = 0`,
`x₁ = (1, 0)`, `m = 1`, and `N = 2`, every hypothesis of `mirrorDescent_main_ineq` and
`corollary_mirror_m_all` holds jointly with `F x₁ ≠ 0`, yielding `xHat ∈ Q`, the general
gap bound, and `restrictedGap Q F xHat ≤ 9 / 4`. -/
theorem mirrorDescent_joint_nonvacuity_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let F := planarRotDual
    let γ := mirrorDescentStepRule 1 1
    let x₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let seq := mirrorDescentIter Q ψ F γ x₁
    let xHat := weightedAvg (Finset.Icc 1 2) γ 1 seq
    IsCompact Q ∧ Q.Nonempty ∧ Convex ℝ Q ∧ ContinuousOn ψ Q ∧
      StrongConvexOn Q 1 ψ ∧ (0 : ℝ) < 1 ∧ (∀ z ∈ Q, DifferentiableAt ℝ ψ z) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ 2) ∧
      ContinuousOn F Q ∧ IsDeltaMonotoneOn Q 0 F ∧ IsBoundedOpOn Q 1 F ∧
      x₁ ∈ Q ∧ F x₁ ≠ 0 ∧ (∀ k ∈ Finset.Icc 1 2, 0 < γ k) ∧
      (∀ k ∈ Finset.Icc 1 (2 - 1), γ (k + 1) ≤ γ k) ∧ xHat ∈ Q ∧
      restrictedGap Q F xHat ≤
        (∑ k ∈ Finset.Icc 1 2, (γ k) ^ (-(1 : ℝ)))⁻¹ *
          (2 / (γ 2) ^ ((1 : ℝ) + 1) +
            (2 * (1 : ℝ))⁻¹ *
              ∑ k ∈ Finset.Icc 1 2, ‖F (seq k)‖ ^ 2 / (γ k) ^ ((1 : ℝ) - 1)) + 0 ∧
      restrictedGap Q F xHat ≤ 9 / 4 := by
  intro Q ψ F γ x₁ seq xHat
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hQ_conv : Convex ℝ Q := convex_closedBall 0 1
  have hψ_cont : ContinuousOn ψ Q := (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hψ_sc : StrongConvexOn Q 1 ψ := Optimization.strongConvexOn_half_norm_sq hQ_conv
  have hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z := fun z _ ↦
    (hasFDerivAt_half_norm_sq z).differentiableAt
  have hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ 2 := by
    intro x hx y hy
    rw [bregmanDivergence_half_norm_sq]
    have hx_le : ‖x‖ ≤ 1 := by simpa [Q, dist_zero_right] using hx
    have hy_le : ‖y‖ ≤ 1 := by simpa [Q, dist_zero_right] using hy
    have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
    nlinarith [norm_nonneg (x - y)]
  have hF_norm : ∀ x : EuclideanSpace ℝ (Fin 2), ‖F x‖ = ‖x‖ := by
    intro x
    dsimp [F, planarRotDual]
    rw [LinearIsometryEquiv.norm_map]
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [EuclideanSpace.equiv]
    ring
  have hF_cont : ContinuousOn F Q := by
    have hvec : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, -x 0] := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.neg
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).continuous.comp
      hvec).continuousOn
  have hF_mono : IsDeltaMonotoneOn Q 0 F := by
    rw [isDeltaMonotoneOn_iff]
    intro x _ y _
    simp only [neg_zero, sub_apply, F, planarRotDual_apply, PiLp.sub_apply]
    linarith
  have hF_bdd : IsBoundedOpOn Q 1 F := by
    rw [isBoundedOpOn_iff]
    intro x hx
    rw [hF_norm x]
    simpa [Q, dist_zero_right] using hx
  have hx₁_norm : ‖x₁‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    simp [x₁, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hx₁_mem : x₁ ∈ Q := by simp [Q, Metric.mem_closedBall, dist_zero_right, hx₁_norm]
  have hFx₁_ne : F x₁ ≠ 0 := fun h0 ↦ by
    have hn : ‖F x₁‖ = 0 := by rw [h0, norm_zero]
    rw [hF_norm, hx₁_norm] at hn
    norm_num at hn
  have hγ_pos : ∀ k ∈ Finset.Icc 1 2, 0 < γ k := fun k hk ↦
    mirrorDescentStepRule_pos zero_lt_one zero_lt_one (Finset.mem_Icc.mp hk).1
  have hγ_anti : ∀ k ∈ Finset.Icc 1 (2 - 1), γ (k + 1) ≤ γ k := fun k hk ↦
    mirrorDescentStepRule_antitone 1 zero_lt_one (Finset.mem_Icc.mp hk).1 (Nat.le_succ k)
  have hxHat_mem : xHat ∈ Q :=
    weightedAvg_mirrorDescentIter_mem hQ_comp hψ_cont hψ_sc hx₁_mem hγ_pos 1 (by decide)
  have hmain := mirrorDescent_main_ineq hQ_comp hψ_cont hψ_sc zero_lt_one hψ_diff hR_bd hF_cont
    hF_mono hx₁_mem hγ_pos hγ_anti (by norm_num : (-1 : ℝ) ≤ 1) (by decide : 1 ≤ 2)
  have hcor := corollary_mirror_m_all hQ_comp hψ_cont hψ_sc zero_lt_one hψ_diff hR_bd hF_cont
    hF_mono zero_lt_one hF_bdd hx₁_mem (le_rfl : (1 : ℝ) ≤ 1) (by decide : 1 ≤ 2)
  have hval :
      (1 : ℝ) * (1 + 2) * (1 + 2) / (2 * Real.sqrt (2 * 1)) * (Real.sqrt (2 : ℕ))⁻¹ + 0 =
        9 / 4 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    norm_num; field_simp; rw [hsq]; ring
  rw [hval] at hcor
  exact ⟨hQ_comp, ⟨x₁, hx₁_mem⟩, hQ_conv, hψ_cont, hψ_sc, zero_lt_one, hψ_diff, hR_bd,
    hF_cont, hF_mono, hF_bdd, hx₁_mem, hFx₁_ne, hγ_pos, hγ_anti, hxHat_mem, hmain, hcor⟩

end Witness

end Papers.arxiv_2501_04034
