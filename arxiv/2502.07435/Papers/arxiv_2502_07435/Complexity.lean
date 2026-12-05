module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothé Taminiau, Estelle Massart, Geovani
   Nunes Grapiglia, "Enhancing finite-difference based derivative-free optimization methods with
   machine learning", arXiv:2502.07435, https://arxiv.org/abs/2502.07435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07435.SmoothnessBounds

import PaperLib.Optimization.FirstOrder.Zoutendijk
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Termination and Worst-Case Oracle Complexity of the Surrogate Framework

Formalization of Section 2 (`\label{algorithm3}`, Lemma 2.1, Lemma 2.3 `\label{lem:3}`, Theorem
2.4 `\label{thm:1}`, and the surrogate gain
bounds at `preprint.tex:496-508`) from Taminiau, Massart, and Grapiglia (2025),
*Enhancing finite-difference-based derivative-free optimization methods with machine learning*
(`arXiv:2502.07435`).

## Main declarations

- `Papers.arxiv_2502_07435.surrogateArmijoCond_of_le_pow_mul`,
  `Papers.arxiv_2502_07435.exists_surrogateArmijoCond`,
  `Papers.arxiv_2502_07435.surrogateBacktrackExp_spec`: finite termination of the surrogate
  Armijo backtracking line search whenever `m` has `L_m`-Lipschitz gradient and `ρ < 1`.
- `Papers.arxiv_2502_07435.surrogateIter_step_decrease`,
  `Papers.arxiv_2502_07435.surrogateIter_cumulative_decrease`,
  `Papers.arxiv_2502_07435.exists_surrogateStopsAt`,
  `Papers.arxiv_2502_07435.surrogateRun_decrease`: per-step and telescopic function decrease
  and finite termination of `Surrogate` (Lemma 2.1).
- `Papers.arxiv_2502_07435.alg4Iterate`,
  `Papers.arxiv_2502_07435.alg5State_eq_alg4Iterate_of_zero_model`: exact reduction of
  Algorithm 5 with the zero surrogate model to the Base Method.
- `Papers.arxiv_2502_07435.lemma_2_2`: packaged Lemma 2.2.
- `Papers.arxiv_2502_07435.alg5State_outer_decrease`,
  `Papers.arxiv_2502_07435.exists_alg5State_grad_le`,
  `Papers.arxiv_2502_07435.stoppingIter_spec`,
  `Papers.arxiv_2502_07435.alg5State_stoppingIter_bound`: outer iteration complexity bound
  `T(ε)`.
- `Papers.arxiv_2502_07435.alg5State_evalCount_bound`: worst-case function-evaluation
  complexity bound `FE(ε)`.
- `Papers.arxiv_2502_07435.surrogateGain_antitone`,
  `Papers.arxiv_2502_07435.surrogateGain_lt_one`,
  `Papers.arxiv_2502_07435.surrogateGain_le_of_ge_dim`,
  `Papers.arxiv_2502_07435.alg5State_evalCount_bound_of_ge_dim`,
  `Papers.arxiv_2502_07435.printed_eq506_counterexample`: surrogate gain properties, the
  corrected dimension-independent rate when `S(T(ε)) ≥ n`, and a concrete counterexample to the
  printed `ε^2` exponent at `preprint.tex:506`.

## Source correspondence

- `preprint.tex:224-300` (`\label{algorithm3}`, Lemma 2.1): Armijo
  backtracking, per-step and cumulative decrease, and finite termination of `Surrogate`.
- `preprint.tex:304-414`:
  recovery of the Base Method under the zero surrogate and packaged Lemma 2.2.
- `preprint.tex:416-508`: outer iteration bound, evaluation
  complexity bound, and surrogate gain analysis.

## Formalization Notes

- At `preprint.tex:506`, substituting `η(S(T(ε))) ≤ 3 / (2(n + 1))` into `\eqref{eq:5}` prints
  `ε^2` instead of `ε^{-2}` in the leading complexity term. `printed_eq506_counterexample`
  refutes the printed inequality on an explicit `n = 1` quadratic instance, and
  `alg5State_evalCount_bound_of_ge_dim` establishes the corrected bound with `ε^{-2}`.
-/

public section

namespace Papers.arxiv_2502_07435

open scoped InnerProductSpace NNReal

/-! ### Armijo Backtracking and Termination of `Surrogate` (Lemma 2.1) -/

/-- Sufficient condition `(L_m) / (2(1 - ρ)) ≤ 2^ℓ Lₜ` ensuring that backtracking exponent `ℓ`
satisfies the surrogate Armijo condition `SurrogateArmijoCond m ρ Lₜ vₜ ℓ` in Step 2 of
`Surrogate`. -/
theorem surrogateArmijoCond_of_le_pow_mul {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℝ} {L_m : ℝ≥0}
    (hm : HasLipschitzGradient m L_m) {ρ Lₜ : ℝ} (hρ : ρ < 1) (hLₜ : 0 < Lₜ)
    (vₜ : EuclideanSpace ℝ (Fin n)) {ℓ : ℕ}
    (hℓ : (L_m : ℝ) / (2 * (1 - ρ)) ≤ (2 : ℝ) ^ ℓ * Lₜ) :
    SurrogateArmijoCond m ρ Lₜ vₜ ℓ := by
  rw [surrogateArmijoCond_iff]
  set α_inv := (2 : ℝ) ^ ℓ * Lₜ
  set α := 1 / α_inv
  set g := gradient m vₜ
  set y := vₜ - α • g
  have hα_inv_pos : 0 < α_inv := by positivity
  have hα_pos : 0 < α := by positivity
  have hLm_le : (L_m : ℝ) ≤ 2 * (1 - ρ) * α_inv := by
    have h1 := (div_le_iff₀ (by linarith : 0 < 2 * (1 - ρ))).mp hℓ; linarith
  have hLmα_le : (L_m : ℝ) * α ≤ 2 * (1 - ρ) := by
    rw [show (L_m : ℝ) * α = (L_m : ℝ) / α_inv by simp [α, div_eq_mul_inv]]
    exact (div_le_iff₀ hα_inv_pos).mpr hLm_le
  have hdesc := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn convex_univ
    (fun z _ ↦ ((hasLipschitzGradient_iff m L_m).mp hm).1 z)
    (fun u _ v _ ↦ by
      simpa [dist_eq_norm] using ((hasLipschitzGradient_iff m L_m).mp hm).2.dist_le_mul u v)
    (Set.mem_univ vₜ) (Set.mem_univ y)
  have hyv : y - vₜ = (-α) • g := by simp [y, sub_eq_add_neg, neg_smul, add_comm]
  have hinner_yv : ⟪g, y - vₜ⟫_ℝ = -α * ‖g‖ ^ 2 := by
    rw [hyv, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_yv_sq : ‖y - vₜ‖ ^ 2 = α ^ 2 * ‖g‖ ^ 2 := by
    rw [hyv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]; ring
  rw [hinner_yv, hnorm_yv_sq] at hdesc
  have hquad : ((L_m : ℝ) / 2) * (α ^ 2 * ‖g‖ ^ 2) ≤ (1 - ρ) * α * ‖g‖ ^ 2 := by
    calc ((L_m : ℝ) / 2) * (α ^ 2 * ‖g‖ ^ 2)
        = ((L_m : ℝ) * α) * ((1 / 2 : ℝ) * α * ‖g‖ ^ 2) := by ring
      _ ≤ (2 * (1 - ρ)) * ((1 / 2 : ℝ) * α * ‖g‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hLmα_le (by positivity)
      _ = (1 - ρ) * α * ‖g‖ ^ 2 := by ring
  rw [ge_iff_le, show ρ * α * ‖g‖ ^ 2 = α * ‖g‖ ^ 2 - (1 - ρ) * α * ‖g‖ ^ 2 by ring]
  linarith

/-- Existence of an Armijo backtracking exponent `ℓ` in Step 2 of `Surrogate`
when `m` has `L_m`-Lipschitz gradient and `ρ < 1`. -/
theorem exists_surrogateArmijoCond {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℝ} {L_m : ℝ≥0}
    (hm : HasLipschitzGradient m L_m) {ρ Lₜ : ℝ} (hρ : ρ < 1) (hLₜ : 0 < Lₜ)
    (vₜ : EuclideanSpace ℝ (Fin n)) :
    ∃ ℓ : ℕ, SurrogateArmijoCond m ρ Lₜ vₜ ℓ := by
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt (((L_m : ℝ) / (2 * (1 - ρ))) / Lₜ) one_lt_two
  exact ⟨ℓ, surrogateArmijoCond_of_le_pow_mul hm hρ hLₜ vₜ ((div_lt_iff₀ hLₜ).mp hℓ).le⟩

/-- The selected backtracking exponent `surrogateBacktrackExp m ρ Lₜ vₜ` satisfies
`SurrogateArmijoCond` whenever `m` has `L_m`-Lipschitz gradient and `ρ < 1`. -/
theorem surrogateBacktrackExp_spec {n : ℕ} {m : EuclideanSpace ℝ (Fin n) → ℝ} {L_m : ℝ≥0}
    (hm : HasLipschitzGradient m L_m) {ρ Lₜ : ℝ} (hρ : ρ < 1) (hLₜ : 0 < Lₜ)
    (vₜ : EuclideanSpace ℝ (Fin n)) :
    SurrogateArmijoCond m ρ Lₜ vₜ (surrogateBacktrackExp m ρ Lₜ vₜ) := by
  classical
  have hex := exists_surrogateArmijoCond hm hρ hLₜ vₜ
  rw [show surrogateBacktrackExp m ρ Lₜ vₜ = Nat.find hex from
    dite_eq_left_of_eq_true (eq_true hex)]
  exact Nat.find_spec hex

/-- Single-step objective decrease `f(vₜ) - f(v_{t+1}) ≥ ε² / (γ σ)` when `Surrogate` does not
stop at step `t`. -/
theorem surrogateIter_step_decrease {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) {t : ℕ}
    (hnot : ¬ SurrogateStopsAt f m v σ ρ γ ε t) :
    (1 / (γ * σ)) * ε ^ 2 ≤
      f (surrogateIter f m v σ ρ t).point - f (surrogateIter f m v σ ρ (t + 1)).point := by
  rw [surrogateStopsAt_iff] at hnot
  simp only [surrogateIter_succ]
  exact not_lt.mp hnot

/-- Cumulative telescopic decrease `f(v) - f(vₜ) ≥ (t / (γ σ)) ε²` across `t` unsuccessful
stopping checks of `Surrogate` (`preprint.tex:272`, `preprint.tex:297`). -/
theorem surrogateIter_cumulative_decrease {n : ℕ} (f m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (σ ρ γ ε : ℝ) {t : ℕ}
    (hnot : ∀ s < t, ¬ SurrogateStopsAt f m v σ ρ γ ε s) :
    ((t : ℝ) / (γ * σ)) * ε ^ 2 ≤ f v - f (surrogateIter f m v σ ρ t).point := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hih := ih (fun s hs ↦ hnot s (Nat.lt_succ_of_lt hs))
    have hstep := surrogateIter_step_decrease f m v σ ρ γ ε (hnot t (Nat.lt_succ_self t))
    rw [show (((t + 1 : ℕ) : ℝ) / (γ * σ)) * ε ^ 2 =
      ((t : ℝ) / (γ * σ)) * ε ^ 2 + (1 / (γ * σ)) * ε ^ 2 by push_cast; ring]
    linarith

/-- Lemma 2.1 (`preprint.tex:278-300`): under Assumption A1 (`IsBoundedBelowBy f fLow`),
`Surrogate` terminates in finitely many steps. -/
theorem exists_surrogateStopsAt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow : ℝ}
    (hfLow : IsBoundedBelowBy f fLow) (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (ρ : ℝ) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ t : ℕ, SurrogateStopsAt f m v σ ρ γ ε t := by
  by_contra hnever; push Not at hnever
  have hunit_pos : 0 < ε ^ 2 / (γ * σ) := by positivity
  obtain ⟨t, ht⟩ := exists_nat_gt ((f v - fLow) / (ε ^ 2 / (γ * σ)))
  have hgt : f v - fLow < ((t : ℝ) / (γ * σ)) * ε ^ 2 := by
    calc f v - fLow < (t : ℝ) * (ε ^ 2 / (γ * σ)) := (div_lt_iff₀ hunit_pos).mp ht
      _ = ((t : ℝ) / (γ * σ)) * ε ^ 2 := by ring
  have hcum := surrogateIter_cumulative_decrease f m v σ ρ γ ε (fun s _ ↦ hnever s) (t := t)
  linarith [hfLow (surrogateIter f m v σ ρ t).point]

/-- Output properties of `surrogateRun` (`preprint.tex:272`): at termination `t⁺ = res.2.1`,
the stopping criterion holds, `f(v) - f(v⁺) ≥ (t⁺ / (γ σ)) ε²`, and
`t⁺ ≤ γ σ (f(v) - fLow) ε⁻²`. -/
theorem surrogateRun_decrease {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow : ℝ}
    (hfLow : IsBoundedBelowBy f fLow) (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (ρ : ℝ) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) :
    let res := surrogateRun f m v σ ρ γ ε
    SurrogateStopsAt f m v σ ρ γ ε res.2.1 ∧
      ((res.2.1 : ℝ) / (γ * σ)) * ε ^ 2 ≤ f v - f res.1 ∧
      (res.2.1 : ℝ) ≤ γ * σ * (f v - fLow) * ε ^ (-2 : ℤ) := by
  classical
  rw [surrogateRun_def]
  dsimp only
  have hex := exists_surrogateStopsAt hfLow m v hσ ρ hγ hε
  have hcnt : surrogateStepCount f m v σ ρ γ ε = Nat.find hex := by
    rw [surrogateStepCount_def]
    exact dite_eq_left_of_eq_true (eq_true hex)
  set tPlus := surrogateStepCount f m v σ ρ γ ε
  have hstop : SurrogateStopsAt f m v σ ρ γ ε tPlus := by rw [hcnt]; exact Nat.find_spec hex
  have hcum := surrogateIter_cumulative_decrease f m v σ ρ γ ε
    (fun s hs ↦ Nat.find_min hex (hcnt ▸ hs))
  have hlow := hfLow (surrogateIter f m v σ ρ tPlus).point
  have hbound : (tPlus : ℝ) ≤ γ * σ * (f v - fLow) * ε ^ (-2 : ℤ) := by
    have hprod := mul_le_mul_of_nonneg_right
      (by linarith : ((tPlus : ℝ) / (γ * σ)) * ε ^ 2 ≤ f v - fLow)
      (by positivity : 0 ≤ γ * σ * ε ^ (-2 : ℤ))
    have hz : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    have hcancel : ((tPlus : ℝ) / (γ * σ)) * ε ^ 2 * (γ * σ * ε ^ (-2 : ℤ)) = (tPlus : ℝ) := by
      rw [hz]; field_simp [hγ.ne', hσ.ne', hε.ne']
    linarith
  exact ⟨hstop, hcum, hbound⟩

/-! ### Reduction to Algorithm 4 and Packaged Lemma 2.2 -/

/-- Outer iterate trajectory `k ↦ (x_k, σ_k)` of the Base Method. -/
@[expose] noncomputable def alg4Iterate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ_min ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (baseMethodStep f σ_min ε)^[k] (x₀, σ₀)

theorem alg4Iterate_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ_min ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) (k : ℕ) :
    alg4Iterate f σ_min ε x₀ σ₀ k = (baseMethodStep f σ_min ε)^[k] (x₀, σ₀) :=
  rfl

@[simp]
theorem alg4Iterate_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ_min ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) :
    alg4Iterate f σ_min ε x₀ σ₀ 0 = (x₀, σ₀) :=
  rfl

@[simp]
theorem alg4Iterate_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ_min ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (σ₀ : ℝ) (k : ℕ) :
    alg4Iterate f σ_min ε x₀ σ₀ (k + 1) =
      baseMethodStep f σ_min ε (alg4Iterate f σ_min ε x₀ σ₀ k) :=
  Function.iterate_succ_apply' (baseMethodStep f σ_min ε) k (x₀, σ₀)

private lemma surrogateRun_zero_model {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) (ρ : ℝ) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) :
    (surrogateRun f (fun _ ↦ 0) v σ ρ γ ε).1 = v ∧
      (surrogateRun f (fun _ ↦ 0) v σ ρ γ ε).2.1 = 0 := by
  classical
  have hstop0 : SurrogateStopsAt f (fun _ ↦ 0) v σ ρ γ ε 0 := by
    rw [surrogateStopsAt_iff]
    simp only [surrogateIter_zero, surrogateCandidate_def, gradient, fderiv_const_apply,
      map_zero, smul_zero, sub_zero, sub_self]
    positivity
  have hcnt0 : surrogateStepCount f (fun _ ↦ 0) v σ ρ γ ε = 0 := by
    rw [surrogateStepCount_def, dite_eq_left_of_eq_true (eq_true ⟨0, hstop0⟩)]
    exact (Nat.find_eq_zero _).mpr hstop0
  rw [surrogateRun_def]
  dsimp only
  rw [hcnt0]
  exact ⟨rfl, rfl⟩

/-- When the surrogate trainer returns the identically zero model `m ≡ 0`, Algorithm 5 executes
zero surrogate steps at every outer iteration and produces the exact same `(x_k, σ_k)` trajectory
as the Base Method. -/
theorem alg5State_eq_alg4Iterate_of_zero_model {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {σ₀ σ_min ρ γ ε : ℝ}
    (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀) (hγ : 0 < γ) (hε : 0 < ε) (k : ℕ) :
    let st := alg5State f (fun _ _ _ ↦ 0) x₀ σ₀ σ_min ρ γ ε k
    st.lastSurrogateSteps = 0 ∧ (st.point, st.scale) = alg4Iterate f σ_min ε x₀ σ₀ k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    dsimp only
    rw [alg5State_succ]
    dsimp only
    set st := alg5State f (fun _ _ _ ↦ 0) x₀ σ₀ σ_min ρ γ ε k
    have hst_pos : 0 < st.scale :=
      lt_of_lt_of_le hσ_min (alg5State_scale_ge_min f (fun _ _ _ ↦ 0) x₀ hσ₀ ρ γ ε k)
    obtain ⟨hpt, hcnt⟩ := surrogateRun_zero_model f (baseTrialPoint f st.point st.scale ε)
      (by positivity : 0 < (2 : ℝ) ^ baseInnerIdx f st.point st.scale ε * st.scale) ρ hγ hε
    refine ⟨hcnt, ?_⟩
    rw [hpt, alg4Iterate_succ, ← ih.2]; rfl

/-- Lemma 2.2 (`\label{lem:2}`, `preprint.tex:393-414`): under Assumption A2, whenever
`‖∇f(x_k)‖₂ > ε` for `k = 0, ..., T - 1`, every outer iteration `k < T` finds an accepted inner
index `i_k`, the scale parameters satisfy `σ_k ≤ σ_max` for all `k ≤ T`, and
the base trial steps achieve `f(x_k) - f(x_k⁺) ≥ (1 / (2 C_f)) ‖∇f(x_k)‖₂²`. -/
theorem lemma_2_2 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    {T : ℕ}
    (hgrad : ∀ k < T, ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖) :
    (∀ k < T,
      let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
      ∃ i : ℕ, BaseInnerAccept f st.point st.scale ε i) ∧
    (∀ k ≤ T, (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale ≤ sigmaMax σ₀ L) ∧
    (∀ k < T,
      let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
      (1 / (2 * constCf σ₀ σ_min L)) * ‖gradient f st.point‖ ^ 2 ≤
        f st.point - f (baseTrialPoint f st.point st.scale ε)) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ alg5State_scale_le_sigmaMax hf hn trainer x₀ hε hσ_min hσ₀
    hgrad hk, fun k hk ↦ alg5State_base_decrease hf hn trainer x₀ hε hσ_min hσ₀ hgrad hk⟩
  dsimp only
  set st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
  have hst_pos : 0 < st.scale :=
    lt_of_lt_of_le hσ_min (alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε k)
  exact exists_baseInnerAccept hf hn hε hst_pos (hgrad k hk)

/-! ### Outer Iteration Complexity Bound `T(ε)` (Lemma 2.3) -/

private lemma sigmaMax_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (L : ℝ≥0) : 0 < sigmaMax σ₀ L := by
  rw [sigmaMax_def]; linarith [le_max_left σ₀ (2 * (L : ℝ))]

private lemma constCmax_pos {σ₀ σ_min γ : ℝ} (hσ₀ : 0 < σ₀) (hγ : 0 < γ) (L : ℝ≥0) :
    0 < constCmax σ₀ σ_min γ L := by
  have hsm := sigmaMax_pos hσ₀ L
  rw [constCmax_def]
  have hprod : 0 < γ * sigmaMax σ₀ L := by positivity
  linarith [le_max_right (constCf σ₀ σ_min L) (γ * sigmaMax σ₀ L)]

private lemma sum_range_sub_alg5_point {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    (σ₀ σ_min ρ γ ε : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T,
      (f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point -
        f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).point) =
      f x₀ - f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).point := by
  induction T with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- Per-iteration outer objective decrease in Algorithm 5 (`preprint.tex:443-448`):
`f(x_k) - f(x_{k+1}) ≥ ((1 + t_k) ε²) / (2 C_max)` for every `k < T`. -/
theorem alg5State_outer_decrease {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow : ℝ} {L : ℝ≥0}
    (hfLow : IsBoundedBelowBy f fLow) (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hγ : 0 < γ) {T : ℕ}
    (hgrad : ∀ j < T, ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε j).point)‖)
    {k : ℕ} (hk : k < T) :
    ((1 + ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps : ℝ)) * ε ^ 2) /
      (2 * constCmax σ₀ σ_min γ L) ≤
      f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point -
        f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).point := by
  set st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
  set i_k := baseInnerIdx f st.point st.scale ε
  set xPlus := baseTrialPoint f st.point st.scale ε
  have hst_pos : 0 < st.scale :=
    lt_of_lt_of_le hσ_min (alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε k)
  have hα_inv_pos : 0 < (2 : ℝ) ^ i_k * st.scale := by positivity
  have hα_inv_le : (2 : ℝ) ^ i_k * st.scale ≤ sigmaMax σ₀ L :=
    alg5State_two_pow_baseInnerIdx_mul_scale_le_sigmaMax hf hn trainer x₀ hε hσ_min hσ₀ hgrad hk
  have hσ_max_pos : 0 < sigmaMax σ₀ L := lt_of_lt_of_le hα_inv_pos hα_inv_le
  have hCf_pos : 0 < constCf σ₀ σ_min L := by
    rw [constCf_def]; linarith [le_max_left (sigmaMax σ₀ L) ((L : ℝ) ^ 2 / σ_min)]
  have hCmax_pos : 0 < constCmax σ₀ σ_min γ L := constCmax_pos (lt_of_lt_of_le hσ_min hσ₀) hγ L
  have hCf_le_Cmax : constCf σ₀ σ_min L ≤ constCmax σ₀ σ_min γ L := le_max_left _ _
  have hγσ_le_Cmax : γ * sigmaMax σ₀ L ≤ constCmax σ₀ σ_min γ L := le_max_right _ _
  have hbase : ε ^ 2 / (2 * constCmax σ₀ σ_min γ L) ≤ f st.point - f xPlus := by
    have hb1 := alg5State_base_decrease hf hn trainer x₀ hε hσ_min hσ₀ hgrad hk
    dsimp only at hb1
    have hgrad_sq : ε ^ 2 ≤ ‖gradient f st.point‖ ^ 2 := by
      have h1 := (hgrad k hk).le; nlinarith [norm_nonneg (gradient f st.point)]
    calc ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)
        ≤ ε ^ 2 / (2 * constCf σ₀ σ_min L) :=
          div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)
      _ ≤ ‖gradient f st.point‖ ^ 2 / (2 * constCf σ₀ σ_min L) :=
          div_le_div_of_nonneg_right hgrad_sq (by positivity)
      _ = (1 / (2 * constCf σ₀ σ_min L)) * ‖gradient f st.point‖ ^ 2 := by ring
      _ ≤ f st.point - f xPlus := hb1
  have hsurr_raw := (surrogateRun_decrease hfLow
    (trainer (st.fDataset ∪ fdSampleSet f st.point st.scale ε i_k ∪ {(xPlus, f xPlus)})
      (insert (st.point, fwdDiffGrad f (fdStepSize n ε st.scale i_k) st.point) st.gDataset))
    xPlus hα_inv_pos ρ hγ hε).2.1
  set t_k := (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps
  have hdenom_le : γ * ((2 : ℝ) ^ i_k * st.scale) ≤ 2 * constCmax σ₀ σ_min γ L := by
    have h1 := mul_le_mul_of_nonneg_left hα_inv_le hγ.le
    have h2 : 0 ≤ γ * sigmaMax σ₀ L := by positivity
    linarith
  have hsurr : ((t_k : ℝ) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L) ≤
      f xPlus - f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).point := by
    calc ((t_k : ℝ) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L)
        ≤ ((t_k : ℝ) * ε ^ 2) / (γ * ((2 : ℝ) ^ i_k * st.scale)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_le
      _ = ((t_k : ℝ) / (γ * ((2 : ℝ) ^ i_k * st.scale))) * ε ^ 2 := by ring
      _ ≤ f xPlus - f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).point := hsurr_raw
  rw [show ((1 + (t_k : ℝ)) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L) =
    ε ^ 2 / (2 * constCmax σ₀ σ_min γ L) +
      ((t_k : ℝ) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L) by ring]
  linarith

/-- Finite termination of Algorithm 5: under Assumptions A1–A2 and positive algorithm parameters,
some outer iterate `x_k` satisfies `‖∇f(x_k)‖₂ ≤ ε`. -/
theorem exists_alg5State_grad_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow : ℝ} {L : ℝ≥0}
    (hfLow : IsBoundedBelowBy f fLow) (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hγ : 0 < γ) :
    ∃ k : ℕ, ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖ ≤ ε := by
  by_contra hnever; push Not at hnever
  have hCmax_pos : 0 < constCmax σ₀ σ_min γ L := constCmax_pos (lt_of_lt_of_le hσ_min hσ₀) hγ L
  have hunit_pos : 0 < ε ^ 2 / (2 * constCmax σ₀ σ_min γ L) := by positivity
  obtain ⟨T, hT⟩ := exists_nat_gt ((f x₀ - fLow) / (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)))
  have hsum_step : (T : ℝ) * (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) ≤
      f x₀ - f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).point := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range T) ↦ by
      have hdec := alg5State_outer_decrease hfLow hf hn trainer x₀ hε hσ_min hσ₀ hγ
        (T := T) (fun j _ ↦ hnever j) (Finset.mem_range.mp hk)
      have htk : 0 ≤ ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps : ℝ) :=
        Nat.cast_nonneg _
      have hnum : ε ^ 2 ≤
          (1 + ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps : ℝ)) *
            ε ^ 2 := by nlinarith [sq_nonneg ε]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hdec
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_sub_alg5_point] at h1
  have hgt := (div_lt_iff₀ hunit_pos).mp hT
  linarith [hfLow (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).point]

/-- Characterization of the stopping iteration `T(ε)` (`preprint.tex:418`): `‖∇f(x_{T(ε)})‖₂ ≤ ε`
and `‖∇f(x_k)‖₂ > ε` for every `k < T(ε)`. -/
theorem stoppingIter_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow : ℝ} {L : ℝ≥0}
    (hfLow : IsBoundedBelowBy f fLow) (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hγ : 0 < γ) :
    let T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
    ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).point)‖ ≤ ε ∧
      ∀ k < T, ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖ := by
  dsimp only
  rw [stoppingIter_def]
  have hex :
      {k : ℕ | ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖ ≤ ε}.Nonempty :=
    exists_alg5State_grad_le hfLow hf hn trainer x₀ (ρ := ρ) hε hσ_min hσ₀ hγ
  refine ⟨Nat.sInf_mem hex, fun k hk ↦ ?_⟩
  by_contra hle; push Not at hle; exact (Nat.sInf_le hle).not_gt hk

/-- Lemma 2.3 (`\label{lem:3}`, `preprint.tex:425-457`): under Assumptions A1–A2,
the stopping iteration `T(ε)` of Algorithm 5 satisfies
`T(ε) ≤ (2 C_max (f(x₀) - fLow) / (1 + S(T(ε)))) ε⁻²`. -/
theorem alg5State_stoppingIter_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow : ℝ} {L : ℝ≥0}
    (hfLow : IsBoundedBelowBy f fLow) (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hγ : 0 < γ) :
    ((stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε : ℝ)) ≤
      (2 * constCmax σ₀ σ_min γ L * (f x₀ - fLow) /
        (1 + avgSurrogateSteps
          (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps)
          (stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε))) *
        ε ^ (-2 : ℤ) := by
  set T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
  set tSeq : ℕ → ℕ :=
    fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps
  set S := avgSurrogateSteps tSeq T
  have hS_nonneg : 0 ≤ S := by dsimp only [S]; rw [avgSurrogateSteps_def]; positivity
  have h1S_pos : 0 < 1 + S := by linarith
  have hCmax_pos : 0 < constCmax σ₀ σ_min γ L := constCmax_pos (lt_of_lt_of_le hσ_min hσ₀) hγ L
  have hgrad := (stoppingIter_spec hfLow hf hn trainer x₀ (ρ := ρ) hε hσ_min hσ₀ hγ).2
  have hsum_le : ∑ k ∈ Finset.range T,
      (((1 + (tSeq k : ℝ)) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L)) ≤
      f x₀ - f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).point := by
    have h1 := Finset.sum_le_sum fun k hk ↦
      alg5State_outer_decrease hfLow hf hn trainer x₀ hε hσ_min hσ₀ hγ hgrad
        (Finset.mem_range.mp hk)
    rwa [sum_range_sub_alg5_point] at h1
  have hTS : (T : ℝ) * S = ∑ k ∈ Finset.range T, (tSeq k : ℝ) := by
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · simp [hT0]
    · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
      dsimp only [S]; rw [avgSurrogateSteps_def]; field_simp [hT_ne]
  have hsum_alg : ∑ k ∈ Finset.range T,
      (((1 + (tSeq k : ℝ)) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L)) =
      (1 + S) * (T : ℝ) * (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) := by
    calc ∑ k ∈ Finset.range T, (((1 + (tSeq k : ℝ)) * ε ^ 2) / (2 * constCmax σ₀ σ_min γ L))
        = (∑ k ∈ Finset.range T, (1 + (tSeq k : ℝ))) * (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((T : ℝ) + ∑ k ∈ Finset.range T, (tSeq k : ℝ)) *
            (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = (1 + S) * (T : ℝ) * (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) := by rw [← hTS]; ring
  have hlow := hfLow (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).point
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : (1 + S) * (T : ℝ) * (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) ≤ f x₀ - fLow)
    (by positivity : 0 ≤ (2 * constCmax σ₀ σ_min γ L / (1 + S)) * ε ^ (-2 : ℤ))
  have hz : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hcancel : (1 + S) * (T : ℝ) * (ε ^ 2 / (2 * constCmax σ₀ σ_min γ L)) *
      ((2 * constCmax σ₀ σ_min γ L / (1 + S)) * ε ^ (-2 : ℤ)) = (T : ℝ) := by
    rw [hz]; field_simp [h1S_pos.ne', hCmax_pos.ne', hε.ne']
  have hrhs_eq : (f x₀ - fLow) * (2 * constCmax σ₀ σ_min γ L / (1 + S) * ε ^ (-2 : ℤ)) =
      (2 * constCmax σ₀ σ_min γ L * (f x₀ - fLow) / (1 + S)) * ε ^ (-2 : ℤ) := by ring
  linarith

/-! ### Function-Evaluation Complexity Bound `FE(ε)` (Theorem 2.4) -/

private lemma alg5State_evalCount_eq_sum {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    (σ₀ σ_min ρ γ ε : ℝ) (T : ℕ) :
    ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).evalCount : ℝ) =
      ((n : ℝ) + 1) *
        ∑ k ∈ Finset.range T,
          ((baseInnerIdx f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point
            (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale ε : ℝ) + 1) +
        ∑ k ∈ Finset.range T,
          ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps : ℝ) +
        (T : ℝ) := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε (m + 1)).evalCount : ℝ) =
        ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε m).evalCount : ℝ) +
          (((baseInnerIdx f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε m).point
              (alg5State f trainer x₀ σ₀ σ_min ρ γ ε m).scale ε : ℝ) + 1) * ((n : ℝ) + 1) +
            (((alg5State f trainer x₀ σ₀ σ_min ρ γ ε (m + 1)).lastSurrogateSteps : ℝ) + 1)) := by
      rw [alg5State_succ]; dsimp only; push_cast; ring
    rw [hstep, ih, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]; ring

private lemma alg5State_innerIdx_le_logb {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀) (k : ℕ) :
    let st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
    let stNext := alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)
    (baseInnerIdx f st.point st.scale ε : ℝ) + 1 ≤
      2 + (Real.logb 2 stNext.scale - Real.logb 2 st.scale) := by
  dsimp only
  set st := alg5State f trainer x₀ σ₀ σ_min ρ γ ε k
  set stNext := alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)
  have hst_pos : 0 < st.scale :=
    lt_of_lt_of_le hσ_min (alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε k)
  have hstNext_pos : 0 < stNext.scale :=
    lt_of_lt_of_le hσ_min (alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε (k + 1))
  have hpow_le : (2 : ℝ) ^ ((baseInnerIdx f st.point st.scale ε : ℤ) - 1) ≤
      stNext.scale / st.scale := (le_div_iff₀ hst_pos).mpr (le_max_left _ _)
  have hlog_le := Real.logb_le_logb_of_le one_lt_two
    (by positivity : 0 < (2 : ℝ) ^ ((baseInnerIdx f st.point st.scale ε : ℤ) - 1)) hpow_le
  rw [← Real.rpow_intCast, Real.logb_rpow zero_lt_two (by norm_num),
    Real.logb_div hstNext_pos.ne' hst_pos.ne'] at hlog_le
  push_cast at hlog_le; linarith

/-- Theorem 2.4 (`\label{thm:1}`, `preprint.tex:460-494`): under Assumptions A1–A2,
the cumulative function-evaluation count `FE(ε)` of Algorithm 5 up to `T = T(ε)` satisfies
`FE(ε) ≤ 4 η(S(T)) (n + 1) C_max (f(x₀) - fLow) ε⁻² + log₂(σ_max / σ₀) (n + 1) + T`. -/
theorem alg5State_evalCount_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow : ℝ} {L : ℝ≥0}
    (hfLow : IsBoundedBelowBy f fLow) (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hγ : 0 < γ) :
    let T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
    let S := avgSurrogateSteps
      (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps) T
    ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).evalCount : ℝ) ≤
      4 * surrogateGain n S * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
        ε ^ (-2 : ℤ) +
      Real.logb 2 (sigmaMax σ₀ L / σ₀) * ((n : ℝ) + 1) + (T : ℝ) := by
  dsimp only
  set T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
  set tSeq : ℕ → ℕ :=
    fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps
  set S := avgSurrogateSteps tSeq T
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le hσ_min hσ₀
  have hσT_pos : 0 < (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).scale :=
    lt_of_lt_of_le hσ_min (alg5State_scale_ge_min f trainer x₀ hσ₀ ρ γ ε T)
  have hgrad := (stoppingIter_spec hfLow hf hn trainer x₀ (ρ := ρ) hε hσ_min hσ₀ hγ).2
  have hσT_le : (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).scale ≤ sigmaMax σ₀ L :=
    alg5State_scale_le_sigmaMax hf hn trainer x₀ hε hσ_min hσ₀ hgrad le_rfl
  have hσ_max_pos : 0 < sigmaMax σ₀ L := lt_of_lt_of_le hσT_pos hσT_le
  have hsum_idx : ∑ k ∈ Finset.range T,
      ((baseInnerIdx f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point
        (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale ε : ℝ) + 1) ≤
      2 * (T : ℝ) + Real.logb 2 (sigmaMax σ₀ L / σ₀) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦
      alg5State_innerIdx_le_logb f trainer x₀ (ρ := ρ) (γ := γ) (ε := ε) hσ_min hσ₀ k
    have htele : ∑ k ∈ Finset.range T,
        (Real.logb 2 (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).scale -
          Real.logb 2 (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale) =
        Real.logb 2 (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).scale - Real.logb 2 σ₀ := by
      simpa using Finset.sum_range_sub
        (fun k ↦ Real.logb 2 (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale) T
    have hlog_bound : Real.logb 2 (alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).scale -
        Real.logb 2 σ₀ ≤ Real.logb 2 (sigmaMax σ₀ L / σ₀) := by
      rw [Real.logb_div hσ_max_pos.ne' hσ₀_pos.ne']
      linarith [Real.logb_le_logb_of_le one_lt_two hσT_pos hσT_le]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, htele] at h1 ⊢
    linarith
  have hTS : ∑ k ∈ Finset.range T, (tSeq k : ℝ) = (T : ℝ) * S := by
    rcases Nat.eq_zero_or_pos T with hT0 | hTpos
    · simp [hT0]
    · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
      dsimp only [S]; rw [avgSurrogateSteps_def]; field_simp [hT_ne]
  have hS_nonneg : 0 ≤ S := by dsimp only [S]; rw [avgSurrogateSteps_def]; positivity
  have h1S_pos : 0 < 1 + S := by linarith
  have hgain_nonneg : 0 ≤ surrogateGain n S := surrogateGain_nonneg n hS_nonneg
  have hT_bound :=
    alg5State_stoppingIter_bound hfLow hf hn trainer x₀ (ρ := ρ) hε hσ_min hσ₀ hγ
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlead_alg : ((n : ℝ) + 1) * (2 * (T : ℝ)) + (T : ℝ) * S =
      (2 * ((n : ℝ) + 1) * surrogateGain n S * (1 + S)) * (T : ℝ) := by
    rw [surrogateGain_def]; field_simp [hn1_pos.ne', h1S_pos.ne']
  have hlead_bound : (2 * ((n : ℝ) + 1) * surrogateGain n S * (1 + S)) * (T : ℝ) ≤
      4 * surrogateGain n S * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
        ε ^ (-2 : ℤ) := by
    calc (2 * ((n : ℝ) + 1) * surrogateGain n S * (1 + S)) * (T : ℝ)
        ≤ (2 * ((n : ℝ) + 1) * surrogateGain n S * (1 + S)) *
            ((2 * constCmax σ₀ σ_min γ L * (f x₀ - fLow) / (1 + S)) * ε ^ (-2 : ℤ)) :=
          mul_le_mul_of_nonneg_left hT_bound (by positivity)
      _ = 4 * surrogateGain n S * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
            ε ^ (-2 : ℤ) := by field_simp [h1S_pos.ne']; ring
  rw [alg5State_evalCount_eq_sum]
  calc ((n : ℝ) + 1) * ∑ k ∈ Finset.range T,
          ((baseInnerIdx f (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point
            (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).scale ε : ℝ) + 1) +
        ∑ k ∈ Finset.range T, (tSeq k : ℝ) + (T : ℝ)
      ≤ ((n : ℝ) + 1) * (2 * (T : ℝ) + Real.logb 2 (sigmaMax σ₀ L / σ₀)) +
          (T : ℝ) * S + (T : ℝ) := by rw [hTS]; gcongr
    _ = (2 * ((n : ℝ) + 1) * surrogateGain n S * (1 + S)) * (T : ℝ) +
          Real.logb 2 (sigmaMax σ₀ L / σ₀) * ((n : ℝ) + 1) + (T : ℝ) := by
        rw [← hlead_alg]; ring
    _ ≤ 4 * surrogateGain n S * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
          ε ^ (-2 : ℤ) +
        Real.logb 2 (sigmaMax σ₀ L / σ₀) * ((n : ℝ) + 1) + (T : ℝ) := by linarith

/-! ### Surrogate Gain Properties and Erratum Repair (`preprint.tex:496-508`) -/

/-- Monotonicity of the surrogate gain (`preprint.tex:500`): `η(S)` is nonincreasing on `[0, ∞)`. -/
theorem surrogateGain_antitone (n : ℕ) {S₁ S₂ : ℝ} (hS₁ : 0 ≤ S₁) (hS₁₂ : S₁ ≤ S₂) :
    surrogateGain n S₂ ≤ surrogateGain n S₁ := by
  rw [surrogateGain_def, surrogateGain_def]
  have hn1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul : (1 + S₂ / (2 * ((n : ℝ) + 1))) * (1 + S₁) * (2 * ((n : ℝ) + 1)) ≤
      (1 + S₁ / (2 * ((n : ℝ) + 1))) * (1 + S₂) * (2 * ((n : ℝ) + 1)) := by
    have h1 : (1 + S₂ / (2 * ((n : ℝ) + 1))) * (1 + S₁) * (2 * ((n : ℝ) + 1)) =
        (2 * ((n : ℝ) + 1) + S₂) * (1 + S₁) := by field_simp [hn1.ne']
    have h2 : (1 + S₁ / (2 * ((n : ℝ) + 1))) * (1 + S₂) * (2 * ((n : ℝ) + 1)) =
        (2 * ((n : ℝ) + 1) + S₁) * (1 + S₂) := by field_simp [hn1.ne']
    rw [h1, h2]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_of_mul_le_mul_right hmul hn1

/-- Whenever `S > 0`, the surrogate gain satisfies `η(S) < 1` (`preprint.tex:500`). -/
theorem surrogateGain_lt_one (n : ℕ) {S : ℝ} (hS : 0 < S) :
    surrogateGain n S < 1 := by
  rw [surrogateGain_def, div_lt_one (by linarith)]
  have hn1 : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hquot : S / (2 * ((n : ℝ) + 1)) < S := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  linarith

/-- Dimension-reduction bound `η(S) ≤ 3 / (2(n + 1))` whenever `S ≥ n` (`preprint.tex:502`). -/
theorem surrogateGain_le_of_ge_dim (n : ℕ) {S : ℝ} (hS : (n : ℝ) ≤ S) :
    surrogateGain n S ≤ 3 / (2 * ((n : ℝ) + 1)) := by
  rw [surrogateGain_def]
  have hS_nonneg : 0 ≤ S := le_trans (Nat.cast_nonneg n) hS
  have hn1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ (by linarith) hn1]
  have hmul : (1 + S / (2 * ((n : ℝ) + 1))) * (2 * ((n : ℝ) + 1)) =
      2 * ((n : ℝ) + 1) + S := by field_simp [hn1.ne']
  rw [hmul]; linarith

/-- Corrected dimension-independent evaluation complexity bound when `S(T(ε)) ≥ n`
(`preprint.tex:506` repaired from `ε^2` to `ε^{-2}`):
`FE(ε) ≤ 6 C_max (f(x₀) - fLow) ε⁻² + log₂(σ_max / σ₀) (n + 1) + T(ε)`. -/
theorem alg5State_evalCount_bound_of_ge_dim {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {fLow : ℝ} {L : ℝ≥0}
    (hfLow : IsBoundedBelowBy f fLow) (hf : HasLipschitzGradient f L) (hn : 0 < n)
    (trainer : SurrogateTrainer n) (x₀ : EuclideanSpace ℝ (Fin n))
    {σ₀ σ_min ρ γ ε : ℝ} (hε : 0 < ε) (hσ_min : 0 < σ_min) (hσ₀ : σ_min ≤ σ₀)
    (hγ : 0 < γ)
    (hS_ge : (n : ℝ) ≤ avgSurrogateSteps
      (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps)
      (stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε)) :
    let T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
    ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).evalCount : ℝ) ≤
      6 * constCmax σ₀ σ_min γ L * (f x₀ - fLow) * ε ^ (-2 : ℤ) +
        Real.logb 2 (sigmaMax σ₀ L / σ₀) * ((n : ℝ) + 1) + (T : ℝ) := by
  dsimp only
  set T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
  set S := avgSurrogateSteps
    (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps) T
  have hmain := alg5State_evalCount_bound hfLow hf hn trainer x₀ (ρ := ρ) hε hσ_min hσ₀ hγ
  dsimp only at hmain
  have hCmax_nonneg : 0 ≤ constCmax σ₀ σ_min γ L :=
    (constCmax_pos (lt_of_lt_of_le hσ_min hσ₀) hγ L).le
  have hf_nonneg : 0 ≤ f x₀ - fLow := sub_nonneg.mpr (hfLow x₀)
  have hfactor_nonneg : 0 ≤ 4 * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
      ε ^ (-2 : ℤ) := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlead_le : 4 * surrogateGain n S * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L *
      (f x₀ - fLow) * ε ^ (-2 : ℤ) ≤
      6 * constCmax σ₀ σ_min γ L * (f x₀ - fLow) * ε ^ (-2 : ℤ) := by
    calc 4 * surrogateGain n S * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
          ε ^ (-2 : ℤ)
        = surrogateGain n S * (4 * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) *
            ε ^ (-2 : ℤ)) := by ring
      _ ≤ (3 / (2 * ((n : ℝ) + 1))) *
            (4 * ((n : ℝ) + 1) * constCmax σ₀ σ_min γ L * (f x₀ - fLow) * ε ^ (-2 : ℤ)) :=
          mul_le_mul_of_nonneg_right (surrogateGain_le_of_ge_dim n hS_ge) hfactor_nonneg
      _ = 6 * constCmax σ₀ σ_min γ L * (f x₀ - fLow) * ε ^ (-2 : ℤ) := by
          field_simp [hn1.ne']; ring
  linarith

private lemma half_norm_sq_fderiv (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ x) x := by
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪y, y⟫_ℝ)
      (innerSL ℝ x + innerSL ℝ x) x :=
    (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv
      (by ext y; simp [real_inner_comm])
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ := funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
  have hclm : (1 / 2 : ℝ) • (innerSL ℝ x + innerSL ℝ x) = innerSL ℝ x := by
    ext y; simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [heq, ← hclm]; exact hinner.const_smul (1 / 2 : ℝ)

private lemma half_norm_sq_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  have hf := (half_norm_sq_fderiv x).fderiv
  rw [one_div] at hf
  have hdual :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm (innerSL ℝ x) = x :=
    ext_inner_right ℝ fun y ↦ by simp
  simp [gradient, hf, hdual]

/-- Counterexample refuting the printed `ε^2` exponent at `preprint.tex:506`: on `n = 1` with
`f(x) = (1/2) ‖x‖²`, `x₀ = e₀`, `σ₀ = σ_min = 4`, `ρ = 1/4`, `γ = 1`, `ε = 1/20`, and exact
surrogate `m_θ = f`, all standing hypotheses A1–A2 and `S(T(ε)) ≥ 1` hold, while `FE(ε) = 6`
strictly exceeds `6 C_max (f(x₀) - 0) ε^2 + log₂(σ_max / σ₀) (1 + 1) + T(ε) = 1443 / 400`. -/
theorem printed_eq506_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := (1 : ℝ) • EuclideanSpace.single 0 1
    let σ₀ : ℝ := 4
    let σ_min : ℝ := 4
    let ρ : ℝ := 1 / 4
    let γ : ℝ := 1
    let ε : ℝ := 1 / 20
    let L : ℝ≥0 := 1
    let trainer : SurrogateTrainer 1 := fun _ _ ↦ f
    let T := stoppingIter f (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε
    let S := avgSurrogateSteps
      (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps) T
    IsBoundedBelowBy f 0 ∧
      HasLipschitzGradient f L ∧
      (1 : ℝ) ≤ S ∧
      6 * constCmax σ₀ σ_min γ L * (f x₀ - 0) * ε ^ (2 : ℤ) +
        Real.logb 2 (sigmaMax σ₀ L / σ₀) * ((1 : ℝ) + 1) + (T : ℝ) <
      ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε T).evalCount : ℝ) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set x₀ : EuclideanSpace ℝ (Fin 1) := (1 : ℝ) • e₀
  set σ₀ : ℝ := 4
  set σ_min : ℝ := 4
  set ρ : ℝ := 1 / 4
  set γ : ℝ := 1
  set ε : ℝ := 1 / 20
  set L : ℝ≥0 := 1
  set trainer : SurrogateTrainer 1 := fun _ _ ↦ f
  have hfLow : IsBoundedBelowBy f 0 := fun x ↦ by dsimp only [f]; positivity
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 1), gradient f x = x := half_norm_sq_gradient
  have hfLip : HasLipschitzGradient f L :=
    ⟨fun x ↦ (half_norm_sq_fderiv x).differentiableAt,
      by rw [show gradient f = id from funext hgrad_eq]; exact LipschitzWith.id⟩
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hx₀_eq : x₀ = e₀ := one_smul ℝ e₀
  have hf_smul : ∀ c : ℝ, f (c • e₀) = (1 / 2 : ℝ) * c ^ 2 := fun c ↦ by
    dsimp only [f]; rw [norm_smul, he₀_norm, Real.norm_eq_abs, mul_one, sq_abs]
  have hfx₀ : f x₀ = 1 / 2 := by rw [hx₀_eq]; simpa using hf_smul 1
  have hgrad₀_gt : ε < ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε 0).point)‖ := by
    change ε < ‖gradient f x₀‖; rw [hgrad_eq x₀, hx₀_eq, he₀_norm]; norm_num [ε]
  have hi₀_accept : BaseInnerAccept f x₀ σ₀ ε 0 :=
    baseInnerAccept_of_le_pow_mul hfLip Nat.one_pos (by norm_num [ε]) (by norm_num [σ₀])
      hgrad₀_gt (by norm_num [L, σ₀])
  have hi₀_eq : baseInnerIdx f x₀ σ₀ ε = 0 := by
    classical
    rw [baseInnerIdx_def, dite_eq_left_of_eq_true (eq_true ⟨0, hi₀_accept⟩)]
    exact (Nat.find_eq_zero _).mpr hi₀_accept
  have hg₀ : fwdDiffGrad f (fdStepSize 1 ε σ₀ 0) x₀ = (401 / 400 : ℝ) • e₀ := by
    rw [show fdStepSize 1 ε σ₀ 0 = 1 / 200 by rw [fdStepSize_def]; norm_num [ε, σ₀]]
    ext j; rw [Subsingleton.elim j 0]
    have hsum : x₀ + (1 / 200 : ℝ) • EuclideanSpace.single 0 1 = (201 / 200 : ℝ) • e₀ := by
      rw [hx₀_eq]; change e₀ + (1 / 200 : ℝ) • e₀ = _; module
    rw [fwdDiffGrad_apply, hsum, hf_smul (201 / 200), hfx₀]; simp [e₀]; norm_num
  have hxPlus : baseTrialPoint f x₀ σ₀ ε = (1199 / 1600 : ℝ) • e₀ := by
    rw [baseTrialPoint_def]; dsimp only
    rw [hi₀_eq, hg₀, hx₀_eq]; simp only [pow_zero, one_mul, σ₀]; module
  have harmijo : ∀ (Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin 1)),
      (2 / 3 : ℝ) ≤ Lₜ → surrogateBacktrackExp f ρ Lₜ vₜ = 0 := by
    intro Lₜ vₜ hLₜ
    classical
    have h0 : SurrogateArmijoCond f ρ Lₜ vₜ 0 :=
      surrogateArmijoCond_of_le_pow_mul hfLip (by norm_num [ρ]) (by linarith) vₜ
        (by norm_num [L, ρ]; linarith)
    rw [surrogateBacktrackExp_def, dite_eq_left_of_eq_true (eq_true ⟨0, h0⟩)]
    exact (Nat.find_eq_zero _).mpr h0
  have hcand : ∀ (Lₜ : ℝ) (vₜ : EuclideanSpace ℝ (Fin 1)),
      (2 / 3 : ℝ) ≤ Lₜ → surrogateCandidate f ρ Lₜ vₜ = (1 - 1 / Lₜ) • vₜ := by
    intro Lₜ vₜ hLₜ
    rw [surrogateCandidate_def, harmijo Lₜ vₜ hLₜ, hgrad_eq vₜ]
    simp only [pow_zero, one_mul]; module
  have hiter1 : (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 1).point =
      (3597 / 6400 : ℝ) • e₀ ∧
      (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 1).scale = 2 := by
    change surrogateCandidate f ρ 4 ((1199 / 1600 : ℝ) • e₀) = _ ∧
      (2 : ℝ) ^ ((surrogateBacktrackExp f ρ 4 ((1199 / 1600 : ℝ) • e₀) : ℤ) - 1) * 4 = 2
    rw [hcand 4 _ (by norm_num), harmijo 4 _ (by norm_num), smul_smul]
    exact ⟨by congr 1; norm_num, by norm_num⟩
  have hiter2 : (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 2).point =
      (3597 / 12800 : ℝ) • e₀ ∧
      (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 2).scale = 1 := by
    have hp : (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 2).point =
        surrogateCandidate f ρ _ _ := rfl
    have hs : (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 2).scale =
        (2 : ℝ) ^ ((surrogateBacktrackExp f ρ _ _ : ℤ) - 1) * _ := rfl
    rw [hp, hs, hiter1.1, hiter1.2, hcand 2 _ (by norm_num), harmijo 2 _ (by norm_num), smul_smul]
    exact ⟨by congr 1; norm_num, by norm_num⟩
  have hiter3 : (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 3).point = 0 := by
    have hp : (surrogateIter f f ((1199 / 1600 : ℝ) • e₀) 4 ρ 3).point =
        surrogateCandidate f ρ _ _ := rfl
    rw [hp, hiter2.1, hiter2.2, hcand 1 _ (by norm_num)]; simp
  have hnot0 : ¬ SurrogateStopsAt f f ((1199 / 1600 : ℝ) • e₀) 4 ρ γ ε 0 := by
    rw [surrogateStopsAt_iff, surrogateIter_zero]; dsimp only
    rw [hcand 4 _ (by norm_num), smul_smul, hf_smul, hf_smul]; norm_num [γ, ε]
  have hnot1 : ¬ SurrogateStopsAt f f ((1199 / 1600 : ℝ) • e₀) 4 ρ γ ε 1 := by
    rw [surrogateStopsAt_iff]; dsimp only
    rw [hiter1.1, hiter1.2, hcand 2 _ (by norm_num), smul_smul, hf_smul, hf_smul]; norm_num [γ, ε]
  have hnot2 : ¬ SurrogateStopsAt f f ((1199 / 1600 : ℝ) • e₀) 4 ρ γ ε 2 := by
    rw [surrogateStopsAt_iff]; dsimp only
    rw [hiter2.1, hiter2.2, hcand 1 _ (by norm_num), smul_smul, hf_smul, hf_smul]; norm_num [γ, ε]
  have hstop3 : SurrogateStopsAt f f ((1199 / 1600 : ℝ) • e₀) 4 ρ γ ε 3 := by
    rw [surrogateStopsAt_iff]; simp only [surrogateCandidate_def]
    rw [hiter3, hgrad_eq 0, smul_zero, sub_zero, sub_self]; norm_num [γ, ε]
  have hcnt3 : surrogateStepCount f f ((1199 / 1600 : ℝ) • e₀) 4 ρ γ ε = 3 := by
    classical
    rw [surrogateStepCount_def, dite_eq_left_of_eq_true (eq_true ⟨3, hstop3⟩)]
    refine le_antisymm (Nat.find_le hstop3) ?_
    by_contra hlt; push Not at hlt
    have hspec := Nat.find_spec (⟨3, hstop3⟩ : ∃ t, _)
    have hcases : Nat.find (⟨3, hstop3⟩ : ∃ t, _) = 0 ∨
        Nat.find (⟨3, hstop3⟩ : ∃ t, _) = 1 ∨
        Nat.find (⟨3, hstop3⟩ : ∃ t, _) = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0] at hspec; exact hnot0 hspec
    · rw [h1] at hspec; exact hnot1 hspec
    · rw [h2] at hspec; exact hnot2 hspec
  have halg1 :
      (alg5State f trainer x₀ σ₀ σ_min ρ γ ε 1).point = 0 ∧
      (alg5State f trainer x₀ σ₀ σ_min ρ γ ε 1).lastSurrogateSteps = 3 ∧
      (alg5State f trainer x₀ σ₀ σ_min ρ γ ε 1).evalCount = 6 := by
    simp only [alg5State_succ, alg5State_zero, surrogateRun_def]; dsimp only [trainer]
    rw [hxPlus, hi₀_eq, show (2 : ℝ) ^ (0 : ℕ) * σ₀ = 4 by norm_num [σ₀], hcnt3, hiter3]
    exact ⟨rfl, rfl, by norm_num⟩
  have hT_eq : stoppingIter f
      (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point) ε = 1 := by
    have hgrad1 : ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε 1).point)‖ ≤ ε := by
      rw [halg1.1, hgrad_eq 0, norm_zero]; norm_num [ε]
    rw [stoppingIter_def]
    refine le_antisymm (Nat.sInf_le hgrad1) ?_
    by_contra hlt; push Not at hlt
    have h0_eq :
        sInf {k : ℕ | ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖ ≤ ε} =
          0 := by omega
    have hmem :
        0 ∈ {k : ℕ | ‖gradient f ((alg5State f trainer x₀ σ₀ σ_min ρ γ ε k).point)‖ ≤ ε} := by
      rw [← h0_eq]; exact Nat.sInf_mem ⟨1, hgrad1⟩
    exact hgrad₀_gt.not_ge hmem
  have hS_eq : avgSurrogateSteps
      (fun k ↦ (alg5State f trainer x₀ σ₀ σ_min ρ γ ε (k + 1)).lastSurrogateSteps) 1 = 3 := by
    rw [avgSurrogateSteps_def, Finset.sum_range_one, halg1.2.1]; norm_num
  have hconst_sigma : sigmaMax σ₀ L = 8 := by rw [sigmaMax_def]; norm_num [σ₀, L]
  have hconst_Cmax : constCmax σ₀ σ_min γ L = 81 := by
    rw [constCmax_def, constCf_def, hconst_sigma]; norm_num [σ_min, L, γ]
  have hlog_eq : Real.logb 2 (sigmaMax σ₀ L / σ₀) = 1 := by
    rw [hconst_sigma, show (8 : ℝ) / σ₀ = 2 by norm_num [σ₀]]
    exact Real.logb_self_eq_one one_lt_two
  have hobj_val : (γ / 2 * ‖x₀‖ ^ 2 - 0) = 1 / 2 := by
    rw [hx₀_eq, he₀_norm]; norm_num [γ]
  refine ⟨hfLow, hfLip, ?_, ?_⟩
  · rw [hT_eq, hS_eq]; norm_num
  · rw [hT_eq, hconst_Cmax, hobj_val, hlog_eq, halg1.2.2]; norm_num [ε, γ]

end Papers.arxiv_2502_07435
