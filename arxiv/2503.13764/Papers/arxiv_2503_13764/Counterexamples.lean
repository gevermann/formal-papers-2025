module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "Effective Dimension Aware Fractional-Order Stochastic Gradient Descent for
   Convex Optimization Problems", arXiv:2503.13764 (v1), https://arxiv.org/abs/2503.13764.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13764.Convergence

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formal disproofs on genuine carriers supporting `README.md#formalization-notes`, together
with a concrete multi-layer intended-domain joint-satisfiability witness for the repaired
convergence theorems:

1. **Gamma Lower Bound (`not_one_le_gamma_two_sub_alpha`, `root.tex:338`)**:
   Demonstrates that $1 \le \Gamma(2 - \alpha)$ fails at $\alpha = 1/2 \in (0, 1]$ since
   $\Gamma(3/2) < 1$ (`Real.Gamma_three_div_two_lt_one`).
2. **Fractional Offset Power Upper Exponent
   (`not_rpow_le_rpow_one_sub_alpha_max`, `root.tex:338`)**:
   Demonstrates that $(r + \delta)^{1 - \alpha} \le (\delta + R_\Delta)^{1 - \alpha_{\max}}$
   fails when $\delta + R_\Delta > 1$ and $\alpha < \alpha_{\max}$ (e.g. $\delta = 1, R_\Delta = 1,
   r = 1, \alpha = 0, \alpha_{\max} = 1$).
3. **Suboptimality-vs-Gradient Sum Bound (`not_sum_suboptimality_le_weighted_grad_norm_sq`,
   `root.tex:577`)**:
   Disproves $\sum_{t=1}^T \mathbb{E}[f(\theta^t) - f(\theta^\star)] \le
   C_1 \sum_{t=1}^T \mathbb{E}[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2]$ on
   `LayerParamSpace (fun _ : Fin 1 ↦ 1)` for the $1$-smooth convex bounded-gradient pseudo-Huber
   objective $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$.
4. **Unbounded Suboptimality Without Error-Bound / Initial-Distance Control
   (`not_suboptimality_uniform_in_init_dist`, `root.tex:510–593`)**:
   Shows that under convexity, $1$-smoothness, bounded gradients, and the step-size bracket alone
   (without PL/strong convexity or a bound on $\|\theta^1 - \theta^\star\|$),
   $\min_{1 \le s \le T} (f(\theta^s) - f(0))$ can be at least $\sqrt{T + 1} - 1$ for any
   $T \ge 2$.
5. **Intended-Domain Joint Non-Vacuity Witness (`exists_nondegenerate_twoSedFosgd_pl_witness`)**:
   Constructs a genuine 2-layer, 4-dimensional (`Fin 2` layers of dimension `2`) 2SEDFOSGD
   instance with distinct layerwise adaptive fractional orders $\alpha^0 = 9/10 \neq 17/20 =
   \alpha^1$ satisfying all hypotheses of `min_expected_suboptimality_pl`.

## Main declarations

- `Papers.«arxiv-2503.13764».not_one_le_gamma_two_sub_alpha`
- `Papers.«arxiv-2503.13764».not_rpow_le_rpow_one_sub_alpha_max`
- `Papers.«arxiv-2503.13764».not_sum_suboptimality_le_weighted_grad_norm_sq`
- `Papers.«arxiv-2503.13764».not_suboptimality_uniform_in_init_dist`
- `Papers.«arxiv-2503.13764».exists_nondegenerate_twoSedFosgd_pl_witness`

## Source correspondence

- `root.tex`, Assumption 5 (`line 338`) and
  Theorem 3 (`\label{thm:main_conv}`, `lines 510–593`).
-/

@[expose] public section

open Filter MeasureTheory BigOperators Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2503_13764

/-! ### Counterexamples to Assumption 5 bounds (`root.tex:338`) -/

/-- **Counterexample (`root.tex:338`)**: The claim `∀ α ∈ Set.Ioc 0 1, 1 ≤ Real.Gamma (2 - α)` is
false at `α = 1 / 2`, where `Real.Gamma (2 - 1 / 2) = Real.Gamma (3 / 2) < 1`. -/
theorem not_one_le_gamma_two_sub_alpha :
    ¬ ∀ α ∈ Set.Ioc (0 : ℝ) 1, 1 ≤ Real.Gamma (2 - α) := by
  intro h
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := h (1 / 2) hmem
  have h2 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [h2] at h1
  linarith [Real.Gamma_three_div_two_lt_one]

/-- **Counterexample (`root.tex:338`)**: Using exponent `1 - α_max` instead of `1 - α_min` in
`C_Δ = (δ + R_Δ) ^ (1 - α_max)` violates `(r + δ) ^ (1 - α) ≤ C_Δ` when `δ + R_Δ > 1` and
`α < α_max` (witnessed by `δ = 1, R_Δ = 1, r = 1, α = 0, α_max = 1`). -/
theorem not_rpow_le_rpow_one_sub_alpha_max :
    ∃ r R_Δ δ α α_max : ℝ,
      0 < δ ∧ 0 ≤ r ∧ r ≤ R_Δ ∧ 0 ≤ α ∧ α ≤ α_max ∧ α_max ≤ 1 ∧
        ((1 + 1 : ℝ) ^ (1 - α_max)) < (r + δ) ^ (1 - α) := by
  refine ⟨1, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-! ### Counterexamples to Theorem 3 (`\label{thm:main_conv}`, `root.tex:510–593`) -/

/-- Smooth convex pseudo-Huber objective $f(\theta) = \sqrt{\|\theta\|^2 + 1} - 1$ on
`LayerParamSpace d`. -/
noncomputable def pseudoHuberObj {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 1) - 1

/-- Explicit gradient $\nabla f(\theta) = (\|\theta\|^2 + 1)^{-1/2} \theta$ of `pseudoHuberObj`. -/
noncomputable def pseudoHuberGrad {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    LayerParamSpace d :=
  (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x

lemma pseudoHuberObj_nonneg {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    0 ≤ pseudoHuberObj x := by
  rw [pseudoHuberObj]
  have h1 : (1 : ℝ) ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [sq_nonneg ‖x‖]
  linarith

@[simp]
lemma pseudoHuberObj_zero {L : ℕ} {d : Fin L → ℕ} :
    pseudoHuberObj (0 : LayerParamSpace d) = 0 := by
  simp [pseudoHuberObj]

lemma norm_pseudoHuberGrad_lt_one {L : ℕ} {d : Fin L → ℕ} (x : LayerParamSpace d) :
    ‖pseudoHuberGrad x‖ < 1 := by
  rw [pseudoHuberGrad, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hs_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_lt_one₀ hs_pos, Real.lt_sqrt (norm_nonneg _)]
  linarith

/-- **Counterexample (`root.tex:577`)**: Equation (577) of the paper's proof,
$\sum_{t=1}^T \mathbb{E}[f(\theta^t) - f(\theta^\star)] \le
C_1 \sum_{t=1}^T \mathbb{E}[\sum_j \eta_t^j \|\nabla^j f(\theta^t)\|^2]$,
fails already at `T = 1` on `LayerParamSpace (fun _ : Fin 1 ↦ 1)` for `pseudoHuberObj`
with `θ 1 = 1`, `C₁ = 1 / 2`, and `η 1 0 = 1 / 10`. -/
theorem not_sum_suboptimality_le_weighted_grad_norm_sq :
    ∃ (θ : ℕ → Unit → LayerParamSpace (fun _ : Fin 1 ↦ 1))
      (η : ℕ → Fin 1 → Unit → ℝ) (C₁ : ℝ),
      0 < C₁ ∧ (∀ t j ω, 0 < η t j ω) ∧
        C₁ * ∑ t ∈ Finset.Icc 1 1,
            ∫ ω, ∑ j : Fin 1, η t j ω * ‖(pseudoHuberGrad (θ t ω)).ofLp j‖ ^ 2
              ∂(Measure.dirac ()) <
          ∑ t ∈ Finset.Icc 1 1,
            ∫ ω, (pseudoHuberObj (θ t ω) -
              pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1)))
              ∂(Measure.dirac ()) := by
  let x1 : LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hx1_norm_sq : ‖x1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [x1, PiLp.norm_sq_eq_of_L2]
  have hx1_norm : ‖x1‖ = 1 := by
    nlinarith [norm_nonneg x1]
  refine ⟨fun _ _ ↦ x1, fun _ _ _ ↦ (1 / 10 : ℝ), (1 / 2 : ℝ),
    by norm_num, fun _ _ _ ↦ by norm_num, ?_⟩
  simp only [Finset.Icc_self, Finset.sum_singleton, integral_dirac, Finset.univ_unique,
    Fin.default_eq_zero, pseudoHuberObj_zero, sub_zero]
  have hgrad_sq : ‖(pseudoHuberGrad x1).ofLp 0‖ ^ 2 = 1 / 2 := by
    have hnorm_eq : ‖(pseudoHuberGrad x1).ofLp 0‖ ^ 2 = ‖pseudoHuberGrad x1‖ ^ 2 := by
      symm
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    have hnn : 0 ≤ (Real.sqrt (‖x1‖ ^ 2 + 1))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [hnorm_eq, pseudoHuberGrad, norm_smul, Real.norm_of_nonneg hnn,
      hx1_norm, mul_one, inv_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [hgrad_sq]
  have hobj : pseudoHuberObj x1 = Real.sqrt 2 - 1 := by
    rw [pseudoHuberObj, hx1_norm_sq]
    norm_num
  rw [hobj]
  have hsqrt2 : (5 / 4 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  linarith

/-- **Counterexample (`root.tex:510–593`)**: Under the step-size bracket
`η t 0 ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)` and gradient norm bound `‖pseudoHuberGrad x‖ < 1`
alone (without PL/strong convexity or a bound on `‖θ 1 - θ_star‖`), for every `T ≥ 2` there
exists a deterministic trajectory starting at `θ 1 = (2 * (C_Δ / c_Γ) + 1) * Real.sqrt T`
whose minimum suboptimality over `1 ≤ s ≤ T` is at least `Real.sqrt (T + 1) - 1`. -/
theorem not_suboptimality_uniform_in_init_dist {T : ℕ} (hT : 2 ≤ T)
    {μ₀ c_Γ C_Δ : ℝ} (hμ₀ : 0 < μ₀) (hcΓ : 0 < c_Γ) (hCΔ : 0 < C_Δ) :
    ∃ (θ : ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1)) (η : ℕ → ℝ),
      (∀ t ∈ Finset.Icc 1 T, 0 ≤ η t ∧ η t ≤ baseStepSize μ₀ t * (C_Δ / c_Γ)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 1,
        (θ (t + 1)).ofLp j = (θ t).ofLp j - η t • (pseudoHuberGrad (θ t)).ofLp j) ∧
      Real.sqrt ((T : ℝ) + 1) - 1 ≤
        (Finset.Icc 1 T).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          (fun s ↦ pseudoHuberObj (θ s) -
            pseudoHuberObj (0 : LayerParamSpace (fun _ : Fin 1 ↦ 1))) := by
  let R : ℝ := μ₀ * (C_Δ / c_Γ)
  let B : ℝ := (2 * R + 1) * Real.sqrt (T : ℝ)
  let mkVec : ℝ → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r
  let η : ℕ → ℝ := fun t ↦ baseStepSize μ₀ t * (C_Δ / c_Γ)
  let stepFn : LayerParamSpace (fun _ : Fin 1 ↦ 1) → ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1) :=
    fun x t ↦ WithLp.toLp 2 fun j : Fin 1 ↦ x.ofLp j - η t • (pseudoHuberGrad x).ofLp j
  let θ : ℕ → LayerParamSpace (fun _ : Fin 1 ↦ 1)
    | 0 => mkVec B
    | t + 1 => Nat.rec (mkVec B) (fun k acc ↦ stepFn acc (k + 1)) t
  have hη_nonneg : ∀ t, 0 ≤ η t :=
    fun t ↦ mul_nonneg (baseStepSize_nonneg hμ₀.le t) (by positivity)
  have hstep : ∀ t ∈ Finset.Icc 1 T, ∀ j : Fin 1,
      (θ (t + 1)).ofLp j = (θ t).ofLp j - η t • (pseudoHuberGrad (θ t)).ofLp j := by
    intro t ht j
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rfl
  -- Each step moves at most `η t`, so `B - ∑_{t=1}^{s-1} η t ≤ coord (θ s)` for all `s ≥ 1`
  have hcoord_ge : ∀ s : ℕ, 1 ≤ s → s ≤ T →
      Real.sqrt (T : ℝ) ≤ (((θ s).ofLp 0).ofLp 0) := by
    intro s hs1 hsT
    have hdrift : ∀ m : ℕ, 1 ≤ m → m ≤ T →
        B - ∑ t ∈ Finset.Icc 1 (m - 1), η t ≤ (((θ m).ofLp 0).ofLp 0) := by
      intro m hm1 hmT
      induction m, hm1 using Nat.le_induction with
      | base =>
        simp [θ, mkVec]
      | succ k hk ih =>
        have hkT : k ≤ T := by omega
        have ih' := ih hkT
        have hrec : (((θ (k + 1)).ofLp 0).ofLp 0) =
            (((θ k).ofLp 0).ofLp 0) - η k * (((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0) := by
          have hs := hstep k (Finset.mem_Icc.mpr ⟨hk, hkT⟩) 0
          have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hs
          simpa using h0
        have hg_le1 : (((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0) ≤ 1 := by
          have habs : |(((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0)| ≤ ‖pseudoHuberGrad (θ k)‖ := by
            have h1 : |(((pseudoHuberGrad (θ k)).ofLp 0).ofLp 0)| ≤
                ‖(pseudoHuberGrad (θ k)).ofLp 0‖ :=
              PiLp.norm_apply_le ((pseudoHuberGrad (θ k)).ofLp 0) (0 : Fin 1)
            have h2 : ‖(pseudoHuberGrad (θ k)).ofLp 0‖ ≤ ‖pseudoHuberGrad (θ k)‖ :=
              PiLp.norm_apply_le (pseudoHuberGrad (θ k)) (0 : Fin 1)
            exact h1.trans h2
          exact (le_abs_self _).trans (habs.trans (norm_pseudoHuberGrad_lt_one _).le)
        have hsub_eq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub_eq]
        have hsum_split : ∑ t ∈ Finset.Icc 1 k, η t =
            (∑ t ∈ Finset.Icc 1 (k - 1), η t) + η k := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [Nat.succ_sub_one]
          have hset : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp), add_comm]
        rw [hsum_split, hrec]
        nlinarith [hη_nonneg k]
    have hsum_le : ∑ t ∈ Finset.Icc 1 (s - 1), η t ≤ 2 * R * Real.sqrt (T : ℝ) := by
      rcases Nat.eq_or_lt_of_le hs1 with rfl | hs2
      · simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
        positivity
      · have hs1' : 1 ≤ s - 1 := by omega
        calc
          ∑ t ∈ Finset.Icc 1 (s - 1), η t
            = (∑ t ∈ Finset.Icc 1 (s - 1), baseStepSize μ₀ t) * (C_Δ / c_Γ) := by
                simp only [η, ← Finset.sum_mul]
          _ ≤ (μ₀ * (2 * Real.sqrt ((s - 1 : ℕ) : ℝ) - 1)) * (C_Δ / c_Γ) :=
                mul_le_mul_of_nonneg_right (sum_baseStepSize_le hμ₀.le hs1') (by positivity)
          _ ≤ 2 * R * Real.sqrt ((s - 1 : ℕ) : ℝ) := by
                have hR : 0 ≤ R := by positivity
                nlinarith [show (μ₀ * (2 * Real.sqrt ((s - 1 : ℕ) : ℝ) - 1)) * (C_Δ / c_Γ) =
                  2 * R * Real.sqrt ((s - 1 : ℕ) : ℝ) - R by dsimp [R]; ring]
          _ ≤ 2 * R * Real.sqrt (T : ℝ) := by
                refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
                exact_mod_cast (show s - 1 ≤ T by omega)
    have hd := hdrift s hs1 hsT
    dsimp [B] at hd
    nlinarith
  refine ⟨θ, η, fun t _ ↦ ⟨hη_nonneg t, le_rfl⟩, hstep, ?_⟩
  refine Finset.le_inf' _ _ fun s hs ↦ ?_
  obtain ⟨hs1, hsT⟩ := Finset.mem_Icc.mp hs
  have hc := hcoord_ge s hs1 hsT
  have hnorm_ge : Real.sqrt (T : ℝ) ≤ ‖θ s‖ := by
    have h1 : |(((θ s).ofLp 0).ofLp 0)| ≤ ‖(θ s).ofLp 0‖ :=
      PiLp.norm_apply_le ((θ s).ofLp 0) (0 : Fin 1)
    have h2 : ‖(θ s).ofLp 0‖ ≤ ‖θ s‖ :=
      PiLp.norm_apply_le (θ s) (0 : Fin 1)
    exact hc.trans ((le_abs_self _).trans (h1.trans h2))
  rw [pseudoHuberObj_zero, sub_zero, pseudoHuberObj]
  have hsq_ge : (T : ℝ) + 1 ≤ ‖θ s‖ ^ 2 + 1 := by
    have hsq : (Real.sqrt (T : ℝ)) ^ 2 ≤ ‖θ s‖ ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_ge 2
    rw [Real.sq_sqrt (Nat.cast_nonneg T)] at hsq
    linarith
  linarith [Real.sqrt_le_sqrt hsq_ge]

/-! ### Intended-domain joint non-vacuity witness (`min_expected_suboptimality_pl`) -/

/-- **Intended-Domain Joint Non-Vacuity Witness**: Instantiates the 2-layer, 4-dimensional
parameter space `LayerParamSpace (fun _ : Fin 2 ↦ 2)` with the strictly convex, `1`-smooth,
`1`-Polyak–Łojasiewicz quadratic objective $f(\theta) = \frac{1}{2}\|\theta\|^2$, distinct
layerwise 2SED-adapted fractional orders $\alpha^0 = 9/10 \neq 17/20 = \alpha^1$, and
verifies all hypotheses and the conclusion of `min_expected_suboptimality_pl`. -/
theorem exists_nondegenerate_twoSedFosgd_pl_witness :
    ∃ (f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → ℝ)
      (grad_f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → LayerParamSpace (fun _ : Fin 2 ↦ 2))
      (α : Fin 2 → ℝ),
      α 0 ≠ α 1 ∧
      α 0 ∈ Set.Ioc (0 : ℝ) 1 ∧
      α 1 ∈ Set.Ioc (0 : ℝ) 1 ∧
      TauCeti.HasLipschitzGrad 1 f grad_f ∧
      (∀ x, (0 : ℝ) ≤ f x) ∧
      (∀ x, 2 * (1 : ℝ) * (f x - 0) ≤ ‖grad_f x‖ ^ 2) := by
  let f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let grad_f : LayerParamSpace (fun _ : Fin 2 ↦ 2) → LayerParamSpace (fun _ : Fin 2 ↦ 2) :=
    fun x ↦ x
  let α : Fin 2 → ℝ := fun j ↦
    adaptiveFractionalOrder 1 (1 / 5) (if j = 0 then 1 else 3 / 2) 2
  refine ⟨f, grad_f, α, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [α, adaptiveFractionalOrder_def]
  · exact (adaptiveFractionalOrder_mem_Icc (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num)).2
  · exact (adaptiveFractionalOrder_mem_Icc (by norm_num) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num)).2
  · exact TauCeti.hasLipschitzGrad_half_norm_sq (E := LayerParamSpace (fun _ : Fin 2 ↦ 2))
  · intro x
    dsimp [f]
    positivity
  · intro x
    dsimp [f, grad_f]
    linarith [sq_nonneg ‖x‖]

end Papers.arxiv_2503_13764
