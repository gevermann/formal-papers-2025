module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin (Franklin) Feng, Yue Hu, and Xu Kuang,
   "Prioritizing Recurrent Services", arXiv:2509.11383 (2025-09-14),
   https://arxiv.org/abs/2509.11383v1.
   Original paper copyright (c) 2025 Lin (Franklin) Feng, Yue Hu, and Xu Kuang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2509_11383.FixedPriority

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stage-A and Stage-B Trajectory Formulas under Symmetric Initial Loads

Formalization of the Stage-A and Stage-B clearing-time equations, resonant return convolution
integral, and closed-form holding cost expressions of Appendix A.2
(`\label{subsec:proof_opt_policy_SDP}`, `\eqref{eq:ti_eps}`–`\eqref{eq:qjr_bar_tj}`) of Lin
(Franklin) Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383`,
2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.fixedPrioritySymmetricInit`,
  `Papers.arxiv_2509_11383.isNonnegQueueState_fixedPrioritySymmetricInit`: symmetric initial queue
  load $q_0^{(\varepsilon)} = ((\varepsilon, \varepsilon), (0, 0))$.
- `Papers.arxiv_2509_11383.resonantReturnIntegral`,
  `Papers.arxiv_2509_11383.resonantReturnIntegral_eq_div`,
  `Papers.arxiv_2509_11383.resonantReturnIntegral_eq_mul_exp`,
  `Papers.arxiv_2509_11383.resonantReturnIntegral_nonneg`,
  `Papers.arxiv_2509_11383.resonantReturnIntegral_le_min`: direct convolution integral
  $\int_0^{\Delta} e^{-\gamma_j (\Delta - s)} e^{-\lambda_i s}\,ds$ covering both non-resonant
  ($\gamma_j \ne \lambda_i$) and resonant ($\gamma_j = \lambda_i$) return rates.
- `Papers.arxiv_2509_11383.exp_neg_taylor2_bounds`,
  `Papers.arxiv_2509_11383.exp_neg_taylor3_bounds`,
  `Papers.arxiv_2509_11383.exp_neg_taylor4_bounds`: alternating Taylor remainder bounds for
  $e^{-y}$ on $[0, \infty)$.
- `Papers.arxiv_2509_11383.exists_stageAB_formulas`: Stage A and Stage B clearing times
  $t_i(\varepsilon), \Delta_j(\varepsilon)$ satisfying `\eqref{eq:ti_eps}` and `\eqref{eq:Delta_j}`
  and exact holding cost formula $C_i^{(A)} + C_i^{(B)}$ (`\eqref{eq:C_iA}`, `\eqref{eq:C_iB}`)
  on $[0, t_i(\varepsilon) + \Delta_j(\varepsilon)]$.

## Source correspondence

- Appendix A.2 (`\label{subsec:proof_opt_policy_SDP}`, `\eqref{eq:ti_eps}`–`\eqref{eq:qjr_bar_tj}`):
  `fixedPrioritySymmetricInit`, `resonantReturnIntegral`, `resonantReturnIntegral_eq_div`,
  `resonantReturnIntegral_eq_mul_exp`, `exists_stageAB_formulas`.

## Formalization Notes

None (all results hold for all $\gamma_j, \lambda_i > 0$, including the resonant boundary
$\gamma_j = \lambda_i$ handled uniformly via `resonantReturnIntegral`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

/-! ### 1. Symmetric initial loads, Stage A/B integrals, and resonant formulas -/

/-- Symmetric initial queue load $q_0^{(\varepsilon)} = ((\varepsilon, \varepsilon), (0, 0))$. -/
def fixedPrioritySymmetricInit (eps : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun _ ↦ eps, fun _ ↦ 0)

@[simp, grind =]
lemma fixedPrioritySymmetricInit_apply (eps : ℝ) :
    fixedPrioritySymmetricInit eps = (fun _ ↦ eps, fun _ ↦ 0) :=
  rfl

lemma isNonnegQueueState_fixedPrioritySymmetricInit {eps : ℝ} (heps : 0 ≤ eps) :
    IsNonnegQueueState (fixedPrioritySymmetricInit eps) := by
  intro i
  exact ⟨heps, le_rfl⟩

/-- Convolution integral $e^{-\gamma_j \Delta} \int_0^\Delta e^{(\gamma_j - \lambda_i) s}\,ds$,
equal to $\frac{e^{-\lambda_i \Delta} - e^{-\gamma_j \Delta}}{\gamma_j - \lambda_i}$ when
$\gamma_j \ne \lambda_i$ and $\Delta e^{-\gamma_j \Delta}$ when $\gamma_j = \lambda_i$. -/
def resonantReturnIntegral (γj lami Δ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s)

lemma resonantReturnIntegral_def (γj lami Δ : ℝ) :
    resonantReturnIntegral γj lami Δ =
      ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s) :=
  rfl

@[simp, grind =]
lemma resonantReturnIntegral_apply (γj lami Δ : ℝ) :
    resonantReturnIntegral γj lami Δ =
      ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s) :=
  rfl

/-- Closed-form evaluation of `resonantReturnIntegral γj lami Δ` in the non-resonant case
`γj ≠ lami`: $(e^{-\lambda_i \Delta} - e^{-\gamma_j \Delta}) / (\gamma_j - \lambda_i)$. -/
lemma resonantReturnIntegral_eq_div {γj lami Δ : ℝ} (hne : γj ≠ lami) :
    resonantReturnIntegral γj lami Δ =
      (Real.exp (-lami * Δ) - Real.exp (-γj * Δ)) / (γj - lami) := by
  rw [resonantReturnIntegral_apply]
  have heq : ∀ s, Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s) =
      Real.exp (-γj * Δ) * Real.exp ((γj - lami) * s) := fun s ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp_rw [heq, intervalIntegral.integral_const_mul]
  have hd : ∀ s, HasDerivAt (fun x ↦ Real.exp ((γj - lami) * x) / (γj - lami))
      (Real.exp ((γj - lami) * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp ((γj - lami) * x))
        ((γj - lami) * Real.exp ((γj - lami) * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (γj - lami)).exp
    convert h1.div_const (γj - lami) using 1
    have hne' : γj - lami ≠ 0 := sub_ne_zero.2 hne
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (Continuous.intervalIntegrable (by fun_prop) 0 Δ)]
  simp only [mul_zero, Real.exp_zero]
  have hexp : Real.exp (-γj * Δ) * Real.exp ((γj - lami) * Δ) = Real.exp (-lami * Δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (-γj * Δ) * (Real.exp ((γj - lami) * Δ) / (γj - lami) - 1 / (γj - lami)) =
      (Real.exp (-γj * Δ) * Real.exp ((γj - lami) * Δ) - Real.exp (-γj * Δ)) / (γj - lami) := by
    ring
  rw [hmul, hexp]

/-- Closed-form evaluation of `resonantReturnIntegral γj γj Δ` in the resonant case
`γj = lami`: $\Delta e^{-\gamma_j \Delta}$. -/
lemma resonantReturnIntegral_eq_mul_exp {γj Δ : ℝ} :
    resonantReturnIntegral γj γj Δ = Δ * Real.exp (-γj * Δ) := by
  rw [resonantReturnIntegral_apply]
  have heq : ∀ s, Real.exp (-γj * (Δ - s)) * Real.exp (-γj * s) = Real.exp (-γj * Δ) := fun s ↦ by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

lemma resonantReturnIntegral_nonneg {γj lami Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ resonantReturnIntegral γj lami Δ := by
  rw [resonantReturnIntegral_apply]
  exact intervalIntegral.integral_nonneg hΔ fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

lemma resonantReturnIntegral_le_min {γj lami Δ : ℝ} (hγ : 0 ≤ γj) (hl : 0 ≤ lami) (hΔ : 0 ≤ Δ) :
    resonantReturnIntegral γj lami Δ ≤ Δ := by
  rw [resonantReturnIntegral_apply]
  calc ∫ s in (0 : ℝ)..Δ, Real.exp (-γj * (Δ - s)) * Real.exp (-lami * s)
      ≤ ∫ _ in (0 : ℝ)..Δ, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hΔ
          (Continuous.intervalIntegrable (by fun_prop) 0 Δ) intervalIntegrable_const ?_
        intro s hs
        have h1 : Real.exp (-γj * (Δ - s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.2])
        have h2 : Real.exp (-lami * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
        exact (mul_le_of_le_one_right (Real.exp_pos _).le h2).trans h1
    _ = Δ := by simp

/-- Second-order remainder bound for $e^{-y}$ on $[0, \infty)$:
$0 \le e^{-y} - (1 - y) \le y^2 / 2$. -/
lemma exp_neg_taylor2_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.exp (-y) - (1 - y) ∧ Real.exp (-y) - (1 - y) ≤ y ^ 2 / 2 := by
  have hlow : 0 ≤ Real.exp (-y) - (1 - y) := sub_nonneg.2 (Real.one_sub_le_exp_neg y)
  let g : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hg_deriv : ∀ t, HasDerivAt g (t - (1 - Real.exp (-t))) t := fun t ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      exact h1.add h2
    have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    refine (hpoly.sub hexp).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t ↦ (hg_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
    rw [(hg_deriv t).deriv]
    linarith [Real.one_sub_le_exp_neg t]
  have hg0 : g 0 = 0 := by simp [g]
  have hg_ge : 0 ≤ g y := by simpa [hg0] using hmono self_mem_Ici hy hy
  have hhigh : Real.exp (-y) - (1 - y) ≤ y ^ 2 / 2 := by dsimp only [g] at hg_ge; linarith
  exact ⟨hlow, hhigh⟩

/-- Third-order remainder bound for $e^{-y}$ on $[0, \infty)$:
$0 \le (1 - y + y^2 / 2) - e^{-y} \le y^3 / 6$. -/
lemma exp_neg_taylor3_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (1 - y + y ^ 2 / 2) - Real.exp (-y) ∧
      (1 - y + y ^ 2 / 2) - Real.exp (-y) ≤ y ^ 3 / 6 := by
  have hlow : 0 ≤ (1 - y + y ^ 2 / 2) - Real.exp (-y) := by
    linarith [(exp_neg_taylor2_bounds hy).2]
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hh_deriv : ∀ t, HasDerivAt h ((1 - t + t ^ 2 / 2) - Real.exp (-t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 6).congr_deriv ?_
        ring
      exact (h1.add h2).sub h3
    refine (hexp.sub hpoly).congr_deriv ?_
    ring
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t ↦ (hh_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
    rw [(hh_deriv t).deriv]
    linarith [(exp_neg_taylor2_bounds ht0).2]
  have hh0 : h 0 = 0 := by simp [h]
  have hh_ge : 0 ≤ h y := by simpa [hh0] using hmono self_mem_Ici hy hy
  have hhigh : (1 - y + y ^ 2 / 2) - Real.exp (-y) ≤ y ^ 3 / 6 := by
    dsimp only [h] at hh_ge; linarith
  exact ⟨hlow, hhigh⟩

/-- Fourth-order remainder bound for $e^{-y}$ on $[0, \infty)$:
$0 \le e^{-y} - (1 - y + y^2 / 2 - y^3 / 6) \le y^4 / 24$. -/
lemma exp_neg_taylor4_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ∧
      Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ≤ y ^ 4 / 24 := by
  have hlow : 0 ≤ Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6) := by
    linarith [(exp_neg_taylor3_bounds hy).2]
  let f : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t)
  have hf_deriv : ∀ t,
      HasDerivAt f (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t := fun t ↦ by
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
        (-1 + t - t ^ 2 / 2 + t ^ 3 / 6) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (t ^ 2 / 2) t := by
        refine ((hasDerivAt_pow 3 t).div_const 6).congr_deriv ?_
        ring
      have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 24) (t ^ 3 / 6) t := by
        refine ((hasDerivAt_pow 4 t).div_const 24).congr_deriv ?_
        ring
      exact ((h1.add h2).sub h3).add h4
    have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    refine (hpoly.sub hexp).congr_deriv ?_
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t ↦ (hf_deriv t).continuousAt).continuousOn
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
    rw [(hf_deriv t).deriv]
    linarith [(exp_neg_taylor3_bounds ht0).2]
  have hf0 : f 0 = 0 := by simp [f]
  have hf_ge : 0 ≤ f y := by simpa [hf0] using hmono self_mem_Ici hy hy
  have hhigh : Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6) ≤ y ^ 4 / 24 := by
    dsimp only [f] at hf_ge; linarith
  exact ⟨hlow, hhigh⟩

/-- Stage A + Stage B clearing times and total holding cost for `fixedPriorityPolicy γ μ i`
starting from $q_0^{(\varepsilon)} = ((\varepsilon, \varepsilon), (0, 0))$. -/
theorem exists_stageAB_formulas {r γ : Fin 2 → ℝ} {μ eps : ℝ}
    (hr₀ : ∀ k, 0 < r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ) (heps : 0 < eps)
    (i : Fin 2) :
    ∃ (ti Δj : ℝ) (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : ℝ → Fin 2 → ℝ),
      let j : Fin 2 := 1 - i
      let lami : ℝ := (1 - r i) * γ i
      let ai : ℝ := r i * (1 - Real.exp (-γ i * ti))
      0 < ti ∧ 0 < Δj ∧
      (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i)
        (fixedPrioritySymmetricInit eps) T q u) ∧
      (∀ t, ti + Δj ≤ t → (q t).1 0 = 0 ∧ (q t).1 1 = 0) ∧
      eps = μ * ((1 - r i) * ti + (r i / γ i) * (1 - Real.exp (-γ i * ti))) ∧
      (Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
        (eps - (r j * μ / γ j * (1 - Real.exp (-γ j * Δj)) -
          r j * μ * ai * resonantReturnIntegral (γ j) lami Δj)) / ((1 - r j) * μ)) ∧
      holdingCost (ti + Δj) q =
        (2 * eps * ti - (1 - r i) * μ / 2 * ti ^ 2 -
          r i * μ / γ i * (ti - (1 - Real.exp (-γ i * ti)) / γ i)) +
        (eps * Δj - (1 - r j) * μ / 2 * Δj ^ 2 +
          (1 - r j) * μ * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
          r j * μ / γ j * (Δj + (Real.exp (-γ j * Δj) - 1) / γ j) +
          r j * μ * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral (γ j) lami s) := by
  classical
  let j : Fin 2 := 1 - i
  have hji : j ≠ i := by fin_cases i <;> decide
  have hr₀' : ∀ k, 0 ≤ r k := fun k ↦ (hr₀ k).le
  have hq₀ : IsNonnegQueueState (fixedPrioritySymmetricInit eps) :=
    isNonnegQueueState_fixedPrioritySymmetricInit heps.le
  obtain ⟨q, u, τ₁, τ₂, hτ₁_nn, hτ₁_le_τ₂, hpol, hu_pre, hqp_post, hu_mid, hqj_post⟩ :=
    exists_fixedPriorityTraj_with_times hr₀' hr₁ hγ hμ i hq₀
  have hpol_T : ∀ T, 0 ≤ T → IsReentrantTrajOn r γ μ (fixedPrioritySymmetricInit eps) T q u :=
    fun T hT ↦ (hpol T hT).1
  have hτ₁_pos : 0 < τ₁ := by
    by_contra hle
    have hτ₁_eq : τ₁ = 0 := le_antisymm (not_lt.1 hle) hτ₁_nn
    have h0 := hqp_post 0 hτ₁_eq.le
    have hq0 := (hpol_T 0 le_rfl).2.2.2.2 0 ⟨le_rfl, le_rfl⟩
    simp only [intervalIntegral.integral_same, add_zero, fixedPrioritySymmetricInit_apply] at hq0
    rw [hq0] at h0
    dsimp only at h0
    linarith
  let lami : ℝ := (1 - r i) * γ i
  let ai : ℝ := r i * (1 - Real.exp (-γ i * τ₁))
  have hlami_pos : 0 < lami := mul_pos (sub_pos.2 (hr₁ i)) (hγ i)
  have hq_pre_i : ∀ t ∈ Icc 0 τ₁,
      (q t).2 i = (r i * μ / γ i) * (1 - Real.exp (-γ i * t)) ∧
      (q t).1 i = eps - μ * ((1 - r i) * t + (r i / γ i) * (1 - Real.exp (-γ i * t))) := by
    intro t ht
    have htraj := hpol_T τ₁ hτ₁_nn
    have hcongr_u : ∀ s ∈ Ioo 0 t, u s i = 1 := fun s hs ↦
      (hu_pre s ⟨hs.1.le, hs.2.trans_le ht.2⟩).1
    have hret := htraj.reentrantReturn_eq_integral (i := i) ht
    rw [fixedPrioritySymmetricInit_apply] at hret
    dsimp only at hret
    rw [mul_zero, zero_add] at hret
    have hint_r : ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s)) * u s i =
        (1 - Real.exp (-γ i * t)) / γ i := by
      have heq1 : ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s)) * u s i =
          ∫ s in (0 : ℝ)..t, Real.exp (-γ i * (t - s)) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hcongr_u s hs, mul_one]
      have hd : ∀ s, HasDerivAt (fun x ↦ Real.exp (-γ i * (t - x)) / γ i)
          (Real.exp (-γ i * (t - s))) s := fun s ↦ by
        have h1 : HasDerivAt (fun x ↦ -γ i * (t - x)) (γ i) s := by
          refine (((hasDerivAt_id s).const_sub t).const_mul (-γ i)).congr_deriv ?_
          ring
        refine (h1.exp.div_const (γ i)).congr_deriv ?_
        have hne : γ i ≠ 0 := (hγ i).ne'
        field_simp
      rw [heq1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
      ring
    rw [hint_r] at hret
    have hr_eq : (q t).2 i = (r i * μ / γ i) * (1 - Real.exp (-γ i * t)) := by
      rw [hret]; ring
    have hprim := htraj.reentrantPrimary_eq_integral (i := i) ht
    rw [fixedPrioritySymmetricInit_apply] at hprim
    dsimp only at hprim
    rw [mul_zero, add_zero] at hprim
    have hint_k : ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i =
        reentrantCumKernel r γ μ i t := by
      have heq1 : ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) * u s i =
          ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ i (t - s) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hcongr_u s hs, mul_one]
      have hchg := intervalIntegral.integral_comp_sub_left
        (fun τ ↦ reentrantKernel r γ μ i τ) t (a := 0) (b := t)
      simp only [sub_zero, sub_self] at hchg
      rw [heq1, hchg, integral_reentrantKernel_zero μ (hγ i).ne']
    rw [hint_k, reentrantCumKernel_apply] at hprim
    have hp_eq : (q t).1 i =
        eps - μ * ((1 - r i) * t + (r i / γ i) * (1 - Real.exp (-γ i * t))) := by
      rw [hprim]; ring
    exact ⟨hr_eq, hp_eq⟩
  have hti_eq : eps = μ * ((1 - r i) * τ₁ + (r i / γ i) * (1 - Real.exp (-γ i * τ₁))) := by
    have hp0 := hqp_post τ₁ le_rfl
    have hq_τ₁ := (hq_pre_i τ₁ ⟨hτ₁_nn, le_rfl⟩).2
    linarith
  have hq_pre_j : ∀ t ∈ Icc 0 τ₁, (q t).2 j = 0 ∧ (q t).1 j = eps := by
    intro t ht
    have htraj := hpol_T τ₁ hτ₁_nn
    have hcongr_u : ∀ s ∈ Ioo 0 t, u s j = 0 := fun s hs ↦
      (hu_pre s ⟨hs.1.le, hs.2.trans_le ht.2⟩).2
    have hret := htraj.reentrantReturn_eq_integral (i := j) ht
    have hprim := htraj.reentrantPrimary_eq_integral (i := j) ht
    rw [fixedPrioritySymmetricInit_apply] at hret hprim
    dsimp only at hret hprim
    have hint1 : ∫ s in (0 : ℝ)..t, Real.exp (-γ j * (t - s)) * u s j = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [hcongr_u s hs, mul_zero]
    have hint2 : ∫ s in (0 : ℝ)..t, reentrantKernel r γ μ j (t - s) * u s j = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [hcongr_u s hs, mul_zero]
    rw [hint1] at hret
    rw [hint2] at hprim
    exact ⟨by linarith, by linarith⟩
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := by
    by_contra hle
    have hτ_eq : τ₂ = τ₁ := le_antisymm (not_lt.1 hle) hτ₁_le_τ₂
    have hj0 := hqj_post τ₁ hτ_eq.le
    have hj_eps := (hq_pre_j τ₁ ⟨hτ₁_nn, le_rfl⟩).2
    linarith
  let Δj : ℝ := τ₂ - τ₁
  have hΔj_pos : 0 < Δj := sub_pos.2 hτ₁_lt_τ₂
  have hτ₂_eq : τ₂ = τ₁ + Δj := by ring
  have hcostA : ∫ t in (0 : ℝ)..τ₁, ((q t).1 0 + (q t).1 1) =
      2 * eps * τ₁ - (1 - r i) * μ / 2 * τ₁ ^ 2 -
        r i * μ / γ i * (τ₁ - (1 - Real.exp (-γ i * τ₁)) / γ i) := by
    have hsum : ∀ t ∈ Icc 0 τ₁, (q t).1 0 + (q t).1 1 =
        (eps - μ * ((1 - r i) * t + (r i / γ i) * (1 - Real.exp (-γ i * t)))) + eps := by
      intro t ht
      have h_i := (hq_pre_i t ht).2
      have h_j := (hq_pre_j t ht).2
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with hi0 | hi1
      · have hj1 : j = 1 := by simp [j, hi0]
        rw [hi0] at h_i ⊢
        rw [hj1] at h_j
        linarith
      · have hj0 : j = 0 := by simp [j, hi1]
        rw [hi1] at h_i ⊢
        rw [hj0] at h_j
        linarith
    have heq_int : ∫ t in (0 : ℝ)..τ₁, ((q t).1 0 + (q t).1 1) =
        ∫ t in (0 : ℝ)..τ₁,
          (2 * eps - (1 - r i) * μ * t - (r i * μ / γ i) * (1 - Real.exp (-γ i * t))) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hτ₁_nn] at ht
      rw [hsum t ht]
      ring
    rw [heq_int]
    have h_int1 : ∫ t in (0 : ℝ)..τ₁, (2 * eps - (1 - r i) * μ * t) =
        2 * eps * τ₁ - (1 - r i) * μ / 2 * τ₁ ^ 2 := by
      have hd : ∀ t, HasDerivAt (fun x ↦ 2 * eps * x - (1 - r i) * μ / 2 * x ^ 2)
          (2 * eps - (1 - r i) * μ * t) t := fun t ↦ by
        have h1 : HasDerivAt (fun x ↦ 2 * eps * x) (2 * eps) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * eps)
        have h2 : HasDerivAt (fun x ↦ (1 - r i) * μ / 2 * x ^ 2) ((1 - r i) * μ * t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul ((1 - r i) * μ / 2)) using 1
          ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (Continuous.intervalIntegrable (by fun_prop) 0 τ₁)]
      simp
    have h_int2 : ∫ t in (0 : ℝ)..τ₁, (r i * μ / γ i) * (1 - Real.exp (-γ i * t)) =
        r i * μ / γ i * (τ₁ - (1 - Real.exp (-γ i * τ₁)) / γ i) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hd : ∀ t, HasDerivAt (fun x ↦ x + Real.exp (-γ i * x) / γ i)
          (1 - Real.exp (-γ i * t)) t := fun t ↦ by
        have h1 : HasDerivAt (fun x ↦ Real.exp (-γ i * x) / γ i) (-Real.exp (-γ i * t)) t := by
          have hexp : HasDerivAt (fun x ↦ Real.exp (-γ i * x))
              (-γ i * Real.exp (-γ i * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ i)).exp
          refine (hexp.div_const (γ i)).congr_deriv ?_
          have hne : γ i ≠ 0 := (hγ i).ne'
          field_simp
        refine ((hasDerivAt_id t).add h1).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (Continuous.intervalIntegrable (by fun_prop) 0 τ₁)]
      simp
      ring
    rw [show (fun t ↦ 2 * eps - (1 - r i) * μ * t - (r i * μ / γ i) * (1 - Real.exp (-γ i * t))) =
        fun t ↦ (2 * eps - (1 - r i) * μ * t) -
          (r i * μ / γ i) * (1 - Real.exp (-γ i * t)) from rfl,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 τ₁)
        (Continuous.intervalIntegrable (by fun_prop) 0 τ₁),
      h_int1, h_int2]
  have hq_i_stageB : ∀ t ∈ Icc τ₁ τ₂,
      (q t).2 i = (q τ₁).2 i * Real.exp (-lami * (t - τ₁)) := by
    intro t ht
    have htraj := hpol_T τ₂ (hτ₁_nn.trans hτ₁_le_τ₂)
    let Δr : ℝ → ℝ := fun s ↦ (q s).2 i - (q τ₁).2 i * Real.exp (-lami * (s - τ₁))
    have hq2i_cont : ContinuousOn (fun s ↦ (q s).2 i) (Icc τ₁ τ₂) :=
      (((continuous_apply i).comp continuous_snd).comp_continuousOn htraj.1).mono
        (Icc_subset_Icc_left hτ₁_nn)
    have hΔr_cont : ContinuousOn Δr (Icc τ₁ τ₂) :=
      hq2i_cont.sub (Continuous.continuousOn (by fun_prop))
    have hq_sub_eq : ∀ s ∈ Icc τ₁ τ₂,
        (q s).2 i = (q τ₁).2 i + ∫ x in τ₁..s, (r i * μ * u x i - γ i * (q x).2 i) := by
      intro s hs
      have h_id := fun (y : ℝ) (hy : y ∈ Icc 0 τ₂) ↦ by
        have hdrift := htraj.2.2.2.2 y hy
        have hproj := congrArg (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 i) hdrift
        have hsub_y : uIcc 0 y ⊆ uIcc 0 τ₂ := by
          rw [uIcc_of_le hy.1, uIcc_of_le (hτ₁_nn.trans hτ₁_le_τ₂)]
          exact Icc_subset_Icc_right hy.2
        have hd_int := (intervalIntegrable_reentrantDrift r γ μ (hτ₁_nn.trans hτ₁_le_τ₂)
          htraj.1 htraj.2.1).mono_set hsub_y
        let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
        have hcomm : L (∫ x in (0 : ℝ)..y, reentrantDrift r γ μ (q x) (u x)) =
            ∫ x in (0 : ℝ)..y, L (reentrantDrift r γ μ (q x) (u x)) :=
          (L.intervalIntegral_comp_comm hd_int).symm
        have hproj' : (q y).2 i =
            (fixedPrioritySymmetricInit eps).2 i +
              L (∫ x in (0 : ℝ)..y, reentrantDrift r γ μ (q x) (u x)) := hproj
        rw [hcomm] at hproj'
        simpa [L, reentrantDrift_apply] using hproj'
      have h_s := h_id s ⟨hτ₁_nn.trans hs.1, hs.2⟩
      have h_τ₁ := h_id τ₁ ⟨hτ₁_nn, hτ₁_le_τ₂⟩
      have hint_all : IntervalIntegrable (fun x ↦ r i * μ * u x i - γ i * (q x).2 i)
          volume 0 τ₂ := by
        let P : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
        have hu_i : IntervalIntegrable (fun x ↦ u x i) volume 0 τ₂ :=
          ⟨P.integrable_comp htraj.2.1.1, P.integrable_comp htraj.2.1.2⟩
        have hqr_i : IntervalIntegrable (fun x ↦ (q x).2 i) volume 0 τ₂ :=
          ((((continuous_apply i).comp continuous_snd).comp_continuousOn htraj.1).mono
            (uIcc_of_le (hτ₁_nn.trans hτ₁_le_τ₂)).le).intervalIntegrable
        exact (hu_i.const_mul (r i * μ)).sub (hqr_i.const_mul (γ i))
      have hsub1 : uIcc 0 τ₁ ⊆ uIcc 0 τ₂ := by
        rw [uIcc_of_le hτ₁_nn, uIcc_of_le (hτ₁_nn.trans hτ₁_le_τ₂)]
        exact Icc_subset_Icc_right hτ₁_le_τ₂
      have hsub2 : uIcc τ₁ s ⊆ uIcc 0 τ₂ := by
        rw [uIcc_of_le hs.1, uIcc_of_le (hτ₁_nn.trans hτ₁_le_τ₂)]
        exact Icc_subset_Icc hτ₁_nn hs.2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)
      linarith
    have hu_stageB_le : ∀ s ∈ Icc τ₁ τ₂, γ i * (q s).2 i ≤ μ := by
      intro s hs
      by_contra hgt
      have hgt' : μ < γ i * (q s).2 i := lt_of_not_ge hgt
      have hpol_big := hpol (s + 1) (by linarith [hτ₁_nn.trans hs.1])
      have hq_big_cont : ContinuousOn (fun y ↦ γ i * (q y).2 i) (Icc 0 (s + 1)) :=
        continuousOn_const.mul
          (((continuous_apply i).comp continuous_snd).comp_continuousOn hpol_big.1.1)
      have hs_mem : s ∈ Icc 0 (s + 1) := ⟨hτ₁_nn.trans hs.1, by linarith⟩
      have hev : ∀ᶠ y in 𝓝[Icc 0 (s + 1)] s, μ < γ i * (q y).2 i :=
        (hq_big_cont s hs_mem).eventually (Ioi_mem_nhds hgt')
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let δ' : ℝ := min (δ / 2) 1
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) zero_lt_one
      have hs_sub : Icc s (s + δ') ⊆ Icc 0 (s + 1) := by
        intro y hy
        exact ⟨(hτ₁_nn.trans hs.1).trans hy.1, by linarith [hy.2, min_le_right (δ / 2) 1]⟩
      have hy_gt : ∀ y ∈ Icc s (s + δ'), μ < γ i * (q y).2 i := by
        intro y hy
        refine hδ ?_ (hs_sub hy)
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy.1)]
        linarith [hy.2, min_le_left (δ / 2) 1]
      have hu_eq1 : ∀ y ∈ Icc s (s + δ'), u y i = 1 := fun y hy ↦ by
        have hy_pol := hpol_big.2 y (hs_sub hy)
        have hqp0 : (q y).1 i = 0 := hqp_post y (hs.1.trans hy.1)
        have h1lt : 1 < γ i * (q y).2 i / μ := (one_lt_div hμ).2 (hy_gt y hy)
        rw [hy_pol, fixedPriorityPolicy_apply_self,
          ite_eq_right_iff.2 (fun h ↦ absurd h (by rw [hqp0]; exact lt_irrefl 0)),
          min_eq_left h1lt.le]
      have hq_drift : (q (s + δ')).1 i = (q s).1 i +
          ∫ y in s..(s + δ'), (-μ * u y i + γ i * (q y).2 i) := by
        have h_id := fun (z : ℝ) (hz : z ∈ Icc 0 (s + 1)) ↦ by
          have hdrift := hpol_big.1.2.2.2.2 z hz
          have hproj := congrArg (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 i) hdrift
          have hsub_z : uIcc 0 z ⊆ uIcc 0 (s + 1) := by
            rw [uIcc_of_le hz.1, uIcc_of_le (by linarith [hτ₁_nn.trans hs.1])]
            exact Icc_subset_Icc_right hz.2
          have hd_int := (intervalIntegrable_reentrantDrift r γ μ
            (by linarith [hτ₁_nn.trans hs.1]) hpol_big.1.1 hpol_big.1.2.1).mono_set hsub_z
          let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
              (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
          have hcomm : L (∫ x in (0 : ℝ)..z, reentrantDrift r γ μ (q x) (u x)) =
              ∫ x in (0 : ℝ)..z, L (reentrantDrift r γ μ (q x) (u x)) :=
            (L.intervalIntegral_comp_comm hd_int).symm
          have hproj' : (q z).1 i = (fixedPrioritySymmetricInit eps).1 i +
              L (∫ x in (0 : ℝ)..z, reentrantDrift r γ μ (q x) (u x)) := hproj
          rw [hcomm] at hproj'
          simpa [L, reentrantDrift_apply] using hproj'
        have hz1 := h_id s hs_mem
        have hz2 := h_id (s + δ') (hs_sub ⟨by linarith, le_rfl⟩)
        have hint_all : IntervalIntegrable (fun y ↦ -μ * u y i + γ i * (q y).2 i)
            volume 0 (s + 1) := by
          let P : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
          have hu_i : IntervalIntegrable (fun y ↦ u y i) volume 0 (s + 1) :=
            ⟨P.integrable_comp hpol_big.1.2.1.1, P.integrable_comp hpol_big.1.2.1.2⟩
          have hqr_i : IntervalIntegrable (fun y ↦ (q y).2 i) volume 0 (s + 1) :=
            ((((continuous_apply i).comp continuous_snd).comp_continuousOn hpol_big.1.1).mono
              (uIcc_of_le (by linarith [hτ₁_nn.trans hs.1])).le).intervalIntegrable
          exact (hu_i.const_mul (-μ)).add (hqr_i.const_mul (γ i))
        have hsub1 : uIcc 0 s ⊆ uIcc 0 (s + 1) := by
          rw [uIcc_of_le hs_mem.1, uIcc_of_le (by linarith [hτ₁_nn.trans hs.1])]
          exact Icc_subset_Icc_right hs_mem.2
        have hsub2 : uIcc s (s + δ') ⊆ uIcc 0 (s + 1) := by
          rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith [hτ₁_nn.trans hs.1])]
          exact hs_sub
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hint_all.mono_set hsub1) (hint_all.mono_set hsub2)
        have heq_f1 : (∫ x in (0 : ℝ)..s, -(μ * u x i) + γ i * (q x).2 i) =
            ∫ x in (0 : ℝ)..s, (-μ * u x i + γ i * (q x).2 i) :=
          intervalIntegral.integral_congr fun x _ ↦ by ring
        have heq_f2 : (∫ x in (0 : ℝ)..(s + δ'), -(μ * u x i) + γ i * (q x).2 i) =
            ∫ x in (0 : ℝ)..(s + δ'), (-μ * u x i + γ i * (q x).2 i) :=
          intervalIntegral.integral_congr fun x _ ↦ by ring
        rw [heq_f1] at hz1
        rw [heq_f2] at hz2
        linarith
      have hint_pos : 0 < ∫ y in s..(s + δ'), (-μ * u y i + γ i * (q y).2 i) := by
        have heq_f : EqOn (fun y ↦ -μ * u y i + γ i * (q y).2 i)
            (fun y ↦ -μ + γ i * (q y).2 i) (uIcc s (s + δ')) := fun y hy ↦ by
          rw [uIcc_of_le (by linarith)] at hy
          dsimp only
          rw [hu_eq1 y hy, mul_one]
        have hf_cont : ContinuousOn (fun y ↦ -μ + γ i * (q y).2 i) (Icc s (s + δ')) :=
          continuousOn_const.add (hq_big_cont.mono hs_sub)
        rw [intervalIntegral.integral_congr heq_f]
        obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
          (isCompact_Icc.exists_isMinOn (⟨s, le_rfl, by linarith⟩) hf_cont)
        have hval_pos : 0 < -μ + γ i * (q y₀).2 i := by
          have := hy_gt y₀ hy₀_mem; linarith
        have hle_int : ∫ _ in s..(s + δ'), (-μ + γ i * (q y₀).2 i) ≤
            ∫ y in s..(s + δ'), (-μ + γ i * (q y).2 i) :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hf_cont.mono (uIcc_of_le (by linarith)).le).intervalIntegrable
            fun y hy ↦ hy₀_min hy
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hle_int
        exact lt_of_lt_of_le (mul_pos hδ'_pos hval_pos) hle_int
      have h1 : (q (s + δ')).1 i = 0 := hqp_post (s + δ') (by linarith [hs.1])
      have h2 : (q s).1 i = 0 := hqp_post s hs.1
      linarith
    have hu_eq_B : ∀ s ∈ Icc τ₁ τ₂, u s i = γ i * (q s).2 i / μ := fun s hs ↦ by
      have hpol_s := (hpol τ₂ (hτ₁_nn.trans hτ₁_le_τ₂)).2 s ⟨hτ₁_nn.trans hs.1, hs.2⟩
      have hqp0 : (q s).1 i = 0 := hqp_post s hs.1
      rw [hpol_s, fixedPriorityPolicy_apply_self,
        ite_eq_right_iff.2 (fun h ↦ absurd h (by rw [hqp0]; exact lt_irrefl 0)),
        min_eq_right ((div_le_one hμ).2 (hu_stageB_le s hs))]
    have hΔr_int_eq : ∀ s ∈ Icc τ₁ τ₂, Δr s = -lami * ∫ x in τ₁..s, Δr x := by
      intro s hs
      have hsub : uIcc τ₁ s ⊆ Icc τ₁ τ₂ := by
        rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
      have hq_i : IntervalIntegrable (fun x ↦ (q x).2 i) volume τ₁ s :=
        (hq2i_cont.mono hsub).intervalIntegrable
      have hexp_i : IntervalIntegrable (fun x ↦ (q τ₁).2 i * Real.exp (-lami * (x - τ₁)))
          volume τ₁ s :=
        (Continuous.intervalIntegrable (by fun_prop) τ₁ s)
      have heq_f : EqOn (fun x ↦ r i * μ * u x i - γ i * (q x).2 i)
          (fun x ↦ -lami * (q x).2 i) (uIcc τ₁ s) := fun x hx ↦ by
        rw [uIcc_of_le hs.1] at hx
        dsimp only
        rw [hu_eq_B x (Icc_subset_Icc_right hs.2 hx)]
        have hμne : μ ≠ 0 := hμ.ne'
        dsimp only [lami]
        field_simp
        ring
      have h_exp_id : (q τ₁).2 i * Real.exp (-lami * (s - τ₁)) =
          (q τ₁).2 i + (-lami) * ∫ x in τ₁..s, (q τ₁).2 i * Real.exp (-lami * (x - τ₁)) := by
        have hd : ∀ x, HasDerivAt (fun z ↦ (q τ₁).2 i * Real.exp (-lami * (z - τ₁)))
            ((-lami) * ((q τ₁).2 i * Real.exp (-lami * (x - τ₁)))) x := fun x ↦ by
          have hl : HasDerivAt (fun z ↦ -lami * (z - τ₁)) (-lami) x := by
            simpa using ((hasDerivAt_id x).sub_const τ₁).const_mul (-lami)
          convert hl.exp.const_mul ((q τ₁).2 i) using 1
          ring
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) (hexp_i.const_mul _)]
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        ring
      dsimp only [Δr]
      rw [hq_sub_eq s hs, intervalIntegral.integral_congr heq_f,
        intervalIntegral.integral_const_mul (-lami), h_exp_id,
        intervalIntegral.integral_sub hq_i hexp_i]
      ring
    let Δr' : ℝ → ℝ := fun s ↦ Δr (projIcc τ₁ τ₂ hτ₁_le_τ₂ s)
    have hΔr'_cont : Continuous Δr' :=
      hΔr_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun _ ↦ Subtype.mem _
    have hsol : Δr t = 0 := by
      have hG_eq : ∀ s ∈ Icc τ₁ τ₂, (∫ x in τ₁..s, Δr' x) = ∫ x in τ₁..s, Δr x := fun s hs ↦ by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        have hx' : x ∈ Icc τ₁ τ₂ := (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2) hx
        simp [Δr', projIcc_of_mem hτ₁_le_τ₂ hx']
      let G : ℝ → ℝ := fun s ↦ ∫ x in τ₁..s, Δr' x
      have hG_deriv : ∀ s, HasDerivAt G (Δr' s) s := fun s ↦
        (hΔr'_cont.integral_hasStrictDerivAt τ₁ s).hasDerivAt
      let Φ : ℝ → ℝ := fun s ↦ Real.exp (lami * s) * G s
      have hΦ_deriv : ∀ s, HasDerivAt Φ (Real.exp (lami * s) * (lami * G s + Δr' s)) s := fun s ↦ by
        have hexp : HasDerivAt (fun x ↦ Real.exp (lami * x)) (lami * Real.exp (lami * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul lami).exp
        refine (hexp.mul (hG_deriv s)).congr_deriv ?_
        ring
      have hΦ_const : ∀ s ∈ Icc τ₁ τ₂, HasDerivAt Φ 0 s := fun s hs ↦ by
        refine (hΦ_deriv s).congr_deriv ?_
        have h1 : Δr' s = Δr s := by simp [Δr', projIcc_of_mem hτ₁_le_τ₂ hs]
        have h2 : G s = ∫ x in τ₁..s, Δr x := hG_eq s hs
        rw [h1, h2, hΔr_int_eq s hs]
        ring
      have hΦ_contOn : ContinuousOn Φ (Icc τ₁ τ₂) :=
        (continuous_iff_continuousAt.2 fun s ↦ (hΦ_deriv s).continuousAt).continuousOn
      have hΦ_diffOn : DifferentiableOn ℝ Φ (interior (Icc τ₁ τ₂)) :=
        fun s _ ↦ (hΦ_deriv s).differentiableAt.differentiableWithinAt
      have hΦ_mono : MonotoneOn Φ (Icc τ₁ τ₂) :=
        monotoneOn_of_deriv_nonneg (convex_Icc τ₁ τ₂) hΦ_contOn hΦ_diffOn fun s hs ↦ by
          rw [(hΦ_const s (interior_subset hs)).deriv]
      have hΦ_anti : AntitoneOn Φ (Icc τ₁ τ₂) :=
        antitoneOn_of_deriv_nonpos (convex_Icc τ₁ τ₂) hΦ_contOn hΦ_diffOn fun s hs ↦ by
          rw [(hΦ_const s (interior_subset hs)).deriv]
      have hτ₁_mem : τ₁ ∈ Icc τ₁ τ₂ := ⟨le_rfl, hτ₁_le_τ₂⟩
      have hΦ_τ₁ : Φ τ₁ = 0 := by simp [Φ, G]
      have hΦ_t : Φ t = 0 :=
        le_antisymm (hΦ_τ₁ ▸ hΦ_anti hτ₁_mem ht ht.1) (hΦ_τ₁ ▸ hΦ_mono hτ₁_mem ht ht.1)
      have hG_t : G t = 0 := by
        rcases mul_eq_zero.1 hΦ_t with hexp0 | hG0
        · exact absurd hexp0 (Real.exp_pos _).ne'
        · exact hG0
      have hint_t : ∫ x in τ₁..t, Δr x = 0 := by rw [← hG_eq t ht]; exact hG_t
      rw [hΔr_int_eq t ht, hint_t, mul_zero]
    exact sub_eq_zero.1 hsol
  have hu_stageB_i : ∀ t ∈ Icc τ₁ τ₂, u t i = ai * Real.exp (-lami * (t - τ₁)) := by
    intro t ht
    have hpol_t := (hpol τ₂ (hτ₁_nn.trans hτ₁_le_τ₂)).2 t ⟨hτ₁_nn.trans ht.1, ht.2⟩
    have hq_t0 : (q t).1 i = 0 := hqp_post t ht.1
    have hq_r_eq := hq_i_stageB t ht
    have hq_τ₁ := (hq_pre_i τ₁ ⟨hτ₁_nn, le_rfl⟩).1
    have hai_lt : ai * Real.exp (-lami * (t - τ₁)) ≤ 1 := by
      have hexp1 : 1 - Real.exp (-γ i * τ₁) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
      have hexp2 : Real.exp (-lami * (t - τ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      have hai_nn : 0 ≤ ai := by
        dsimp only [ai]
        have hexp_le : Real.exp (-γ i * τ₁) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hγ i])
        exact mul_nonneg (hr₀ i).le (sub_nonneg.2 hexp_le)
      have hai_le : ai ≤ 1 := by
        dsimp only [ai]
        calc r i * (1 - Real.exp (-γ i * τ₁)) ≤ r i * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (hr₀ i).le
          _ ≤ 1 := by linarith [hr₁ i]
      exact (mul_le_of_le_one_right hai_nn hexp2).trans hai_le
    have hγq_eq : γ i * (q t).2 i / μ = ai * Real.exp (-lami * (t - τ₁)) := by
      rw [hq_r_eq, hq_τ₁]
      dsimp only [ai]
      have hγne : γ i ≠ 0 := (hγ i).ne'
      have hμne : μ ≠ 0 := hμ.ne'
      field_simp
    rw [hpol_t, fixedPriorityPolicy_apply_self, ite_eq_right_iff.2 (fun h ↦
      absurd h (by rw [hq_t0]; exact lt_irrefl 0)), hγq_eq, min_eq_right hai_lt]
  have hu_stageB_j : ∀ t ∈ Ico τ₁ τ₂, u t j = 1 - ai * Real.exp (-lami * (t - τ₁)) := by
    intro t ht
    have hsum := hu_mid t ht
    have hui := hu_stageB_i t ⟨ht.1, ht.2.le⟩
    dsimp only [j] at hsum ⊢
    linarith
  have hq_stageB_j : ∀ t ∈ Icc τ₁ τ₂,
      (q t).2 j = r j * μ / γ j * (1 - Real.exp (-γ j * (t - τ₁))) -
        r j * μ * ai * resonantReturnIntegral (γ j) lami (t - τ₁) ∧
      (q t).1 j = eps - (1 - r j) * μ * (t - τ₁) +
        (1 - r j) * μ * ai / lami * (1 - Real.exp (-lami * (t - τ₁))) -
        r j * μ / γ j * (1 - Real.exp (-γ j * (t - τ₁))) +
        r j * μ * ai * resonantReturnIntegral (γ j) lami (t - τ₁) := by
    intro t ht
    have htraj := hpol_T τ₂ (hτ₁_nn.trans hτ₁_le_τ₂)
    have hret := htraj.reentrantReturn_eq_integral (i := j) ⟨hτ₁_nn.trans ht.1, ht.2⟩
    rw [fixedPrioritySymmetricInit_apply] at hret
    dsimp only at hret
    rw [mul_zero, zero_add] at hret
    have hu_j_int : IntervalIntegrable (fun s ↦ u s j) volume 0 t := by
      have hsub_u : uIcc 0 t ⊆ uIcc 0 τ₂ := by
        rw [uIcc_of_le (hτ₁_nn.trans ht.1), uIcc_of_le (hτ₁_nn.trans hτ₁_le_τ₂)]
        exact Icc_subset_Icc_right ht.2
      let P : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
      exact ⟨P.integrable_comp (htraj.2.1.mono_set hsub_u).1,
        P.integrable_comp (htraj.2.1.mono_set hsub_u).2⟩
    have hsub1 : uIcc 0 τ₁ ⊆ uIcc 0 t := by
      rw [uIcc_of_le hτ₁_nn, uIcc_of_le (hτ₁_nn.trans ht.1)]; exact Icc_subset_Icc_right ht.1
    have hsub2 : uIcc τ₁ t ⊆ uIcc 0 t := by
      rw [uIcc_of_le ht.1, uIcc_of_le (hτ₁_nn.trans ht.1)]; exact Icc_subset_Icc_left hτ₁_nn
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-γ j * (t - s))) (uIcc 0 t) :=
      (Continuous.comp Real.continuous_exp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hint_r_split := intervalIntegral.integral_add_adjacent_intervals
      ((hu_j_int.continuousOn_mul hexp_cont).mono_set hsub1)
      ((hu_j_int.continuousOn_mul hexp_cont).mono_set hsub2)
    have hint_r1 : ∫ s in (0 : ℝ)..τ₁, Real.exp (-γ j * (t - s)) * u s j = 0 := by
      rw [intervalIntegral.integral_of_le hτ₁_nn, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [(hu_pre s ⟨hs.1.le, hs.2⟩).2, mul_zero]
    have hint_r2 : ∫ s in τ₁..t, Real.exp (-γ j * (t - s)) * u s j =
        (1 - Real.exp (-γ j * (t - τ₁))) / γ j -
          ai * resonantReturnIntegral (γ j) lami (t - τ₁) := by
      have heq_f : ∫ s in τ₁..t, Real.exp (-γ j * (t - s)) * u s j =
          ∫ s in τ₁..t, (Real.exp (-γ j * (t - s)) -
            ai * (Real.exp (-γ j * (t - s)) * Real.exp (-lami * (s - τ₁)))) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [hu_stageB_j s ⟨hs.1.le, hs.2.trans_le ht.2⟩]
        ring
      have h1 : ∫ s in τ₁..t, Real.exp (-γ j * (t - s)) =
          (1 - Real.exp (-γ j * (t - τ₁))) / γ j := by
        have hd : ∀ s, HasDerivAt (fun x ↦ Real.exp (-γ j * (t - x)) / γ j)
            (Real.exp (-γ j * (t - s))) s := fun s ↦ by
          have hl : HasDerivAt (fun x ↦ -γ j * (t - x)) (γ j) s := by
            refine (((hasDerivAt_id s).const_sub t).const_mul (-γ j)).congr_deriv ?_
            ring
          refine (hl.exp.div_const (γ j)).congr_deriv ?_
          have hne : γ j ≠ 0 := (hγ j).ne'
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (Continuous.intervalIntegrable (by fun_prop) τ₁ t)]
        simp only [sub_self, mul_zero, Real.exp_zero]
        ring
      have h2 : ∫ s in τ₁..t, Real.exp (-γ j * (t - s)) * Real.exp (-lami * (s - τ₁)) =
          resonantReturnIntegral (γ j) lami (t - τ₁) := by
        rw [resonantReturnIntegral_apply]
        have hchg := intervalIntegral.integral_comp_sub_right
          (fun x ↦ Real.exp (-γ j * ((t - τ₁) - x)) * Real.exp (-lami * x)) τ₁
          (a := τ₁) (b := t)
        simp only [sub_self] at hchg
        rw [← hchg]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        congr 2; ring
      rw [heq_f, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) τ₁ t)
        (Continuous.intervalIntegrable (by fun_prop) τ₁ t),
        h1, intervalIntegral.integral_const_mul, h2]
    have hr_j_eq : (q t).2 j = r j * μ / γ j * (1 - Real.exp (-γ j * (t - τ₁))) -
        r j * μ * ai * resonantReturnIntegral (γ j) lami (t - τ₁) := by
      rw [hret, ← hint_r_split, hint_r1, zero_add, hint_r2]
      ring
    have hcons_t : (q t).1 j + (q t).2 j =
        eps - (1 - r j) * μ * ∫ s in (0 : ℝ)..t, u s j := by
      have hsub_u : uIcc 0 t ⊆ uIcc 0 τ₂ := by
        rw [uIcc_of_le (hτ₁_nn.trans ht.1), uIcc_of_le (hτ₁_nn.trans hτ₁_le_τ₂)]
        exact Icc_subset_Icc_right ht.2
      have hd_int := (intervalIntegrable_reentrantDrift r γ μ (hτ₁_nn.trans hτ₁_le_τ₂)
        htraj.1 htraj.2.1).mono_set hsub_u
      let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
      have hdrift := congrArg L (htraj.2.2.2.2 t ⟨hτ₁_nn.trans ht.1, ht.2⟩)
      rw [map_add, ← L.intervalIntegral_comp_comm hd_int] at hdrift
      have hsimp : ∀ s, L (reentrantDrift r γ μ (q s) (u s)) = -(1 - r j) * μ * u s j := fun s ↦ by
        simp only [L, add_apply, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.proj_apply, Function.comp_apply, reentrantDrift_apply]
        change (-μ * u s j + γ j * (q s).2 j) + (r j * μ * u s j - γ j * (q s).2 j) =
          -(1 - r j) * μ * u s j
        ring
      simp_rw [hsimp, intervalIntegral.integral_const_mul] at hdrift
      have hL : L (q t) = (q t).1 j + (q t).2 j := rfl
      have hL₀ : L (fixedPrioritySymmetricInit eps) = eps := by
        simp [L, fixedPrioritySymmetricInit_apply]
      rw [hL, hL₀] at hdrift
      linarith
    have hsub1_u : uIcc 0 τ₁ ⊆ uIcc 0 t := by
      rw [uIcc_of_le hτ₁_nn, uIcc_of_le (hτ₁_nn.trans ht.1)]; exact Icc_subset_Icc_right ht.1
    have hsub2_u : uIcc τ₁ t ⊆ uIcc 0 t := by
      rw [uIcc_of_le ht.1, uIcc_of_le (hτ₁_nn.trans ht.1)]; exact Icc_subset_Icc_left hτ₁_nn
    have hint_u_split := intervalIntegral.integral_add_adjacent_intervals
      (hu_j_int.mono_set hsub1_u) (hu_j_int.mono_set hsub2_u)
    have hint_u1 : ∫ s in (0 : ℝ)..τ₁, u s j = 0 := by
      rw [intervalIntegral.integral_of_le hτ₁_nn, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      exact (hu_pre s ⟨hs.1.le, hs.2⟩).2
    have hint_u2 : ∫ s in τ₁..t, u s j =
        (t - τ₁) - (ai / lami) * (1 - Real.exp (-lami * (t - τ₁))) := by
      have heq_u : ∫ s in τ₁..t, u s j =
          ∫ s in τ₁..t, (1 - ai * Real.exp (-lami * (s - τ₁))) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        exact hu_stageB_j s ⟨hs.1.le, hs.2.trans_le ht.2⟩
      have hd : ∀ s, HasDerivAt (fun x ↦ (ai / lami) * Real.exp (-lami * (x - τ₁)))
          (-ai * Real.exp (-lami * (s - τ₁))) s := fun s ↦ by
        have hl : HasDerivAt (fun x ↦ -lami * (x - τ₁)) (-lami) s := by
          simpa using ((hasDerivAt_id s).sub_const τ₁).const_mul (-lami)
        convert hl.exp.const_mul (ai / lami) using 1
        have hne : lami ≠ 0 := hlami_pos.ne'
        field_simp
      have hexp_int : ∫ s in τ₁..t, ai * Real.exp (-lami * (s - τ₁)) =
          (ai / lami) * (1 - Real.exp (-lami * (t - τ₁))) := by
        have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (Continuous.intervalIntegrable (by fun_prop) τ₁ t)
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hneg
        have heq_n : ∫ s in τ₁..t, ai * Real.exp (-lami * (s - τ₁)) =
            -∫ s in τ₁..t, (-ai * Real.exp (-lami * (s - τ₁))) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [heq_n, hneg]
        ring
      rw [heq_u, intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) τ₁ t),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, hexp_int]
    rw [← hint_u_split, hint_u1, zero_add, hint_u2] at hcons_t
    have hp_j_eq : (q t).1 j = eps - (1 - r j) * μ * (t - τ₁) +
        (1 - r j) * μ * ai / lami * (1 - Real.exp (-lami * (t - τ₁))) -
        r j * μ / γ j * (1 - Real.exp (-γ j * (t - τ₁))) +
        r j * μ * ai * resonantReturnIntegral (γ j) lami (t - τ₁) := by
      have h1 : (q t).1 j = eps - (q t).2 j -
          (1 - r j) * μ * ((t - τ₁) - (ai / lami) * (1 - Real.exp (-lami * (t - τ₁)))) := by
        linarith
      rw [h1, hr_j_eq]
      ring
    exact ⟨hr_j_eq, hp_j_eq⟩
  have hΔj_eq : Δj - (ai / lami) * (1 - Real.exp (-lami * Δj)) =
      (eps - (r j * μ / γ j * (1 - Real.exp (-γ j * Δj)) -
        r j * μ * ai * resonantReturnIntegral (γ j) lami Δj)) / ((1 - r j) * μ) := by
    have hqτ₂ := hq_stageB_j τ₂ ⟨hτ₁_le_τ₂, le_rfl⟩
    have hj0 := hqj_post τ₂ le_rfl
    have h1mr_ne : 1 - r j ≠ 0 := (sub_pos.2 (hr₁ j)).ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hne_lam : lami ≠ 0 := hlami_pos.ne'
    have h_p0 := hqτ₂.2
    rw [hj0] at h_p0
    change 0 = eps - (1 - r j) * μ * Δj +
      (1 - r j) * μ * ai / lami * (1 - Real.exp (-lami * Δj)) -
      r j * μ / γ j * (1 - Real.exp (-γ j * Δj)) +
      r j * μ * ai * resonantReturnIntegral (γ j) lami Δj at h_p0
    have h_p0' : (1 - r j) * μ * (Δj - (ai / lami) * (1 - Real.exp (-lami * Δj))) =
        eps - (r j * μ / γ j * (1 - Real.exp (-γ j * Δj)) -
          r j * μ * ai * resonantReturnIntegral (γ j) lami Δj) := by
      have h_mul : (1 - r j) * μ * (ai / lami * (1 - Real.exp (-lami * Δj))) =
          (1 - r j) * μ * ai / lami * (1 - Real.exp (-lami * Δj)) := by ring
      linarith [h_mul, h_p0]
    rw [eq_div_iff (mul_ne_zero h1mr_ne hμ_ne)]
    linarith [h_p0']
  have hcostB : ∫ t in τ₁..τ₂, ((q t).1 0 + (q t).1 1) =
      eps * Δj - (1 - r j) * μ / 2 * Δj ^ 2 +
        (1 - r j) * μ * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
        r j * μ / γ j * (Δj + (Real.exp (-γ j * Δj) - 1) / γ j) +
        r j * μ * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral (γ j) lami s := by
    have heq_B : ∫ t in τ₁..τ₂, ((q t).1 0 + (q t).1 1) =
        ∫ s in (0 : ℝ)..Δj, (q (s + τ₁)).1 j := by
      have hchg' := intervalIntegral.integral_comp_add_right
        (fun s ↦ (q s).1 0 + (q s).1 1) τ₁ (a := 0) (b := Δj)
      simp only [zero_add, show Δj + τ₁ = τ₂ by dsimp [Δj]; ring] at hchg'
      rw [← hchg']
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hΔj_pos.le] at hs
      have hs' : τ₁ ≤ s + τ₁ := by linarith [hs.1]
      have hpi0 := hqp_post (s + τ₁) hs'
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with hi0 | hi1
      · have hj1 : j = 1 := by simp [j, hi0]
        rw [hi0] at hpi0
        rw [hj1, hpi0, zero_add]
      · have hj0 : j = 0 := by simp [j, hi1]
        rw [hi1] at hpi0
        rw [hj0, hpi0, add_zero]
    rw [heq_B]
    have heq_expr : ∫ s in (0 : ℝ)..Δj, (q (s + τ₁)).1 j =
        ∫ s in (0 : ℝ)..Δj,
          ((eps - (1 - r j) * μ * s) +
            ((1 - r j) * μ * ai / lami * (1 - Real.exp (-lami * s)) -
             r j * μ / γ j * (1 - Real.exp (-γ j * s))) +
            r j * μ * ai * resonantReturnIntegral (γ j) lami s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hΔj_pos.le] at hs
      have hmem : s + τ₁ ∈ Icc τ₁ τ₂ := ⟨by linarith [hs.1], by dsimp [Δj] at hs; linarith [hs.2]⟩
      have hsj := (hq_stageB_j (s + τ₁) hmem).2
      simp only [add_sub_cancel_right] at hsj
      rw [hsj]
      ring
    have h_res_cont : Continuous (fun s ↦ resonantReturnIntegral (γ j) lami s) := by
      have heq_r : (fun s ↦ resonantReturnIntegral (γ j) lami s) =
          fun s ↦ Real.exp (-γ j * s) * ∫ x in (0 : ℝ)..s, Real.exp ((γ j - lami) * x) := by
        ext s
        rw [resonantReturnIntegral_apply, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [heq_r]
      exact (Continuous.comp Real.continuous_exp (continuous_const.mul continuous_id)).mul
        (intervalIntegral.continuous_primitive
          (fun _ _ ↦ (Continuous.comp Real.continuous_exp
            (continuous_const.mul continuous_id)).intervalIntegrable _ _) 0)
    have h1 : ∫ s in (0 : ℝ)..Δj, (eps - (1 - r j) * μ * s) =
        eps * Δj - (1 - r j) * μ / 2 * Δj ^ 2 := by
      have hd : ∀ s, HasDerivAt (fun x ↦ eps * x - (1 - r j) * μ / 2 * x ^ 2)
          (eps - (1 - r j) * μ * s) s := fun s ↦ by
        have ha : HasDerivAt (fun x ↦ eps * x) eps s := by
          simpa using (hasDerivAt_id s).const_mul eps
        have hb : HasDerivAt (fun x ↦ (1 - r j) * μ / 2 * x ^ 2) ((1 - r j) * μ * s) s := by
          convert ((hasDerivAt_pow 2 s).const_mul ((1 - r j) * μ / 2)) using 1
          ring
        exact ha.sub hb
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj)]
      simp
    have h_int_exp : ∀ c : ℝ, c ≠ 0 → ∫ s in (0 : ℝ)..Δj, (1 - Real.exp (-c * s)) =
        Δj + (Real.exp (-c * Δj) - 1) / c := fun c hc ↦ by
      have hd : ∀ s, HasDerivAt (fun x ↦ x + (Real.exp (-c * x) - 1) / c)
          (1 - Real.exp (-c * s)) s := fun s ↦ by
        have hx : HasDerivAt (fun x ↦ Real.exp (-c * x)) (-c * Real.exp (-c * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-c)).exp
        have hsum := (hasDerivAt_id s).add ((hx.sub_const 1).div_const c)
        refine hsum.congr_deriv ?_
        have hmul : -c * Real.exp (-c * s) / c = -Real.exp (-c * s) := by field_simp
        change 1 + (-c * Real.exp (-c * s)) / c = 1 - Real.exp (-c * s)
        rw [hmul, sub_eq_add_neg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj)]
      simp
    have h2 : ∫ s in (0 : ℝ)..Δj,
          ((1 - r j) * μ * ai / lami * (1 - Real.exp (-lami * s)) -
           r j * μ / γ j * (1 - Real.exp (-γ j * s))) =
        (1 - r j) * μ * ai / lami * (Δj + (Real.exp (-lami * Δj) - 1) / lami) -
          r j * μ / γ j * (Δj + (Real.exp (-γ j * Δj) - 1) / γ j) := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Δj)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h_int_exp lami hlami_pos.ne', h_int_exp (γ j) (hγ j).ne']
    have h3 : ∫ s in (0 : ℝ)..Δj, r j * μ * ai * resonantReturnIntegral (γ j) lami s =
        r j * μ * ai * ∫ s in (0 : ℝ)..Δj, resonantReturnIntegral (γ j) lami s :=
      intervalIntegral.integral_const_mul _ _
    rw [heq_expr, intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) 0 Δj).add
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj))
      ((h_res_cont.const_mul (r j * μ * ai)).intervalIntegrable 0 Δj),
      intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj)
        (Continuous.intervalIntegrable (by fun_prop) 0 Δj),
      h1, h2, h3]
    ring
  have hcost_total : holdingCost (τ₁ + Δj) q =
      (∫ t in (0 : ℝ)..τ₁, ((q t).1 0 + (q t).1 1)) +
        ∫ t in τ₁..τ₂, ((q t).1 0 + (q t).1 1) := by
    rw [holdingCost_apply, ← hτ₂_eq]
    have htraj_2 := hpol_T τ₂ (hτ₁_nn.trans hτ₁_le_τ₂)
    have hq_cont_sum : ContinuousOn (fun t ↦ (q t).1 0 + (q t).1 1) (Icc 0 τ₂) :=
      (((continuous_apply 0).comp continuous_fst).comp_continuousOn htraj_2.1).add
        (((continuous_apply 1).comp continuous_fst).comp_continuousOn htraj_2.1)
    have hsub1 : uIcc 0 τ₁ ⊆ Icc 0 τ₂ := by
      rw [uIcc_of_le hτ₁_nn]; exact Icc_subset_Icc_right hτ₁_le_τ₂
    have hsub2 : uIcc τ₁ τ₂ ⊆ Icc 0 τ₂ := by
      rw [uIcc_of_le hτ₁_le_τ₂]; exact Icc_subset_Icc_left hτ₁_nn
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hq_cont_sum.mono hsub1).intervalIntegrable
      (hq_cont_sum.mono hsub2).intervalIntegrable).symm
  refine ⟨τ₁, Δj, q, u, hτ₁_pos, hΔj_pos, hpol, fun t ht ↦ ?_, hti_eq, hΔj_eq, ?_⟩
  · have ht1 : τ₁ ≤ t := by linarith [hΔj_pos]
    have ht2 : τ₂ ≤ t := by linarith [hτ₂_eq]
    have h1 := hqp_post t ht1
    have h2 := hqj_post t ht2
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with hi0 | hi1
    · rw [hi0] at h1 h2
      exact ⟨h1, by simpa using h2⟩
    · rw [hi1] at h1 h2
      exact ⟨by simpa using h2, h1⟩
  · rw [hcost_total, hcostA, hcostB]

end Papers.arxiv_2509_11383
