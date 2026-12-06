module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Siheng Xiong, Faramarz
   Fekri, "DISCD: Distributed Lossy Semantic Communication for Logical Deduction of Hypothesis",
   arXiv:2502.05744 (v1), https://arxiv.org/abs/2502.05744. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.SpecialFunctions.DigammaInequalities
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Analytic Monotonicity for Real Gamma Ratios

Provides `antitoneOn_gamma_add_div_rpow_mul_gamma` for real $\alpha \ge 1$, used in
`Papers.arxiv_2502_05744.Convergence` to extend Hintikka's eq. (16) Gamma-prior ratio bound and
Theorem 3 PAC bound to all real $\alpha \in \{0\} \cup [1, \infty)$.
-/

public section

namespace Papers.arxiv_2502_05744

private theorem digamma_add_sub_digamma_le_div {t α : ℝ} (ht : 0 < t) (hα : 1 ≤ α) :
    Real.digamma (t + α) - Real.digamma t ≤ α / t := by
  have hα_pos : 0 < α := by linarith
  have ht1 : Filter.Tendsto (fun n : ℕ ↦
      (Real.log (t + α + n) - ∑ k ∈ Finset.range n, (t + α + k)⁻¹) -
        (Real.log (t + n) - ∑ k ∈ Finset.range n, (t + k)⁻¹))
      Filter.atTop (nhds (Real.digamma (t + α) - Real.digamma t)) :=
    (Real.tendsto_log_add_sub_sum_inv_digamma (by positivity)).sub
      (Real.tendsto_log_add_sub_sum_inv_digamma ht)
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (t + α + n) - Real.log (t + n))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 + α / (t + (n : ℝ))) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_left _ t tendsto_natCast_atTop_atTop))
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.log (t + α + n) - Real.log (t + n))
        Filter.atTop (nhds (Real.log 1)) := by
      refine ((Real.continuousAt_log one_ne_zero).tendsto.comp hinv).congr fun n ↦ ?_
      have htn : (0 : ℝ) < t + n := by positivity
      have htan : (0 : ℝ) < t + α + n := by positivity
      simp only [Function.comp_apply]
      rw [← Real.log_div htan.ne' htn.ne']
      congr 1
      field_simp
      ring
    simpa [Real.log_one] using h1
  refine le_of_tendsto_of_tendsto' ht1 (by simpa using hlog.add tendsto_const_nhds) fun n ↦ ?_
  have hsum_le :
      (∑ k ∈ Finset.range n, ((t + (k : ℝ))⁻¹ - (t + α + (k : ℝ))⁻¹)) ≤ α / t := by
    have hterm : ∀ k : ℕ, (t + (k : ℝ))⁻¹ - (t + α + (k : ℝ))⁻¹ ≤
        α * ((t + (k : ℝ))⁻¹ - (t + ((k + 1 : ℕ) : ℝ))⁻¹) := fun k ↦ by
      have hk0 : (0 : ℝ) < t + k := by positivity
      have hk1 : (0 : ℝ) < t + ((k + 1 : ℕ) : ℝ) := by positivity
      have hka : (0 : ℝ) < t + α + k := by positivity
      have h1 : (t + (k : ℝ))⁻¹ - (t + α + (k : ℝ))⁻¹ = α / ((t + k) * (t + α + k)) := by
        field_simp; ring
      have h2 : α * ((t + (k : ℝ))⁻¹ - (t + ((k + 1 : ℕ) : ℝ))⁻¹) =
          α / ((t + k) * (t + ((k + 1 : ℕ) : ℝ))) := by
        have hstep : (t + ((k + 1 : ℕ) : ℝ)) - (t + (k : ℝ)) = 1 := by push_cast; ring
        field_simp; linarith
      rw [h1, h2]
      exact div_le_div_of_nonneg_left hα_pos.le (mul_pos hk0 hk1)
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) hk0.le)
    calc ∑ k ∈ Finset.range n, ((t + (k : ℝ))⁻¹ - (t + α + (k : ℝ))⁻¹)
        ≤ α * ∑ k ∈ Finset.range n, ((t + (k : ℝ))⁻¹ - (t + ((k + 1 : ℕ) : ℝ))⁻¹) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm k
      _ = α * ((t + (0 : ℕ))⁻¹ - (t + (n : ℝ))⁻¹) := by
          congr 1; simpa [add_assoc] using Finset.sum_range_sub' (fun k ↦ (t + (k : ℝ))⁻¹) n
      _ ≤ α / t := by
          simp only [Nat.cast_zero, add_zero]
          have : (0 : ℝ) ≤ (t + (n : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
          nlinarith [show α / t = α * t⁻¹ from rfl]
  simp only [Finset.sum_sub_distrib] at hsum_le ⊢
  linarith

/-- For any real $\alpha \ge 1$, the normalized Gamma ratio
$t \mapsto \frac{\Gamma(\alpha + t)}{t^\alpha \Gamma(t)}$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_gamma_add_div_rpow_mul_gamma {α : ℝ} (hα : 1 ≤ α) :
    AntitoneOn (fun t : ℝ ↦ Real.Gamma (α + t) / (t ^ α * Real.Gamma t)) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma (α + t)) - α * Real.log t - Real.log (Real.Gamma t)
  have hne : ∀ x : ℝ, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun x hx m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (Real.digamma (α + t) - α * t⁻¹ - Real.digamma t) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hat : 0 < α + t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (α + x)))
        (Real.digamma (α + t)) t := by
      have hcomp := (Real.hasDerivAt_log_Gamma (hne _ hat)).scomp t ((hasDerivAt_id t).const_add α)
      exact hcomp.congr_deriv (by simp only [smul_eq_mul, one_mul])
    exact (hd1.sub ((Real.hasDerivAt_log ht_pos.ne').const_mul α)).sub
      (Real.hasDerivAt_log_Gamma (hne _ ht_pos))
  have hg_anti : AntitoneOn g (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioi, Set.mem_Ioi] at ht
    rw [(hg_deriv t ht).deriv, add_comm α t]
    linarith [digamma_add_sub_digamma_le_div ht hα, show α / t = α * t⁻¹ from rfl]
  intro t₁ ht₁ t₂ ht₂ hle
  have hexp : ∀ t : ℝ, 0 < t →
      Real.Gamma (α + t) / (t ^ α * Real.Gamma t) = Real.exp (g t) := fun t ht ↦ by
    simp only [g]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
      Real.exp_log (Real.Gamma_pos_of_pos ht), mul_comm α (Real.log t),
      ← Real.rpow_def_of_pos ht α]
    ring
  dsimp only
  rw [hexp t₁ ht₁, hexp t₂ ht₂]
  exact Real.exp_le_exp.mpr (hg_anti ht₁ ht₂ hle)

end Papers.arxiv_2502_05744
