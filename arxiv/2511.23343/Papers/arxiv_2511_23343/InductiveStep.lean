module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23343.Parameters

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2511_23343.BaseCollar
import Papers.arxiv_2511_23343.BaseStep
import Papers.arxiv_2511_23343.InductiveMap
import Papers.arxiv_2511_23343.InductiveStepAux
import Papers.arxiv_2511_23343.PropGk

/-!
# Inductive Step and Sequence Construction (`arXiv:2511.23343v1`, Section 4.3 Part 2 & Theorem 4.3)

Formalizes Part 2 of the inductive step (Proposition 4.6) and the recursive construction of the
entire function sequence `f_k` in Theorem 4.3 (`\label{thm:sequence}`, with the Remark 5.1
exact-order enhancement) of Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected Wandering
Domains of Small Order Entire Functions"* (`arXiv:2511.23343v1`), proved under standard Lean axioms.

## Main declarations

* `proposition_4_6`: intertwined induction on `2 ≤ ν ≤ k` establishing lower iterate separation,
  iterate consistency `(S_c)(ii)`, and derivative closeness `(S_d)(ii)` for both quadratic (`p = 2`)
  and cubic (`p = 3`) logarithmic errors.
* `exists_sequence_of_entire_functions`: Theorem 4.3 (`\label{thm:sequence}`) plus Remark 5.1
  exact-order option for arbitrary admissible scale sequences `τ` (with cubic logarithm error in
  `(S_d)(ii)`).
* `exists_sequence_of_entire_functions_log_sq`: literal quadratic-logarithm Theorem 4.3 under the
  fast-growth condition `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)`.
* `exists_sequence_of_entire_functions_doubleExp`: instantiation of
  `exists_sequence_of_entire_functions_log_sq` on `doubleExpScaleSeq`.

## Source correspondence

Formalizes Section 4.3 Part 2 (lines 1273–1410, including Proposition 4.6), Theorem 4.3
(lines 713–732), and the Remark 5.1 `-τ_k` estimate (lines 1466–1473) of `arXiv:2511.23343v1`.
-/

namespace Papers.arxiv_2511_23343

open Complex Metric Set
open scoped Real

public section

/-- **Inductive-step intertwined proposition (`arXiv:2511.23343v1`, Proposition 4.6):**
for every `p ∈ {2, 3}`, `2 ≤ ν ≤ k`, establishes (1) the lower iterate separation between
`closure (collarDomain U τ (m + 1))` and `frontier (collarDomain U τ m)` for `ν ≤ m ≤ k`,
(2) iterate consistency `(S_c)(ii)` for `ν - 1 ≤ j ≤ k - 1`, and (3) derivative closeness
`(S_d)(ii)` on balls around `(f k)^[ν] z`. -/
theorem proposition_4_6 {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {p : ℕ} (_hp2 : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ T > 0, ∃ c₀ > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∀ k : ℕ, 2 ≤ k → ∀ f : ℕ → ℂ → ℂ, ∀ g_k : ℂ → ℂ,
        (∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (f m)) →
        Differentiable ℂ g_k →
        (∀ m, 2 ≤ m → m ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
          ‖f m z - f (m - 1) z‖ < 1 / τ (m + 1)) →
        (∀ z ∈ closure (collarDomain U τ 1),
          ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) →
        (∀ m, 2 ≤ m → m ≤ k - 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
          ∀ z ∈ closure (collarDomain U τ (ν + 1)),
            ‖(f m)^[ν] z - (f j)^[ν] z‖ <
              (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1)) →
        (∀ m, 1 ≤ m → m ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
          ‖(f m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ <
            (3 : ℝ) ^ (m + 1) / τ (m + 1)) →
        (∀ ν, 1 ≤ ν → ν ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ∀ w ∈ Metric.ball ((f (k - 1))^[ν] z)
            (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν (k - 1), (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
            ‖deriv (f (k - 1)) w - 1‖ <
              Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν (k - 1), 1 / τ (ℓ + 1)) →
        (∀ z ∈ Metric.ball (τ k : ℂ) 2,
          ‖f k z - (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤
            Real.exp (-τ k ^ α)) →
        (∀ z ∈ closure (collarDomain U τ (k + 1)),
          ∀ w ∈ Metric.ball ((f (k - 1))^[k] z) (collarRadius τ k / 10),
            ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
              Real.log (τ k) ^ p / (4 * τ k)) →
        ∀ ν : ℕ, 2 ≤ ν → ν ≤ k →
          (∀ m : ℕ, ν ≤ m → m ≤ k → ∀ w ∈ frontier (collarDomain U τ m),
            ∀ z ∈ closure (collarDomain U τ (m + 1)),
              (∏ ℓ ∈ Finset.Icc 1 (ν - 2), (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
                ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
                (collarRadius τ m - collarRadius τ (m + 1)) ≤
                ‖(f (k - 1))^[ν - 1] z - (f (k - 1))^[ν - 1] w‖ ∧
              c₀ * ((3 : ℝ) ^ m / τ m) ≤
                (∏ ℓ ∈ Finset.Icc 1 (ν - 2), (1 - 2 * Real.log (τ ℓ) ^ p / τ ℓ)) *
                ((domainLipConst U)⁻¹ - 2 / τ 2) * (domainLipConst U)⁻¹ *
                (collarRadius τ m - collarRadius τ (m + 1)) ∧
              (3 : ℝ) ^ m / τ (m + 1) < c₀ * ((3 : ℝ) ^ m / τ m)) ∧
          (∀ j : ℕ, ν - 1 ≤ j → j ≤ k - 1 → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
            ‖(f k)^[ν] z - (f j)^[ν] z‖ <
              (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) ∧
            (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) <
              2 * (3 : ℝ) ^ ν / τ (j + 2)) ∧
          (∀ z ∈ closure (collarDomain U τ (ν + 1)),
            ∀ w ∈ Metric.ball ((f k)^[ν] z)
              (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
              ‖deriv (f k) w - 1‖ <
                Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) ∧
              Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1) <
                Real.log (τ ν) ^ p / τ ν) := by
  obtain ⟨T, hT, hs⟩ := exists_scaleEnv_threshold hU hα
  refine ⟨T, hT, 1, zero_lt_one, fun τ hτ hT1 k hk f g_k hdiff hg_diff hsa hsc1 hsc2 hsc3 hsd2
    hbtau2 hgiib ↦ ?_⟩
  simpa only [one_mul] using prop_4_6_core hU (hs τ hτ hT1) hp3 hk hdiff hg_diff hsa hsc1 hsc2
    hsc3 hsd2 hbtau2 hgiib

/-! ### Part 2: Base Derivative Bound `(S_d)(i)`, Final Iterate `(S_c)(iii)`, and Recursion -/

private lemma base_deriv_U2_bounds {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {f₁ : ℂ → ℂ} (hf₁ : Differentiable ℂ f₁)
    (hf₁_close : ∀ z ∈ closure (collarDomain U τ 1),
      ‖f₁ z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2)
    {z : ℂ} (hz : z ∈ closure (collarDomain U τ 2)) :
    (domainLipConst U)⁻¹ - 1 / τ 2 < ‖deriv f₁ z‖ ∧
      ‖deriv f₁ z‖ < domainLipConst U + 1 / τ 2 := by
  have hτ2_gt100 := hs.tau_gt_100 (by omega : 1 ≤ 2)
  have hC_ge2 := two_le_domainLipConst hU
  have hC_pos : 0 < domainLipConst U := by linarith only [hC_ge2]
  rw [closure_collarDomain hU hs.admissible hs.rho_ext 2] at hz
  obtain ⟨ξ, hξ, rfl⟩ := hz
  let G : ℂ → ℂ := fun ζ ↦ f₁ (riemannMapExt U ζ) - (ζ + (τ 1 : ℂ))
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U)) :=
    (hf₁.comp_differentiableOn (differentiableOn_riemannMapExt hU)).sub
      (differentiableOn_id.add (differentiableOn_const _))
  have hρ1_pos := collarRadius_pos hs.admissible 1
  have hsub1 : Metric.closedBall ξ (collarRadius τ 1 / 2) ⊆
      Metric.closedBall (0 : ℂ) (1 + collarRadius τ 1) := fun ζ hζ ↦ by
    rw [mem_closedBall_zero_iff] at hξ ⊢; rw [mem_closedBall, dist_eq_norm] at hζ
    have htri := norm_add_le (ζ - ξ) ξ; rw [sub_add_cancel] at htri
    linarith only [htri, hζ, hξ, collarRadius_succ_le_half hs.admissible 1]
  have hsub_ext : Metric.closedBall ξ (collarRadius τ 1 / 2) ⊆
      Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    hsub1.trans (Metric.closedBall_subset_ball (by
      linarith only [collarRadius_anti hs.admissible (Nat.zero_le 1), hs.rho_ext,
        riemannExtRadius_pos hU]))
  have hG_bound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (1 + collarRadius τ 1),
      ‖G ζ‖ ≤ 1 / τ 2 ^ 2 := fun ζ hζ ↦ by
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
      Metric.closedBall_subset_ball (by
        linarith only [collarRadius_anti hs.admissible (Nat.zero_le 1), hs.rho_ext,
          riemannExtRadius_pos hU]) hζ
    have hmem : riemannMapExt U ζ ∈ closure (collarDomain U τ 1) := by
      rw [closure_collarDomain hU hs.admissible hs.rho_ext 1]; exact ⟨ζ, hζ, rfl⟩
    have h := hf₁_close _ hmem
    rw [riemannMapInv_leftInv hU hζ_ball] at h
    exact h.le
  have hG_der : ‖deriv G ξ‖ ≤ (1 / τ 2 ^ 2) / (collarRadius τ 1 / 2) :=
    norm_deriv_le_div_of_norm_le_sphere (half_pos hρ1_pos) (hG_diff.mono hsub_ext)
      (fun ζ hζ ↦ hG_bound ζ (hsub1 (Metric.sphere_subset_closedBall hζ)))
  have hξ_cb : ξ ∈ Metric.closedBall (0 : ℂ) (1 + riemannExtRadius U) :=
    Metric.closedBall_subset_closedBall
      (by linarith only [collarRadius_anti hs.admissible (Nat.zero_le 2), hs.rho_ext]) hξ
  have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    Metric.closedBall_subset_ball (by linarith only [riemannExtRadius_pos hU]) hξ_cb
  have hdφ_bounds := norm_deriv_riemannMapExt_bounds hU hξ_cb
  have hdφ_pos : 0 < ‖deriv (riemannMapExt U) ξ‖ := lt_of_lt_of_le (inv_pos.mpr hC_pos) hdφ_bounds.1
  have hdφ_ne : deriv (riemannMapExt U) ξ ≠ 0 := norm_ne_zero_iff.mp hdφ_pos.ne'
  have hdG : deriv G ξ = deriv f₁ (riemannMapExt U ξ) * deriv (riemannMapExt U) ξ - 1 := by
    have hφ_da := (differentiableOn_riemannMapExt hU).differentiableAt
      (Metric.isOpen_ball.mem_nhds hξ_ball)
    have h1 : HasDerivAt (fun ζ ↦ f₁ (riemannMapExt U ζ))
        (deriv f₁ (riemannMapExt U ξ) * deriv (riemannMapExt U) ξ) ξ :=
      (hf₁ _).hasDerivAt.comp ξ hφ_da.hasDerivAt
    have h2 : HasDerivAt (fun ζ : ℂ ↦ ζ + (τ 1 : ℂ)) 1 ξ := by
      simpa using (hasDerivAt_id ξ).add_const (τ 1 : ℂ)
    exact (h1.sub h2).deriv
  have hdiff_inv : ‖deriv f₁ (riemannMapExt U ξ) - (deriv (riemannMapExt U) ξ)⁻¹‖ =
      ‖deriv G ξ‖ / ‖deriv (riemannMapExt U) ξ‖ := by
    rw [hdG, ← norm_div, sub_div, mul_div_cancel_right₀ _ hdφ_ne, one_div]
  have hll2_le : Real.log (Real.log (τ 2)) ≤ Real.log (τ 2) :=
    (Real.log_le_sub_one_of_pos (Real.log_pos (one_lt_tau hs.admissible (by omega)))).trans
      (sub_le_self _ zero_le_one)
  have hlog2_le : 2 * domainLipConst U * Real.log (τ 2) < τ 2 := by
    have h4C : 4 * domainLipConst U < Real.log (τ 2) :=
      hs.log_gt_4C.trans_le (Real.log_le_log (by linarith only [hs.tau_gt_100 le_rfl])
        (tau_mono hs.admissible le_rfl (by omega)))
    have h3log := (hs.three_log 2 (by omega)).1
    have hρ2 : collarRadius τ 2 < 1 / 16 :=
      (collarRadius_anti hs.admissible (Nat.zero_le 2)).trans_lt hs.rho_small
    have h9 : (9 : ℝ) * Real.log (τ 2) ^ 2 / τ 2 < 1 / 16 := by
      have h1 : (3 : ℝ) ^ 2 / τ 2 * Real.log (τ 2) ^ 2 = 9 * Real.log (τ 2) ^ 2 / τ 2 := by ring
      linarith only [h3log, hρ2, h1]
    have hsq : Real.log (τ 2) ^ 2 < τ 2 := by
      rw [div_lt_iff₀ (by linarith only [hτ2_gt100])] at h9
      nlinarith only [h9, sq_nonneg (Real.log (τ 2)), hτ2_gt100]
    have hlog2_pos : 0 < Real.log (τ 2) := by linarith only [hs.log_gt_40_k (by omega : 1 ≤ 2)]
    nlinarith only [h4C, hsq, hlog2_pos, hC_pos]
  have hlt : ‖deriv f₁ (riemannMapExt U ξ) - (deriv (riemannMapExt U) ξ)⁻¹‖ < 1 / τ 2 := by
    rw [hdiff_inv]
    have h1 : ‖deriv G ξ‖ / ‖deriv (riemannMapExt U) ξ‖ ≤ domainLipConst U * ‖deriv G ξ‖ := by
      rw [div_le_iff₀ hdφ_pos, mul_assoc, mul_comm ‖deriv G ξ‖, ← mul_assoc]
      have hC1 : (1 : ℝ) ≤ domainLipConst U * ‖deriv (riemannMapExt U) ξ‖ := by
        calc (1 : ℝ) = domainLipConst U * (domainLipConst U)⁻¹ := (mul_inv_cancel₀ hC_pos.ne').symm
          _ ≤ domainLipConst U * ‖deriv (riemannMapExt U) ξ‖ :=
              mul_le_mul_of_nonneg_left hdφ_bounds.1 hC_pos.le
      nlinarith only [hC1, norm_nonneg (deriv G ξ)]
    have h2 : domainLipConst U * ‖deriv G ξ‖ ≤
        domainLipConst U * ((1 / τ 2 ^ 2) / (collarRadius τ 1 / 2)) :=
      mul_le_mul_of_nonneg_left hG_der hC_pos.le
    have hll2_pos : 0 < Real.log (Real.log (τ 2)) :=
      lt_trans zero_lt_one (one_lt_log_log_tau hs.admissible (by omega))
    have h3 : domainLipConst U * ((1 / τ 2 ^ 2) / (collarRadius τ 1 / 2)) =
        2 * domainLipConst U * Real.log (Real.log (τ 2)) / τ 2 ^ 2 := by
      rw [collarRadius_apply, show (1 + 1 : ℕ) = 2 by rfl]; field_simp
    have h4 : 2 * domainLipConst U * Real.log (Real.log (τ 2)) / τ 2 ^ 2 < 1 / τ 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by linarith only [hτ2_gt100])]
      have hmul :=
        mul_le_mul_of_nonneg_left hll2_le (by positivity : (0 : ℝ) ≤ 2 * domainLipConst U)
      nlinarith only [hmul, hlog2_le, hτ2_gt100]
    exact lt_of_le_of_lt (h1.trans h2) (h3.trans_lt h4)
  have hinv_lo : (domainLipConst U)⁻¹ ≤ ‖(deriv (riemannMapExt U) ξ)⁻¹‖ := by
    rw [norm_inv]; exact inv_anti₀ hdφ_pos hdφ_bounds.2
  have hinv_hi : ‖(deriv (riemannMapExt U) ξ)⁻¹‖ ≤ domainLipConst U := by
    rw [norm_inv]
    exact (inv_anti₀ (inv_pos.mpr hC_pos) hdφ_bounds.1).trans_eq (inv_inv _)
  have htri1 := norm_sub_norm_le (deriv (riemannMapExt U) ξ)⁻¹ (deriv f₁ (riemannMapExt U ξ))
  rw [norm_sub_rev] at htri1
  have htri2 := norm_sub_norm_le (deriv f₁ (riemannMapExt U ξ)) (deriv (riemannMapExt U) ξ)⁻¹
  exact ⟨by linarith only [htri1, hinv_lo, hlt], by linarith only [htri2, hinv_hi, hlt]⟩

private lemma step_final_iterate {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hs : ScaleEnv U α τ) {p k : ℕ} (hp3 : p ≤ 3) (hk : 2 ≤ k)
    {f_prev f_k g_k : ℂ → ℂ} (hg_diff : Differentiable ℂ g_k)
    (hprev_k : ∀ z ∈ closure (collarDomain U τ k),
      ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k)
    (hfk_close : ∀ z ∈ closure (collarDomain U τ (k + 1)),
      ‖f_k^[k] z - f_prev^[k] z‖ < (3 : ℝ) ^ k / τ (k + 1))
    (hbtau2 : ∀ z ∈ Metric.ball (τ k : ℂ) 2,
      ‖f_k z - (midRadius τ k : ℂ) * g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤
        Real.exp (-τ k ^ α))
    (hgiia : ∀ z ∈ closure (collarDomain U τ (k + 1)),
      ‖(midRadius τ k : ℂ) * g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
        (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2)
    (hgiib : ∀ z ∈ closure (collarDomain U τ (k + 1)),
      ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
        ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
          Real.log (τ k) ^ p / (4 * τ k))
    {z : ℂ} (hz : z ∈ closure (collarDomain U τ (k + 1))) :
    ‖f_k^[k + 1] z - (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < (3 : ℝ) ^ (k + 1) / τ (k + 1) := by
  have hτk_gt100 := hs.tau_gt_100 (by omega : 1 ≤ k)
  have hτk1_gt100 := hs.tau_gt_100 (by omega : 1 ≤ k + 1)
  have hzk : z ∈ closure (collarDomain U τ k) := hs.closure_collarDomain_mono hU (Nat.le_succ k) hz
  have hprev_z := hprev_k z hzk
  have hfk_z := hfk_close z hz
  have hinv := hs.norm_riemannMapInv_le hU k hzk
  have hρk_small : collarRadius τ k < 1 / 16 :=
    (collarRadius_anti hs.admissible (Nat.zero_le k)).trans_lt hs.rho_small
  have h3k_lt := hs.three_pow_div_tau_lt (by omega : 1 ≤ k)
  have hτk_le_k1 := tau_mono hs.admissible (by omega : 1 ≤ k) (Nat.le_succ k)
  have h3k_k1 : (3 : ℝ) ^ k / τ (k + 1) ≤ (3 : ℝ) ^ k / τ k :=
    div_le_div_of_nonneg_left (by positivity) (by linarith only [hτk_gt100]) hτk_le_k1
  let rk := midRadius τ k
  have hrk_pos : 0 < rk := by
    dsimp [rk]
    linarith [(midRadius_bounds hs.admissible k).1, collarRadius_pos hs.admissible (k + 1)]
  have hrkC : (rk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrk_pos.ne'
  let H : ℂ → ℂ := fun ζ ↦ (rk : ℂ) * g_k ((ζ - (τ k : ℂ)) / (rk : ℂ))
  have hH_diff : Differentiable ℂ H :=
    (hg_diff.comp ((differentiable_id.sub_const _).div_const _)).const_mul _
  have hfk_b2 : f_k^[k] z ∈ Metric.ball (τ k : ℂ) 2 := by
    rw [mem_ball, dist_eq_norm]
    have htri1 := norm_add_le (f_k^[k] z - f_prev^[k] z)
      (f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ)))
    rw [sub_add_sub_cancel] at htri1
    have htri2 := norm_add_le (f_k^[k] z - (riemannMapInv U z + (τ k : ℂ))) (riemannMapInv U z)
    rw [show f_k^[k] z - (riemannMapInv U z + (τ k : ℂ)) + riemannMapInv U z =
      f_k^[k] z - (τ k : ℂ) by ring] at htri2
    linarith only [htri1, htri2, hfk_z, hprev_z, hinv, hρk_small, h3k_lt, h3k_k1]
  have hterm1 : ‖f_k (f_k^[k] z) - H (f_k^[k] z)‖ ≤ Real.exp (-τ k ^ α) := hbtau2 _ hfk_b2
  have hseg_d : ∀ ζ ∈ segment ℝ (f_prev^[k] z) (f_k^[k] z), ‖deriv H ζ‖ ≤ 3 / 2 := by
    intro ζ hζ
    have hdist : ‖ζ - f_prev^[k] z‖ ≤ ‖f_k^[k] z - f_prev^[k] z‖ := by
      rw [segment_eq_image] at hζ; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hζ
      rw [show (1 - t) • f_prev^[k] z + t • f_k^[k] z - f_prev^[k] z =
        t • (f_k^[k] z - f_prev^[k] z) by module, norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    have hζ_ball : ζ ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10) := by
      rw [mem_ball, dist_eq_norm]
      linarith only [hdist, hfk_z, h3k_k1, h3k_lt, collarRadius_pos hs.admissible k]
    have hdH : deriv H ζ = deriv g_k ((ζ - (τ k : ℂ)) / (rk : ℂ)) := by
      have hlin : HasDerivAt (fun w : ℂ ↦ (w - (τ k : ℂ)) / (rk : ℂ)) ((rk : ℂ)⁻¹) ζ := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_id ζ).sub_const (τ k : ℂ)).mul_const ((rk : ℂ)⁻¹)
      have h := ((hg_diff _).hasDerivAt.comp ζ hlin).const_mul (rk : ℂ)
      rw [mul_left_comm, mul_inv_cancel₀ hrkC, mul_one] at h
      exact h.deriv
    rw [hdH]
    have hgb := hgiib z hz ζ hζ_ball
    have hlt48 := hs.log_pow_div_tau_lt hp3 (by omega : 1 ≤ k)
    have htri := norm_sub_norm_le (deriv g_k ((ζ - (τ k : ℂ)) / (rk : ℂ))) 1
    rw [norm_one] at htri
    linarith only [htri, hgb, hlt48,
      show Real.log (τ k) ^ p / (4 * τ k) = (1 / 4 : ℝ) * (Real.log (τ k) ^ p / τ k) by ring]
  have hterm2 : ‖H (f_k^[k] z) - H (f_prev^[k] z)‖ < (3 / 2 : ℝ) * ((3 : ℝ) ^ k / τ (k + 1)) :=
    (Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (C := 3 / 2)
      (fun ζ _ ↦ hH_diff ζ) hseg_d (convex_segment _ _)
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)).trans_lt
      (mul_lt_mul_of_pos_left hfk_z (by norm_num))
  have hterm3 : ‖H (f_prev^[k] z) - (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) := by
    have h1 := hgiia z hz
    have h2 : 1 / τ (k + 1) ^ 2 ≤ 1 / τ (k + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith only [hτk1_gt100])
        (by nlinarith only [hτk1_gt100])
    exact h1.trans_le h2
  have hexp_lt : Real.exp (-τ k ^ α) < 1 / τ (k + 1) := by
    have := hs.two_exp_neg_lt k (by omega)
    linarith only [this, Real.exp_pos (-τ k ^ α)]
  have h3k_ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ k :=
    (by norm_num : (3 : ℝ) = (3 : ℝ) ^ 1).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have htri1 := norm_add_le (f_k (f_k^[k] z) - H (f_k^[k] z))
    (H (f_k^[k] z) - (riemannMapInv U z + (τ (k + 1) : ℂ)))
  rw [sub_add_sub_cancel] at htri1
  have htri2 := norm_add_le (H (f_k^[k] z) - H (f_prev^[k] z))
    (H (f_prev^[k] z) - (riemannMapInv U z + (τ (k + 1) : ℂ)))
  rw [sub_add_sub_cancel] at htri2
  have hdiv_3 : 2 * (1 / τ (k + 1)) < (3 : ℝ) ^ k / τ (k + 1) := by
    rw [show 2 * (1 / τ (k + 1)) = 2 / τ (k + 1) by ring]
    exact div_lt_div_of_pos_right (by linarith only [h3k_ge3]) (by linarith only [hτk1_gt100])
  have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k / τ (k + 1) :=
    div_pos (by positivity) (by linarith only [hτk1_gt100])
  rw [Function.iterate_succ_apply', pow_succ']
  linarith only [htri1, htri2, hterm1, hterm2, hterm3, hexp_lt, hdiv_3, h3k_pos,
    show 3 * (3 : ℝ) ^ k / τ (k + 1) = 3 * ((3 : ℝ) ^ k / τ (k + 1)) by ring]

private lemma exists_sequence_core {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) {p : ℕ}
    (hp2 : 2 ≤ p) (hp3 : p ≤ 3) {C_g : ℝ}
    {τ : ℕ → ℝ} (hs : ScaleEnv U α τ)
    (hbase : ∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧
      (∀ z ∈ closure (collarDomain U τ 1),
        ‖f₁ z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
      (∀ z ∈ closure (collarDomain U τ 2),
        ‖f₁^[2] z - (riemannMapInv U z + (τ 2 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
      (∀ z ∈ closure (collarDomain U τ 2),
        ∀ w ∈ Metric.ball (f₁ z) (collarRadius τ 1 / 10),
          ‖deriv f₁ w - 1‖ < Real.log (τ 1) ^ 2 / (4 * τ 1)) ∧
      (∀ z : ℂ, 2 * τ 1 ≤ ‖z‖ → ‖f₁ z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ 1 ^ 6) ∧
      (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1, ‖f₁ z - (-(τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
      (∀ a ∈ boundaryNet U τ 1,
        Set.MapsTo f₁ (Metric.ball (f₁ a) (collarRadius τ 1 ^ 2))
          (Metric.ball (-(τ 1 : ℂ)) (1 / 2))))
    (hstep : ∀ k : ℕ, 2 ≤ k → ∀ f_prev : ℂ → ℂ,
      Differentiable ℂ f_prev →
      (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
        ‖f_prev z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ (k - 1) ^ 6) →
      (∀ z ∈ closure (collarDomain U τ k),
        ‖f_prev^[k] z - (riemannMapInv U z + (τ k : ℂ))‖ < (3 : ℝ) ^ k / τ k) →
      ∃ f_k g_k : ℂ → ℂ, Differentiable ℂ f_k ∧ Differentiable ℂ g_k ∧
        (∀ z ∈ closure (collarDomain U τ (k + 1)), ‖(midRadius τ k : ℂ) *
            g_k ((f_prev^[k] z - (τ k : ℂ)) / (midRadius τ k : ℂ)) -
          (riemannMapInv U z + (τ (k + 1) : ℂ))‖ < 1 / τ (k + 1) ^ 2) ∧
        (∀ z ∈ closure (collarDomain U τ (k + 1)),
          ∀ w ∈ Metric.ball (f_prev^[k] z) (collarRadius τ k / 10),
            ‖deriv g_k ((w - (τ k : ℂ)) / (midRadius τ k : ℂ)) - 1‖ <
              Real.log (τ k) ^ p / (4 * τ k)) ∧
        (∀ z ∈ Metric.closedBall 0 (2 * τ (k - 1) + 1), ‖f_k z - f_prev z‖ < 1 / τ (k + 1)) ∧
        (∀ z ∈ Metric.ball (τ k : ℂ) 2, ‖f_k z - (midRadius τ k : ℂ) *
          g_k ((z - (τ k : ℂ)) / (midRadius τ k : ℂ))‖ ≤ Real.exp (-τ k ^ α)) ∧
        (∀ z : ℂ, 2 * τ k ≤ ‖z‖ → ‖f_k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
        (∀ a ∈ boundaryNet U τ k, Set.MapsTo f_k (Metric.ball (f_prev^[k] a)
          (collarRadius τ k ^ 2)) (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
        (exactOrder = true → ‖f_k (-(τ k : ℂ)) -
          ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
        (∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖f_k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α))) :
    ∃ f : ℕ → ℂ → ℂ,
      (∀ k ≥ 1, Differentiable ℂ (f k)) ∧
      (∀ k ≥ 2, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
        ‖f k z - f (k - 1) z‖ < 1 / τ (k + 1)) ∧
      (∀ k ≥ 1, ∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
        ‖f k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
      (∀ z ∈ closure (collarDomain U τ 1),
        ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
      (∀ k ≥ 2, ∀ j, 1 ≤ j → j ≤ k - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
        ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ‖(f k)^[ν] z - (f j)^[ν] z‖ <
            (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) ∧
          (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) <
            2 * (3 : ℝ) ^ ν / τ (j + 2)) ∧
      (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ (k + 1)),
        ‖(f k)^[k + 1] z - (riemannMapInv U z + (τ (k + 1) : ℂ))‖ <
          (3 : ℝ) ^ (k + 1) / τ (k + 1)) ∧
      (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ 2),
        (domainLipConst U)⁻¹ - ∑ j ∈ Finset.Icc 1 k, 1 / τ (j + 1) < ‖deriv (f k) z‖ ∧
        ‖deriv (f k) z‖ < domainLipConst U + ∑ j ∈ Finset.Icc 1 k, 1 / τ (j + 1)) ∧
      (∀ k ≥ 1, ∀ ν, 1 ≤ ν → ν ≤ k → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ∀ w ∈ Metric.ball ((f k)^[ν] z)
          (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
          ‖deriv (f k) w - 1‖ <
            Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1)) ∧
      (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1, ‖f 1 z - (-(τ 1 : ℂ))‖ < 1 / τ 1) ∧
      (∀ k ≥ 1, ∀ a ∈ boundaryNet U τ k,
        Set.MapsTo (f k) (Metric.ball ((f (max 1 (k - 1)))^[k] a) (collarRadius τ k ^ 2))
          (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
      (exactOrder = true → ∀ k ≥ 2, ‖f k (-(τ k : ℂ)) -
        ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
      (∀ k ≥ 2, ∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ → ‖f k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  classical
  let Inv : ℕ → (ℕ → ℂ → ℂ) → Prop := fun k F ↦
    (∀ m, 1 ≤ m → m ≤ k → Differentiable ℂ (F m)) ∧
    (∀ m, 2 ≤ m → m ≤ k → ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
      ‖F m z - F (m - 1) z‖ < 1 / τ (m + 1)) ∧
    (∀ m, 1 ≤ m → m ≤ k → ∀ z : ℂ, 2 * τ m ≤ ‖z‖ →
      ‖F m z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ m ^ 6) ∧
    (∀ z ∈ closure (collarDomain U τ 1),
      ‖F 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
    (∀ m, 2 ≤ m → m ≤ k → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
      ∀ z ∈ closure (collarDomain U τ (ν + 1)),
        ‖(F m)^[ν] z - (F j)^[ν] z‖ < (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1)) ∧
    (∀ m, 1 ≤ m → m ≤ k → ∀ z ∈ closure (collarDomain U τ (m + 1)),
      ‖(F m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ < (3 : ℝ) ^ (m + 1) / τ (m + 1)) ∧
    (∀ m, 1 ≤ m → m ≤ k → ∀ z ∈ closure (collarDomain U τ 2),
      (domainLipConst U)⁻¹ - ∑ j ∈ Finset.Icc 1 m, 1 / τ (j + 1) < ‖deriv (F m) z‖ ∧
      ‖deriv (F m) z‖ < domainLipConst U + ∑ j ∈ Finset.Icc 1 m, 1 / τ (j + 1)) ∧
    (∀ m, 1 ≤ m → m ≤ k → ∀ ν, 1 ≤ ν → ν ≤ m → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
      ∀ w ∈ Metric.ball ((F m)^[ν] z)
        (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν m, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
        ‖deriv (F m) w - 1‖ <
          Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν m, 1 / τ (ℓ + 1)) ∧
    (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1, ‖F 1 z - (-(τ 1 : ℂ))‖ < 1 / τ 1) ∧
    (∀ m, 1 ≤ m → m ≤ k → ∀ a ∈ boundaryNet U τ m,
      Set.MapsTo (F m) (Metric.ball ((F (max 1 (m - 1)))^[m] a) (collarRadius τ m ^ 2))
        (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
    (exactOrder = true → ∀ m, 2 ≤ m → m ≤ k → ‖F m (-(τ m : ℂ)) -
      ((-Real.exp ((1 / 2 : ℝ) * (τ m / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (m + 1)) ∧
    (∀ m, 2 ≤ m → m ≤ k → ∀ z : ℂ, 2 * τ (m - 1) ≤ ‖z‖ → ‖F m z‖ ≤ Real.exp (C_g * ‖z‖ ^ α))
  have hτ1_gt100 := hs.tau_gt_100 le_rfl
  have hτ2_gt100 := hs.tau_gt_100 (by omega : 1 ≤ 2)
  have hC_ge2 := two_le_domainLipConst hU
  have hstep_rec : ∀ k : ℕ, 1 ≤ k → ∀ F : ℕ → ℂ → ℂ, Inv k F →
      ∃ F' : ℕ → ℂ → ℂ, Inv (k + 1) F' ∧ ∀ m ≤ k, F' m = F m := by
    intro k hk1 F hInv
    rcases hInv with ⟨hdiff, hsa, hsb, hsc1, hsc2, hsc3, hsd1, hsd2, hse1, hse2, hord, hgrow⟩
    have hfk_diff := hdiff k hk1 le_rfl
    have hfk_sb := hsb k hk1 le_rfl
    have hfk_sc3 := hsc3 k hk1 le_rfl
    obtain ⟨f_next, g_next, hf_diff, hg_diff, hgiia, hgiib, hfa, hbtau2, hfb, hfe, hfo, hfg⟩ :=
      hstep (k + 1) (by omega) (F k) hfk_diff (by simpa using hfk_sb) (by simpa using hfk_sc3)
    let F' : ℕ → ℂ → ℂ := fun m ↦ if m = k + 1 then f_next else F m
    have hF'_eq : ∀ m ≤ k, F' m = F m := fun m hm ↦ by simp [F', show m ≠ k + 1 by omega]
    have hF'_top : F' (k + 1) = f_next := by simp [F']
    have hdiff' : ∀ m, 1 ≤ m → m ≤ k + 1 → Differentiable ℂ (F' m) := fun m hm1 hmk ↦ by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rwa [hF'_top]
      · rw [hF'_eq m (by omega)]; exact hdiff m hm1 (by omega)
    have hsa' : ∀ m, 2 ≤ m → m ≤ k + 1 →
        ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (m - 1) + 1),
          ‖F' m z - F' (m - 1) z‖ < 1 / τ (m + 1) := fun m hm2 hmk z hz ↦ by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [hF'_top, show k + 1 - 1 = k by omega, hF'_eq k le_rfl]
        exact hfa z (by simpa using hz)
      · rw [hF'_eq m (by omega), hF'_eq (m - 1) (by omega)]; exact hsa m hm2 (by omega) z hz
    have hsb' : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ z : ℂ, 2 * τ m ≤ ‖z‖ →
        ‖F' m z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ m ^ 6 := fun m hm1 hmk z hz ↦ by
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [hF'_top]; exact hfb z hz
      · rw [hF'_eq m (by omega)]; exact hsb m hm1 (by omega) z hz
    have hsc1' : ∀ z ∈ closure (collarDomain U τ 1),
        ‖F' 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2 := by
      rw [hF'_eq 1 hk1]; exact hsc1
    have hprop := prop_4_6_core hU hs hp3 (show 2 ≤ k + 1 by omega) hdiff' hg_diff hsa' hsc1'
      (fun m hm2 hmk j hj1 hjm ν hν1 hνj z hz ↦ by
        rw [hF'_eq m (by omega), hF'_eq j (by omega)]
        exact hsc2 m hm2 (by omega) j hj1 hjm ν hν1 hνj z hz)
      (fun m hm1 hmk z hz ↦ by
        rw [hF'_eq m (by omega)]; exact hsc3 m hm1 (by omega) z hz)
      (fun ν hν1 hνk z hz w hw ↦ by
        rw [show k + 1 - 1 = k by omega, hF'_eq k le_rfl] at hw ⊢
        exact hsd2 k hk1 le_rfl ν hν1 (by omega) z hz w hw)
      (by simpa only [hF'_top] using hbtau2)
      (by simpa only [show k + 1 - 1 = k by omega, hF'_eq k le_rfl] using hgiib)
    have hsc2' : ∀ m, 2 ≤ m → m ≤ k + 1 → ∀ j, 1 ≤ j → j ≤ m - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
        ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ‖(F' m)^[ν] z - (F' j)^[ν] z‖ <
            (3 : ℝ) ^ ν * ∑ r ∈ Finset.Icc (j + 1) m, 1 / τ (r + 1) := by
      intro m hm2 hmk j hj1 hjm ν hν1 hνj z hz
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rcases eq_or_lt_of_le hν1 with rfl | hν2
        · have hz_ball : ∀ r, j + 1 ≤ r → r ≤ k + 1 →
              z ∈ Metric.closedBall (0 : ℂ) (2 * τ (r - 1) + 1) := fun r hr1 _ ↦ by
            rw [mem_closedBall_zero_iff]
            linarith only [hs.norm_le_of_mem_closure_collarDomain hU 2 hz,
              hs.four_domainLipConst_lt_tau (by omega : 1 ≤ r - 1), hC_ge2]
          have htele : ‖F' (k + 1) z - F' j z‖ <
              ∑ r ∈ Finset.Icc (j + 1) (k + 1), 1 / τ (r + 1) := by
            have hgen : ∀ n, j + 1 ≤ n → n ≤ k + 1 →
                ‖F' n z - F' j z‖ < ∑ r ∈ Finset.Icc (j + 1) n, 1 / τ (r + 1) := by
              intro n; induction n with
              | zero => omega
              | succ n ihn =>
                intro hn1 hnk
                by_cases heq : n = j
                · subst heq
                  rw [Finset.Icc_self, Finset.sum_singleton]
                  simpa only [Nat.add_sub_cancel] using
                    hsa' (n + 1) (by omega) hnk z (hz_ball (n + 1) le_rfl hnk)
                · have hIcc : Finset.Icc (j + 1) (n + 1) =
                      insert (n + 1) (Finset.Icc (j + 1) n) := by
                    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hIcc, Finset.sum_insert (by simp)]
                  have htri := norm_add_le (F' (n + 1) z - F' n z) (F' n z - F' j z)
                  rw [sub_add_sub_cancel] at htri
                  have hstep_n : ‖F' (n + 1) z - F' n z‖ < 1 / τ (n + 2) := by
                    simpa only [Nat.add_sub_cancel] using
                      hsa' (n + 1) (by omega) hnk z (hz_ball (n + 1) (by omega) hnk)
                  linarith only [htri, hstep_n, ihn (by omega) (by omega)]
            exact hgen (k + 1) (by omega) le_rfl
          have hsum_pos : 0 < ∑ r ∈ Finset.Icc (j + 1) (k + 1), 1 / τ (r + 1) :=
            Finset.sum_pos (fun r hr ↦ by
              have := hs.tau_gt_100 (by have := (Finset.mem_Icc.mp hr).1; omega : 1 ≤ r + 1)
              positivity) ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
          simp only [Function.iterate_one, pow_one]
          linarith only [htele, hsum_pos]
        · exact ((hprop ν (by omega) (by omega)).2.1 j (by omega) (by omega) z hz).1
      · rw [hF'_eq m (by omega), hF'_eq j (by omega)]
        exact hsc2 m hm2 (by omega) j hj1 hjm ν hν1 hνj z hz
    have hsc3' : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ z ∈ closure (collarDomain U τ (m + 1)),
        ‖(F' m)^[m + 1] z - (riemannMapInv U z + (τ (m + 1) : ℂ))‖ <
          (3 : ℝ) ^ (m + 1) / τ (m + 1) := by
      intro m hm1 hmk z hz
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [hF'_top]
        have hfk_cl : ∀ w ∈ closure (collarDomain U τ (k + 2)),
            ‖f_next^[k + 1] w - (F k)^[k + 1] w‖ < (3 : ℝ) ^ (k + 1) / τ (k + 2) := fun w hw ↦ by
          have h := hsc2' (k + 1) (by omega) le_rfl k hk1 (by omega) (k + 1) (by omega) le_rfl w hw
          rwa [hF'_top, hF'_eq k le_rfl, Finset.Icc_self, Finset.sum_singleton, mul_one_div] at h
        exact step_final_iterate hU hs hp3 (by omega) hg_diff hfk_sc3 hfk_cl hbtau2 hgiia hgiib hz
      · rw [hF'_eq m (by omega)]; exact hsc3 m hm1 (by omega) z hz
    have hsd1' : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ z ∈ closure (collarDomain U τ 2),
        (domainLipConst U)⁻¹ - ∑ j ∈ Finset.Icc 1 m, 1 / τ (j + 1) < ‖deriv (F' m) z‖ ∧
        ‖deriv (F' m) z‖ < domainLipConst U + ∑ j ∈ Finset.Icc 1 m, 1 / τ (j + 1) := by
      intro m hm1 hmk z hz
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · have hcb : Metric.closedBall z (3 / 2) ⊆ Metric.closedBall (0 : ℂ) (2 * τ k + 1) := by
          intro ζ hζ
          rw [mem_closedBall, dist_eq_norm] at hζ; rw [mem_closedBall_zero_iff]
          have htri := norm_add_le (ζ - z) z; rw [sub_add_cancel] at htri
          linarith only [htri, hζ, hs.norm_le_of_mem_closure_collarDomain hU 2 hz,
            hs.four_domainLipConst_lt_tau hk1, hC_ge2]
        have hder := deriv_sub_norm_lt_of_sa (M := 1 / τ (k + 2))
          (hdiff' (k + 1) (by omega) le_rfl) hfk_diff
          (by have := hs.tau_gt_100 (by omega : 1 ≤ k + 2); positivity) hcb
          (by simpa only [hF'_top, Nat.add_sub_cancel] using hfa)
        have hprev := hsd1 k hk1 le_rfl z hz
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have htri1 := norm_sub_norm_le (deriv (F k) z) (deriv (F' (k + 1)) z)
        rw [norm_sub_rev] at htri1
        have htri2 := norm_sub_norm_le (deriv (F' (k + 1)) z) (deriv (F k) z)
        exact ⟨by linarith only [htri1, hder, hprev.1], by linarith only [htri2, hder, hprev.2]⟩
      · rw [hF'_eq m (by omega)]; exact hsd1 m hm1 (by omega) z hz
    have hsd2' : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ ν, 1 ≤ ν → ν ≤ m →
        ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ∀ w ∈ Metric.ball ((F' m)^[ν] z)
            (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν m, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
            ‖deriv (F' m) w - 1‖ <
              Real.log (τ ν) ^ p / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν m, 1 / τ (ℓ + 1) := by
      intro m hm1 hmk ν hν1 hνm z hz w hw
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rcases eq_or_lt_of_le hν1 with rfl | hν2
        · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (2 * τ k + 1) := by
            rw [mem_closedBall_zero_iff]
            linarith only [hs.norm_le_of_mem_closure_collarDomain hU 2 hz,
              hs.four_domainLipConst_lt_tau hk1, hC_ge2]
          have hfz := hfa z (by simpa using hz_ball)
          have hw_prev : w ∈ Metric.ball ((F k)^[1] z)
              (collarRadius τ 1 / 10 - ∑ ℓ ∈ Finset.Icc 1 k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)) := by
            rw [hIcc, Finset.sum_insert (by simp), mem_ball, dist_eq_norm,
              Function.iterate_one, hF'_top] at hw
            rw [mem_ball, dist_eq_norm, Function.iterate_one]
            have htri := norm_add_le (w - f_next z) (f_next z - F k z)
            rw [sub_add_sub_cancel] at htri
            have h13 : 1 / τ (k + 2) ≤ (3 : ℝ) ^ (k + 1) / τ (k + 2) :=
              div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num))
                (by linarith only [hs.tau_gt_100 (by omega : 1 ≤ k + 2)])
            linarith only [htri, hw, hfz, h13]
          have hcb : Metric.closedBall w (3 / 2) ⊆ Metric.closedBall (0 : ℂ) (2 * τ k + 1) := by
            intro ζ hζ
            rw [mem_closedBall, dist_eq_norm] at hζ; rw [mem_closedBall_zero_iff]
            have hfk1 := iterate_approx_riemannMapInv hU hs (show 2 ≤ k + 1 by omega) hsc1
              (fun m hm2 hmk' j hj1 hjm r hr1 hrj x hx ↦ hsc2 m hm2 (by omega) j hj1 hjm r hr1 hrj x
                hx)
              (fun m hm1 hmk' x hx ↦ hsc3 m hm1 (by omega) x hx) le_rfl (by omega) hz
            have hinv := hs.norm_riemannMapInv_le hU 2 hz
            have hρ2_lt := collarRadius_lt_one hs.admissible 2
            have hρ1_lt := collarRadius_lt_one hs.admissible 1
            have h3_lt := hs.three_pow_div_tau_lt le_rfl
            have hτ1_le_k := tau_mono hs.admissible le_rfl hk1
            have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 k, (3 : ℝ) ^ ℓ / τ (ℓ + 1) :=
              Finset.sum_nonneg fun ℓ hℓ ↦ by
                have := hs.tau_gt_100 (by have := (Finset.mem_Icc.mp hℓ).1; omega : 1 ≤ ℓ + 1)
                positivity
            rw [mem_ball, dist_eq_norm] at hw_prev
            rw [show k + 1 - 1 = k by omega] at hfk1
            have htri1 := norm_add_le (ζ - w) (w - (F k)^[1] z)
            rw [sub_add_sub_cancel] at htri1
            have htri2 := norm_add_le (ζ - (F k)^[1] z)
              ((F k)^[1] z - (riemannMapInv U z + (τ 1 : ℂ)))
            rw [sub_add_sub_cancel] at htri2
            have htri3 := norm_add_le (ζ - (riemannMapInv U z + (τ 1 : ℂ)))
              (riemannMapInv U z + (τ 1 : ℂ))
            rw [sub_add_cancel] at htri3
            have htri4 := norm_add_le (riemannMapInv U z) (τ 1 : ℂ)
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith only [hτ1_gt100])] at htri4
            linarith only [htri1, htri2, htri3, htri4, hζ, hw_prev, hfk1, hinv, hρ2_lt, hρ1_lt,
              h3_lt, hτ1_gt100, hτ1_le_k, hsum_nn,
              show 2 * (3 : ℝ) ^ 1 / τ 1 = 2 * ((3 : ℝ) ^ 1 / τ 1) by ring]
          have hder := deriv_sub_norm_lt_of_sa (M := 1 / τ (k + 2))
            (hdiff' (k + 1) (by omega) le_rfl) hfk_diff
            (by have := hs.tau_gt_100 (by omega : 1 ≤ k + 2); positivity) hcb
            (by simpa only [hF'_top, Nat.add_sub_cancel] using hfa)
          have hprev := hsd2 k hk1 le_rfl 1 le_rfl hk1 z hz w hw_prev
          have htri := norm_add_le (deriv (F' (k + 1)) w - deriv (F k) w) (deriv (F k) w - 1)
          rw [sub_add_sub_cancel] at htri
          rw [hIcc, Finset.sum_insert (by simp)]
          linarith only [htri, hder, hprev]
        · exact ((hprop ν (by omega) hνm).2.2 z hz w hw).1
      · rw [hF'_eq m (by omega)] at hw ⊢; exact hsd2 m hm1 (by omega) ν hν1 hνm z hz w hw
    refine ⟨F', ⟨hdiff', hsa', hsb', hsc1', hsc2', hsc3', hsd1', hsd2',
      by rw [hF'_eq 1 hk1]; exact hse1, ?_, ?_, ?_⟩, hF'_eq⟩
    · intro m hm1 hmk a ha
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [hF'_top, show max 1 (k + 1 - 1) = k by omega, hF'_eq k le_rfl]
        exact hfe a ha
      · rw [hF'_eq m (by omega), hF'_eq (max 1 (m - 1)) (by omega)]
        exact hse2 m hm1 (by omega) a ha
    · intro hex m hm2 hmk
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [hF'_top]; exact hfo hex
      · rw [hF'_eq m (by omega)]; exact hord hex m hm2 (by omega)
    · intro m hm2 hmk z hz
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [hF'_top]; exact hfg z hz
      · rw [hF'_eq m (by omega)]; exact hgrow m hm2 (by omega) z hz
  have hbase_inv : ∃ F₁ : ℕ → ℂ → ℂ, Inv 1 F₁ := by
    obtain ⟨f₁, hf₁_diff, h1c1, h1c3, h1d2, h1b, h1e1, h1e2⟩ := hbase
    refine ⟨fun _ ↦ f₁, fun m hm1 hm ↦ by exact hf₁_diff, fun m hm2 hm ↦ by omega,
      fun m hm1 hm ↦ by rw [show m = 1 by omega]; exact h1b, h1c1,
      fun m hm2 hm ↦ by omega, ?_, ?_, ?_, ?_, ?_, fun _ m hm2 hm ↦ by omega,
      fun m hm2 hm ↦ by omega⟩
    · intro m hm1 hm z hz
      rw [show m = 1 by omega]
      have h1 := h1c3 z (by simpa [show m = 1 by omega] using hz)
      have h2 : 1 / τ 2 ^ 2 < (3 : ℝ) ^ 2 / τ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by linarith only [hτ2_gt100])]
        nlinarith only [hτ2_gt100]
      exact h1.trans h2
    · intro m hm1 hm z hz
      rw [show m = 1 by omega, Finset.Icc_self, Finset.sum_singleton]
      exact base_deriv_U2_bounds hU hs hf₁_diff h1c1 hz
    · intro m hm1 hm ν hν1 hνm z hz w hw
      obtain rfl : m = 1 := by omega
      obtain rfl : ν = 1 := by omega
      rw [Finset.Icc_self, Finset.sum_singleton] at hw ⊢
      rw [Function.iterate_one] at hw
      have hw' : w ∈ Metric.ball (f₁ z) (collarRadius τ 1 / 10) :=
        Metric.ball_subset_ball (by
          have : (0 : ℝ) ≤ (3 : ℝ) ^ 1 / τ 2 := by positivity
          linarith only [this]) hw
      have h1 := h1d2 z hz w hw'
      have hlog1 : 1 ≤ Real.log (τ 1) := by linarith only [hs.log_gt_40]
      have hpow : Real.log (τ 1) ^ 2 ≤ Real.log (τ 1) ^ p := pow_le_pow_right₀ hlog1 hp2
      have hdiv : Real.log (τ 1) ^ 2 / (4 * τ 1) ≤ Real.log (τ 1) ^ p / (2 * τ 1) :=
        (div_le_div_of_nonneg_right hpow (by linarith only [hτ1_gt100])).trans
          (div_le_div_of_nonneg_left (by positivity) (by linarith only [hτ1_gt100])
            (by linarith only [hτ1_gt100]))
      have hpos2 : 0 < 1 / τ 2 := by positivity
      linarith only [h1, hdiv, hpos2]
    · intro z hz
      have h1 := h1e1 z hz
      have h2 : 1 / τ 2 ^ 2 ≤ 1 / τ 1 :=
        div_le_div_of_nonneg_left zero_le_one (by linarith only [hτ1_gt100]) (by
          have h12 := tau_mono hs.admissible le_rfl (by omega : 1 ≤ 2)
          nlinarith only [h12, hτ2_gt100])
      exact h1.trans_le h2
    · intro m hm1 hm a ha
      obtain rfl : m = 1 := by omega
      simpa only [Function.iterate_one] using h1e2 a ha
  let chain : ∀ n : ℕ, { F : ℕ → ℂ → ℂ // Inv (n + 1) F } := fun n ↦
    Nat.rec ⟨Classical.choose hbase_inv, Classical.choose_spec hbase_inv⟩
      (fun k ih ↦
        let h := hstep_rec (k + 1) (by omega) ih.1 ih.2
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩) n
  have hchain_agree : ∀ n m, m ≤ n + 1 → (chain (n + 1)).1 m = (chain n).1 m := fun n m hm ↦ by
    change (Classical.choose (hstep_rec (n + 1) (by omega) (chain n).1 (chain n).2)) m = _
    exact (Classical.choose_spec (hstep_rec (n + 1) (by omega) (chain n).1 (chain n).2)).2 m hm
  have hchain_eq : ∀ a b m, m ≤ a + 1 → a ≤ b → (chain b).1 m = (chain a).1 m := by
    intro a b m hm hab
    induction hab with
    | refl => rfl
    | @step b' hab' ih =>
      exact (hchain_agree b' m (Nat.le_trans hm (Nat.add_le_add_right hab' 1))).trans ih
  let f : ℕ → ℂ → ℂ := fun k ↦ (chain k).1 k
  have hf_eq : ∀ k m, m ≤ k + 1 → f m = (chain k).1 m := fun k m hm ↦ by
    rcases le_or_gt m k with hmk | hkm
    · exact (hchain_eq m k m (by omega) hmk).symm
    · have hm_eq : m = k + 1 := by omega
      subst hm_eq
      exact hchain_agree k (k + 1) le_rfl
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [hf_eq k k (by omega)]; exact (chain k).2.1 k hk (by omega)
  · intro k hk z hz
    rw [hf_eq k k (by omega), hf_eq k (k - 1) (by omega)]
    exact (chain k).2.2.1 k hk (by omega) z hz
  · intro k hk z hz; rw [hf_eq k k (by omega)]; exact (chain k).2.2.2.1 k hk (by omega) z hz
  · intro z hz; rw [hf_eq 1 1 (by omega)]; exact (chain 1).2.2.2.2.1 z hz
  · intro k hk j hj1 hjk ν hν1 hνj z hz
    have hsum_lt := sum_Icc_inv_tau_lt hs.admissible hs.pow4 (by linarith only [hτ1_gt100])
      (a := j + 1) (b := k) (by omega) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hf_eq k k (by omega), hf_eq k j (by omega)]
      exact (chain k).2.2.2.2.2.1 k hk (by omega) j hj1 hjk ν hν1 hνj z hz
    · calc (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1)
          < (3 : ℝ) ^ ν * (2 / τ (j + 2)) := mul_lt_mul_of_pos_left hsum_lt (by positivity)
        _ = 2 * (3 : ℝ) ^ ν / τ (j + 2) := by ring
  · intro k hk z hz; rw [hf_eq k k (by omega)]; exact (chain k).2.2.2.2.2.2.1 k hk (by omega) z hz
  · intro k hk z hz
    rw [hf_eq k k (by omega)]; exact (chain k).2.2.2.2.2.2.2.1 k hk (by omega) z hz
  · intro k hk ν hν1 hνk z hz w hw
    rw [hf_eq k k (by omega)] at hw ⊢
    exact (chain k).2.2.2.2.2.2.2.2.1 k hk (by omega) ν hν1 hνk z hz w hw
  · intro z hz; rw [hf_eq 1 1 (by omega)]; exact (chain 1).2.2.2.2.2.2.2.2.2.1 z hz
  · intro k hk a ha
    rw [hf_eq k k (by omega), hf_eq k (max 1 (k - 1)) (by omega)]
    exact (chain k).2.2.2.2.2.2.2.2.2.2.1 k hk (by omega) a ha
  · intro hex k hk
    rw [hf_eq k k (by omega)]
    exact (chain k).2.2.2.2.2.2.2.2.2.2.2.1 hex k hk (by omega)
  · intro k hk z hz
    rw [hf_eq k k (by omega)]
    exact (chain k).2.2.2.2.2.2.2.2.2.2.2.2 k hk (by omega) z hz

/-- **Sequence construction theorem (`arXiv:2511.23343v1`, Theorem 4.3 / `\label{thm:sequence}`,
with Remark 5.1 exact-order option):** for every normalized analytic domain `U` and `α ∈ (0, 1)`,
there exists a threshold `T > 0` such that for any admissible scale sequence `τ` with `T < τ 1`,
there exists a sequence `f_k : ℂ → ℂ` of entire functions satisfying `(S_a)`–`(S_e)` (with cubic
logarithmic error in `(S_d)(ii)`) and, when `exactOrder = true`, the Remark 5.1 lower-growth target
at `-τ_k`. -/
theorem exists_sequence_of_entire_functions {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      ∃ f : ℕ → ℂ → ℂ,
        (∀ k ≥ 1, Differentiable ℂ (f k)) ∧
        (∀ k ≥ 2, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
          ‖f k z - f (k - 1) z‖ < 1 / τ (k + 1)) ∧
        (∀ k ≥ 1, ∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
          ‖f k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
        (∀ z ∈ closure (collarDomain U τ 1),
          ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
        (∀ k ≥ 2, ∀ j, 1 ≤ j → j ≤ k - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
          ∀ z ∈ closure (collarDomain U τ (ν + 1)),
            ‖(f k)^[ν] z - (f j)^[ν] z‖ <
              (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) ∧
            (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) <
              2 * (3 : ℝ) ^ ν / τ (j + 2)) ∧
        (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ (k + 1)),
          ‖(f k)^[k + 1] z - (riemannMapInv U z + (τ (k + 1) : ℂ))‖ <
            (3 : ℝ) ^ (k + 1) / τ (k + 1)) ∧
        (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ 2),
          (domainLipConst U)⁻¹ - ∑ j ∈ Finset.Icc 1 k, 1 / τ (j + 1) < ‖deriv (f k) z‖ ∧
          ‖deriv (f k) z‖ < domainLipConst U + ∑ j ∈ Finset.Icc 1 k, 1 / τ (j + 1)) ∧
        (∀ k ≥ 1, ∀ ν, 1 ≤ ν → ν ≤ k → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ∀ w ∈ Metric.ball ((f k)^[ν] z)
            (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
            ‖deriv (f k) w - 1‖ <
              Real.log (τ ν) ^ 3 / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1)) ∧
        (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1, ‖f 1 z - (-(τ 1 : ℂ))‖ < 1 / τ 1) ∧
        (∀ k ≥ 1, ∀ a ∈ boundaryNet U τ k,
          Set.MapsTo (f k) (Metric.ball ((f (max 1 (k - 1)))^[k] a) (collarRadius τ k ^ 2))
            (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
        (exactOrder = true → ∀ k ≥ 2, ‖f k (-(τ k : ℂ)) -
          ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
        (∃ C_g > 0, ∀ k ≥ 2, ∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
          ‖f k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  obtain ⟨T_env, hT_env, henv⟩ := exists_scaleEnv_threshold hU hα
  obtain ⟨T_base, _, hbase⟩ := exists_base_step_function hU hα
  obtain ⟨T_ind, _, C_g, hCg_pos, hind⟩ := exists_inductive_step_map_tight hU hα exactOrder
  refine ⟨max (max T_env T_base) T_ind,
    lt_of_lt_of_le hT_env (le_trans (le_max_left _ _) (le_max_left _ _)), fun τ hτ hT ↦ ?_⟩
  have hT_env' : T_env < τ 1 :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT_base' : T_base < τ 1 :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_ind' : T_ind < τ 1 := lt_of_le_of_lt (le_max_right _ _) hT
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_sequence_core hU hα exactOrder (by omega) le_rfl (C_g := C_g) (henv τ hτ hT_env')
      (by
        obtain ⟨f₁, h1, h2, h3, h4, h5, h6, h7⟩ := hbase τ hτ hT_base'
        exact ⟨f₁, h1, h2, h3, fun z hz w hw ↦ (h4 z hz w hw).1, h5, h6, h7⟩)
      (fun k hk f_prev hfd hfsb hfapp ↦ by
        obtain ⟨f_k, g_k, h1, h2, _, h4, h5, _, h7, h8, h9, h10, h11, h12⟩ :=
          hind τ hτ hT_ind' k hk f_prev hfd hfsb hfapp
        exact ⟨f_k, g_k, h1, h2, h4, fun z hz w hw ↦ (h5 z hz w hw).2.1, h7, h8, h9, h10, h11, h12⟩)
  exact ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, C_g, hCg_pos, h12⟩

/-- **Literal quadratic-logarithm Theorem 4.3 (`arXiv:2511.23343v1`, `\label{thm:sequence}`):**
under the fast-growth condition `8640 * 3 ^ k * log (log (τ (k + 1))) < log (τ k)`, achieves the
literal `Real.log (τ ν) ^ 2 / (2 * τ ν)` derivative-closeness bound in `(S_d)(ii)` alongside all
properties `(S_a)`–`(S_e)` and the Remark 5.1 exact-order target. -/
theorem exists_sequence_of_entire_functions_log_sq {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ T > 0, ∀ τ : ℕ → ℝ, IsAdmissibleScaleSeq α τ → T < τ 1 →
      (∀ k : ℕ, 1 ≤ k →
        8640 * (3 : ℝ) ^ k * Real.log (Real.log (τ (k + 1))) < Real.log (τ k)) →
      ∃ f : ℕ → ℂ → ℂ,
        (∀ k ≥ 1, Differentiable ℂ (f k)) ∧
        (∀ k ≥ 2, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * τ (k - 1) + 1),
          ‖f k z - f (k - 1) z‖ < 1 / τ (k + 1)) ∧
        (∀ k ≥ 1, ∀ z : ℂ, 2 * τ k ≤ ‖z‖ →
          ‖f k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) < 15 * ‖z‖ ^ 4 * τ k ^ 6) ∧
        (∀ z ∈ closure (collarDomain U τ 1),
          ‖f 1 z - (riemannMapInv U z + (τ 1 : ℂ))‖ < 1 / τ 2 ^ 2) ∧
        (∀ k ≥ 2, ∀ j, 1 ≤ j → j ≤ k - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
          ∀ z ∈ closure (collarDomain U τ (ν + 1)),
            ‖(f k)^[ν] z - (f j)^[ν] z‖ <
              (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) ∧
            (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / τ (m + 1) <
              2 * (3 : ℝ) ^ ν / τ (j + 2)) ∧
        (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ (k + 1)),
          ‖(f k)^[k + 1] z - (riemannMapInv U z + (τ (k + 1) : ℂ))‖ <
            (3 : ℝ) ^ (k + 1) / τ (k + 1)) ∧
        (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U τ 2),
          (domainLipConst U)⁻¹ - ∑ j ∈ Finset.Icc 1 k, 1 / τ (j + 1) < ‖deriv (f k) z‖ ∧
          ‖deriv (f k) z‖ < domainLipConst U + ∑ j ∈ Finset.Icc 1 k, 1 / τ (j + 1)) ∧
        (∀ k ≥ 1, ∀ ν, 1 ≤ ν → ν ≤ k → ∀ z ∈ closure (collarDomain U τ (ν + 1)),
          ∀ w ∈ Metric.ball ((f k)^[ν] z)
            (collarRadius τ ν / 10 - ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / τ (ℓ + 1)),
            ‖deriv (f k) w - 1‖ <
              Real.log (τ ν) ^ 2 / (2 * τ ν) + ∑ ℓ ∈ Finset.Icc ν k, 1 / τ (ℓ + 1)) ∧
        (∀ z ∈ Metric.closedBall (-(τ 1 : ℂ)) 1, ‖f 1 z - (-(τ 1 : ℂ))‖ < 1 / τ 1) ∧
        (∀ k ≥ 1, ∀ a ∈ boundaryNet U τ k,
          Set.MapsTo (f k) (Metric.ball ((f (max 1 (k - 1)))^[k] a) (collarRadius τ k ^ 2))
            (Metric.ball (-(τ 1 : ℂ)) (1 / 2))) ∧
        (exactOrder = true → ∀ k ≥ 2, ‖f k (-(τ k : ℂ)) -
          ((-Real.exp ((1 / 2 : ℝ) * (τ k / 2) ^ α) : ℝ) : ℂ)‖ < 1 / τ (k + 1)) ∧
        (∃ C_g > 0, ∀ k ≥ 2, ∀ z : ℂ, 2 * τ (k - 1) ≤ ‖z‖ →
          ‖f k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  obtain ⟨T_env, hT_env, henv⟩ := exists_scaleEnv_threshold hU hα
  obtain ⟨T_base, _, hbase⟩ := exists_base_step_function hU hα
  obtain ⟨T_ind, _, C_g, hCg_pos, hind⟩ := exists_inductive_step_map_log_sq hU hα exactOrder
  refine ⟨max (max T_env T_base) T_ind,
    lt_of_lt_of_le hT_env (le_trans (le_max_left _ _) (le_max_left _ _)), fun τ hτ hT hfast ↦ ?_⟩
  have hT_env' : T_env < τ 1 :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT_base' : T_base < τ 1 :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_ind' : T_ind < τ 1 := lt_of_le_of_lt (le_max_right _ _) hT
  obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    exists_sequence_core hU hα exactOrder le_rfl (by omega) (C_g := C_g) (henv τ hτ hT_env')
      (by
        obtain ⟨f₁, h1, h2, h3, h4, h5, h6, h7⟩ := hbase τ hτ hT_base'
        exact ⟨f₁, h1, h2, h3, fun z hz w hw ↦ (h4 z hz w hw).1, h5, h6, h7⟩)
      (fun k hk f_prev hfd hfsb hfapp ↦ by
        obtain ⟨f_k, g_k, h1, h2, _, h4, h5, _, h7, h8, h9, h10, h11, h12⟩ :=
          hind τ hτ hT_ind' hfast k hk f_prev hfd hfsb hfapp
        exact ⟨f_k, g_k, h1, h2, h4, fun z hz w hw ↦ (h5 z hz w hw).2.1, h7, h8, h9, h10, h11, h12⟩)
  exact ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, C_g, hCg_pos, h12⟩

/-- **Concrete instantiation of Theorem 4.3 on `doubleExpScaleSeq`:** for every normalized analytic
domain `U` and `α ∈ (0, 1)`, there exists an explicit `k₁ ≥ 18` such that `doubleExpScaleSeq k₁`
is admissible and admits a sequence `f_k` satisfying all literal `(S_a)`–`(S_e)` properties
(with `Real.log (τ ν) ^ 2 / (2 * τ ν)` in `(S_d)(ii)`) and the Remark 5.1 exact-order estimate. -/
theorem exists_sequence_of_entire_functions_doubleExp {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (exactOrder : Bool) :
    ∃ k₁ : ℕ, IsAdmissibleScaleSeq α (doubleExpScaleSeq k₁) ∧
      ∃ f : ℕ → ℂ → ℂ,
        (∀ k ≥ 1, Differentiable ℂ (f k)) ∧
        (∀ k ≥ 2, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * doubleExpScaleSeq k₁ (k - 1) + 1),
          ‖f k z - f (k - 1) z‖ < 1 / doubleExpScaleSeq k₁ (k + 1)) ∧
        (∀ k ≥ 1, ∀ z : ℂ, 2 * doubleExpScaleSeq k₁ k ≤ ‖z‖ →
          ‖f k z‖ ^ 2 * Real.exp (-‖z‖ ^ α) <
            15 * ‖z‖ ^ 4 * doubleExpScaleSeq k₁ k ^ 6) ∧
        (∀ z ∈ closure (collarDomain U (doubleExpScaleSeq k₁) 1),
          ‖f 1 z - (riemannMapInv U z + (doubleExpScaleSeq k₁ 1 : ℂ))‖ <
            1 / doubleExpScaleSeq k₁ 2 ^ 2) ∧
        (∀ k ≥ 2, ∀ j, 1 ≤ j → j ≤ k - 1 → ∀ ν, 1 ≤ ν → ν ≤ j + 1 →
          ∀ z ∈ closure (collarDomain U (doubleExpScaleSeq k₁) (ν + 1)),
            ‖(f k)^[ν] z - (f j)^[ν] z‖ <
              (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / doubleExpScaleSeq k₁ (m + 1) ∧
            (3 : ℝ) ^ ν * ∑ m ∈ Finset.Icc (j + 1) k, 1 / doubleExpScaleSeq k₁ (m + 1) <
              2 * (3 : ℝ) ^ ν / doubleExpScaleSeq k₁ (j + 2)) ∧
        (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U (doubleExpScaleSeq k₁) (k + 1)),
          ‖(f k)^[k + 1] z - (riemannMapInv U z + (doubleExpScaleSeq k₁ (k + 1) : ℂ))‖ <
            (3 : ℝ) ^ (k + 1) / doubleExpScaleSeq k₁ (k + 1)) ∧
        (∀ k ≥ 1, ∀ z ∈ closure (collarDomain U (doubleExpScaleSeq k₁) 2),
          (domainLipConst U)⁻¹ - ∑ j ∈ Finset.Icc 1 k, 1 / doubleExpScaleSeq k₁ (j + 1) <
            ‖deriv (f k) z‖ ∧
          ‖deriv (f k) z‖ <
            domainLipConst U + ∑ j ∈ Finset.Icc 1 k, 1 / doubleExpScaleSeq k₁ (j + 1)) ∧
        (∀ k ≥ 1, ∀ ν, 1 ≤ ν → ν ≤ k →
          ∀ z ∈ closure (collarDomain U (doubleExpScaleSeq k₁) (ν + 1)),
          ∀ w ∈ Metric.ball ((f k)^[ν] z)
            (collarRadius (doubleExpScaleSeq k₁) ν / 10 -
              ∑ ℓ ∈ Finset.Icc ν k, (3 : ℝ) ^ ℓ / doubleExpScaleSeq k₁ (ℓ + 1)),
            ‖deriv (f k) w - 1‖ <
              Real.log (doubleExpScaleSeq k₁ ν) ^ 2 / (2 * doubleExpScaleSeq k₁ ν) +
                ∑ ℓ ∈ Finset.Icc ν k, 1 / doubleExpScaleSeq k₁ (ℓ + 1)) ∧
        (∀ z ∈ Metric.closedBall (-(doubleExpScaleSeq k₁ 1 : ℂ)) 1,
          ‖f 1 z - (-(doubleExpScaleSeq k₁ 1 : ℂ))‖ < 1 / doubleExpScaleSeq k₁ 1) ∧
        (∀ k ≥ 1, ∀ a ∈ boundaryNet U (doubleExpScaleSeq k₁) k,
          Set.MapsTo (f k)
            (Metric.ball ((f (max 1 (k - 1)))^[k] a)
              (collarRadius (doubleExpScaleSeq k₁) k ^ 2))
            (Metric.ball (-(doubleExpScaleSeq k₁ 1 : ℂ)) (1 / 2))) ∧
        (exactOrder = true → ∀ k ≥ 2, ‖f k (-(doubleExpScaleSeq k₁ k : ℂ)) -
          ((-Real.exp ((1 / 2 : ℝ) * (doubleExpScaleSeq k₁ k / 2) ^ α) : ℝ) : ℂ)‖ <
            1 / doubleExpScaleSeq k₁ (k + 1)) ∧
        (∃ C_g > 0, ∀ k ≥ 2, ∀ z : ℂ, 2 * doubleExpScaleSeq k₁ (k - 1) ≤ ‖z‖ →
          ‖f k z‖ ≤ Real.exp (C_g * ‖z‖ ^ α)) := by
  obtain ⟨T, _, hseq⟩ := exists_sequence_of_entire_functions_log_sq hU hα exactOrder
  obtain ⟨K_fast, hfast⟩ := doubleExpScaleSeq_fast_log_tau
  obtain ⟨k₁, hadm, hgt⟩ :=
    exists_doubleExpScaleSeq_admissible hα (max T (doubleExpScaleSeq K_fast 1))
  have hT1 : T < doubleExpScaleSeq k₁ 1 := lt_of_le_of_lt (le_max_left _ _) hgt
  have hK_lt : doubleExpScaleSeq K_fast 1 < doubleExpScaleSeq k₁ 1 :=
    lt_of_le_of_lt (le_max_right _ _) hgt
  have hK_le : K_fast ≤ k₁ := by
    by_contra hlt
    have hk_le : k₁ ≤ K_fast := by omega
    have hpow : (2 : ℝ) ^ (1 + k₁) ≤ (2 : ℝ) ^ (1 + K_fast) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hle : doubleExpScaleSeq k₁ 1 ≤ doubleExpScaleSeq K_fast 1 := by
      simp only [doubleExpScaleSeq_apply]
      exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hpow)
    linarith only [hK_lt, hle]
  exact ⟨k₁, hadm, hseq (doubleExpScaleSeq k₁) hadm hT1 (fun k hk ↦ hfast k₁ hK_le k hk)⟩

end

end Papers.arxiv_2511_23343
