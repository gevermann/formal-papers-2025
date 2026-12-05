module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19583.ConsistencyZeroBounds

import Mathlib.Topology.Order.Compact

/-!
# Rank-Zero Overestimation Counterexample Refuting Theorem 2 of `arXiv:2510.19583v1`

Formalizes the constructive standard-Gaussian pure-noise disproof of Theorem 2
(`\label{thm:rank-selection-consistency-zero}`, `main.tex:287-307`) and its Gaussian
specialization (`main.tex:311-315`) for Roy, Ghosh, and Basu, *"Robust Rank Estimation for Noisy
Matrices"*, arXiv:2510.19583v1, under standard Lean axioms.

Whenever $\alpha > 0$, $c > 0$, and $1 < \alpha c$, the rank-one perturbation aligned with the
first-row score vector $\psi_\alpha(E_{0,\cdot})$ achieves an asymptotic DPD improvement of
$\frac{1+\alpha}{2p} \frac{c_2(\alpha)}{c_1(\alpha)} + o_P(1/p)$ over pure-noise rank zero,
strictly exceeding the DICMR rank-one penalty $\frac{1+1/c}{2p}\frac{c_2(\alpha)}{c_1(\alpha)} +
o_P(1/p)$. Consequently $P(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1)) \to 0$,
refuting the claimed asymptotic lower bound $\ge \frac{1}{2} + \frac{1}{2}\max\{0, 1 -
t_\alpha^{-2}\} \ge \frac{1}{2}$.

## Main declarations

* `Papers.«arxiv-2510.19583».dicmrZeroLowerBoundFormula_ge_half`: verifies that the claimed
  Theorem 2 lower bound is always at least $1 / 2$.
* `Papers.«arxiv-2510.19583».rank_selection_consistency_zero_refuted`: proves
  $P(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1)) \to 0$ whenever
  $\alpha > 0$, $c > 0$, $1 < \alpha c$, and $(\widehat{\boldsymbol{\theta}}_0,
  \widehat{\boldsymbol{\theta}}_1)$ optimize the Gaussian DPD objective over the $(np)^{3/8}$
  amplitude / $[\sigma_0/2, 2\sigma_0]$ scale box under i.i.d. standard Gaussian noise.
* `Papers.«arxiv-2510.19583».not_dicmrNormal_rank_zero_lower_bound`: explicit `¬ ∃ q, ...`
  disproof of the claimed Theorem 2 asymptotic lower bound under `[l.NeBot]`.
* `Papers.«arxiv-2510.19583».exists_gaussian_rank_zero_estimator_witness`: explicit non-vacuity
  witness on Gaussian product spaces with $\sigma_0^2 = (np)^{-1/2}$ and genuine compact-box DPD
  minimizers satisfying every hypothesis jointly.
* `Papers.«arxiv-2510.19583».not_thm_rank_selection_consistency_zero`: hypothesis-free `¬ (...)`
  disproof of the Theorem 2 asymptotic lower bound on compact-box Gaussian DPD minimizers.

## Source correspondence

* Section 4.1, Theorem 2 (`\label{thm:rank-selection-consistency-zero}`, `main.tex:287-307`) and
  Gaussian specialization (`main.tex:311-315`), Appendix A.2 (`\label{appendix:rank-proof-zero}`,
  `main.tex:555-620`).

## Formalization notes

* Section 4.1 (`thm:rank-selection-consistency-zero`) and Appendix A.2 (`main.tex:567`): treating
  the data-dependent minimizer $(\widehat{\lambda}_1, \widehat{\mathbf{u}}_1,
  \widehat{\mathbf{v}}_1)$ as independent of the noise matrix entries invalidates the claimed
  lower bound $\ge \frac{1}{2}$ whenever $1 < \alpha c$
  (`not_dicmrNormal_rank_zero_lower_bound`, `not_thm_rank_selection_consistency_zero`,
  `exists_gaussian_rank_zero_estimator_witness`).
-/

public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-- The claimed Theorem 2 / Figure 1 asymptotic lower bound formula is always at least $1 / 2$. -/
theorem dicmrZeroLowerBoundFormula_ge_half (t : ℝ) :
    (1 / 2 : ℝ) ≤ dicmrZeroLowerBoundFormula t := by
  rw [dicmrZeroLowerBoundFormula_def]
  linarith [le_max_left (0 : ℝ) (1 - t ^ (-2 : ℝ))]

/-- **Refutation of Theorem 2 (`thm:rank-selection-consistency-zero`, `main.tex:287-307`)**:
under pure i.i.d. standard Gaussian noise with $\alpha > 0$, $c > 0$, and $1 < \alpha c$, any
pair $(\widehat{\boldsymbol{\theta}}_0, \widehat{\boldsymbol{\theta}}_1)$ minimizing the Gaussian
DPD objective on the parameter box $\sigma \in [\sigma_0/2, 2\sigma_0]$, $|\lambda_1| \le
(np)^{3/8} \sigma_0$ satisfies $P(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1))
\to 0$, refuting the claimed lower bound $\ge \frac{1}{2} + \frac{1}{2}\max\{0, 1 - t_\alpha^{-2}\}
\ge \frac{1}{2}$. -/
theorem rank_selection_consistency_zero_refuted
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {c : ℝ}
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c))
    (hc : 0 < c) {α : ℝ} (hα : 0 < α) (hαc : 1 < α * c)
    {σ₀ : ι → ℝ} (hσ₀ : ∀ m, 0 < σ₀ m)
    {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (gaussianReal 0 1) (P m))
    {θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0}
    (hθ₀_box : ∀ m ω, (1 / 2 : ℝ) * σ₀ m ≤ (θ₀ m ω).sigma ∧ (θ₀ m ω).sigma ≤ 2 * σ₀ m)
    (hθ₀_opt : ∀ m ω,
      dpdObjective (gaussianPDFReal 0 1) α (θ₀ m ω)
          (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤
        dpdObjective (gaussianPDFReal 0 1) α (⟨⟨0, 0, 0⟩, σ₀ m⟩ : NoisyCompactSVD (n m) (p m) 0)
          (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω))
    {θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1}
    (hθ₁_orth : ∀ m ω, (θ₁ m ω).U.IsOrthonormalCols ∧ (θ₁ m ω).V.IsOrthonormalCols)
    (hθ₁_box : ∀ m ω, (1 / 2 : ℝ) * σ₀ m ≤ (θ₁ m ω).sigma ∧ (θ₁ m ω).sigma ≤ 2 * σ₀ m ∧
      |(θ₁ m ω).s 0| ≤ ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ m)
    (hθ₁_opt : ∀ m ω (θ : NoisyCompactSVD (n m) (p m) 1),
      θ.U.IsOrthonormalCols → θ.V.IsOrthonormalCols →
      (1 / 2 : ℝ) * σ₀ m ≤ θ.sigma → θ.sigma ≤ 2 * σ₀ m →
      |θ.s 0| ≤ ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ m →
      dpdObjective (gaussianPDFReal 0 1) α (θ₁ m ω)
          (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤
        dpdObjective (gaussianPDFReal 0 1) α θ (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)) :
    Tendsto (fun m ↦ (P m).real {ω |
      dicmrNormal α (θ₀ m ω) (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) <
        dicmrNormal α (θ₁ m ω) (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)}) l (𝓝 0) := by
  have hp := tendsto_atTop_of_tendsto_div_nhds_pos hn hnp hc
  let c₁ := gaussScoreC1 α
  let c₂ := gaussScoreW_const α
  have hc₁ : 0 < c₁ := by dsimp [c₁]; rw [gaussScoreC1_def]; positivity
  have hc₂ : 0 < c₂ := gaussScoreW_const_pos (by linarith : -1 / 2 < α)
  let g : ℝ := ((α - 1 / c) / 2) * (c₂ / c₁)
  have h1_c : 1 / c < α := (div_lt_iff₀ hc).mpr (by linarith)
  have hg : 0 < g := by dsimp [g]; positivity
  let Φ : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun x ↦
    (1 + 1 / α) * x.1 * ((α * c₂ / c₁) * x.2.1 - (α / 2) * (c₂ / c₁) - x.2.2.1) -
      x.2.2.2.1 * x.2.2.2.2 * (c₂ / c₁)
  have hΦ_cont : Continuous Φ := by fun_prop
  have hΦ_pt : Φ (1, 1, 0, (1 + 1 / c) / 2, 1) = g := by
    dsimp [Φ, g]; field_simp [hα.ne', hc.ne']; ring
  obtain ⟨δ', hδ', hδ'_ball⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt g hg
  rw [hΦ_pt] at hδ'_ball
  let δ : ℝ := min δ' (1 / 2)
  have hδ : 0 < δ := lt_min hδ' (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_ball : ∀ ⦃x : ℝ × ℝ × ℝ × ℝ × ℝ⦄,
      dist x (1, 1, 0, (1 + 1 / c) / 2, 1) < δ → dist (Φ x) g < g :=
    fun _ hx ↦ hδ'_ball (lt_of_lt_of_le hx (min_le_left _ _))
  let δ₀ : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (half_pos hδ)
  have hr₀_rate := (tendsto_rank_zero_box_scale_rate hα hn hp hσ₀ hindep hlaw θ₀ hθ₀_box
    hθ₀_opt).1
  have hr₀_cons := (tendsto_rank_zero_box_scale_rate hα hn hp hσ₀ hindep hlaw θ₀ hθ₀_box
    hθ₀_opt).2
  have hS_ev : {m | n m ≠ 0 ∧ p m ≠ 0} ∈ l := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    exact ⟨Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm),
      Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)⟩
  let ι' := {m : ι // n m ≠ 0 ∧ p m ≠ 0}
  let l' : Filter ι' := l.comap Subtype.val
  have hr₁_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (P m).real {ω | ε ≤ |(θ₁ m ω).sigma / σ₀ m - 1|}) l (𝓝 0) := by
    intro ε hε
    have h_zero (m : ι') (ω : Ω m.1) :
        dpdObjective (gaussianPDFReal 0 1) α (θ₁ m.1 ω)
            (Matrix.of fun i j ↦ σ₀ m.1 * E m.1 (i, j) ω) ≤
          dpdObjective (gaussianPDFReal 0 1) α
            (⟨⟨0, 0, 0⟩, σ₀ m.1⟩ : NoisyCompactSVD (n m.1) (p m.1) 0)
            (Matrix.of fun i j ↦ σ₀ m.1 * E m.1 (i, j) ω) := by
      have hn' := Nat.pos_of_ne_zero m.2.1
      have hp' := Nat.pos_of_ne_zero m.2.2
      let U₀ := Matrix.of fun (i : Fin (n m.1)) (_ : Fin 1) ↦ if i.1 = 0 then (1 : ℝ) else 0
      let V₀ := Matrix.of fun (j : Fin (p m.1)) (_ : Fin 1) ↦ if j.1 = 0 then (1 : ℝ) else 0
      let θz : NoisyCompactSVD (n m.1) (p m.1) 1 := ⟨⟨U₀, 0, V₀⟩, σ₀ m.1⟩
      have heval_eq : θz.eval =
          (⟨⟨0, 0, 0⟩, σ₀ m.1⟩ : NoisyCompactSVD (n m.1) (p m.1) 0).eval := by
        ext i j; simp [θz, Matrix.CompactSVD.eval_apply]
      have hobj_eq : dpdObjective (gaussianPDFReal 0 1) α θz
          (Matrix.of fun i j ↦ σ₀ m.1 * E m.1 (i, j) ω) =
          dpdObjective (gaussianPDFReal 0 1) α
            (⟨⟨0, 0, 0⟩, σ₀ m.1⟩ : NoisyCompactSVD (n m.1) (p m.1) 0)
            (Matrix.of fun i j ↦ σ₀ m.1 * E m.1 (i, j) ω) := by
        dsimp only [θz]; rw [dpdObjective_def, dpdObjective_def]
        simp_rw [dpdVTerm_def]; rw [heval_eq]
      rw [← hobj_eq]
      refine hθ₁_opt m.1 ω θz (basisCol_isOrthonormalCols hn') (basisCol_isOrthonormalCols hp')
        (by linarith [hσ₀ m.1]) (by linarith [hσ₀ m.1]) ?_
      dsimp only [θz]; simp only [Pi.zero_apply, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (hσ₀ m.1).le
    have ht_sub := tendsto_rank_one_box_scale_consistency (l := l') (n := fun m ↦ n m.1)
      (p := fun m ↦ p m.1) hα (hn.comp tendsto_comap) (hp.comp tendsto_comap)
      (fun m ↦ hσ₀ m.1) (fun m ↦ hindep m.1) (fun m idx ↦ hlaw m.1 idx)
      (fun m ω ↦ θ₁ m.1 ω) (fun m ω ↦ hθ₁_orth m.1 ω) (fun m ω ↦ hθ₁_box m.1 ω)
      h_zero ε hε
    exact (Filter.tendsto_comap'_iff (by convert hS_ev using 1; ext m; simp [ι'])).mp ht_sub
  have hcr : ContinuousAt (fun r : ℝ ↦ r ^ α) 1 :=
    Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
  obtain ⟨η_r, hη_r, hη_r_bd⟩ := Metric.continuousAt_iff.mp hcr δ₀ hδ₀
  rw [Real.one_rpow] at hη_r_bd
  have hη_pos : 0 < min (1 / 2 : ℝ) (η_r / 2) := lt_min (by norm_num) (half_pos hη_r)
  have hr₀_lim := hr₀_cons _ hη_pos
  have hr₁_lim := hr₁_cons _ hη_pos
  obtain ⟨C₃, C₄, C₅, C₆, hC₃, hC₄, hC₅, hC₆, hcubic⟩ := gauss_rpow_sub_ge_cubic hα
  have herr_lim := tendsto_zero_rankZeroPerturbErr hn hnp hc α C₃ C₄ C₅ C₆
  let M_W := (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  obtain ⟨M_Q, hM_Q, hQ_bd⟩ := exists_bound_gaussScoreQ hα
  let eps_y : ℝ := min (1 / 4 : ℝ) (δ / 4)
  have heps_y : 0 < eps_y := lt_min (by norm_num) (by positivity)
  have hbad_E2 : Tendsto (fun m ↦ 2 / ((n m : ℝ) * (p m : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp (hn.atTop_mul_atTop₀ hp))
  have hbad_Sv : Tendsto (fun m ↦ 4 * M_W ^ 4 / ((p m : ℝ) * c₂ ^ 2)) l (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ 4 * M_W ^ 4 / c₂ ^ 2 * (p m : ℝ)⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 4 * M_W ^ 4 / c₂ ^ 2)).mul (tendsto_inv_atTop_zero.comp hp)
    exact h0.congr fun m ↦ by ring
  have hbad_y4 : Tendsto (fun m ↦ 3 * M_W ^ 4 * (n m : ℝ) ^ (-(1 : ℝ) / 4)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_div, mul_zero] using
      (tendsto_const_nhds (x := 3 * M_W ^ 4)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn)
  have hbad_Sy : Tendsto (fun m ↦ 3 * M_W ^ 4 /
      (((n m - 1 : ℕ) : ℝ) * c₂ ^ 2 * eps_y ^ 2)) l (𝓝 0) := by
    have hnm1 : Tendsto (fun m ↦ ((n m - 1 : ℕ) : ℝ)) l atTop :=
      (hn.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).congr' (by
        filter_upwards [hn.eventually (eventually_ge_atTop 1)] with m hm
        rw [Nat.cast_sub (by exact_mod_cast hm), Nat.cast_one]; ring)
    have h0 : Tendsto (fun m ↦ 3 * M_W ^ 4 / (c₂ ^ 2 * eps_y ^ 2) *
        ((n m - 1 : ℕ) : ℝ)⁻¹) l (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 3 * M_W ^ 4 / (c₂ ^ 2 * eps_y ^ 2))).mul
          (tendsto_inv_atTop_zero.comp hnm1)
    exact h0.congr fun m ↦ by ring
  have hbad_Q : Tendsto (fun m ↦
      (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (n m : ℝ) * (p m : ℝ) ^ (-(3 : ℝ) / 2)) l (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * ((n m : ℝ) / (p m : ℝ)) *
        (p m : ℝ) ^ (-(1 : ℝ) / 2)) l (𝓝 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using
        ((tendsto_const_nhds (x := 12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2)).mul hnp).mul
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hp)
    refine h1.congr' ?_
    filter_upwards [hp.eventually (eventually_gt_atTop 0)] with m hpm
    rw [show (p m : ℝ) ^ (-(3 : ℝ) / 2) = (p m : ℝ)⁻¹ * (p m : ℝ) ^ (-(1 : ℝ) / 2) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpm]; congr 1; norm_num]
    ring
  let P_sum (m : ι) : ℝ :=
    (P m).real {ω | ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) < |σ₀ m / (θ₀ m ω).sigma - 1|} +
    (P m).real {ω | min (1 / 2 : ℝ) (η_r / 2) ≤ |(θ₀ m ω).sigma / σ₀ m - 1|} +
    (P m).real {ω | min (1 / 2 : ℝ) (η_r / 2) ≤ |(θ₁ m ω).sigma / σ₀ m - 1|} +
    2 / ((n m : ℝ) * (p m : ℝ)) +
    4 * M_W ^ 4 / ((p m : ℝ) * c₂ ^ 2) +
    3 * M_W ^ 4 * (n m : ℝ) ^ (-(1 : ℝ) / 4) +
    3 * M_W ^ 4 / (((n m - 1 : ℕ) : ℝ) * c₂ ^ 2 * eps_y ^ 2) +
    (12 * M_Q ^ 4 * M_W ^ 4 / c₂ ^ 2) * (n m : ℝ) * (p m : ℝ) ^ (-(3 : ℝ) / 2)
  have hP_sum_lim : Tendsto P_sum l (𝓝 0) := by
    simpa only [add_zero] using
      (((((((hr₀_rate.add hr₀_lim).add hr₁_lim).add hbad_E2).add hbad_Sv).add hbad_y4).add
        hbad_Sy).add hbad_Q)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hP_sum_lim
  have hs_box_ev : ∀ᶠ m in l, 2 * (Real.sqrt ((n m : ℝ) * c₂) / c₁) ≤
      ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) := by
    have ht_s : Tendsto (fun m ↦ (2 * Real.sqrt c₂ / c₁) * ((n m : ℝ) / (p m : ℝ)) ^ ((3 : ℝ) / 8) *
        (n m : ℝ) ^ (-(1 : ℝ) / 4)) l (𝓝 0) := by
      simpa only [Function.comp_def, neg_div, mul_zero] using
        ((tendsto_const_nhds (x := 2 * Real.sqrt c₂ / c₁)).mul
          (hnp.rpow_const (Or.inl hc.ne'))).mul
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn)
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0),
      ht_s.eventually (Iio_mem_nhds one_pos)] with m hnm hpm hle1
    have hmul := mul_le_mul_of_nonneg_left hle1.le
      (Real.rpow_nonneg (mul_pos hnm hpm).le ((3 : ℝ) / 8))
    rw [mul_one] at hmul
    rw [Real.sqrt_mul hnm.le, Real.sqrt_eq_rpow]
    have hps : (p m : ℝ) ^ ((3 : ℝ) / 8) * ((p m : ℝ) ^ ((3 : ℝ) / 8))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hpm _).ne'
    have hns : (n m : ℝ) ^ ((3 : ℝ) / 8) * (n m : ℝ) ^ ((3 : ℝ) / 8) *
        (n m : ℝ) ^ (-(1 : ℝ) / 4) = (n m : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hnm, ← Real.rpow_add hnm]; congr 1; norm_num
    calc 2 * ((n m : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt c₂ / c₁)
        = ((n m : ℝ) ^ ((3 : ℝ) / 8) * (p m : ℝ) ^ ((3 : ℝ) / 8)) *
            ((2 * Real.sqrt c₂ / c₁) *
              ((n m : ℝ) ^ ((3 : ℝ) / 8) / (p m : ℝ) ^ ((3 : ℝ) / 8)) *
              (n m : ℝ) ^ (-(1 : ℝ) / 4)) := by
          calc 2 * ((n m : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt c₂ / c₁)
              = (2 * Real.sqrt c₂ / c₁) * ((p m : ℝ) ^ ((3 : ℝ) / 8) *
                  ((p m : ℝ) ^ ((3 : ℝ) / 8))⁻¹) * ((n m : ℝ) ^ ((3 : ℝ) / 8) *
                  (n m : ℝ) ^ ((3 : ℝ) / 8) * (n m : ℝ) ^ (-(1 : ℝ) / 4)) := by
                rw [hps, mul_one, hns]; ring
            _ = _ := by ring
      _ = ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) *
            ((2 * Real.sqrt c₂ / c₁) * ((n m : ℝ) / (p m : ℝ)) ^ ((3 : ℝ) / 8) *
              (n m : ℝ) ^ (-(1 : ℝ) / 4)) := by
          rw [Real.mul_rpow hnm.le hpm.le, Real.div_rpow hnm.le hpm.le]
      _ ≤ ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) := hmul
  have hnp_ev : ∀ᶠ m in l, |((n m : ℝ) + (p m : ℝ)) / (2 * (n m : ℝ)) - (1 + 1 / c) / 2| < δ₀ := by
    have ht : Tendsto (fun m ↦ ((n m : ℝ) + (p m : ℝ)) / (2 * (n m : ℝ))) l
        (𝓝 ((1 + 1 / c) / 2)) := by
      have hinv : Tendsto (fun m ↦ (p m : ℝ) / (n m : ℝ)) l (𝓝 (1 / c)) := by
        simpa only [one_div] using (hnp.inv₀ hc.ne').congr fun m ↦ inv_div (n m : ℝ) (p m : ℝ)
      refine (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div_const (2 : ℝ)).congr' ?_
      filter_upwards [hn.eventually (eventually_gt_atTop 0)] with m hnm
      field_simp [hnm.ne']
    exact ht.eventually (Metric.ball_mem_nhds _ hδ₀)
  have hsy_rt_ev : ∀ᶠ m in l,
      (1 - δ / 2) ^ 2 ≤ (1 - eps_y) * ((n m - 1 : ℕ) : ℝ) / (n m : ℝ) := by
    have ht : Tendsto (fun m ↦ (1 - eps_y) * ((n m - 1 : ℕ) : ℝ) / (n m : ℝ)) l
        (𝓝 (1 - eps_y)) := by
      have h1 : Tendsto (fun m ↦ (1 - eps_y) * (1 - (n m : ℝ)⁻¹)) l (𝓝 (1 - eps_y)) := by
        simpa only [Function.comp_def, sub_zero, mul_one] using
          (tendsto_const_nhds (x := 1 - eps_y)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hn))
      refine h1.congr' ?_
      filter_upwards [hn.eventually (eventually_ge_atTop 1)] with m hm
      rw [Nat.cast_sub (by exact_mod_cast hm), Nat.cast_one]
      have hm0 : (n m : ℝ) ≠ 0 := by linarith
      field_simp [hm0]
    have hlt2 : (1 - δ / 2) ^ 2 < 1 - eps_y := by
      have hsq : (1 - δ / 2) ^ 2 = 1 - δ + δ ^ 2 / 4 := by ring
      have hd_sq : δ ^ 2 ≤ (1 / 2 : ℝ) * δ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hδ_le hδ.le
      have he : eps_y ≤ δ / 4 := min_le_right _ _
      rw [hsq]; linarith
    filter_upwards [ht.eventually (lt_mem_nhds hlt2)] with m hm
    exact hm.le
  filter_upwards [hn.eventually (eventually_ge_atTop 4), hp.eventually (eventually_gt_atTop 0),
    hs_box_ev, hnp_ev, herr_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ / 2)),
    hsy_rt_ev] with m hnm4 hpm hs_bm hnp_m herr_m hsy_rt_m
  have hn4 : 4 ≤ n m := by exact_mod_cast hnm4
  have hn_ne : n m ≠ 0 := by omega
  have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
  have hprob := (hlaw m (⟨0, by omega⟩, ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
  obtain ⟨E', hE'_meas, hE'_ind, hE'_law, hE'_null⟩ :=
    measurable_ae_copy_iid_gaussian (hindep m) (hlaw m)
  let B₀ := {ω | ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) < |σ₀ m / (θ₀ m ω).sigma - 1|}
  let B₁ := {ω | min (1 / 2 : ℝ) (η_r / 2) ≤ |(θ₀ m ω).sigma / σ₀ m - 1|}
  let B₂ := {ω | min (1 / 2 : ℝ) (η_r / 2) ≤ |(θ₁ m ω).sigma / σ₀ m - 1|}
  let B₃ := {ω | 2 * ((n m : ℝ) * (p m : ℝ)) < ∑ i : Fin (n m), ∑ j : Fin (p m), (E' (i, j) ω) ^ 2}
  let B₄ := {ω | rowZeroEnergy α (fun i j ↦ E' (i, j) ω) < (1 / 2 : ℝ) * (p m : ℝ) * c₂}
  let B₅ := {ω | (n m : ℝ) ^ ((5 : ℝ) / 4) ≤
    ∑ i : Fin (n m), (rowScoreY α (fun i' j ↦ E' (i', j) ω) i) ^ 4}
  let B₆ := {ω | eps_y * ((n m - 1 : ℕ) : ℝ) * c₂ ≤
    |rowScoreEnergy α (fun i j ↦ E' (i, j) ω) - ((n m - 1 : ℕ) : ℝ) * c₂|}
  let B₇ := {ω | (1 / 2 : ℝ) * (p m : ℝ) * c₂ ≤ rowZeroEnergy α (fun i j ↦ E' (i, j) ω) ∧
    ∃ i : Fin (n m), i.1 ≠ 0 ∧ (p m : ℝ) ^ (-(1 : ℝ) / 8) ≤
      |∑ j : Fin (p m), gaussScoreQ α (E' (i, j) ω) *
        (rowZeroUnitV α (fun i' k ↦ E' (i', k) ω) j) ^ 2|}
  let B₈ := ⋃ idx : Fin (n m) × Fin (p m), {ω | E' idx ω ≠ E m idx ω}
  have hB₃ := prob_sum_sq_gt_two_mul_le hn_ne hp_ne hE'_meas hE'_ind hE'_law
  have hB₄ := prob_rowZeroEnergy_lt_half_le hn_ne hp_ne hα hE'_ind hE'_law
  have hB₅ := prob_sum_rowScoreY_pow_four_ge_le hn_ne hp_ne hα hE'_meas hE'_ind hE'_law
  have hB₆ := prob_rowScoreEnergy_abs_diff_le (by omega) hp_ne hα hE'_meas hE'_ind hE'_law heps_y
  have hB₇ := prob_exists_rowResidual_ge_le_of_bound hn_ne hp_ne hα hE'_meas hE'_ind hE'_law
    hM_Q hQ_bd
  have hB₈ : (P m).real B₈ = 0 := by simp [Measure.real, B₈, hE'_null]
  have hsub : {ω | dicmrNormal α (θ₀ m ω) (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) <
      dicmrNormal α (θ₁ m ω) (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)} ⊆
      (((((((B₀ ∪ B₁) ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅) ∪ B₆) ∪ B₇) ∪ B₈ := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩
    have hE_eq : ∀ idx : Fin (n m) × Fin (p m), E' idx ω = E m idx ω := fun idx ↦ by
      by_contra hne
      exact hb8 (Set.mem_iUnion.mpr ⟨idx, hne⟩)
    have hmat_eq : (Matrix.of fun i j ↦ σ₀ m * E' (i, j) ω) =
        Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω := by
      ext i j; simp [hE_eq (i, j)]
    simp only [B₀, B₁, B₂, B₃, B₄, B₅, B₆, B₇, Set.mem_ofPred_eq, not_lt, not_le, not_and,
      not_exists] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    have hθ₀_pos : 0 < (θ₀ m ω).sigma :=
      lt_of_lt_of_le (mul_pos (by norm_num) (hσ₀ m)) (hθ₀_box m ω).1
    have hθ₁_pos : 0 < (θ₁ m ω).sigma :=
      lt_of_lt_of_le (mul_pos (by norm_num) (hσ₀ m)) (hθ₁_box m ω).1
    have inv_bd {s : ℝ} (hs : 0 < s) (hsm : |s / σ₀ m - 1| < min (1 / 2 : ℝ) (η_r / 2)) :
        |(σ₀ m / s) ^ α - 1| < δ₀ := by
      have hs_lo : 1 / 2 < s / σ₀ m := by
        linarith [(abs_lt.mp (lt_of_lt_of_le hsm (min_le_left _ _))).1]
      have hdiv : σ₀ m / s - 1 = -(s / σ₀ m - 1) / (s / σ₀ m) := by
        field_simp [(hσ₀ m).ne', hs.ne']; ring
      have hinv : |σ₀ m / s - 1| < η_r := by
        rw [hdiv, abs_div, abs_neg, abs_of_pos (div_pos hs (hσ₀ m)),
          div_lt_iff₀ (div_pos hs (hσ₀ m))]
        calc |s / σ₀ m - 1| < η_r / 2 := lt_of_lt_of_le hsm (min_le_right _ _)
          _ = η_r * (1 / 2) := by ring
          _ ≤ η_r * (s / σ₀ m) := mul_le_mul_of_nonneg_left hs_lo.le hη_r.le
      exact hη_r_bd (by rwa [Real.dist_eq])
    have hr₀_a_bd := inv_bd hθ₀_pos hb1
    have hr₁_a_bd := inv_bd hθ₁_pos hb2
    have hSy_ge : (1 - eps_y) * ((n m - 1 : ℕ) : ℝ) * c₂ ≤
        rowScoreEnergy α (fun i j ↦ E' (i, j) ω) := by
      linarith [(abs_lt.mp hb6).1]
    have hn_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSy_lo : (1 / 4 : ℝ) * (n m : ℝ) * c₂ ≤ rowScoreEnergy α (fun i j ↦ E' (i, j) ω) := by
      have hnm1 : (3 / 4 : ℝ) * (n m : ℝ) ≤ ((n m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n m), Nat.cast_one]
        have : (4 : ℝ) ≤ (n m : ℝ) := by exact_mod_cast hn4
        linarith
      have h1e : (3 / 4 : ℝ) ≤ 1 - eps_y := by linarith [min_le_left (1 / 4 : ℝ) (δ / 4)]
      have h9 : (1 / 4 : ℝ) * (n m : ℝ) * c₂ ≤ (9 / 16 : ℝ) * (n m : ℝ) * c₂ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hn_pos.le) hc₂.le
      have h34 : (3 / 4 : ℝ) * ((3 / 4 : ℝ) * (n m : ℝ)) * c₂ ≤
          (1 - eps_y) * ((n m - 1 : ℕ) : ℝ) * c₂ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1e hnm1 (by positivity) (by linarith)) hc₂.le
      calc (1 / 4 : ℝ) * (n m : ℝ) * c₂ ≤ (9 / 16 : ℝ) * (n m : ℝ) * c₂ := h9
        _ = (3 / 4 : ℝ) * ((3 / 4 : ℝ) * (n m : ℝ)) * c₂ := by ring
        _ ≤ (1 - eps_y) * ((n m - 1 : ℕ) : ℝ) * c₂ := h34
        _ ≤ _ := hSy_ge
    have hSy_rt : 1 - δ / 2 ≤
        Real.sqrt (rowScoreEnergy α (fun i j ↦ E' (i, j) ω) / ((n m : ℝ) * c₂)) := by
      have hdiv : (1 - δ / 2) ^ 2 ≤
          rowScoreEnergy α (fun i j ↦ E' (i, j) ω) / ((n m : ℝ) * c₂) := by
        refine hsy_rt_m.trans ?_
        rw [div_le_div_iff₀ hn_pos (mul_pos hn_pos hc₂)]
        calc (1 - eps_y) * ((n m - 1 : ℕ) : ℝ) * ((n m : ℝ) * c₂)
            = ((1 - eps_y) * ((n m - 1 : ℕ) : ℝ) * c₂) * (n m : ℝ) := by ring
          _ ≤ rowScoreEnergy α (fun i j ↦ E' (i, j) ω) * (n m : ℝ) :=
              mul_le_mul_of_nonneg_right hSy_ge hn_pos.le
      by_cases h1d : 0 ≤ 1 - δ / 2
      · rw [← Real.sqrt_sq h1d]; exact Real.sqrt_le_sqrt hdiv
      · linarith [Real.sqrt_nonneg (rowScoreEnergy α (fun i j ↦ E' (i, j) ω) / ((n m : ℝ) * c₂))]
    have herr_nn : 0 ≤ rankZeroPerturbErr α C₃ C₄ C₅ C₆ (n m) (p m) :=
      rankZeroPerturbErr_nonneg hα hC₃ hC₄ hC₅ hC₆ (n m) (p m)
    let x : ℝ × ℝ × ℝ × ℝ × ℝ :=
      ((σ₀ m / (θ₀ m ω).sigma) ^ α, 1 - δ / 2, rankZeroPerturbErr α C₃ C₄ C₅ C₆ (n m) (p m),
        ((n m : ℝ) + (p m : ℝ)) / (2 * (n m : ℝ)), (σ₀ m / (θ₁ m ω).sigma) ^ α)
    have hdist_x : dist x (1, 1, 0, (1 + 1 / c) / 2, 1) < δ := by
      have hδ₀_le : δ₀ ≤ δ := (min_le_right _ _).trans (by linarith)
      simp only [Prod.dist_eq, Real.dist_eq, x]
      refine max_lt (hr₀_a_bd.trans_le hδ₀_le) (max_lt ?_ (max_lt ?_
        (max_lt (hnp_m.trans_le hδ₀_le) (hr₁_a_bd.trans_le hδ₀_le))))
      · rw [show 1 - δ / 2 - 1 = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]; linarith
      · rw [sub_zero, abs_of_nonneg herr_nn]; linarith [herr_m]
    have hΦ_x : 0 < Φ x := by
      have habs := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ_ball hdist_x)).1
      linarith
    have hlt := dicmrNormal_rank1_lt_rank0_of_good hn4 hp_ne hα (hσ₀ m)
      hC₃ hC₄ hC₅ hC₆ hcubic
      (fun i j ↦ E' (i, j) ω) (θ₀ m ω) (θ₁ m ω) hθ₀_pos
      (fun θ hU hV hs1 hs2 hsb ↦ by
        rw [hmat_eq]; exact hθ₁_opt m ω θ hU hV hs1 hs2 hsb)
      (hθ₀_box m ω) hs_bm (by simpa only [neg_div] using hb0)
      (Real.rpow_nonneg (div_pos (hσ₀ m) hθ₀_pos).le _)
      hb4 hSy_lo hSy_rt hb5.le hb3 (hb7 hb4) hθ₁_pos (by dsimp [Φ, x] at hΦ_x; linarith)
    rw [hmat_eq] at hlt
    exact (not_lt_of_gt hlt) (by simpa [Set.mem_ofPred_eq] using hω)
  have hunion : (P m).real ((((((((B₀ ∪ B₁) ∪ B₂) ∪ B₃) ∪ B₄) ∪ B₅) ∪ B₆) ∪ B₇) ∪ B₈) ≤
      P_sum m := by
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (measureReal_union_le _ _) (le_of_eq hB₈)).trans ?_
    refine (add_le_add (add_le_add (measureReal_union_le _ _) hB₇) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) hB₆) le_rfl)
      le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) hB₅)
      le_rfl) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (measureReal_union_le _ _) hB₄) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (measureReal_union_le _ _) hB₃) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    have hm1 := measureReal_union_le B₀ B₁ (μ := P m)
    dsimp [P_sum, c₂, M_W]; linarith
  exact (measureReal_mono hsub (measure_ne_top (P m) _)).trans hunion

private lemma continuous_finsetSum_zero {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hg a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma isCompact_stiefelCol_rect (n : ℕ) :
    IsCompact {U : Matrix (Fin n) (Fin 1) ℝ | U.IsOrthonormalCols} := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin n ↦
      Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox : IsCompact ((Matrix.of : (Fin n → Fin 1 → ℝ) → Matrix (Fin n) (Fin 1) ℝ) ''
      (Set.univ.pi fun _ : Fin n ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)) :=
    hpi.image (by fun_prop)
  refine hbox.of_isClosed_subset ?_ fun U (hU : U.IsOrthonormalCols) ↦ ?_
  · have hc : Continuous (fun U : Matrix (Fin n) (Fin 1) ℝ ↦ U.transpose * U) := by fun_prop
    simpa only [Matrix.isOrthonormalCols_iff] using isClosed_eq hc continuous_const
  · refine ⟨Matrix.of.symm U, fun i _ j _ ↦ ?_, Matrix.of.apply_symm_apply U⟩
    fin_cases j
    have h1 := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hle : U i 0 ^ 2 ≤ 1 := by
      calc U i 0 ^ 2 = U.transpose 0 i * U i 0 := by simp [sq]
        _ ≤ ∑ m, U.transpose 0 m * U m 0 :=
          Finset.single_le_sum (fun m _ ↦ by simpa using mul_self_nonneg (U m 0))
            (Finset.mem_univ i)
        _ = 1 := h1
    exact abs_le.mp (by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hle)

private abbrev RankOneRectParam (n p : ℕ) :=
  (Matrix (Fin n) (Fin 1) ℝ × ℝ) × (Matrix (Fin p) (Fin 1) ℝ × ℝ)

/-- Explicit joint non-vacuity witness for `rank_selection_consistency_zero_refuted` on
standard Gaussian product spaces with $\sigma_0^2 = (np)^{-1/2}$ and compact-box DPD minimizers
$(\widehat{\boldsymbol{\theta}}_0, \widehat{\boldsymbol{\theta}}_1)$, showing
$P_k(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1)) \to 0$ even though
$\frac{1}{2} \le \mathrm{dicmrZeroLowerBoundFormula}(t_\alpha^\phi)$. -/
theorem exists_gaussian_rank_zero_estimator_witness
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (hαc : 1 < α * c) :
    ∃ (n p : ℕ → ℕ) (σ₀ : ℕ → ℝ)
      (θ₀ : ∀ k : ℕ, (Fin (n k) × Fin (p k) → ℝ) → NoisyCompactSVD (n k) (p k) 0)
      (θ₁ : ∀ k : ℕ, (Fin (n k) × Fin (p k) → ℝ) → NoisyCompactSVD (n k) (p k) 1),
      Tendsto (fun k ↦ (n k : ℝ)) atTop atTop ∧
      Tendsto (fun k ↦ (p k : ℝ)) atTop atTop ∧
      Tendsto (fun k ↦ (n k : ℝ) / (p k : ℝ)) atTop (𝓝 c) ∧
      (∀ k, 0 < σ₀ k ∧ (σ₀ k) ^ 2 = 1 / Real.sqrt ((n k : ℝ) * (p k : ℝ))) ∧
      (∀ k ω, (1 / 2 : ℝ) * σ₀ k ≤ (θ₀ k ω).sigma ∧ (θ₀ k ω).sigma ≤ 2 * σ₀ k ∧
        dpdObjective (gaussianPDFReal 0 1) α (θ₀ k ω)
            (Matrix.of fun i j ↦ σ₀ k * ω (i, j)) ≤
          dpdObjective (gaussianPDFReal 0 1) α
            (⟨⟨0, 0, 0⟩, σ₀ k⟩ : NoisyCompactSVD (n k) (p k) 0)
            (Matrix.of fun i j ↦ σ₀ k * ω (i, j))) ∧
      (∀ k ω, (θ₁ k ω).U.IsOrthonormalCols ∧ (θ₁ k ω).V.IsOrthonormalCols ∧
        (1 / 2 : ℝ) * σ₀ k ≤ (θ₁ k ω).sigma ∧ (θ₁ k ω).sigma ≤ 2 * σ₀ k ∧
        |(θ₁ k ω).s 0| ≤ ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k ∧
        ∀ θ : NoisyCompactSVD (n k) (p k) 1,
          θ.U.IsOrthonormalCols → θ.V.IsOrthonormalCols →
          (1 / 2 : ℝ) * σ₀ k ≤ θ.sigma → θ.sigma ≤ 2 * σ₀ k →
          |θ.s 0| ≤ ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k →
          dpdObjective (gaussianPDFReal 0 1) α (θ₁ k ω)
              (Matrix.of fun i j ↦ σ₀ k * ω (i, j)) ≤
            dpdObjective (gaussianPDFReal 0 1) α θ
              (Matrix.of fun i j ↦ σ₀ k * ω (i, j))) ∧
      Tendsto (fun k ↦ (Measure.pi fun _ : Fin (n k) × Fin (p k) ↦ gaussianReal 0 1).real
        {ω | dicmrNormal α (θ₀ k ω) (Matrix.of fun i j ↦ σ₀ k * ω (i, j)) <
          dicmrNormal α (θ₁ k ω) (Matrix.of fun i j ↦ σ₀ k * ω (i, j))})
        atTop (𝓝 0) ∧
      (1 / 2 : ℝ) ≤ dicmrZeroLowerBoundFormula
        (dicmrZeroThresholdRatio (gaussianPDFReal 0 1) α c) := by
  let p (k : ℕ) : ℕ := k + 1
  let n (k : ℕ) : ℕ := max 1 (Nat.ceil (c * ((k : ℝ) + 1)))
  have hn_pos (k : ℕ) : 0 < n k := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hp_pos (k : ℕ) : 0 < p k := Nat.succ_pos k
  have hk_top : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hp_top : Tendsto (fun k : ℕ ↦ (p k : ℝ)) atTop atTop := by
    simpa [p, Nat.cast_add, Nat.cast_one] using hk_top
  have hn_top : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_ceil _).trans (by
      dsimp only [n]
      exact_mod_cast le_max_right 1 (Nat.ceil (c * ((k : ℝ) + 1)))))
      (hk_top.const_mul_atTop hc)
  have hnp_lim : Tendsto (fun k ↦ (n k : ℝ) / (p k : ℝ)) atTop (𝓝 c) := by
    have hc_hi : Tendsto (fun k : ℕ ↦ c + ((k : ℝ) + 1)⁻¹) atTop (𝓝 c) := by
      simpa only [Function.comp_def, add_zero] using (tendsto_const_nhds (x := c)).add
        (tendsto_inv_atTop_zero.comp hk_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc_hi ?_ ?_
    · filter_upwards with k
      have hkp : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hp_pos k)
      rw [le_div_iff₀ hkp]
      calc c * (p k : ℝ) = c * ((k : ℝ) + 1) := by dsimp [p]; push_cast; ring
        _ ≤ (Nat.ceil (c * ((k : ℝ) + 1)) : ℝ) := Nat.le_ceil _
        _ ≤ (n k : ℝ) := by
          dsimp only [n]; exact_mod_cast le_max_right 1 (Nat.ceil (c * ((k : ℝ) + 1)))
    · filter_upwards [hk_top.eventually (eventually_ge_atTop (1 / c))] with k hk
      have hkp : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hp_pos k)
      have h1c : 1 ≤ c * ((k : ℝ) + 1) := (div_le_iff₀' hc).mp hk
      have hceil : n k = Nat.ceil (c * ((k : ℝ) + 1)) := by
        dsimp [n]; rw [max_eq_right]; exact Nat.one_le_cast.mp (h1c.trans (Nat.le_ceil _))
      have hlt : (n k : ℝ) ≤ c * ((k : ℝ) + 1) + 1 := by
        rw [hceil]; exact (Nat.ceil_lt_add_one (by positivity)).le
      rw [div_le_iff₀ hkp]
      calc (n k : ℝ) ≤ c * ((k : ℝ) + 1) + 1 := hlt
        _ = (c + ((k : ℝ) + 1)⁻¹) * (p k : ℝ) := by
          dsimp [p]; push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
  let σ₀ (k : ℕ) : ℝ := ((n k : ℝ) * (p k : ℝ)) ^ (-(1 : ℝ) / 4)
  have hσ₀_prop (k : ℕ) : 0 < σ₀ k ∧ (σ₀ k) ^ 2 = 1 / Real.sqrt ((n k : ℝ) * (p k : ℝ)) := by
    have hnp : (0 : ℝ) < (n k : ℝ) * (p k : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (hn_pos k)) (Nat.cast_pos.mpr (hp_pos k))
    refine ⟨Real.rpow_pos_of_pos hnp _, ?_⟩
    dsimp [σ₀]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnp.le,
      show (-(1 : ℝ) / 4) * (2 : ℕ) = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hnp.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hex_min0 (k : ℕ) (M : Matrix (Fin (n k)) (Fin (p k)) ℝ) :
      ∃ θ : NoisyCompactSVD (n k) (p k) 0,
        (1 / 2 : ℝ) * σ₀ k ≤ θ.sigma ∧ θ.sigma ≤ 2 * σ₀ k ∧
          dpdObjective (gaussianPDFReal 0 1) α θ M ≤
            dpdObjective (gaussianPDFReal 0 1) α
              (⟨⟨0, 0, 0⟩, σ₀ k⟩ : NoisyCompactSVD (n k) (p k) 0) M := by
    let K0 : Set ℝ := Set.Icc ((1 / 2 : ℝ) * σ₀ k) (2 * σ₀ k)
    have hσ₀_mem : σ₀ k ∈ K0 :=
      ⟨by linarith [(hσ₀_prop k).1], by linarith [(hσ₀_prop k).1]⟩
    let σp (s : ℝ) : ℝ := max ((1 / 2 : ℝ) * σ₀ k) s
    have hσp_pos (s : ℝ) : 0 < σp s :=
      lt_of_lt_of_le (mul_pos (by norm_num) (hσ₀_prop k).1) (le_max_left _ _)
    have hσp_cont : Continuous σp := continuous_const.max continuous_id
    have hphi : Continuous (gaussianPDFReal 0 1) := by
      rw [funext gaussianPDFReal_zero_one_eq]; fun_prop
    let obj0 (s : ℝ) :=
      dpdObjective (gaussianPDFReal 0 1) α (⟨⟨0, 0, 0⟩, σp s⟩ : NoisyCompactSVD (n k) (p k) 0) M
    have hobj0_eq : obj0 = fun s ↦
        (σp s) ^ (-α) * densityPowerIntegral (gaussianPDFReal 0 1) α -
          (1 + 1 / α) * (1 / ((n k : ℝ) * (p k : ℝ))) * ∑ i : Fin (n k), ∑ j : Fin (p k),
            (σp s) ^ (-α) * (gaussianPDFReal 0 1 (|M i j / σp s|)) ^ α := by
      ext s; dsimp only [obj0]
      rw [dpdObjective_eq_sub_avg (hn_pos k).ne' (hp_pos k).ne', NoisyCompactSVD.eval_zero]
      simp
    have hcont0 : Continuous obj0 := by
      rw [hobj0_eq]
      exact ((hσp_cont.rpow_const fun s ↦ Or.inl (hσp_pos s).ne').mul continuous_const).sub
        (continuous_const.mul (continuous_finsetSum_zero _ fun i _ ↦
          continuous_finsetSum_zero _ fun j _ ↦
            (hσp_cont.rpow_const fun s ↦ Or.inl (hσp_pos s).ne').mul
              ((hphi.comp (continuous_abs.comp (continuous_const.div hσp_cont
                fun s ↦ (hσp_pos s).ne'))).rpow_const
                fun _ ↦ Or.inl (gaussianPDFReal_zero_one_pos _).ne')))
    obtain ⟨sS, hsS, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨σ₀ k, hσ₀_mem⟩ hcont0.continuousOn
    have hle : obj0 sS ≤ obj0 (σ₀ k) := hmin hσ₀_mem
    dsimp only [obj0, σp] at hle
    rw [max_eq_right hsS.1, max_eq_right (by linarith [(hσ₀_prop k).1])] at hle
    exact ⟨⟨⟨0, 0, 0⟩, sS⟩, hsS.1, hsS.2, hle⟩
  have hex_min1 (k : ℕ) (M : Matrix (Fin (n k)) (Fin (p k)) ℝ) :
      ∃ θ : NoisyCompactSVD (n k) (p k) 1,
        θ.U.IsOrthonormalCols ∧ θ.V.IsOrthonormalCols ∧
        (1 / 2 : ℝ) * σ₀ k ≤ θ.sigma ∧ θ.sigma ≤ 2 * σ₀ k ∧
        |θ.s 0| ≤ ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k ∧
        ∀ θ' : NoisyCompactSVD (n k) (p k) 1,
          θ'.U.IsOrthonormalCols → θ'.V.IsOrthonormalCols →
          (1 / 2 : ℝ) * σ₀ k ≤ θ'.sigma → θ'.sigma ≤ 2 * σ₀ k →
          |θ'.s 0| ≤ ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k →
          dpdObjective (gaussianPDFReal 0 1) α θ M ≤
            dpdObjective (gaussianPDFReal 0 1) α θ' M := by
    let SU := {U : Matrix (Fin (n k)) (Fin 1) ℝ | U.IsOrthonormalCols}
    let SV := {V : Matrix (Fin (p k)) (Fin 1) ℝ | V.IsOrthonormalCols}
    let B_s : ℝ := ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k
    have hσ_pos : 0 < σ₀ k := (hσ₀_prop k).1
    have hB_s_nn : 0 ≤ B_s := mul_nonneg (Real.rpow_nonneg (by positivity) _) hσ_pos.le
    let K1 : Set (RankOneRectParam (n k) (p k)) :=
      (SU ×ˢ Set.Icc (-B_s) B_s) ×ˢ (SV ×ˢ Set.Icc ((1 / 2 : ℝ) * σ₀ k) (2 * σ₀ k))
    let U₀ := Matrix.of fun (i : Fin (n k)) (_ : Fin 1) ↦ if i.1 = 0 then (1 : ℝ) else 0
    let V₀ := Matrix.of fun (j : Fin (p k)) (_ : Fin 1) ↦ if j.1 = 0 then (1 : ℝ) else 0
    let p₀ : RankOneRectParam (n k) (p k) := ((U₀, 0), (V₀, σ₀ k))
    have hp₀ : p₀ ∈ K1 := ⟨⟨basisCol_isOrthonormalCols (hn_pos k),
      ⟨neg_nonpos.mpr hB_s_nn, hB_s_nn⟩⟩,
      ⟨basisCol_isOrthonormalCols (hp_pos k),
        ⟨by linarith, by linarith⟩⟩⟩
    let σp (r : RankOneRectParam (n k) (p k)) : ℝ := max ((1 / 2 : ℝ) * σ₀ k) r.2.2
    have hσp_pos (r : RankOneRectParam (n k) (p k)) : 0 < σp r :=
      lt_of_lt_of_le (mul_pos (by norm_num) hσ_pos) (le_max_left _ _)
    have hσp_cont : Continuous σp := continuous_const.max (by fun_prop)
    have hphi : Continuous (gaussianPDFReal 0 1) := by
      rw [funext gaussianPDFReal_zero_one_eq]; fun_prop
    let obj1 (r : RankOneRectParam (n k) (p k)) :=
      dpdObjective (gaussianPDFReal 0 1) α ⟨⟨r.1.1, fun _ ↦ r.1.2, r.2.1⟩, σp r⟩ M
    have hcont1 : Continuous obj1 := by
      simp_rw [obj1, dpdObjective_eq_sub_avg (hn_pos k).ne' (hp_pos k).ne',
        Matrix.CompactSVD.eval_apply, Fin.sum_univ_one]
      exact ((hσp_cont.rpow_const fun r ↦ Or.inl (hσp_pos r).ne').mul continuous_const).sub
        (continuous_const.mul (continuous_finsetSum_zero _ fun i _ ↦
          continuous_finsetSum_zero _ fun j _ ↦
            (hσp_cont.rpow_const fun r ↦ Or.inl (hσp_pos r).ne').mul
              ((hphi.comp (continuous_abs.comp ((by fun_prop :
                Continuous fun r : RankOneRectParam (n k) (p k) ↦
                  M i j - r.1.1 i 0 * r.1.2 * r.2.1 j 0).div hσp_cont
                fun r ↦ (hσp_pos r).ne'))).rpow_const
                fun _ ↦ Or.inl (gaussianPDFReal_zero_one_pos _).ne')))
    obtain ⟨pS, hpS, hmin⟩ := (((isCompact_stiefelCol_rect (n k)).prod isCompact_Icc).prod
      ((isCompact_stiefelCol_rect (p k)).prod isCompact_Icc)).exists_isMinOn
      ⟨p₀, hp₀⟩ hcont1.continuousOn
    refine ⟨⟨⟨pS.1.1, fun _ ↦ pS.1.2, pS.2.1⟩, pS.2.2⟩, hpS.1.1, hpS.2.1, hpS.2.2.1, hpS.2.2.2,
      abs_le.mpr hpS.1.2, fun θ' hU' hV' hs1' hs2' hsb' ↦ ?_⟩
    let q' : RankOneRectParam (n k) (p k) := ((θ'.U, θ'.s 0), (θ'.V, θ'.sigma))
    have hq' : q' ∈ K1 := ⟨⟨hU', abs_le.mp hsb'⟩, ⟨hV', hs1', hs2'⟩⟩
    have hle : obj1 pS ≤ obj1 q' := hmin hq'
    dsimp only [obj1, σp, q'] at hle
    rw [max_eq_right hpS.2.2.1, max_eq_right hs1'] at hle
    have hθ'_eq : (⟨⟨θ'.U, fun _ ↦ θ'.s 0, θ'.V⟩, θ'.sigma⟩ : NoisyCompactSVD (n k) (p k) 1) =
        θ' := by
      cases θ' with
      | mk c σ =>
        cases c
        congr
        funext i; fin_cases i; rfl
    rwa [hθ'_eq] at hle
  let X (k : ℕ) (ω : Fin (n k) × Fin (p k) → ℝ) : Matrix (Fin (n k)) (Fin (p k)) ℝ :=
    Matrix.of fun i j ↦ σ₀ k * ω (i, j)
  let θ₀ (k : ℕ) (ω : Fin (n k) × Fin (p k) → ℝ) := (hex_min0 k (X k ω)).choose
  let θ₁ (k : ℕ) (ω : Fin (n k) × Fin (p k) → ℝ) := (hex_min1 k (X k ω)).choose
  let gfam (k : ℕ) : Fin (n k) × Fin (p k) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let P (k : ℕ) : Measure (Fin (n k) × Fin (p k) → ℝ) := Measure.pi (gfam k)
  have hθ₀_sp (k : ℕ) (ω : Fin (n k) × Fin (p k) → ℝ) := (hex_min0 k (X k ω)).choose_spec
  have hθ₁_sp (k : ℕ) (ω : Fin (n k) × Fin (p k) → ℝ) := (hex_min1 k (X k ω)).choose_spec
  have href := rank_selection_consistency_zero_refuted (P := P) (E := fun _ idx ↦ Function.eval idx)
    hn_top hnp_lim hc hα hαc (fun k ↦ (hσ₀_prop k).1)
    (fun _ ↦ iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun k idx ↦ (measurePreserving_eval (gfam k) idx).hasLaw)
    (fun k ω ↦ ⟨(hθ₀_sp k ω).1, (hθ₀_sp k ω).2.1⟩) (fun k ω ↦ (hθ₀_sp k ω).2.2)
    (fun k ω ↦ ⟨(hθ₁_sp k ω).1, (hθ₁_sp k ω).2.1⟩)
    (fun k ω ↦ ⟨(hθ₁_sp k ω).2.2.1, (hθ₁_sp k ω).2.2.2.1, (hθ₁_sp k ω).2.2.2.2.1⟩)
    (fun k ω ↦ (hθ₁_sp k ω).2.2.2.2.2)
  exact ⟨n, p, σ₀, θ₀, θ₁, hn_top, hp_top, hnp_lim, hσ₀_prop, hθ₀_sp, hθ₁_sp, href,
    dicmrZeroLowerBoundFormula_ge_half _⟩

/-- **Explicit `¬`-form disproof of Theorem 2 (`thm:rank-selection-consistency-zero`)**:
for any nontrivial filter `l` (`[l.NeBot]`) and any sequence of pure i.i.d. standard Gaussian
noise models with $\alpha > 0$, $c > 0$, $1 < \alpha c$, and compact-box Gaussian DPD minimizers
$(\widehat{\boldsymbol{\theta}}_0, \widehat{\boldsymbol{\theta}}_1)$, the selection probability
$P(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1))$ cannot converge to any limit
$\ge \frac{1}{2} + \frac{1}{2}\max\{0, 1 - t_\alpha^{-2}\}$. -/
theorem not_dicmrNormal_rank_zero_lower_bound
    {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {c : ℝ}
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop)
    (hnp : Tendsto (fun m ↦ (n m : ℝ) / (p m : ℝ)) l (𝓝 c))
    (hc : 0 < c) {α : ℝ} (hα : 0 < α) (hαc : 1 < α * c)
    {σ₀ : ι → ℝ} (hσ₀ : ∀ m, 0 < σ₀ m)
    {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (gaussianReal 0 1) (P m))
    {θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0}
    (hθ₀_box : ∀ m ω, (1 / 2 : ℝ) * σ₀ m ≤ (θ₀ m ω).sigma ∧ (θ₀ m ω).sigma ≤ 2 * σ₀ m)
    (hθ₀_opt : ∀ m ω,
      dpdObjective (gaussianPDFReal 0 1) α (θ₀ m ω)
          (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤
        dpdObjective (gaussianPDFReal 0 1) α (⟨⟨0, 0, 0⟩, σ₀ m⟩ : NoisyCompactSVD (n m) (p m) 0)
          (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω))
    {θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1}
    (hθ₁_orth : ∀ m ω, (θ₁ m ω).U.IsOrthonormalCols ∧ (θ₁ m ω).V.IsOrthonormalCols)
    (hθ₁_box : ∀ m ω, (1 / 2 : ℝ) * σ₀ m ≤ (θ₁ m ω).sigma ∧ (θ₁ m ω).sigma ≤ 2 * σ₀ m ∧
      |(θ₁ m ω).s 0| ≤ ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ m)
    (hθ₁_opt : ∀ m ω (θ : NoisyCompactSVD (n m) (p m) 1),
      θ.U.IsOrthonormalCols → θ.V.IsOrthonormalCols →
      (1 / 2 : ℝ) * σ₀ m ≤ θ.sigma → θ.sigma ≤ 2 * σ₀ m →
      |θ.s 0| ≤ ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ m →
      dpdObjective (gaussianPDFReal 0 1) α (θ₁ m ω)
          (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤
        dpdObjective (gaussianPDFReal 0 1) α θ (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)) :
    ¬ ∃ q : ℝ, Tendsto (fun m ↦ (P m).real {ω |
        dicmrNormal α (θ₀ m ω) (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) <
          dicmrNormal α (θ₁ m ω) (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)}) l (𝓝 q) ∧
      dicmrZeroLowerBoundFormula (dicmrZeroThresholdRatio (gaussianPDFReal 0 1) α c) ≤ q := by
  rintro ⟨q, hq, hq_ge⟩
  have h0 := rank_selection_consistency_zero_refuted hn hnp hc hα hαc hσ₀ hindep hlaw
    hθ₀_box hθ₀_opt hθ₁_orth hθ₁_box hθ₁_opt
  have hq0 : q = 0 := tendsto_nhds_unique hq h0
  linarith [dicmrZeroLowerBoundFormula_ge_half (dicmrZeroThresholdRatio (gaussianPDFReal 0 1) α c)]

/-- **Hypothesis-free disproof of Theorem 2 (`thm:rank-selection-consistency-zero`)**:
the universal Gaussian claim that for all $\alpha > 0$, $c > 0$ and all compact-box Gaussian DPD
minimizers under i.i.d. pure Gaussian noise with $\sigma_0^2 = (np)^{-1/2}$ one has
$\lim P(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1)) \ge \frac{1}{2} +
\frac{1}{2}\max\{0, 1 - t_\alpha^{-2}\}$ is false, instantiated directly at $\alpha = 1$, $c = 2$
by `exists_gaussian_rank_zero_estimator_witness`. -/
theorem not_thm_rank_selection_consistency_zero :
    ¬ (∀ (α c : ℝ), 0 < α → 0 < c →
      ∀ (n p : ℕ → ℕ) (σ₀ : ℕ → ℝ)
        (θ₀ : ∀ k : ℕ, (Fin (n k) × Fin (p k) → ℝ) → NoisyCompactSVD (n k) (p k) 0)
        (θ₁ : ∀ k : ℕ, (Fin (n k) × Fin (p k) → ℝ) → NoisyCompactSVD (n k) (p k) 1),
        Tendsto (fun k ↦ (n k : ℝ)) atTop atTop →
        Tendsto (fun k ↦ (p k : ℝ)) atTop atTop →
        Tendsto (fun k ↦ (n k : ℝ) / (p k : ℝ)) atTop (𝓝 c) →
        (∀ k, 0 < σ₀ k ∧ (σ₀ k) ^ 2 = 1 / Real.sqrt ((n k : ℝ) * (p k : ℝ))) →
        (∀ k ω, (1 / 2 : ℝ) * σ₀ k ≤ (θ₀ k ω).sigma ∧ (θ₀ k ω).sigma ≤ 2 * σ₀ k ∧
          dpdObjective (gaussianPDFReal 0 1) α (θ₀ k ω)
              (Matrix.of fun i j ↦ σ₀ k * ω (i, j)) ≤
            dpdObjective (gaussianPDFReal 0 1) α
              (⟨⟨0, 0, 0⟩, σ₀ k⟩ : NoisyCompactSVD (n k) (p k) 0)
              (Matrix.of fun i j ↦ σ₀ k * ω (i, j))) →
        (∀ k ω, (θ₁ k ω).U.IsOrthonormalCols ∧ (θ₁ k ω).V.IsOrthonormalCols ∧
          (1 / 2 : ℝ) * σ₀ k ≤ (θ₁ k ω).sigma ∧ (θ₁ k ω).sigma ≤ 2 * σ₀ k ∧
          |(θ₁ k ω).s 0| ≤ ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k ∧
          ∀ θ : NoisyCompactSVD (n k) (p k) 1,
            θ.U.IsOrthonormalCols → θ.V.IsOrthonormalCols →
            (1 / 2 : ℝ) * σ₀ k ≤ θ.sigma → θ.sigma ≤ 2 * σ₀ k →
            |θ.s 0| ≤ ((n k : ℝ) * (p k : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ k →
            dpdObjective (gaussianPDFReal 0 1) α (θ₁ k ω)
                (Matrix.of fun i j ↦ σ₀ k * ω (i, j)) ≤
              dpdObjective (gaussianPDFReal 0 1) α θ
                (Matrix.of fun i j ↦ σ₀ k * ω (i, j))) →
        ∃ q : ℝ, Tendsto (fun k ↦
            (Measure.pi fun _ : Fin (n k) × Fin (p k) ↦ gaussianReal 0 1).real
              {ω | dicmrNormal α (θ₀ k ω) (Matrix.of fun i j ↦ σ₀ k * ω (i, j)) <
                dicmrNormal α (θ₁ k ω) (Matrix.of fun i j ↦ σ₀ k * ω (i, j))})
            atTop (𝓝 q) ∧
          dicmrZeroLowerBoundFormula (dicmrZeroThresholdRatio (gaussianPDFReal 0 1) α c) ≤ q) := by
  intro hclaim
  obtain ⟨n, p, σ₀, θ₀, θ₁, hn, hp, hnp, hσ₀, hθ₀, hθ₁, hlim0, hlb⟩ :=
    exists_gaussian_rank_zero_estimator_witness (α := 1) (c := 2) one_pos two_pos (by norm_num)
  obtain ⟨q, hq, hq_ge⟩ :=
    hclaim 1 2 one_pos two_pos n p σ₀ θ₀ θ₁ hn hp hnp hσ₀ hθ₀ hθ₁
  have hq0 : q = 0 := tendsto_nhds_unique hq hlim0
  linarith

end Papers.arxiv_2510_19583
