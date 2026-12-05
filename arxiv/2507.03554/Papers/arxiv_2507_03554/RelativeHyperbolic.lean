module
/- Source paper attribution (adapted work):
   Title: "On the weak uniform Diophantine exponent of a real number"
     (Russian original: "О слабой равномерной диофантовой экспоненте вещественного числа")
   Author: Oleg N. German (О. Н. Герман)
   Copyright © 2025 Oleg N. German
   Source: https://arxiv.org/abs/2507.03554 (arXiv:2507.03554v1, submitted 2025-07-04)
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (see CC BY 4.0, Section 5).
   Adaptation notice: Adapted into an AI-generated Lean 4 formalization from the source preprint;
     no endorsement by the original author or licensor is implied. -/

public import Papers.arxiv_2507_03554.KleinUpperBound

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relative vs. Hyperbolic Minima on $\Lambda_\theta$ (`arXiv:2507.03554v1`, §5.2)

This module formalizes **Lemma 2** and its **Unnumbered Corollary** from Section 5.2 of
`arXiv:2507.03554v1`:

- **Equation (12)** (`\label{eq:product_decaying}`, `weak_exp_real_number.tex:L611-618`):
  geometric decay $\Pi(\mathbf{v}_{k+1})^2 < \frac{5}{6} \Pi(\mathbf{v}_k)^2$ when $1 < \theta < 2$
  is irrational and $q_k |q_k\theta - p_k| > 3 q_{k+1} |q_{k+1}\theta - p_{k+1}|$.
- **Lemma 2** (`\label{l:relative_is_hyperbolic}`, `weak_exp_real_number.tex:L595-603`):
  every relative minimum $\mathbf{z}$ of $\Lambda_\theta$ with sufficiently large $|\mathbf{z}|$ is
  also a hyperbolic minimum (`isHyperbolicMinimum_of_isRelativeMinimum_eventually`).
- **Unnumbered Corollary** (`\label{eq:hat_hat_omega_in_terms_of_relative_minima}`,
  `weak_exp_real_number.tex:L733-742`): formula expressing $\hat{\hat\omega}(\Lambda_\theta)$
  directly in terms of the convergent vectors $\mathbf{v}_k = (q_k\theta - p_k, q_k + p_k\theta)$
  (`weakUniformLatticeExponent_thetaLattice_eq_sSup_convergents`).
-/

@[expose] public section

namespace Papers.arxiv_2507_03554

open Filter Topology

/-! ### Symmetries of `IsHyperbolicMinimum` and finite minimization helper -/

private theorem finset_exists_min_local {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih ht
      rcases le_total (f a) (f b) with hab | hba
      · refine ⟨a, Finset.mem_cons_self a t, fun y hy ↦ ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans hab (hmin y hyt)
      · refine ⟨b, Finset.mem_cons_of_mem hb, fun y hy ↦ ?_⟩
        rcases Finset.mem_cons.mp hy with rfl | hyt
        · exact hba
        · exact hmin y hyt
    · have ht_emp : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      refine ⟨a, Finset.mem_cons_self a t, fun y hy ↦ ?_⟩
      rcases Finset.mem_cons.mp hy with rfl | hyt
      · exact le_rfl
      · rw [ht_emp] at hyt
        exact absurd hyt (Finset.notMem_empty y)

@[simp]
theorem isHyperbolicMinimum_neg_iff {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)} {z : Fin d → ℝ} :
    IsHyperbolicMinimum Λ (-z) ↔ IsHyperbolicMinimum Λ z := by
  suffices h : ∀ {v : Fin d → ℝ}, IsHyperbolicMinimum Λ v → IsHyperbolicMinimum Λ (-v) by
    exact ⟨fun hn ↦ by simpa using h hn, h⟩
  intro v ⟨hvΛ, hv_min⟩
  refine ⟨Λ.neg_mem hvΛ, ?_⟩
  rintro ⟨w, hwΛ, hw0, hwn, hwpi⟩
  rw [norm_neg] at hwn
  rw [geomMeanAbs_neg] at hwpi
  exact hv_min ⟨w, hwΛ, hw0, hwn, hwpi⟩

@[simp]
theorem isHyperbolicMinimum_rot90_thetaLattice_iff {θ : ℝ} {z : Fin 2 → ℝ} :
    IsHyperbolicMinimum (thetaLattice θ) (rot90 z) ↔ IsHyperbolicMinimum (thetaLattice θ) z := by
  suffices h : ∀ {v : Fin 2 → ℝ},
      IsHyperbolicMinimum (thetaLattice θ) v → IsHyperbolicMinimum (thetaLattice θ) (rot90 v) by
    refine ⟨fun hr ↦ ?_, h⟩
    have hr2 := h hr
    rwa [rot90_rot90, isHyperbolicMinimum_neg_iff] at hr2
  intro v ⟨hvΛ, hv_min⟩
  refine ⟨rot90_mem_thetaLattice_iff.mpr hvΛ, ?_⟩
  rintro ⟨w, hwΛ, hw0, hwn, hwpi⟩
  rw [norm_rot90] at hwn
  rw [geomMeanAbs_rot90] at hwpi
  exact hv_min ⟨w, hwΛ, hw0, hwn, hwpi⟩

/-! ### Convergent product bounds and Equation (12) -/

/-- For irrational $\theta < 2$, every convergent satisfies $p_k \le 2 q_k$. -/
theorem num_convergent_le_two_mul_den_of_lt_two {θ : ℝ} (hθ : Irrational θ) (hθ2 : θ < 2)
    (k : ℕ) :
    (θ.convergent k).num ≤ 2 * ((θ.convergent k).den : ℤ) := by
  have hlt := abs_den_convergent_mul_sub_num_lt_one hθ k
  have hq1 : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
  have hlt_R : ((θ.convergent k).num : ℝ) < ((2 * ((θ.convergent k).den : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    nlinarith [(abs_lt.mp hlt).1]
  have hilt : (θ.convergent k).num < 2 * ((θ.convergent k).den : ℤ) + 1 := Int.cast_lt.mp hlt_R
  omega

/-- Two-sided estimate $2 q_k < q_k + p_k\theta < 5 q_k$ and resulting product bounds for
$\Pi(\mathbf{v}_k)^2$ when $1 < \theta < 2$ is irrational (`weak_exp_real_number.tex:L608-617`). -/
theorem geomMeanAbs_sq_convergentLatticeVec_bounds {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ)
    (hθ2 : θ < 2) (k : ℕ) :
    2 * ((θ.convergent k).den : ℝ) *
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| <
      geomMeanAbs (convergentLatticeVec θ k) ^ 2 ∧
    geomMeanAbs (convergentLatticeVec θ k) ^ 2 <
      5 * ((θ.convergent k).den : ℝ) *
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
  have hp_ge_q : ((θ.convergent k).den : ℝ) ≤ ((θ.convergent k).num : ℝ) :=
    by exact_mod_cast den_le_num_convergent_of_one_lt hθ hθ1 k
  have hp_le_2q : ((θ.convergent k).num : ℝ) ≤ 2 * ((θ.convergent k).den : ℝ) := by
    have hZ := num_convergent_le_two_mul_den_of_lt_two hθ hθ2 k
    have hR : ((θ.convergent k).num : ℝ) ≤ ((2 * ((θ.convergent k).den : ℤ) : ℤ) : ℝ) :=
      Int.cast_le.mpr hZ
    simpa using hR
  have hq_pos : (1 : ℝ) ≤ ((θ.convergent k).den : ℝ) := by exact_mod_cast (θ.convergent k).pos
  have herr_pos : 0 < |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by
    rw [abs_pos, sub_ne_zero]
    intro heq
    have hne : ((θ.convergent k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (θ.convergent k).den_nz
    apply hθ.ne_rat (θ.convergent k)
    rw [Rat.cast_def, eq_div_iff hne, mul_comm]
    exact heq
  have hv1_lo : 2 * ((θ.convergent k).den : ℝ) <
      ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ := by nlinarith
  have hv1_hi : ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ <
      5 * ((θ.convergent k).den : ℝ) := by nlinarith
  rw [geomMeanAbs_sq_two, convergentLatticeVec_zero_apply, convergentLatticeVec_one_apply,
    abs_of_pos (by linarith : 0 < ((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ)]
  constructor
  · calc 2 * ((θ.convergent k).den : ℝ) *
            |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)|
        = |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| *
            (2 * ((θ.convergent k).den : ℝ)) := by ring
      _ < |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| *
            (((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ) :=
          mul_lt_mul_of_pos_left hv1_lo herr_pos
  · calc |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| *
            (((θ.convergent k).den : ℝ) + ((θ.convergent k).num : ℝ) * θ)
        < |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| *
            (5 * ((θ.convergent k).den : ℝ)) :=
          mul_lt_mul_of_pos_left hv1_hi herr_pos
      _ = 5 * ((θ.convergent k).den : ℝ) *
            |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)| := by ring

/-- **Equation (12)** (`\label{eq:product_decaying}`, `weak_exp_real_number.tex:L611-618`):
whenever $1 < \theta < 2$ is irrational and
$q_k |q_k\theta - p_k| > 3 q_{k+1} |q_{k+1}\theta - p_{k+1}|$, one has
$\frac{6}{5} \Pi(\mathbf{v}_{k+1})^2 < \Pi(\mathbf{v}_k)^2$ and hence
$\Pi(\mathbf{v}_{k+1}) < \Pi(\mathbf{v}_k)$. -/
theorem geomMeanAbs_sq_convergentLatticeVec_decay {θ : ℝ} (hθ : Irrational θ) (hθ1 : 1 < θ)
    (hθ2 : θ < 2) {k : ℕ}
    (hk : 3 * ((θ.convergent (k + 1)).den : ℝ) *
        |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| <
      ((θ.convergent k).den : ℝ) *
        |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)|) :
    (6 / 5 : ℝ) * geomMeanAbs (convergentLatticeVec θ (k + 1)) ^ 2 <
      geomMeanAbs (convergentLatticeVec θ k) ^ 2 ∧
    geomMeanAbs (convergentLatticeVec θ (k + 1)) < geomMeanAbs (convergentLatticeVec θ k) := by
  have hb_k := (geomMeanAbs_sq_convergentLatticeVec_bounds hθ hθ1 hθ2 k).1
  have hb_k1 := (geomMeanAbs_sq_convergentLatticeVec_bounds hθ hθ1 hθ2 (k + 1)).2
  have hsq : (6 / 5 : ℝ) * geomMeanAbs (convergentLatticeVec θ (k + 1)) ^ 2 <
      geomMeanAbs (convergentLatticeVec θ k) ^ 2 := by linarith
  refine ⟨hsq, ?_⟩
  have hpi_lt_sq : geomMeanAbs (convergentLatticeVec θ (k + 1)) ^ 2 <
      geomMeanAbs (convergentLatticeVec θ k) ^ 2 := by
    nlinarith [sq_nonneg (geomMeanAbs (convergentLatticeVec θ (k + 1)))]
  nlinarith [geomMeanAbs_nonneg (convergentLatticeVec θ (k + 1)),
    geomMeanAbs_nonneg (convergentLatticeVec θ k)]

/-! ### Lemma 2 and Corollary 1 -/

/-- Core anchor theorem for Lemma 2 and Corollary 1: under the hypotheses of Lemma 2, there exist
indices $K_0 \le m$ such that $\Pi(\mathbf{v}_k)$ is strictly decreasing for $k \ge K_0$, tends to
$0$, and every convergent vector $\mathbf{v}_k$ with $k \ge m$ is a hyperbolic minimum of
$\Lambda_\theta$. -/
theorem exists_index_all_convergentLatticeVec_hyperbolic {θ : ℝ} (hθ : Irrational θ)
    (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hdecay : ∀ᶠ k : ℕ in atTop,
      3 * ((θ.convergent (k + 1)).den : ℝ) *
          |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| <
        ((θ.convergent k).den : ℝ) *
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)|) :
    ∃ K₀ m : ℕ, K₀ ≤ m ∧
      (∀ k ≥ K₀, geomMeanAbs (convergentLatticeVec θ (k + 1)) <
        geomMeanAbs (convergentLatticeVec θ k)) ∧
      Tendsto (fun k : ℕ ↦ geomMeanAbs (convergentLatticeVec θ k)) atTop (𝓝 0) ∧
      ∀ k ≥ m, IsHyperbolicMinimum (thetaLattice θ) (convergentLatticeVec θ k) := by
  let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hdecay
  have hstep : ∀ k ≥ K₀,
      (6 / 5 : ℝ) * geomMeanAbs (convergentLatticeVec θ (k + 1)) ^ 2 <
        geomMeanAbs (convergentLatticeVec θ k) ^ 2 ∧
      geomMeanAbs (convergentLatticeVec θ (k + 1)) < geomMeanAbs (convergentLatticeVec θ k) :=
    fun k hk ↦ geomMeanAbs_sq_convergentLatticeVec_decay hθ hθ1 hθ2 (hK₀ k hk)
  have hstrict_anti : ∀ {j₁ j₂ : ℕ}, K₀ ≤ j₁ → j₁ < j₂ →
      geomMeanAbs (convergentLatticeVec θ j₂) < geomMeanAbs (convergentLatticeVec θ j₁) := by
    intro j₁ j₂ hj₁ hlt
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, j₂ = j₁ + d + 1 := ⟨j₂ - j₁ - 1, by omega⟩
    induction d with
    | zero => simpa using (hstep j₁ hj₁).2
    | succ d ih =>
      have hs : geomMeanAbs (convergentLatticeVec θ (j₁ + (d + 1) + 1)) <
          geomMeanAbs (convergentLatticeVec θ (j₁ + d + 1)) := by
        simpa [Nat.add_assoc] using (hstep (j₁ + d + 1) (by omega)).2
      exact lt_trans hs (ih (by omega))
  -- Geometric decay bound for Π(v_{K₀ + d})^2 ≤ (5 / 6)^d * Π(v_{K₀})^2.
  have hgeom : ∀ d : ℕ,
      geomMeanAbs (convergentLatticeVec θ (K₀ + d)) ^ 2 ≤
        (5 / 6 : ℝ) ^ d * geomMeanAbs (convergentLatticeVec θ K₀) ^ 2 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hd1 := (hstep (K₀ + d) (by omega)).1
      calc geomMeanAbs (convergentLatticeVec θ (K₀ + (d + 1))) ^ 2
          = geomMeanAbs (convergentLatticeVec θ (K₀ + d + 1)) ^ 2 := by ring_nf
        _ ≤ (5 / 6 : ℝ) * geomMeanAbs (convergentLatticeVec θ (K₀ + d)) ^ 2 := by linarith
        _ ≤ (5 / 6 : ℝ) * ((5 / 6 : ℝ) ^ d * geomMeanAbs (convergentLatticeVec θ K₀) ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (5 / 6 : ℝ) ^ (d + 1) * geomMeanAbs (convergentLatticeVec θ K₀) ^ 2 := by ring
  have htend_pi : Tendsto (fun k : ℕ ↦ geomMeanAbs (convergentLatticeVec θ k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Tendsto (fun d : ℕ ↦
        (5 / 6 : ℝ) ^ d * geomMeanAbs (convergentLatticeVec θ K₀) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
        (geomMeanAbs (convergentLatticeVec θ K₀) ^ 2)
    obtain ⟨D, hD⟩ := eventually_atTop.mp
      (hpow0.eventually (gt_mem_nhds (pow_pos hε 2)))
    refine ⟨K₀ + D, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = K₀ + d := ⟨k - K₀, by omega⟩
    have hdD : D ≤ d := by omega
    have hsq_lt : geomMeanAbs (convergentLatticeVec θ (K₀ + d)) ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt (hgeom d) (hD d hdD)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (geomMeanAbs_nonneg _)]
    nlinarith [geomMeanAbs_nonneg (convergentLatticeVec θ (K₀ + d))]
  -- Choose m ≥ K₀ so that Π(v_m) is strictly smaller than Π(A_θ(1,0)) and min_{0 ≤ j ≤ K₀} Π(v_j).
  have h10_pos : 0 < geomMeanAbs (thetaLatticeVec θ 1 0) :=
    geomMeanAbs_pos_of_mem_thetaLattice hθ (thetaLatticeVec_mem θ 1 0)
      (by rw [ne_eq, thetaLatticeVec_eq_zero_iff]; omega)
  have hIcc_ne : (Finset.Icc 0 K₀).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  let δ : ℝ := min (geomMeanAbs (thetaLatticeVec θ 1 0))
    ((Finset.Icc 0 K₀).inf' hIcc_ne fun j ↦ geomMeanAbs (convergentLatticeVec θ j))
  have hδ_pos : 0 < δ := by
    refine lt_min h10_pos ((Finset.lt_inf'_iff hIcc_ne).mpr fun j _ ↦ ?_)
    exact geomMeanAbs_pos_of_mem_thetaLattice hθ (convergentLatticeVec_mem θ j)
      (convergentLatticeVec_ne_zero θ j)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend_pi.eventually (gt_mem_nhds hδ_pos))
  let m : ℕ := max K₀ M₀
  have hm_lt_δ : geomMeanAbs (convergentLatticeVec θ m) < δ := hM₀ m (le_max_right K₀ M₀)
  refine ⟨K₀, m, le_max_left K₀ M₀, fun k hk ↦ (hstep k hk).2, htend_pi, fun k hk_ge_m ↦ ?_⟩
  have hvk_le_vm : geomMeanAbs (convergentLatticeVec θ k) ≤
      geomMeanAbs (convergentLatticeVec θ m) := by
    rcases eq_or_lt_of_le hk_ge_m with rfl | hlt
    · exact le_rfl
    · exact (hstrict_anti (le_max_left K₀ M₀) hlt).le
  have hvk_lt_δ : geomMeanAbs (convergentLatticeVec θ k) < δ := lt_of_le_of_lt hvk_le_vm hm_lt_δ
  refine ⟨convergentLatticeVec_mem θ k, ?_⟩
  rintro ⟨w, hwΛ, hw0, hwn, hwpi⟩
  -- Minimize Π on the nonempty finite ball { u ∈ Λ_θ \ {0} | ‖u‖ ≤ ‖v_k‖ }.
  have hfin : ({ u : Fin 2 → ℝ |
      u ∈ thetaLattice θ ∧ u ≠ 0 ∧ ‖u‖ ≤ ‖convergentLatticeVec θ k‖ }).Finite := by
    refine (lattice_closedBall_finite (thetaLattice θ) ‖convergentLatticeVec θ k‖).subset ?_
    rintro u ⟨huΛ, -, hun⟩
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hun, huΛ⟩
  have hne_s : hfin.toFinset.Nonempty := ⟨w, hfin.mem_toFinset.mpr ⟨hwΛ, hw0, hwn⟩⟩
  obtain ⟨u, hu_in, hu_min⟩ := finset_exists_min_local hfin.toFinset hne_s geomMeanAbs
  obtain ⟨huΛ, hu0, hun⟩ := hfin.mem_toFinset.mp hu_in
  have hu_pi_lt : geomMeanAbs u < geomMeanAbs (convergentLatticeVec θ k) :=
    lt_of_le_of_lt (hu_min w (hfin.mem_toFinset.mpr ⟨hwΛ, hw0, hwn⟩)) hwpi
  have hu_hyp : IsHyperbolicMinimum (thetaLattice θ) u := by
    refine ⟨huΛ, ?_⟩
    rintro ⟨u', hu'Λ, hu'0, hu'n, hu'pi⟩
    have hu'_in : u' ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr ⟨hu'Λ, hu'0, le_trans hu'n hun⟩
    linarith [hu_min u' hu'_in]
  have hu_rel : IsRelativeMinimum (thetaLattice θ) u := hu_hyp.isRelativeMinimum_thetaLattice hθ
  have hu_vert := (isRelativeMinimum_thetaLattice_iff hθ hθ1 hu0).mp hu_rel
  have h01_pi : geomMeanAbs (thetaLatticeVec θ 0 1) = geomMeanAbs (thetaLatticeVec θ 1 0) := by
    have hr := geomMeanAbs_rot90 (thetaLatticeVec θ 1 0)
    rwa [rot90_thetaLatticeVec, neg_zero] at hr
  have hδ_le_10 : δ ≤ geomMeanAbs (thetaLatticeVec θ 1 0) := min_le_left _ _
  have h_not_conv : ∀ j : ℕ, ‖convergentLatticeVec θ j‖ ≤ ‖convergentLatticeVec θ k‖ →
      geomMeanAbs (convergentLatticeVec θ j) < geomMeanAbs (convergentLatticeVec θ k) → False := by
    intro j hjn hjpi
    have hjk : j ≤ k := by
      by_contra! hgt
      exact not_le_of_gt (strictMono_norm_convergentLatticeVec hθ hθ1 hgt) hjn
    rcases le_or_gt j K₀ with hjK₀ | hj_gt_K₀
    · have hj_mem : j ∈ Finset.Icc 0 K₀ := Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjK₀⟩
      have hδ_le_j : δ ≤ geomMeanAbs (convergentLatticeVec θ j) :=
        le_trans (min_le_right _ _) (Finset.inf'_le _ hj_mem)
      linarith
    · rcases eq_or_lt_of_le hjk with rfl | hj_lt_k
      · exact lt_irrefl _ hjpi
      · exact not_lt_of_ge (hstrict_anti hj_gt_K₀.le hj_lt_k).le hjpi
  rcases hu_vert with rfl | rfl | rfl | rfl | ⟨j, rfl | rfl | h | h⟩
  · linarith
  · rw [geomMeanAbs_neg] at hu_pi_lt; linarith
  · rw [h01_pi] at hu_pi_lt; linarith
  · rw [geomMeanAbs_neg, h01_pi] at hu_pi_lt; linarith
  · exact h_not_conv j hun hu_pi_lt
  · rw [norm_neg] at hun
    rw [geomMeanAbs_neg] at hu_pi_lt
    exact h_not_conv j hun hu_pi_lt
  · have hpk : thetaLatticeVec θ (θ.convergent j).num (-((θ.convergent j).den : ℤ)) =
        -rot90 (convergentLatticeVec θ j) := by
      rw [rot90_convergentLatticeVec_eq, neg_neg]
    rw [h, hpk, norm_neg, norm_rot90] at hun
    rw [h, hpk, geomMeanAbs_neg, geomMeanAbs_rot90] at hu_pi_lt
    exact h_not_conv j hun hu_pi_lt
  · have hpk : -thetaLatticeVec θ (θ.convergent j).num (-((θ.convergent j).den : ℤ)) =
        rot90 (convergentLatticeVec θ j) := (rot90_convergentLatticeVec_eq θ j).symm
    rw [h, hpk, norm_rot90] at hun
    rw [h, hpk, geomMeanAbs_rot90] at hu_pi_lt
    exact h_not_conv j hun hu_pi_lt

/-- **Lemma 2** (`\label{l:relative_is_hyperbolic}`, `weak_exp_real_number.tex:L595-603`):
let $\theta \in \mathbb{R} \setminus \mathbb{Q}$ satisfy $1 < \theta < 2$ and
$q_k |q_k\theta - p_k| > 3 q_{k+1} |q_{k+1}\theta - p_{k+1}|$ for all sufficiently large $k$.
Then there exists $R > 0$ such that every relative minimum $\mathbf{z}$ of $\Lambda_\theta$ with
$|\mathbf{z}| \ge R$ is also a hyperbolic minimum of $\Lambda_\theta$. -/
theorem isHyperbolicMinimum_of_isRelativeMinimum_eventually {θ : ℝ} (hθ : Irrational θ)
    (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hdecay : ∀ᶠ k : ℕ in atTop,
      3 * ((θ.convergent (k + 1)).den : ℝ) *
          |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| <
        ((θ.convergent k).den : ℝ) *
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)|) :
    ∃ R > (0 : ℝ), ∀ z : Fin 2 → ℝ, R ≤ ‖z‖ →
      IsRelativeMinimum (thetaLattice θ) z → IsHyperbolicMinimum (thetaLattice θ) z := by
  obtain ⟨_, m, -, -, -, hm_hyp⟩ :=
    exists_index_all_convergentLatticeVec_hyperbolic hθ hθ1 hθ2 hdecay
  let R : ℝ := ‖convergentLatticeVec θ m‖
  have hθ_lt_R : θ < R := theta_lt_norm_convergentLatticeVec hθ hθ1 m
  have hR_pos : 0 < R := lt_trans (by linarith) hθ_lt_R
  refine ⟨R, hR_pos, fun z hz_norm hz_rel ↦ ?_⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, norm_zero] at hz_norm
    linarith
  have hz_gt_θ : θ < ‖z‖ := lt_of_lt_of_le hθ_lt_R hz_norm
  have h10_norm : ‖thetaLatticeVec θ 1 0‖ = θ := by
    rw [norm_fin_two, thetaLatticeVec_zero_apply, thetaLatticeVec_one_apply]
    simp only [Int.cast_one, mul_one, Int.cast_zero, sub_zero, mul_zero, add_zero,
      abs_of_pos (by linarith : 0 < θ), abs_one]
    exact max_eq_left hθ1.le
  have h01_norm : ‖thetaLatticeVec θ 0 1‖ = θ := by
    have hr := norm_rot90 (thetaLatticeVec θ 1 0)
    rwa [rot90_thetaLatticeVec, neg_zero, h10_norm] at hr
  have hk_vert := (isRelativeMinimum_thetaLattice_iff hθ hθ1 hz_ne).mp hz_rel
  have h_from_norm : ∀ k : ℕ, R ≤ ‖convergentLatticeVec θ k‖ →
      IsHyperbolicMinimum (thetaLattice θ) (convergentLatticeVec θ k) := by
    intro k hkR
    have hmk : m ≤ k := by
      by_contra! hlt
      exact not_le_of_gt (strictMono_norm_convergentLatticeVec hθ hθ1 hlt) hkR
    exact hm_hyp k hmk
  rcases hk_vert with rfl | rfl | rfl | rfl | ⟨k, rfl | rfl | h | h⟩
  · exfalso; rw [h10_norm] at hz_gt_θ; exact lt_irrefl _ hz_gt_θ
  · exfalso; rw [norm_neg, h10_norm] at hz_gt_θ; exact lt_irrefl _ hz_gt_θ
  · exfalso; rw [h01_norm] at hz_gt_θ; exact lt_irrefl _ hz_gt_θ
  · exfalso; rw [norm_neg, h01_norm] at hz_gt_θ; exact lt_irrefl _ hz_gt_θ
  · exact h_from_norm k hz_norm
  · rw [norm_neg] at hz_norm
    exact isHyperbolicMinimum_neg_iff.mpr (h_from_norm k hz_norm)
  · have hpk : thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) =
        -rot90 (convergentLatticeVec θ k) := by
      rw [rot90_convergentLatticeVec_eq, neg_neg]
    rw [h, hpk] at hz_norm ⊢
    rw [norm_neg, norm_rot90] at hz_norm
    rw [isHyperbolicMinimum_neg_iff, isHyperbolicMinimum_rot90_thetaLattice_iff]
    exact h_from_norm k hz_norm
  · have hpk : -thetaLatticeVec θ (θ.convergent k).num (-((θ.convergent k).den : ℤ)) =
        rot90 (convergentLatticeVec θ k) := (rot90_convergentLatticeVec_eq θ k).symm
    rw [h, hpk] at hz_norm ⊢
    rw [norm_rot90] at hz_norm
    rw [isHyperbolicMinimum_rot90_thetaLattice_iff]
    exact h_from_norm k hz_norm

/-- **Unnumbered Corollary** (`\label{eq:hat_hat_omega_in_terms_of_relative_minima}`,
`weak_exp_real_number.tex:L733-742`): if $\theta \in \mathbb{R} \setminus \mathbb{Q}$ satisfies
$1 < \theta < 2$ and $q_k |q_k\theta - p_k| > 3 q_{k+1} |q_{k+1}\theta - p_{k+1}|$ for all
sufficiently large $k$, then for $\mathbf{v}_k = (q_k\theta - p_k, q_k + p_k\theta)$ ($k \ge 0$),
$\hat{\hat\omega}(\Lambda_\theta) = \sup\{\gamma \in \mathbb{R} \mid \exists K \in \mathbb{N},\
\forall k \ge K,\ \Pi(\mathbf{v}_k) \le |\mathbf{v}_{k+1}|^{-\gamma}\}$. -/
theorem weakUniformLatticeExponent_thetaLattice_eq_sSup_convergents {θ : ℝ}
    (hθ : Irrational θ) (hθ1 : 1 < θ) (hθ2 : θ < 2)
    (hdecay : ∀ᶠ k : ℕ in atTop,
      3 * ((θ.convergent (k + 1)).den : ℝ) *
          |((θ.convergent (k + 1)).den : ℝ) * θ - ((θ.convergent (k + 1)).num : ℝ)| <
        ((θ.convergent k).den : ℝ) *
          |((θ.convergent k).den : ℝ) * θ - ((θ.convergent k).num : ℝ)|) :
    weakUniformLatticeExponent (thetaLattice θ) =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' { γ : ℝ |
        ∃ K : ℕ, ∀ k ≥ K,
          geomMeanAbs (convergentLatticeVec θ k) ≤ ‖convergentLatticeVec θ (k + 1)‖ ^ (-γ) }) := by
  classical
  let _ : DiscreteTopology (thetaLattice θ) := discreteTopology_thetaLattice θ
  let _ : IsZLattice ℝ (thetaLattice θ) := isZLattice_thetaLattice θ
  obtain ⟨K₀, m, hK₀_le_m, hpi_dec, htend_pi, _⟩ :=
    exists_index_all_convergentLatticeVec_hyperbolic hθ hθ1 hθ2 hdecay
  have hsmall : ∀ ε > (0 : ℝ), ∃ w ∈ thetaLattice θ, w ≠ 0 ∧ geomMeanAbs w < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htend_pi.eventually (gt_mem_nhds hε))
    exact ⟨convergentLatticeVec θ k, convergentLatticeVec_mem θ k,
      convergentLatticeVec_ne_zero θ k, hk k le_rfl⟩
  have hne : ∃ w ∈ thetaLattice θ, w ≠ 0 :=
    ⟨convergentLatticeVec θ 0, convergentLatticeVec_mem θ 0, convergentLatticeVec_ne_zero θ 0⟩
  obtain ⟨z, hz⟩ := exists_isSuccessiveHyperbolicMinimaSeq (thetaLattice θ) hne
    (fun w hw hw0 ↦ geomMeanAbs_pos_of_mem_thetaLattice hθ hw hw0) hsmall
  rw [weakUniformLatticeExponent_eq_sSup_successiveHyperbolicMinima (thetaLattice θ) hz hsmall]
  -- Map z (t + 2) to its convergent index idx t, and show idx (m + j) = idx m + j for all j!
  have hex_t : ∀ t : ℕ, ∃ n : ℕ, ‖z (t + 2)‖ = ‖convergentLatticeVec θ n‖ ∧
      geomMeanAbs (z (t + 2)) = geomMeanAbs (convergentLatticeVec θ n) :=
    fun t ↦ exists_convergent_norm_geomMeanAbs_of_successive hθ hθ1 hz (by omega)
  let idx : ℕ → ℕ := fun t ↦ Classical.choose (hex_t t)
  have hidx_spec : ∀ t : ℕ, ‖z (t + 2)‖ = ‖convergentLatticeVec θ (idx t)‖ ∧
      geomMeanAbs (z (t + 2)) = geomMeanAbs (convergentLatticeVec θ (idx t)) :=
    fun t ↦ Classical.choose_spec (hex_t t)
  have hstrict_v := strictMono_norm_convergentLatticeVec hθ hθ1
  have hidx_strict : ∀ t : ℕ, idx t < idx (t + 1) := by
    intro t
    have hlt_z : ‖z (t + 2)‖ < ‖z (t + 3)‖ := hz.2.1 (t + 2) (by omega)
    rw [(hidx_spec t).1, show t + 3 = (t + 1) + 2 by omega, (hidx_spec (t + 1)).1] at hlt_z
    by_contra! hle
    exact not_le_of_gt hlt_z (hstrict_v.monotone hle)
  have hidx_ge : ∀ t : ℕ, t ≤ idx t := by
    intro t
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => have := hidx_strict t; omega
  let m₁ : ℕ := idx m
  have hm_le_m₁ : m ≤ m₁ := hidx_ge m
  have hK₀_le_m₁ : K₀ ≤ m₁ := le_trans hK₀_le_m hm_le_m₁
  -- No convergent index ≥ m₁ can be skipped by z because succHyperbolicRegion inter Λ_θ = {0}!
  have hidx_shift : ∀ j : ℕ, idx (m + j) = m₁ + j := by
    intro j
    induction j with
    | zero => simp [m₁]
    | succ j ih =>
      have hlt_step : m₁ + j < idx (m + (j + 1)) := by
        simpa [Nat.add_assoc, ih] using hidx_strict (m + j)
      by_contra hne_eq
      have hgt_step : m₁ + j + 1 < idx (m + (j + 1)) := by omega
      let w := convergentLatticeVec θ (m₁ + j + 1)
      have hw_norm_lt : ‖w‖ < ‖z (m + j + 2 + 1)‖ := by
        have hz_eq : ‖z (m + j + 2 + 1)‖ = ‖convergentLatticeVec θ (idx (m + (j + 1)))‖ := by
          rw [show m + j + 2 + 1 = (m + (j + 1)) + 2 by omega]
          exact (hidx_spec (m + (j + 1))).1
        rw [hz_eq]
        exact hstrict_v hgt_step
      have hw_pi_lt : geomMeanAbs w < geomMeanAbs (z (m + j + 2)) := by
        have hz_pi : geomMeanAbs (z (m + j + 2)) =
            geomMeanAbs (convergentLatticeVec θ (m₁ + j)) := by
          rw [(hidx_spec (m + j)).2, ih]
        rw [hz_pi]
        exact hpi_dec (m₁ + j) (by omega)
      have hw_mem : w ∈ succHyperbolicRegion (z (m + j + 2)) (z (m + j + 2 + 1)) ∩
          (thetaLattice θ : Set (Fin 2 → ℝ)) :=
        ⟨⟨hw_norm_lt, hw_pi_lt⟩, convergentLatticeVec_mem θ (m₁ + j + 1)⟩
      rw [hz.2.2.2 (m + j + 2) (by omega), Set.mem_singleton_iff] at hw_mem
      exact convergentLatticeVec_ne_zero θ (m₁ + j + 1) hw_mem
  -- The two defining sets of exponents γ are now identical!
  congr 2
  ext γ
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨Kz, _, hKz⟩
    refine ⟨max m₁ (Kz + m₁), fun k hk ↦ ?_⟩
    have hk_m₁ : m₁ ≤ k := le_trans (le_max_left _ _) hk
    let j : ℕ := k - m₁
    have hj_eq : m₁ + j = k := by omega
    let r : ℕ := m + j + 2
    have hr_ge_Kz : Kz ≤ r := by
      have hk_ge : Kz + m₁ ≤ k := le_trans (le_max_right _ _) hk
      omega
    have hpi_eq : geomMeanAbs (z r) = geomMeanAbs (convergentLatticeVec θ k) := by
      dsimp [r]
      rw [show m + j + 2 = (m + j) + 2 by omega, (hidx_spec (m + j)).2, hidx_shift j, hj_eq]
    have hnorm_eq : ‖z (r + 1)‖ = ‖convergentLatticeVec θ (k + 1)‖ := by
      dsimp [r]
      rw [show m + j + 2 + 1 = (m + (j + 1)) + 2 by omega, (hidx_spec (m + (j + 1))).1,
        hidx_shift (j + 1), show m₁ + (j + 1) = k + 1 by omega]
    have hineq := hKz r hr_ge_Kz
    rwa [hpi_eq, hnorm_eq] at hineq
  · rintro ⟨Kv, hKv⟩
    refine ⟨max (m + 2) (Kv + m + 2), by omega, fun r hr ↦ ?_⟩
    have hr_m2 : m + 2 ≤ r := le_trans (le_max_left _ _) hr
    let j : ℕ := r - (m + 2)
    have hr_eq : r = (m + j) + 2 := by omega
    let k : ℕ := m₁ + j
    have hk_ge_Kv : Kv ≤ k := by
      have hr_ge : Kv + m + 2 ≤ r := le_trans (le_max_right _ _) hr
      omega
    have hpi_eq : geomMeanAbs (z r) = geomMeanAbs (convergentLatticeVec θ k) := by
      rw [hr_eq, (hidx_spec (m + j)).2, hidx_shift j]
    have hnorm_eq : ‖z (r + 1)‖ = ‖convergentLatticeVec θ (k + 1)‖ := by
      rw [show r + 1 = (m + (j + 1)) + 2 by omega, (hidx_spec (m + (j + 1))).1,
        hidx_shift (j + 1), show m₁ + (j + 1) = k + 1 by omega]
    rw [hpi_eq, hnorm_eq]
    exact hKv k hk_ge_Kv

end Papers.arxiv_2507_03554
