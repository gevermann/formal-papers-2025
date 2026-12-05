module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02986.DistanceFormulation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Dominance-Move Single-Objective Formulation, Monotonicity, and Pareto Optimality

This module formalizes the local Lipschitz, directional descent, Pareto dominance monotonicity,
equality witnesses, and unique-minimizer global Pareto optimality properties of the single-objective
dominance-move formulation $R^{\mathrm{Do}}_Y$ from Section 5 of `arXiv:2504.02986v1` under
standard Lean axioms.

## Main declarations

- **Auxiliary Lipschitzness, boundary jump, and repaired formulation theorems**:
  `isLipschitzNearOn_domMovePsi1`, `isLipschitzNearOn_domMovePsi2`,
  `domMovePsi_jump_and_not_isSingleObjectiveFormulation`,
  `domMovePhi_not_eq_sum_sub_of_exists_lt`,
  `isLipschitzNearOn_domMovePsi_of_forall_exists_lt`,
  `isLipschitzNearOn_domMovePsi_of_exists_forall_lt`,
  `clarkeJahnDirDeriv_domMovePsi_neg`,
  `isSingleObjectiveFormulation_domMovePhi_of_avoid_boundary`.
- **Dominance monotonicity, equality witnesses, and Pareto optimality**:
  `domMovePhi_mono`, `domMovePsi_le_of_dominates`, `domMovePhi_lt_of_objStrictlyDominates`,
  `domMovePsi_lt_of_strictlyDominates`, `domMovePsi_dominance_props`,
  `exists_strictlyDominates_domMovePsi_eq_zero`,
  `domMovePsi_eq_of_dominates_incomparable`, `domMovePsi_eq_of_dominates_dominated`,
  `domMovePsi_eq_of_dominates_dominating`, `isParetoOptimal_of_unique_min_domMovePsi`,
  `isParetoOptimal_of_isMinOn_unique_domMovePsi`, `biobjectiveCurvedDominanceMove_witness`.

## Source correspondence

- Section 5 (`\ref{sect:Single-objective reformulations}`):
  - Theorem 5.1 (lines 449–467): `isLipschitzNearOn_domMovePsi1`,
    `isLipschitzNearOn_domMovePsi2`,
    `domMovePsi_jump_and_not_isSingleObjectiveFormulation` (counterexample to global Condition 1
    and the displayed $\max$-bound), `domMovePhi_not_eq_sum_sub_of_exists_lt` (counterexample to
    the multi-reference sum identity), `clarkeJahnDirDeriv_domMovePsi_neg` (unconditional
    Condition 2), and `isSingleObjectiveFormulation_domMovePhi_of_avoid_boundary` (repaired
    Theorem 5.1 outside the non-strict dominance boundary).
  - Lemma 5.2 (`\ref{lem:formulation_dominance_prop}`, lines 471–506) and Figure 2
    (`\ref{fig:counter-examples_for_psi_equality}`, lines 508–557):
    `domMovePsi_lt_of_strictlyDominates`, `domMovePsi_le_of_dominates`,
    `domMovePsi_dominance_props`, `domMovePsi_eq_of_dominates_incomparable`,
    `domMovePsi_eq_of_dominates_dominated`, `domMovePsi_eq_of_dominates_dominating`.
  - Theorem 5.2 (lines 561–565): `isParetoOptimal_of_unique_min_domMovePsi`,
    `isParetoOptimal_of_isMinOn_unique_domMovePsi`.

## Formalization Notes

- In Section 5, Theorem 5.1 (`arXiv:2504.02986v1`, lines 449–467) states that $R^{\mathrm{Do}}_Y$
  satisfies Definition 5.1 for every reference set $Y$ and locally Lipschitz objective $f$, using
  the bound $|\psi^{\mathrm{Do}}_Y(\bar{\mathbf{x}}) - \psi^{\mathrm{Do}}_Y(\mathbf{x})| \le
  |\max\{\psi^{\mathrm{Do},1}_Y(\bar{\mathbf{x}}), \psi^{\mathrm{Do},2}_Y(\bar{\mathbf{x}})\} -
  \max\{\psi^{\mathrm{Do},1}_Y(\mathbf{x}), \psi^{\mathrm{Do},2}_Y(\mathbf{x})\}|$. On
  $n = m = 2$, $\Omega = \mathbb{R}^2$, $f(\mathbf{x}) = \mathbf{x}$, $Y = \{(1, 3)\}$, and
  $\bar{\mathbf{x}} = (2, 3)$, $\psi^{\mathrm{Do}}_Y$ jumps from $1$ at $(2, 3)$ to $-\varepsilon$
  at $(2, 3 - \varepsilon)$ ($\varepsilon > 0$), while the right-hand side of the displayed bound
  vanishes for all $\varepsilon \in (0, 1]$
  (`domMovePsi_jump_and_not_isSingleObjectiveFormulation`). In addition, when $|Y| \ge 2$ and
  $f(\bar{\mathbf{x}}) < \mathbf{r}$ for some $\mathbf{r} \in Y$,
  $\psi^{\mathrm{Do}}_Y(\bar{\mathbf{x}})$ need not equal
  $\sum_{i=1}^m (f_i(\bar{\mathbf{x}}) - \tilde{r}_i)$ for any $\tilde{r} \in Y$
  (`domMovePhi_not_eq_sum_sub_of_exists_lt`), although the second condition of Definition 5.1
  still holds unconditionally (`clarkeJahnDirDeriv_domMovePsi_neg`), and full local Lipschitzness
  holds outside the non-strict dominance boundary
  (`isSingleObjectiveFormulation_domMovePhi_of_avoid_boundary`).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2504_02986

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma eventually_clarkeJahn_mem_inter {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)}
    (hU : U ∈ 𝓝 x) (hd : d ∈ hypertangentCone Ω x) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] x ×ˢ 𝓝[>] (0 : ℝ),
      p.1 ∈ U ∩ Ω ∧ p.1 + p.2 • d ∈ U ∩ Ω ∧ 0 < p.2 := by
  rw [mem_hypertangentCone_iff] at hd
  obtain ⟨_, ε, hε, hball⟩ := hd
  obtain ⟨r, hr, hU_ball⟩ := Metric.mem_nhds_iff.1 hU
  let τ : ℝ := min ε (r / (2 * (‖d‖ + 1)))
  filter_upwards [prod_mem_prod
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (lt_min hε (half_pos hr)))))
    (Ioo_mem_nhdsGT (lt_min hε (div_pos hr (by positivity)) : 0 < τ))]
    with p ⟨⟨hpΩ, hp_ball⟩, ht0, htτ⟩
  have hpdU : p.1 + p.2 • d ∈ U := hU_ball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show p.1 + p.2 • d - x = (p.1 - x) + p.2 • d by abel]
    have hy_lt : ‖p.1 - x‖ < r / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (Metric.mem_ball.1 hp_ball).trans_le (min_le_right _ _)
    have htd_lt : ‖p.2 • d‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      calc p.2 * ‖d‖ ≤ p.2 * (‖d‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
        _ < (r / (2 * (‖d‖ + 1))) * (‖d‖ + 1) :=
          mul_lt_mul_of_pos_right (htτ.trans_le (min_le_right _ _)) (by positivity)
        _ = r / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt ((add_lt_add hy_lt htd_lt).trans_eq (add_halves r))
  exact ⟨⟨hU_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hr.le)) hp_ball),
    hpΩ⟩, ⟨hpdU, hball p.1 ⟨hpΩ, Metric.ball_subset_ball (min_le_left _ _) hp_ball⟩ d
      (Metric.mem_ball_self hε) p.2 ht0 (htτ.trans_le (min_le_left _ _))⟩, ht0⟩

private lemma clarkeJahnDirDeriv_eq_of_hypertangent_empty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ)
    {x v : EuclideanSpace ℝ (Fin n)} (hH : hypertangentCone Ω x = ∅) :
    clarkeJahnDirDeriv Ω g₁ x v = clarkeJahnDirDeriv Ω g₂ x v := by
  rw [clarkeJahnDirDeriv_def, clarkeJahnDirDeriv_def, hH, nhdsWithin_empty]
  simp [limUnder]

/-! ### Dominance-Move Regularity, Boundary Jump, and Repaired Formulation -/

section DominanceMoveProperties

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {Y : Finset (Fin m → ℝ)}

/-- Local Lipschitz continuity of $\psi^{\mathrm{Do},1}_Y$ whenever $f$ is componentwise locally
Lipschitz near $\bar{x}$ on $\Omega$. -/
theorem isLipschitzNearOn_domMovePsi1 {xBar : EuclideanSpace ℝ (Fin n)}
    (hLip : IsVecLipschitzNearOn Ω f xBar) :
    IsLipschitzNearOn Ω (domMovePsi1 Y f) xBar := by
  by_cases hY : Y.Nonempty
  · have heq : domMovePsi1 Y f =
        fun x ↦ Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (r i - f x i)) := by
      ext x; simp [domMovePsi1_apply, hY]
    rw [heq]
    exact isLipschitzNearOn_finset_inf' hY fun r _ ↦
      IsLipschitzNearOn.finset_sum Finset.univ fun i _ ↦
        (IsLipschitzNearOn.const 0).sup
          ((IsLipschitzNearOn.const (r i)).sub (isVecLipschitzNearOn_iff.1 hLip i))
  · have heq : domMovePsi1 Y f = fun _ ↦ 0 := by
      ext x; simp [domMovePsi1_apply, domMovePhi1_def, hY]
    rw [heq]; exact IsLipschitzNearOn.const 0

/-- Local Lipschitz continuity of $\psi^{\mathrm{Do},2}_Y$ whenever $f$ is componentwise locally
Lipschitz near $\bar{x}$ on $\Omega$. -/
theorem isLipschitzNearOn_domMovePsi2 {xBar : EuclideanSpace ℝ (Fin n)}
    (hLip : IsVecLipschitzNearOn Ω f xBar) :
    IsLipschitzNearOn Ω (domMovePsi2 Y f) xBar := by
  by_cases hY : Y.Nonempty
  · have heq : domMovePsi2 Y f =
        fun x ↦ Y.inf' hY (fun r ↦ ∑ i : Fin m, max 0 (f x i - r i)) := by
      ext x; simp [domMovePsi2_apply, hY]
    rw [heq]
    exact isLipschitzNearOn_finset_inf' hY fun r _ ↦
      IsLipschitzNearOn.finset_sum Finset.univ fun i _ ↦
        (IsLipschitzNearOn.const 0).sup
          ((isVecLipschitzNearOn_iff.1 hLip i).sub (IsLipschitzNearOn.const (r i)))
  · have heq : domMovePsi2 Y f = fun _ ↦ 0 := by
      ext x; simp [domMovePsi2_apply, domMovePhi2_def, hY]
    rw [heq]; exact IsLipschitzNearOn.const 0

/-- Biobjective counterexample on $\Omega = \mathbb{R}^2$ with $f(x) = (x_0, x_1)$,
$Y = \{(1, 3)\}$, and $\bar{x} = (2, 3)$ showing:
1. For every $\varepsilon \in (0, 1]$, at $x_\varepsilon = (2, 3 - \varepsilon)$ we have
   $\|x_\varepsilon - \bar{x}\| = \varepsilon$,
   $|\psi^{\mathrm{Do}}_Y(\bar{x}) - \psi^{\mathrm{Do}}_Y(x_\varepsilon)| = 1 + \varepsilon$, and
   $|\max\{\psi^{\mathrm{Do},1}_Y(\bar{x}), \psi^{\mathrm{Do},2}_Y(\bar{x})\} -
   \max\{\psi^{\mathrm{Do},1}_Y(x_\varepsilon), \psi^{\mathrm{Do},2}_Y(x_\varepsilon)\}| = 0$;
2. $\psi^{\mathrm{Do}}_Y$ is neither continuous nor locally Lipschitz at $\bar{x} = (2, 3)$;
3. $\varphi^{\mathrm{Do}}_Y$ does not satisfy `IsSingleObjectiveFormulation` on $\mathbb{R}^2$. -/
theorem domMovePsi_jump_and_not_isSingleObjectiveFormulation :
    let f₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![x 0, x 1];
    let Y₀ : Finset (Fin 2 → ℝ) := {![1, 3]};
    let xBar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 3];
    IsReferenceSet Y₀ ∧ IsVecLipschitzNearOn Set.univ f₂ xBar ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let xε : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 3 - ε];
        ‖xε - xBar‖ = ε ∧
          |domMovePsi Y₀ f₂ xBar - domMovePsi Y₀ f₂ xε| = 1 + ε ∧
          |max (domMovePsi1 Y₀ f₂ xBar) (domMovePsi2 Y₀ f₂ xBar) -
            max (domMovePsi1 Y₀ f₂ xε) (domMovePsi2 Y₀ f₂ xε)| = 0) ∧
      ¬ ContinuousAt (domMovePsi Y₀ f₂) xBar ∧
      ¬ IsLipschitzNearOn Set.univ (domMovePsi Y₀ f₂) xBar ∧
      ¬ IsSingleObjectiveFormulation Set.univ f₂ Y₀ (domMovePhi Y₀) := by
  intro f₂ Y₀ xBar
  have hY₀ : IsReferenceSet Y₀ := isReferenceSet_singleton ![1, 3]
  have hLip : IsVecLipschitzNearOn Set.univ f₂ xBar :=
    isVecLipschitzNearOn_iff.2 fun i ↦ isLipschitzNearOn_iff.2
      ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
        fin_cases i <;> simpa [f₂, one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) _⟩
  have hdom_bar : ∃ r ∈ Y₀, ObjDominates r (f₂ xBar) :=
    ⟨![1, 3], Finset.mem_singleton_self _, objDominates_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, xBar], 0, by norm_num [f₂, xBar]⟩⟩
  have hval_bar1 : domMovePsi1 Y₀ f₂ xBar = 0 := by
    simp [domMovePsi1_apply, Y₀, Fin.sum_univ_two, f₂, xBar]
  have hval_bar2 : domMovePsi2 Y₀ f₂ xBar = 1 := by
    simp [domMovePsi2_apply, Y₀, Fin.sum_univ_two, f₂, xBar]
    norm_num
  have hval_bar : domMovePsi Y₀ f₂ xBar = 1 := by
    rw [domMovePsi_apply, domMovePhi_of_dominated hdom_bar, ← domMovePsi2_apply, hval_bar2]
  have hjump : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let xε : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 3 - ε];
      ‖xε - xBar‖ = ε ∧
        |domMovePsi Y₀ f₂ xBar - domMovePsi Y₀ f₂ xε| = 1 + ε ∧
        |max (domMovePsi1 Y₀ f₂ xBar) (domMovePsi2 Y₀ f₂ xBar) -
          max (domMovePsi1 Y₀ f₂ xε) (domMovePsi2 Y₀ f₂ xε)| = 0 := by
    intro ε hε hε1 xε
    have hnorm : ‖xε - xBar‖ = ε := by
      have hsq : ‖xε - xBar‖ ^ 2 = ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h0 : (xε - xBar) 0 = 0 := by change (2 : ℝ) - 2 = 0; ring
        have h1 : (xε - xBar) 1 = -ε := by change (3 - ε) - 3 = -ε; ring
        rw [h0, h1]; simp
      nlinarith [norm_nonneg (xε - xBar), hε]
    have hndom_ε : ¬ ∃ r ∈ Y₀, ObjDominates r (f₂ xε) := by
      rintro ⟨r, hr, hdom⟩
      rw [Finset.mem_singleton] at hr; subst hr
      have hle1 : (3 : ℝ) ≤ 3 - ε := (objDominates_iff.1 hdom).1 1
      linarith
    have hval_ε1 : domMovePsi1 Y₀ f₂ xε = ε := by
      simp only [domMovePsi1_apply, Y₀, domMovePhi1_of_nonempty (Finset.singleton_nonempty _),
        Finset.inf'_singleton, Fin.sum_univ_two, f₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx0 : xε 0 = 2 := rfl
      have hx1 : xε 1 = 3 - ε := rfl
      rw [hx0, hx1, max_eq_left (by norm_num : (1 : ℝ) - 2 ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ 3 - (3 - ε))]
      ring
    have hval_ε2 : domMovePsi2 Y₀ f₂ xε = 1 := by
      simp only [domMovePsi2_apply, Y₀, domMovePhi2_of_nonempty (Finset.singleton_nonempty _),
        Finset.inf'_singleton, Fin.sum_univ_two, f₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hx0 : xε 0 = 2 := rfl
      have hx1 : xε 1 = 3 - ε := rfl
      rw [hx0, hx1, max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1),
        max_eq_left (by linarith : (3 - ε) - 3 ≤ 0)]
      ring
    have hval_ε : domMovePsi Y₀ f₂ xε = -ε := by
      rw [domMovePsi_apply, domMovePhi_of_not_dominated hndom_ε, ← domMovePsi1_apply, hval_ε1]
    refine ⟨hnorm, ?_, ?_⟩
    · rw [hval_bar, hval_ε, sub_neg_eq_add, abs_of_pos (by linarith)]
    · rw [hval_bar1, hval_bar2, hval_ε1, hval_ε2,
        max_eq_right zero_le_one, max_eq_right hε1, sub_self, abs_zero]
  have hnot_cont : ¬ ContinuousAt (domMovePsi Y₀ f₂) xBar := fun hcont ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
    let ε : ℝ := min (δ / 2) 1
    have hε : 0 < ε := lt_min (half_pos hδ) zero_lt_one
    have hε1 : ε ≤ 1 := min_le_right _ _
    obtain ⟨hnorm, habs, -⟩ := hjump ε hε hε1
    let xε : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 3 - ε]
    have hdist_lt : dist xε xBar < δ := by
      rw [dist_eq_norm, hnorm]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hlt := hball hdist_lt
    rw [Real.dist_eq, abs_sub_comm, habs] at hlt
    linarith
  have hnot_lip : ¬ IsLipschitzNearOn Set.univ (domMovePsi Y₀ f₂) xBar := fun hlip_ψ ↦ by
    obtain ⟨K, hK, U, hU, hbound⟩ := isLipschitzNearOn_iff.1 hlip_ψ
    obtain ⟨r, hr, hU_ball⟩ := Metric.mem_nhds_iff.1 hU
    let ε : ℝ := min (min (r / 2) 1) (1 / (2 * (K + 1)))
    have hε : 0 < ε := lt_min (lt_min (half_pos hr) zero_lt_one) (by positivity)
    have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨hnorm, habs, -⟩ := hjump ε hε hε1
    let xε : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 3 - ε]
    have hxε_U : xε ∈ U ∩ Set.univ := ⟨hU_ball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, hnorm]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr), mem_univ _⟩
    have hxBar_U : xBar ∈ U ∩ Set.univ := ⟨mem_of_mem_nhds hU, mem_univ _⟩
    have hle := hbound xBar hxBar_U xε hxε_U
    rw [habs, norm_sub_rev, hnorm] at hle
    have hKε : K * ε < 1 := by
      calc K * ε ≤ (K + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ ≤ (K + 1) * (1 / (2 * (K + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    linarith
  have hnot_form : ¬ IsSingleObjectiveFormulation Set.univ f₂ Y₀ (domMovePhi Y₀) := fun hform ↦
    hnot_lip (hform.2.1 xBar (mem_univ xBar) hLip)
  exact ⟨hY₀, hLip, hjump, hnot_cont, hnot_lip, hnot_form⟩

/-- Multi-reference counterexample on $Y = \{(1, 10), (3, 1)\}$ and $y = (0, 2)$ showing that
$y < (1, 10) \in Y$ holds and $\varphi^{\mathrm{Do}}_Y(y) = -3$, yet
$\varphi^{\mathrm{Do}}_Y(y) \ne \sum_{i=1}^2 (y_i - \tilde{r}_i)$ for every $\tilde{r} \in Y$. -/
theorem domMovePhi_not_eq_sum_sub_of_exists_lt :
    let Y₂ : Finset (Fin 2 → ℝ) := {![1, 10], ![3, 1]};
    let y : Fin 2 → ℝ := ![0, 2];
    IsReferenceSet Y₂ ∧ (∃ r ∈ Y₂, ∀ i, y i < r i) ∧ domMovePhi Y₂ y = -3 ∧
      ∀ rTilde ∈ Y₂, domMovePhi Y₂ y ≠ ∑ i : Fin 2, (y i - rTilde i) := by
  intro Y₂ y
  have hY₂ : IsReferenceSet Y₂ := by
    refine ⟨⟨![1, 10], by simp [Y₂]⟩, fun r₁ hr₁ r₂ hr₂ hdom ↦ ?_⟩
    simp only [Y₂, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact ObjDominates.irrefl _ hdom
    · have := (objDominates_iff.1 hdom).1 1; norm_num at this
    · have := (objDominates_iff.1 hdom).1 0; norm_num at this
    · exact ObjDominates.irrefl _ hdom
  have hex_lt : ∃ r ∈ Y₂, ∀ i, y i < r i :=
    ⟨![1, 10], by simp [Y₂], fun i ↦ by fin_cases i <;> norm_num [y]⟩
  have hndom : ¬ ∃ r ∈ Y₂, ObjDominates r y := by
    rintro ⟨r, hr, hdom⟩
    simp only [Y₂, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · have := (objDominates_iff.1 hdom).1 0; norm_num [y] at this
    · have := (objDominates_iff.1 hdom).1 0; norm_num [y] at this
  have hval : domMovePhi Y₂ y = -3 := by
    rw [domMovePhi_of_not_dominated hndom, domMovePhi1_of_nonempty hY₂.nonempty]
    suffices Y₂.inf' hY₂.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - y i)) = 3 by linarith
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r hr ↦ ?_)
    · calc Y₂.inf' hY₂.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - y i))
          ≤ ∑ i : Fin 2, max 0 ((![3, 1] : Fin 2 → ℝ) i - y i) :=
            Finset.inf'_le _ (by simp [Y₂] : (![3, 1] : Fin 2 → ℝ) ∈ Y₂)
        _ = 3 := by norm_num [Fin.sum_univ_two, y]
    · simp only [Y₂, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_two, y]
  refine ⟨hY₂, hex_lt, hval, fun rTilde hrTilde ↦ ?_⟩
  rw [hval]
  simp only [Y₂, Finset.mem_insert, Finset.mem_singleton] at hrTilde
  rcases hrTilde with rfl | rfl <;> norm_num [Fin.sum_univ_two, y]

private lemma exists_nhds_abs_sub_lt_of_isVecLipschitzNearOn [NeZero m]
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : xTilde ∈ Ω)
    (hLip : IsVecLipschitzNearOn Ω f xTilde) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ 𝓝 xTilde, ∀ x ∈ V ∩ Ω, ∀ i : Fin m, |f x i - f xTilde i| < δ := by
  choose K hK U hU hlip_i using fun i ↦
    isLipschitzNearOn_iff.1 (isVecLipschitzNearOn_iff.1 hLip i)
  let Kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty K
  have hKmax_nn : 0 ≤ Kmax :=
    (hK ⟨0, NeZero.pos m⟩).trans (Finset.le_sup' K (Finset.mem_univ _))
  have hKmax_pos : 0 < Kmax + 1 := by linarith
  refine ⟨(⋂ i : Fin m, U i) ∩ Metric.ball xTilde (δ / (Kmax + 1)),
    Filter.inter_mem (Filter.iInter_mem.2 fun i ↦ hU i)
      (Metric.ball_mem_nhds xTilde (div_pos hδ hKmax_pos)),
    fun x hx i ↦ ?_⟩
  have hxi : x ∈ U i ∩ Ω := ⟨Set.mem_iInter.1 hx.1.1 i, hx.2⟩
  have hxTi : xTilde ∈ U i ∩ Ω := ⟨mem_of_mem_nhds (hU i), hxTilde⟩
  have hdist : ‖x - xTilde‖ < δ / (Kmax + 1) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx.1.2
  calc |f x i - f xTilde i| ≤ K i * ‖x - xTilde‖ := hlip_i i x hxi xTilde hxTi
    _ ≤ Kmax * ‖x - xTilde‖ := mul_le_mul_of_nonneg_right
        (Finset.le_sup' K (Finset.mem_univ i)) (norm_nonneg _)
    _ ≤ (Kmax + 1) * ‖x - xTilde‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (Kmax + 1) * (δ / (Kmax + 1)) := mul_lt_mul_of_pos_left hdist hKmax_pos
    _ = δ := mul_div_cancel₀ δ hKmax_pos.ne'

/-- Whenever $f(\tilde{x})$ is not weakly dominated by any $r \in Y$ (i.e. $\forall r \in Y,\,
\exists i,\, f_i(\tilde{x}) < r_i$), $\psi^{\mathrm{Do}}_Y$ agrees locally on $\Omega$ with
$-\psi^{\mathrm{Do},1}_Y$ and is locally Lipschitz near $\tilde{x}$ on $\Omega$. -/
theorem isLipschitzNearOn_domMovePsi_of_forall_exists_lt [NeZero m]
    {xTilde : EuclideanSpace ℝ (Fin n)} (hY : IsReferenceSet Y) (hxTilde : xTilde ∈ Ω)
    (hLip : IsVecLipschitzNearOn Ω f xTilde) (hout : ∀ r ∈ Y, ∃ i, f xTilde i < r i) :
    IsLipschitzNearOn Ω (domMovePsi Y f) xTilde := by
  classical
  have hex_i : ∀ r : Fin m → ℝ, ∃ i : Fin m, r ∈ Y → f xTilde i < r i := fun r ↦ by
    by_cases hr : r ∈ Y
    · obtain ⟨i, hi⟩ := hout r hr; exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨⟨0, NeZero.pos m⟩, fun hmem ↦ False.elim (hr hmem)⟩
  choose idx hidx using hex_i
  let δ : ℝ := (Y.inf' hY.nonempty fun r ↦ r (idx r) - f xTilde (idx r)) / 2
  have hδ_pos : 0 < δ := half_pos <|
    (Finset.lt_inf'_iff hY.nonempty).2 fun r hr ↦ sub_pos.2 (hidx r hr)
  obtain ⟨V, hV, habs_all⟩ := exists_nhds_abs_sub_lt_of_isVecLipschitzNearOn hxTilde hLip hδ_pos
  refine (isLipschitzNearOn_domMovePsi1 (Y := Y) hLip).neg.congr_nhds hV fun x hx ↦ ?_
  have hndom : ¬ ∃ r ∈ Y, ObjDominates r (f x) := by
    rintro ⟨r, hr, hdom⟩
    let i₀ := idx r
    have habs := habs_all x hx i₀
    have h2δ : 2 * δ ≤ r i₀ - f xTilde i₀ := by
      dsimp [δ, i₀]
      have hle := Finset.inf'_le (fun r' ↦ r' (idx r') - f xTilde (idx r')) hr
      linarith
    have hri_le : r i₀ ≤ f x i₀ := (objDominates_iff.1 hdom).1 i₀
    linarith [(abs_lt.1 habs).2, hδ_pos]
  rw [domMovePsi_apply, domMovePhi_of_not_dominated hndom, domMovePsi1_apply]

/-- Whenever $f(\tilde{x})$ lies strictly inside the dominated region of some $r \in Y$ (i.e.
$\exists r \in Y,\, \forall i,\, r_i < f_i(\tilde{x})$), $\psi^{\mathrm{Do}}_Y$ agrees locally on
$\Omega$ with $\psi^{\mathrm{Do},2}_Y$ and is locally Lipschitz near $\tilde{x}$ on $\Omega$. -/
theorem isLipschitzNearOn_domMovePsi_of_exists_forall_lt [NeZero m]
    {xTilde : EuclideanSpace ℝ (Fin n)} (hxTilde : xTilde ∈ Ω)
    (hLip : IsVecLipschitzNearOn Ω f xTilde) (hin : ∃ r ∈ Y, ∀ i, r i < f xTilde i) :
    IsLipschitzNearOn Ω (domMovePsi Y f) xTilde := by
  obtain ⟨r₀, hr₀, hlt⟩ := hin
  let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun i ↦ f xTilde i - r₀ i) / 2
  have hδ_pos : 0 < δ := half_pos <|
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ sub_pos.2 (hlt i)
  obtain ⟨V, hV, habs_all⟩ := exists_nhds_abs_sub_lt_of_isVecLipschitzNearOn hxTilde hLip hδ_pos
  refine (isLipschitzNearOn_domMovePsi2 (Y := Y) hLip).congr_nhds hV fun x hx ↦ ?_
  have hdom_x : ∃ r ∈ Y, ObjDominates r (f x) := by
    refine ⟨r₀, hr₀, ObjStrictlyDominates.objDominates fun i ↦ ?_⟩
    have habs := habs_all x hx i
    have h2δ : 2 * δ ≤ f xTilde i - r₀ i := by
      dsimp [δ]
      have hle := Finset.inf'_le (fun j ↦ f xTilde j - r₀ j) (Finset.mem_univ i)
      linarith
    linarith [(abs_lt.1 habs).1, hδ_pos]
  rw [domMovePsi_apply, domMovePhi_of_dominated hdom_x, domMovePsi2_apply]

/-- Unconditional strict descent preservation (the second condition of
`IsSingleObjectiveFormulation`) for the dominance-move formulation $\psi^{\mathrm{Do}}_Y$ when
$m \ge 1$ (`[NeZero m]`) and $Y$ is any reference set. -/
theorem clarkeJahnDirDeriv_domMovePsi_neg [NeZero m]
    {xTilde d : EuclideanSpace ℝ (Fin n)} (hY : IsReferenceSet Y) (hxTilde : xTilde ∈ Ω)
    (hLip : IsVecLipschitzNearOn Ω f xTilde) (hDom : ∃ r ∈ Y, ∀ i, f xTilde i < r i)
    (hd : d ∈ clarkeTangentCone Ω xTilde)
    (hDesc : ∀ i, clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d < 0) :
    clarkeJahnDirDeriv Ω (domMovePsi Y f) xTilde d < 0 := by
  classical
  obtain ⟨r₀, hr₀, hlt_r₀⟩ := hDom
  have hout : ∀ r ∈ Y, ∃ i, f xTilde i < r i := fun r hr ↦ by
    by_contra hall; push Not at hall
    have hlt_all : ∀ i, r i < r₀ i := fun i ↦ (hall i).trans_lt (hlt_r₀ i)
    exact hY.not_objDominates hr hr₀ (ObjStrictlyDominates.objDominates hlt_all)
  by_cases hH : (hypertangentCone Ω xTilde).Nonempty
  · have hv_cl : d ∈ closure (hypertangentCone Ω xTilde) := by
      rwa [closure_hypertangentCone_eq_clarkeTangentCone hH]
    have hψ_lip : IsLipschitzNearOn Ω (domMovePsi Y f) xTilde :=
      isLipschitzNearOn_domMovePsi_of_forall_exists_lt hY hxTilde hLip hout
    have hex_i : ∀ r : Fin m → ℝ, ∃ i : Fin m, r ∈ Y → f xTilde i < r i := fun r ↦ by
      by_cases hr : r ∈ Y
      · obtain ⟨i, hi⟩ := hout r hr; exact ⟨i, fun _ ↦ hi⟩
      · exact ⟨⟨0, NeZero.pos m⟩, fun hmem ↦ False.elim (hr hmem)⟩
    choose idx hidx using hex_i
    let δ : ℝ := (Y.inf' hY.nonempty fun r ↦ r (idx r) - f xTilde (idx r)) / 2
    have hδ_pos : 0 < δ := half_pos <|
      (Finset.lt_inf'_iff hY.nonempty).2 fun r hr ↦ sub_pos.2 (hidx r hr)
    obtain ⟨U₀, hU₀, habs_all⟩ :=
      exists_nhds_abs_sub_lt_of_isVecLipschitzNearOn hxTilde hLip hδ_pos
    have hgap : ∀ z ∈ U₀ ∩ Ω, ∀ r ∈ Y, δ < r (idx r) - f z (idx r) := fun z hz r hr ↦ by
      let i₀ := idx r
      have habs := habs_all z hz i₀
      have h2δ : 2 * δ ≤ r i₀ - f xTilde i₀ := by
        dsimp [δ, i₀]
        have hle := Finset.inf'_le (fun r' ↦ r' (idx r') - f xTilde (idx r')) hr
        linarith
      linarith [(abs_lt.1 habs).2]
    have hψ_loc : ∀ z ∈ U₀ ∩ Ω, domMovePsi Y f z = -domMovePhi1 Y (f z) := fun z hz ↦ by
      rw [domMovePsi_apply, domMovePhi_of_not_dominated]
      rintro ⟨r, hr, hdom⟩
      have hri_le : r (idx r) ≤ f z (idx r) := (objDominates_iff.1 hdom).1 (idx r)
      linarith [hgap z hz r hr, hδ_pos]
    let c : ℝ := -(Finset.univ.sup' Finset.univ_nonempty
      fun i ↦ clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d) / 2
    have hsup_neg : Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d) < 0 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ ↦ hDesc i
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have : (𝓝[hypertangentCone Ω xTilde] d).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv_cl
    have hev_v : ∀ᶠ v in 𝓝[hypertangentCone Ω xTilde] d,
        (clarkeJahnQuotient Ω (domMovePsi Y f) xTilde v).toReal ≤ -c := by
      have htend_all : ∀ i : Fin m, ∀ᶠ v in 𝓝[hypertangentCone Ω xTilde] d,
          (clarkeJahnQuotient Ω (fun x ↦ f x i) xTilde v).toReal < -c := fun i ↦ by
        have hlt_c : clarkeJahnDirDeriv Ω (fun x ↦ f x i) xTilde d < -c := by
          dsimp [c]
          have hle := Finset.le_sup'
            (fun j ↦ clarkeJahnDirDeriv Ω (fun x ↦ f x j) xTilde d) (Finset.mem_univ i)
          linarith
        exact (exists_tendsto_clarkeJahnQuotient_of_mem_closure
          (isVecLipschitzNearOn_iff.1 hLip i) hv_cl).eventually (gt_mem_nhds hlt_c)
      filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.2 htend_all] with v hv hv_lt
      have hne_p := clarkeJahnFilter_eq_of_mem_hypertangentCone hv ▸
        clarkeJahnFilter_neBot_of_mem_hypertangentCone hv
      have hev_p_i : ∀ i : Fin m,
          ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝[Ω] xTilde ×ˢ 𝓝[>] (0 : ℝ),
            (f (p.1 + p.2 • v) i - f p.1 i) / p.2 < -c := fun i ↦ by
        have hq_lt : clarkeJahnQuotient Ω (fun x ↦ f x i) xTilde v < ((-c : ℝ) : EReal) := by
          rw [← coe_toReal_clarkeJahnQuotient (isVecLipschitzNearOn_iff.1 hLip i) hv,
            EReal.coe_lt_coe_iff]
          exact hv_lt i
        rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hv] at hq_lt
        exact (eventually_lt_of_limsup_lt hq_lt).mono fun _ hp ↦ EReal.coe_lt_coe_iff.1 hp
      have hq_le : clarkeJahnQuotient Ω (domMovePsi Y f) xTilde v ≤ ((-c : ℝ) : EReal) := by
        rw [clarkeJahnQuotient_def, clarkeJahnFilter_eq_of_mem_hypertangentCone hv]
        refine @ereal_limsup_le_of_eventually_le _ _ hne_p _ _ ?_
        filter_upwards [eventually_clarkeJahn_mem_inter hU₀ hv,
          Filter.eventually_all.2 hev_p_i] with p ⟨hp₁, hp₂, ht0⟩ hp_dec
        rw [EReal.coe_le_coe_iff, hψ_loc p.1 hp₁, hψ_loc (p.1 + p.2 • v) hp₂,
          domMovePhi1_of_nonempty hY.nonempty, domMovePhi1_of_nonempty hY.nonempty,
          div_le_iff₀ ht0]
        have hinf_step : Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin m, max 0 (r i - f p.1 i)) +
            c * p.2 ≤ Y.inf' hY.nonempty
              (fun r ↦ ∑ i : Fin m, max 0 (r i - f (p.1 + p.2 • v) i)) := by
          rw [Finset.le_inf'_iff]
          intro r hr
          let i₀ := idx r
          have hdec_all : ∀ i : Fin m, c * p.2 < f p.1 i - f (p.1 + p.2 • v) i := fun i ↦ by
            have := (div_lt_iff₀ ht0).1 (hp_dec i); linarith
          have hterm_le : ∀ i : Fin m,
              max 0 (r i - f p.1 i) + (if i = i₀ then c * p.2 else 0) ≤
                max 0 (r i - f (p.1 + p.2 • v) i) := fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simp only [ite_true]
              have hg₁ := hgap p.1 hp₁ r hr
              have hg₂ := hgap (p.1 + p.2 • v) hp₂ r hr
              rw [max_eq_right (by linarith : 0 ≤ r i₀ - f p.1 i₀),
                max_eq_right (by linarith : 0 ≤ r i₀ - f (p.1 + p.2 • v) i₀)]
              linarith [hdec_all i₀]
            · simp only [hi, ite_false, add_zero]
              refine max_le_max le_rfl ?_
              linarith [hdec_all i, mul_pos hc_pos ht0]
          have hsum_le : (∑ i : Fin m, max 0 (r i - f p.1 i)) + c * p.2 ≤
              ∑ i : Fin m, max 0 (r i - f (p.1 + p.2 • v) i) := by
            calc (∑ i : Fin m, max 0 (r i - f p.1 i)) + c * p.2
                = ∑ i : Fin m, (max 0 (r i - f p.1 i) + if i = i₀ then c * p.2 else 0) := by
                  rw [Finset.sum_add_distrib]; simp
              _ ≤ ∑ i : Fin m, max 0 (r i - f (p.1 + p.2 • v) i) :=
                  Finset.sum_le_sum fun i _ ↦ hterm_le i
          have hle_inf := Finset.inf'_le
            (fun r' ↦ ∑ i : Fin m, max 0 (r' i - f p.1 i)) hr
          linarith
        linarith
      exact EReal.coe_le_coe_iff.1 ((coe_toReal_clarkeJahnQuotient hψ_lip hv).symm ▸ hq_le)
    have hlim_le : clarkeJahnDirDeriv Ω (domMovePsi Y f) xTilde d ≤ -c :=
      le_of_tendsto (exists_tendsto_clarkeJahnQuotient_of_mem_closure hψ_lip hv_cl) hev_v
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hH
    rw [clarkeJahnDirDeriv_eq_of_hypertangent_empty _ (fun x ↦ f x ⟨0, NeZero.pos m⟩) hH]
    exact hDesc ⟨0, NeZero.pos m⟩

/-- Repaired single-objective formulation theorem for the dominance-move scalarization
$\varphi^{\mathrm{Do}}_Y$: whenever $m \ge 1$ (`[NeZero m]`), $Y$ is a reference set, and every
feasible objective value $f(\tilde{x})$ ($\tilde{x} \in \Omega$) avoids the non-strict dominance
boundary (either $\forall r \in Y,\, \exists i,\, f_i(\tilde{x}) < r_i$ or
$\exists r \in Y,\, \forall i,\, r_i < f_i(\tilde{x})$), `IsSingleObjectiveFormulation Ω f Y
(domMovePhi Y)` holds. -/
theorem isSingleObjectiveFormulation_domMovePhi_of_avoid_boundary [NeZero m]
    (hY : IsReferenceSet Y)
    (havoid : ∀ xTilde ∈ Ω, (∀ r ∈ Y, ∃ i, f xTilde i < r i) ∨
      (∃ r ∈ Y, ∀ i, r i < f xTilde i)) :
    IsSingleObjectiveFormulation Ω f Y (domMovePhi Y) :=
  ⟨hY, fun xTilde hxTilde hLip ↦ (havoid xTilde hxTilde).elim
    (isLipschitzNearOn_domMovePsi_of_forall_exists_lt hY hxTilde hLip)
    (isLipschitzNearOn_domMovePsi_of_exists_forall_lt hxTilde hLip),
   fun _ hxTilde hLip hDom _ hd hDesc ↦
     clarkeJahnDirDeriv_domMovePsi_neg hY hxTilde hLip hDom hd hDesc⟩

end DominanceMoveProperties

/-! ### Dominance Monotonicity, Equality Witnesses, and Unique-Minimizer Pareto Optimality -/

section DominanceAndOptimality

variable {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {Y : Finset (Fin m → ℝ)}

/-- Componentwise monotonicity of `domMovePhi` on $\mathbb{R}^m$. -/
theorem domMovePhi_mono {y₁ y₂ : Fin m → ℝ} (hle : ∀ i, y₁ i ≤ y₂ i) :
    domMovePhi Y y₁ ≤ domMovePhi Y y₂ := by
  by_cases hdom₁ : ∃ r ∈ Y, ObjDominates r y₁
  · have hdom₂ : ∃ r ∈ Y, ObjDominates r y₂ := by
      obtain ⟨r, hr, hdom⟩ := hdom₁
      refine ⟨r, hr, objDominates_iff.2 ⟨fun i ↦ (objDominates_iff.1 hdom).1 i |>.trans (hle i),
        ?_⟩⟩
      obtain ⟨i₀, hi₀⟩ := (objDominates_iff.1 hdom).2
      exact ⟨i₀, hi₀.trans_le (hle i₀)⟩
    rw [domMovePhi_of_dominated hdom₁, domMovePhi_of_dominated hdom₂]
    obtain ⟨r₀, hr₀, -⟩ := hdom₁
    have hY : Y.Nonempty := ⟨r₀, hr₀⟩
    rw [domMovePhi2_of_nonempty hY, domMovePhi2_of_nonempty hY, Finset.le_inf'_iff]
    intro r hr
    calc Y.inf' hY (fun r' ↦ ∑ i : Fin m, max 0 (y₁ i - r' i))
        ≤ ∑ i : Fin m, max 0 (y₁ i - r i) := Finset.inf'_le _ hr
      _ ≤ ∑ i : Fin m, max 0 (y₂ i - r i) :=
          Finset.sum_le_sum fun i _ ↦ max_le_max le_rfl (sub_le_sub_right (hle i) (r i))
  · by_cases hdom₂ : ∃ r ∈ Y, ObjDominates r y₂
    · rw [domMovePhi_of_not_dominated hdom₁, domMovePhi_of_dominated hdom₂]
      linarith [domMovePhi1_nonneg Y y₁, domMovePhi2_nonneg Y y₂]
    · rw [domMovePhi_of_not_dominated hdom₁, domMovePhi_of_not_dominated hdom₂, neg_le_neg_iff]
      by_cases hY : Y.Nonempty
      · rw [domMovePhi1_of_nonempty hY, domMovePhi1_of_nonempty hY, Finset.le_inf'_iff]
        intro r hr
        calc Y.inf' hY (fun r' ↦ ∑ i : Fin m, max 0 (r' i - y₂ i))
            ≤ ∑ i : Fin m, max 0 (r i - y₂ i) := Finset.inf'_le _ hr
          _ ≤ ∑ i : Fin m, max 0 (r i - y₁ i) :=
              Finset.sum_le_sum fun i _ ↦ max_le_max le_rfl (sub_le_sub_left (hle i) (r i))
      · simp [domMovePhi1_def, hY]

/-- Non-strict Pareto dominance monotonicity: $x_1 \prec x_2 \implies
\psi^{\mathrm{Do}}_Y(x_1) \le \psi^{\mathrm{Do}}_Y(x_2)$. -/
theorem domMovePsi_le_of_dominates {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hdom : Dominates Ω f x₁ x₂) :
    domMovePsi Y f x₁ ≤ domMovePsi Y f x₂ :=
  domMovePhi_mono (objDominates_iff.1 (dominates_iff.1 hdom).2.2).1

/-- Strict objective dominance monotonicity on $\mathbb{R}^m$ when $m \ge 1$ (`[NeZero m]`): if
$Y$ is a reference set and $y_1 < y_2$ componentwise, then
$\varphi^{\mathrm{Do}}_Y(y_1) < \varphi^{\mathrm{Do}}_Y(y_2)$. -/
theorem domMovePhi_lt_of_objStrictlyDominates [NeZero m] (hY : IsReferenceSet Y)
    {y₁ y₂ : Fin m → ℝ} (hlt : ObjStrictlyDominates y₁ y₂) :
    domMovePhi Y y₁ < domMovePhi Y y₂ := by
  have hlt_all : ∀ i, y₁ i < y₂ i := objStrictlyDominates_iff.1 hlt
  by_cases hdom₁ : ∃ r ∈ Y, ObjDominates r y₁
  · have hdom₂ : ∃ r ∈ Y, ObjDominates r y₂ := by
      obtain ⟨r, hr, hdr⟩ := hdom₁
      exact ⟨r, hr, hdr.trans hlt.objDominates⟩
    rw [domMovePhi_of_dominated hdom₁, domMovePhi_of_dominated hdom₂,
      domMovePhi2_of_nonempty hY.nonempty, domMovePhi2_of_nonempty hY.nonempty]
    obtain ⟨r₀, hr₀, hdr₀⟩ := hdom₁
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := Finset.exists_mem_eq_inf' hY.nonempty
      (fun r ↦ ∑ i : Fin m, max 0 (y₂ i - r i))
    rw [hr₂_eq]
    have hex_i : ∃ i₀ : Fin m, r₂ i₀ < y₁ i₀ := by
      by_contra hall; push Not at hall
      have hdr₀₂ : ObjDominates r₀ r₂ := by
        obtain ⟨hle₀, j, hj⟩ := objDominates_iff.1 hdr₀
        exact objDominates_iff.2 ⟨fun i ↦ (hle₀ i).trans (hall i), j, hj.trans_le (hall j)⟩
      exact hY.not_objDominates hr₀ hr₂ hdr₀₂
    obtain ⟨i₀, hi₀⟩ := hex_i
    calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin m, max 0 (y₁ i - r i))
        ≤ ∑ i : Fin m, max 0 (y₁ i - r₂ i) := Finset.inf'_le _ hr₂
      _ < ∑ i : Fin m, max 0 (y₂ i - r₂ i) := by
          refine Finset.sum_lt_sum
            (fun i _ ↦ max_le_max le_rfl (sub_le_sub_right (hlt_all i).le (r₂ i)))
            ⟨i₀, Finset.mem_univ i₀, ?_⟩
          rw [max_eq_right (sub_nonneg.2 hi₀.le),
            max_eq_right (sub_nonneg.2 (hi₀.trans (hlt_all i₀)).le)]
          linarith [hlt_all i₀]
  · by_cases hdom₂ : ∃ r ∈ Y, ObjDominates r y₂
    · rw [domMovePhi_of_not_dominated hdom₁, domMovePhi_of_dominated hdom₂]
      have hle0 : -domMovePhi1 Y y₁ ≤ 0 := neg_nonpos.2 (domMovePhi1_nonneg Y y₁)
      have hpos₂ : 0 < domMovePhi2 Y y₂ := by
        rw [domMovePhi2_of_nonempty hY.nonempty, Finset.lt_inf'_iff]
        obtain ⟨r₀, hr₀, hdr₀⟩ := hdom₂
        intro r hr
        have hex_i : ∃ i₀ : Fin m, r i₀ < y₂ i₀ := by
          by_contra hall; push Not at hall
          obtain ⟨hle₀, j, hj⟩ := objDominates_iff.1 hdr₀
          exact hY.not_objDominates hr₀ hr
            (objDominates_iff.2 ⟨fun i ↦ (hle₀ i).trans (hall i), j, hj.trans_le (hall j)⟩)
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hpos_i₀ : 0 < max 0 (y₂ i₀ - r i₀) :=
          lt_max_of_lt_right (sub_pos.2 hi₀)
        exact hpos_i₀.trans_le (Finset.single_le_sum
          (fun i _ ↦ le_max_left 0 (y₂ i - r i)) (Finset.mem_univ i₀))
      linarith
    · rw [domMovePhi_of_not_dominated hdom₁, domMovePhi_of_not_dominated hdom₂,
        domMovePhi1_of_nonempty hY.nonempty, domMovePhi1_of_nonempty hY.nonempty, neg_lt_neg_iff]
      obtain ⟨r₁, hr₁, hr₁_eq⟩ := Finset.exists_mem_eq_inf' hY.nonempty
        (fun r ↦ ∑ i : Fin m, max 0 (r i - y₁ i))
      rw [hr₁_eq]
      have hnot_dom_r₁ : ¬ ObjDominates r₁ y₂ := fun hd ↦ hdom₂ ⟨r₁, hr₁, hd⟩
      have hex_i : ∃ i₀ : Fin m, y₁ i₀ < r₁ i₀ ∧ max 0 (r₁ i₀ - y₂ i₀) < max 0 (r₁ i₀ - y₁ i₀) := by
        by_cases hall_le : ∀ i, r₁ i ≤ y₂ i
        · have heq : r₁ = y₂ := by
            ext i; refine le_antisymm (hall_le i) ?_
            by_contra hgt; push Not at hgt
            exact hnot_dom_r₁ (objDominates_iff.2 ⟨hall_le, i, hgt⟩)
          let i₀ : Fin m := ⟨0, NeZero.pos m⟩
          refine ⟨i₀, heq ▸ hlt_all i₀, ?_⟩
          subst heq
          rw [sub_self, max_self, max_eq_right (sub_nonneg.2 (hlt_all i₀).le)]
          exact sub_pos.2 (hlt_all i₀)
        · push Not at hall_le
          obtain ⟨i₀, hi₀⟩ := hall_le
          refine ⟨i₀, (hlt_all i₀).trans hi₀, ?_⟩
          rw [max_eq_right (sub_nonneg.2 hi₀.le),
            max_eq_right (sub_nonneg.2 ((hlt_all i₀).trans hi₀).le)]
          linarith [hlt_all i₀]
      obtain ⟨i₀, -, hi₀_lt⟩ := hex_i
      calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin m, max 0 (r i - y₂ i))
          ≤ ∑ i : Fin m, max 0 (r₁ i - y₂ i) := Finset.inf'_le _ hr₁
        _ < ∑ i : Fin m, max 0 (r₁ i - y₁ i) :=
            Finset.sum_lt_sum
              (fun i _ ↦ max_le_max le_rfl (sub_le_sub_left (hlt_all i).le (r₁ i)))
              ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩

/-- Strict Pareto dominance monotonicity on $\Omega$ when $m \ge 1$ (`[NeZero m]`): if $Y$ is a
reference set and $x_1 \prec\prec x_2$, then
$\psi^{\mathrm{Do}}_Y(x_1) < \psi^{\mathrm{Do}}_Y(x_2)$. -/
theorem domMovePsi_lt_of_strictlyDominates [NeZero m] (hY : IsReferenceSet Y)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hdom : StrictlyDominates Ω f x₁ x₂) :
    domMovePsi Y f x₁ < domMovePsi Y f x₂ :=
  domMovePhi_lt_of_objStrictlyDominates hY (strictlyDominates_iff.1 hdom).2.2

/-- Combined dominance monotonicity properties of $\psi^{\mathrm{Do}}_Y$ for a reference set $Y$
when $m \ge 1$ (`[NeZero m]`): strict Pareto dominance implies strict inequality and Pareto
dominance implies weak inequality. -/
theorem domMovePsi_dominance_props [NeZero m] (hY : IsReferenceSet Y)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    (StrictlyDominates Ω f x₁ x₂ → domMovePsi Y f x₁ < domMovePsi Y f x₂) ∧
      (Dominates Ω f x₁ x₂ → domMovePsi Y f x₁ ≤ domMovePsi Y f x₂) :=
  ⟨domMovePsi_lt_of_strictlyDominates hY, domMovePsi_le_of_dominates⟩

/-- Sharpness of `[NeZero m]` in `domMovePsi_lt_of_strictlyDominates` at $m = 0$. -/
theorem exists_strictlyDominates_domMovePsi_eq_zero (n : ℕ) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → Fin 0 → ℝ)
      (Y : Finset (Fin 0 → ℝ)) (x : EuclideanSpace ℝ (Fin n)),
      IsReferenceSet Y ∧ StrictlyDominates Ω f x x ∧ domMovePsi Y f x = domMovePsi Y f x :=
  ⟨Set.univ, fun _ ↦ Fin.elim0, {Fin.elim0}, 0, isReferenceSet_singleton Fin.elim0,
    strictlyDominates_iff.2 ⟨mem_univ 0, mem_univ 0, objStrictlyDominates_iff.2 fun i ↦ i.elim0⟩,
    rfl⟩

/-- Equality witness for `domMovePsi_le_of_dominates` when $f(x_1), f(x_2)$ and $r \in Y$ are
pairwise incomparable: $Y = \{(1, 3)\}$, $f(x_1) = (2, 1)$, $f(x_2) = (7/2, 1)$, with
$x_1 \prec x_2$ and $\psi^{\mathrm{Do}}_Y(x_1) = \psi^{\mathrm{Do}}_Y(x_2) = -2$. -/
theorem domMovePsi_eq_of_dominates_incomparable :
    let f₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![x 0, x 1];
    let Y : Finset (Fin 2 → ℝ) := {![1, 3]};
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 1];
    let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![7 / 2, 1];
    IsReferenceSet Y ∧ Dominates Set.univ f₂ x₁ x₂ ∧
      ObjIncomparable (f₂ x₁) ![1, 3] ∧ ObjIncomparable (f₂ x₂) ![1, 3] ∧
      domMovePsi Y f₂ x₁ = -2 ∧ domMovePsi Y f₂ x₂ = -2 := by
  intro f₂ Y x₁ x₂
  have hnd₁ : ¬ ObjDominates ![1, 3] (f₂ x₁) := fun h ↦ by
    have := (objDominates_iff.1 h).1 1; norm_num [f₂, x₁] at this
  have hnd₁' : ¬ ObjDominates (f₂ x₁) ![1, 3] := fun h ↦ by
    have := (objDominates_iff.1 h).1 0; norm_num [f₂, x₁] at this
  have hnd₂ : ¬ ObjDominates ![1, 3] (f₂ x₂) := fun h ↦ by
    have := (objDominates_iff.1 h).1 1; norm_num [f₂, x₂] at this
  have hnd₂' : ¬ ObjDominates (f₂ x₂) ![1, 3] := fun h ↦ by
    have := (objDominates_iff.1 h).1 0; norm_num [f₂, x₂] at this
  refine ⟨isReferenceSet_singleton ![1, 3],
    dominates_iff.2 ⟨mem_univ _, mem_univ _, objDominates_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₁, x₂], 0, by norm_num [f₂, x₁, x₂]⟩⟩,
    objIncomparable_iff.2 ⟨hnd₁', hnd₁⟩, objIncomparable_iff.2 ⟨hnd₂', hnd₂⟩, ?_, ?_⟩
  · rw [domMovePsi_apply, domMovePhi_of_not_dominated (by simpa [Y] using hnd₁)]
    simp [Y, Fin.sum_univ_two, f₂, x₁]; norm_num
  · rw [domMovePsi_apply, domMovePhi_of_not_dominated (by simpa [Y] using hnd₂)]
    simp [Y, Fin.sum_univ_two, f₂, x₂]; norm_num

/-- Equality witness for `domMovePsi_le_of_dominates` when both $f(x_1)$ and $f(x_2)$ are
dominated by an element of $Y$: $Y = \{(1, 7/2), (2, 1)\}$, $f(x_1) = (5/2, 14/5)$,
$f(x_2) = (5/2, 33/10)$, with $x_1 \prec x_2$ and
$\psi^{\mathrm{Do}}_Y(x_1) = \psi^{\mathrm{Do}}_Y(x_2) = 3 / 2$. -/
theorem domMovePsi_eq_of_dominates_dominated :
    let f₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![x 0, x 1];
    let Y : Finset (Fin 2 → ℝ) := {![1, 7 / 2], ![2, 1]};
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![5 / 2, 14 / 5];
    let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![5 / 2, 33 / 10];
    IsReferenceSet Y ∧ Dominates Set.univ f₂ x₁ x₂ ∧
      (∃ r ∈ Y, ObjDominates r (f₂ x₁)) ∧ (∃ r ∈ Y, ObjDominates r (f₂ x₂)) ∧
      domMovePsi Y f₂ x₁ = 3 / 2 ∧ domMovePsi Y f₂ x₂ = 3 / 2 := by
  intro f₂ Y x₁ x₂
  have hY : IsReferenceSet Y := by
    refine ⟨⟨![1, 7 / 2], by simp [Y]⟩, fun r₁ hr₁ r₂ hr₂ hdom ↦ ?_⟩
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact ObjDominates.irrefl _ hdom
    · have := (objDominates_iff.1 hdom).1 1; norm_num at this
    · have := (objDominates_iff.1 hdom).1 0; norm_num at this
    · exact ObjDominates.irrefl _ hdom
  have hd₁ : ∃ r ∈ Y, ObjDominates r (f₂ x₁) :=
    ⟨![2, 1], by simp [Y], objDominates_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₁], 0, by norm_num [f₂, x₁]⟩⟩
  have hd₂ : ∃ r ∈ Y, ObjDominates r (f₂ x₂) :=
    ⟨![2, 1], by simp [Y], objDominates_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₂], 0, by norm_num [f₂, x₂]⟩⟩
  refine ⟨hY, dominates_iff.2 ⟨mem_univ _, mem_univ _, objDominates_iff.2
    ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₁, x₂], 1, by norm_num [f₂, x₁, x₂]⟩⟩,
    hd₁, hd₂, ?_, ?_⟩
  · rw [domMovePsi_apply, domMovePhi_of_dominated hd₁, domMovePhi2_of_nonempty hY.nonempty]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r hr ↦ ?_)
    · calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (f₂ x₁ i - r i))
          ≤ ∑ i : Fin 2, max 0 (f₂ x₁ i - (![1, 7 / 2] : Fin 2 → ℝ) i) :=
            Finset.inf'_le _ (by simp [Y] : (![1, 7 / 2] : Fin 2 → ℝ) ∈ Y)
        _ = 3 / 2 := by norm_num [Fin.sum_univ_two, f₂, x₁]
    · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_two, f₂, x₁]
  · rw [domMovePsi_apply, domMovePhi_of_dominated hd₂, domMovePhi2_of_nonempty hY.nonempty]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r hr ↦ ?_)
    · calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (f₂ x₂ i - r i))
          ≤ ∑ i : Fin 2, max 0 (f₂ x₂ i - (![1, 7 / 2] : Fin 2 → ℝ) i) :=
            Finset.inf'_le _ (by simp [Y] : (![1, 7 / 2] : Fin 2 → ℝ) ∈ Y)
        _ = 3 / 2 := by norm_num [Fin.sum_univ_two, f₂, x₂]
    · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_two, f₂, x₂]

/-- Equality witness for `domMovePsi_le_of_dominates` when both $f(x_1)$ and $f(x_2)$ dominate an
element of $Y$: $Y = \{(2, 7/2), (7/2, 7/10)\}$, $f(x_1) = (1, 1)$, $f(x_2) = (1, 3/2)$, with
$x_1 \prec x_2$ and $\psi^{\mathrm{Do}}_Y(x_1) = \psi^{\mathrm{Do}}_Y(x_2) = -5 / 2$. -/
theorem domMovePsi_eq_of_dominates_dominating :
    let f₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![x 0, x 1];
    let Y : Finset (Fin 2 → ℝ) := {![2, 7 / 2], ![7 / 2, 7 / 10]};
    let x₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1];
    let x₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 3 / 2];
    IsReferenceSet Y ∧ Dominates Set.univ f₂ x₁ x₂ ∧
      (∃ r ∈ Y, ObjDominates (f₂ x₁) r) ∧ (∃ r ∈ Y, ObjDominates (f₂ x₂) r) ∧
      domMovePsi Y f₂ x₁ = -5 / 2 ∧ domMovePsi Y f₂ x₂ = -5 / 2 := by
  intro f₂ Y x₁ x₂
  have hY : IsReferenceSet Y := by
    refine ⟨⟨![2, 7 / 2], by simp [Y]⟩, fun r₁ hr₁ r₂ hr₂ hdom ↦ ?_⟩
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact ObjDominates.irrefl _ hdom
    · have := (objDominates_iff.1 hdom).1 1; norm_num at this
    · have := (objDominates_iff.1 hdom).1 0; norm_num at this
    · exact ObjDominates.irrefl _ hdom
  have hdom_x₁ : ∃ r ∈ Y, ObjDominates (f₂ x₁) r :=
    ⟨![2, 7 / 2], by simp [Y], objDominates_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₁], 0, by norm_num [f₂, x₁]⟩⟩
  have hdom_x₂ : ∃ r ∈ Y, ObjDominates (f₂ x₂) r :=
    ⟨![2, 7 / 2], by simp [Y], objDominates_iff.2
      ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₂], 0, by norm_num [f₂, x₂]⟩⟩
  have hnd₁ : ¬ ∃ r ∈ Y, ObjDominates r (f₂ x₁) := by
    rintro ⟨r, hr, hd⟩
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> { have := (objDominates_iff.1 hd).1 0; norm_num [f₂, x₁] at this }
  have hnd₂ : ¬ ∃ r ∈ Y, ObjDominates r (f₂ x₂) := by
    rintro ⟨r, hr, hd⟩
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> { have := (objDominates_iff.1 hd).1 0; norm_num [f₂, x₂] at this }
  refine ⟨hY, dominates_iff.2 ⟨mem_univ _, mem_univ _, objDominates_iff.2
    ⟨fun i ↦ by fin_cases i <;> norm_num [f₂, x₁, x₂], 1, by norm_num [f₂, x₁, x₂]⟩⟩,
    hdom_x₁, hdom_x₂, ?_, ?_⟩
  · rw [domMovePsi_apply, domMovePhi_of_not_dominated hnd₁, domMovePhi1_of_nonempty hY.nonempty]
    suffices Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ x₁ i)) = 5 / 2 by linarith
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r hr ↦ ?_)
    · calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ x₁ i))
          ≤ ∑ i : Fin 2, max 0 ((![7 / 2, 7 / 10] : Fin 2 → ℝ) i - f₂ x₁ i) :=
            Finset.inf'_le _ (by simp [Y] : (![7 / 2, 7 / 10] : Fin 2 → ℝ) ∈ Y)
        _ = 5 / 2 := by norm_num [Fin.sum_univ_two, f₂, x₁]
    · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_two, f₂, x₁]
  · rw [domMovePsi_apply, domMovePhi_of_not_dominated hnd₂, domMovePhi1_of_nonempty hY.nonempty]
    suffices Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ x₂ i)) = 5 / 2 by linarith
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r hr ↦ ?_)
    · calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ x₂ i))
          ≤ ∑ i : Fin 2, max 0 ((![7 / 2, 7 / 10] : Fin 2 → ℝ) i - f₂ x₂ i) :=
            Finset.inf'_le _ (by simp [Y] : (![7 / 2, 7 / 10] : Fin 2 → ℝ) ∈ Y)
        _ = 5 / 2 := by norm_num [Fin.sum_univ_two, f₂, x₂]
    · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_two, f₂, x₂]

/-- If $\hat{x} \in \Omega$ is the unique global minimizer of $\psi^{\mathrm{Do}}_Y$ on $\Omega$,
then $\hat{x}$ is globally Pareto optimal for $(f, \Omega)$. -/
theorem isParetoOptimal_of_unique_min_domMovePsi {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ Ω)
    (huniq : ∀ x ∈ Ω, x ≠ xHat → domMovePsi Y f xHat < domMovePsi Y f x) :
    IsParetoOptimal Ω f xHat := by
  rw [isParetoOptimal_iff_not_dominates]
  refine ⟨hxHat, fun x hx hdom ↦ ?_⟩
  have hne : x ≠ xHat := fun heq ↦ Dominates.irrefl Ω f xHat (heq ▸ hdom)
  exact not_le_of_gt (huniq x hx hne) (domMovePsi_le_of_dominates hdom)

/-- Equivalent `IsMinOn` formulation of unique dominance-move minimization implying global Pareto
optimality. -/
theorem isParetoOptimal_of_isMinOn_unique_domMovePsi {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ Ω) (hmin : IsMinOn (domMovePsi Y f) Ω xHat)
    (huniq : ∀ x ∈ Ω, domMovePsi Y f x ≤ domMovePsi Y f xHat → x = xHat) :
    IsParetoOptimal Ω f xHat :=
  isParetoOptimal_of_unique_min_domMovePsi hxHat fun x hx hne ↦
    lt_of_le_of_ne (hmin hx) fun heq ↦ hne (huniq x hx heq.symm.le)

/-- Joint intended-domain non-vacuity witness on $\mathbb{R}^2$ with smooth curved constraint set
$\Omega = \{x \in \mathbb{R}^2 : 0 \le x_0,\, 0 \le x_1,\, 1 + (x_0 - x_1)^2 \le x_0 + x_1\}$,
two-vector reference set $Y = \{(1, 3), (3, 1)\}$, $f(x) = (x_0, x_1)$, and $\hat{x} = (1/2, 1/2)$:
`IsReferenceSet Y`, `(hypertangentCone Ω xHat).Nonempty`, `IsSingleObjectiveFormulation Ω f
{![1, 3]} (distFormulationPhi ![1, 3])`, `IsLipschitzNearOn Ω (domMovePsi Y f) xHat`, $\hat{x}$ is
the strict unique global minimizer of `domMovePsi Y f` on $\Omega$, and `IsParetoOptimal Ω f xHat`
holds. -/
theorem biobjectiveCurvedDominanceMove_witness :
    let c : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x ↦
      ![-x 0, -x 1, 1 + (x 0 - x 1) ^ 2 - x 0 - x 1] j;
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := realFeasibleSet Set.univ c;
    let f₂ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x ↦ ![x 0, x 1];
    let Y : Finset (Fin 2 → ℝ) := {![1, 3], ![3, 1]};
    let xHat : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2];
    IsReferenceSet Y ∧ xHat ∈ Ω ∧ (hypertangentCone Ω xHat).Nonempty ∧
      IsSingleObjectiveFormulation Ω f₂ {![1, 3]} (distFormulationPhi ![1, 3]) ∧
      IsLipschitzNearOn Ω (domMovePsi Y f₂) xHat ∧
      (∀ x ∈ Ω, x ≠ xHat → domMovePsi Y f₂ xHat < domMovePsi Y f₂ x) ∧
      IsParetoOptimal Ω f₂ xHat := by
  intro c Ω f₂ Y xHat
  have hmem_Ω : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Ω ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 + (x 0 - x 1) ^ 2 ≤ x 0 + x 1 := fun x ↦ by
    simp only [Ω, mem_realFeasibleSet_iff, mem_univ, true_and, Fin.forall_fin_succ,
      IsEmpty.forall_iff, and_true, c, Matrix.cons_val_succ, Matrix.cons_val_zero]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hY : IsReferenceSet Y := by
    refine ⟨⟨![1, 3], by simp [Y]⟩, fun r₁ hr₁ r₂ hr₂ hdom ↦ ?_⟩
    simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
    rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
    · exact ObjDominates.irrefl _ hdom
    · have := (objDominates_iff.1 hdom).1 1; norm_num at this
    · have := (objDominates_iff.1 hdom).1 0; norm_num at this
    · exact ObjDominates.irrefl _ hdom
  have hx0 : xHat 0 = 1 / 2 := rfl
  have hx1 : xHat 1 = 1 / 2 := rfl
  have hxHat_Ω : xHat ∈ Ω := (hmem_Ω xHat).2 ⟨by norm_num [hx0], by norm_num [hx1],
    by norm_num [hx0, hx1]⟩
  have hH_ne : (hypertangentCone Ω xHat).Nonempty := by
    let d₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    refine ⟨d₀, mem_hypertangentCone_iff.2
      ⟨hxHat_Ω, 1 / 4, by norm_num, fun y hy w hw t ht0 ht_lt ↦ ?_⟩⟩
    obtain ⟨hy0, hy1, hysum⟩ := (hmem_Ω y).1 hy.1
    have hw_norm : ‖w - d₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw0_le : |w 0 - 1| ≤ ‖w - d₀‖ := by
      simpa [Real.norm_eq_abs, d₀] using PiLp.norm_apply_le (w - d₀) 0
    have hw1_le : |w 1 - 1| ≤ ‖w - d₀‖ := by
      simpa [Real.norm_eq_abs, d₀] using PiLp.norm_apply_le (w - d₀) 1
    obtain ⟨hw0_l, hw0_u⟩ := abs_lt.1 (hw0_le.trans_lt hw_norm)
    obtain ⟨hw1_l, hw1_u⟩ := abs_lt.1 (hw1_le.trans_lt hw_norm)
    have hy_norm : ‖y - xHat‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    have hy0_le : |y 0 - 1 / 2| ≤ ‖y - xHat‖ := by
      simpa [Real.norm_eq_abs, hx0] using PiLp.norm_apply_le (y - xHat) 0
    have hy1_le : |y 1 - 1 / 2| ≤ ‖y - xHat‖ := by
      simpa [Real.norm_eq_abs, hx1] using PiLp.norm_apply_le (y - xHat) 1
    obtain ⟨hy0_l, hy0_u⟩ := abs_lt.1 (hy0_le.trans_lt hy_norm)
    obtain ⟨hy1_l, hy1_u⟩ := abs_lt.1 (hy1_le.trans_lt hy_norm)
    rw [hmem_Ω]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hw0_pos : 3 / 4 < w 0 := by linarith
    have hw1_pos : 3 / 4 < w 1 := by linarith
    have hw_diff : |w 0 - w 1| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hy_diff : |y 0 - y 1| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨add_nonneg hy0 (mul_nonneg ht0.le (by linarith)),
      add_nonneg hy1 (mul_nonneg ht0.le (by linarith)), ?_⟩
    have hsq_exp : ((y 0 + t * w 0) - (y 1 + t * w 1)) ^ 2 =
        (y 0 - y 1) ^ 2 + 2 * t * (y 0 - y 1) * (w 0 - w 1) + t ^ 2 * (w 0 - w 1) ^ 2 := by ring
    have habs_prod : |(y 0 - y 1) * (w 0 - w 1)| ≤ 1 / 4 := by
      rw [abs_mul]
      exact (mul_le_mul hy_diff.le hw_diff.le (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hcross : 2 * t * (y 0 - y 1) * (w 0 - w 1) ≤ t / 2 := by
      have h1 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans habs_prod) (mul_nonneg zero_le_two ht0.le)
      linarith
    have hw_sq : (w 0 - w 1) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs, sq]
      exact (mul_le_mul hw_diff.le hw_diff.le (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have htsq : t ^ 2 * (w 0 - w 1) ^ 2 ≤ t / 16 := by
      have h1 : t ^ 2 * (w 0 - w 1) ^ 2 ≤ t ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hw_sq (sq_nonneg t)
      have h2 : t ^ 2 ≤ t * (1 / 4) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left ht_lt.le ht0.le
      linarith
    have htw0 : (3 / 4) * t < t * w 0 := by
      rw [mul_comm (3 / 4) t]; exact mul_lt_mul_of_pos_left hw0_pos ht0
    have htw1 : (3 / 4) * t < t * w 1 := by
      rw [mul_comm (3 / 4) t]; exact mul_lt_mul_of_pos_left hw1_pos ht0
    linarith [hysum, hsq_exp, hcross, htsq, htw0, htw1]
  have hLip : IsVecLipschitzNearOn Ω f₂ xHat :=
    isVecLipschitzNearOn_iff.2 fun i ↦ isLipschitzNearOn_iff.2
      ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
        fin_cases i <;> simpa [f₂, one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) _⟩
  have hLip_dom : IsLipschitzNearOn Ω (domMovePsi Y f₂) xHat :=
    isLipschitzNearOn_domMovePsi_of_forall_exists_lt hY hxHat_Ω hLip fun r hr ↦ by
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> exact ⟨0, by norm_num [f₂, hx0]⟩
  have hval_hat : domMovePsi Y f₂ xHat = -3 := by
    have hnd : ¬ ∃ r ∈ Y, ObjDominates r (f₂ xHat) := by
      rintro ⟨r, hr, hd⟩
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        { have := (objDominates_iff.1 hd).1 0; norm_num [f₂, hx0] at this }
    rw [domMovePsi_apply, domMovePhi_of_not_dominated hnd, domMovePhi1_of_nonempty hY.nonempty]
    suffices Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ xHat i)) = 3 by linarith
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun r hr ↦ ?_)
    · calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ xHat i))
          ≤ ∑ i : Fin 2, max 0 ((![1, 3] : Fin 2 → ℝ) i - f₂ xHat i) :=
            Finset.inf'_le _ (by simp [Y] : (![1, 3] : Fin 2 → ℝ) ∈ Y)
        _ = 3 := by norm_num [Fin.sum_univ_two, f₂, hx0, hx1]
    · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> norm_num [Fin.sum_univ_two, f₂, hx0, hx1]
  have huniq : ∀ x ∈ Ω, x ≠ xHat → domMovePsi Y f₂ xHat < domMovePsi Y f₂ x := by
    intro x hx hne
    rw [hval_hat]
    obtain ⟨hx_0, hx_1, hx_sum⟩ := (hmem_Ω x).1 hx
    have hx1_pos : 0 < x 1 := by
      refine lt_of_le_of_ne hx_1 fun h0 ↦ ?_
      have hx_sum0 := hx_sum
      rw [h0.symm] at hx_sum0
      have hid : (x 0 - 1 / 2) ^ 2 = (x 0 - 0) ^ 2 - x 0 + 1 / 4 := by ring
      linarith [sq_nonneg (x 0 - 1 / 2), hx_sum0, hid]
    have hsum_gt : 1 < x 0 + x 1 := by
      by_cases hdiff : x 0 = x 1
      · by_contra hle; push Not at hle
        apply hne; ext i
        have hsq0 : (x 0 - x 1) ^ 2 = 0 := by rw [hdiff, sub_self, zero_pow two_ne_zero]
        have h0_eq : x 0 = 1 / 2 := by linarith
        fin_cases i
        · exact h0_eq.trans hx0.symm
        · change x 1 = xHat 1; linarith [hx1]
      · have hsq_pos : 0 < (x 0 - x 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hdiff)
        linarith
    by_cases hdom : ∃ r ∈ Y, ObjDominates r (f₂ x)
    · rw [domMovePsi_apply, domMovePhi_of_dominated hdom]
      linarith [domMovePhi2_nonneg Y (f₂ x)]
    · rw [domMovePsi_apply, domMovePhi_of_not_dominated hdom, domMovePhi1_of_nonempty hY.nonempty]
      have hr1_mem : (![1, 3] : Fin 2 → ℝ) ∈ Y := by simp [Y]
      have hle_r1 : Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ x i)) ≤
          max 0 (1 - x 0) + max 0 (3 - x 1) := by
        calc Y.inf' hY.nonempty (fun r ↦ ∑ i : Fin 2, max 0 (r i - f₂ x i))
            ≤ ∑ i : Fin 2, max 0 ((![1, 3] : Fin 2 → ℝ) i - f₂ x i) := Finset.inf'_le _ hr1_mem
          _ = max 0 (1 - x 0) + max 0 (3 - x 1) := by simp [Fin.sum_univ_two, f₂]
      have hlt3 : max 0 (1 - x 0) + max 0 (3 - x 1) < 3 := by
        rcases le_or_gt (x 0) 1 with h0_le | h0_gt
        · rcases le_or_gt (x 1) 3 with h1_le | h1_gt
          · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; linarith
        · rw [max_eq_left (by linarith)]
          rcases le_or_gt (x 1) 3 with h1_le | h1_gt
          · rw [max_eq_right (by linarith)]; linarith
          · rw [max_eq_left (by linarith)]; norm_num
      linarith
  exact ⟨hY, hxHat_Ω, hH_ne, isSingleObjectiveFormulation_distFormulation Ω f₂ ![1, 3],
    hLip_dom, huniq, isParetoOptimal_of_unique_min_domMovePsi hxHat_Ω huniq⟩

end DominanceAndOptimality

end Papers.arxiv_2504_02986
