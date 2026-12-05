module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02918.LyapunovAttractor

import Mathlib.Analysis.SpecialFunctions.Log.Basic


/-!
# Counterexamples to Source Discrepancies in `arXiv:2507.02918v1`

This module formalizes four explicit counterexamples on genuine cooperative TU game and flow
carriers satisfying every standing assumption of `arXiv:2507.02918v1` ("Attraction of the core and
the cohesion flow" by Dylan Laplace Mermoud):

1. `erratum_omegaLimit_without_closure_counterexample` (Section 2.2, line 220): omitting the
   topological closure in $\Lambda^+(x) = \bigcap_{t \in \mathbb{R}} \gamma^+_{\gamma_x(t)}$ makes
   the intersection empty for the normalized balanced game $(N, v) = (\mathrm{Fin}\ 2, 0)$ starting
   at $x = (1, -1) \notin C(v)$, whereas `omegaLimitSet (cohesionFlow v) x = {0}`.
2. `erratum_prop3_unbalanced_counterexample` (Proposition 3 / `\label{prop: core-invariant}`,
   line 388): the equality $C(v) = \{x \in X \mid \varphi(x) = 0\}$ fails for unbalanced games;
   for $N = \mathrm{Fin}\ 2$ with $v(\{0\}) = v(\{1\}) = 1$ and $v(\{0, 1\}) = 0$, the origin
   satisfies $\varphi(0) = 0$ while $0 \notin C(v)$ and $C(v) = \emptyset$.
3. `erratum_prop4_empty_collection_counterexample` (Proposition 4 / `\label{prop: balanced-zero}`,
   Appendix A, line 558): for $\mathcal{B} = \emptyset \subseteq \mathcal{N}$, positive weights
   exist vacuously with empty sum $\sum_{S \in \emptyset} \theta_S \eta^S = 0$, yet $\emptyset$ is
   not balanced.
4. `erratum_def9_singleton_players_counterexample` (Definition 9, Appendix C, line 640): requiring
   a strict compact subset $K \subsetneq E$ in the definition of uniform unboundedness on $E = X$
   fails when $|N| = 1$ ($N = \mathrm{Fin}\ 1$, $v \equiv 0$), where $X = \{0\}$ has no proper
   subset containing $\{x \mid \vartheta(x) < \alpha\}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`).
See `README.md#formalization-notes` for full mathematical discussion and repaired theorems.
-/

@[expose] public section

open Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_02918

section TwoPlayerHelpers

private def fin2S0 : Coalition (Fin 2) :=
  ⟨{0}, Finset.singleton_nonempty 0⟩

private def fin2S1 : Coalition (Fin 2) :=
  ⟨{1}, Finset.singleton_nonempty 1⟩

private def fin2S01 : Coalition (Fin 2) :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

private lemma fin2S0_ne_fin2S1 : fin2S0 ≠ fin2S1 := by
  intro h
  have hmem := congrArg (fun S : Coalition (Fin 2) ↦ (0 : Fin 2) ∈ S.1) h
  simp [fin2S0, fin2S1] at hmem

private lemma fin2S0_ne_fin2S01 : fin2S0 ≠ fin2S01 := by
  intro h
  have hmem := congrArg (fun S : Coalition (Fin 2) ↦ (1 : Fin 2) ∈ S.1) h
  simp [fin2S0, fin2S01] at hmem

private lemma fin2S1_ne_fin2S01 : fin2S1 ≠ fin2S01 := by
  intro h
  have hmem := congrArg (fun S : Coalition (Fin 2) ↦ (0 : Fin 2) ∈ S.1) h
  simp [fin2S1, fin2S01] at hmem

private lemma univ_coalition_fin2 :
    (Finset.univ : Finset (Coalition (Fin 2))) = {fin2S0, fin2S1, fin2S01} := by
  ext S
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ S.1 <;> by_cases h1 : (1 : Fin 2) ∈ S.1
  · right; right
    ext i
    fin_cases i <;> simp [fin2S01, h0, h1]
  · left
    ext i
    fin_cases i <;> simp [fin2S0, h0, h1]
  · right; left
    ext i
    fin_cases i <;> simp [fin2S1, h0, h1]
  · obtain ⟨i, hi⟩ := S.2
    fin_cases i
    · exact absurd hi h0
    · exact absurd hi h1

private lemma sum_coalition_fin2 {M : Type*} [AddCommMonoid M] (g : Coalition (Fin 2) → M) :
    ∑ S : Coalition (Fin 2), g S = g fin2S0 + g fin2S1 + g fin2S01 := by
  rw [univ_coalition_fin2]
  rw [Finset.sum_insert (by simp [fin2S0_ne_fin2S1, fin2S0_ne_fin2S01])]
  rw [Finset.sum_insert (by simp [fin2S1_ne_fin2S01])]
  rw [Finset.sum_singleton]
  abel

private lemma fin2Point_apply_zero (a : ℝ) :
    ((⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else -a), by
      rw [mem_preimputationSubspace_iff, Fin.sum_univ_two]
      simp⟩ : Preimputation (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private lemma fin2Point_apply_one (a : ℝ) :
    ((⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else -a), by
      rw [mem_preimputationSubspace_iff, Fin.sum_univ_two]
      simp⟩ : Preimputation (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 1 = -a := rfl

private lemma preimputation_fin2_apply_one (z : Preimputation (Fin 2)) :
    (z : EuclideanSpace ℝ (Fin 2)) 1 = -(z : EuclideanSpace ℝ (Fin 2)) 0 := by
  have hsum := sum_coe_preimputation z
  rw [Fin.sum_univ_two] at hsum
  linarith

private lemma coalitionDirection_fin2_zero_apply (i : Fin 2) :
    ((coalitionDirection (Fin 2) fin2S0.1 : Preimputation (Fin 2)) :
      EuclideanSpace ℝ (Fin 2)) i = if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  fin_cases i
  · simp [coalitionDirection_apply, fin2S0]; norm_num
  · simp [coalitionDirection_apply, fin2S0]

private lemma coalitionDirection_fin2_one_apply (i : Fin 2) :
    ((coalitionDirection (Fin 2) fin2S1.1 : Preimputation (Fin 2)) :
      EuclideanSpace ℝ (Fin 2)) i = if i = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ) := by
  fin_cases i
  · simp [coalitionDirection_apply, fin2S1]
  · simp [coalitionDirection_apply, fin2S1]; norm_num

private lemma coalitionDirection_fin2_univ (i : Fin 2) :
    ((coalitionDirection (Fin 2) fin2S01.1 : Preimputation (Fin 2)) :
      EuclideanSpace ℝ (Fin 2)) i = 0 := by
  fin_cases i <;> simp [fin2S01]

end TwoPlayerHelpers

/-- Counterexample showing that omitting topological closure in the definition of the `ω`-limit set
`⋂ t : ℝ, Flow.forwardOrbit ϕ (ϕ t x)` produces `∅` on the normalized balanced two-player zero
game `(Fin 2, 0)` starting at `x = (1, -1) ∉ C(v)`, whereas
`omegaLimitSet (cohesionFlow v) x = {0}`. -/
theorem erratum_omegaLimit_without_closure_counterexample :
    let v : Coalition (Fin 2) → ℝ := fun _ ↦ 0
    let x : Preimputation (Fin 2) :=
      ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1), by
        rw [mem_preimputationSubspace_iff, Fin.sum_univ_two]
        simp⟩
    v (grandCoalition (Fin 2)) = 0 ∧
    IsBalancedGame v ∧
    x ∉ coreSet v ∧
    (⋂ t : ℝ, (Flow.forwardOrbit (cohesionFlow v) (cohesionFlow v t x) :
      Set (Preimputation (Fin 2)))) = ∅ ∧
    omegaLimitSet (cohesionFlow v) x = {0} := by
  intro v x
  have hv_norm : v (grandCoalition (Fin 2)) = 0 := rfl
  have h0_core : (0 : Preimputation (Fin 2)) ∈ coreSet v := by
    rw [mem_coreSet_iff]
    intro S
    simp [v]
  have hv_bal : IsBalancedGame v :=
    (isBalancedGame_iff_coreSet_nonempty hv_norm).mpr ⟨0, h0_core⟩
  have hx_notCore : x ∉ coreSet v := by
    rw [mem_coreSet_iff]
    push Not
    refine ⟨fin2S1, ?_⟩
    have hx1 : (x : EuclideanSpace ℝ (Fin 2)) 1 = -1 := fin2Point_apply_one 1
    simp [v, fin2S1, hx1]
  have hfield : ∀ z : Preimputation (Fin 2), cohesionField v z = (-1 / 2 : ℝ) • z := by
    intro z
    rw [cohesionField_eq_sum_univ, sum_coalition_fin2]
    have hex0 : excess v z fin2S0 = -(z : EuclideanSpace ℝ (Fin 2)) 0 := by
      simp [v, fin2S0]
    have hex1 : excess v z fin2S1 = (z : EuclideanSpace ℝ (Fin 2)) 0 := by
      simp [v, fin2S1, preimputation_fin2_apply_one z]
    have hex01 : excess v z fin2S01 = 0 := by
      simp [v, fin2S01]
    ext i
    simp only [SetLike.val_smul, Submodule.coe_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hex0, hex1, hex01, max_self, zero_smul, add_zero,
      coalitionDirection_fin2_zero_apply, coalitionDirection_fin2_one_apply]
    fin_cases i
    · change max 0 (-(z : EuclideanSpace ℝ (Fin 2)) 0) * (1 / 2 : ℝ) +
          max 0 ((z : EuclideanSpace ℝ (Fin 2)) 0) * (-(1 / 2 : ℝ)) =
        (-1 / 2 : ℝ) * (z : EuclideanSpace ℝ (Fin 2)) 0
      rcases le_total ((z : EuclideanSpace ℝ (Fin 2)) 0) 0 with hz | hz
      · rw [max_eq_right (neg_nonneg.mpr hz), max_eq_left hz]
        ring
      · rw [max_eq_left (neg_nonpos.mpr hz), max_eq_right hz]
        ring
    · change max 0 (-(z : EuclideanSpace ℝ (Fin 2)) 0) * (-(1 / 2 : ℝ)) +
          max 0 ((z : EuclideanSpace ℝ (Fin 2)) 0) * (1 / 2 : ℝ) =
        (-1 / 2 : ℝ) * (z : EuclideanSpace ℝ (Fin 2)) 1
      rw [preimputation_fin2_apply_one z]
      rcases le_total ((z : EuclideanSpace ℝ (Fin 2)) 0) 0 with hz | hz
      · rw [max_eq_right (neg_nonneg.mpr hz), max_eq_left hz]
        ring
      · rw [max_eq_left (neg_nonpos.mpr hz), max_eq_right hz]
        ring
  let γ : ℝ → Preimputation (Fin 2) := fun t ↦ Real.exp (-t / 2) • x
  have hγ_curve : IsCohesionCurve v x γ := by
    refine ⟨by fun_prop, by simp [γ], fun t ↦ ?_⟩
    have hderiv_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / 2))
        ((-1 / 2 : ℝ) * Real.exp (-t / 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) t := by
        simpa using ((hasDerivAt_id t).neg.div_const (2 : ℝ))
      convert h1.exp using 1
      ring
    have hderiv_smul : HasDerivAt γ (((-1 / 2 : ℝ) * Real.exp (-t / 2)) • x) t :=
      hderiv_exp.smul_const x
    convert hderiv_smul using 1
    rw [hfield (γ t), smul_smul]
  have hflow_eq : ∀ t : ℝ, cohesionFlow v t x = Real.exp (-t / 2) • x := fun t ↦
    (eq_cohesionCurve_of_isCohesionCurve hγ_curve t).symm
  have hinter_empty : (⋂ t : ℝ, (Flow.forwardOrbit (cohesionFlow v) (cohesionFlow v t x) :
      Set (Preimputation (Fin 2)))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Set.mem_iInter] at hp
    have hx_ne : x ≠ 0 := by
      intro hx0
      have h0 := congrArg (fun z : Preimputation (Fin 2) ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) hx0
      have hx_coord0 : (x : EuclideanSpace ℝ (Fin 2)) 0 = 1 := fin2Point_apply_zero 1
      rw [hx_coord0] at h0
      norm_num at h0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hp0 := hp 0
    rw [Flow.forwardOrbit_eq_range_nonneg] at hp0
    obtain ⟨⟨s₀, _⟩, hs₀⟩ := hp0
    simp only at hs₀
    rw [← (cohesionFlow v).map_add, add_zero, hflow_eq s₀] at hs₀
    have hp_ne : p ≠ 0 := by
      rw [← hs₀]
      exact smul_ne_zero (Real.exp_ne_zero _) hx_ne
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    let t₁ : ℝ := 2 * Real.log (2 * ‖x‖ / ‖p‖)
    have hpt₁ := hp t₁
    rw [Flow.forwardOrbit_eq_range_nonneg] at hpt₁
    obtain ⟨⟨s₁, hs₁_nonneg⟩, hs₁⟩ := hpt₁
    simp only at hs₁
    rw [← (cohesionFlow v).map_add, hflow_eq (s₁ + t₁)] at hs₁
    have hexp_le : Real.exp (-(s₁ + t₁) / 2) ≤ Real.exp (-t₁ / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_t₁ : Real.exp (-t₁ / 2) = ‖p‖ / (2 * ‖x‖) := by
      have harg : -t₁ / 2 = -Real.log (2 * ‖x‖ / ‖p‖) := by
        dsimp [t₁]
        ring
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hnorm_le : ‖p‖ ≤ ‖p‖ / 2 := by
      calc
        ‖p‖ = ‖Real.exp (-(s₁ + t₁) / 2) • x‖ := by rw [← hs₁]
        _ = Real.exp (-(s₁ + t₁) / 2) * ‖x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ Real.exp (-t₁ / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hexp_le hx_pos.le
        _ = (‖p‖ / (2 * ‖x‖)) * ‖x‖ := by rw [hexp_t₁]
        _ = ‖p‖ / 2 := by field_simp
    linarith
  have hω_eq : omegaLimitSet (cohesionFlow v) x = {0} := by
    refine omegaLimitSet_eq_singleton_of_tendsto ?_
    have hneg_div : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const zero_lt_two
    have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-t / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg_div
    have hsmul_tend : Tendsto (fun t : ℝ ↦ Real.exp (-t / 2) • x) atTop (𝓝 ((0 : ℝ) • x)) :=
      hexp_tend.smul_const x
    rw [zero_smul] at hsmul_tend
    exact hsmul_tend.congr fun t ↦ (hflow_eq t).symm
  exact ⟨hv_norm, hv_bal, hx_notCore, hinter_empty, hω_eq⟩

/-- Counterexample showing that for unbalanced games, the cohesion field `φ` can vanish at
preimputations outside the core `C(v)`: on `N = Fin 2` with `v({0}) = v({1}) = 1` and
`v({0, 1}) = 0`, we have `φ(0) = 0` while `0 ∉ C(v)` and `C(v) = ∅`. -/
theorem erratum_prop3_unbalanced_counterexample :
    let v : Coalition (Fin 2) → ℝ := fun S ↦ if S.1.card = 1 then 1 else 0
    v (grandCoalition (Fin 2)) = 0 ∧
    cohesionField v 0 = 0 ∧
    (0 : Preimputation (Fin 2)) ∉ coreSet v ∧
    coreSet v = ∅ ∧
    coreSet v ≠ {x : Preimputation (Fin 2) | cohesionField v x = 0} := by
  intro v
  have hv_norm : v (grandCoalition (Fin 2)) = 0 := by
    simp [v]
  have hv0 : v fin2S0 = 1 := by simp [v, fin2S0]
  have hv1 : v fin2S1 = 1 := by simp [v, fin2S1]
  have hv01 : v fin2S01 = 0 := by simp [v, fin2S01]
  have hfield0 : cohesionField v 0 = 0 := by
    rw [cohesionField_eq_sum_univ, sum_coalition_fin2]
    have hex0 : excess v 0 fin2S0 = 1 := by simp [hv0]
    have hex1 : excess v 0 fin2S1 = 1 := by simp [hv1]
    have hex01 : excess v 0 fin2S01 = 0 := by simp [hv01]
    ext i
    simp only [Submodule.coe_add, PiLp.add_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul,
      hex0, hex1, hex01, max_self, zero_smul, add_zero,
      coalitionDirection_fin2_zero_apply, coalitionDirection_fin2_one_apply]
    fin_cases i <;> norm_num
  have hcore_empty : coreSet v = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_coreSet_iff] at hy
    have h0 : (1 : ℝ) ≤ ∑ i ∈ fin2S0.1, (y : EuclideanSpace ℝ (Fin 2)) i := by
      have h := hy fin2S0
      simp only [excess_apply, hv0] at h
      linarith
    have h1 : (1 : ℝ) ≤ ∑ i ∈ fin2S1.1, (y : EuclideanSpace ℝ (Fin 2)) i := by
      have h := hy fin2S1
      simp only [excess_apply, hv1] at h
      linarith
    have hsum := sum_coe_preimputation y
    rw [Fin.sum_univ_two] at hsum
    simp only [fin2S0, fin2S1, Finset.sum_singleton] at h0 h1
    linarith
  have h0_notCore : (0 : Preimputation (Fin 2)) ∉ coreSet v := by
    rw [hcore_empty]
    exact Set.notMem_empty 0
  have hne : coreSet v ≠ {x : Preimputation (Fin 2) | cohesionField v x = 0} := by
    intro heq
    have hmem : (0 : Preimputation (Fin 2)) ∈
        {x : Preimputation (Fin 2) | cohesionField v x = 0} := hfield0
    rw [← heq] at hmem
    exact h0_notCore hmem
  exact ⟨hv_norm, hfield0, h0_notCore, hcore_empty, hne⟩

/-- Counterexample showing that the projected zero-sum characterization of balanced collections
fails for the empty collection `ℬ = ∅ ⊆ 𝒩`: positive weights exist vacuously with zero projected
sum `∑ S ∈ ∅, θ S • η^S = 0`, whereas `∅` is not balanced. -/
theorem erratum_prop4_empty_collection_counterexample :
    (∃ θ : Coalition (Fin 2) → ℝ,
      (∀ S ∈ (∅ : Finset (Coalition (Fin 2))), 0 < θ S) ∧
      ∑ S ∈ (∅ : Finset (Coalition (Fin 2))), θ S • coalitionDirection (Fin 2) S.1 = 0) ∧
    ¬ IsBalancedCollection (∅ : Finset (Coalition (Fin 2))) := by
  refine ⟨⟨fun _ ↦ 1, fun _ hS ↦ absurd hS (Finset.notMem_empty _), Finset.sum_empty⟩, ?_⟩
  intro hbal
  exact (Finset.not_nonempty_empty) hbal.nonempty

/-- Counterexample showing that requiring a strict compact subset `K ⊂neq E` in the definition of
uniform unboundedness on `E = X` fails when `|N| = 1` (`N = Fin 1`, `v ≡ 0`), where `X = {0}` has
no proper subset containing `{x ∈ X | ϑ(x) < α}` for `α = 1`. -/
theorem erratum_def9_singleton_players_counterexample :
    let v : Coalition (Fin 1) → ℝ := fun _ ↦ 0
    v (grandCoalition (Fin 1)) = 0 ∧
    IsBalancedGame v ∧
    ¬ IsUniformlyUnboundedStrictOn (dissatisfaction v) Set.univ := by
  intro v
  have hv_norm : v (grandCoalition (Fin 1)) = 0 := rfl
  have h0_core : (0 : Preimputation (Fin 1)) ∈ coreSet v := by
    rw [mem_coreSet_iff]
    intro S
    simp [v]
  have hv_bal : IsBalancedGame v :=
    (isBalancedGame_iff_coreSet_nonempty hv_norm).mpr ⟨0, h0_core⟩
  have hsub : Subsingleton (Preimputation (Fin 1)) := by
    refine ⟨fun a b ↦ ?_⟩
    have ha := sum_coe_preimputation a
    have hb := sum_coe_preimputation b
    rw [Fin.sum_univ_one] at ha hb
    ext i
    fin_cases i
    exact ha.trans hb.symm
  have hnot : ¬ IsUniformlyUnboundedStrictOn (dissatisfaction v) Set.univ := by
    intro hunb
    obtain ⟨K, ⟨hK_sub, hK_ne⟩, _, hK_ge⟩ := hunb 1 zero_lt_one
    have hex : ∃ x : Preimputation (Fin 1), x ∈ Set.univ \ K := by
      by_contra hnone
      push Not at hnone
      exact hK_ne fun x hx ↦ by
        by_contra hxK
        exact hnone x ⟨hx, hxK⟩
    obtain ⟨x, hx⟩ := hex
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hge1 : (1 : ℝ) ≤ dissatisfaction v x := hK_ge x hx
    have hdis0 : dissatisfaction v x = 0 := by
      rw [hx0, ← mem_coreSet_iff_dissatisfaction_eq_zero]
      exact h0_core
    linarith
  exact ⟨hv_norm, hv_bal, hnot⟩

end Papers.arxiv_2507_02918
