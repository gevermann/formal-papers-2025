module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.PathwiseSolutions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Fubini–Tonelli Chain Rule and Global Lipschitz Existence

This module establishes:
1. `exp_mul_norm_sq_eq_integral`: the Fubini–Tonelli chain rule for $e^{2rt} \|y(t)\|^2$ along
   absolutely continuous integral paths $y(t) = y_0 + \int_0^t g(s)\,ds$ with bounded measurable
   integrand $g$;
2. `exists_forcedDelaySol_of_lipschitz`: global existence of a càdlàg pathwise integral solution
   `IsForcedDelaySol f ξ w y` on $[0, \infty)$ for every globally Lipschitz, cylindrically
   measurable drift `f`, initial history $\xi \in D_r$, and càdlàg additive forcing $w$ with
   $w(0) = 0$, via Banach's contraction mapping (`ContractingWith.efixedPoint`) on $C([0, \delta],
   \mathbb{R}^n)$ and inductive stepping across $[k\delta, (k+1)\delta]$.
-/

@[expose] public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Exponential Fubini–Tonelli chain rule -/

section ChainRule

variable {n : ℕ}

private lemma integral_exp_mul_deriv_interval (r a b : ℝ) (_hab : a ≤ b) :
    ∫ s in a..b, 2 * r * Real.exp (2 * r * s) = Real.exp (2 * r * b) - Real.exp (2 * r * a) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
    have heq : (fun s : ℝ ↦ 2 * r * Real.exp (2 * r * s)) =
        fun s : ℝ ↦ (2 * r) • Real.exp ((2 * r) * s) := by
      ext s; simp [smul_eq_mul]
    rw [heq, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp u) h2r]
    simp only [integral_exp, smul_eq_mul]
    field_simp [h2r]

private lemma integrableOn_Ioc_of_bdd {E : Type*} [NormedAddCommGroup E]
    {a b C : ℝ} {h : ℝ → E} (hm : StronglyMeasurable h) (hC : ∀ s ∈ Set.Ioc a b, ‖h s‖ ≤ C) :
    IntegrableOn h (Set.Ioc a b) volume :=
  (integrableOn_const (C := max C 0) (hs := measure_Ioc_lt_top.ne)
    (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
    (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ (hC s hs).trans (le_max_left _ _))

private lemma intervalIntegrable_of_bdd {E : Type*} [NormedAddCommGroup E]
    {C : ℝ} {h : ℝ → E} (hm : StronglyMeasurable h) (hC : ∀ s, ‖h s‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable h volume a b := by
  rw [intervalIntegrable_iff]
  exact integrableOn_Ioc_of_bdd hm fun s _ ↦ hC s

private lemma continuous_integral_of_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ} {h : ℝ → E} (hm : StronglyMeasurable h) (hC : ∀ s, ‖h s‖ ≤ C) (a : ℝ) :
    Continuous fun t : ℝ ↦ ∫ s in a..t, h s := by
  have hC_nn : 0 ≤ C := (norm_nonneg (h 0)).trans (hC 0)
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun t' ht' ↦ ?_⟩
  have hsub : (∫ s in a..t', h s) - (∫ s in a..t, h s) = ∫ s in t..t', h s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_bdd hm hC a t) (intervalIntegrable_of_bdd hm hC t t')]
    abel
  rw [dist_eq_norm, hsub]
  calc ‖∫ s in t..t', h s‖ ≤ C * |t' - t| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hC s
    _ < (C + 1) * (ε / (C + 1)) := by
        rw [Real.dist_eq] at ht'
        have h1 : C * |t' - t| ≤ (C + 1) * |t' - t| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        exact h1.trans_lt (mul_lt_mul_of_pos_left ht' (by positivity))
    _ = ε := by field_simp [show C + 1 ≠ 0 by positivity]

private lemma integral_exp_mul_norm_sub_sq {g : ℝ → Euc n} (hg_sm : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) (r t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        2 * Real.exp (2 * r * s) * inner ℝ (∫ u in (0 : ℝ)..s, g u) (g s)) +
      (∫ s in (0 : ℝ)..t,
        2 * r * Real.exp (2 * r * s) * ‖∫ u in (0 : ℝ)..s, g u‖ ^ 2) =
      Real.exp (2 * r * t) * ‖∫ u in (0 : ℝ)..t, g u‖ ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Mexp : ℝ := Real.exp (|2 * r| * t)
  have hexp_le : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) ≤ Mexp := fun s hs ↦
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_abs_self _) hs.1.le).trans
      (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))
  have hC_nn : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  let K : ℝ := (|2 * r| + 2) * Mexp * (C ^ 2 + 1)
  have hK_nn : 0 ≤ K := by positivity
  have hg_int : ∀ a b : ℝ, IntegrableOn g (Set.Ioc a b) volume := fun a b ↦
    integrableOn_Ioc_of_bdd hg_sm fun s _ ↦ hC s
  let A : ℝ → ℝ → ℝ := fun u v ↦
    if u ≤ v then 2 * Real.exp (2 * r * v) * inner ℝ (g u) (g v) else 0
  have hA_sm : StronglyMeasurable (Function.uncurry A) := by
    refine StronglyMeasurable.ite (measurableSet_le measurable_fst measurable_snd) ?_
      stronglyMeasurable_const
    exact (stronglyMeasurable_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_snd)).stronglyMeasurable)).mul
      (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
        ((hg_sm.measurable.comp measurable_fst).prodMk (hg_sm.measurable.comp measurable_snd)))
  have hA_bdd : ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioc 0 t → p.2 ∈ Set.Ioc 0 t → ‖A p.1 p.2‖ ≤ K := by
    intro p _ hp2
    dsimp only [A]; split_ifs with huv
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_pos (Real.exp_pos _)]
      have hcs : |inner ℝ (g p.1) (g p.2)| ≤ C ^ 2 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hC p.1) (hC p.2) (norm_nonneg _) hC_nn |>.trans_eq (sq C).symm)
      have h1 : 2 * Real.exp (2 * r * p.2) ≤ (|2 * r| + 2) * Mexp :=
        mul_le_mul (by linarith [abs_nonneg (2 * r)]) (hexp_le p.2 hp2)
          (Real.exp_pos _).le (by positivity)
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
        (mul_le_mul h1 (by linarith [sq_nonneg C]) (sq_nonneg C) (by positivity))
    · rw [norm_zero]; exact hK_nn
  have hA_int : Integrable (Function.uncurry A) (ν.prod ν) :=
    (integrable_const K).mono' hA_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mp
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
          fun p hp2 hp1 ↦ hA_bdd p hp1 hp2))
  have hterm1 : (∫ s in (0 : ℝ)..t,
      2 * Real.exp (2 * r * s) * inner ℝ (∫ u in (0 : ℝ)..s, g u) (g s)) =
      ∫ v, ∫ u, A u v ∂ν ∂ν := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    rw [intervalIntegral.integral_of_le hv.1.le, real_inner_comm (g v),
      ← integral_inner (hg_int 0 v), ← integral_const_mul]
    have hset : Set.Ioc 0 v = Set.Ioc 0 t ∩ Set.Iic v := by
      ext u; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hv.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [hset, ← setIntegral_indicator measurableSet_Iic]
    have hrew : ∀ u : ℝ,
        (Set.Iic v).indicator (fun u ↦ 2 * Real.exp (2 * r * v) * inner ℝ (g v) (g u)) u =
          A u v := fun u ↦ by
      dsimp only [Set.indicator, A]
      simp only [Set.mem_Iic]
      split_ifs
      · rw [real_inner_comm]
      · rfl
    exact integral_congr_ae (Eventually.of_forall hrew)
  let B : ℝ × ℝ → ℝ → ℝ := fun p s ↦
    if p.1 ≤ s ∧ p.2 ≤ s then 2 * r * Real.exp (2 * r * s) * inner ℝ (g p.1) (g p.2) else 0
  have hB_sm : StronglyMeasurable (Function.uncurry B) := by
    refine StronglyMeasurable.ite
      ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd)) ?_
      stronglyMeasurable_const
    exact ((stronglyMeasurable_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_snd)).stronglyMeasurable)).mul
      (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
        ((hg_sm.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
          (hg_sm.measurable.comp (measurable_snd.comp measurable_fst)))))
  have hB_bdd : ∀ p ∈ Set.Ioc 0 t ×ˢ Set.Ioc 0 t, ∀ s ∈ Set.Ioc 0 t, ‖B p s‖ ≤ K := by
    intro p _ s hs
    dsimp only [B]; split_ifs with hps
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcs : |inner ℝ (g p.1) (g p.2)| ≤ C ^ 2 :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hC p.1) (hC p.2) (norm_nonneg _) hC_nn |>.trans_eq (sq C).symm)
      have h1 : |2 * r| * Real.exp (2 * r * s) ≤ (|2 * r| + 2) * Mexp :=
        mul_le_mul (by linarith) (hexp_le s hs) (Real.exp_pos _).le (by positivity)
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
        (mul_le_mul h1 (by linarith [sq_nonneg C]) (sq_nonneg C) (by positivity))
    · rw [norm_zero]; exact hK_nn
  have hB_int : Integrable (Function.uncurry B) ((ν.prod ν).prod ν) := by
    have hprod_mem : ∀ᵐ q ∂((ν.prod ν).prod ν),
        q.1 ∈ Set.Ioc 0 t ×ˢ Set.Ioc 0 t ∧ q.2 ∈ Set.Ioc 0 t := by
      have h1 : ∀ᵐ p ∂(ν.prod ν), p ∈ Set.Ioc 0 t ×ˢ Set.Ioc 0 t :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
      exact (Measure.quasiMeasurePreserving_fst.ae h1).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
    exact (integrable_const K).mono' hB_sm.aestronglyMeasurable
      (hprod_mem.mono fun q hq ↦ hB_bdd q.1 hq.1 q.2 hq.2)
  have hterm2 : (∫ s in (0 : ℝ)..t,
      2 * r * Real.exp (2 * r * s) * ‖∫ u in (0 : ℝ)..s, g u‖ ^ 2) =
      ∫ p : ℝ × ℝ, (Real.exp (2 * r * t) - Real.exp (2 * r * max p.1 p.2)) *
        inner ℝ (g p.1) (g p.2) ∂(ν.prod ν) := by
    rw [intervalIntegral.integral_of_le ht]
    have hs_eq : ∀ s ∈ Set.Ioc 0 t,
        2 * r * Real.exp (2 * r * s) * ‖∫ u in (0 : ℝ)..s, g u‖ ^ 2 =
          ∫ p : ℝ × ℝ, B p s ∂(ν.prod ν) := fun s hs ↦ by
      rw [intervalIntegral.integral_of_le hs.1.le, ← real_inner_self_eq_norm_sq,
        ← integral_inner (hg_int 0 s)]
      have hset : Set.Ioc 0 s = Set.Ioc 0 t ∩ Set.Iic s := by
        ext u; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      have hinner_u : ∀ u : ℝ, inner ℝ (g u) (∫ v in Set.Ioc 0 s, g v) =
          ∫ v, (if v ≤ s then inner ℝ (g u) (g v) else 0) ∂ν := fun u ↦ by
        rw [← integral_inner (hg_int 0 s), hset, ← setIntegral_indicator measurableSet_Iic]
        have hrew : ∀ v : ℝ, (Set.Iic s).indicator (fun v ↦ inner ℝ (g u) (g v)) v =
            if v ≤ s then inner ℝ (g u) (g v) else 0 := fun _ ↦ rfl
        exact integral_congr_ae (Eventually.of_forall hrew)
      rw [setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
        (real_inner_comm (g u) _).trans (hinner_u u)]
      rw [hset, ← setIntegral_indicator measurableSet_Iic, ← integral_const_mul]
      let H : ℝ × ℝ → ℝ := fun p ↦
        if p.1 ≤ s ∧ p.2 ≤ s then inner ℝ (g p.1) (g p.2) else 0
      have hH_sm : StronglyMeasurable H := by
        refine StronglyMeasurable.ite
          ((measurableSet_le measurable_fst measurable_const).inter
            (measurableSet_le measurable_snd measurable_const)) ?_
          stronglyMeasurable_const
        exact Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
          ((hg_sm.measurable.comp measurable_fst).prodMk (hg_sm.measurable.comp measurable_snd))
      have hH_int : Integrable H (ν.prod ν) :=
        (integrable_const (C ^ 2 + 1)).mono' hH_sm.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            dsimp only [H]; split_ifs
            · rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (by nlinarith [hC p.1, hC p.2, norm_nonneg (g p.1)])
            · rw [norm_zero]; positivity)
      have hprod_H : (∫ u, ∫ v, H (u, v) ∂ν ∂ν) = ∫ p : ℝ × ℝ, H p ∂(ν.prod ν) :=
        (integral_prod H hH_int).symm
      have hrew_u : ∀ u : ℝ,
          (Set.Iic s).indicator (fun u ↦ ∫ v, (if v ≤ s then inner ℝ (g u) (g v) else 0) ∂ν) u =
            ∫ v, H (u, v) ∂ν := fun u ↦ by
        by_cases hus : u ≤ s <;> simp [H, hus]
      simp_rw [hrew_u]
      rw [integral_const_mul, hprod_H, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [H, B]; split_ifs <;> ring
    rw [setIntegral_congr_fun measurableSet_Ioc hs_eq]
    change (∫ s, ∫ p, B p s ∂(ν.prod ν) ∂ν) = _
    rw [← integral_integral_swap hB_int]
    refine integral_congr_ae
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mp
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
          fun p hp2 hp1 ↦ ?_))
    have hmax_le : max p.1 p.2 ≤ t := max_le hp1.2 hp2.2
    have hset_s : Set.Ioc 0 t ∩ Set.Ici (max p.1 p.2) = Set.Icc (max p.1 p.2) t := by
      ext s; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, max_le_iff]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩,
        fun h ↦ ⟨⟨lt_of_lt_of_le hp1.1 h.1.1, h.2⟩, h.1⟩⟩
    have hrew_s : ∀ s : ℝ, B p s =
        (Set.Ici (max p.1 p.2)).indicator
          (fun s ↦ 2 * r * Real.exp (2 * r * s) * inner ℝ (g p.1) (g p.2)) s := fun s ↦ by
      by_cases hps : max p.1 p.2 ≤ s
      · have h12 : p.1 ≤ s ∧ p.2 ≤ s := max_le_iff.mp hps
        simp [B, hps, h12]
      · have h12 : ¬(p.1 ≤ s ∧ p.2 ≤ s) := fun h ↦ hps (max_le_iff.mpr h)
        simp [B, hps, h12]
    simp_rw [hrew_s]
    change (∫ s in Set.Ioc 0 t, (Set.Ici (max p.1 p.2)).indicator _ s) = _
    rw [setIntegral_indicator measurableSet_Ici, hset_s, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hmax_le, intervalIntegral.integral_mul_const,
      integral_exp_mul_deriv_interval r (max p.1 p.2) t hmax_le]
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (2 * r * t) * inner ℝ (g p.1) (g p.2)
  let F₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (2 * r * max p.1 p.2) * inner ℝ (g p.1) (g p.2)
  have hF₁_sm : StronglyMeasurable F₁ :=
    stronglyMeasurable_const.mul (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
      ((hg_sm.measurable.comp measurable_fst).prodMk (hg_sm.measurable.comp measurable_snd)))
  have hF₂_sm : StronglyMeasurable F₂ :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.max continuous_snd))).stronglyMeasurable).mul
      (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
        ((hg_sm.measurable.comp measurable_fst).prodMk (hg_sm.measurable.comp measurable_snd)))
  have hF₁_int : Integrable F₁ (ν.prod ν) :=
    (integrable_const K).mono' hF₁_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mp
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
          fun p hp2 hp1 ↦ by
            dsimp only [F₁]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hcs : |inner ℝ (g p.1) (g p.2)| ≤ C ^ 2 :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hC p.1) (hC p.2) (norm_nonneg _) hC_nn |>.trans_eq (sq C).symm)
            have h1 : Real.exp (2 * r * t) ≤ (|2 * r| + 2) * Mexp :=
              mul_le_mul (by linarith [abs_nonneg (2 * r)])
                (hexp_le t ⟨lt_of_lt_of_le hp1.1 hp1.2, le_rfl⟩)
                (Real.exp_pos _).le (by positivity) |>.trans_eq' (one_mul _)
            exact (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le).trans
              (mul_le_mul h1 (by linarith [sq_nonneg C]) (sq_nonneg C) (by positivity))))
  have hF₂_int : Integrable F₂ (ν.prod ν) :=
    (integrable_const K).mono' hF₂_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mp
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
          fun p hp2 hp1 ↦ by
            dsimp only [F₂]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hcs : |inner ℝ (g p.1) (g p.2)| ≤ C ^ 2 :=
              (abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hC p.1) (hC p.2) (norm_nonneg _) hC_nn |>.trans_eq (sq C).symm)
            have hmax_mem : max p.1 p.2 ∈ Set.Ioc 0 t :=
              ⟨lt_of_lt_of_le hp1.1 (le_max_left _ _), max_le hp1.2 hp2.2⟩
            have h1 : Real.exp (2 * r * max p.1 p.2) ≤ (|2 * r| + 2) * Mexp :=
              mul_le_mul (by linarith [abs_nonneg (2 * r)])
                (hexp_le _ hmax_mem) (Real.exp_pos _).le (by positivity) |>.trans_eq' (one_mul _)
            exact (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le).trans
              (mul_le_mul h1 (by linarith [sq_nonneg C]) (sq_nonneg C) (by positivity))))
  have hF₁_val : (∫ p : ℝ × ℝ, F₁ p ∂(ν.prod ν)) =
      Real.exp (2 * r * t) * ‖∫ u in (0 : ℝ)..t, g u‖ ^ 2 := by
    rw [integral_prod F₁ hF₁_int]
    dsimp only [F₁]
    simp_rw [integral_const_mul]
    have hinner1 : ∀ a : ℝ, (∫ b : ℝ, inner ℝ (g a) (g b) ∂ν) =
        inner ℝ (∫ b in Set.Ioc 0 t, g b) (g a) := fun a ↦ by
      simp_rw [real_inner_comm (g a)]
      exact integral_inner (hg_int 0 t) (g a)
    simp_rw [hinner1]
    rw [integral_inner (hg_int 0 t), real_inner_self_eq_norm_sq,
      intervalIntegral.integral_of_le ht]
  let A' : ℝ → ℝ → ℝ := fun u v ↦
    if v < u then 2 * Real.exp (2 * r * u) * inner ℝ (g u) (g v) else 0
  have hA'_sm : StronglyMeasurable (Function.uncurry A') := by
    refine StronglyMeasurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_
      stronglyMeasurable_const
    exact (stronglyMeasurable_const.mul ((Real.continuous_exp.comp
      (continuous_const.mul continuous_fst)).stronglyMeasurable)).mul
      (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
        ((hg_sm.measurable.comp measurable_fst).prodMk (hg_sm.measurable.comp measurable_snd)))
  have hA'_int : Integrable (Function.uncurry A') (ν.prod ν) :=
    (integrable_const K).mono' hA'_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mp
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
          fun p hp2 hp1 ↦ by
            change ‖if p.2 < p.1 then
              2 * Real.exp (2 * r * p.1) * inner ℝ (g p.1) (g p.2) else 0‖ ≤ K
            split_ifs with hvu
            · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
                abs_of_pos (Real.exp_pos _)]
              have hcs : |inner ℝ (g p.1) (g p.2)| ≤ C ^ 2 :=
                (abs_real_inner_le_norm _ _).trans
                  (mul_le_mul (hC p.1) (hC p.2) (norm_nonneg _) hC_nn |>.trans_eq (sq C).symm)
              have h1 : 2 * Real.exp (2 * r * p.1) ≤ (|2 * r| + 2) * Mexp :=
                mul_le_mul (by linarith [abs_nonneg (2 * r)])
                  (hexp_le p.1 hp1) (Real.exp_pos _).le (by positivity)
              exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
                (mul_le_mul h1 (by linarith [sq_nonneg C]) (sq_nonneg C) (by positivity))
            · rw [norm_zero]; exact hK_nn))
  have hF₂_val : (∫ p : ℝ × ℝ, F₂ p ∂(ν.prod ν)) = ∫ v, ∫ u, A u v ∂ν ∂ν := by
    have hsplit : ∀ p : ℝ × ℝ, 2 * F₂ p = A p.1 p.2 + A' p.1 p.2 := fun p ↦ by
      rcases le_or_gt p.1 p.2 with huv | hvu
      · simp [F₂, A, A', huv, not_lt.mpr huv, mul_assoc]
      · simp [F₂, A, A', hvu, not_le.mpr hvu, max_eq_left hvu.le, mul_assoc]
    have h2F₂ : 2 * (∫ p : ℝ × ℝ, F₂ p ∂(ν.prod ν)) =
        (∫ p : ℝ × ℝ, Function.uncurry A p ∂(ν.prod ν)) +
          (∫ p : ℝ × ℝ, Function.uncurry A' p ∂(ν.prod ν)) := by
      calc 2 * (∫ p : ℝ × ℝ, F₂ p ∂(ν.prod ν))
          = ∫ p : ℝ × ℝ, 2 * F₂ p ∂(ν.prod ν) := (integral_const_mul 2 F₂).symm
        _ = ∫ p : ℝ × ℝ, (Function.uncurry A p + Function.uncurry A' p) ∂(ν.prod ν) :=
            integral_congr_ae (Eventually.of_forall hsplit)
        _ = (∫ p : ℝ × ℝ, Function.uncurry A p ∂(ν.prod ν)) +
              (∫ p : ℝ × ℝ, Function.uncurry A' p ∂(ν.prod ν)) :=
            integral_add hA_int hA'_int
    have hA'_eq_A : (∫ p : ℝ × ℝ, Function.uncurry A' p ∂(ν.prod ν)) =
        ∫ v, ∫ u, A u v ∂ν ∂ν := by
      rw [integral_prod _ hA'_int]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hae : (fun v ↦ A' u v) =ᶠ[ae ν] (fun v ↦ A v u) := by
        have hne : ∀ᵐ v ∂ν, v ≠ u := ae_iff.mpr <| le_antisymm
          ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
        refine hne.mono fun v hvu ↦ ?_
        rcases lt_trichotomy v u with hlt | rfl | hgt
        · simp [A, A', hlt, hlt.le, real_inner_comm]
        · exact absurd rfl hvu
        · simp [A, A', not_lt.mpr hgt.le, not_le.mpr hgt]
      exact integral_congr_ae hae
    rw [integral_prod _ hA_int, hA'_eq_A] at h2F₂
    change 2 * (∫ p : ℝ × ℝ, F₂ p ∂(ν.prod ν)) =
      (∫ x, ∫ y, A x y ∂ν ∂ν) + ∫ v, ∫ u, A u v ∂ν ∂ν at h2F₂
    rw [integral_integral_swap hA_int] at h2F₂
    linarith
  have hdiff_F : (∫ p : ℝ × ℝ, (Real.exp (2 * r * t) - Real.exp (2 * r * max p.1 p.2)) *
      inner ℝ (g p.1) (g p.2) ∂(ν.prod ν)) =
      (∫ p : ℝ × ℝ, F₁ p ∂(ν.prod ν)) - (∫ p : ℝ × ℝ, F₂ p ∂(ν.prod ν)) := by
    rw [← integral_sub hF₁_int hF₂_int]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F₁, F₂]; ring
  rw [hterm1, hterm2, hdiff_F, hF₁_val, hF₂_val]
  ring

private lemma integral_exp_mul_smul_sub {g : ℝ → Euc n} (hg_sm : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) (r t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t,
        (2 * r * Real.exp (2 * r * s)) • (∫ u in (0 : ℝ)..s, g u) +
          Real.exp (2 * r * s) • g s) =
      Real.exp (2 * r * t) • (∫ u in (0 : ℝ)..t, g u) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Mexp : ℝ := Real.exp (|2 * r| * t)
  have hexp_le : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) ≤ Mexp := fun s hs ↦
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_abs_self _) hs.1.le).trans
      (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))
  have hC_nn : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  let K : ℝ := (|2 * r| + 2) * Mexp * (C + 1)
  have hK_nn : 0 ≤ K := by positivity
  have hg_int : ∀ a b : ℝ, IntegrableOn g (Set.Ioc a b) volume := fun a b ↦
    integrableOn_Ioc_of_bdd hg_sm fun s _ ↦ hC s
  let M : ℝ → ℝ → Euc n := fun s u ↦
    if u ≤ s then (2 * r * Real.exp (2 * r * s)) • g u else 0
  have hM_sm : StronglyMeasurable (Function.uncurry M) :=
    StronglyMeasurable.ite (measurableSet_le measurable_snd measurable_fst)
      ((stronglyMeasurable_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_fst)).stronglyMeasurable)).smul
        (hg_sm.comp_measurable measurable_snd))
      stronglyMeasurable_const
  have hM_int : Integrable (Function.uncurry M) (ν.prod ν) :=
    (integrable_const K).mono' hM_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
        fun p hp1 ↦ by
          change ‖if p.2 ≤ p.1 then (2 * r * Real.exp (2 * r * p.1)) • g p.2 else 0‖ ≤ K
          split_ifs
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 : |2 * r| * Real.exp (2 * r * p.1) ≤ (|2 * r| + 2) * Mexp :=
              mul_le_mul (by linarith) (hexp_le p.1 hp1) (Real.exp_pos _).le (by positivity)
            exact (mul_le_mul_of_nonneg_left (hC p.2) (by positivity)).trans
              (mul_le_mul h1 (by linarith) (by positivity) (by positivity))
          · rw [norm_zero]; exact hK_nn)
  have hswap : (∫ s in (0 : ℝ)..t, (2 * r * Real.exp (2 * r * s)) • (∫ u in (0 : ℝ)..s, g u)) =
      ∫ u in (0 : ℝ)..t, (Real.exp (2 * r * t) - Real.exp (2 * r * u)) • g u := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    have hs_eq : ∀ s ∈ Set.Ioc 0 t,
        (2 * r * Real.exp (2 * r * s)) • (∫ u in (0 : ℝ)..s, g u) = ∫ u, M s u ∂ν := fun s hs ↦ by
      rw [intervalIntegral.integral_of_le hs.1.le, ← integral_smul]
      have hset : Set.Ioc 0 s = Set.Ioc 0 t ∩ Set.Iic s := by
        ext u; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic]
        exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      rw [hset, ← setIntegral_indicator measurableSet_Iic]
      have hrew : ∀ u : ℝ,
          (Set.Iic s).indicator (fun u ↦ (2 * r * Real.exp (2 * r * s)) • g u) u =
            M s u := fun u ↦ by
        by_cases hus : u ≤ s <;> simp [M, hus]
      simp_rw [hrew]; rfl
    rw [setIntegral_congr_fun measurableSet_Ioc hs_eq]
    change (∫ s, ∫ u, M s u ∂ν ∂ν) = _
    rw [integral_integral_swap hM_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hset : Set.Ioc 0 t ∩ Set.Ici u = Set.Icc u t := by
      ext s; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_lt_of_le hu.1 h.1, h.2⟩, h.1⟩⟩
    have hrew : ∀ s : ℝ, M s u =
        (Set.Ici u).indicator (fun s ↦ (2 * r * Real.exp (2 * r * s)) • g u) s := fun s ↦ by
      by_cases hus : u ≤ s <;> simp [M, hus]
    simp_rw [hrew]
    change (∫ s in Set.Ioc 0 t, (Set.Ici u).indicator _ s) = _
    rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_smul_const,
      integral_exp_mul_deriv_interval r u t hu.2]
  have hz_cont : Continuous fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, g u :=
    continuous_integral_of_bdd hg_sm hC 0
  have hsc_cont : Continuous fun s : ℝ ↦ 2 * r * Real.exp (2 * r * s) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ (2 * r * Real.exp (2 * r * s)) • (∫ u in (0 : ℝ)..s, g u)) volume 0 t :=
    (hsc_cont.smul hz_cont).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (2 * r * s) • g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine integrableOn_Ioc_of_bdd
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).stronglyMeasurable.smul hg_sm)
      (C := Mexp * C) fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hexp_le s hs) (hC s) (norm_nonneg _) (Real.exp_pos _).le
  have hint_sub : IntervalIntegrable
      (fun s : ℝ ↦ (Real.exp (2 * r * t) - Real.exp (2 * r * s)) • g s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine integrableOn_Ioc_of_bdd
      (((Real.continuous_exp.comp (continuous_const.mul continuous_const)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).stronglyMeasurable.smul
        hg_sm)
      (C := (Real.exp (2 * r * t) + Mexp) * C) fun s hs ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |Real.exp (2 * r * t) - Real.exp (2 * r * s)| ≤
        Real.exp (2 * r * t) + Mexp := by
      calc |Real.exp (2 * r * t) - Real.exp (2 * r * s)|
          ≤ |Real.exp (2 * r * t)| + |Real.exp (2 * r * s)| := abs_sub _ _
        _ = Real.exp (2 * r * t) + Real.exp (2 * r * s) := by
            rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (2 * r * t) + Mexp := by linarith [hexp_le s hs]
    exact mul_le_mul habs (hC s) (norm_nonneg _) (by positivity)
  rw [intervalIntegral.integral_add hint1 hint2, hswap,
    ← intervalIntegral.integral_add hint_sub hint2]
  have hsum : ∀ s : ℝ,
      ((Real.exp (2 * r * t) - Real.exp (2 * r * s)) • g s + Real.exp (2 * r * s) • g s) =
        Real.exp (2 * r * t) • g s := fun s ↦ by
    rw [sub_smul, sub_add_cancel]
  simp_rw [hsum]
  exact intervalIntegral.integral_smul (Real.exp (2 * r * t)) g

/-- **Exponential Fubini–Tonelli chain rule**: if $y(t) = y_0 + \int_0^t g(s)\,ds$ for all
$t \ge 0$ where $g : \mathbb{R} \to \mathbb{R}^n$ is bounded and strongly measurable, then
$e^{2rt} \|y(t)\|^2 - \|y_0\|^2 =
\int_0^t e^{2rs} (2r \|y(s)\|^2 + 2 \langle y(s), g(s)\rangle)\,ds$ for every $t \ge 0$. -/
theorem exp_mul_norm_sq_eq_integral {g : ℝ → Euc n} (hg_sm : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ s, ‖g s‖ ≤ C) (y₀ : Euc n) {y : ℝ → Euc n}
    (hy : ∀ t : ℝ, 0 ≤ t → y t = y₀ + ∫ s in (0 : ℝ)..t, g s) (r t : ℝ) (ht : 0 ≤ t) :
    Real.exp (2 * r * t) * ‖y t‖ ^ 2 - ‖y₀‖ ^ 2 =
      ∫ s in (0 : ℝ)..t,
        Real.exp (2 * r * s) * (2 * r * ‖y s‖ ^ 2 + 2 * inner ℝ (y s) (g s)) := by
  let z : ℝ → Euc n := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  have hz_cont : Continuous z := continuous_integral_of_bdd hg_sm hC 0
  have hC_nn : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  let Mexp : ℝ := Real.exp (|2 * r| * t)
  have hexp_le : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) ≤ Mexp := fun s hs ↦
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_right (le_abs_self _) hs.1.le).trans
      (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))
  have hz_Ioc : ∀ s ∈ Set.Ioc 0 t, ‖z s‖ ≤ C * t := fun s hs ↦ by
    calc ‖z s‖ ≤ C * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hC u
      _ = C * s := by rw [sub_zero, abs_of_pos hs.1]
      _ ≤ C * t := mul_le_mul_of_nonneg_left hs.2 hC_nn
  have hsc_cont : Continuous fun s : ℝ ↦ 2 * r * Real.exp (2 * r * s) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint_a : IntervalIntegrable
      (fun s : ℝ ↦ 2 * r * Real.exp (2 * r * s) * ‖y₀‖ ^ 2) volume 0 t :=
    (hsc_cont.mul continuous_const).intervalIntegrable 0 t
  have hint_b : IntervalIntegrable
      (fun s : ℝ ↦ 2 * inner ℝ y₀
        ((2 * r * Real.exp (2 * r * s)) • z s + Real.exp (2 * r * s) • g s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine integrableOn_Ioc_of_bdd
      (stronglyMeasurable_const.mul
        (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
          (measurable_const.prodMk ((hsc_cont.smul hz_cont).stronglyMeasurable.add
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).stronglyMeasurable.smul hg_sm)).measurable)))
      (C := 2 * ‖y₀‖ * ((|2 * r| * Mexp) * (C * t) + Mexp * C)) fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hcs := abs_real_inner_le_norm y₀
      ((2 * r * Real.exp (2 * r * s)) • z s + Real.exp (2 * r * s) • g s)
    have hn : ‖(2 * r * Real.exp (2 * r * s)) • z s + Real.exp (2 * r * s) • g s‖ ≤
        (|2 * r| * Mexp) * (C * t) + Mexp * C := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le s hs) (abs_nonneg _))
          (hz_Ioc s hs) (norm_nonneg _) (by positivity)
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (hexp_le s hs) (hC s) (norm_nonneg _) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hn (norm_nonneg y₀))) two_pos.le).trans_eq (by ring)
  have hint_c1 : IntervalIntegrable
      (fun s : ℝ ↦ 2 * Real.exp (2 * r * s) * inner ℝ (z s) (g s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine integrableOn_Ioc_of_bdd
      (((stronglyMeasurable_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).stronglyMeasurable)).mul
        (Continuous.stronglyMeasurable continuous_inner |>.comp_measurable
          (hz_cont.measurable.prodMk hg_sm.measurable))))
      (C := 2 * Mexp * ((C * t) * C)) fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
    have hcs : |inner ℝ (z s) (g s)| ≤ (C * t) * C :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hz_Ioc s hs) (hC s) (norm_nonneg _) (by positivity))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le s hs) two_pos.le)
      hcs (abs_nonneg _) (by positivity)
  have hint_c2 : IntervalIntegrable
      (fun s : ℝ ↦ 2 * r * Real.exp (2 * r * s) * ‖z s‖ ^ 2) volume 0 t :=
    ((hsc_cont.mul (hz_cont.norm.pow 2))).intervalIntegrable 0 t
  have hcongr : (∫ s in (0 : ℝ)..t,
      Real.exp (2 * r * s) * (2 * r * ‖y s‖ ^ 2 + 2 * inner ℝ (y s) (g s))) =
      ∫ s in (0 : ℝ)..t,
        ((2 * r * Real.exp (2 * r * s) * ‖y₀‖ ^ 2) +
          2 * inner ℝ y₀ ((2 * r * Real.exp (2 * r * s)) • z s + Real.exp (2 * r * s) • g s)) +
          (2 * Real.exp (2 * r * s) * inner ℝ (z s) (g s) +
            2 * r * Real.exp (2 * r * s) * ‖z s‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hy s hs.1.le, norm_add_sq_real, inner_add_left, inner_add_right, inner_smul_right,
      inner_smul_right]
    dsimp only [z]; ring
  rw [hcongr, intervalIntegral.integral_add (hint_a.add hint_b) (hint_c1.add hint_c2),
    intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_add hint_c1 hint_c2]
  have hval_a : (∫ s in (0 : ℝ)..t, 2 * r * Real.exp (2 * r * s) * ‖y₀‖ ^ 2) =
      (Real.exp (2 * r * t) - 1) * ‖y₀‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_exp_mul_deriv_interval r 0 t ht]; simp
  have hint_inner_z : IntervalIntegrable
      (fun s : ℝ ↦ (2 * r * Real.exp (2 * r * s)) • z s + Real.exp (2 * r * s) • g s)
      volume 0 t := by
    refine ((hsc_cont.smul hz_cont).intervalIntegrable 0 t).add ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine integrableOn_Ioc_of_bdd
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).stronglyMeasurable.smul hg_sm)
      (C := Mexp * C) fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hexp_le s hs) (hC s) (norm_nonneg _) (Real.exp_pos _).le
  have hval_b : (∫ s in (0 : ℝ)..t,
      2 * inner ℝ y₀ ((2 * r * Real.exp (2 * r * s)) • z s + Real.exp (2 * r * s) • g s)) =
      2 * Real.exp (2 * r * t) * inner ℝ y₀ (z t) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht,
      integral_inner hint_inner_z.1, ← intervalIntegral.integral_of_le ht,
      integral_exp_mul_smul_sub hg_sm hC r t ht, inner_smul_right]
    ring
  have hval_c := integral_exp_mul_norm_sub_sq hg_sm hC r t ht
  rw [hval_a, hval_b, hval_c, hy t ht, norm_add_sq_real]
  dsimp only [z]; ring

end ChainRule

/-! ### Global existence for globally Lipschitz drifts via Banach contraction -/

section LipschitzExistence

variable {n : ℕ} {r : ℝ}

private lemma isLocalLipschitzDrift_of_lipschitz {f : ExpCadlagPath n r → Euc n} {L : ℝ≥0}
    (hf_lip : ∀ φ ψ : ExpCadlagPath n r, ‖f φ - f ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖) :
    IsLocalLipschitzDrift r f := fun _ _ ↦
  ⟨(L : ℝ) ^ 2, sq_nonneg _, fun φ ψ _ _ ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf_lip φ ψ) 2⟩

private noncomputable def extStepPath {δ : ℝ≥0} (u : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n))
    (w : ℝ≥0 → Euc n) (t : ℝ≥0) : Euc n :=
  u ⟨min (t : ℝ) (δ : ℝ), ⟨le_min t.2 δ.2, min_le_right _ _⟩⟩ + w t

private lemma isCadlag_extStepPath {δ : ℝ≥0} (u : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n))
    {w : ℝ≥0 → Euc n} (hw : IsCadlag w) : IsCadlag (extStepPath u w) := by
  have hc : Continuous fun t : ℝ≥0 ↦
      u ⟨min (t : ℝ) (δ : ℝ), ⟨le_min t.2 δ.2, min_le_right _ _⟩⟩ :=
    u.continuous.comp ((NNReal.continuous_coe.min continuous_const).subtype_mk _)
  exact hc.isCadlag.add hw

private lemma extStepPath_zero {δ : ℝ≥0} (u : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n))
    {w : ℝ≥0 → Euc n} (hw0 : w 0 = 0) :
    extStepPath u w 0 = u ⟨0, ⟨le_rfl, δ.2⟩⟩ := by
  dsimp only [extStepPath]; rw [hw0, add_zero]
  congr 1; ext; simp

private lemma extStepPath_of_le {δ : ℝ≥0} (u : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n))
    (w : ℝ≥0 → Euc n) {t : ℝ≥0} (ht : t ≤ δ) :
    extStepPath u w t = u ⟨(t : ℝ), ⟨t.2, NNReal.coe_le_coe.mpr ht⟩⟩ + w t := by
  dsimp only [extStepPath]; congr 2; ext; simp [min_eq_left (NNReal.coe_le_coe.mpr ht)]

private noncomputable def stepFun {n : ℕ} {r : ℝ} (f : ExpCadlagPath n r → Euc n)
    (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) {δ : ℝ≥0}
    (u : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n)) (t : Set.Icc (0 : ℝ) (δ : ℝ)) : Euc n :=
  ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ +
    ∫ s in (0 : ℝ)..t.1, f (segment ξ (extStepPath u w) s.toNNReal)

private lemma continuous_stepFun (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (ξ : ExpCadlagPath n r) {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0)
    {δ : ℝ≥0} (u : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n))
    (hu0 : u ⟨0, ⟨le_rfl, δ.2⟩⟩ = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩) :
    Continuous (stepFun f ξ w u) := by
  have hyu : IsCadlag (extStepPath u w) := isCadlag_extStepPath u hw
  have hyu0 : extStepPath u w 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ :=
    (extStepPath_zero u hw0).trans hu0
  obtain ⟨_, C, _, _, _, hC⟩ := bddAbove_norm_drift_segment hr hf ξ hyu hyu0 δ
  refine continuous_const.add ?_
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun t' ht' ↦ ?_⟩
  have h1 := intervalIntegrable_drift_segment hr hf hf_meas ξ hyu hyu0 δ
  have hsub : (∫ s in (0 : ℝ)..t'.1, f (segment ξ (extStepPath u w) s.toNNReal)) -
      (∫ s in (0 : ℝ)..t.1, f (segment ξ (extStepPath u w) s.toNNReal)) =
      ∫ s in t.1..t'.1, f (segment ξ (extStepPath u w) s.toNNReal) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h1.mono_set (by
        rw [Set.uIcc_of_le t.2.1, Set.uIcc_of_le (show (0 : ℝ) ≤ (δ : ℝ) from δ.2)]
        exact Set.Icc_subset_Icc le_rfl t.2.2))
      (h1.mono_set (by
        rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (δ : ℝ) from δ.2)]
        exact Set.uIcc_subset_Icc ⟨t.2.1, t.2.2⟩ ⟨t'.2.1, t'.2.2⟩))]
    abel
  rw [dist_eq_norm, hsub]
  have hnorm_le : ‖∫ s in t.1..t'.1, f (segment ξ (extStepPath u w) s.toNNReal)‖ ≤
      C * |t'.1 - t.1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_le : s ≤ (δ : ℝ) := by
      rcases le_total t.1 t'.1 with hle | hle
      · rw [Set.uIoc_of_le hle] at hs; exact hs.2.trans t'.2.2
      · rw [Set.uIoc_comm, Set.uIoc_of_le hle] at hs; exact hs.2.trans t.2.2
    exact hC s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs_le)
  rw [Subtype.dist_eq, Real.dist_eq] at ht'
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero_le)
  calc ‖∫ s in t.1..t'.1, f (segment ξ (extStepPath u w) s.toNNReal)‖
      ≤ C * |t'.1 - t.1| := hnorm_le
    _ ≤ (C + 1) * |t'.1 - t.1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ht' (by positivity)
    _ = ε := by field_simp [show C + 1 ≠ 0 by positivity]

private lemma dist_stepFun_le (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf_meas : Measurable[cylindricalMeasurableSpace n r] f) {L : ℝ≥0}
    (hf_lip : ∀ φ ψ : ExpCadlagPath n r, ‖f φ - f ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖)
    (ξ : ExpCadlagPath n r) {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0)
    {δ : ℝ≥0} (hrδ : r * (δ : ℝ) ≤ 1)
    (hLδ : ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ) ≤ 1 / 2)
    (u v : C(Set.Icc (0 : ℝ) (δ : ℝ), Euc n))
    (hu0 : u ⟨0, ⟨le_rfl, δ.2⟩⟩ = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩)
    (hv0 : v ⟨0, ⟨le_rfl, δ.2⟩⟩ = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩)
    (t : Set.Icc (0 : ℝ) (δ : ℝ)) :
    dist (stepFun f ξ w u t) (stepFun f ξ w v t) ≤ (1 / 2 : ℝ) * dist u v := by
  have hf_loc := isLocalLipschitzDrift_of_lipschitz (r := r) hf_lip
  have hyu : IsCadlag (extStepPath u w) := isCadlag_extStepPath u hw
  have hyv : IsCadlag (extStepPath v w) := isCadlag_extStepPath v hw
  have hyu0 : extStepPath u w 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ :=
    (extStepPath_zero u hw0).trans hu0
  have hyv0 : extStepPath v w 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ :=
    (extStepPath_zero v hw0).trans hv0
  have hint_u : IntervalIntegrable
      (fun s : ℝ ↦ f (segment ξ (extStepPath u w) s.toNNReal)) volume 0 t.1 := by
    simpa [Real.coe_toNNReal t.1 t.2.1] using
      intervalIntegrable_drift_segment hr hf_loc hf_meas ξ hyu hyu0 t.1.toNNReal
  have hint_v : IntervalIntegrable
      (fun s : ℝ ↦ f (segment ξ (extStepPath v w) s.toNNReal)) volume 0 t.1 := by
    simpa [Real.coe_toNNReal t.1 t.2.1] using
      intervalIntegrable_drift_segment hr hf_loc hf_meas ξ hyv hyv0 t.1.toNNReal
  have hdiff : stepFun f ξ w u t - stepFun f ξ w v t =
      ∫ s in (0 : ℝ)..t.1,
        (f (segment ξ (extStepPath u w) s.toNNReal) -
          f (segment ξ (extStepPath v w) s.toNNReal)) := by
    dsimp only [stepFun]
    rw [intervalIntegral.integral_sub hint_u hint_v]
    abel
  rw [dist_eq_norm, hdiff]
  have hseg_bound : ∀ s ∈ Set.Ioc (0 : ℝ) t.1,
      ‖f (segment ξ (extStepPath u w) s.toNNReal) -
        f (segment ξ (extStepPath v w) s.toNNReal)‖ ≤
        ((L : ℝ) * Real.exp 1) * dist u v := fun s hs ↦ by
    have hsq := norm_segment_sub_sq_le hyu hyv hyu0 hyv0 s.toNNReal
    have hexp1 : Real.exp (-2 * r * (s.toNNReal : ℝ)) ≤ 1 := by
      have hnonneg : 0 ≤ r * (s.toNNReal : ℝ) := mul_nonneg hr.le s.toNNReal.2
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hs_le_δ : (s.toNNReal : ℝ) ≤ (δ : ℝ) := by
      rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.trans t.2.2
    have hsup : sSup ((fun q : ℝ≥0 ↦ Real.exp (2 * r * (q : ℝ)) *
        ‖extStepPath u w q - extStepPath v w q‖ ^ 2) '' Set.Icc 0 s.toNNReal) ≤
        (Real.exp 1 * dist u v) ^ 2 := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, s.toNNReal.2⟩, rfl⟩⟩ ?_
      rintro _ ⟨q, hq, rfl⟩
      have hq_le : (q : ℝ) ≤ (δ : ℝ) := (NNReal.coe_le_coe.mpr hq.2).trans hs_le_δ
      have hexp_q : Real.exp (2 * r * (q : ℝ)) ≤ Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h2rq : 2 * r * (q : ℝ) ≤ 2 * r * (δ : ℝ) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
        have h2rδ : 2 * r * (δ : ℝ) ≤ ↑(2 : ℕ) * 1 := by
          norm_num; linarith
        exact h2rq.trans h2rδ
      have hdiff_q : ‖extStepPath u w q - extStepPath v w q‖ ≤ dist u v := by
        have heq : extStepPath u w q - extStepPath v w q =
            u ⟨min (q : ℝ) (δ : ℝ), ⟨le_min q.2 δ.2, min_le_right _ _⟩⟩ -
              v ⟨min (q : ℝ) (δ : ℝ), ⟨le_min q.2 δ.2, min_le_right _ _⟩⟩ := by
          dsimp only [extStepPath]; abel
        rw [heq, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      rw [mul_pow]
      exact mul_le_mul hexp_q (pow_le_pow_left₀ (norm_nonneg _) hdiff_q 2)
        (sq_nonneg _) (sq_nonneg _)
    have hseg_norm : ‖segment ξ (extStepPath u w) s.toNNReal -
        segment ξ (extStepPath v w) s.toNNReal‖ ≤ Real.exp 1 * dist u v := by
      have hprod : ‖segment ξ (extStepPath u w) s.toNNReal -
          segment ξ (extStepPath v w) s.toNNReal‖ ^ 2 ≤ (Real.exp 1 * dist u v) ^ 2 := by
        calc ‖segment ξ (extStepPath u w) s.toNNReal -
                segment ξ (extStepPath v w) s.toNNReal‖ ^ 2
            ≤ Real.exp (-2 * r * (s.toNNReal : ℝ)) * (Real.exp 1 * dist u v) ^ 2 :=
              hsq.trans (mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le)
          _ ≤ 1 * (Real.exp 1 * dist u v) ^ 2 :=
              mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
          _ = (Real.exp 1 * dist u v) ^ 2 := one_mul _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hprod
    calc ‖f (segment ξ (extStepPath u w) s.toNNReal) -
            f (segment ξ (extStepPath v w) s.toNNReal)‖
        ≤ (L : ℝ) * ‖segment ξ (extStepPath u w) s.toNNReal -
            segment ξ (extStepPath v w) s.toNNReal‖ := hf_lip _ _
      _ ≤ (L : ℝ) * (Real.exp 1 * dist u v) :=
          mul_le_mul_of_nonneg_left hseg_norm L.2
      _ = ((L : ℝ) * Real.exp 1) * dist u v := by ring
  have hseg_bound' : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
      ‖f (segment ξ (extStepPath u w) s.toNNReal) -
        f (segment ξ (extStepPath v w) s.toNNReal)‖ ≤
        ((L : ℝ) * Real.exp 1) * dist u v := by
    rwa [Set.uIoc_of_le t.2.1]
  calc ‖∫ s in (0 : ℝ)..t.1,
          (f (segment ξ (extStepPath u w) s.toNNReal) -
            f (segment ξ (extStepPath v w) s.toNNReal))‖
      ≤ (((L : ℝ) * Real.exp 1) * dist u v) * |t.1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hseg_bound'
    _ = ((L : ℝ) * Real.exp 1 * t.1) * dist u v := by
        rw [sub_zero, abs_of_nonneg t.2.1]; ring
    _ ≤ (((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ)) * dist u v := by
        have h1 : (L : ℝ) * Real.exp 1 * t.1 ≤ ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
            t.2.2 t.2.1 (by positivity)
        exact mul_le_mul_of_nonneg_right h1 dist_nonneg
    _ ≤ (1 / 2 : ℝ) * dist u v :=
        mul_le_mul_of_nonneg_right hLδ dist_nonneg

private lemma exists_forcedDelaySol_step (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf_meas : Measurable[cylindricalMeasurableSpace n r] f) {L : ℝ≥0}
    (hf_lip : ∀ φ ψ : ExpCadlagPath n r, ‖f φ - f ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖)
    (ξ : ExpCadlagPath n r) {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0)
    {δ : ℝ≥0} (hrδ : r * (δ : ℝ) ≤ 1)
    (hLδ : ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ) ≤ 1 / 2) :
    ∃ y : ℝ≥0 → Euc n, IsCadlag y ∧ y 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ ∧
      ∀ t ≤ δ, y t = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ +
        (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y s.toNNReal)) + w t := by
  have hf_loc := isLocalLipschitzDrift_of_lipschitz (r := r) hf_lip
  let I := Set.Icc (0 : ℝ) (δ : ℝ)
  let t₀ : I := ⟨0, ⟨le_rfl, δ.2⟩⟩
  let E₀ := {u : C(I, Euc n) // u t₀ = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩}
  have hE₀_closed : IsClosed {u : C(I, Euc n) | u t₀ = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩} :=
    isClosed_eq (continuous_eval_const t₀) continuous_const
  have : CompleteSpace E₀ := hE₀_closed.completeSpace_coe
  let Φ : E₀ → E₀ := fun u ↦
    ⟨⟨stepFun f ξ w u.1, continuous_stepFun hr hf_loc hf_meas ξ hw hw0 u.1 u.2⟩, by
      simp [stepFun, t₀]⟩
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]
    exact fun t ↦ dist_stepFun_le hr hf_meas hf_lip ξ hw hw0 hrδ hLδ u.1 v.1 u.2 v.2 t
  let u₀ : E₀ := ⟨ContinuousMap.const I (ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩), rfl⟩
  obtain ⟨uStar, huStar_fix, -⟩ := hcontract.exists_fixedPoint u₀ (edist_ne_top _ _)
  have huStar_eq : stepFun f ξ w uStar.1 = ⇑uStar.1 :=
    congrArg (fun g : E₀ ↦ ⇑g.1) huStar_fix
  refine ⟨extStepPath uStar.1 w, isCadlag_extStepPath uStar.1 hw,
    (extStepPath_zero uStar.1 hw0).trans uStar.2, fun t ht ↦ ?_⟩
  have hfix_t : stepFun f ξ w uStar.1 ⟨(t : ℝ), ⟨t.2, NNReal.coe_le_coe.mpr ht⟩⟩ =
      uStar.1 ⟨(t : ℝ), ⟨t.2, NNReal.coe_le_coe.mpr ht⟩⟩ :=
    congrFun huStar_eq ⟨(t : ℝ), ⟨t.2, NNReal.coe_le_coe.mpr ht⟩⟩
  rw [extStepPath_of_le uStar.1 w ht, ← hfix_t]
  rfl

private noncomputable def glueStepPath (T : ℝ≥0) (y₁ y₂ : ℝ≥0 → Euc n) (t : ℝ≥0) : Euc n :=
  if h : t ≤ T then y₁ t
  else y₂ ⟨(t : ℝ) - (T : ℝ), sub_nonneg.mpr (NNReal.coe_le_coe.mpr (not_le.mp h).le)⟩

private lemma glueStepPath_of_le {T : ℝ≥0} (y₁ y₂ : ℝ≥0 → Euc n) {t : ℝ≥0} (ht : t ≤ T) :
    glueStepPath T y₁ y₂ t = y₁ t := by simp [glueStepPath, ht]

private lemma glueStepPath_of_ge {T : ℝ≥0} {y₁ y₂ : ℝ≥0 → Euc n} (hmatch : y₂ 0 = y₁ T)
    (s : ℝ≥0) : glueStepPath T y₁ y₂ (T + s) = y₂ s := by
  by_cases hs : s = 0
  · subst hs; simp [glueStepPath, hmatch]
  · have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    have hgt : ¬(T + s ≤ T) :=
      not_le.mpr (NNReal.coe_lt_coe.mp (lt_add_of_pos_right (T : ℝ) hs_pos))
    dsimp only [glueStepPath]
    split_ifs
    congr 1; ext; change ((T + s : ℝ≥0) : ℝ) - (T : ℝ) = (s : ℝ); simp [NNReal.coe_add]

private lemma isCadlag_glueStepPath {T : ℝ≥0} {y₁ y₂ : ℝ≥0 → Euc n}
    (hy₁ : IsCadlag y₁) (hy₂ : IsCadlag y₂) (hmatch : y₂ 0 = y₁ T) :
    IsCadlag (glueStepPath T y₁ y₂) where
  isRightContinuous t := by
    rcases lt_or_ge t T with hlt | hge
    · rw [ContinuousWithinAt, glueStepPath_of_le y₁ y₂ hlt.le]
      exact (hy₁.isRightContinuous t).congr'
        (Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun s hs ↦
          (glueStepPath_of_le y₁ y₂ hs.le).symm)
    · let s₀ : ℝ≥0 := ⟨(t : ℝ) - (T : ℝ), sub_nonneg.mpr (NNReal.coe_le_coe.mpr hge)⟩
      have ht_eq : T + s₀ = t := Subtype.ext (add_sub_cancel (T : ℝ) (t : ℝ))
      rw [ContinuousWithinAt, ← ht_eq, glueStepPath_of_ge hmatch s₀]
      let shift : ℝ≥0 → ℝ≥0 := fun u ↦ ⟨max 0 ((u : ℝ) - (T : ℝ)), le_max_left _ _⟩
      have hshift_cont : Continuous shift :=
        (continuous_const.max (NNReal.continuous_coe.sub continuous_const)).subtype_mk _
      have hshift_s₀ : shift (T + s₀) = s₀ := Subtype.ext (by simp [shift])
      have hcomp := (hy₂.isRightContinuous s₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within shift
          (hshift_s₀ ▸ hshift_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Eventually.mono self_mem_nhdsWithin fun u hu ↦ by
            change T + s₀ < u at hu
            rw [← NNReal.coe_lt_coe] at hu
            change (s₀ : ℝ) < max 0 ((u : ℝ) - (T : ℝ))
            have : (T : ℝ) + (s₀ : ℝ) < (u : ℝ) := hu
            exact lt_max_of_lt_right (by linarith)))
      exact hcomp.congr' (Eventually.mono self_mem_nhdsWithin fun u hu ↦ by
        change T + s₀ < u at hu
        have hge_u : T ≤ u := (ht_eq ▸ hge).trans hu.le
        have hu_eq : T + shift u = u := Subtype.ext (by
          change (T : ℝ) + max 0 ((u : ℝ) - (T : ℝ)) = (u : ℝ)
          rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hge_u))]; ring)
        calc (y₂ ∘ shift) u = y₂ (shift u) := rfl
          _ = glueStepPath T y₁ y₂ (T + shift u) := (glueStepPath_of_ge hmatch (shift u)).symm
          _ = glueStepPath T y₁ y₂ u := by rw [hu_eq])
  tendsto_nhdsLT t := by
    rcases le_or_gt t T with hle | hgt
    · obtain ⟨l, hl⟩ := hy₁.tendsto_nhdsLT t
      refine ⟨l, hl.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦
        (glueStepPath_of_le y₁ y₂ (hs.le.trans hle)).symm)⟩
    · let s₀ : ℝ≥0 := ⟨(t : ℝ) - (T : ℝ), sub_nonneg.mpr (NNReal.coe_le_coe.mpr hgt.le)⟩
      have hs₀_pos : 0 < s₀ := by
        rw [← NNReal.coe_lt_coe]; exact sub_pos.mpr (NNReal.coe_lt_coe.mpr hgt)
      obtain ⟨l, hl⟩ := hy₂.tendsto_nhdsLT s₀
      let shift : ℝ≥0 → ℝ≥0 := fun u ↦ ⟨max 0 ((u : ℝ) - (T : ℝ)), le_max_left _ _⟩
      have hshift_cont : Continuous shift :=
        (continuous_const.max (NNReal.continuous_coe.sub continuous_const)).subtype_mk _
      have hshift_t : shift t = s₀ := Subtype.ext (by
        dsimp only [shift, s₀]
        exact max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hgt.le)))
      refine ⟨l, (hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within shift
        (hshift_t ▸ hshift_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.mono self_mem_nhdsWithin fun u hu ↦ by
          change u < t at hu
          rw [← NNReal.coe_lt_coe] at hu
          change max 0 ((u : ℝ) - (T : ℝ)) < (s₀ : ℝ)
          exact max_lt hs₀_pos (sub_lt_sub_right hu (T : ℝ))))).congr'
        (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun u hu ↦ by
          change T < u at hu
          have hu_eq : T + shift u = u := Subtype.ext (by
            change (T : ℝ) + max 0 ((u : ℝ) - (T : ℝ)) = (u : ℝ)
            rw [max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.le))]; ring)
          calc (y₂ ∘ shift) u = y₂ (shift u) := rfl
            _ = glueStepPath T y₁ y₂ (T + shift u) := (glueStepPath_of_ge hmatch (shift u)).symm
            _ = glueStepPath T y₁ y₂ u := by rw [hu_eq])⟩

private lemma segment_glueStepPath (ξ : ExpCadlagPath n r) {T : ℝ≥0} {y₁ y₂ : ℝ≥0 → Euc n}
    (hy₁ : IsCadlag y₁) (hy₂ : IsCadlag y₂) (hy₁0 : y₁ 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩)
    (hmatch : y₂ 0 = y₁ T) (s : ℝ≥0) :
    segment (segment ξ y₁ T) y₂ s = segment ξ (glueStepPath T y₁ y₂) (T + s) := by
  have hy_glue := isCadlag_glueStepPath hy₁ hy₂ hmatch
  have hy_glue0 : glueStepPath T y₁ y₂ 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ := by
    rw [glueStepPath_of_le y₁ y₂ zero_le, hy₁0]
  have hsegT0 : y₂ 0 = segment ξ y₁ T ⟨0, Set.mem_Iic.mpr le_rfl⟩ := by
    rw [hmatch, segment_apply hy₁ hy₁0 T ⟨0, Set.mem_Iic.mpr le_rfl⟩, add_zero,
      splicePath_of_nonneg ξ hy₁0 (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
    rfl
  refine ExpCadlagPath.ext fun θ ↦ ?_
  rw [segment_apply hy₂ hsegT0 s θ, segment_apply hy_glue hy_glue0 (T + s) θ, NNReal.coe_add]
  by_cases hle : (T : ℝ) + (s : ℝ) + (θ : ℝ) ≤ 0
  · have hsθ : (s : ℝ) + (θ : ℝ) ≤ 0 := by
      have hT : (0 : ℝ) ≤ (T : ℝ) := T.2; linarith
    have hT_sθ : (T : ℝ) + ((s : ℝ) + (θ : ℝ)) ≤ 0 := by linarith
    rw [splicePath_of_nonpos _ _ hsθ, splicePath_of_nonpos _ _ hle,
      segment_apply hy₁ hy₁0 T ⟨(s : ℝ) + (θ : ℝ), Set.mem_Iic.mpr hsθ⟩,
      splicePath_of_nonpos _ _ hT_sθ]
    congr 1; ext; dsimp only; ring
  · have hpos := not_le.mp hle
    rw [splicePath_of_pos _ _ hpos]
    by_cases hleT : (T : ℝ) + (s : ℝ) + (θ : ℝ) ≤ (T : ℝ)
    · have hsθ : (s : ℝ) + (θ : ℝ) ≤ 0 := by linarith
      have hpos' : 0 < (T : ℝ) + ((s : ℝ) + (θ : ℝ)) := by linarith
      rw [splicePath_of_nonpos _ _ hsθ,
        segment_apply hy₁ hy₁0 T ⟨(s : ℝ) + (θ : ℝ), Set.mem_Iic.mpr hsθ⟩,
        splicePath_of_pos _ _ hpos']
      have hle_nn : (⟨(T : ℝ) + (s : ℝ) + (θ : ℝ), hpos.le⟩ : ℝ≥0) ≤ T :=
        Subtype.coe_le_coe.mp (show ((⟨(T : ℝ) + (s : ℝ) + (θ : ℝ), hpos.le⟩ : ℝ≥0) : ℝ) ≤ (T : ℝ)
          from hleT)
      rw [glueStepPath_of_le y₁ y₂ hle_nn]
      congr 1; ext; change (T : ℝ) + ((s : ℝ) + (θ : ℝ)) = (T : ℝ) + (s : ℝ) + (θ : ℝ); ring
    · have hsθ_pos : 0 < (s : ℝ) + (θ : ℝ) := by linarith
      rw [splicePath_of_pos _ _ hsθ_pos]
      have hgtT : ¬((⟨(T : ℝ) + (s : ℝ) + (θ : ℝ), hpos.le⟩ : ℝ≥0) ≤ T) :=
        not_le.mpr (Subtype.coe_lt_coe.mp (not_le.mp hleT))
      dsimp only [glueStepPath]
      split_ifs with h
      · exact absurd h hgtT
      · congr 1; ext
        change (s : ℝ) + (θ : ℝ) = ((T : ℝ) + (s : ℝ) + (θ : ℝ)) - (T : ℝ)
        ring

private lemma glueStepSol (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (ξ : ExpCadlagPath n r) {w : ℝ≥0 → Euc n} (hw0 : w 0 = 0) {T δ : ℝ≥0}
    {y₁ y₂ : ℝ≥0 → Euc n} (hy₁ : IsCadlag y₁) (hy₂ : IsCadlag y₂)
    (hsol₁ : ∀ t ≤ T, y₁ t = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ +
      (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y₁ s.toNNReal)) + w t)
    (hsol₂ : ∀ s ≤ δ, y₂ s = segment ξ y₁ T ⟨0, Set.mem_Iic.mpr le_rfl⟩ +
      (∫ u in (0 : ℝ)..(s : ℝ),
        f (segment (segment ξ y₁ T) y₂ u.toNNReal)) + (w (T + s) - w T)) :
    let y := glueStepPath T y₁ y₂
    IsCadlag y ∧ (∀ t ≤ T, y t = y₁ t) ∧
      ∀ t ≤ T + δ, y t = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ +
        (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y s.toNNReal)) + w t := by
  have hy₁0 : y₁ 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ := by
    have h0 := hsol₁ 0 zero_le
    simpa [hw0] using h0
  have hsegT0 : segment ξ y₁ T ⟨0, Set.mem_Iic.mpr le_rfl⟩ = y₁ T := by
    rw [segment_apply hy₁ hy₁0 T ⟨0, Set.mem_Iic.mpr le_rfl⟩, add_zero,
      splicePath_of_nonneg ξ hy₁0 (show (0 : ℝ) ≤ (T : ℝ) from T.2)]
    rfl
  have hmatch : y₂ 0 = y₁ T := by
    have h0 := hsol₂ 0 zero_le
    simpa [hsegT0] using h0
  let y := glueStepPath T y₁ y₂
  have hy_cad : IsCadlag y := isCadlag_glueStepPath hy₁ hy₂ hmatch
  have hy0 : y 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ := (glueStepPath_of_le y₁ y₂ zero_le).trans hy₁0
  have hseg_eq1 : ∀ s ≤ T, segment ξ y s = segment ξ y₁ s := fun s hs ↦ by
    refine ExpCadlagPath.ext fun θ ↦ ?_
    rw [segment_apply hy_cad hy0 s θ, segment_apply hy₁ hy₁0 s θ]
    by_cases hle : (s : ℝ) + (θ : ℝ) ≤ 0
    · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
    · have hpos := not_le.mp hle
      rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
      refine glueStepPath_of_le y₁ y₂ (Subtype.coe_le_coe.mp ?_)
      change (s : ℝ) + (θ : ℝ) ≤ (T : ℝ)
      exact (by linarith [show (θ : ℝ) ≤ 0 from θ.2] : (s : ℝ) + (θ : ℝ) ≤ (s : ℝ)).trans
        (NNReal.coe_le_coe.mpr hs)
  refine ⟨hy_cad, fun t ht ↦ glueStepPath_of_le y₁ y₂ ht, fun t ht ↦ ?_⟩
  rcases le_or_gt t T with htT | hgtT
  · rw [glueStepPath_of_le y₁ y₂ htT, hsol₁ t htT]
    congr 2
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : s.toNNReal ≤ T :=
      Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr htT))
    rw [hseg_eq1 s.toNNReal hsT]
  · let s₀ : ℝ≥0 := ⟨(t : ℝ) - (T : ℝ), sub_nonneg.mpr (NNReal.coe_le_coe.mpr hgtT.le)⟩
    have hs₀_le : s₀ ≤ δ := by
      rw [← NNReal.coe_le_coe]
      have : (t : ℝ) ≤ (T : ℝ) + (δ : ℝ) := ht
      change (t : ℝ) - (T : ℝ) ≤ (δ : ℝ); linarith
    have ht_eq : T + s₀ = t := Subtype.ext (add_sub_cancel (T : ℝ) (t : ℝ))
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
    have hTd0 : (0 : ℝ) ≤ ((T + δ : ℝ≥0) : ℝ) := (T + δ).2
    have hsplit_int : (∫ u in (0 : ℝ)..(t : ℝ), f (segment ξ y u.toNNReal)) =
        (∫ u in (0 : ℝ)..(T : ℝ), f (segment ξ y₁ u.toNNReal)) +
          ∫ u in (0 : ℝ)..(s₀ : ℝ), f (segment (segment ξ y₁ T) y₂ u.toNNReal) := by
      have hint_T := intervalIntegrable_drift_segment hr hf hf_meas ξ hy_cad hy0 (T + δ)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_T.mono_set (by
          rw [Set.uIcc_of_le hT0, Set.uIcc_of_le hTd0]
          exact Set.Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr le_self_add)))
        (hint_T.mono_set (by
          rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hgtT.le), Set.uIcc_of_le hTd0]
          exact Set.Icc_subset_Icc hT0 (NNReal.coe_le_coe.mpr ht)))]
      congr 1
      · rw [intervalIntegral.integral_of_le hT0, intervalIntegral.integral_of_le hT0]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        rw [hseg_eq1 u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2)]
      · have hcomp := intervalIntegral.integral_comp_add_left
          (fun v : ℝ ↦ f (segment ξ y v.toNNReal)) (T : ℝ) (a := 0) (b := (s₀ : ℝ))
        have hTb : (T : ℝ) + (s₀ : ℝ) = (t : ℝ) := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) ht_eq
        rw [add_zero, hTb] at hcomp
        have hs₀0 : (0 : ℝ) ≤ (s₀ : ℝ) := s₀.2
        rw [← hcomp, intervalIntegral.integral_of_le hs₀0, intervalIntegral.integral_of_le hs₀0]
        refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
        have hnn : ((T : ℝ) + v).toNNReal = T + v.toNNReal := by
          ext; simp [Real.coe_toNNReal _ (add_nonneg hT0 hv.1.le),
            Real.coe_toNNReal _ hv.1.le]
        rw [hnn, segment_glueStepPath ξ hy₁ hy₂ hy₁0 hmatch v.toNNReal]
    rw [← ht_eq, glueStepPath_of_ge hmatch s₀, hsol₂ s₀ hs₀_le, hsegT0, hsol₁ T le_rfl,
      ht_eq, hsplit_int]
    abel

/-- **Global existence for globally Lipschitz drifts**: for every globally Lipschitz,
cylindrically measurable drift `f`, initial history $\xi \in D_r$, and càdlàg forcing $w$ with
$w(0) = 0$, there exists a global càdlàg pathwise integral solution `IsForcedDelaySol f ξ w y`. -/
theorem exists_forcedDelaySol_of_lipschitz (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf_meas : Measurable[cylindricalMeasurableSpace n r] f) {L : ℝ≥0}
    (hf_lip : ∀ φ ψ : ExpCadlagPath n r, ‖f φ - f ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖)
    (ξ : ExpCadlagPath n r) {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) :
    ∃ y : ℝ≥0 → Euc n, IsForcedDelaySol f ξ w y := by
  have hf_loc := isLocalLipschitzDrift_of_lipschitz (r := r) hf_lip
  let δ_real : ℝ := min (1 / r) (1 / (2 * ((L : ℝ) + 1) * Real.exp 1))
  have hδ_pos_r : 0 < δ_real := lt_min (one_div_pos.mpr hr) (by positivity)
  let δ : ℝ≥0 := ⟨δ_real, hδ_pos_r.le⟩
  have hδ_pos : 0 < δ := hδ_pos_r
  have hrδ : r * (δ : ℝ) ≤ 1 := by
    have h1 : (δ : ℝ) ≤ 1 / r := min_le_left _ _
    calc r * (δ : ℝ) ≤ r * (1 / r) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = 1 := mul_one_div_cancel hr.ne'
  have hLδ : ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ) ≤ 1 / 2 := by
    have h1 : (δ : ℝ) ≤ 1 / (2 * ((L : ℝ) + 1) * Real.exp 1) := min_le_right _ _
    calc ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ)
        ≤ ((L : ℝ) + 1) * Real.exp 1 * (1 / (2 * ((L : ℝ) + 1) * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos 1).ne']
  let P : ℕ → Type _ := fun k ↦
    {y : ℝ≥0 → Euc n // IsCadlag y ∧
      ∀ t ≤ k • δ, y t = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ +
        (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y s.toNNReal)) + w t}
  let p0 : P 0 := ⟨fun _ ↦ ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩, IsCadlag.const, fun t ht ↦ by
    have ht0 : t = 0 := le_antisymm (by simpa using ht) zero_le
    subst ht0; simp [hw0]⟩
  let stepP : ∀ k : ℕ, P k → P (k + 1) := fun k pk ↦
    let w_shift : ℝ≥0 → Euc n := fun s ↦ w (k • δ + s) - w (k • δ)
    have hw_shift_cad : IsCadlag w_shift :=
      (isCadlag_comp_continuous_strictMono hw (continuous_const.add continuous_id)
        (fun _ _ h ↦ add_lt_add_right h _)).sub IsCadlag.const
    have hw_shift0 : w_shift 0 = 0 := by simp [w_shift]
    let y₂ := Classical.choose (exists_forcedDelaySol_step hr hf_meas hf_lip
      (segment ξ pk.1 (k • δ)) hw_shift_cad hw_shift0 hrδ hLδ)
    have hy₂_spec := Classical.choose_spec (exists_forcedDelaySol_step hr hf_meas hf_lip
      (segment ξ pk.1 (k • δ)) hw_shift_cad hw_shift0 hrδ hLδ)
    have hgl := glueStepSol hr hf_loc hf_meas ξ hw0 pk.2.1 hy₂_spec.1 pk.2.2 hy₂_spec.2.2
    ⟨glueStepPath (k • δ) pk.1 y₂, hgl.1, succ_nsmul δ k ▸ hgl.2.2⟩
  let seq : ∀ k : ℕ, P k := Nat.rec p0 stepP
  have hstep_eq : ∀ k : ℕ, ∀ t ≤ k • δ, (seq (k + 1)).1 t = (seq k).1 t := fun k t ht ↦
    glueStepPath_of_le (seq k).1 _ ht
  have hagree : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ t ≤ k₁ • δ, (seq k₂).1 t = (seq k₁).1 t := by
    intro k₁ k₂ hk
    induction hk with
    | refl => intro _ _; rfl
    | @step m hm ih =>
      intro t ht
      have hkm : k₁ • δ ≤ m • δ := by
        rw [nsmul_eq_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) δ.2
      rw [hstep_eq m t (ht.trans hkm), ih t ht]
  let idx : ℝ≥0 → ℕ := fun t ↦ Nat.floor ((t : ℝ) / (δ : ℝ)) + 1
  have hlt_idx : ∀ t : ℝ≥0, t < idx t • δ := fun t ↦ by
    rw [← NNReal.coe_lt_coe, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    have h1 : (t : ℝ) / (δ : ℝ) < (idx t : ℝ) := by
      dsimp only [idx]; push_cast; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ (show (0 : ℝ) < (δ : ℝ) from hδ_pos)).mp h1
  let y : ℝ≥0 → Euc n := fun t ↦ (seq (idx t)).1 t
  have hy_agree : ∀ k : ℕ, ∀ t ≤ k • δ, y t = (seq k).1 t := fun k t ht ↦ by
    dsimp only [y]
    rcases le_total (idx t) k with hle | hge
    · exact (hagree (idx t) k hle t (hlt_idx t).le).symm
    · exact hagree k (idx t) hge t ht
  have hy0 : y 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ := by
    rw [hy_agree 0 0 zero_le]
    have h0 := (seq 0).2.2 0 zero_le
    simpa [hw0] using h0
  have hy_cad : IsCadlag y := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · let k := idx t
      have hopen : Set.Iio (k • δ) ∈ 𝓝 t := Iio_mem_nhds (hlt_idx t)
      exact ((seq k).2.1.isRightContinuous t).congr'
        (Eventually.mono (nhdsWithin_le_nhds hopen) fun s hs ↦ (hy_agree k s hs.le).symm)
    · let k := idx t
      have hopen : Set.Iio (k • δ) ∈ 𝓝 t := Iio_mem_nhds (hlt_idx t)
      obtain ⟨l, hl⟩ := (seq k).2.1.tendsto_nhdsLT t
      refine ⟨l, hl.congr' (Eventually.mono (nhdsWithin_le_nhds hopen) fun s hs ↦
        (hy_agree k s hs.le).symm)⟩
  refine ⟨y, hy_cad, fun t ↦ ?_⟩
  let k := idx t
  have htk : t ≤ k • δ := (hlt_idx t).le
  rw [hy_agree k t htk, (seq k).2.2 t htk]
  congr 2
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
  rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs_le : s.toNNReal ≤ k • δ :=
    (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr htk)))
  have hseg_eq : segment ξ y s.toNNReal = segment ξ (seq k).1 s.toNNReal := by
    have hseqk0 : (seq k).1 0 = ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ := by
      have h0 := (seq k).2.2 0 zero_le
      simpa [hw0] using h0
    refine ExpCadlagPath.ext fun θ ↦ ?_
    rw [segment_apply hy_cad hy0 s.toNNReal θ, segment_apply (seq k).2.1 hseqk0 s.toNNReal θ]
    by_cases hle : (s.toNNReal : ℝ) + (θ : ℝ) ≤ 0
    · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
    · have hpos := not_le.mp hle
      rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
      refine hy_agree k _ (Subtype.coe_le_coe.mp ?_)
      change (s.toNNReal : ℝ) + (θ : ℝ) ≤ ((k • δ : ℝ≥0) : ℝ)
      have hθ0 : (θ : ℝ) ≤ 0 := θ.2
      exact (by linarith : (s.toNNReal : ℝ) + (θ : ℝ) ≤ (s.toNNReal : ℝ)).trans
        (NNReal.coe_le_coe.mpr hs_le)
  rw [hseg_eq]

end LipschitzExistence

end Papers.arxiv_2509_01519
