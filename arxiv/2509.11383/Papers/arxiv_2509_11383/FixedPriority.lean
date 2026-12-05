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

public import Papers.arxiv_2509_11383.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fixed Priority Policies and Optimality in the Low-Return-Rate Regime

Formalization of fixed priority policies, global trajectory admissibility from any nonnegative
initial queue state, and Theorem `\ref{thm:opt_policy}` Part (1) ($\kappa_1 \le \kappa_2$) of
Lin (Franklin) Feng, Yue Hu, and Xu Kuang, *Prioritizing Recurrent Services* (`arXiv:2509.11383`,
2025-09-14).

## Main declarations

- `Papers.arxiv_2509_11383.fixedPriorityPolicy`: fixed priority feedback policy prioritizing a
  chosen class `i : Fin 2` and allocating maximal feasible remaining capacity to class `1 - i`.
- `Papers.arxiv_2509_11383.fixedPriorityPolicy_prioritizesClassAt`,
  `Papers.arxiv_2509_11383.fixedPriorityPolicy_isFixedPriorityPolicy`,
  `Papers.arxiv_2509_11383.fixedPriorityPolicy_mem_admissibleControlSet`: structural properties
  and admissible control membership `\eqref{eq:CU_q}`.
- `Papers.arxiv_2509_11383.exists_fixedPriorityTraj_with_times`,
  `Papers.arxiv_2509_11383.fixedPriorityPolicy_isAdmissiblePolicy`: global piecewise-smooth
  trajectory construction and admissibility from arbitrary `IsNonnegQueueState q₀`.
- `Papers.arxiv_2509_11383.holdingCost_le_of_fixedPriorityZero`,
  `Papers.arxiv_2509_11383.fixedPriorityPolicy_zero_isOptimalPolicy`: Theorem
  `\ref{thm:opt_policy}` Part (1) showing that prioritizing class `0` (class 1 in the paper)
  minimizes cumulative holding cost over every horizon `T ≥ 0` when $\kappa_0 \le \kappa_1$.

## Source correspondence

- Section 3 & Appendix A.1 (`\label{subsec:proof_opt_policy_FP}`,
  `\eqref{eq:CU_q}`): `fixedPriorityPolicy`, `fixedPriorityPolicy_prioritizesClassAt`,
  `fixedPriorityPolicy_isFixedPriorityPolicy`, `fixedPriorityPolicy_mem_admissibleControlSet`,
  `fixedPriorityPolicy_isAdmissiblePolicy`.
- Section 4 (`\label{thm:opt_policy}`, Part 1) & Appendix A.1:
  `holdingCost_le_of_fixedPriorityZero`, `fixedPriorityPolicy_zero_isOptimalPolicy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2509_11383

/-! ### 1. Fixed priority feedback policy -/

/-- Fixed priority feedback policy prioritizing class `i : Fin 2` and allocating maximal
feasible remaining capacity to class `1 - i` while respecting state nonnegativity `\eqref{eq:CU_q}`.
-/
def fixedPriorityPolicy (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  fun k ↦
    let ui := if 0 < q.1 i then 1 else min 1 (γ i * q.2 i / μ)
    if k = i then ui
    else if 0 < q.1 (1 - i) then 1 - ui
    else min (1 - ui) (γ (1 - i) * q.2 (1 - i) / μ)

lemma fixedPriorityPolicy_def (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    fixedPriorityPolicy γ μ i = fun q k ↦
      let ui := if 0 < q.1 i then 1 else min 1 (γ i * q.2 i / μ)
      if k = i then ui
      else if 0 < q.1 (1 - i) then 1 - ui
      else min (1 - ui) (γ (1 - i) * q.2 (1 - i) / μ) :=
  rfl

@[simp, grind =]
lemma fixedPriorityPolicy_apply_self (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fixedPriorityPolicy γ μ i q i =
      if 0 < q.1 i then 1 else min 1 (γ i * q.2 i / μ) := by
  simp [fixedPriorityPolicy]

@[simp, grind =]
lemma fixedPriorityPolicy_apply_other (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fixedPriorityPolicy γ μ i q (1 - i) =
      let ui := if 0 < q.1 i then 1 else min 1 (γ i * q.2 i / μ)
      if 0 < q.1 (1 - i) then 1 - ui else min (1 - ui) (γ (1 - i) * q.2 (1 - i) / μ) := by
  have hne : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
  simp [fixedPriorityPolicy, hne]

/-- Fixed priority policy `fixedPriorityPolicy γ μ i` prioritizes class `i` at every state `q`. -/
lemma fixedPriorityPolicy_prioritizesClassAt (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2)
    (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    PrioritizesClassAt γ μ (fixedPriorityPolicy γ μ i) i q := by
  rw [prioritizesClassAt_iff]
  refine ⟨fun hpos ↦ ?_, fun hzero ↦ ?_⟩
  · simp [hpos]
  · simp [hzero]

/-- `fixedPriorityPolicy γ μ i` satisfies `IsFixedPriorityPolicy γ μ`. -/
theorem fixedPriorityPolicy_isFixedPriorityPolicy (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    IsFixedPriorityPolicy γ μ (fixedPriorityPolicy γ μ i) :=
  ⟨i, fun q _ ↦ fixedPriorityPolicy_prioritizesClassAt γ μ i q⟩

/-- When `0 ≤ γ k` and `0 < μ`, `fixedPriorityPolicy γ μ i q` lies in the state-dependent
admissible control set `admissibleControlSet γ μ q` (`\eqref{eq:CU_q}`) at every nonnegative state
`q`. -/
theorem fixedPriorityPolicy_mem_admissibleControlSet {γ : Fin 2 → ℝ} {μ : ℝ}
    (hγ : ∀ k, 0 ≤ γ k) (hμ : 0 < μ) (i : Fin 2)
    {q : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq : IsNonnegQueueState q) :
    fixedPriorityPolicy γ μ i q ∈ admissibleControlSet γ μ q := by
  rw [mem_admissibleControlSet_iff]
  have hi_nn : 0 ≤ fixedPriorityPolicy γ μ i q i := by
    rw [fixedPriorityPolicy_apply_self]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (div_nonneg (mul_nonneg (hγ i) (hq i).2) hμ.le)
  have hi_le : fixedPriorityPolicy γ μ i q i ≤ 1 := by
    rw [fixedPriorityPolicy_apply_self]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hj_eq : fixedPriorityPolicy γ μ i q (1 - i) =
      if 0 < q.1 (1 - i) then 1 - fixedPriorityPolicy γ μ i q i
      else min (1 - fixedPriorityPolicy γ μ i q i) (γ (1 - i) * q.2 (1 - i) / μ) := by
    rw [fixedPriorityPolicy_apply_other, fixedPriorityPolicy_apply_self]
  have h1sub : 0 ≤ 1 - fixedPriorityPolicy γ μ i q i := sub_nonneg.2 hi_le
  have hj_nn : 0 ≤ fixedPriorityPolicy γ μ i q (1 - i) := by
    rw [hj_eq]
    split_ifs
    · exact h1sub
    · exact le_min h1sub (div_nonneg (mul_nonneg (hγ (1 - i)) (hq (1 - i)).2) hμ.le)
  have hj_le : fixedPriorityPolicy γ μ i q (1 - i) ≤ 1 - fixedPriorityPolicy γ μ i q i := by
    rw [hj_eq]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hsum : fixedPriorityPolicy γ μ i q 0 + fixedPriorityPolicy γ μ i q 1 ≤ 1 := by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with hi0 | hi1
    · have hj_le' : fixedPriorityPolicy γ μ i q 1 ≤ 1 - fixedPriorityPolicy γ μ i q 0 := by
        simpa [hi0] using hj_le
      linarith
    · have hj_le' : fixedPriorityPolicy γ μ i q 0 ≤ 1 - fixedPriorityPolicy γ μ i q 1 := by
        simpa [hi1] using hj_le
      linarith
  refine ⟨⟨fun k ↦ ?_, hsum⟩, fun k hk ↦ ?_⟩
  · fin_cases k <;> fin_cases i <;> first | exact hi_nn | exact hj_nn
  · have h_or : k = i ∨ k = 1 - i := by fin_cases k <;> fin_cases i <;> simp
    rcases h_or with rfl | rfl
    · rw [fixedPriorityPolicy_apply_self, ite_eq_right_iff.2 (fun hpos ↦
        absurd hpos (by rw [hk]; exact lt_irrefl 0))]
      have hmin : min (1 : ℝ) (γ k * q.2 k / μ) ≤ γ k * q.2 k / μ := min_le_right _ _
      rw [mul_comm μ]
      exact (le_div_iff₀ hμ).1 hmin
    · rw [hj_eq, ite_eq_right_iff.2 (fun hpos ↦ absurd hpos (by rw [hk]; exact lt_irrefl 0))]
      have hmin := min_le_right (1 - fixedPriorityPolicy γ μ i q i) (γ (1 - i) * q.2 (1 - i) / μ)
      rw [mul_comm μ]
      exact (le_div_iff₀ hμ).1 hmin

private lemma measurable_fixedPriorityPolicy (γ : Fin 2 → ℝ) (μ : ℝ) (i : Fin 2) :
    Measurable (fixedPriorityPolicy γ μ i) := by
  rw [measurable_pi_iff]
  intro k
  let ui : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ := fun q ↦
    if 0 < q.1 i then 1 else min 1 (γ i * q.2 i / μ)
  have hfst : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hsnd : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hui : Measurable ui :=
    Measurable.ite (measurableSet_lt measurable_const hfst) measurable_const
      (measurable_const.min ((hsnd.const_mul _).div_const _))
  by_cases hki : k = i
  · subst hki
    simpa [fixedPriorityPolicy, ui] using hui
  · have h_eq : (fun q ↦ fixedPriorityPolicy γ μ i q k) = fun q ↦
        if 0 < q.1 (1 - i) then 1 - ui q else min (1 - ui q) (γ (1 - i) * q.2 (1 - i) / μ) := by
      ext q
      simp [fixedPriorityPolicy, hki, ui]
    rw [h_eq]
    refine Measurable.ite
      (measurableSet_lt measurable_const ((measurable_pi_apply (1 - i)).comp measurable_fst))
      (measurable_const.sub hui)
      ((measurable_const.sub hui).min
        (((measurable_pi_apply (1 - i)).comp measurable_snd).const_mul _ |>.div_const _))

/-! ### 2. Global trajectory construction and admissibility -/

private lemma exists_first_root {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_deriv : ∀ t, HasDerivAt f (f' t) t) (hfa : 0 ≤ f a)
    (hfa_pos : f a = 0 → 0 < f' a) (hfb : f b ≤ 0) :
    ∃ τ ∈ Ioc a b, f τ = 0 ∧ (∀ t ∈ Ioo a τ, 0 < f t) ∧ f' τ ≤ 0 := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf_deriv t).continuousAt
  have hex_pos : ∃ t₀ ∈ Ioo a b, ∀ t ∈ Ioc a t₀, 0 < f t := by
    rcases eq_or_lt_of_le hfa with ha0 | ha_pos
    · have hf'a : 0 < f' a := hfa_pos ha0.symm
      have hhas := (hf_deriv a).hasDerivWithinAt (s := Ioi a)
      rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.2 le_rfl)] at hhas
      have hev : ∀ᶠ t in 𝓝[>] a, 0 < slope f a t := hhas.eventually (Ioi_mem_nhds hf'a)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let t₀ := a + min δ (b - a) / 2
      have ht₀_a : a < t₀ := by dsimp [t₀]; linarith [lt_min hδ_pos (sub_pos.2 hab)]
      have ht₀_b : t₀ < b := by
        dsimp [t₀]; linarith [lt_min hδ_pos (sub_pos.2 hab), min_le_right δ (b - a)]
      refine ⟨t₀, ⟨ht₀_a, ht₀_b⟩, fun t ht ↦ ?_⟩
      have hdist : dist t a < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
        have h1 : t - a ≤ min δ (b - a) / 2 := by dsimp [t₀] at ht; linarith [ht.2]
        exact h1.trans_lt (by linarith [min_le_left δ (b - a)])
      have hslope := hδ hdist ht.1
      rwa [slope_def_field, ← ha0, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 ht.1)] at hslope
    · have hev : ∀ᶠ t in 𝓝 a, 0 < f t := hf_cont.continuousAt.eventually (Ioi_mem_nhds ha_pos)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let t₀ := a + min δ (b - a) / 2
      have ht₀_a : a < t₀ := by dsimp [t₀]; linarith [lt_min hδ_pos (sub_pos.2 hab)]
      have ht₀_b : t₀ < b := by
        dsimp [t₀]; linarith [lt_min hδ_pos (sub_pos.2 hab), min_le_right δ (b - a)]
      refine ⟨t₀, ⟨ht₀_a, ht₀_b⟩, fun t ht ↦ hδ ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
      have h1 : t - a ≤ min δ (b - a) / 2 := by dsimp [t₀] at ht; linarith [ht.2]
      exact h1.trans_lt (by linarith [min_le_left δ (b - a)])
  obtain ⟨t₀, ⟨ht₀_a, ht₀_b⟩, ht₀_pos⟩ := hex_pos
  let S : Set ℝ := Ici t₀ ∩ Iic b ∩ {t | f t ≤ 0}
  have hS_ne : S.Nonempty := ⟨b, ⟨ht₀_b.le, le_rfl⟩, hfb⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    (isClosed_Ici.inter isClosed_Iic).inter (isClosed_le hf_cont continuous_const)
  let τ := sInf S
  have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ_gt_t₀ : t₀ < τ := lt_of_le_of_ne hτ_mem.1.1 (fun h ↦ by
    have hfτ := hτ_mem.2; rw [← h] at hfτ
    exact absurd (ht₀_pos t₀ ⟨ht₀_a, le_rfl⟩) hfτ.not_gt)
  have hτ_a : a < τ := ht₀_a.trans hτ_gt_t₀
  have hτ_Ioo : ∀ t ∈ Ioo a τ, 0 < f t := by
    intro t ht
    by_cases ht_le : t ≤ t₀
    · exact ht₀_pos t ⟨ht.1, ht_le⟩
    · push Not at ht_le
      by_contra hle
      push Not at hle
      exact (csInf_le hS_bdd ⟨⟨ht_le.le, ht.2.le.trans hτ_mem.1.2⟩, hle⟩).not_gt ht.2
  have hfτ_zero : f τ = 0 := by
    have hlim : Tendsto f (𝓝[<] τ) (𝓝 (f τ)) :=
      hf_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ))
    refine le_antisymm hτ_mem.2 (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsLT hτ_a] with t ht
    exact (hτ_Ioo t ht).le
  have hf'_le : f' τ ≤ 0 := by
    have hhas := (hf_deriv τ).hasDerivWithinAt (s := Iio τ)
    rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.2 le_rfl)] at hhas
    refine le_of_tendsto hhas ?_
    filter_upwards [Ioo_mem_nhdsLT hτ_a] with t ht
    rw [slope_def_field, hfτ_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hτ_Ioo t ht).le (sub_neg.2 ht.2).le
  exact ⟨τ, ⟨hτ_a, hτ_mem.1.2⟩, hfτ_zero, hτ_Ioo, hf'_le⟩

private lemma hasDerivAt_integral_exp_mul {γ : ℝ} {v : ℝ → ℝ} (hv : Continuous v) (a t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-γ * x) * ∫ s in a..x, Real.exp (γ * s) * v s)
      (v t - γ * (Real.exp (-γ * t) * ∫ s in a..t, Real.exp (γ * s) * v s)) t := by
  have hcont_int : Continuous (fun s ↦ Real.exp (γ * s) * v s) := by fun_prop
  have hI := ((hcont_int.integral_hasStrictDerivAt a t).hasDerivAt)
  have hexp : HasDerivAt (fun x ↦ Real.exp (-γ * x)) (-γ * Real.exp (-γ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ)).exp
  have hcancel : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add]; simp
  convert hexp.mul hI using 1
  calc v t - γ * (Real.exp (-γ * t) * ∫ s in a..t, Real.exp (γ * s) * v s)
      = (Real.exp (-γ * t) * Real.exp (γ * t)) * v t -
          γ * (Real.exp (-γ * t) * ∫ s in a..t, Real.exp (γ * s) * v s) := by rw [hcancel, one_mul]
    _ = -γ * Real.exp (-γ * t) * (∫ s in a..t, Real.exp (γ * s) * v s) +
          Real.exp (-γ * t) * (Real.exp (γ * t) * v t) := by ring

private lemma hasDerivAt_exp_neg_mul (c a t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-c * (x - a))) (-c * Real.exp (-c * (t - a))) t := by
  have hlin : HasDerivAt (fun x ↦ -c * (x - a)) (-c) t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul (-c)
  convert hlin.exp using 1; ring

private lemma exists_class_prioritized_traj {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 ≤ r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (i : Fin 2) {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀) :
    ∃ (τ₁ : ℝ) (qp qr u : ℝ → ℝ),
      0 ≤ τ₁ ∧
      Continuous qp ∧ Continuous qr ∧
      qp 0 = q₀.1 i ∧ qr 0 = q₀.2 i ∧
      (∀ t, 0 ≤ t → 0 ≤ qp t ∧ 0 ≤ qr t) ∧
      (∀ t, 0 ≤ t → 0 ≤ u t ∧ u t ≤ 1) ∧
      (∀ t, t ∈ Ico 0 τ₁ → u t = 1) ∧
      (∀ t, τ₁ ≤ t → qp t = 0) ∧
      (∀ t, τ₁ ≤ t → qr t = qr τ₁ * Real.exp (-((1 - r i) * γ i) * (t - τ₁))) ∧
      (∀ t, τ₁ ≤ t → u t = (γ i * qr τ₁ / μ) * Real.exp (-((1 - r i) * γ i) * (t - τ₁))) ∧
      (∀ t, 0 ≤ t → u t = if 0 < qp t then 1 else min 1 (γ i * qr t / μ)) ∧
      (∀ t, t ∉ ({τ₁} : Set ℝ) →
        HasDerivAt qp (-μ * u t + γ i * qr t) t ∧
        HasDerivAt qr (r i * μ * u t - γ i * qr t) t) := by
  let lam_i : ℝ := (1 - r i) * γ i
  have hlam_i_pos : 0 < lam_i := mul_pos (sub_pos.2 (hr₁ i)) (hγ i)
  let rFull : ℝ → ℝ := fun t ↦
    Real.exp (-γ i * t) * q₀.2 i + (r i * μ / γ i) * (1 - Real.exp (-γ i * t))
  let pFull : ℝ → ℝ := fun t ↦
    q₀.1 i + (1 - Real.exp (-γ i * t)) * q₀.2 i + reentrantCumKernel r γ μ i t
  have hrFull_deriv : ∀ t, HasDerivAt rFull (r i * μ - γ i * rFull t) t := by
    intro t
    have hexp : HasDerivAt (fun x ↦ Real.exp (-γ i * x)) (-γ i * Real.exp (-γ i * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ i)).exp
    convert (hexp.mul_const (q₀.2 i)).add ((hexp.const_sub 1).const_mul (r i * μ / γ i)) using 1
    dsimp only [rFull]; have hγne : γ i ≠ 0 := (hγ i).ne'; field_simp; ring
  have hpFull_deriv : ∀ t, HasDerivAt pFull (-μ + γ i * rFull t) t := by
    intro t
    have hexp : HasDerivAt (fun x ↦ Real.exp (-γ i * x)) (-γ i * Real.exp (-γ i * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ i)).exp
    have h := ((hexp.const_sub 1).mul_const (q₀.2 i)).const_add (q₀.1 i) |>.add
      (hasDerivAt_reentrantCumKernel (r := r) μ (hγ i).ne' t)
    convert h using 1
    simp only [reentrantKernel_apply, rFull]
    have hγne : γ i ≠ 0 := (hγ i).ne'; field_simp; ring
  have hrFull_nonneg : ∀ t, 0 ≤ t → 0 ≤ rFull t := fun t ht ↦
    add_nonneg (mul_nonneg (Real.exp_pos _).le (hq₀ i).2)
      (mul_nonneg (div_nonneg (mul_nonneg (hr₀ i) hμ.le) (hγ i).le)
        (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hγ i]))))
  have hrFull_cont : Continuous rFull := by fun_prop
  have hpFull_cont : Continuous pFull := by
    have hK : Continuous (reentrantCumKernel r γ μ i) := by
      rw [reentrantCumKernel_def]; fun_prop
    exact (((continuous_const.sub (by fun_prop : Continuous (fun t ↦ Real.exp (-γ i * t)))).mul
      continuous_const).const_add _).add hK
  by_cases hbase : q₀.1 i = 0 ∧ γ i * q₀.2 i ≤ μ
  · let qp : ℝ → ℝ := fun _ ↦ 0
    let qr : ℝ → ℝ := fun t ↦ q₀.2 i * Real.exp (-lam_i * t)
    let u : ℝ → ℝ := fun t ↦ (γ i * q₀.2 i / μ) * Real.exp (-lam_i * t)
    refine ⟨0, qp, qr, u, le_rfl, continuous_const, by fun_prop, hbase.1.symm, by simp [qr],
      fun t _ ↦ ⟨le_rfl, mul_nonneg (hq₀ i).2 (Real.exp_pos _).le⟩,
      fun t ht ↦ ⟨mul_nonneg (div_nonneg (mul_nonneg (hγ i).le (hq₀ i).2) hμ.le)
        (Real.exp_pos _).le, ?_⟩,
      fun t ht ↦ False.elim (not_lt_of_ge ht.1 ht.2),
      fun _ _ ↦ rfl,
      fun t _ ↦ by dsimp only [qr]; simp [lam_i],
      fun t _ ↦ by dsimp only [u, qr]; simp [lam_i],
      fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · have hexp_le : Real.exp (-lam_i * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      exact (mul_le_mul ((div_le_one hμ).2 hbase.2) hexp_le
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    · have hle : γ i * qr t / μ ≤ 1 := by
        have hexp_le : Real.exp (-lam_i * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        rw [div_le_one hμ]
        calc γ i * (q₀.2 i * Real.exp (-lam_i * t))
            = (γ i * q₀.2 i) * Real.exp (-lam_i * t) := by ring
          _ ≤ μ * 1 := mul_le_mul hbase.2 hexp_le (Real.exp_pos _).le hμ.le
          _ = μ := mul_one μ
      have h_eq : u t = γ i * qr t / μ := by dsimp only [u, qr]; ring
      rw [h_eq]; simp [qp, hle]
    · refine ⟨?_, ?_⟩
      · have h0 : -μ * u t + γ i * qr t = 0 := by
          dsimp only [u, qr]; have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
        rw [h0]; exact hasDerivAt_const t 0
      · have hexp : HasDerivAt (fun x ↦ Real.exp (-lam_i * x))
            (-lam_i * Real.exp (-lam_i * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam_i)).exp
        convert hexp.const_mul (q₀.2 i) using 1
        dsimp only [qr, u, lam_i]; have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
  · have hfa_pos : pFull 0 = 0 → 0 < -μ + γ i * rFull 0 := by
      intro hp0
      have hq0 : q₀.1 i = 0 := by
        simpa [pFull, reentrantCumKernel_zero] using hp0
      have hgt : μ < γ i * q₀.2 i := by
        by_contra hle
        exact hbase ⟨hq0, not_lt.1 hle⟩
      simpa [rFull] using sub_pos.2 hgt
    let T_hi : ℝ := max 1 ((q₀.1 i + q₀.2 i + 1) / ((1 - r i) * μ))
    have hT_hi_pos : 0 < T_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hp_hi : pFull T_hi ≤ 0 := by
      have h1mr : 0 < (1 - r i) * μ := mul_pos (sub_pos.2 (hr₁ i)) hμ
      have hexp1 : Real.exp (-γ i * T_hi) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hγ i])
      have hterm1 : (1 - Real.exp (-γ i * T_hi)) * q₀.2 i ≤ q₀.2 i :=
        mul_le_of_le_one_left (hq₀ i).2 (sub_le_self 1 (Real.exp_pos _).le)
      have hterm2 : reentrantCumKernel r γ μ i T_hi ≤ -(1 - r i) * μ * T_hi := by
        rw [reentrantCumKernel_apply]
        have hsub : 0 ≤ (r i / γ i) * (1 - Real.exp (-γ i * T_hi)) :=
          mul_nonneg (div_nonneg (hr₀ i) (hγ i).le) (sub_nonneg.2 hexp1)
        nlinarith [hμ.le]
      have hdiv : q₀.1 i + q₀.2 i + 1 ≤ (1 - r i) * μ * T_hi :=
        (div_le_iff₀' h1mr).1 (le_max_right _ _)
      dsimp only [pFull]; linarith
    obtain ⟨τ₁, ⟨hτ₁_pos, _⟩, hpτ₁_zero, hp_pos_Ioo, hp'_le⟩ :=
      exists_first_root hT_hi_pos hpFull_deriv
        (by simpa [pFull, reentrantCumKernel_zero] using (hq₀ i).1) hfa_pos hp_hi
    have hqrτ₁_le : γ i * rFull τ₁ ≤ μ := by linarith
    let qp : ℝ → ℝ := fun t ↦ if t ≤ τ₁ then pFull t else 0
    let qr : ℝ → ℝ := fun t ↦ if t ≤ τ₁ then rFull t else rFull τ₁ * Real.exp (-lam_i * (t - τ₁))
    let u : ℝ → ℝ :=
      fun t ↦ if t < τ₁ then 1 else (γ i * rFull τ₁ / μ) * Real.exp (-lam_i * (t - τ₁))
    have hqp_cont : Continuous qp :=
      Continuous.if_le hpFull_cont continuous_const continuous_id continuous_const fun t ht ↦ by
        rw [ht, hpτ₁_zero]
    have hqr_cont : Continuous qr :=
      Continuous.if_le hrFull_cont (by fun_prop) continuous_id continuous_const fun t ht ↦ by
        rw [ht, sub_self, mul_zero, Real.exp_zero, mul_one]
    refine ⟨τ₁, qp, qr, u, hτ₁_pos.le, hqp_cont, hqr_cont,
      by simp [qp, hτ₁_pos.le, pFull], by simp [qr, hτ₁_pos.le, rFull],
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ by simp [u, ht.2],
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only [qp, qr]
      split_ifs with hle
      · refine ⟨?_, hrFull_nonneg t ht⟩
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simpa [pFull, reentrantCumKernel_zero] using (hq₀ i).1
        · rcases eq_or_lt_of_le hle with rfl | ht_lt
          · exact hpτ₁_zero.ge
          · exact (hp_pos_Ioo t ⟨ht_pos, ht_lt⟩).le
      · exact ⟨le_rfl, mul_nonneg (hrFull_nonneg τ₁ hτ₁_pos.le) (Real.exp_pos _).le⟩
    · dsimp only [u]
      split_ifs with hlt
      · exact ⟨zero_le_one, le_rfl⟩
      · have hexp_le : Real.exp (-lam_i * (t - τ₁)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [not_lt.1 hlt])
        refine ⟨mul_nonneg (div_nonneg (mul_nonneg (hγ i).le (hrFull_nonneg τ₁ hτ₁_pos.le))
          hμ.le) (Real.exp_pos _).le, ?_⟩
        exact (mul_le_mul ((div_le_one hμ).2 hqrτ₁_le) hexp_le
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    · dsimp only [qp]
      split_ifs with hle
      · rw [le_antisymm hle ht, hpτ₁_zero]
      · rfl
    · dsimp only [qr]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h)]
      split_ifs with hle
      · rw [le_antisymm hle ht, sub_self, mul_zero, Real.exp_zero, mul_one]
      · rfl
    · dsimp only [u, qr]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd le_rfl h),
        ite_eq_right_iff.2 (fun h ↦ absurd h ht.not_gt)]
    · rcases lt_trichotomy t τ₁ with ht_lt | ht_eq | ht_gt
      · rcases eq_or_lt_of_le ht with rfl | ht_pos
        · have hu0 : u 0 = 1 := by simp [u, hτ₁_pos]
          rw [hu0]
          by_cases hq0 : 0 < q₀.1 i
          · have hp0 : 0 < qp 0 := by
              simpa [qp, hτ₁_pos.le, pFull, reentrantCumKernel_zero] using hq0
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hp0 h)]
          · have hq0_eq : q₀.1 i = 0 := le_antisymm (not_lt.1 hq0) (hq₀ i).1
            have hlt_μ : μ < γ i * q₀.2 i := by
              by_contra hle_μ; exact hbase ⟨hq0_eq, not_lt.1 hle_μ⟩
            have hp0 : qp 0 = 0 := by simp [qp, hτ₁_pos.le, pFull, hq0_eq]
            have hr0 : qr 0 = q₀.2 i := by simp [qr, hτ₁_pos.le, rFull]
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by rw [hp0]; exact lt_irrefl 0)), hr0,
              min_eq_left ((one_le_div hμ).2 hlt_μ.le)]
        · have hp_pos : 0 < qp t := by
            have : qp t = pFull t := by simp [qp, ht_lt.le]
            rw [this]; exact hp_pos_Ioo t ⟨ht_pos, ht_lt⟩
          have hu_eq : u t = 1 := by simp [u, ht_lt]
          rw [hu_eq, ite_eq_left_iff.2 (fun h ↦ absurd hp_pos h)]
      · rw [ht_eq]
        have hp0 : qp τ₁ = 0 := by simp [qp, hpτ₁_zero]
        have hr0 : qr τ₁ = rFull τ₁ := by simp [qr]
        have hu0 : u τ₁ = γ i * rFull τ₁ / μ := by simp [u]
        rw [hu0, ite_eq_right_iff.2 (fun h ↦ absurd h (by rw [hp0]; exact lt_irrefl 0)), hr0,
          min_eq_right ((div_le_one hμ).2 hqrτ₁_le)]
      · have hle_q : γ i * qr t / μ ≤ 1 := by
          have hr_eq : qr t = rFull τ₁ * Real.exp (-lam_i * (t - τ₁)) := by
            simp [qr, ht_gt.not_ge]
          have hexp_le : Real.exp (-lam_i * (t - τ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          rw [hr_eq, div_le_one hμ]
          calc γ i * (rFull τ₁ * Real.exp (-lam_i * (t - τ₁)))
              = (γ i * rFull τ₁) * Real.exp (-lam_i * (t - τ₁)) := by ring
            _ ≤ μ * 1 := mul_le_mul hqrτ₁_le hexp_le (Real.exp_pos _).le hμ.le
            _ = μ := mul_one μ
        have hp_eq : qp t = 0 := by simp [qp, ht_gt.not_ge]
        have hu_eq : u t = γ i * qr t / μ := by
          simp only [u, qr, ht_gt.not_gt, ht_gt.not_ge, ↓reduceIte]; ring
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by rw [hp_eq]; exact lt_irrefl 0)),
          min_eq_right hle_q, hu_eq]
    · have ht_ne : t ≠ τ₁ := by simpa using ht
      rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
      · have hIio : Iio τ₁ ∈ 𝓝 t := Iio_mem_nhds ht_lt
        have hqp_ev : qp =ᶠ[𝓝 t] pFull := by filter_upwards [hIio] with s hs; simp [qp, hs.le]
        have hqr_ev : qr =ᶠ[𝓝 t] rFull := by filter_upwards [hIio] with s hs; simp [qr, hs.le]
        refine ⟨?_, ?_⟩
        · convert (hpFull_deriv t).congr_of_eventuallyEq hqp_ev using 1
          simp [u, qr, ht_lt, ht_lt.le]
        · convert (hrFull_deriv t).congr_of_eventuallyEq hqr_ev using 1
          simp [u, qr, ht_lt, ht_lt.le]
      · have hIoi : Ioi τ₁ ∈ 𝓝 t := Ioi_mem_nhds ht_gt
        have hqp_ev : qp =ᶠ[𝓝 t] fun _ ↦ 0 := by
          filter_upwards [hIoi] with s hs; simp [qp, hs.not_ge]
        have hqr_ev : qr =ᶠ[𝓝 t] fun s ↦ rFull τ₁ * Real.exp (-lam_i * (s - τ₁)) := by
          filter_upwards [hIoi] with s hs; simp [qr, hs.not_ge]
        refine ⟨?_, ?_⟩
        · have h0 : -μ * u t + γ i * qr t = 0 := by
            simp only [u, qr, ht_gt.not_gt, ht_gt.not_ge, ↓reduceIte]
            have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
          rw [h0]; exact (hasDerivAt_const t 0).congr_of_eventuallyEq hqp_ev
        · have hd := ((hasDerivAt_exp_neg_mul lam_i τ₁ t).const_mul
              (rFull τ₁)).congr_of_eventuallyEq hqr_ev
          convert hd using 1
          simp only [u, qr, ht_gt.not_gt, ht_gt.not_ge, ↓reduceIte, lam_i]
          have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring

private lemma exists_class_secondary_traj {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 ≤ r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (j : Fin 2) {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀)
    {τ₁ a_i lam_i : ℝ} (hτ₁ : 0 ≤ τ₁) (ha_nn : 0 ≤ a_i) (ha_le : a_i ≤ 1) (hlam_i : 0 < lam_i) :
    ∃ (τ₂ : ℝ) (qp qr u : ℝ → ℝ),
      τ₁ ≤ τ₂ ∧
      Continuous qp ∧ Continuous qr ∧
      qp 0 = q₀.1 j ∧ qr 0 = q₀.2 j ∧
      (∀ t, 0 ≤ t → 0 ≤ qp t ∧ 0 ≤ qr t) ∧
      (∀ t, t ∈ Ico 0 τ₁ → u t = 0) ∧
      (∀ t, t ∈ Ico τ₁ τ₂ → u t = 1 - a_i * Real.exp (-lam_i * (t - τ₁))) ∧
      (∀ t, τ₂ ≤ t → qp t = 0) ∧
      (∀ t, 0 ≤ t →
        let ui := if t < τ₁ then 1 else a_i * Real.exp (-lam_i * (t - τ₁))
        u t = if 0 < qp t then 1 - ui else min (1 - ui) (γ j * qr t / μ)) ∧
      (∀ t, t ∉ ({τ₁, τ₂} : Set ℝ) →
        HasDerivAt qp (-μ * u t + γ j * qr t) t ∧
        HasDerivAt qr (r j * μ * u t - γ j * qr t) t) := by
  let lam_j : ℝ := (1 - r j) * γ j
  have hlam_j_pos : 0 < lam_j := mul_pos (sub_pos.2 (hr₁ j)) (hγ j)
  let rA : ℝ → ℝ := fun t ↦ Real.exp (-γ j * t) * q₀.2 j
  let pA : ℝ → ℝ := fun t ↦ q₀.1 j + (1 - Real.exp (-γ j * t)) * q₀.2 j
  have hrA_deriv : ∀ t, HasDerivAt rA (-γ j * rA t) t := fun t ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-γ j * x)) (-γ j * Real.exp (-γ j * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ j)).exp
    convert hexp.mul_const (q₀.2 j) using 1; dsimp only [rA]; ring
  have hpA_deriv : ∀ t, HasDerivAt pA (γ j * rA t) t := fun t ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-γ j * x)) (-γ j * Real.exp (-γ j * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-γ j)).exp
    convert ((hexp.const_sub 1).mul_const (q₀.2 j)).const_add (q₀.1 j) using 1
    dsimp only [rA]; ring
  have hpA_nn : ∀ t, 0 ≤ t → 0 ≤ pA t := fun t ht ↦
    add_nonneg (hq₀ j).1
      (mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hγ j]))) (hq₀ j).2)
  have hrA_nn : ∀ t, 0 ≤ rA t := fun t ↦ mul_nonneg (Real.exp_pos _).le (hq₀ j).2
  let v : ℝ → ℝ := fun t ↦ 1 - a_i * Real.exp (-lam_i * (t - τ₁))
  have hv_cont : Continuous v := by fun_prop
  have hv_bounds : ∀ t, τ₁ ≤ t → 0 ≤ v t ∧ v t ≤ 1 := fun t ht ↦ by
    have hexp_nn : 0 ≤ Real.exp (-lam_i * (t - τ₁)) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-lam_i * (t - τ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    exact ⟨by dsimp only [v]; nlinarith, by dsimp only [v]; nlinarith⟩
  let rB : ℝ → ℝ := fun t ↦
    Real.exp (-γ j * (t - τ₁)) * rA τ₁ +
      r j * μ * (Real.exp (-γ j * t) * ∫ s in τ₁..t, Real.exp (γ j * s) * v s)
  let pB : ℝ → ℝ := fun t ↦
    pA τ₁ + (1 - Real.exp (-γ j * (t - τ₁))) * rA τ₁ +
      (μ * (r j - 1) * (∫ s in τ₁..t, v s) -
        μ * r j * (Real.exp (-γ j * t) * ∫ s in τ₁..t, Real.exp (γ j * s) * v s))
  have hrB_at_τ₁ : rB τ₁ = rA τ₁ := by simp [rB]
  have hpB_at_τ₁ : pB τ₁ = pA τ₁ := by simp [pB]
  have hrB_deriv : ∀ t, HasDerivAt rB (r j * μ * v t - γ j * rB t) t := fun t ↦ by
    have h1 := (hasDerivAt_exp_neg_mul (γ j) τ₁ t).mul_const (rA τ₁)
    have h2 := (hasDerivAt_integral_exp_mul (γ := γ j) hv_cont τ₁ t).const_mul (r j * μ)
    convert h1.add h2 using 1; dsimp only [rB]; ring
  have hpB_deriv : ∀ t, HasDerivAt pB (-μ * v t + γ j * rB t) t := fun t ↦ by
    have h1 := (((hasDerivAt_exp_neg_mul (γ j) τ₁ t).const_sub 1).mul_const (rA τ₁)).const_add
      (pA τ₁)
    have h2 := (((hv_cont.integral_hasStrictDerivAt τ₁ t).hasDerivAt).const_mul
      (μ * (r j - 1))).sub ((hasDerivAt_integral_exp_mul (γ := γ j) hv_cont τ₁ t).const_mul
        (μ * r j))
    convert h1.add h2 using 1; dsimp only [rB]; ring
  have hrB_nn : ∀ t, τ₁ ≤ t → 0 ≤ rB t := fun t ht ↦ by
    have hint_nn : 0 ≤ ∫ s in τ₁..t, Real.exp (γ j * s) * v s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hv_bounds s hs.1).1
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hrA_nn τ₁))
      (mul_nonneg (mul_nonneg (hr₀ j) hμ.le) (mul_nonneg (Real.exp_pos _).le hint_nn))
  have hrA_cont : Continuous rA := by fun_prop
  have hpA_cont : Continuous pA := by fun_prop
  have hrB_cont : Continuous rB := continuous_iff_continuousAt.2 fun t ↦ (hrB_deriv t).continuousAt
  have hpB_cont : Continuous pB := continuous_iff_continuousAt.2 fun t ↦ (hpB_deriv t).continuousAt
  by_cases hbase : pA τ₁ = 0 ∧ γ j * rA τ₁ ≤ μ * v τ₁
  · let qp : ℝ → ℝ := fun t ↦ if t ≤ τ₁ then pA t else 0
    let qr : ℝ → ℝ := fun t ↦ if t ≤ τ₁ then rA t else rA τ₁ * Real.exp (-lam_j * (t - τ₁))
    let u : ℝ → ℝ :=
      fun t ↦ if t < τ₁ then 0 else (γ j * rA τ₁ / μ) * Real.exp (-lam_j * (t - τ₁))
    have hqp_cont : Continuous qp :=
      Continuous.if_le hpA_cont continuous_const continuous_id continuous_const fun t ht ↦ by
        rw [ht, hbase.1]
    have hqr_cont : Continuous qr :=
      Continuous.if_le hrA_cont (by fun_prop) continuous_id continuous_const fun t ht ↦ by
        rw [ht, sub_self, mul_zero, Real.exp_zero, mul_one]
    have hle_rem : ∀ t, τ₁ ≤ t → γ j * (rA τ₁ * Real.exp (-lam_j * (t - τ₁))) / μ ≤ v t := by
      intro t ht
      have hexp_j : Real.exp (-lam_j * (t - τ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hv_mono : v τ₁ ≤ v t := by
        dsimp only [v]
        have hexp_i : Real.exp (-lam_i * (t - τ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; nlinarith
      refine le_trans ?_ hv_mono
      rw [div_le_iff₀ hμ]
      calc γ j * (rA τ₁ * Real.exp (-lam_j * (t - τ₁)))
          = (γ j * rA τ₁) * Real.exp (-lam_j * (t - τ₁)) := by ring
        _ ≤ (μ * v τ₁) * 1 := mul_le_mul hbase.2 hexp_j (Real.exp_pos _).le
            (mul_nonneg hμ.le (hv_bounds τ₁ le_rfl).1)
        _ = v τ₁ * μ := by ring
    refine ⟨τ₁, qp, qr, u, le_rfl, hqp_cont, hqr_cont,
      by simp [qp, hτ₁, pA], by simp [qr, hτ₁, rA],
      fun t ht ↦ ?_, fun t ht ↦ by simp [u, ht.2],
      fun t ht ↦ False.elim (not_lt_of_ge ht.1 ht.2),
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only [qp, qr]; split_ifs
      · exact ⟨hpA_nn t ht, hrA_nn t⟩
      · exact ⟨le_rfl, mul_nonneg (hrA_nn τ₁) (Real.exp_pos _).le⟩
    · dsimp only [qp]; split_ifs with hle
      · rw [le_antisymm hle ht, hbase.1]
      · rfl
    · dsimp only
      rcases lt_trichotomy t τ₁ with ht_lt | ht_eq | ht_gt
      · have hu0 : u t = 0 := by simp [u, ht_lt]
        have hr_eq : qr t = rA t := by simp [qr, ht_lt.le]
        have hp_eq : qp t = pA t := by simp [qp, ht_lt.le]
        rw [ite_eq_left_iff.2 (fun h ↦ absurd ht_lt h), sub_self, hu0, hp_eq, hr_eq]
        by_cases hp : 0 < pA t
        · simp [hp]
        · have h_min : min (0 : ℝ) (γ j * rA t / μ) = 0 :=
            min_eq_left (div_nonneg (mul_nonneg (hγ j).le (hrA_nn t)) hμ.le)
          simp [hp, h_min]
      · rw [ht_eq]
        have hp0 : qp τ₁ = 0 := by simp [qp, hbase.1]
        have hr0 : qr τ₁ = rA τ₁ := by simp [qr]
        have hu0 : u τ₁ = γ j * rA τ₁ / μ := by simp [u]
        have hle : γ j * rA τ₁ / μ ≤ v τ₁ := by
          simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using hle_rem τ₁ le_rfl
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl τ₁)), sub_self, mul_zero,
          Real.exp_zero, mul_one, hp0,
          ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl 0)), hr0,
          min_eq_right (by simpa [v] using hle), hu0]
      · have hle : γ j * qr t / μ ≤ v t := by
          have hr_eq : qr t = rA τ₁ * Real.exp (-lam_j * (t - τ₁)) := by
            simp [qr, ht_gt.not_ge]
          rw [hr_eq]; exact hle_rem t ht_gt.le
        have hp0 : qp t = 0 := by simp [qp, ht_gt.not_ge]
        have hu_eq : u t = γ j * qr t / μ := by
          simp only [u, qr, ht_gt.not_gt, ht_gt.not_ge, ↓reduceIte]; ring
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h ht_gt.not_gt), hp0,
          ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl 0)),
          min_eq_right (by simpa [v] using hle), hu_eq]
    · have ht_ne : t ≠ τ₁ := by simpa using ht
      rcases lt_or_gt_of_ne ht_ne with ht_lt | ht_gt
      · have hIio : Iio τ₁ ∈ 𝓝 t := Iio_mem_nhds ht_lt
        have hqp_ev : qp =ᶠ[𝓝 t] pA := by filter_upwards [hIio] with s hs; simp [qp, hs.le]
        have hqr_ev : qr =ᶠ[𝓝 t] rA := by filter_upwards [hIio] with s hs; simp [qr, hs.le]
        refine ⟨?_, ?_⟩
        · convert (hpA_deriv t).congr_of_eventuallyEq hqp_ev using 1; simp [u, qr, ht_lt, ht_lt.le]
        · convert (hrA_deriv t).congr_of_eventuallyEq hqr_ev using 1; simp [u, qr, ht_lt, ht_lt.le]
      · have hIoi : Ioi τ₁ ∈ 𝓝 t := Ioi_mem_nhds ht_gt
        have hqp_ev : qp =ᶠ[𝓝 t] fun _ ↦ 0 := by
          filter_upwards [hIoi] with s hs; simp [qp, hs.not_ge]
        have hqr_ev : qr =ᶠ[𝓝 t] fun s ↦ rA τ₁ * Real.exp (-lam_j * (s - τ₁)) := by
          filter_upwards [hIoi] with s hs; simp [qr, hs.not_ge]
        refine ⟨?_, ?_⟩
        · have h0 : -μ * u t + γ j * qr t = 0 := by
            simp only [u, qr, ht_gt.not_gt, ht_gt.not_ge, ↓reduceIte]
            have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
          rw [h0]; exact (hasDerivAt_const t 0).congr_of_eventuallyEq hqp_ev
        · have hd := ((hasDerivAt_exp_neg_mul lam_j τ₁ t).const_mul
              (rA τ₁)).congr_of_eventuallyEq hqr_ev
          convert hd using 1
          simp only [u, qr, ht_gt.not_gt, ht_gt.not_ge, ↓reduceIte, lam_j]
          have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
  · have hpB_pos : pB τ₁ = 0 → 0 < -μ * v τ₁ + γ j * rB τ₁ := by
      intro hp0; rw [hpB_at_τ₁] at hp0; rw [hrB_at_τ₁]
      have hgt : μ * v τ₁ < γ j * rA τ₁ := by by_contra hle; exact hbase ⟨hp0, not_lt.1 hle⟩
      linarith
    have h1mr : 0 < (1 - r j) * μ := mul_pos (sub_pos.2 (hr₁ j)) hμ
    let C0 : ℝ := pA τ₁ + rA τ₁ + (1 - r j) * μ * (a_i / lam_i) + 1
    let T_hi : ℝ := τ₁ + max 1 (C0 / ((1 - r j) * μ))
    have hT_hi_gt : τ₁ < T_hi := by
      dsimp only [T_hi]; linarith [le_max_left (1 : ℝ) (C0 / ((1 - r j) * μ))]
    have hpB_hi : pB T_hi ≤ 0 := by
      have hexp1 : Real.exp (-γ j * (T_hi - τ₁)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hγ j, hT_hi_gt])
      have hterm1 : (1 - Real.exp (-γ j * (T_hi - τ₁))) * rA τ₁ ≤ rA τ₁ :=
        mul_le_of_le_one_left (hrA_nn τ₁) (sub_le_self 1 (Real.exp_pos _).le)
      have hint_exp : 0 ≤ ∫ s in τ₁..T_hi, Real.exp (γ j * s) * v s :=
        intervalIntegral.integral_nonneg hT_hi_gt.le fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (hv_bounds s hs.1).1
      have hterm_exp : 0 ≤ μ * r j * (Real.exp (-γ j * T_hi) *
          ∫ s in τ₁..T_hi, Real.exp (γ j * s) * v s) :=
        mul_nonneg (mul_nonneg hμ.le (hr₀ j)) (mul_nonneg (Real.exp_pos _).le hint_exp)
      have hv_int : (T_hi - τ₁) - a_i / lam_i ≤ ∫ s in τ₁..T_hi, v s := by
        have h1 : ∫ s in τ₁..T_hi, (1 : ℝ) = T_hi - τ₁ := by simp
        have h2 : ∫ s in τ₁..T_hi, a_i * Real.exp (-lam_i * (s - τ₁)) =
            (a_i / lam_i) * (1 - Real.exp (-lam_i * (T_hi - τ₁))) := by
          have hd : ∀ s, HasDerivAt (fun x ↦ -(a_i / lam_i) * Real.exp (-lam_i * (x - τ₁)))
              (a_i * Real.exp (-lam_i * (s - τ₁))) s := fun s ↦ by
            convert (hasDerivAt_exp_neg_mul lam_i τ₁ s).const_mul (-(a_i / lam_i)) using 1
            have hne : lam_i ≠ 0 := hlam_i.ne'; field_simp
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
            (Continuous.intervalIntegrable (by fun_prop) τ₁ T_hi)]
          simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring
        rw [show v = (fun s ↦ 1 - a_i * Real.exp (-lam_i * (s - τ₁))) from rfl,
          intervalIntegral.integral_sub intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) τ₁ T_hi), h1, h2]
        have hexp_i : 0 ≤ Real.exp (-lam_i * (T_hi - τ₁)) := (Real.exp_pos _).le
        nlinarith [div_nonneg ha_nn hlam_i.le]
      have hdiv : C0 ≤ (1 - r j) * μ * (T_hi - τ₁) := by
        have hle : C0 / ((1 - r j) * μ) ≤ T_hi - τ₁ := by
          dsimp only [T_hi]; linarith [le_max_right (1 : ℝ) (C0 / ((1 - r j) * μ))]
        exact (div_le_iff₀' h1mr).1 hle
      have hlin_neg : μ * (r j - 1) * (∫ s in τ₁..T_hi, v s) ≤
          -(1 - r j) * μ * ((T_hi - τ₁) - a_i / lam_i) := by
        rw [show μ * (r j - 1) = -(1 - r j) * μ by ring]
        exact mul_le_mul_of_nonpos_left hv_int (by nlinarith)
      dsimp only [pB, C0] at hdiv ⊢; linarith
    have hpB_τ₁_nn : 0 ≤ pB τ₁ := hpB_at_τ₁.symm ▸ hpA_nn τ₁ hτ₁
    obtain ⟨τ₂, ⟨hτ₁_lt_τ₂, _⟩, hpBτ₂_zero, hpB_pos_Ioo, hpB'_le⟩ :=
      exists_first_root hT_hi_gt hpB_deriv hpB_τ₁_nn hpB_pos hpB_hi
    have hqrτ₂_le : γ j * rB τ₂ ≤ μ * v τ₂ := by linarith
    let qp : ℝ → ℝ := fun t ↦ if t ≤ τ₁ then pA t else if t ≤ τ₂ then pB t else 0
    let qr : ℝ → ℝ := fun t ↦
      if t ≤ τ₁ then rA t else if t ≤ τ₂ then rB t else rB τ₂ * Real.exp (-lam_j * (t - τ₂))
    let u : ℝ → ℝ := fun t ↦
      if t < τ₁ then 0 else if t < τ₂ then v t else (γ j * rB τ₂ / μ) * Real.exp (-lam_j * (t - τ₂))
    have hqp_cont : Continuous qp := by
      have hB_cont : Continuous (fun t ↦ if t ≤ τ₂ then pB t else 0) :=
        Continuous.if_le hpB_cont continuous_const continuous_id continuous_const fun t ht ↦ by
          rw [ht, hpBτ₂_zero]
      refine Continuous.if_le hpA_cont hB_cont continuous_id continuous_const fun t ht ↦ ?_
      rw [ht, ite_eq_left_iff.2 (fun h ↦ absurd hτ₁_lt_τ₂.le h), hpB_at_τ₁]
    have hqr_cont : Continuous qr := by
      have hB_cont : Continuous
          (fun t ↦ if t ≤ τ₂ then rB t else rB τ₂ * Real.exp (-lam_j * (t - τ₂))) :=
        Continuous.if_le hrB_cont (by fun_prop) continuous_id continuous_const fun t ht ↦ by
          rw [ht, sub_self, mul_zero, Real.exp_zero, mul_one]
      refine Continuous.if_le hrA_cont hB_cont continuous_id continuous_const fun t ht ↦ ?_
      rw [ht, ite_eq_left_iff.2 (fun h ↦ absurd hτ₁_lt_τ₂.le h), hrB_at_τ₁]
    have hle_rem : ∀ t, τ₂ ≤ t → γ j * (rB τ₂ * Real.exp (-lam_j * (t - τ₂))) / μ ≤ v t := by
      intro t ht
      have hexp_j : Real.exp (-lam_j * (t - τ₂)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hv_mono : v τ₂ ≤ v t := by
        dsimp only [v]
        have hexp_i : Real.exp (-lam_i * (t - τ₁)) ≤ Real.exp (-lam_i * (τ₂ - τ₁)) :=
          Real.exp_le_exp.2 (by nlinarith)
        nlinarith
      refine le_trans ?_ hv_mono
      rw [div_le_iff₀ hμ]
      calc γ j * (rB τ₂ * Real.exp (-lam_j * (t - τ₂)))
          = (γ j * rB τ₂) * Real.exp (-lam_j * (t - τ₂)) := by ring
        _ ≤ (μ * v τ₂) * 1 := mul_le_mul hqrτ₂_le hexp_j (Real.exp_pos _).le
            (mul_nonneg hμ.le (hv_bounds τ₂ hτ₁_lt_τ₂.le).1)
        _ = v τ₂ * μ := by ring
    refine ⟨τ₂, qp, qr, u, hτ₁_lt_τ₂.le, hqp_cont, hqr_cont,
      by simp [qp, hτ₁, pA], by simp [qr, hτ₁, rA],
      fun t ht ↦ ?_, fun t ht ↦ by simp [u, ht.2],
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only [qp, qr]; split_ifs with h1 h2
      · exact ⟨hpA_nn t ht, hrA_nn t⟩
      · rcases eq_or_lt_of_le h2 with rfl | ht_lt2
        · exact ⟨hpBτ₂_zero.ge, hrB_nn _ hτ₁_lt_τ₂.le⟩
        · exact ⟨(hpB_pos_Ioo t ⟨not_le.1 h1, ht_lt2⟩).le, hrB_nn t (not_le.1 h1).le⟩
      · exact ⟨le_rfl, mul_nonneg (hrB_nn τ₂ hτ₁_lt_τ₂.le) (Real.exp_pos _).le⟩
    · dsimp only [u]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h ht.1.not_gt),
        ite_eq_left_iff.2 (fun h ↦ absurd ht.2 h)]
    · dsimp only [qp]; split_ifs with h1 h2
      · linarith
      · rw [le_antisymm h2 ht, hpBτ₂_zero]
      · rfl
    · dsimp only
      rcases lt_trichotomy t τ₁ with ht1 | ht1_eq | ht1
      · have hu0 : u t = 0 := by simp [u, ht1]
        have hp_eq : qp t = pA t := by simp [qp, ht1.le]
        have hr_eq : qr t = rA t := by simp [qr, ht1.le]
        rw [ite_eq_left_iff.2 (fun h ↦ absurd ht1 h), sub_self, hu0, hp_eq, hr_eq]
        by_cases hp : 0 < pA t
        · simp [hp]
        · have h_min : min (0 : ℝ) (γ j * rA t / μ) = 0 :=
            min_eq_left (div_nonneg (mul_nonneg (hγ j).le (hrA_nn t)) hμ.le)
          simp [hp, h_min]
      · rw [ht1_eq]
        have hp_eq : qp τ₁ = pA τ₁ := by simp [qp]
        have hr_eq : qr τ₁ = rA τ₁ := by simp [qr]
        have hu_eq : u τ₁ = v τ₁ := by simp [u, hτ₁_lt_τ₂]
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl τ₁)), sub_self, mul_zero,
          Real.exp_zero, mul_one, hp_eq, hr_eq, hu_eq]
        by_cases hp : 0 < pA τ₁
        · simp [hp, v]
        · have hp0 : pA τ₁ = 0 := le_antisymm (not_lt.1 hp) (hpA_nn τ₁ hτ₁)
          have hgt : μ * v τ₁ < γ j * rA τ₁ := by
            by_contra hle; exact hbase ⟨hp0, not_lt.1 hle⟩
          have hv_lt : v τ₁ < γ j * rA τ₁ / μ := (lt_div_iff₀ hμ).2 (by linarith)
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hp),
            min_eq_left (by simpa [v] using hv_lt.le)]
          simp [v]
      · rcases lt_trichotomy t τ₂ with ht2 | ht2_eq | ht2
        · have hp_eq : qp t = pB t := by simp [qp, ht1.not_ge, ht2.le]
          have hp_pos : 0 < pB t := hpB_pos_Ioo t ⟨ht1, ht2⟩
          have hu_eq : u t = v t := by simp [u, ht1.not_gt, ht2]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h ht1.not_gt), hp_eq,
            ite_eq_left_iff.2 (fun h ↦ absurd hp_pos h), hu_eq]
        · rw [ht2_eq]
          have hp_eq : qp τ₂ = 0 := by simp [qp, hτ₁_lt_τ₂.not_ge, hpBτ₂_zero]
          have hr_eq : qr τ₂ = rB τ₂ := by simp [qr, hτ₁_lt_τ₂.not_ge]
          have hu_eq : u τ₂ = γ j * rB τ₂ / μ := by simp [u, hτ₁_lt_τ₂.not_gt]
          have hle : γ j * rB τ₂ / μ ≤ v τ₂ := by
            simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using hle_rem τ₂ le_rfl
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hτ₁_lt_τ₂.not_gt), hp_eq,
            ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl 0)), hr_eq,
            min_eq_right (by simpa [v] using hle), hu_eq]
        · have hp_eq : qp t = 0 := by simp [qp, ht1.not_ge, ht2.not_ge]
          have hr_eq : qr t = rB τ₂ * Real.exp (-lam_j * (t - τ₂)) := by
            simp [qr, ht1.not_ge, ht2.not_ge]
          have hu_eq : u t = γ j * qr t / μ := by
            simp only [u, hr_eq, ht1.not_gt, ht2.not_gt, ↓reduceIte]; ring
          have hle : γ j * qr t / μ ≤ v t := by rw [hr_eq]; exact hle_rem t ht2.le
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h ht1.not_gt), hp_eq,
            ite_eq_right_iff.2 (fun h ↦ absurd h (lt_irrefl 0)),
            min_eq_right (by simpa [v] using hle), hu_eq]
    · have hmem : t ≠ τ₁ ∧ t ≠ τ₂ := by simpa [or_comm] using ht
      rcases lt_or_gt_of_ne hmem.1 with ht1 | ht1
      · have hIio : Iio τ₁ ∈ 𝓝 t := Iio_mem_nhds ht1
        have hqp_ev : qp =ᶠ[𝓝 t] pA := by filter_upwards [hIio] with s hs; simp [qp, hs.le]
        have hqr_ev : qr =ᶠ[𝓝 t] rA := by filter_upwards [hIio] with s hs; simp [qr, hs.le]
        refine ⟨?_, ?_⟩
        · convert (hpA_deriv t).congr_of_eventuallyEq hqp_ev using 1; simp [u, qr, ht1, ht1.le]
        · convert (hrA_deriv t).congr_of_eventuallyEq hqr_ev using 1; simp [u, qr, ht1, ht1.le]
      · rcases lt_or_gt_of_ne hmem.2 with ht2 | ht2
        · have hIoo : Ioo τ₁ τ₂ ∈ 𝓝 t := Ioo_mem_nhds ht1 ht2
          have hqp_ev : qp =ᶠ[𝓝 t] pB := by
            filter_upwards [hIoo] with s hs; simp [qp, hs.1.not_ge, hs.2.le]
          have hqr_ev : qr =ᶠ[𝓝 t] rB := by
            filter_upwards [hIoo] with s hs; simp [qr, hs.1.not_ge, hs.2.le]
          refine ⟨?_, ?_⟩
          · convert (hpB_deriv t).congr_of_eventuallyEq hqp_ev using 1
            simp [u, qr, ht1.not_gt, ht1.not_ge, ht2, ht2.le]
          · convert (hrB_deriv t).congr_of_eventuallyEq hqr_ev using 1
            simp [u, qr, ht1.not_gt, ht1.not_ge, ht2, ht2.le]
        · have hIoi : Ioi τ₂ ∈ 𝓝 t := Ioi_mem_nhds ht2
          have hqp_ev : qp =ᶠ[𝓝 t] fun _ ↦ 0 := by
            filter_upwards [hIoi] with s hs; simp [qp, (hτ₁_lt_τ₂.trans hs).not_ge, hs.not_ge]
          have hqr_ev : qr =ᶠ[𝓝 t] fun s ↦ rB τ₂ * Real.exp (-lam_j * (s - τ₂)) := by
            filter_upwards [hIoi] with s hs; simp [qr, (hτ₁_lt_τ₂.trans hs).not_ge, hs.not_ge]
          refine ⟨?_, ?_⟩
          · have h0 : -μ * u t + γ j * qr t = 0 := by
              simp only [u, qr, ht1.not_gt, ht1.not_ge, ht2.not_gt, ht2.not_ge, ↓reduceIte]
              have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring
            rw [h0]; exact (hasDerivAt_const t 0).congr_of_eventuallyEq hqp_ev
          · have hd := ((hasDerivAt_exp_neg_mul lam_j τ₂ t).const_mul
                (rB τ₂)).congr_of_eventuallyEq hqr_ev
            convert hd using 1
            simp only [u, qr, ht1.not_gt, ht1.not_ge, ht2.not_gt, ht2.not_ge, ↓reduceIte, lam_j]
            have hμne : μ ≠ 0 := hμ.ne'; field_simp; ring

/-- Explicit global trajectory generated by `fixedPriorityPolicy γ μ i` from any nonnegative
initial state `q₀`, together with clearing times `0 ≤ τ₁ ≤ τ₂` for the prioritized class `i` and
secondary class `1 - i`. -/
theorem exists_fixedPriorityTraj_with_times {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 ≤ r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (i : Fin 2) {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀) :
    ∃ (q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (u : ℝ → Fin 2 → ℝ) (τ₁ τ₂ : ℝ),
      0 ≤ τ₁ ∧ τ₁ ≤ τ₂ ∧
      (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ i) q₀ T q u) ∧
      (∀ t ∈ Ico 0 τ₁, u t i = 1 ∧ u t (1 - i) = 0) ∧
      (∀ t, τ₁ ≤ t → (q t).1 i = 0) ∧
      (∀ t ∈ Ico τ₁ τ₂, u t i + u t (1 - i) = 1) ∧
      (∀ t, τ₂ ≤ t → (q t).1 (1 - i) = 0) := by
  classical
  let j : Fin 2 := 1 - i
  have hji : j ≠ i := by fin_cases i <;> decide
  obtain ⟨τ₁, qp_i, qr_i, u_i, hτ₁_nn, hqp_i_cont, hqr_i_cont, hqp_i0, hqr_i0,
    hq_i_nn, hu_i_bounds, hu_i_pre, hqp_i_post, hqr_i_post, hu_i_post, hu_i_pol, hderiv_i⟩ :=
    exists_class_prioritized_traj hr₀ hr₁ hγ hμ i hq₀
  let a_i : ℝ := γ i * qr_i τ₁ / μ
  let lam_i : ℝ := (1 - r i) * γ i
  have hlam_i_pos : 0 < lam_i := mul_pos (sub_pos.2 (hr₁ i)) (hγ i)
  have ha_bounds : 0 ≤ a_i ∧ a_i ≤ 1 := by
    have hτ₁_u := hu_i_bounds τ₁ hτ₁_nn
    have h_eq : u_i τ₁ = a_i := by simpa [a_i, lam_i] using hu_i_post τ₁ le_rfl
    rwa [← h_eq]
  obtain ⟨τ₂, qp_j, qr_j, u_j, hτ₁_le_τ₂, hqp_j_cont, hqr_j_cont, hqp_j0, hqr_j0,
    hq_j_nn, hu_j_pre, hu_j_mid, hqp_j_post, hu_j_pol, hderiv_j⟩ :=
    exists_class_secondary_traj hr₀ hr₁ hγ hμ j hq₀ hτ₁_nn ha_bounds.1 ha_bounds.2 hlam_i_pos
  let q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun t ↦
    (fun k ↦ if k = i then qp_i t else qp_j t, fun k ↦ if k = i then qr_i t else qr_j t)
  let u : ℝ → Fin 2 → ℝ := fun t k ↦ if k = i then u_i t else u_j t
  have hq0 : q 0 = q₀ := by
    ext k
    · fin_cases k <;> fin_cases i <;> simp [q, hqp_i0, hqp_j0, j]
    · fin_cases k <;> fin_cases i <;> simp [q, hqr_i0, hqr_j0, j]
  have hq_cont : Continuous q := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun k ↦ ?_
      split_ifs <;> assumption
    · refine continuous_pi fun k ↦ ?_
      split_ifs <;> assumption
  have hu_pol : ∀ t, 0 ≤ t → u t = fixedPriorityPolicy γ μ i (q t) := by
    intro t ht
    ext k
    have h_or : k = i ∨ k = j := by fin_cases k <;> fin_cases i <;> simp [j]
    rcases h_or with rfl | rfl
    · simp [u, q, fixedPriorityPolicy_apply_self, hu_i_pol t ht]
    · have hpol_j := hu_j_pol t ht
      have h_ui_eq : (if t < τ₁ then 1 else a_i * Real.exp (-lam_i * (t - τ₁))) =
          (if 0 < qp_i t then 1 else min 1 (γ i * qr_i t / μ)) := by
        rw [← hu_i_pol t ht]
        split_ifs with hlt
        · exact (hu_i_pre t ⟨ht, hlt⟩).symm
        · exact (hu_i_post t (not_lt.1 hlt)).symm
      dsimp only at hpol_j
      rw [h_ui_eq] at hpol_j
      simp [u, q, j, hji, fixedPriorityPolicy_apply_other, hpol_j]
  have hq_nn : ∀ t, 0 ≤ t → IsNonnegQueueState (q t) := by
    intro t ht k
    dsimp only [q]
    split_ifs
    · exact hq_i_nn t ht
    · exact hq_j_nn t ht
  have hu_feas : ∀ t, 0 ≤ t → IsFeasibleAllocation (u t) := by
    intro t ht
    rw [hu_pol t ht]
    exact (fixedPriorityPolicy_mem_admissibleControlSet (fun k ↦ (hγ k).le) hμ i
      (hq_nn t ht)).1
  have hu_int : ∀ T, 0 ≤ T → IntervalIntegrable u volume 0 T := by
    intro T hT
    let u' : ℝ → Fin 2 → ℝ := fun t ↦ fixedPriorityPolicy γ μ i (q t)
    have hu'_meas : AEStronglyMeasurable u' volume :=
      ((measurable_fixedPriorityPolicy γ μ i).comp hq_cont.measurable).aestronglyMeasurable
    have hu'_int : IntervalIntegrable u' volume 0 T := by
      refine IntervalIntegrable.mono_fun'
        (Continuous.intervalIntegrable (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))) 0 T)
        hu'_meas.restrict ?_
      rw [uIoc_of_le hT]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hfeas : IsFeasibleAllocation (u' t) := by
        have h_eq := (hu_pol t ht.1.le).symm
        change u' t = u t at h_eq
        rw [h_eq]
        exact hu_feas t ht.1.le
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (hfeas.nonneg k)]
      exact hfeas.le_one k
    refine hu'_int.congr ?_
    intro t ht
    have ht_mem : t ∈ Icc 0 T := (uIoc_of_le hT ▸ Ioc_subset_Icc_self) ht
    exact (hu_pol t ht_mem.1).symm
  have hderiv : ∀ t ∉ ({τ₁, τ₂} : Set ℝ),
      HasDerivAt q (reentrantDrift r γ μ (q t) (u t)) t := by
    intro t ht
    have ht1 : t ∉ ({τ₁} : Set ℝ) := fun h ↦ ht (by simp at h; simp [h])
    have hdi := hderiv_i t ht1
    have hdj := hderiv_j t ht
    have h_p : HasDerivAt (fun s ↦ (q s).1) (fun k ↦ -μ * u t k + γ k * (q t).2 k) t := by
      refine hasDerivAt_pi.2 fun k ↦ ?_
      have h_or : k = i ∨ k = j := by fin_cases k <;> fin_cases i <;> simp [j]
      rcases h_or with rfl | rfl
      · simpa [q, u] using hdi.1
      · simpa [q, u, hji] using hdj.1
    have h_r : HasDerivAt (fun s ↦ (q s).2) (fun k ↦ r k * μ * u t k - γ k * (q t).2 k) t := by
      refine hasDerivAt_pi.2 fun k ↦ ?_
      have h_or : k = i ∨ k = j := by fin_cases k <;> fin_cases i <;> simp [j]
      rcases h_or with rfl | rfl
      · simpa [q, u] using hdi.2
      · simpa [q, u, hji] using hdj.2
    exact h_p.prodMk h_r
  refine ⟨q, u, τ₁, τ₂, hτ₁_nn, hτ₁_le_τ₂, fun T hT ↦ ?_, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine ⟨isReentrantTrajOn_of_hasDerivAt_off_finset hT hq0 hq_cont.continuousOn (hu_int T hT)
      (fun t ht ↦ hu_feas t ht.1) (fun t ht ↦ hq_nn t ht.1)
      (fun t ht ↦ hderiv t (fun hmem ↦ ht.2 (by
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem))),
      fun t ht ↦ hu_pol t ht.1⟩
  · refine ⟨?_, ?_⟩
    · simpa [u] using hu_i_pre t ht
    · simpa [u, j, hji] using hu_j_pre t ht
  · simpa [q] using hqp_i_post t ht
  · have hsum : u t i + u t j = 1 := by
      have hui : u t i = a_i * Real.exp (-lam_i * (t - τ₁)) := by
        simpa [u, a_i, lam_i] using hu_i_post t ht.1
      have huj : u t j = 1 - a_i * Real.exp (-lam_i * (t - τ₁)) := by
        simpa [u, hji] using hu_j_mid t ht
      linarith
    exact hsum
  · simpa [q, j, hji] using hqp_j_post t ht

/-- Global admissibility of `fixedPriorityPolicy γ μ i` (`IsAdmissiblePolicy`) for every class
`i : Fin 2` and arbitrary nonnegative initial states. -/
theorem fixedPriorityPolicy_isAdmissiblePolicy {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ k, 0 ≤ r k) (hr₁ : ∀ k, r k < 1) (hγ : ∀ k, 0 < γ k) (hμ : 0 < μ)
    (i : Fin 2) :
    IsAdmissiblePolicy r γ μ (fixedPriorityPolicy γ μ i) := by
  intro q₀ hq₀
  obtain ⟨q, u, _, _, _, _, htraj, _⟩ :=
    exists_fixedPriorityTraj_with_times hr₀ hr₁ hγ hμ i hq₀
  exact ⟨q, u, htraj⟩

/-! ### 3. Proof of Theorem `thm:opt_policy` Part (1) -/

private lemma isReentrantTrajOn_mono {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T T' : ℝ} {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {u : ℝ → Fin 2 → ℝ} (hq : IsReentrantTrajOn r γ μ q₀ T q u) (hT' : 0 ≤ T') (hTT : T' ≤ T) :
    IsReentrantTrajOn r γ μ q₀ T' q u := by
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hTT
  have hsub_u : uIcc 0 T' ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT', uIcc_of_le (hT'.trans hTT)]; exact hsub
  exact ⟨hq.1.mono hsub, hq.2.1.mono_set hsub_u, fun t ht ↦ hq.2.2.1 t (hsub ht),
    fun t ht ↦ hq.2.2.2.1 t (hsub ht), fun t ht ↦ hq.2.2.2.2 t (hsub ht)⟩

private lemma intervalIntegrable_proj {T : ℝ} {u : ℝ → Fin 2 → ℝ}
    (hu : IntervalIntegrable u volume 0 T) (k : Fin 2) :
    IntervalIntegrable (fun s ↦ u s k) volume 0 T := by
  let P : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  exact ⟨P.integrable_comp hu.1, P.integrable_comp hu.2⟩

private lemma reentrant_conservation_identity {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {u : ℝ → Fin 2 → ℝ} (hq : IsReentrantTrajOn r γ μ q₀ T q u)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (q t).1 i + (q t).2 i =
      q₀.1 i + q₀.2 i - (1 - r i) * μ * ∫ s in (0 : ℝ)..t, u s i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hd_int := (intervalIntegrable_reentrantDrift r γ μ hT hq.1 hq.2.1).mono_set hsub_u
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) +
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  have hdrift := congrArg L (hq.2.2.2.2 t ht)
  rw [map_add, ← L.intervalIntegral_comp_comm hd_int] at hdrift
  have hu_t : IntervalIntegrable (fun s ↦ u s i) volume 0 t :=
    (intervalIntegrable_proj hq.2.1 i).mono_set hsub_u
  have hsimp : ∀ s, L (reentrantDrift r γ μ (q s) (u s)) = -(1 - r i) * μ * u s i := fun s ↦ by
    simp only [L, add_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.proj_apply, Function.comp_apply, reentrantDrift_apply]
    change (-μ * u s i + γ i * (q s).2 i) + (r i * μ * u s i - γ i * (q s).2 i) =
      -(1 - r i) * μ * u s i
    ring
  simp_rw [hsimp, intervalIntegral.integral_const_mul] at hdrift
  have hL : L (q t) = (q t).1 i + (q t).2 i := rfl
  have hL₀ : L q₀ = q₀.1 i + q₀.2 i := rfl
  rw [hL, hL₀] at hdrift
  linarith [hdrift]

private lemma reentrant_weighted_return_identity {r γ : Fin 2 → ℝ} {μ : ℝ}
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} {T : ℝ} {q : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {u : ℝ → Fin 2 → ℝ} (hq : IsReentrantTrajOn r γ μ q₀ T q u)
    (i : Fin 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (q t).2 i + r i * (q t).1 i =
      q₀.2 i + r i * q₀.1 i - (1 - r i) * γ i * ∫ s in (0 : ℝ)..t, (q s).2 i := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
  have hd_int := (intervalIntegrable_reentrantDrift r γ μ hT hq.1 hq.2.1).mono_set hsub_u
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) +
    (r i) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)))
  have hdrift := congrArg L (hq.2.2.2.2 t ht)
  rw [map_add, ← L.intervalIntegral_comp_comm hd_int] at hdrift
  have hsimp : ∀ s, L (reentrantDrift r γ μ (q s) (u s)) =
      -(1 - r i) * γ i * (q s).2 i := fun s ↦ by
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.proj_apply, Function.comp_apply, reentrantDrift_apply, smul_eq_mul]
    change (r i * μ * u s i - γ i * (q s).2 i) + r i * (-μ * u s i + γ i * (q s).2 i) =
      -(1 - r i) * γ i * (q s).2 i
    ring
  simp_rw [hsimp, intervalIntegral.integral_const_mul] at hdrift
  have hL : L (q t) = (q t).2 i + r i * (q t).1 i := rfl
  have hL₀ : L q₀ = q₀.2 i + r i * q₀.1 i := rfl
  rw [hL, hL₀] at hdrift
  linarith [hdrift]

/-- Theorem `\ref{thm:opt_policy}` Part (1) (per-horizon form): when $0 < r_0 < r_1 < 1$,
$\gamma_i > 0$, $\mu > 0$, and $\kappa_0 \le \kappa_1$, the fixed priority policy prioritizing
class `0` generates from any nonnegative initial state `q₀` a trajectory minimizing `holdingCost T`
over every horizon `T ≥ 0`. -/
theorem holdingCost_le_of_fixedPriorityZero {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ i, 0 < r i) (hr_lt : r 0 < r 1) (hr₁ : r 1 < 1)
    (hγ : ∀ i, 0 < γ i) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1)
    {q₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hq₀ : IsNonnegQueueState q₀) :
    ∃ qStar uStar,
      (∀ T, 0 ≤ T → IsPolicyTrajOn r γ μ (fixedPriorityPolicy γ μ 0) q₀ T qStar uStar) ∧
      ∀ T, 0 ≤ T → ∀ q u, IsReentrantTrajOn r γ μ q₀ T q u →
        holdingCost T qStar ≤ holdingCost T q := by
  have hr₀' : ∀ i, 0 ≤ r i := fun i ↦ (hr₀ i).le
  have hr₁' : ∀ i, r i < 1 := fun i ↦ by
    fin_cases i
    · exact hr_lt.trans hr₁
    · exact hr₁
  obtain ⟨qStar, uStar, τ₁, τ₂, hτ₁_nn, hτ₁_le_τ₂, hpol_traj, hu_pre, hqp_post, hu_mid, hq1_post⟩ :=
    exists_fixedPriorityTraj_with_times hr₀' hr₁' hγ hμ 0 hq₀
  refine ⟨qStar, uStar, hpol_traj, fun T hT q u hq ↦ ?_⟩
  have hqStar := (hpol_traj T hT).1
  -- Step 1: Class 0 primary queue along `qStar` is pointwise ≤ along `q` on `[0, T]`.
  have hΔp_nn : ∀ t ∈ Icc 0 T, (qStar t).1 0 ≤ (q t).1 0 := by
    intro t ht
    rcases le_or_gt t τ₁ with ht_le | ht_gt
    · have hsub := hq.primary_sub_eq_integral hqStar (i := 0) ht
      rw [← sub_nonneg, hsub, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      have hu_star_s : uStar s 0 = 1 := (hu_pre s ⟨hs.1.le, hs.2.trans_le ht_le⟩).1
      have hu_le : u s 0 ≤ uStar s 0 :=
        hu_star_s.symm ▸ (hq.2.2.1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le_one 0
      have hker_le : reentrantKernel r γ μ 0 (t - s) ≤ 0 := by
        rw [reentrantKernel_apply]
        have h1 : r 0 - 1 ≤ 0 := sub_nonpos.2 (hr₁' 0).le
        have h2 : 0 ≤ r 0 * Real.exp (-γ 0 * (t - s)) :=
          mul_nonneg (hr₀' 0) (Real.exp_pos _).le
        exact mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)
      exact mul_nonneg_of_nonpos_of_nonpos hker_le (sub_nonpos.2 hu_le)
    · rw [hqp_post t ht_gt.le]; exact (hq.2.2.2.1 t ht 0).1
  -- Step 2: Cumulative class 0 capacity difference `W t = ∫ 0..t, (u s 0 - uStar s 0) ≤ 0`.
  let Δp : ℝ → ℝ := fun t ↦ (q t).1 0 - (qStar t).1 0
  let Δr : ℝ → ℝ := fun t ↦ (q t).2 0 - (qStar t).2 0
  let W : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (u s 0 - uStar s 0)
  have hu0_int : IntervalIntegrable (fun s ↦ u s 0) volume 0 T := intervalIntegrable_proj hq.2.1 0
  have huStar0_int : IntervalIntegrable (fun s ↦ uStar s 0) volume 0 T :=
    intervalIntegrable_proj hqStar.2.1 0
  have hW_nonpos : ∀ t ∈ Icc 0 T, W t ≤ 0 := by
    let lam₀ : ℝ := (1 - r 0) * γ 0
    have hlam₀_pos : 0 < lam₀ := mul_pos (sub_pos.2 (hr₁' 0)) (hγ 0)
    let Z : ℝ → ℝ := fun t ↦ Δr t + r 0 * Δp t
    have hΔp_cont : ContinuousOn Δp (Icc 0 T) :=
      (((continuous_apply 0).comp continuous_fst).comp_continuousOn hq.1).sub
        (((continuous_apply 0).comp continuous_fst).comp_continuousOn hqStar.1)
    have hΔr_cont : ContinuousOn Δr (Icc 0 T) :=
      (((continuous_apply 0).comp continuous_snd).comp_continuousOn hq.1).sub
        (((continuous_apply 0).comp continuous_snd).comp_continuousOn hqStar.1)
    have hZ_cont : ContinuousOn Z (Icc 0 T) := hΔr_cont.add (continuousOn_const.mul hΔp_cont)
    have hZ_eq : ∀ t ∈ Icc 0 T,
        Z t = r 0 * lam₀ * (∫ s in (0 : ℝ)..t, Δp s) - lam₀ * (∫ s in (0 : ℝ)..t, Z s) := by
      intro t ht
      have h1 := reentrant_weighted_return_identity hq 0 ht
      have h2 := reentrant_weighted_return_identity hqStar 0 ht
      have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have hΔp_i : IntervalIntegrable Δp volume 0 t := (hΔp_cont.mono hsub).intervalIntegrable
      have hΔr_i : IntervalIntegrable Δr volume 0 t := (hΔr_cont.mono hsub).intervalIntegrable
      have hq2_i : IntervalIntegrable (fun s ↦ (q s).2 0) volume 0 t :=
        ((((continuous_apply 0).comp continuous_snd).comp_continuousOn hq.1).mono
          hsub).intervalIntegrable
      have hqS2_i : IntervalIntegrable (fun s ↦ (qStar s).2 0) volume 0 t :=
        ((((continuous_apply 0).comp continuous_snd).comp_continuousOn hqStar.1).mono
          hsub).intervalIntegrable
      have hZ_int : ∫ s in (0 : ℝ)..t, Z s =
          (∫ s in (0 : ℝ)..t, Δr s) + r 0 * (∫ s in (0 : ℝ)..t, Δp s) := by
        rw [show Z = (fun s ↦ Δr s + r 0 * Δp s) from rfl,
          intervalIntegral.integral_add hΔr_i (hΔp_i.const_mul (r 0)),
          intervalIntegral.integral_const_mul]
      have hΔr_int : ∫ s in (0 : ℝ)..t, Δr s =
          (∫ s in (0 : ℝ)..t, (q s).2 0) - ∫ s in (0 : ℝ)..t, (qStar s).2 0 :=
        intervalIntegral.integral_sub hq2_i hqS2_i
      dsimp only [Z, Δr, Δp, lam₀] at hZ_int ⊢
      rw [hZ_int, hΔr_int]
      linear_combination h1 - h2
    let Δp' : ℝ → ℝ := fun s ↦ Δp (projIcc 0 T hT s)
    let Z' : ℝ → ℝ := fun s ↦ Z (projIcc 0 T hT s)
    have hΔp'_cont : Continuous Δp' :=
      hΔp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun _ ↦ Subtype.mem _
    have hZ'_cont : Continuous Z' :=
      hZ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
    let G : ℝ → ℝ := fun t ↦
      r 0 * lam₀ * (∫ s in (0 : ℝ)..t, Δp' s) - lam₀ * (∫ s in (0 : ℝ)..t, Z' s)
    let Φ : ℝ → ℝ := fun t ↦ Real.exp (lam₀ * t) * G t
    have hG_deriv : ∀ t, HasDerivAt G (r 0 * lam₀ * Δp' t - lam₀ * Z' t) t := fun t ↦
      (((hΔp'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul (r 0 * lam₀)).sub
        (((hZ'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul lam₀)
    have hΦ_cont : Continuous Φ :=
      (by fun_prop : Continuous (fun t ↦ Real.exp (lam₀ * t))).mul
        (continuous_iff_continuousAt.2 fun t ↦ (hG_deriv t).continuousAt)
    have hG_eq_Z : ∀ t ∈ Icc 0 T, G t = Z t := fun t ht ↦ by
      have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      have h1 : ∫ s in (0 : ℝ)..t, Δp' s = ∫ s in (0 : ℝ)..t, Δp s :=
        intervalIntegral.integral_congr fun s hs ↦ by simp [Δp', projIcc_of_mem hT (hsub hs)]
      have h2 : ∫ s in (0 : ℝ)..t, Z' s = ∫ s in (0 : ℝ)..t, Z s :=
        intervalIntegral.integral_congr fun s hs ↦ by simp [Z', projIcc_of_mem hT (hsub hs)]
      dsimp only [G]; rw [h1, h2, ← hZ_eq t ht]
    have hΦ_eq_Z : ∀ t ∈ Icc 0 T, Φ t = Real.exp (lam₀ * t) * Z t := fun t ht ↦ by
      dsimp only [Φ]; rw [hG_eq_Z t ht]
    have hΦ_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt Φ (Real.exp (lam₀ * t) * (r 0 * lam₀ * Δp t)) t := fun t ht ↦ by
      have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hd_exp : HasDerivAt (fun x ↦ Real.exp (lam₀ * x)) (lam₀ * Real.exp (lam₀ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam₀).exp
      have hd_prod := hd_exp.mul (hG_deriv t)
      have hproj_eq : Δp' t = Δp t ∧ Z' t = Z t := by simp [Δp', Z', projIcc_of_mem hT ht_icc]
      convert hd_prod using 1
      rw [hG_eq_Z t ht_icc, hproj_eq.1, hproj_eq.2]; ring
    have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hΦ_cont.continuousOn
        (fun t ht ↦ (hΦ_deriv t (interior_Icc (a := 0) (b := T) ▸
          ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_oo : t ∈ Ioo 0 T := interior_Icc (a := 0) (b := T) ▸ ht
      rw [(hΦ_deriv t ht_oo).deriv]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (hr₀' 0) hlam₀_pos.le)
          (sub_nonneg.2 (hΔp_nn t (Ioo_subset_Icc_self ht_oo))))
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hΦ0 : Φ 0 = 0 := by simp [Φ, G]
    have hΦ_ge : 0 ≤ Real.exp (lam₀ * t) * Z t := by
      rw [← hΦ_eq_Z t ht, ← hΦ0]; exact hΦ_mono h0_mem ht ht.1
    have hZ_nn : 0 ≤ Z t := nonneg_of_mul_nonneg_right hΦ_ge (Real.exp_pos _)
    have hcons1 := reentrant_conservation_identity hq 0 ht
    have hcons2 := reentrant_conservation_identity hqStar 0 ht
    have hsub_u : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hW_eq : W t = (∫ s in (0 : ℝ)..t, u s 0) - ∫ s in (0 : ℝ)..t, uStar s 0 :=
      intervalIntegral.integral_sub (hu0_int.mono_set hsub_u) (huStar0_int.mono_set hsub_u)
    have h_id : -(1 - r 0) * μ * W t = (1 - r 0) * Δp t + Z t := by
      dsimp only [Z, Δp, Δr]; rw [hW_eq]; linear_combination -(hcons1 - hcons2)
    have h1mr : 0 < (1 - r 0) * μ := mul_pos (sub_pos.2 (hr₁' 0)) hμ
    have hprod_nn : 0 ≤ (1 - r 0) * Δp t + Z t :=
      add_nonneg (mul_nonneg (sub_pos.2 (hr₁' 0)).le (sub_nonneg.2 (hΔp_nn t ht))) hZ_nn
    nlinarith
  -- Step 3: Split at `T' = min T τ₂` and compare via `holdingCost_eq` + Fubini swap.
  let T' : ℝ := min T τ₂
  have hT' : 0 ≤ T' := le_min hT (hτ₁_nn.trans hτ₁_le_τ₂)
  have hT'_le_T : T' ≤ T := min_le_left T τ₂
  have hT'_le_τ₂ : T' ≤ τ₂ := min_le_right T τ₂
  have hq_int : IntervalIntegrable (fun t ↦ (q t).1 0 + (q t).1 1) volume 0 T :=
    (((((continuous_apply 0).comp continuous_fst).comp_continuousOn hq.1).add
      (((continuous_apply 1).comp continuous_fst).comp_continuousOn hq.1)).mono
        (uIcc_of_le hT).le).intervalIntegrable
  have hqS_int : IntervalIntegrable (fun t ↦ (qStar t).1 0 + (qStar t).1 1) volume 0 T :=
    (((((continuous_apply 0).comp continuous_fst).comp_continuousOn hqStar.1).add
      (((continuous_apply 1).comp continuous_fst).comp_continuousOn hqStar.1)).mono
        (uIcc_of_le hT).le).intervalIntegrable
  have htail_le : ∫ t in T'..T, ((qStar t).1 0 + (qStar t).1 1) ≤
      ∫ t in T'..T, ((q t).1 0 + (q t).1 1) := by
    rcases le_or_gt T τ₂ with hT_le | hτ₂_lt
    · have hT'_eq : T' = T := min_eq_left hT_le; simp [hT'_eq]
    · have hτ₂_eq : T' = τ₂ := min_eq_right hτ₂_lt.le
      have h0 : ∫ t in T'..T, ((qStar t).1 0 + (qStar t).1 1) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun t ht ↦ ?_),
          intervalIntegral.integral_zero]
        rw [uIcc_of_le hT'_le_T] at ht
        have ht_τ₂ : τ₂ ≤ t := hτ₂_eq ▸ ht.1
        have h10 : (1 - (0 : Fin 2) : Fin 2) = 1 := rfl
        have h1_post : (qStar t).1 1 = 0 := by
          have := hq1_post t ht_τ₂; rwa [h10] at this
        rw [hqp_post t (hτ₁_le_τ₂.trans ht_τ₂), h1_post, add_zero]
      rw [h0]
      refine intervalIntegral.integral_nonneg hT'_le_T fun t ht ↦ ?_
      have ht_icc : t ∈ Icc 0 T := ⟨hT'.trans ht.1, ht.2⟩
      exact add_nonneg (hq.2.2.2.1 t ht_icc 0).1 (hq.2.2.2.1 t ht_icc 1).1
  have hhead_le : holdingCost T' qStar ≤ holdingCost T' q := by
    have hq_sub := isReentrantTrajOn_mono hq hT' hT'_le_T
    have hqS_sub := isReentrantTrajOn_mono hqStar hT' hT'_le_T
    rw [← sub_nonneg, hq_sub.holdingCost_eq hT' (fun i ↦ (hγ i).ne'),
      hqS_sub.holdingCost_eq hT' (fun i ↦ (hγ i).ne')]
    have hu_int_sub : ∀ k, IntervalIntegrable (fun s ↦ u s k) volume 0 T' := fun k ↦
      intervalIntegrable_proj hq_sub.2.1 k
    have huS_int_sub : ∀ k, IntervalIntegrable (fun s ↦ uStar s k) volume 0 T' := fun k ↦
      intervalIntegrable_proj hqS_sub.2.1 k
    have hK_cont : ∀ k, ContinuousOn (fun s ↦ reentrantCumKernel r γ μ k (T' - s)) (uIcc 0 T') :=
      fun k ↦
        ((by rw [reentrantCumKernel_def]; fun_prop : Continuous (reentrantCumKernel r γ μ k)).comp
          (continuous_const.sub continuous_id)).continuousOn
    have h_term_int : ∀ k, IntervalIntegrable
        (fun s ↦ (u s k - uStar s k) * reentrantCumKernel r γ μ k (T' - s)) volume 0 T' :=
      fun k ↦ ((hu_int_sub k).sub (huS_int_sub k)).mul_continuousOn (hK_cont k)
    have hsub_eq : (reentrantInitCost γ q₀ T' +
          ∑ k : Fin 2, ∫ s in (0 : ℝ)..T', u s k * reentrantCumKernel r γ μ k (T' - s)) -
        (reentrantInitCost γ q₀ T' +
          ∑ k : Fin 2, ∫ s in (0 : ℝ)..T', uStar s k * reentrantCumKernel r γ μ k (T' - s)) =
        ∫ s in (0 : ℝ)..T', (u s 0 - uStar s 0) * reentrantCumKernel r γ μ 0 (T' - s) +
          (u s 1 - uStar s 1) * reentrantCumKernel r γ μ 1 (T' - s) := by
      simp only [Fin.sum_univ_two, add_sub_add_left_eq_sub]
      have hd0 : (∫ s in (0 : ℝ)..T', u s 0 * reentrantCumKernel r γ μ 0 (T' - s)) -
            (∫ s in (0 : ℝ)..T', uStar s 0 * reentrantCumKernel r γ μ 0 (T' - s)) =
          ∫ s in (0 : ℝ)..T', (u s 0 - uStar s 0) * reentrantCumKernel r γ μ 0 (T' - s) := by
        rw [← intervalIntegral.integral_sub ((hu_int_sub 0).mul_continuousOn (hK_cont 0))
          ((huS_int_sub 0).mul_continuousOn (hK_cont 0))]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      have hd1 : (∫ s in (0 : ℝ)..T', u s 1 * reentrantCumKernel r γ μ 1 (T' - s)) -
            (∫ s in (0 : ℝ)..T', uStar s 1 * reentrantCumKernel r γ μ 1 (T' - s)) =
          ∫ s in (0 : ℝ)..T', (u s 1 - uStar s 1) * reentrantCumKernel r γ μ 1 (T' - s) := by
        rw [← intervalIntegral.integral_sub ((hu_int_sub 1).mul_continuousOn (hK_cont 1))
          ((huS_int_sub 1).mul_continuousOn (hK_cont 1))]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      calc ((∫ s in (0 : ℝ)..T', u s 0 * reentrantCumKernel r γ μ 0 (T' - s)) +
              ∫ s in (0 : ℝ)..T', u s 1 * reentrantCumKernel r γ μ 1 (T' - s)) -
            ((∫ s in (0 : ℝ)..T', uStar s 0 * reentrantCumKernel r γ μ 0 (T' - s)) +
              ∫ s in (0 : ℝ)..T', uStar s 1 * reentrantCumKernel r γ μ 1 (T' - s))
          = ((∫ s in (0 : ℝ)..T', u s 0 * reentrantCumKernel r γ μ 0 (T' - s)) -
              ∫ s in (0 : ℝ)..T', uStar s 0 * reentrantCumKernel r γ μ 0 (T' - s)) +
            ((∫ s in (0 : ℝ)..T', u s 1 * reentrantCumKernel r γ μ 1 (T' - s)) -
              ∫ s in (0 : ℝ)..T', uStar s 1 * reentrantCumKernel r γ μ 1 (T' - s)) := by ring
        _ = (∫ s in (0 : ℝ)..T', (u s 0 - uStar s 0) * reentrantCumKernel r γ μ 0 (T' - s)) +
            ∫ s in (0 : ℝ)..T', (u s 1 - uStar s 1) * reentrantCumKernel r γ μ 1 (T' - s) := by
              rw [hd0, hd1]
        _ = ∫ s in (0 : ℝ)..T', (u s 0 - uStar s 0) * reentrantCumKernel r γ μ 0 (T' - s) +
            (u s 1 - uStar s 1) * reentrantCumKernel r γ μ 1 (T' - s) := by
              exact (intervalIntegral.integral_add (h_term_int 0) (h_term_int 1)).symm
    rw [hsub_eq]
    have hdiff_int : IntervalIntegrable
        (fun s ↦ -(u s 0 - uStar s 0) *
          (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s)))
        volume 0 T' :=
      (((hu_int_sub 0).sub (huS_int_sub 0)).neg).mul_continuousOn ((hK_cont 1).sub (hK_cont 0))
    have hpointwise : ∫ s in (0 : ℝ)..T', -(u s 0 - uStar s 0) *
          (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s)) ≤
        ∫ s in (0 : ℝ)..T', (u s 0 - uStar s 0) * reentrantCumKernel r γ μ 0 (T' - s) +
          (u s 1 - uStar s 1) * reentrantCumKernel r γ μ 1 (T' - s) := by
      rw [intervalIntegral.integral_of_le hT', intervalIntegral.integral_of_le hT',
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_ae_restrict
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT').1 hdiff_int).mono_set
          Ioo_subset_Ioc_self)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT').1
          ((h_term_int 0).add (h_term_int 1))).mono_set Ioo_subset_Ioc_self) ?_
      have hne : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), s ∉ ({τ₁} : Set ℝ) := by
        rw [ae_iff]; simp [(Set.finite_singleton τ₁).measure_zero]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with s hs hs_ne
      have hs_icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hT'_le_T⟩
      have hsum_star : uStar s 0 + uStar s 1 = 1 := by
        rcases lt_or_gt_of_ne (by simpa using hs_ne : s ≠ τ₁) with hlt | hgt
        · have h_pre := hu_pre s ⟨hs.1.le, hlt⟩
          have h10 : (1 - (0 : Fin 2) : Fin 2) = 1 := rfl
          rw [h10] at h_pre; linarith [h_pre.1, h_pre.2]
        · have h_mid := hu_mid s ⟨hgt.le, hs.2.trans_le hT'_le_τ₂⟩
          have h10 : (1 - (0 : Fin 2) : Fin 2) = 1 := rfl
          rwa [h10] at h_mid
      have hu_sum : u s 0 + u s 1 ≤ 1 := (hq.2.2.1 s hs_icc).2
      have hK1_le : reentrantCumKernel r γ μ 1 (T' - s) ≤ 0 :=
        reentrantCumKernel_nonpos (fun k ↦ (hr₁' k).le) hr₀' hγ hμ 1 (sub_nonneg.2 hs.2.le)
      nlinarith
    let w : ℝ → ℝ := fun t ↦ μ * (r 1 * (1 - Real.exp (-γ 1 * (T' - t))) -
      r 0 * (1 - Real.exp (-γ 0 * (T' - t))))
    have hw_cont : Continuous w := by dsimp only [w]; fun_prop
    have hswap := intervalIntegral_mul_kernel_swap hT' (k := fun _ ↦ (1 : ℝ))
      (hw_cont.intervalIntegrable 0 T') continuous_const ((hu_int_sub 0).sub (huS_int_sub 0))
    simp only [mul_one, one_mul] at hswap
    have hker_eq : ∀ s ∈ uIcc 0 T',
        (∫ t in s..T', w t) * (u s 0 - uStar s 0) =
          (u s 0 - uStar s 0) *
            (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s)) :=
      fun s _ ↦ by
      rw [mul_comm]; congr 1
      have hderiv_K : ∀ t, HasDerivAt
          (fun x ↦ -(reentrantCumKernel r γ μ 1 (T' - x) - reentrantCumKernel r γ μ 0 (T' - x)))
          (w t) t := fun t ↦ by
        have h1 := (hasDerivAt_reentrantCumKernel (r := r) μ (hγ 1).ne' (T' - t)).comp t
          ((hasDerivAt_id t).const_sub T')
        have h0 := (hasDerivAt_reentrantCumKernel (r := r) μ (hγ 0).ne' (T' - t)).comp t
          ((hasDerivAt_id t).const_sub T')
        have hw_eq : -(reentrantKernel r γ μ 1 (T' - t) * -1 -
            reentrantKernel r γ μ 0 (T' - t) * -1) = w t := by
          simp only [w, reentrantKernel_apply]; ring
        exact ((h1.sub h0).neg).congr_deriv hw_eq
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_K t)
        (hw_cont.intervalIntegrable s T')]
      simp only [sub_self, reentrantCumKernel_zero, neg_zero, zero_sub, neg_neg]
    have hswap_eq : ∫ t in (0 : ℝ)..T', w t * W t =
        ∫ s in (0 : ℝ)..T', (u s 0 - uStar s 0) *
          (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s)) := by
      rw [← intervalIntegral.integral_congr hker_eq]
      exact hswap
    have hW_int_nonpos : ∫ t in (0 : ℝ)..T', w t * W t ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hT' fun t ht ↦ ?_
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hμ.le (reentrantCumKernel_sub_deriv_nonneg hr₀ hr_lt hγ hκ (sub_nonneg.2 ht.2)))
        (hW_nonpos t ⟨ht.1, ht.2.trans hT'_le_T⟩))
    have hneg_nn : 0 ≤ ∫ s in (0 : ℝ)..T', -(u s 0 - uStar s 0) *
        (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s)) := by
      have heq : (fun s ↦ -(u s 0 - uStar s 0) *
          (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s))) =
          fun s ↦ -((u s 0 - uStar s 0) *
          (reentrantCumKernel r γ μ 1 (T' - s) - reentrantCumKernel r γ μ 0 (T' - s))) := by
        ext s; ring
      rw [heq, intervalIntegral.integral_neg, ← hswap_eq]; linarith
    exact hneg_nn.trans hpointwise
  have hsub_u_T' : uIcc 0 T' ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT', uIcc_of_le hT]; exact Icc_subset_Icc_right hT'_le_T
  have hsub_u_tail : uIcc T' T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT'_le_T, uIcc_of_le hT]; exact Icc_subset_Icc_left hT'
  have hsplit_q : holdingCost T q =
      holdingCost T' q + ∫ t in T'..T, ((q t).1 0 + (q t).1 1) := by
    simp only [holdingCost_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hq_int.mono_set hsub_u_T') (hq_int.mono_set hsub_u_tail)).symm
  have hsplit_qS : holdingCost T qStar =
      holdingCost T' qStar + ∫ t in T'..T, ((qStar t).1 0 + (qStar t).1 1) := by
    simp only [holdingCost_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hqS_int.mono_set hsub_u_T') (hqS_int.mono_set hsub_u_tail)).symm
  linarith

/-- Theorem `\ref{thm:opt_policy}` Part (1): when $0 < r_0 < r_1 < 1$, $\gamma_i > 0$, $\mu > 0$,
and $\kappa_0 \le \kappa_1$, the fixed priority policy prioritizing class `0` is an optimal policy
(`IsOptimalPolicy`). -/
theorem fixedPriorityPolicy_zero_isOptimalPolicy {r γ : Fin 2 → ℝ} {μ : ℝ}
    (hr₀ : ∀ i, 0 < r i) (hr_lt : r 0 < r 1) (hr₁ : r 1 < 1)
    (hγ : ∀ i, 0 < γ i) (hμ : 0 < μ)
    (hκ : effectiveReturnRate r γ 0 ≤ effectiveReturnRate r γ 1) :
    IsOptimalPolicy r γ μ (fixedPriorityPolicy γ μ 0) := by
  intro q₀ hq₀
  obtain ⟨qStar, uStar, hpol, hopt⟩ :=
    holdingCost_le_of_fixedPriorityZero hr₀ hr_lt hr₁ hγ hμ hκ hq₀
  refine ⟨qStar, uStar, hpol, eventually_ge_atTop 0 |>.mono fun T hT ↦ ?_⟩
  exact ⟨(hpol T hT).1, hopt T hT⟩

end Papers.arxiv_2509_11383
