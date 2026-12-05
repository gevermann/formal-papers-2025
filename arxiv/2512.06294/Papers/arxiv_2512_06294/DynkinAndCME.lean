module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.StochasticIntegrals

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dynkin's Formula and the Chemical Master Equation

Time-windowed compensated counting zero-mean identities, Dynkin's formula for bounded observables,
and the forward Chemical Master Equation (`eq:cme`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.IsInhomogeneousReactionProcess.integral_compensated_Ioc_eq_zero`,
  `IsReactionProcess.integral_compensated_Ioc_eq_zero`,
  `IsReactionProcess.integral_compensated_state_eq_zero`: zero-mean compensated counting integrals
  over arbitrary subintervals `(a, b] ⊆ (0, T]`.
* `Papers.arxiv_2512_06294.IsReactionProcess.dynkin_formula_of_integrable`,
  `IsReactionProcess.dynkin_formula`, `IsReactionProcess.integrable_prod_propensity`,
  `IsReactionProcess.dynkin_formula_integral`: Dynkin's formula for reaction jump processes
  (`eq:2061`).
* `Papers.arxiv_2512_06294.IsReactionProcess.hasDerivWithinAt_transitionKernel`: forward
  Chemical Master Equation `d/dt K(x, y, t) = ℚ K(x, ·, t)(y)` (`eq:cme`).

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:cme`) and (`eq:2061`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section Helpers

/-- Uncurrying a state-indexed family of measurable functions `ℝ → ℝ` on discrete `ℕ^N × ℝ`
is measurable. -/
lemma measurable_uncurry_discrete {N : ℕ} (Φ : (Fin N → ℕ) → ℝ → ℝ)
    (hΦ : ∀ y, Measurable (Φ y)) : Measurable (Function.uncurry Φ) := by
  intro U hU
  have hset : (Function.uncurry Φ) ⁻¹' U = ⋃ y : Fin N → ℕ, ({y} ×ˢ (Φ y ⁻¹' U)) := by
    ext ⟨y, s⟩; simp
  rw [hset]
  exact MeasurableSet.iUnion fun y ↦ (MeasurableSet.singleton y).prod ((hΦ y) hU)

private lemma aesm_indicator_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T a b : ℝ} {H : ℝ → Ω → ℝ}
    (hH : AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Set.Ioc 0 T)).prod P)) :
    AEStronglyMeasurable
      (Function.uncurry (fun s ω ↦ (Set.Ioc a b).indicator (fun u ↦ H u ω) s))
      ((volume.restrict (Set.Ioc 0 T)).prod P) := by
  have hind : (Function.uncurry (fun s ω ↦ (Set.Ioc a b).indicator (fun u ↦ H u ω) s)) =
      {p : ℝ × Ω | p.1 ∈ Set.Ioc a b}.indicator (Function.uncurry H) := by
    ext ⟨s, ω⟩
    by_cases hs : s ∈ Set.Ioc a b
    · have hs' : (s, ω) ∈ {p : ℝ × Ω | p.1 ∈ Set.Ioc a b} := hs
      rw [Function.uncurry_apply_pair, Set.indicator_of_mem hs, Set.indicator_of_mem hs',
        Function.uncurry_apply_pair]
    · have hs' : (s, ω) ∉ {p : ℝ × Ω | p.1 ∈ Set.Ioc a b} := hs
      rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  rw [hind]; exact hH.indicator (measurableSet_Ioc.preimage measurable_fst)

private lemma isStrictlyPastDependent_indicator_Ioc {N M : ℕ} {Ω : Type*}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ} {a b : ℝ}
    (H : ℝ → Ω → ℝ) (hH : IsStrictlyPastDependent X R H) :
    IsStrictlyPastDependent X R (fun s ω ↦ (Set.Ioc a b).indicator (fun u ↦ H u ω) s) := by
  rw [isStrictlyPastDependent_def] at hH ⊢
  intro s ω₁ ω₂ hs hpast
  by_cases hsI : s ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hsI, Set.indicator_of_mem hsI, hH hs hpast]
  · rw [Set.indicator_of_notMem hsI, Set.indicator_of_notMem hsI]

/-- The pre-jump state `rtcPreJumpState net x R` is locally constant from the left at any `s`. -/
lemma rtcPreJumpState_eventuallyEq_left {N M : ℕ} (net : StochasticReactionNetwork N M)
    (x : Fin N → ℕ) {R : Fin M → ℝ → ℕ} (hmono : ∀ k : Fin M, Monotone (R k)) (s : ℝ) :
    (fun t ↦ rtcPreJumpState net x R t) =ᶠ[nhdsWithin s (Set.Iio s)]
      fun _ ↦ rtcPreJumpState net x R s := by
  classical
  choose δ hδpos hδeq using fun k : Fin M ↦ exists_Ioo_eq_leftCount (hmono k) s
  let δ_min : ℝ := if hM : (Finset.univ : Finset (Fin M)).Nonempty then
    ((Finset.univ : Finset (Fin M)).image δ).min' (Finset.image_nonempty.mpr hM) else 1
  have hδmin_pos : 0 < δ_min := by
    by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
    · simp only [δ_min, dite_eq_left hM, Finset.lt_min'_iff]
      rintro d hd; rcases Finset.mem_image.mp hd with ⟨k, _, rfl⟩; exact hδpos k
    · simp [δ_min, dite_eq_right hM]
  have hδmin_le : ∀ k : Fin M, δ_min ≤ δ k := fun k ↦ by
    have hM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨k, Finset.mem_univ k⟩
    simp only [δ_min, dite_eq_left hM]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [Ioo_mem_nhds (sub_lt_self s hδmin_pos) (lt_add_one s)] with t ht hts
  have hlt_eq : ∀ k : Fin M, leftCount (R k) t = leftCount (R k) s := fun k ↦ by
    apply le_antisymm
    · rw [leftCount_def]
      refine csSup_le ⟨R k (t - 1), t - 1, sub_lt_self t zero_lt_one, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩; exact le_leftCount_of_lt (hmono k) (hv.trans hts)
    · have hlt1 : s - δ k < t := lt_of_le_of_lt (sub_le_sub_left (hδmin_le k) s) ht.1
      have h_sub : (max (s - δ k) (t - 1) + t) / 2 < t := by
        linarith [max_lt hlt1 (sub_lt_self t zero_lt_one)]
      have h_in2 : (max (s - δ k) (t - 1) + t) / 2 ∈ Set.Ioo (s - δ k) s :=
        ⟨by linarith [le_max_left (s - δ k) (t - 1)], h_sub.trans hts⟩
      rw [← hδeq k _ h_in2]; exact le_leftCount_of_lt (hmono k) h_sub
  ext i; simp only [rtcPreJumpState_apply, hlt_eq]

/-- Truncating the integrand of `countingIntegral` to `Set.Icc a b` leaves the integral over
`(a, s]` unchanged whenever `s ≤ b`. -/
lemma countingIntegral_ite_Icc_eq {C : ℝ → ℕ} (hmono : Monotone C) {a b s : ℝ}
    (hsb : s ≤ b) (φ : ℝ → ℝ) :
    countingIntegral C (fun u ↦ if u ∈ Set.Icc a b then φ u else 0) a s =
      countingIntegral C φ a s := by
  rw [countingIntegral_eq_sum_toFinset hmono, countingIntegral_eq_sum_toFinset hmono]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Set.Finite.mem_toFinset] at hu
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hu.1.1.le, hu.1.2.trans hsb⟩).elim]

private lemma intervalIntegral_ite_Icc_eq {a b : ℝ} (hab : a ≤ b) (ψ φ : ℝ → ℝ) :
    (∫ s in a..b, ψ s * (if s ∈ Set.Icc a b then φ s else 0)) = ∫ s in a..b, ψ s * φ s := by
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hsI ↦ ?_)
  rw [Set.uIoc_of_le hab] at hsI
  rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hsI.1.le, hsI.2⟩).elim]

/-- Truncating the integrand of `compensatedIntegral` to `Set.Icc a b` leaves the compensated
integral over `(a, b]` unchanged when `a ≤ b`. -/
lemma compensatedIntegral_ite_Icc_eq {C : ℝ → ℕ} (hmono : Monotone C) {a b : ℝ}
    (hab : a ≤ b) (lam φ : ℝ → ℝ) :
    compensatedIntegral C lam (fun s ↦ if s ∈ Set.Icc a b then φ s else 0) a b =
      compensatedIntegral C lam φ a b := by
  simp only [compensatedIntegral_apply, countingIntegral_ite_Icc_eq hmono le_rfl,
    intervalIntegral_ite_Icc_eq hab]

/-- Monotonicity of non-negative integrated propensity: `∫_a^s λ_k(X(u)) du ≤ ∫_0^b λ_k(X(u)) du`
for `0 ≤ a ≤ s ≤ b`. -/
lemma intervalIntegral_propensity_le_zero {N M : ℕ} {net : StochasticReactionNetwork N M}
    {x : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)} {R : Fin M → ℝ → ℕ}
    (htraj : IsReactionTrajectory net x X R) (k : Fin M) {a s b : ℝ}
    (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b) :
    (∫ u in a..s, net.propensity k (X u)) ≤ ∫ u in (0 : ℝ)..b, net.propensity k (X u) := by
  have ii : ∀ {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ b →
      IntervalIntegrable (fun u ↦ net.propensity k (X u)) volume l r := fun hl hlr hrb ↦
    (htraj.toOn b).intervalIntegrable_comp_state hl hlr hrb
      (φ := fun y _ ↦ net.propensity k y) fun _ ↦ continuousOn_const.intervalIntegrable
  have h0a_nn : 0 ≤ ∫ u in (0 : ℝ)..a, net.propensity k (X u) :=
    intervalIntegral.integral_nonneg ha fun _ _ ↦ net.propensity_nonneg k _
  have hsb_nn : 0 ≤ ∫ u in s..b, net.propensity k (X u) :=
    intervalIntegral.integral_nonneg hsb fun _ _ ↦ net.propensity_nonneg k _
  have h0s_eq := intervalIntegral.integral_add_adjacent_intervals
    (ii le_rfl ha (has.trans hsb)) (ii ha has hsb)
  have h0b_eq := intervalIntegral.integral_add_adjacent_intervals
    (ii le_rfl (ha.trans has) hsb) (ii (ha.trans has) hsb le_rfl)
  linarith

/-- Uniform pathwise bound on `|countingIntegral C φ a b|` for bounded integrands `|φ| ≤ B`. -/
lemma countingIntegral_abs_le_const_mul {C : ℝ → ℕ} (hmono : Monotone C)
    (hrc : ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → C u = C s) {a b B : ℝ} (hab : a ≤ b)
    (hB0 : 0 ≤ B) (φ : ℝ → ℝ) (hφ : ∀ s ∈ Set.Ioc a b, |φ s| ≤ B) :
    |countingIntegral C φ a b| ≤ B * ((C b : ℝ) + (C a : ℝ)) := by
  calc |countingIntegral C φ a b|
      ≤ countingIntegral C (fun _ ↦ B) a b := by
        rw [countingIntegral_eq_sum_toFinset hmono, countingIntegral_eq_sum_toFinset hmono]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
        rw [Set.Finite.mem_toFinset] at hs
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hφ s hs.1) (Nat.cast_nonneg _)
    _ = B * ((C b : ℝ) - (C a : ℝ)) := by
        have hmul : (fun _ : ℝ ↦ B) = fun _ ↦ B * 1 := by ext; ring
        rw [hmul, countingIntegral_const_mul hmono, countingIntegral_one hmono hrc hab]
    _ ≤ B * ((C b : ℝ) + (C a : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hB0
        linarith [Nat.cast_nonneg (C a) (α := ℝ)]

/-- Triangle inequality and nonnegativity for the counting integral of `|Φ|`. -/
lemma countingIntegral_abs_le_nonneg {C : ℝ → ℕ} (hmono : Monotone C)
    (Φ : ℝ → ℝ) (a b : ℝ) :
    |countingIntegral C Φ a b| ≤ countingIntegral C (fun s ↦ |Φ s|) a b ∧
      0 ≤ countingIntegral C (fun s ↦ |Φ s|) a b := by
  rw [countingIntegral_eq_sum_toFinset hmono, countingIntegral_eq_sum_toFinset hmono]
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_),
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)⟩
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Pathwise bound on `|∫_a^b λ_k(X(s)) φ(s) ds|` by `B * ∫_0^b λ_k(X(s)) ds` when `|φ| ≤ B`
on `(a, b]`. -/
lemma intervalIntegral_propensity_mul_abs_le {N M : ℕ}
    {net : StochasticReactionNetwork N M} {x : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)}
    {R : Fin M → ℝ → ℕ} (htraj : IsReactionTrajectory net x X R) (k : Fin M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {B : ℝ} (hB0 : 0 ≤ B) (φ : ℝ → ℝ)
    (h1_ii : IntervalIntegrable (fun s ↦ net.propensity k (X s) * φ s) volume a b)
    (hφ : ∀ s ∈ Set.Ioc a b, |φ s| ≤ B) :
    |∫ s in a..b, net.propensity k (X s) * φ s| ≤
      B * ∫ s in (0 : ℝ)..b, net.propensity k (X s) := by
  have h2_ii : IntervalIntegrable (fun s ↦ B * net.propensity k (X s)) volume a b :=
    (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
      (φ := fun y _ ↦ B * net.propensity k y) fun _ ↦ continuousOn_const.intervalIntegrable
  calc |∫ s in a..b, net.propensity k (X s) * φ s|
      ≤ ∫ s in a..b, |net.propensity k (X s) * φ s| := by
        rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ s in a..b, B * net.propensity k (X s) := by
        refine intervalIntegral.integral_mono_ae_restrict hab h1_ii.norm h2_ii ?_
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
        change ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
          |net.propensity k (X s) * φ s| ≤ B * net.propensity k (X s)
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
        rw [abs_mul, abs_of_nonneg (net.propensity_nonneg k _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hφ s hs) (net.propensity_nonneg k _)
    _ = B * ∫ s in a..b, net.propensity k (X s) := intervalIntegral.integral_const_mul B _
    _ ≤ B * ∫ s in (0 : ℝ)..b, net.propensity k (X s) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_propensity_le_zero htraj k ha hab le_rfl) hB0

/-- `AEStronglyMeasurable` property of `countingIntegral (R k · ω) (Φ · ω) a b` when `Φ s` is
measurable for each `s ∈ (a, b]` and `s ↦ Φ s ω` is a.e. left-continuous on `(a, b]`. -/
lemma aesm_countingIntegral_of_tendsto_left {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (k : Fin M) {a b : ℝ} (hab : a ≤ b) (Φ : ℝ → Ω → ℝ)
    (hΦ_meas : ∀ s ∈ Set.Ioc a b, AEStronglyMeasurable (Φ s) (P x))
    (hΦ_left : ∀ᵐ ω ∂(P x),
      ∀ s ∈ Set.Ioc a b, Tendsto (Φ · ω) (nhdsWithin s (Set.Iio s)) (𝓝 (Φ s ω))) :
    AEStronglyMeasurable (fun ω ↦ countingIntegral (R k · ω) (Φ · ω) a b) (P x) := by
  classical
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hz : (fun ω ↦ countingIntegral (R k · ω) (Φ · ω) a a) = fun _ ↦ 0 := by
      ext ω; exact countingIntegral_eq_zero_of_ge le_rfl
    rw [hz]; exact aestronglyMeasurable_const
  · let grid (n j : ℕ) : ℝ := a + (b - a) * (j : ℝ) / ((2 ^ n : ℕ) : ℝ)
    let S_n (n : ℕ) (ω : Ω) : ℝ :=
      ∑ j ∈ Finset.range (2 ^ n), ((R k (grid n (j + 1)) ω : ℝ) - (R k (grid n j) ω : ℝ)) *
        (if grid n j ∈ Set.Ioc a b then Φ (grid n j) ω else 0)
    have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S_n n) (P x) := fun n ↦ by
      refine Finset.aestronglyMeasurable_fun_sum (Finset.range (2 ^ n)) fun j _ ↦ ?_
      have hRm (t : ℝ) : Measurable (fun ω ↦ (R k t ω : ℝ)) :=
        (measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
          ((hproc.measurable_count k).comp (measurable_const.prodMk measurable_id))
      have hΦ_tL : AEStronglyMeasurable
          (fun ω ↦ if grid n j ∈ Set.Ioc a b then Φ (grid n j) ω else 0) (P x) := by
        by_cases htL : grid n j ∈ Set.Ioc a b
        · simp only [ite_eq_left_iff.mpr fun h ↦ (h htL).elim]; exact hΦ_meas _ htL
        · simp only [ite_eq_right_iff.mpr fun h ↦ (htL h).elim]; exact aestronglyMeasurable_const
      exact ((hRm _).sub (hRm _)).aestronglyMeasurable.mul hΦ_tL
    refine aestronglyMeasurable_of_tendsto_ae atTop hS_meas ?_
    refine ((hproc.ae_trajectory x).and hΦ_left).mono fun ω ⟨htraj, hleft⟩ ↦ ?_
    let J := (finite_jumpSet_Ioc (htraj.count_mono k) a b).toFinset
    let F_pts := insert a (insert b J)
    have ha_mem : a ∈ F_pts := Finset.mem_insert_self a _
    have hb_mem : b ∈ F_pts := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
    let P_pairs := (F_pts ×ˢ F_pts).filter (fun p ↦ p.1 < p.2)
    have hP_ne : P_pairs.Nonempty := ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, hab_lt⟩⟩
    let δ_min : ℝ := (P_pairs.image (fun p ↦ p.2 - p.1)).min' (Finset.image_nonempty.mpr hP_ne)
    have hδ_pos : 0 < δ_min := by
      rw [Finset.lt_min'_iff]; rintro d hd; rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      exact sub_pos.mpr (Finset.mem_filter.mp hp).2
    have hδ_le : ∀ u v : ℝ, u ∈ F_pts → v ∈ F_pts → u < v → δ_min ≤ v - u := fun u v hu hv huv ↦
      Finset.min'_le _ (v - u) (Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩)
    have hpow : Tendsto (fun n : ℕ ↦ (b - a) / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have h_ev : ∀ᶠ n : ℕ in atTop, ∃ inj : J → ℝ,
        S_n n ω = ∑ u : J, (countingJump (R k · ω) u.1 : ℝ) * Φ (inj u) ω ∧
        ∀ u : J, inj u ∈ Set.Ioo a u.1 ∧ u.1 - inj u ≤ (b - a) / ((2 ^ n : ℕ) : ℝ) := by
      filter_upwards [hpow.eventually (gt_mem_nhds (half_pos hδ_pos))] with n hn
      let mesh : ℝ := (b - a) / ((2 ^ n : ℕ) : ℝ)
      have hgrid_step : ∀ j : ℕ, grid n (j + 1) - grid n j = mesh := fun j ↦ by
        simp only [grid, mesh, Nat.cast_add, Nat.cast_one]; ring
      have hgrid_mono : Monotone (grid n) := fun j₁ j₂ hj ↦ by simp only [grid]; gcongr
      have hgrid_0 : grid n 0 = a := by simp [grid]
      have hgrid_end : grid n (2 ^ n) = b := by
        simp only [grid, Nat.cast_pow, Nat.cast_ofNat]; field_simp; ring
      have hgrid_bounds : ∀ j ∈ Finset.range (2 ^ n), a ≤ grid n j ∧ grid n (j + 1) ≤ b :=
        fun j hj ↦ ⟨hgrid_0 ▸ hgrid_mono (Nat.zero_le _),
          hgrid_end ▸ hgrid_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))⟩
      have hcell : ∀ u ∈ J, ∃! j ∈ Finset.range (2 ^ n),
          grid n j < u ∧ u ≤ grid n (j + 1) := fun u hu ↦ by
        have huI : u ∈ Set.Ioc a b := ((Set.Finite.mem_toFinset _).mp hu).1
        have hS : (Finset.filter (fun j ↦ u ≤ grid n (j + 1)) (Finset.range (2 ^ n))).Nonempty :=
          ⟨2 ^ n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.sub_lt (Nat.pow_pos Nat.zero_lt_two) Nat.one_pos), by
            rw [Nat.sub_add_cancel (Nat.pow_pos Nat.zero_lt_two), hgrid_end]; exact huI.2⟩⟩
        let j₀ := (Finset.filter (fun j ↦ u ≤ grid n (j + 1)) (Finset.range (2 ^ n))).min' hS
        have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hS)
        have hj₀_lt : grid n j₀ < u := by
          rcases Nat.eq_zero_or_pos j₀ with hj0 | hjpos
          · rw [hj0, hgrid_0]; exact huI.1
          · by_contra hle; push Not at hle
            have hmem' : j₀ - 1 ∈ Finset.filter (fun j ↦ u ≤ grid n (j + 1))
                (Finset.range (2 ^ n)) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le
                (Nat.sub_lt hjpos Nat.one_pos) (Finset.mem_range.mp hj₀_mem.1).le), ?_⟩
              rw [Nat.sub_add_cancel hjpos]
              exact hle
            have hle' := Finset.min'_le _ (j₀ - 1) hmem'
            omega
        refine ⟨j₀, ⟨hj₀_mem.1, hj₀_lt, hj₀_mem.2⟩, fun j ⟨_, hj1, hj2⟩ ↦ ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hgrid_mono (Nat.succ_le_of_lt hlt); linarith
        · have := hgrid_mono (Nat.succ_le_of_lt hgt); linarith
      choose inj hinj_spec hinj_uniq using hcell
      have hclose_eq : ∀ {u v : ℝ}, u ∈ F_pts → v ∈ F_pts → |u - v| ≤ mesh → u = v := by
        intro u v hu hv hgap; by_contra hne
        have hlt2 : mesh < δ_min / 2 := hn
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hδ_le _ _ hu hv hlt; rw [abs_sub_comm] at hgap
          linarith [le_abs_self (v - u), hδ_pos]
        · have := hδ_le _ _ hv hu hgt; linarith [le_abs_self (u - v), hδ_pos]
      have hinj_inj : Function.Injective (fun u : J ↦
          (⟨inj u.1 u.2, Finset.mem_range.mp (hinj_spec u.1 u.2).1⟩ : Fin (2 ^ n))) := by
        intro u₁ u₂ heq; by_contra hne
        have h1 := (hinj_spec u₁.1 u₁.2).2; have h2 := (hinj_spec u₂.1 u₂.2).2
        have hj_eq : inj u₁.1 u₁.2 = inj u₂.1 u₂.2 := congrArg Fin.val heq
        rw [hj_eq] at h1
        have hgap : |u₁.1 - u₂.1| ≤ mesh := by
          rw [abs_le]; constructor <;> linarith [hgrid_step (inj u₂.1 u₂.2)]
        exact Subtype.coe_ne_coe.mpr hne (hclose_eq
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u₁.2))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u₂.2)) hgap)
      have ha_lt_grid : ∀ u : J, a < grid n (inj u.1 u.2) := fun u ↦ by
        have hb := hgrid_bounds (inj u.1 u.2) (hinj_spec u.1 u.2).1
        have hu_spec := (hinj_spec u.1 u.2).2
        by_contra hle; push Not at hle
        have hgeq : grid n (inj u.1 u.2) = a := le_antisymm hle hb.1
        have hgap : |a - u.1| ≤ mesh := by
          rw [abs_sub_comm, abs_of_pos (by linarith [hu_spec.1])]
          linarith [hu_spec.2, hgrid_step (inj u.1 u.2)]
        exact (by linarith [hu_spec.1] : a ≠ u.1) (hclose_eq ha_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)) hgap)
      have hno_other : ∀ u : J, ∀ v ∈ Set.Ioc (grid n (inj u.1 u.2)) (grid n (inj u.1 u.2 + 1)),
          v ≠ u.1 → countingJump (R k · ω) v = 0 := fun u v hv hvu ↦ by
        by_contra hv0
        have hb := hgrid_bounds (inj u.1 u.2) (hinj_spec u.1 u.2).1
        have hvJ : v ∈ J := (Set.Finite.mem_toFinset _).mpr
          ⟨⟨lt_of_le_of_lt hb.1 hv.1, hv.2.trans hb.2⟩, Nat.pos_of_ne_zero hv0⟩
        have hu_spec := (hinj_spec u.1 u.2).2
        have hgap : |v - u.1| ≤ mesh := by
          rw [abs_le]; constructor <;>
            linarith [hv.1, hv.2, hu_spec.1, hu_spec.2, hgrid_step (inj u.1 u.2)]
        exact hvu (hclose_eq (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvJ))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)) hgap)
      have hterm_at : ∀ u : J,
          ((R k (grid n (inj u.1 u.2 + 1)) ω : ℝ) - (R k (grid n (inj u.1 u.2)) ω : ℝ)) *
              (if grid n (inj u.1 u.2) ∈ Set.Ioc a b then Φ (grid n (inj u.1 u.2)) ω else 0) =
            (countingJump (R k · ω) u.1 : ℝ) * Φ (grid n (inj u.1 u.2)) ω := fun u ↦ by
        have hb := hgrid_bounds (inj u.1 u.2) (hinj_spec u.1 u.2).1
        have hu_spec := (hinj_spec u.1 u.2).2
        have hg_mem : grid n (inj u.1 u.2) ∈ Set.Ioc a b :=
          ⟨ha_lt_grid u, (hgrid_mono (Nat.le_succ _)).trans hb.2⟩
        have hjump_int : (R k (grid n (inj u.1 u.2 + 1)) ω : ℝ) -
            (R k (grid n (inj u.1 u.2)) ω : ℝ) = countingJump (R k · ω) u.1 := by
          rw [← countingIntegral_one (htraj.count_mono k) (htraj.count_right_continuous k)
            (hgrid_mono (Nat.le_succ _)), countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
          rw [Finset.sum_eq_single u.1]
          · simp
          · intro v hv hvu; rw [hno_other u v ((Set.Finite.mem_toFinset _).mp hv).1 hvu]; simp
          · intro hnot; exact (hnot ((Set.Finite.mem_toFinset _).mpr
              ⟨⟨hu_spec.1, hu_spec.2⟩, ((Set.Finite.mem_toFinset _).mp u.2).2⟩)).elim
        rw [hjump_int, ite_eq_left_iff.mpr fun h ↦ (h hg_mem).elim]
      have hterm_non : ∀ j ∈ Finset.range (2 ^ n), (∀ u : J, inj u.1 u.2 ≠ j) →
          ((R k (grid n (j + 1)) ω : ℝ) - (R k (grid n j) ω : ℝ)) *
            (if grid n j ∈ Set.Ioc a b then Φ (grid n j) ω else 0) = 0 := fun j hj hnot ↦ by
        have hno_j : ∀ v ∈ Set.Ioc (grid n j) (grid n (j + 1)), countingJump (R k · ω) v = 0 := by
          intro v hv; by_contra hv0
          have hb := hgrid_bounds j hj
          have hvJ : v ∈ J := (Set.Finite.mem_toFinset _).mpr
            ⟨⟨lt_of_le_of_lt hb.1 hv.1, hv.2.trans hb.2⟩, Nat.pos_of_ne_zero hv0⟩
          exact hnot ⟨v, hvJ⟩ (hinj_uniq v hvJ j ⟨hj, hv.1, hv.2⟩).symm
        rw [eq_of_no_jumps_Ioc (htraj.count_mono k) (htraj.count_right_continuous k) hno_j
          (grid n (j + 1)) ⟨hgrid_mono (Nat.le_succ _), le_rfl⟩, sub_self, zero_mul]
      have hP_sub : J.attach.image (fun u : J ↦ inj u.1 u.2) ⊆ Finset.range (2 ^ n) :=
        fun j hj ↦ by rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩; exact (hinj_spec u.1 u.2).1
      have hS_eq : S_n n ω =
          ∑ u : J, (countingJump (R k · ω) u.1 : ℝ) * Φ (grid n (inj u.1 u.2)) ω := by
        dsimp only [S_n]; rw [← Finset.sum_subset hP_sub]
        · rw [Finset.sum_image]
          · simpa only [Finset.univ_eq_attach] using
              Finset.sum_congr rfl fun (u : J) _ ↦ hterm_at u
          · intro u₁ _ u₂ _ heq; exact hinj_inj (Fin.ext heq)
        · intro j hj hnot; exact hterm_non j hj fun u hu ↦
            hnot (Finset.mem_image.mpr ⟨u, Finset.mem_attach _ u, hu⟩)
      refine ⟨fun u ↦ grid n (inj u.1 u.2), hS_eq, fun u ↦ ⟨⟨ha_lt_grid u,
        (hinj_spec u.1 u.2).2.1⟩, by linarith [(hinj_spec u.1 u.2).2.2, hgrid_step (inj u.1 u.2)]⟩⟩
    have htarget : countingIntegral (R k · ω) (Φ · ω) a b =
        ∑ u : J, (countingJump (R k · ω) u.1 : ℝ) * Φ u.1 ω := by
      rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
      simpa only [Finset.univ_eq_attach] using
        (Finset.sum_attach J fun u ↦ (countingJump (R k · ω) u : ℝ) * Φ u ω).symm
    rw [htarget, Metric.tendsto_atTop]
    intro ε hε
    have h_each : ∀ u : J, ∃ δu > 0, ∀ t ∈ Set.Ioo a u.1, u.1 - t < δu →
        |Φ t ω - Φ u.1 ω| <
          ε / (2 * ((J.card : ℝ) + 1) * ((countingJump (R k · ω) u.1 : ℝ) + 1)) := fun u ↦ by
      have hlt := (Metric.tendsto_nhdsWithin_nhds.mp (hleft u.1
        ((Set.Finite.mem_toFinset _).mp u.2).1))
        (ε / (2 * ((J.card : ℝ) + 1) * ((countingJump (R k · ω) u.1 : ℝ) + 1))) (by positivity)
      obtain ⟨δu, hδu, hδu_spec⟩ := hlt
      refine ⟨δu, hδu, fun t ht hgap ↦ ?_⟩
      have hdist : dist t u.1 < δu := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]; exact hgap
      simpa only [Real.dist_eq] using hδu_spec ht.2 hdist
    choose δu hδu_pos hδu_spec using h_each
    have hmin_delta : ∃ δ > 0, ∀ u : J, δ ≤ δu u := by
      by_cases hJne : Nonempty J
      · refine ⟨((Finset.univ : Finset J).image δu).min' (Finset.image_nonempty.mpr
            Finset.univ_nonempty), ?_, fun u ↦
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))⟩
        rw [gt_iff_lt, Finset.lt_min'_iff]
        rintro d hd; rcases Finset.mem_image.mp hd with ⟨u, _, rfl⟩; exact hδu_pos u
      · exact ⟨1, zero_lt_one, fun u ↦ (hJne ⟨u⟩).elim⟩
    obtain ⟨δ, hδpos, hδle⟩ := hmin_delta
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h_ev
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds hδpos))
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨inj, hS_eq, hinj_spec⟩ := hN₁ n (le_of_max_le_left hn)
    have hmesh_lt : (b - a) / ((2 ^ n : ℕ) : ℝ) < δ := hN₂ n (le_of_max_le_right hn)
    rw [Real.dist_eq]; change |S_n n ω - _| < ε
    rw [hS_eq, ← Finset.sum_sub_distrib]
    have hsum_le := Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset J))
      (f := fun u ↦ (countingJump (R k · ω) u.1 : ℝ) * Φ (inj u) ω -
        (countingJump (R k · ω) u.1 : ℝ) * Φ u.1 ω)
    have hterm_le : ∀ u : J,
        |(countingJump (R k · ω) u.1 : ℝ) * Φ (inj u) ω -
          (countingJump (R k · ω) u.1 : ℝ) * Φ u.1 ω| ≤ ε / (2 * ((J.card : ℝ) + 1)) := fun u ↦ by
      have hdiff := (hδu_spec u (inj u) (hinj_spec u).1
        ((hinj_spec u).2.trans_lt (hmesh_lt.trans_le (hδle u)))).le
      have h1 : (countingJump (R k · ω) u.1 : ℝ) * Φ (inj u) ω -
            (countingJump (R k · ω) u.1 : ℝ) * Φ u.1 ω =
          (countingJump (R k · ω) u.1 : ℝ) * (Φ (inj u) ω - Φ u.1 ω) := by ring
      rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hpos1 : (0 : ℝ) < (countingJump (R k · ω) u.1 : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (J.card : ℝ) + 1 := by positivity
      calc (countingJump (R k · ω) u.1 : ℝ) * |Φ (inj u) ω - Φ u.1 ω|
          ≤ (countingJump (R k · ω) u.1 : ℝ) *
              (ε / (2 * ((J.card : ℝ) + 1) * ((countingJump (R k · ω) u.1 : ℝ) + 1))) := by gcongr
        _ ≤ ((countingJump (R k · ω) u.1 : ℝ) + 1) *
              (ε / (2 * ((J.card : ℝ) + 1) * ((countingJump (R k · ω) u.1 : ℝ) + 1))) := by
            gcongr; linarith
        _ = ε / (2 * ((J.card : ℝ) + 1)) := by field_simp [hpos1.ne', hpos2.ne']
    have hbound : ∑ u : J,
        |(countingJump (R k · ω) u.1 : ℝ) * Φ (inj u) ω -
          (countingJump (R k · ω) u.1 : ℝ) * Φ u.1 ω| ≤ ε / 2 := by
      have hpos2 : (0 : ℝ) < (J.card : ℝ) + 1 := by positivity
      calc _ ≤ ∑ _ : J, (ε / (2 * ((J.card : ℝ) + 1))) :=
              Finset.sum_le_sum fun u _ ↦ hterm_le u
        _ = (J.card : ℝ) * (ε / (2 * ((J.card : ℝ) + 1))) := by simp [Finset.sum_const]
        _ ≤ ((J.card : ℝ) + 1) * (ε / (2 * ((J.card : ℝ) + 1))) := by gcongr; linarith
        _ = ε / 2 := by field_simp [hpos2.ne']
    linarith

/-- Pointwise measurability and `P x`-a.e. agreement of the rational-supremum left count with
`leftCount (R k · ω) s`. -/
lemma aesm_leftCount_at {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (k : Fin M) (s : ℝ) :
    Measurable (fun ω ↦
      (⨆ r : ℚ, if (r : ℝ) < s then (R k r ω : ℕ∞) else 0).toNat) ∧
    (fun ω ↦ (⨆ r : ℚ, if (r : ℝ) < s then (R k r ω : ℕ∞) else 0).toNat) =ᵐ[P x]
      fun ω ↦ leftCount (R k · ω) s := by
  let g (r : ℚ) (ω : Ω) : ℕ := if (r : ℝ) < s then R k r ω else 0
  let Sup (ω : Ω) : ℕ∞ := ⨆ r : ℚ, (g r ω : ℕ∞)
  have hg : ∀ r : ℚ, Measurable (g r) := fun r ↦ by
    by_cases hr : (r : ℝ) < s
    · have heq : g r = fun ω ↦ R k (r : ℝ) ω := by ext ω; simp [g, hr]
      rw [heq]; exact (hproc.measurable_count k).comp (measurable_const.prodMk measurable_id)
    · have heq : g r = fun _ ↦ 0 := by ext ω; simp [g, hr]
      rw [heq]; exact measurable_const
  have hSup_eq : (fun ω ↦ (⨆ r : ℚ, if (r : ℝ) < s then (R k r ω : ℕ∞) else 0).toNat) =
      fun ω ↦ (Sup ω).toNat := by
    ext ω; congr 1; refine iSup_congr fun r ↦ ?_; dsimp [g]; split_ifs <;> simp
  have hpos : ∀ n : ℕ, n ≠ 0 → MeasurableSet {ω : Ω | (Sup ω).toNat = n} := fun n hn ↦ by
    have hset : {ω : Ω | (Sup ω).toNat = n} =
        (⋂ r : ℚ, g r ⁻¹' Set.Iic n) ∩ (⋃ r : ℚ, g r ⁻¹' Set.Ici n) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      rw [ENat.toNat_eq_iff hn, le_antisymm_iff]
      constructor
      · rintro ⟨hle, hge⟩
        refine ⟨fun r ↦ Nat.cast_le.mp ((le_iSup (fun r : ℚ ↦ (g r ω : ℕ∞)) r).trans hle), ?_⟩
        by_contra hno; push Not at hno
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hle_m : Sup ω ≤ (m : ℕ∞) :=
          iSup_le fun r ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hno r))
        exact not_le_of_gt (hle_m.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self m))) hge
      · rintro ⟨hle, r, hge⟩
        exact ⟨iSup_le fun r' ↦ Nat.cast_le.mpr (hle r'),
          (Nat.cast_le.mpr hge).trans (le_iSup (fun r' : ℚ ↦ (g r' ω : ℕ∞)) r)⟩
    rw [hset]
    exact (MeasurableSet.iInter fun r ↦ (hg r) .of_discrete).inter
      (MeasurableSet.iUnion fun r ↦ (hg r) .of_discrete)
  have hmeas : Measurable (fun ω ↦ (Sup ω).toNat) := by
    refine measurable_to_countable fun ω ↦ ?_
    by_cases hn : (Sup ω).toNat = 0
    · rw [hn]
      have h0 : (fun ω' : Ω ↦ (Sup ω').toNat) ⁻¹' {0} =
          (⋃ m : {m : ℕ // m ≠ 0}, {ω' : Ω | (Sup ω').toNat = m.1})ᶜ := by
        ext ω'
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq, Subtype.exists, ne_eq]
        exact ⟨fun h ⟨m, hm, hm'⟩ ↦ hm (h ▸ hm').symm, fun h ↦ by
          by_contra hne; exact h ⟨(Sup ω').toNat, hne, rfl⟩⟩
      rw [h0]; exact (MeasurableSet.iUnion fun m : {m : ℕ // m ≠ 0} ↦ hpos m.1 m.2).compl
    · exact hpos _ hn
  rw [← hSup_eq] at hmeas
  refine ⟨hmeas, ?_⟩
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
  have hr := leftCount_eq_iSup_rat (htraj.count_mono k) s
  dsimp only; rw [← hr]; rfl

/-- Pointwise `AEStronglyMeasurable` property of `ω ↦ ψ (rtcPreJumpState net x (R · · ω) s)`
under `P x` at any fixed time `s`. -/
lemma aesm_rtcPreJumpState_at {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (s : ℝ) (ψ : (Fin N → ℕ) → ℝ) :
    AEStronglyMeasurable (fun ω ↦ ψ (rtcPreJumpState net x (R · · ω) s)) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  let L_rat (k' : Fin M) (ω : Ω) : ℕ :=
    (⨆ r : ℚ, if (r : ℝ) < s then (R k' r ω : ℕ∞) else 0).toNat
  let X_rat (ω : Ω) : Fin N → ℕ :=
    fun i ↦ ((x i : ℤ) + ∑ k' : Fin M, net.stoich k' i * (L_rat k' ω : ℤ)).toNat
  have hX_meas : Measurable X_rat := by
    refine Measurable.of_eval fun i ↦
      (measurable_of_countable Int.toNat).comp (measurable_const.add ?_)
    exact Finset.measurable_sum Finset.univ fun k' _ ↦
      measurable_const.mul ((measurable_of_countable (fun n : ℕ ↦ (n : ℤ))).comp
        (aesm_leftCount_at hproc x k' s).1)
  have hae : (fun ω ↦ ψ (X_rat ω)) =ᵐ[P x] fun ω ↦ ψ (rtcPreJumpState net x (R · · ω) s) := by
    refine (ae_all_iff.mpr fun k' ↦ (aesm_leftCount_at hproc x k' s).2).mono fun ω hLeq ↦ ?_
    have hXeq : X_rat ω = rtcPreJumpState net x (R · · ω) s := by
      ext i; simp only [X_rat, rtcPreJumpState_apply]
      congr 2; refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have hk := hLeq k'; dsimp only at hk; dsimp only [L_rat]; rw [hk]
    dsimp only; rw [hXeq]
  exact ((measurable_of_countable ψ).comp hX_meas).aestronglyMeasurable.congr hae

private lemma aesm_countingIntegral_Ioc_ind {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (k : Fin M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (_hb : b ≤ T)
    (S : Set ℝ) (hS : MeasurableSet S) (ψ : (Fin N → ℕ) → ℝ) :
    AEStronglyMeasurable
      (fun ω ↦ countingIntegral (R k · ω)
        (fun s ↦ S.indicator (fun _ ↦ ψ (rtcPreJumpState net x (R · · ω) s)) s) a b)
      (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  let F (S' : Set ℝ) (ω : Ω) : ℝ :=
    countingIntegral (R k · ω)
      (fun s ↦ S'.indicator (fun _ ↦ ψ (rtcPreJumpState net x (R · · ω) s)) s) a b
  have h_const_aesm : ∀ l r : ℝ, 0 ≤ l → l ≤ r →
      AEStronglyMeasurable (fun ω ↦ countingIntegral (R k · ω)
        (fun s ↦ ψ (rtcPreJumpState net x (R · · ω) s)) l r) (P x) := fun l r _ hlr ↦ by
    refine aesm_countingIntegral_of_tendsto_left hproc x k hlr
      (fun s ω ↦ ψ (rtcPreJumpState net x (R · · ω) s))
      (fun s _ ↦ aesm_rtcPreJumpState_at hproc x s ψ) ?_
    refine (hproc.ae_trajectory x).mono fun ω htraj s _ ↦ ?_
    exact Filter.EventuallyEq.tendsto
      ((rtcPreJumpState_eventuallyEq_left net x htraj.count_mono s).fun_comp ψ)
  have h_Ioc_eq : ∀ u v : ℝ, AEStronglyMeasurable (F (Set.Ioc u v)) (P x) := fun u v ↦ by
    by_cases huv : max a u < min b v
    · have hae_eq : F (Set.Ioc u v) =ᵐ[P x] fun ω ↦ countingIntegral (R k · ω)
          (fun s ↦ ψ (rtcPreJumpState net x (R · · ω) s)) (max a u) (min b v) := by
        refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
        dsimp only [F]
        rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k),
          countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
        have hsub : (finite_jumpSet_Ioc (htraj.count_mono k) (max a u) (min b v)).toFinset ⊆
            (finite_jumpSet_Ioc (htraj.count_mono k) a b).toFinset := fun s hs ↦ by
          rw [Set.Finite.mem_toFinset] at hs ⊢
          exact ⟨⟨lt_of_le_of_lt (le_max_left a u) hs.1.1, hs.1.2.trans (min_le_left b v)⟩, hs.2⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [Set.Finite.mem_toFinset] at hs
          rw [Set.indicator_of_mem (⟨lt_of_le_of_lt (le_max_right a u) hs.1.1,
            hs.1.2.trans (min_le_right b v)⟩ : s ∈ Set.Ioc u v)]
        · intro s hs hnot; rw [Set.Finite.mem_toFinset] at hs hnot
          have hsnot : s ∉ Set.Ioc u v := fun h ↦ hnot
            ⟨⟨max_lt_iff.mpr ⟨hs.1.1, h.1⟩, le_min hs.1.2 h.2⟩, hs.2⟩
          rw [Set.indicator_of_notMem hsnot, mul_zero]
      exact (h_const_aesm _ _ (ha.trans (le_max_left a u)) huv.le).congr hae_eq.symm
    · have hae_zero : F (Set.Ioc u v) =ᵐ[P x] fun _ ↦ 0 := by
        refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
        dsimp only [F]; rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Set.Finite.mem_toFinset] at hs
        have hsnot : s ∉ Set.Ioc u v := fun h ↦ huv
          ((max_lt_iff.mpr ⟨hs.1.1, h.1⟩).trans_le (le_min hs.1.2 h.2))
        rw [Set.indicator_of_notMem hsnot, mul_zero]
      exact aestronglyMeasurable_const.congr hae_zero.symm
  have h_univ : AEStronglyMeasurable (F Set.univ) (P x) := by
    have hae_eq : F Set.univ =ᵐ[P x] fun ω ↦ countingIntegral (R k · ω)
        (fun s ↦ ψ (rtcPreJumpState net x (R · · ω) s)) a b :=
      Filter.Eventually.of_forall fun ω ↦ by dsimp only [F, countingIntegral_apply]; simp
    exact (h_const_aesm a b ha hab).congr hae_eq.symm
  have h_compl : ∀ S' : Set ℝ, AEStronglyMeasurable (F S') (P x) →
      AEStronglyMeasurable (F S'ᶜ) (P x) := fun S' hS' ↦ by
    have hdiff : F S'ᶜ =ᵐ[P x] fun ω ↦ F Set.univ ω - F S' ω := by
      refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
      dsimp only [F]; rw [← countingIntegral_sub (htraj.count_mono k)]
      congr 1; ext s; by_cases hs : s ∈ S' <;> simp [hs]
    exact (h_univ.sub hS').congr hdiff.symm
  have h_iUnion : ∀ f : ℕ → Set ℝ, Pairwise (Function.onFun Disjoint f) →
      (∀ i, AEStronglyMeasurable (F (f i)) (P x)) →
      AEStronglyMeasurable (F (⋃ i, f i)) (P x) := fun f hdisj hf ↦ by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun i _ ↦ hf i) ?_
    refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
    let J := (finite_jumpSet_Ioc (htraj.count_mono k) a b).toFinset
    have h_each : ∀ s ∈ J, ∃ N_s : ℕ, ∀ i : ℕ, N_s ≤ i → s ∉ f i := fun s _ ↦ by
      by_cases hex : ∃ i₀ : ℕ, s ∈ f i₀
      · obtain ⟨i₀, hi₀⟩ := hex
        exact ⟨i₀ + 1, fun i hi hsi ↦ (hdisj (by omega : i₀ ≠ i)).le_bot ⟨hi₀, hsi⟩⟩
      · push Not at hex; exact ⟨0, fun i _ ↦ hex i⟩
    choose N_s hN_s using fun s : J ↦ h_each s.1 s.2
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Finset.univ.sup N_s, fun N hN ↦ ?_⟩)
    dsimp only [F]; simp_rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    by_cases hsU : s ∈ ⋃ i, f i
    · rw [Set.indicator_of_mem hsU]
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hsU
      have hi₀_lt : i₀ < N := by
        by_contra hge; push Not at hge
        exact hN_s ⟨s, hs⟩ i₀ ((Finset.le_sup (Finset.mem_univ (⟨s, hs⟩ : J))).trans
          (hN.trans hge)) hi₀
      rw [Finset.sum_eq_single i₀]
      · rw [Set.indicator_of_mem hi₀]
      · intro i _ hne; rw [Set.indicator_of_notMem fun h ↦ (hdisj hne.symm).le_bot ⟨hi₀, h⟩]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hi₀_lt)).elim
    · rw [Set.indicator_of_notMem hsU]; symm
      exact Finset.sum_eq_zero fun i _ ↦
        Set.indicator_of_notMem (fun h ↦ hsU (Set.mem_iUnion.mpr ⟨i, h⟩)) _
  refine MeasurableSpace.induction_on_inter
    (C := fun S' _ ↦ AEStronglyMeasurable (F S') (P x))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ))
    (isPiSystem_Ioc id id) ?_ ?_ (fun t _ ht ↦ h_compl t ht)
    (fun f hf _ hfa ↦ h_iUnion f hf hfa) S hS
  · have h_emp : F ∅ = fun _ ↦ 0 := by ext ω; dsimp only [F, countingIntegral_apply]; simp
    rw [h_emp]; exact aestronglyMeasurable_const
  · rintro t ⟨u, v, _, rfl⟩; exact h_Ioc_eq u v

/-- `AEStronglyMeasurable` property of `ω ↦ countingIntegral (R k · ω) (Φ (X(·⁻)) ·) a b` for
any measurable family `Φ : ℕ^N → ℝ → ℝ`. -/
lemma aesm_countingIntegral_state {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (k : Fin M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ_meas : ∀ y, Measurable (Φ y)) :
    AEStronglyMeasurable
      (fun ω ↦ countingIntegral (R k · ω)
        (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b)
      (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  let sf (y : Fin N → ℕ) (n : ℕ) : SimpleFunc ℝ ℝ :=
    SimpleFunc.approxOn (Φ y) (hΦ_meas y) Set.univ 0 (Set.mem_univ _) n
  let B_fin (n : ℕ) : Finset (Fin N → ℕ) :=
    Fintype.piFinset fun _ : Fin N ↦ Finset.range (n + 1)
  let G_n (n : ℕ) (ω : Ω) : ℝ :=
    ∑ y ∈ B_fin n, ∑ c ∈ (sf y n).range,
      c * countingIntegral (R k · ω) (fun s ↦ ((sf y n) ⁻¹' {c}).indicator
        (fun _ ↦ if rtcPreJumpState net x (R · · ω) s = y then (1 : ℝ) else 0) s) a b
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G_n n) (P x) := fun n ↦
    Finset.aestronglyMeasurable_fun_sum (B_fin n) fun y _ ↦
      Finset.aestronglyMeasurable_fun_sum (sf y n).range fun c _ ↦
        (aesm_countingIntegral_Ioc_ind hproc x k ha hab hb ((sf y n) ⁻¹' {c})
          ((sf y n).measurableSet_preimage {c}) (fun z ↦ if z = y then (1 : ℝ) else 0)).const_mul c
  refine aestronglyMeasurable_of_tendsto_ae atTop hG_meas ?_
  refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
  let J := (finite_jumpSet_Ioc (htraj.count_mono k) a b).toFinset
  let M_state : ℕ := ∑ s ∈ J, ∑ i : Fin N, rtcPreJumpState net x (R · · ω) s i
  have h_sum_eq : ∀ᶠ n : ℕ in atTop, G_n n ω =
      ∑ s ∈ J, (countingJump (R k · ω) s : ℝ) * sf (rtcPreJumpState net x (R · · ω) s) n s := by
    refine eventually_atTop.mpr ⟨M_state, fun n hn ↦ ?_⟩
    dsimp only [G_n]
    have h_inner : ∀ y ∈ B_fin n,
        (∑ c ∈ (sf y n).range, c * countingIntegral (R k · ω) (fun s ↦
          ((sf y n) ⁻¹' {c}).indicator
            (fun _ ↦ if rtcPreJumpState net x (R · · ω) s = y then (1 : ℝ) else 0) s) a b) =
        countingIntegral (R k · ω)
          (fun s ↦ if rtcPreJumpState net x (R · · ω) s = y then sf y n s else 0) a b :=
      fun y _ ↦ by
        simp_rw [← countingIntegral_const_mul (htraj.count_mono k),
          countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have h_mul : ∀ c ∈ (sf y n).range,
            (countingJump (R k · ω) s : ℝ) * (c * ((sf y n) ⁻¹' {c}).indicator
              (fun _ ↦ if rtcPreJumpState net x (R · · ω) s = y then (1 : ℝ) else 0) s) =
            (c * ((sf y n) ⁻¹' {c}).indicator
              (fun _ ↦ if rtcPreJumpState net x (R · · ω) s = y then (1 : ℝ) else 0) s) *
              (countingJump (R k · ω) s : ℝ) := fun c _ ↦ mul_comm _ _
        rw [Finset.sum_congr rfl h_mul, ← Finset.sum_mul, mul_comm]; congr 1
        rw [Finset.sum_eq_single (sf y n s)]
        · by_cases hy : rtcPreJumpState net x (R · · ω) s = y <;> simp [hy]
        · intro c _ hne; have hnot : s ∉ (sf y n) ⁻¹' {c} := fun h ↦ hne h.symm
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hnot; exact (hnot ((sf y n).mem_range_self s)).elim
    rw [Finset.sum_congr rfl h_inner]
    simp_rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hmem : rtcPreJumpState net x (R · · ω) s ∈ B_fin n := by
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        ((Finset.single_le_sum (fun (u : ℝ) _ ↦ Nat.zero_le
          (∑ i' : Fin N, rtcPreJumpState net x (R · · ω) u i')) hs).trans hn)
    rw [Finset.sum_eq_single (rtcPreJumpState net x (R · · ω) s)]
    · simp
    · intro y _ hne; simp [hne.symm]
    · intro hnot; exact (hnot hmem).elim
  have h_tend : Tendsto (fun n : ℕ ↦ ∑ s ∈ J, (countingJump (R k · ω) s : ℝ) *
        sf (rtcPreJumpState net x (R · · ω) s) n s) atTop
      (𝓝 (countingIntegral (R k · ω) (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b)) := by
    rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
    refine tendsto_finsetSum J fun s _ ↦ tendsto_const_nhds.mul ?_
    exact SimpleFunc.tendsto_approxOn (hΦ_meas _) (Set.mem_univ _)
      (by simp only [closure_univ, Set.mem_univ])
  exact h_tend.congr' (h_sum_eq.mono fun n h ↦ h.symm)

/-- `AEStronglyMeasurable` property of `ω ↦ ∫_a^b λ_k(X(s, ω)) Φ(X(s⁻, ω), s) ds` for any
measurable family `Φ : ℕ^N → ℝ → ℝ`. -/
lemma aesm_intervalIntegral_propensity_rtc {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ_meas : ∀ y, Measurable (Φ y)) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
      Φ (rtcPreJumpState net x (R · · ω) s) s) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have h1 := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.propensity k y)
    (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
  have h2 := aesm_rtcPreJumpState_comp (hproc.toInhomogeneous (ha.trans hab)) x x
    (μ := volume.restrict (Set.Ioc a b)) Φ hΦ_meas
  have heq : (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
        Φ (rtcPreJumpState net x (R · · ω) s) s) =
      fun ω ↦ ∫ s, net.propensity k (X s ω) * Φ (rtcPreJumpState net x (R · · ω) s) s
        ∂(volume.restrict (Set.Ioc a b)) := by
    ext ω; exact intervalIntegral.integral_of_le hab
  rw [heq]; exact (h1.mul h2).prod_swap.integral_prod_right'

private lemma integrable_counting_and_propensity_rtc {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b B : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hB0 : 0 ≤ B)
    (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bdd : ∀ y s, |Φ y s| ≤ B) :
    Integrable (fun ω ↦ countingIntegral (R k · ω)
        (fun s ↦ |Φ (rtcPreJumpState net x (R · · ω) s) s|) a b) (P x) ∧
      Integrable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
        |Φ (rtcPreJumpState net x (R · · ω) s) s|) (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hproc_b := hproc.toInhomogeneous (ha.trans hab)
  have hΦ_abs_meas : ∀ y, Measurable (fun s ↦ |Φ y s|) :=
    fun y ↦ continuous_abs.measurable.comp (hΦ_meas y)
  have hcount : Integrable (fun ω ↦ countingIntegral (R k · ω)
      (fun s ↦ |Φ (rtcPreJumpState net x (R · · ω) s) s|) a b) (P x) := by
    have haesm := aesm_countingIntegral_state hproc_b x k ha hab le_rfl
      (fun y s ↦ |Φ y s|) hΦ_abs_meas
    have hmaj : Integrable (fun ω ↦ B * ((R k b ω : ℝ) + (R k a ω : ℝ))) (P x) :=
      (((hproc.memLp_count x k b (ha.trans hab)).add
        (hproc.memLp_count x k a ha)).const_mul B).integrable (by norm_num)
    refine hmaj.mono' haesm ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    have hnn := (countingIntegral_abs_le_nonneg (htraj.count_mono k)
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b).2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact le_trans (le_abs_self _) (countingIntegral_abs_le_const_mul (htraj.count_mono k)
      (htraj.count_right_continuous k) hab hB0 _ fun s _ ↦ by rw [abs_abs]; exact hΦ_bdd _ s)
  have hint : Integrable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
      |Φ (rtcPreJumpState net x (R · · ω) s) s|) (P x) := by
    have haesm := aesm_intervalIntegral_propensity_rtc hproc x k ha hab _ hΦ_abs_meas
    have hmaj : Integrable (fun ω ↦ B * ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) (P x) :=
      ((hproc.memLp_integratedPropensity x k b (ha.trans hab)).const_mul B).integrable (by norm_num)
    refine hmaj.mono' haesm ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    have hnn : 0 ≤ ∫ s in a..b, net.propensity k (X s ω) *
        |Φ (rtcPreJumpState net x (R · · ω) s) s| :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦
        mul_nonneg (net.propensity_nonneg k _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1_ii : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) *
        |Φ (rtcPreJumpState net x (R · · ω) s) s|) volume a b := by
      have hbase : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) * |Φ (X s ω) s|)
          volume a b := by
        refine (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
          (φ := fun y s ↦ net.propensity k y * |Φ y s|) fun y ↦ ?_
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
        exact IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
          ((hΦ_abs_meas y).const_mul (net.propensity k y) |>.aestronglyMeasurable)
          (|net.propensity k y| * B) (Filter.Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
            exact mul_le_mul_of_nonneg_left (hΦ_bdd y s) (abs_nonneg _))
      refine hbase.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        ((htraj.toOn b).rtcPreJumpState_ae_eq ha le_rfl)] with s hs hsI
      rw [Set.uIoc_of_le hab] at hsI; rw [hs hsI]
    exact le_trans (le_abs_self _) (intervalIntegral_propensity_mul_abs_le htraj k ha hab hB0 _
      h1_ii fun s _ ↦ by rw [abs_abs]; exact hΦ_bdd _ s)
  exact ⟨hcount, hint⟩

end Helpers

section CompensatedZeroMean

/-- Compensated counting zero-mean property restricted to an arbitrary subinterval `(a, b] ⊆ (0, T]`
for any strictly past-dependent process `H` with integrable counting and intensity bounds. -/
theorem IsInhomogeneousReactionProcess.integral_compensated_Ioc_eq_zero {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {T : ℝ}
    {q : Fin M → (Fin N → ℕ) → ℝ → ℝ} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (x : Fin N → ℕ) (k : Fin M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (H : ℝ → Ω → ℝ) (hH_spd : IsStrictlyPastDependent X R H)
    (hH_meas :
      AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Set.Ioc 0 T)).prod (P x)))
    (hH_count : Integrable (fun ω ↦ countingIntegral (R k · ω) (fun s ↦ |H s ω|) a b) (P x))
    (hH_int : Integrable (fun ω ↦ ∫ s in a..b, q k (X s ω) s * |H s ω|) (P x)) :
    ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ q k (X s ω) s) (H · ω) a b ∂(P x) = 0 := by
  let H' (s : ℝ) (ω : Ω) : ℝ := (Set.Ioc a b).indicator (fun u ↦ H u ω) s
  have h0T : (0 : ℝ) ≤ T := ha.trans (hab.trans hb)
  have hsub_Ioc : Set.Ioc 0 T ∩ Set.Ioc a b = Set.Ioc a b :=
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc ha hb)
  have hc_ind : ∀ (g : ℝ → Ω → ℝ) (ω : Ω), Monotone (R k · ω) →
      countingIntegral (R k · ω) (fun s ↦ (Set.Ioc a b).indicator (fun u ↦ g u ω) s) 0 T =
        countingIntegral (R k · ω) (g · ω) a b := fun g ω hmono ↦ by
    rw [countingIntegral_eq_sum_toFinset hmono, countingIntegral_eq_sum_toFinset hmono]
    have hsub : (finite_jumpSet_Ioc hmono a b).toFinset ⊆
        (finite_jumpSet_Ioc hmono 0 T).toFinset := fun s hs ↦ by
      rw [Set.Finite.mem_toFinset] at hs ⊢
      exact ⟨⟨lt_of_le_of_lt ha hs.1.1, hs.1.2.trans hb⟩, hs.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Set.Finite.mem_toFinset] at hs; rw [Set.indicator_of_mem hs.1]
    · intro s hs hnot; rw [Set.Finite.mem_toFinset] at hs hnot
      rw [Set.indicator_of_notMem (fun h ↦ hnot ⟨h, hs.2⟩), mul_zero]
  have hi_ind : ∀ (φ ψ : ℝ → ℝ), (∀ s, ψ s = (Set.Ioc a b).indicator φ s) →
      (∫ s in (0 : ℝ)..T, ψ s) = ∫ s in a..b, φ s := fun φ ψ hψ ↦ by
    rw [intervalIntegral.integral_of_le h0T, intervalIntegral.integral_of_le hab, funext hψ,
      setIntegral_indicator measurableSet_Ioc, hsub_Ioc]
  have hH'_count : Integrable (fun ω ↦ countingIntegral (R k · ω)
      (fun s ↦ |H' s ω|) 0 T) (P x) := by
    refine hH_count.congr ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    have h_abs : (fun s ↦ |H' s ω|) = fun s ↦ (Set.Ioc a b).indicator (fun u ↦ |H u ω|) s := by
      ext s; by_cases hs : s ∈ Set.Ioc a b <;> simp [H', hs]
    dsimp only; rw [h_abs]; exact (hc_ind (fun s ω ↦ |H s ω|) ω (htraj.count_mono k)).symm
  have hH'_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..T, q k (X s ω) s * |H' s ω|) (P x) := by
    refine hH_int.congr ((hproc.ae_trajectory x).mono fun ω _ ↦ ?_)
    dsimp only; exact (hi_ind (fun s ↦ q k (X s ω) s * |H s ω|) _ fun s ↦ by
      by_cases hs : s ∈ Set.Ioc a b <;> simp [H', hs]).symm
  have hcomp_ae : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ q k (X s ω) s)
        (H' · ω) 0 T) =ᵐ[P x]
      fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ q k (X s ω) s) (H · ω) a b := by
    refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
    simp only [compensatedIntegral_apply]
    rw [hc_ind H ω (htraj.count_mono k),
      hi_ind (fun s ↦ q k (X s ω) s * H s ω) _ fun s ↦ by
        by_cases hs : s ∈ Set.Ioc a b <;> simp [H', hs]]
  rw [← integral_congr_ae hcomp_ae]
  exact hproc.integral_compensated_eq_zero x k H'
    (isStrictlyPastDependent_indicator_Ioc H hH_spd) (aesm_indicator_Ioc hH_meas) hH'_count hH'_int

/-- Time-homogeneous specialization of
`IsInhomogeneousReactionProcess.integral_compensated_Ioc_eq_zero` to any `IsReactionProcess`. -/
theorem IsReactionProcess.integral_compensated_Ioc_eq_zero {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b T : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (H : ℝ → Ω → ℝ)
    (hH_spd : IsStrictlyPastDependent X R H)
    (hH_meas :
      AEStronglyMeasurable (Function.uncurry H) ((volume.restrict (Set.Ioc 0 T)).prod (P x)))
    (hH_count : Integrable (fun ω ↦ countingIntegral (R k · ω) (fun s ↦ |H s ω|) a b) (P x))
    (hH_int : Integrable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) * |H s ω|) (P x)) :
    ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω)) (H · ω) a b ∂(P x) =
      0 :=
  (hproc.toInhomogeneous (ha.trans (hab.trans hb))).integral_compensated_Ioc_eq_zero
    x k ha hab hb H hH_spd hH_meas hH_count hH_int

/-- For any bounded measurable function `Φ : ℕ^N → ℝ → ℝ`, the compensated counting integral of
`Φ(X(s⁻), s)` over `(a, b]` has zero expectation under `P x`. -/
theorem IsReactionProcess.integral_compensated_state_eq_zero {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bdd : ∃ B : ℝ, ∀ y, ∀ s ∈ Set.Icc a b, |Φ y s| ≤ B) :
    ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b ∂(P x) = 0 := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hΦ_bdd
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x a ⟨le_rfl, hab⟩)
  let Φ' (y : Fin N → ℕ) (s : ℝ) : ℝ := if s ∈ Set.Icc a b then Φ y s else 0
  have hΦ'_meas : ∀ y, Measurable (Φ' y) := fun y ↦
    Measurable.ite measurableSet_Icc (hΦ_meas y) measurable_const
  have hΦ'_bdd : ∀ y s, |Φ' y s| ≤ B := fun y s ↦ by
    by_cases hs : s ∈ Set.Icc a b
    · simp only [Φ', ite_eq_left_iff.mpr fun h ↦ (h hs).elim]; exact hB y s hs
    · simp only [Φ', ite_eq_right_iff.mpr fun h ↦ (hs h).elim, abs_zero]; exact hB0
  have hproc_b := hproc.toInhomogeneous (ha.trans hab)
  let H (s : ℝ) (ω : Ω) : ℝ := Φ' (rtcPreJumpState net x (R · · ω) s) s
  obtain ⟨hcount_int, hint_int⟩ :=
    integrable_counting_and_propensity_rtc hproc x k ha hab hB0 Φ' hΦ'_meas hΦ'_bdd
  have hzero := hproc.integral_compensated_Ioc_eq_zero x k ha hab le_rfl H
    (rtcPreJumpState_isStrictlyPastDependent net x X R Φ')
    (aesm_rtcPreJumpState_comp hproc_b x x Φ' hΦ'_meas) hcount_int hint_int
  have hcongr : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b) =ᵐ[P x]
      fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω)) (H · ω) a b :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦
      (compensatedIntegral_ite_Icc_eq (htraj.count_mono k) hab _ _).symm
  rw [integral_congr_ae hcongr]; exact hzero

end CompensatedZeroMean

section DynkinAndCME

/-- General Dynkin formula for any observable `f : ℕ^N → ℝ` satisfying integrability of endpoint
values, compensated counting shift bounds, and integrated generator along trajectories
(`eq:2061`). -/
theorem IsReactionProcess.dynkin_formula_of_integrable {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : (Fin N → ℕ) → ℝ)
    (hf_a : Integrable (fun ω ↦ f (X a ω)) (P x))
    (hf_b : Integrable (fun ω ↦ f (X b ω)) (P x))
    (hgen_int : Integrable (fun ω ↦ ∫ s in a..b, net.generator f (X s ω)) (P x))
    (hcount : ∀ k : Fin M, Integrable (fun ω ↦ countingIntegral (R k · ω)
      (fun s ↦ |shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)|) a b) (P x))
    (hint : ∀ k : Fin M, Integrable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
      |shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)|) (P x)) :
    expectedOutput P X x f b - expectedOutput P X x f a =
      ∫ ω, (∫ s in a..b, net.generator f (X s ω)) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hproc_b := hproc.toInhomogeneous (ha.trans hab)
  have hcomp_int : ∀ k : Fin M, Integrable (fun ω ↦ compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b) (P x) := by
    intro k
    have hc := aesm_countingIntegral_state hproc_b x k ha hab le_rfl
      (fun y _ ↦ shiftDiff (net.stoich k) f y) fun _ ↦ measurable_const
    have hi := aesm_intervalIntegral_propensity_rtc hproc x k ha hab
      (fun y _ ↦ shiftDiff (net.stoich k) f y) fun _ ↦ measurable_const
    have h_aesm : AEStronglyMeasurable (fun ω ↦ compensatedIntegral (R k · ω)
        (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b) (P x) := by
      have heq_sub : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b) =
          (fun ω ↦ countingIntegral (R k · ω)
            (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b) -
          (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
            shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) := by
        ext ω; exact compensatedIntegral_apply _ _ _ _ _
      rw [heq_sub]; exact hc.sub hi
    refine ((hcount k).add (hint k)).mono' h_aesm ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    rw [Real.norm_eq_abs, compensatedIntegral_apply]
    have hc_le := (countingIntegral_abs_le_nonneg (htraj.count_mono k)
      (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b).1
    have h_ii (g : (Fin N → ℕ) → ℝ) : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) *
        g (rtcPreJumpState net x (R · · ω) s)) volume a b := by
      refine ((htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ net.propensity k y * g y) fun _ ↦
          continuousOn_const.intervalIntegrable).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        ((htraj.toOn b).rtcPreJumpState_ae_eq ha le_rfl)] with s hs hsI
      rw [Set.uIoc_of_le hab] at hsI; rw [hs hsI]
    have hi_le : |∫ s in a..b, net.propensity k (X s ω) *
          shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)| ≤
        ∫ s in a..b, net.propensity k (X s ω) *
          |shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)| := by
      calc |∫ s in a..b, net.propensity k (X s ω) *
              shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)|
          ≤ ∫ s in a..b, |net.propensity k (X s ω) *
              shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)| := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ s in a..b, net.propensity k (X s ω) *
              |shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)| := by
            refine intervalIntegral.integral_mono_on hab (h_ii _).norm
              (h_ii fun y ↦ |shiftDiff (net.stoich k) f y|) fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (net.propensity_nonneg k _)]
    exact (abs_sub _ _).trans (add_le_add hc_le hi_le)
  have hcomp_zero : ∀ k : Fin M, ∫ ω, compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b ∂(P x) = 0 :=
    fun k ↦ hproc.integral_compensated_Ioc_eq_zero x k ha hab le_rfl
      (fun s ω ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s))
      (rtcPreJumpState_isStrictlyPastDependent net x X R fun y _ ↦ shiftDiff (net.stoich k) f y)
      (aesm_rtcPreJumpState_comp hproc_b x x (fun y _ ↦ shiftDiff (net.stoich k) f y)
        fun _ ↦ measurable_const) (hcount k) (hint k)
  have hpath : (fun ω ↦ f (X b ω) - f (X a ω)) =ᵐ[P x]
      fun ω ↦ (∫ s in a..b, net.generator f (X s ω)) +
        ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ shiftDiff (net.stoich k) f (rtcPreJumpState net x (R · · ω) s)) a b := by
    refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
    simpa only [zero_add] using pathwise_jump_formula_generator htraj ha hab
      (fun y _ ↦ f y) (fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
      (fun _ _ _ ↦ hasDerivAt_const _ _) (fun _ ↦ intervalIntegrable_const)
  rw [expectedOutput_apply, expectedOutput_apply, ← integral_sub hf_b hf_a,
    integral_congr_ae hpath, integral_add hgen_int (MeasureTheory.integrable_finsetSum Finset.univ
      fun k _ ↦ hcomp_int k),
    integral_finsetSum Finset.univ fun k _ ↦ hcomp_int k]
  simp_rw [hcomp_zero, Finset.sum_const_zero, add_zero]

/-- Dynkin's formula for any bounded observable `f : ℕ^N → ℝ` (`eq:2061`). -/
theorem IsReactionProcess.dynkin_formula {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : (Fin N → ℕ) → ℝ) (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    expectedOutput P X x f b - expectedOutput P X x f a =
      ∫ ω, (∫ s in a..b, net.generator f (X s ω)) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x)
  have hf_int : ∀ t : ℝ, Integrable (fun ω ↦ f (X t ω)) (P x) := fun t ↦
    Integrable.of_bound ((measurable_of_countable f).comp
      (hproc.measurable_state_at t)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ hB _)
  have hsd_bdd : ∀ k y, |shiftDiff (net.stoich k) f y| ≤ 2 * B := fun k y ↦ by
    rw [shiftDiff_apply]
    exact (abs_sub _ _).trans (by linarith [hB (displaceState y (net.stoich k)), hB y])
  have hgen_aesm : AEStronglyMeasurable (fun ω ↦ ∫ s in a..b, net.generator f (X s ω)) (P x) := by
    have hprod := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.generator f y)
      (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
    have heq : (fun ω ↦ ∫ s in a..b, net.generator f (X s ω)) =
        fun ω ↦ ∫ s, net.generator f (X s ω) ∂(volume.restrict (Set.Ioc a b)) := by
      ext ω; exact intervalIntegral.integral_of_le hab
    rw [heq]; exact hprod.prod_swap.integral_prod_right'
  have hgen_maj : Integrable
      (fun ω ↦ (2 * B) * ∑ k : Fin M, ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) (P x) :=
    ((MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦
      hproc.memLp_integratedPropensity x k b (ha.trans hab)).const_mul (2 * B)).integrable
      (by norm_num)
  have hgen_int : Integrable (fun ω ↦ ∫ s in a..b, net.generator f (X s ω)) (P x) := by
    refine hgen_maj.mono' hgen_aesm ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    have hgen_ii : IntervalIntegrable (fun s ↦ net.generator f (X s ω)) volume a b :=
      (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ net.generator f y) fun _ ↦ continuousOn_const.intervalIntegrable
    have hsum_ii : IntervalIntegrable (fun s ↦ (2 * B) * ∑ k : Fin M, net.propensity k (X s ω))
        volume a b :=
      (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ (2 * B) * ∑ k : Fin M, net.propensity k y)
        fun _ ↦ continuousOn_const.intervalIntegrable
    have hterm_ii : ∀ k : Fin M, IntervalIntegrable (fun s ↦ net.propensity k (X s ω)) volume a b :=
      fun k ↦ (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ net.propensity k y) fun _ ↦ continuousOn_const.intervalIntegrable
    calc ‖∫ s in a..b, net.generator f (X s ω)‖
        ≤ ∫ s in a..b, ‖net.generator f (X s ω)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, (2 * B) * ∑ k : Fin M, net.propensity k (X s ω) := by
          refine intervalIntegral.integral_mono_on hab hgen_ii.norm hsum_ii fun s _ ↦ ?_
          rw [Real.norm_eq_abs, StochasticReactionNetwork.generator_apply, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (net.propensity_nonneg k _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hsd_bdd k _) (net.propensity_nonneg k _)
      _ = (2 * B) * ∑ k : Fin M, ∫ s in a..b, net.propensity k (X s ω) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_ii k)]
      _ ≤ (2 * B) * ∑ k : Fin M, ∫ s in (0 : ℝ)..b, net.propensity k (X s ω) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            intervalIntegral_propensity_le_zero htraj k ha hab le_rfl) (by linarith)
  have hbd : ∀ k : Fin M, _ := fun k ↦ integrable_counting_and_propensity_rtc hproc x k ha hab
    (by linarith) (fun y _ ↦ shiftDiff (net.stoich k) f y) (fun _ ↦ measurable_const)
    fun y _ ↦ hsd_bdd k y
  exact hproc.dynkin_formula_of_integrable x ha hab f (hf_int a) (hf_int b) hgen_int
    (fun k ↦ (hbd k).1) (fun k ↦ (hbd k).2)

/-- Joint product-space integrability of reaction propensities `(s, ω) ↦ λ_k(X(s, ω))` on
`(Ioc a b) × Ω` under `P x`. -/
theorem IsReactionProcess.integrable_prod_propensity {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun p : ℝ × Ω ↦ net.propensity k (X p.1 p.2))
      ((volume.restrict (Set.Ioc a b)).prod (P x)) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have h_aesm := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.propensity k y)
    (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
  rw [integrable_prod_iff' h_aesm]
  refine ⟨(hproc.ae_trajectory x).mono fun ω htraj ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ net.propensity k y) fun _ ↦ continuousOn_const.intervalIntegrable), ?_⟩
  have hmaj : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) (P x) :=
    (hproc.memLp_integratedPropensity x k b (ha.trans hab)).integrable (by norm_num)
  refine hmaj.mono' h_aesm.norm.prod_swap.integral_prod_right'
    ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
  have heq_norm : (fun s ↦ ‖net.propensity k (X s ω)‖) = fun s ↦ net.propensity k (X s ω) := by
    ext s; rw [Real.norm_eq_abs, abs_of_nonneg (net.propensity_nonneg k _)]
  have hnn_int : 0 ≤ ∫ s in a..b, net.propensity k (X s ω) :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ net.propensity_nonneg k _
  rw [heq_norm, ← intervalIntegral.integral_of_le hab, Real.norm_eq_abs, abs_of_nonneg hnn_int]
  exact intervalIntegral_propensity_le_zero htraj k ha hab le_rfl

/-- Time-integral Dynkin formula `U(x, f, b) - U(x, f, a) = ∫_a^b U(x, 𝔸f, s) ds` for any bounded
observable `f : ℕ^N → ℝ` (`eq:2061`). -/
theorem IsReactionProcess.dynkin_formula_integral {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : (Fin N → ℕ) → ℝ) (hf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    expectedOutput P X x f b - expectedOutput P X x f a =
      ∫ s in a..b, expectedOutput P X x (net.generator f) s := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hf
  have hsd_bdd : ∀ k y, |shiftDiff (net.stoich k) f y| ≤ 2 * B := fun k y ↦ by
    rw [shiftDiff_apply]
    exact (abs_sub _ _).trans (by linarith [hB (displaceState y (net.stoich k)), hB y])
  have hgen_prod : Integrable (fun p : ℝ × Ω ↦ net.generator f (X p.1 p.2))
      ((volume.restrict (Set.Ioc a b)).prod (P x)) := by
    have haesm := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.generator f y)
      (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
    have hmaj : Integrable (fun p : ℝ × Ω ↦ (2 * B) * ∑ k : Fin M, net.propensity k (X p.1 p.2))
        ((volume.restrict (Set.Ioc a b)).prod (P x)) :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
        hproc.integrable_prod_propensity x k ha hab).const_mul (2 * B)
    refine hmaj.mono' haesm (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, StochasticReactionNetwork.generator_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (net.propensity_nonneg k _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hsd_bdd k _) (net.propensity_nonneg k _)
  rw [hproc.dynkin_formula x ha hab f ⟨B, hB⟩]
  have hswap := integral_integral_swap (f := fun s ω ↦ net.generator f (X s ω))
    (μ := volume.restrict (Set.Ioc a b)) (ν := P x) hgen_prod
  have hlhs : (∫ ω, (∫ s in a..b, net.generator f (X s ω)) ∂(P x)) =
      ∫ ω, (∫ s, net.generator f (X s ω) ∂(volume.restrict (Set.Ioc a b))) ∂(P x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ intervalIntegral.integral_of_le hab)
  have hrhs : (∫ s in a..b, expectedOutput P X x (net.generator f) s) =
      ∫ s, (∫ ω, net.generator f (X s ω) ∂(P x)) ∂(volume.restrict (Set.Ioc a b)) := by
    rw [intervalIntegral.integral_of_le hab]; simp only [expectedOutput_apply]
  rw [hlhs, hrhs, hswap]

private lemma continuousWithinAt_transitionKernel {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x z : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun τ ↦ transitionKernel P X x z τ) (Set.Ici 0) t := by
  have hderiv := hproc.hasDerivWithinAt_expectedOutput (kroneckerDelta z)
    ⟨1, abs_kroneckerDelta_le_one z⟩ x t ht
  have heq : (fun τ ↦ transitionKernel P X x z τ) =
      fun τ ↦ expectedOutput P X x (kroneckerDelta z) τ := by
    ext τ; exact hproc.transitionKernel_eq_expectedOutput x z τ
  rw [heq]; exact hderiv.continuousWithinAt

/-- Forward Chemical Master Equation (`eq:cme`): for any states `x, y : ℕ^N` and `t ≥ 0`,
`d/dt K(x, y, t) = ℚ K(x, ·, t)(y)` on `[0, ∞)`. -/
theorem IsReactionProcess.hasDerivWithinAt_transitionKernel {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x y : Fin N → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ transitionKernel P X x y τ)
      (net.forwardOperator (fun z ↦ transitionKernel P X x z t) y) (Set.Ici 0) t := by
  have h_dyn : ∀ τ : ℝ, 0 ≤ τ → transitionKernel P X x y τ = kroneckerDelta y x +
      ∫ s in (0 : ℝ)..τ, expectedOutput P X x (net.generator (kroneckerDelta y)) s :=
    fun τ hτ ↦ by
      have h0 := hproc.dynkin_formula_integral x le_rfl hτ (kroneckerDelta y)
        ⟨1, abs_kroneckerDelta_le_one y⟩
      rw [← hproc.transitionKernel_eq_expectedOutput x y τ,
        ← hproc.transitionKernel_eq_expectedOutput x y 0,
        hproc.transitionKernel_eq_expectedOutput x y 0, hproc.expectedOutput_zero x] at h0
      linarith
  have h_integrand_eq : ∀ s : ℝ,
      expectedOutput P X x (net.generator (kroneckerDelta y)) s =
        net.forwardOperator (fun z ↦ transitionKernel P X x z s) y := fun s ↦ by
    let S_supp : Finset (Fin N → ℕ) :=
      insert y (Finset.univ.image fun k : Fin M ↦ displaceState y (-net.stoich k))
    have hdisp_notMem : ∀ k z, z ∉ S_supp → 0 < net.propensity k z →
        displaceState z (net.stoich k) ≠ y := fun k z hz hpos hdisp ↦ by
      have hz_eq : (fun i ↦ (z i : ℤ) + net.stoich k i) = fun i ↦ (y i : ℤ) := by
        ext i; rw [← coe_displaceState_of_nonneg (net.isNonnegDisplaced_of_propensity_pos hpos) i,
          hdisp]
      exact hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k, Finset.mem_univ k, (int_add_eq_iff_displaceState.mp hz_eq).2.symm⟩))
    have hsupp_gen : ∀ z ∉ S_supp, net.generator (kroneckerDelta y) z = 0 := fun z hz ↦ by
      rw [StochasticReactionNetwork.generator_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne_z : z ≠ y := fun h ↦ hz (h ▸ Finset.mem_insert_self y _)
      rw [shiftDiff_apply, kroneckerDelta_apply, kroneckerDelta_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hne_z h).elim), sub_zero]
      by_cases hpos : 0 < net.propensity k z
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hdisp_notMem k z hz hpos h).elim), mul_zero]
      · rw [le_antisymm (not_lt.mp hpos) (net.propensity_nonneg k z), zero_mul]
    have hbd_gen : ∃ B : ℝ, ∀ z, |net.generator (kroneckerDelta y) z| ≤ B := by
      refine ⟨S_supp.sup' ⟨y, Finset.mem_insert_self y _⟩
        (fun z ↦ |net.generator (kroneckerDelta y) z|), fun z ↦ ?_⟩
      by_cases hz : z ∈ S_supp
      · exact Finset.le_sup' (fun z ↦ |net.generator (kroneckerDelta y) z|) hz
      · rw [hsupp_gen z hz, abs_zero]
        exact le_trans (abs_nonneg _)
          (Finset.le_sup' (fun z ↦ |net.generator (kroneckerDelta y) z|)
            (Finset.mem_insert_self y _))
    have hsum_exp := (hproc.expectedOutput_eq_tsum_transitionKernel x s hbd_gen).2
    have h_post : ∀ k : Fin M,
        Summable fun z ↦ net.propensity k z * kroneckerDelta y (net.jumpTarget k z) *
          transitionKernel P X x z s := fun k ↦
      summable_of_ne_finset_zero (s := S_supp) fun z hz ↦ by
        by_cases hpos : 0 < net.propensity k z
        · have hne := hdisp_notMem k z hz hpos
          rw [← StochasticReactionNetwork.jumpTarget_apply] at hne
          rw [kroneckerDelta_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, zero_mul]
        · simp [le_antisymm (not_lt.mp hpos) (net.propensity_nonneg k z)]
    have h_pre : ∀ k : Fin M,
        Summable fun z ↦ net.propensity k z * kroneckerDelta y z * transitionKernel P X x z s :=
      fun k ↦ summable_of_ne_finset_zero (s := {y}) fun z hz ↦ by
        rw [Finset.mem_singleton] at hz; simp [kroneckerDelta_apply, hz]
    have hkd : l2Pairing (kroneckerDelta y)
          (net.forwardOperator (fun z ↦ transitionKernel P X x z s)) =
        net.forwardOperator (fun z ↦ transitionKernel P X x z s) y := by
      rw [l2Pairing_def, tsum_eq_single y]
      · simp [kroneckerDelta_apply]
      · intro z hz; simp [kroneckerDelta_apply, hz]
    rw [hsum_exp, ← l2Pairing_def, net.l2Pairing_generator_eq_forwardOperator h_post h_pre, hkd]
  let F (s : ℝ) : ℝ := net.forwardOperator (fun z ↦ transitionKernel P X x z s) y
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun s hs ↦ by
    dsimp only [F]; simp only [StochasticReactionNetwork.forwardOperator_apply]
    refine (continuousOn_finsetSum Finset.univ fun k _ ↦ ContinuousOn.sub ?_ ?_) s hs
    · intro τ hτ
      by_cases hk : IsNonnegDisplaced y (-net.stoich k)
      · simp_rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
        exact continuousWithinAt_const.mul (continuousWithinAt_transitionKernel hproc x _ hτ)
      · simp_rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]; exact continuousWithinAt_const
    · intro τ hτ
      exact continuousWithinAt_const.mul (continuousWithinAt_transitionKernel hproc x y hτ)
  have h_int_deriv : HasDerivWithinAt
      (fun τ ↦ kroneckerDelta y x + ∫ s in (0 : ℝ)..τ, F s) (F t) (Set.Ici 0) t := by
    refine HasDerivWithinAt.const_add (kroneckerDelta y x) ?_
    have hF_ii : IntervalIntegrable F volume 0 t :=
      (hF_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact intervalIntegral.integral_hasDerivWithinAt_right hF_ii
        ((hF_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
        ((hF_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
    · exact (intervalIntegral.integral_hasDerivAt_right hF_ii
        ((hF_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
        ((hF_cont t ht).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
  refine h_int_deriv.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_) ?_
  · dsimp only; rw [h_dyn τ hτ]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ h_integrand_eq s
  · rw [h_dyn t ht]; congr 1; exact intervalIntegral.integral_congr fun s _ ↦ h_integrand_eq s

end DynkinAndCME

end Papers.arxiv_2512_06294
