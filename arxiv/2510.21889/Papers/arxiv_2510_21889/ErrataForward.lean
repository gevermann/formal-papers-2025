module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21889.ForwardCIR

import PaperLib.Statistics.Bayesian.MisspecifiedLikelihood
import Mathlib.MeasureTheory.Function.Floor

/-!
# Source Erratum: Forward CIR Approximation Equality and Endpoint Maximum

Genuine-carrier counterexample for `arXiv:2510.21889v1` (`main.tex`,
Section 2.3.3, Eq. (12), `main.tex:379-382`), under standard Lean axioms. `fwdCounterexampleP` is
weakly continuous on `[0, 1]` (matching Remark `\label{rmk:forw_CIR_measurability}`), has
`0 < maxForwardCir`, and attains `approxObjForwardCirLen = objForwardCirLen`, while violating
`AntitoneOn` and `M^f(0) = δ^f(0; 0)`.

## Main declarations

* `Papers.arxiv_2510_21889.blockProfile`, `Papers.arxiv_2510_21889.dyadicDensity`,
  `Papers.arxiv_2510_21889.fwdDensity`, `Papers.arxiv_2510_21889.fwdCounterexampleP`
* `Papers.arxiv_2510_21889.continuousOn_fwdCounterexampleP`,
  `Papers.arxiv_2510_21889.forwardCirMetric_fwdCounterexampleP`,
  `Papers.arxiv_2510_21889.maxForwardCir_fwdCounterexampleP`,
  `Papers.arxiv_2510_21889.forwardCir_eq12_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`), Section 2.3.3
  (`main.tex:379-382`) and Remark `\label{rmk:forw_CIR_measurability}`.

## Formalization notes

* Section 2.3.3 (`main.tex:379-382`) claims that `approxObjForwardCirLen = objForwardCirLen` holds
  if and only if $\delta^{\mathrm{f}}(\cdot; t)$ is nonincreasing on $[0, 1]$ with
  $M^{\mathrm{f}}(t) = \delta^{\mathrm{f}}(0; t)$. `fwdCounterexampleP` refutes the converse and
  the endpoint-maximum identity under weak continuity on `[0, 1]`; see
  `Papers/arxiv_2510_21889/README.md` (`## Formalization Notes`, Section 1).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2510_21889

section Helpers
open intervalIntegral

private lemma intervalIntegral_const_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo a b, f x = c) : ∫ x in a..b, f x = (b - a) * c := by
  rw [integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hf, setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]

private lemma intervalIntegrable_of_eqOn_Ioo {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo a b, f x = c) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr <| (integrableOn_const
    (hs := measure_Ioo_lt_top.ne)).congr_fun (fun x hx ↦ (hf x hx).symm) measurableSet_Ioo

private lemma intervalIntegral_step4 {a b c d e v₁ v₂ v₃ v₄ : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) {f : ℝ → ℝ} (h1 : ∀ x ∈ Ioo a b, f x = v₁)
    (h2 : ∀ x ∈ Ioo b c, f x = v₂) (h3 : ∀ x ∈ Ioo c d, f x = v₃)
    (h4 : ∀ x ∈ Ioo d e, f x = v₄) :
    ∫ x in a..e, f x = (b - a) * v₁ + (c - b) * v₂ + (d - c) * v₃ + (e - d) * v₄ := by
  have i1 := intervalIntegrable_of_eqOn_Ioo hab h1
  have i2 := intervalIntegrable_of_eqOn_Ioo hbc h2
  have i3 := intervalIntegrable_of_eqOn_Ioo hcd h3
  rw [← integral_add_adjacent_intervals ((i1.trans i2).trans i3)
      (intervalIntegrable_of_eqOn_Ioo hde h4), ← integral_add_adjacent_intervals (i1.trans i2) i3,
    ← integral_add_adjacent_intervals i1 i2, intervalIntegral_const_of_eqOn_Ioo hab h1,
    intervalIntegral_const_of_eqOn_Ioo hbc h2, intervalIntegral_const_of_eqOn_Ioo hcd h3,
    intervalIntegral_const_of_eqOn_Ioo hde h4]

private lemma intervalIntegrable_of_bound {a b C : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc a b))) (hbd : ∀ x, |g x| ≤ C) :
    IntervalIntegrable g volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <| IntegrableOn.of_bound
    measure_Ioc_lt_top hg C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

private lemma frac_floor_mem_Icc {u : ℝ} (hu : 0 ≤ u) : u - (⌊u⌋₊ : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hu), (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one u)).le⟩

private lemma sSup_Icc_eq_of_gt (f : ℝ → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hleft : ∀ x ∈ Ico a b, c < f x) (hright : ∀ x ∈ Icc (0 : ℝ) 1, b ≤ x → f x ≤ c) :
    sSup {x ∈ Icc (0 : ℝ) 1 | c < f x} = b := by
  refine le_antisymm (csSup_le ⟨a, ⟨ha, hab.le.trans hb⟩, hleft a ⟨le_rfl, hab⟩⟩ fun x ⟨hx, hfx⟩ ↦
      by_contra fun hlt ↦ not_lt_of_ge (hright x hx (not_le.mp hlt).le) hfx)
    (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
  set m := min (δ / 2) ((b - a) / 2); set x := max a (b - m)
  have hm0 : 0 < m := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hab))
  have hx_mem : x ∈ {x ∈ Icc (0 : ℝ) 1 | c < f x} := ⟨⟨ha.trans (le_max_left _ _),
    (max_le hab.le (by linarith [min_le_right (δ / 2) ((b - a) / 2)])).trans hb⟩,
    hleft x ⟨le_max_left _ _, max_lt hab (by linarith)⟩⟩
  linarith [le_csSup ⟨1, fun _ (h : _ ∈ {x ∈ Icc (0 : ℝ) 1 | c < f x}) ↦ h.1.2⟩ hx_mem,
    min_le_left (δ / 2) ((b - a) / 2), le_max_right a (b - m)]

end Helpers

/-! ### 1. Dyadic Oscillating Density and Weak Continuity -/

section ForwardErratum

/-- Four-piece step profile on `[0, 1)` used inside each dyadic block `[m/2^k, (m+1)/2^k)`. -/
noncomputable def blockProfile (θ a y : ℝ) : ℝ :=
  if y < 1 / 2 - θ / 4 then 1 + a else if y < 3 / 4 - θ / 4 then 1 - a
  else if y < 3 / 4 then 1 + a else 1 - a

/-- Definitional unfolding of `blockProfile`. -/
theorem blockProfile_def (θ a y : ℝ) : blockProfile θ a y = if y < 1 / 2 - θ / 4 then 1 + a
    else if y < 3 / 4 - θ / 4 then 1 - a else if y < 3 / 4 then 1 + a else 1 - a := (rfl)

/-- Dyadic-block step density on `[0, 1)` with `2^k` blocks, phase `θ`, and amplitude `a`. -/
noncomputable def dyadicDensity (k : ℕ) (θ a x : ℝ) : ℝ :=
  if x ∈ Ico (0 : ℝ) 1 then blockProfile θ a (Int.fract ((2 : ℝ) ^ k * x)) else 1

/-- Definitional unfolding of `dyadicDensity`. -/
theorem dyadicDensity_def (k : ℕ) (θ a x : ℝ) : dyadicDensity k θ a x =
    if x ∈ Ico (0 : ℝ) 1 then blockProfile θ a (Int.fract ((2 : ℝ) ^ k * x)) else 1 := (rfl)

private lemma measurable_dyadicDensity (k : ℕ) (θ a : ℝ) : Measurable (dyadicDensity k θ a) := by
  have hm (c : ℝ) : MeasurableSet {y : ℝ | y < c} := measurableSet_lt measurable_id measurable_const
  rw [funext (dyadicDensity_def k θ a)]; refine Measurable.ite measurableSet_Ico ?_ measurable_const
  simp_rw [blockProfile_def]
  exact (Measurable.ite (hm _) measurable_const <| Measurable.ite (hm _) measurable_const <|
    Measurable.ite (hm _) measurable_const measurable_const).comp
    (measurable_fract.comp (measurable_const.mul measurable_id))

private lemma dyadicDensity_bounds {k : ℕ} {θ a x : ℝ} (ha0 : 0 ≤ a) :
    1 - a ≤ dyadicDensity k θ a x ∧ dyadicDensity k θ a x ≤ 1 + a := by
  rw [dyadicDensity_def, blockProfile_def]; split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma dyadicDensity_succ_zero (k : ℕ) (a x : ℝ) :
    dyadicDensity (k + 1) 0 a x = dyadicDensity k 1 a x := by
  rw [dyadicDensity_def, dyadicDensity_def]; split_ifs with hx; swap; · rfl
  set y := Int.fract ((2 : ℝ) ^ k * x)
  have hy0 : 0 ≤ y := Int.fract_nonneg _; have hy1 : y < 1 := Int.fract_lt_one _
  dsimp only [y]; have hfl := Int.floor_add_fract ((2 : ℝ) ^ k * x)
  rw [show (2 : ℝ) ^ (k + 1) * x = ((2 * ⌊(2 : ℝ) ^ k * x⌋ : ℤ) : ℝ) +
      2 * Int.fract ((2 : ℝ) ^ k * x) by push_cast; rw [pow_succ', mul_assoc]; linarith,
    Int.fract_intCast_add]
  by_cases hh : Int.fract ((2 : ℝ) ^ k * x) < 1 / 2
  · rw [Int.fract_eq_self.mpr ⟨by linarith [Int.fract_nonneg ((2 : ℝ) ^ k * x)], by linarith⟩]
    simp_rw [blockProfile_def]; split_ifs <;> first | rfl | (exfalso; linarith)
  · rw [show 2 * Int.fract ((2 : ℝ) ^ k * x) = (1 : ℤ) + (2 * Int.fract ((2 : ℝ) ^ k * x) - 1) by
      push_cast; ring, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith [not_lt.mp hh],
        by linarith [Int.fract_lt_one ((2 : ℝ) ^ k * x)]⟩]
    simp_rw [blockProfile_def]; split_ifs <;> first | rfl | (exfalso; linarith)

private lemma intervalIntegral_dyadicDensity_block {k m : ℕ} (hm : m < 2 ^ k) {θ a : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (h : ℝ → ℝ) :
    ∫ x in ((m : ℝ) / 2 ^ k)..(((m : ℝ) + 1) / 2 ^ k), h (dyadicDensity k θ a x) =
      ((2 : ℝ) ^ k)⁻¹ * ((1 / 2) * h (1 + a) + (1 / 2) * h (1 - a)) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : (m : ℝ) / 2 ^ k ≤ ((m : ℝ) + 1) / 2 ^ k := by gcongr; linarith
  trans ∫ x in ((m : ℝ) / 2 ^ k)..(((m : ℝ) + 1) / 2 ^ k),
      h (blockProfile θ a ((2 : ℝ) ^ k * x - m))
  · simp only [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ congrArg h ?_
    have hfl : ⌊(2 : ℝ) ^ k * x⌋ = (m : ℤ) := Int.floor_eq_iff.mpr
      ⟨by push_cast; exact ((div_lt_iff₀' h2k).mp hx.1).le,
       by push_cast; exact (lt_div_iff₀' h2k).mp hx.2⟩
    simp [dyadicDensity_def, (div_nonneg (by positivity) h2k.le).trans hx.1.le,
      hx.2.trans_le ((div_le_one h2k).mpr (by exact_mod_cast Nat.succ_le_of_lt hm)), Int.fract, hfl]
  · rw [intervalIntegral.integral_comp_mul_sub (fun y ↦ h (blockProfile θ a y)) h2k.ne' m,
      show (2 : ℝ) ^ k * ((m : ℝ) / 2 ^ k) - m = 0 by rw [mul_div_cancel₀ _ h2k.ne', sub_self],
      show (2 : ℝ) ^ k * (((m : ℝ) + 1) / 2 ^ k) - m = 1 by rw [mul_div_cancel₀ _ h2k.ne']; ring,
      smul_eq_mul, intervalIntegral_step4 (b := 1 / 2 - θ / 4) (c := 3 / 4 - θ / 4) (d := 3 / 4)
        (by linarith) (by linarith) (by linarith) (by norm_num)
        (fun _ hy ↦ by rw [blockProfile_def, ite_eq_left hy.2])
        (fun _ hy ↦ by rw [blockProfile_def, ite_eq_right (by linarith [hy.1]), ite_eq_left hy.2])
        (fun _ hy ↦ by rw [blockProfile_def, ite_eq_right (by linarith [hy.1]),
          ite_eq_right (by linarith [hy.1]), ite_eq_left hy.2])
        (fun _ hy ↦ by rw [blockProfile_def, ite_eq_right (by linarith [hy.1]),
          ite_eq_right (by linarith [hy.1]), ite_eq_right (by linarith [hy.1])])]; ring

private lemma intervalIntegral_comp_dyadicDensity {k : ℕ} {θ a : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x in (0 : ℝ)..1, h (dyadicDensity k θ a x) = (1 / 2) * h (1 + a) + (1 / 2) * h (1 - a) := by
  let pt : ℕ → ℝ := fun m ↦ (m : ℝ) / (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := 2 ^ k)
    (f := fun x ↦ h (dyadicDensity k θ a x)) fun m _ ↦ intervalIntegrable_of_bound
      (by dsimp [pt]; gcongr; linarith)
      (hh.comp (measurable_dyadicDensity k θ a)).aestronglyMeasurable
      (C := max |h (1 + a)| (max |h (1 - a)| |h 1|)) fun x ↦ by
        rw [dyadicDensity_def, blockProfile_def]; split_ifs <;> simp [le_max_iff]
  rw [show pt 0 = 0 by simp [pt], show pt (2 ^ k) = 1 by simp [pt]] at hsum
  rw [← hsum, Finset.sum_congr rfl fun m hm ↦ by
    simpa [pt] using intervalIntegral_dyadicDensity_block (Finset.mem_range.mp hm) hθ0 hθ1 h]
  simp [h2k.ne']

private lemma continuous_integral_dyadicDensity_theta (f : BoundedContinuousFunction ℝ ℝ)
    (k : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Continuous (fun θ : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * dyadicDensity k θ a x) := by
  refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let B : Set ℝ := ⋃ m : ℤ, ({((m : ℝ) + (1 / 2 - θ₀ / 4)) / (2 : ℝ) ^ k,
    ((m : ℝ) + (3 / 4 - θ₀ / 4)) / (2 : ℝ) ^ k} : Set ℝ)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ ‖f‖ * (1 + a))
    (Eventually.of_forall fun θ ↦
      (f.continuous.measurable.mul (measurable_dyadicDensity k θ a)).aestronglyMeasurable)
    (Eventually.of_forall fun θ ↦ ae_of_all _ fun x _ ↦ by
      have hbd := dyadicDensity_bounds (k := k) (θ := θ) (a := a) (x := x) ha0
      have hnn := (sub_pos.mpr ha1).le.trans hbd.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul (f.norm_coe_le_norm x) hbd.2 hnn (norm_nonneg f)) intervalIntegrable_const ?_
  filter_upwards [compl_mem_ae_iff.mpr ((Set.countable_iUnion fun _ ↦
    (Set.countable_singleton _).insert _).measure_zero (μ := volume) : volume B = 0)] with x hxB _
  set y := Int.fract ((2 : ℝ) ^ k * x)
  have hev (c : ℝ) (hc : c ∈ ({1 / 2, 3 / 4} : Set ℝ)) :
      ∀ᶠ θ in 𝓝 θ₀, (y < c - θ / 4 ↔ y < c - θ₀ / 4) := by
    have hne : y ≠ c - θ₀ / 4 := fun hfr ↦ hxB <| mem_iUnion.mpr ⟨⌊(2 : ℝ) ^ k * x⌋, by
      have hm : x = ((⌊(2 : ℝ) ^ k * x⌋ : ℝ) + (c - θ₀ / 4)) / (2 : ℝ) ^ k := by
        rw [← hfr, Int.floor_add_fract, mul_div_cancel_left₀ _ h2k.ne']
      rcases hc with rfl | rfl <;> [exact Or.inl hm; exact Or.inr hm]⟩
    have hc_cont : Continuous fun θ : ℝ ↦ c - θ / 4 := by fun_prop
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((isOpen_lt continuous_const hc_cont).eventually_mem h).mono
        fun _ hθ ↦ iff_of_true hθ h
    · exact ((isOpen_lt hc_cont continuous_const).eventually_mem h).mono
        fun _ hθ ↦ iff_of_false hθ.not_gt h.not_gt
  refine (continuousAt_const (y := f x * dyadicDensity k θ₀ a x)).congr ?_
  filter_upwards [(hev _ (Or.inl rfl)).and (hev _ (Or.inr rfl))] with θ ⟨h1, h2⟩
  congr 1; simp_rw [dyadicDensity_def]; split_ifs
  · simp_rw [blockProfile_def]; simp only [y] at h1 h2; simp only [h1, h2]
  · rfl

private lemma continuousOn_integral_dyadicDensity_param (f : BoundedContinuousFunction ℝ ℝ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ContinuousOn (fun u : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * dyadicDensity ⌊u⌋₊ (u - ⌊u⌋₊) a x)
      (Ici 0) := by
  let F : ℝ → ℝ := fun u ↦ ∫ x in (0 : ℝ)..1, f x * dyadicDensity ⌊u⌋₊ (u - ⌊u⌋₊) a x
  have hC (m : ℕ) : ContinuousOn F (Icc (m : ℝ) (m + 1)) :=
    ((continuous_integral_dyadicDensity_theta f m ha0 ha1).comp
        (continuous_id.sub (continuous_const (y := (m : ℝ))))).continuousOn.congr fun u hu ↦ by
      dsimp [F]; rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
        simp [dyadicDensity_succ_zero]
      · rw [(Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hu.1)).mpr ⟨hu.1, hlt⟩]
  intro u₀ hu₀; by_cases hgt : (⌊u₀⌋₊ : ℝ) < u₀
  · exact ((hC ⌊u₀⌋₊).continuousAt (Icc_mem_nhds hgt (Nat.lt_floor_add_one u₀))).continuousWithinAt
  · have hu_nat : u₀ = (⌊u₀⌋₊ : ℝ) := le_antisymm (not_lt.mp hgt) (Nat.floor_le hu₀)
    rcases Nat.eq_zero_or_pos ⌊u₀⌋₊ with hm0 | hm_pos
    · rw [hu_nat, hm0, Nat.cast_zero]
      exact (hC 0 0 ⟨by norm_num, by norm_num⟩).mono_left
        (nhdsWithin_le_iff.mpr (by simpa using Icc_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)))
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hu_eq : u₀ = (m : ℝ) + 1 := by rw [hu_nat, hm]; push_cast; rfl
      have hU := (hC m).union_of_isClosed (hC (m + 1)) isClosed_Icc isClosed_Icc
      rw [show (m + 1 : ℕ) = (m : ℝ) + 1 from by push_cast; rfl,
        show (m : ℝ) + 1 + 1 = m + 2 by ring, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
        at hU
      exact (hU.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

private lemma integral_diff_dyadicDensity_le (f : BoundedContinuousFunction ℝ ℝ) {k K : ℕ}
    {θ a : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hk : K ≤ k) {ε : ℝ}
    (huc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |x - y| ≤ (2 : ℝ)⁻¹ ^ K → |f x - f y| ≤ ε) :
    |∫ x in (0 : ℝ)..1, f x * (dyadicDensity k θ a x - 1)| ≤ ε := by
  let pt : ℕ → ℝ := fun m ↦ (m : ℝ) / (2 : ℝ) ^ k
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiff (x) : |dyadicDensity k θ a x - 1| ≤ 1 :=
    let h := dyadicDensity_bounds (k := k) (θ := θ) (a := a) (x := x) ha0
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hm_d : Measurable (fun x ↦ dyadicDensity k θ a x - 1) :=
    (measurable_dyadicDensity k θ a).sub measurable_const
  have hint (m : ℕ) : IntervalIntegrable
      (fun x ↦ f x * (dyadicDensity k θ a x - 1)) volume (pt m) (pt (m + 1)) :=
    intervalIntegrable_of_bound (by dsimp [pt]; gcongr; linarith)
      (f.continuous.measurable.mul hm_d).aestronglyMeasurable (C := ‖f‖) fun x ↦ by
        simpa [abs_mul] using mul_le_mul (f.norm_coe_le_norm x) (hdiff x) (abs_nonneg _)
          (norm_nonneg f)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := 2 ^ k)
    fun m _ ↦ hint m
  rw [show pt 0 = 0 by simp [pt], show pt (2 ^ k) = 1 by simp [pt]] at hsum
  rw [← hsum]; refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun _ ↦ ε * ((2 : ℝ) ^ k)⁻¹) fun m hm ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp [h2k.ne'])
  have hm' := Finset.mem_range.mp hm
  have hle : pt m ≤ pt (m + 1) := by dsimp [pt]; gcongr; linarith
  have hblk0 : ∫ x in pt m..pt (m + 1), f (pt m) * (dyadicDensity k θ a x - 1) = 0 := by
    rw [intervalIntegral.integral_const_mul]; dsimp only [pt]; push_cast
    rw [intervalIntegral_dyadicDensity_block hm' hθ0 hθ1 (· - 1)]; ring
  have hptm : pt m ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [pt]; positivity, by
    rw [show pt m = (m : ℝ) / 2 ^ k from rfl, div_le_one h2k]; exact_mod_cast hm'.le⟩
  rw [← sub_zero (∫ x in pt m..pt (m + 1), _), ← hblk0, ← intervalIntegral.integral_sub (hint m)
      ((intervalIntegrable_of_bound hle hm_d.aestronglyMeasurable (C := 1) hdiff).const_mul _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun x hx ↦ ?_).trans_eq
    (by rw [show pt (m + 1) - pt m = ((2 : ℝ) ^ k)⁻¹ by dsimp [pt]; push_cast; ring,
      abs_of_pos (inv_pos.mpr h2k)])
  rw [uIoc_of_le hle] at hx; rw [← sub_mul, Real.norm_eq_abs, abs_mul]
  have hdx : |x - pt m| ≤ (2 : ℝ)⁻¹ ^ K :=
    ((abs_of_nonneg (sub_nonneg.mpr hx.1.le)).trans_le (by linarith [hx.2])).trans <|
      (show pt (m + 1) - pt m = (2 : ℝ)⁻¹ ^ k by
        dsimp [pt]; rw [inv_pow]; push_cast; ring).le.trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) hk)
  simpa using mul_le_mul (huc x ⟨hptm.1.trans hx.1.le, hx.2.trans <| by
    dsimp [pt]; push_cast; rw [div_le_one h2k]; exact_mod_cast Nat.succ_le_of_lt hm'⟩ (pt m) hptm
    hdx) (hdiff x) (abs_nonneg _) (by simpa using huc (pt m) hptm (pt m) hptm (by simp))

/-! ### 2. Forward Counterexample Construction and Refutation -/

/-- Step density `fwdDensity T'` on `[0, 1)` for the weakly continuous forward counterexample. -/
noncomputable def fwdDensity (T' x : ℝ) : ℝ :=
  if T' ∈ Ioo (0 : ℝ) (1 / 2) then
    let u := 1 / (4 * min T' (1 / 2 - T')) - 1; dyadicDensity ⌊u⌋₊ (u - ⌊u⌋₊) (3 / 4) x
  else if T' ∈ Ioo (1 / 2 : ℝ) (3 / 4) then
    let u := 1 / (8 * min (T' - 1 / 2) (3 / 4 - T')) - 1
    dyadicDensity ⌊u⌋₊ (u - ⌊u⌋₊) (1 / 2) x
  else 1

/-- Definitional unfolding of `fwdDensity`. -/
theorem fwdDensity_def (T' x : ℝ) :
    fwdDensity T' x =
      if T' ∈ Ioo (0 : ℝ) (1 / 2) then
        let u := 1 / (4 * min T' (1 / 2 - T')) - 1; dyadicDensity ⌊u⌋₊ (u - ⌊u⌋₊) (3 / 4) x
      else if T' ∈ Ioo (1 / 2 : ℝ) (3 / 4) then
        let u := 1 / (8 * min (T' - 1 / 2) (3 / 4 - T')) - 1
        dyadicDensity ⌊u⌋₊ (u - ⌊u⌋₊) (1 / 2) x
      else 1 := (rfl)

private lemma measurable_fwdDensity (T' : ℝ) : Measurable (fwdDensity T') := by
  rw [funext (fwdDensity_def T')]
  split_ifs <;> first | exact measurable_dyadicDensity _ _ _ | exact measurable_const

private lemma fwdDensity_bounds (T' x : ℝ) : 1 / 4 ≤ fwdDensity T' x ∧ fwdDensity T' x ≤ 2 := by
  have hbd (k : ℕ) (θ a : ℝ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3 / 4) :
      1 / 4 ≤ dyadicDensity k θ a x ∧ dyadicDensity k θ a x ≤ 2 :=
    let h := dyadicDensity_bounds (k := k) (θ := θ) (a := a) (x := x) ha0
    ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [fwdDensity_def]; split_ifs <;> first
    | exact hbd _ _ (3 / 4) (by norm_num) (by norm_num)
    | exact hbd _ _ (1 / 2) (by norm_num) (by norm_num) | norm_num

private lemma scale1_bounds {T' : ℝ} (hT' : T' ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < 4 * min T' (1 / 2 - T') ∧ 4 * min T' (1 / 2 - T') ≤ 1 :=
  ⟨mul_pos (by norm_num) (lt_min hT'.1 (sub_pos.mpr hT'.2)),
    by rcases le_total T' (1 / 2 - T') with h | h <;>
      linarith [min_le_left T' (1 / 2 - T'), min_le_right T' (1 / 2 - T')]⟩

private lemma scale2_bounds {T' : ℝ} (hT' : T' ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    0 < 8 * min (T' - 1 / 2) (3 / 4 - T') ∧ 8 * min (T' - 1 / 2) (3 / 4 - T') ≤ 1 :=
  ⟨mul_pos (by norm_num) (lt_min (sub_pos.mpr hT'.1) (sub_pos.mpr hT'.2)),
    by rcases le_total (T' - 1 / 2) (3 / 4 - T') with h | h <;>
      linarith [min_le_left (T' - 1 / 2) (3 / 4 - T'), min_le_right (T' - 1 / 2) (3 / 4 - T')]⟩

private lemma integral_comp_fwdDensity (T' : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x in (0 : ℝ)..1, h (fwdDensity T' x) =
      if T' ∈ Ioo (0 : ℝ) (1 / 2) then (1 / 2) * h (7 / 4) + (1 / 2) * h (1 / 4)
      else if T' ∈ Ioo (1 / 2 : ℝ) (3 / 4) then (1 / 2) * h (3 / 2) + (1 / 2) * h (1 / 2)
      else h 1 := by
  simp_rw [fwdDensity_def]; split_ifs with h1 h2
  · have hm := frac_floor_mem_Icc
      (sub_nonneg.mpr ((one_le_div (scale1_bounds h1).1).mpr (scale1_bounds h1).2))
    rw [intervalIntegral_comp_dyadicDensity hm.1 hm.2 hh]; norm_num
  · have hm := frac_floor_mem_Icc
      (sub_nonneg.mpr ((one_le_div (scale2_bounds h2).1).mpr (scale2_bounds h2).2))
    rw [intervalIntegral_comp_dyadicDensity hm.1 hm.2 hh]; norm_num
  · simp

/-- `fwdDensity T'` defines a probability density with respect to `Uniform[0, 1)`. -/
theorem isProbabilityMeasure_fwdDensity (T' : ℝ) :
    IsProbabilityMeasure ((volume.restrict (Ico (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (fwdDensity T' x))) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn (x) : 0 ≤ fwdDensity T' x := by linarith [(fwdDensity_bounds T' x).1]
  have hint : Integrable (fwdDensity T') (volume.restrict (Ico (0 : ℝ) 1)) :=
    Integrable.of_bound (measurable_fwdDensity T').aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact (fwdDensity_bounds T' x).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change ENNReal.ofReal (∫ x in (0 : ℝ)..1, id (fwdDensity T' x)) = 1
  rw [integral_comp_fwdDensity T' measurable_id]; split_ifs <;> norm_num

/-- Weakly continuous posterior family `ℝ → ℝ → ProbabilityMeasure ℝ` (constant in `t`) whose
forward CIR metric at `t = 0, T = 1` violates `AntitoneOn` and the endpoint-maximum identity
despite attaining `approxObjForwardCirLen = objForwardCirLen`. -/
noncomputable def fwdCounterexampleP (_t T' : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(volume.restrict (Ico (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (fwdDensity T' x)),
    isProbabilityMeasure_fwdDensity T'⟩

/-- Definitional unfolding of `fwdCounterexampleP`. -/
theorem fwdCounterexampleP_def (t T' : ℝ) :
    (fwdCounterexampleP t T' : Measure ℝ) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (fwdDensity T' x)) := (rfl)

private lemma integral_fwdCounterexampleP (t : ℝ) (f : BoundedContinuousFunction ℝ ℝ) (T' : ℝ) :
    ∫ x, f x ∂(fwdCounterexampleP t T' : Measure ℝ) =
      ∫ x in (0 : ℝ)..1, f x * fwdDensity T' x := by
  rw [fwdCounterexampleP_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_fwdDensity T').ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x ↦ (ENNReal.ofReal (fwdDensity T' x)).toReal • f x) =
      fun x ↦ f x * fwdDensity T' x by ext x; rw [smul_eq_mul,
        ENNReal.toReal_ofReal (by linarith [(fwdDensity_bounds T' x).1]), mul_comm],
    Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma tendsto_fwdDensity_of_scale_lt (f : BoundedContinuousFunction ℝ ℝ) {T₀ : ℝ}
    (hT₀ : T₀ = 0 ∨ T₀ = 1 / 2 ∨ T₀ = 3 / 4) :
    ContinuousWithinAt (fun T' ↦ ∫ x in (0 : ℝ)..1, f x * fwdDensity T' x) (Icc 0 1) T₀ := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ₁ (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlim (x) : fwdDensity T₀ x = 1 := by
    rcases hT₀ with rfl | rfl | rfl <;> norm_num [fwdDensity_def]
  refine ⟨1 / (16 * ((K : ℝ) + 2)), by positivity, fun T' _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢; simp_rw [hlim, mul_one]
  have hi1 : IntervalIntegrable (fun x ↦ f x * fwdDensity T' x) volume 0 1 :=
    intervalIntegrable_of_bound zero_le_one
      (f.continuous.measurable.mul (measurable_fwdDensity T')).aestronglyMeasurable
      (C := ‖f‖ * 2) fun x ↦ by
        have hp : 0 ≤ fwdDensity T' x := by linarith [(fwdDensity_bounds T' x).1]
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul (f.norm_coe_le_norm x) (fwdDensity_bounds T' x).2 hp (norm_nonneg f)
  rw [← intervalIntegral.integral_sub hi1 (f.continuous.intervalIntegrable 0 1),
    show (fun x ↦ f x * fwdDensity T' x - f x) = fun x ↦ f x * (fwdDensity T' x - 1) by
      ext x; ring]
  have h8 : 8 * (1 / (16 * ((K : ℝ) + 2))) < 1 / ((K : ℝ) + 2) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have h16 : (1 : ℝ) / (16 * ((K : ℝ) + 2)) ≤ 1 / 32 := one_div_le_one_div_of_le
    (by norm_num) (by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K])
  have hd : 0 < (1 : ℝ) / (16 * ((K : ℝ) + 2)) := by positivity
  have hcall {s a : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hslt : s < 1 / ((K : ℝ) + 2))
      (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : |∫ x in (0 : ℝ)..1,
        f x * (dyadicDensity ⌊1 / s - 1⌋₊ (1 / s - 1 - ⌊1 / s - 1⌋₊) a x - 1)| < ε := by
    have hdiv : (K : ℝ) + 2 < 1 / s :=
      (lt_div_iff₀ hs0).mpr (by linarith [(lt_div_iff₀ (by positivity)).mp hslt])
    have hm := frac_floor_mem_Icc (sub_nonneg.mpr ((one_le_div hs0).mpr hs1))
    exact (integral_diff_dyadicDensity_le f hm.1 hm.2 ha0 ha1 (Nat.le_floor (by linarith))
      fun x hx y hy hxy ↦ (huc x hx y hy (lt_of_le_of_lt hxy hK)).le).trans_lt (half_lt_self hε)
  simp_rw [fwdDensity_def]; split_ifs with ha hb
  · refine hcall (scale1_bounds ha).1 (scale1_bounds ha).2 ?_ (by norm_num) (by norm_num)
    rcases hT₀ with rfl | rfl | rfl
    · linarith [(abs_lt.mp hdist).2, min_le_left T' (1 / 2 - T'), h8, hd]
    · linarith [(abs_lt.mp hdist).1, min_le_right T' (1 / 2 - T'), h8, hd]
    · exfalso; linarith [(abs_lt.mp hdist).1, h16, ha.2]
  · refine hcall (scale2_bounds hb).1 (scale2_bounds hb).2 ?_ (by norm_num) (by norm_num)
    rcases hT₀ with rfl | rfl | rfl
    · exfalso; linarith [(abs_lt.mp hdist).2, h16, hb.1]
    · linarith [(abs_lt.mp hdist).2, min_le_left (T' - 1 / 2) (3 / 4 - T'), h8, hd]
    · linarith [(abs_lt.mp hdist).1, min_le_right (T' - 1 / 2) (3 / 4 - T'), h8, hd]
  · simpa using hε

private lemma continuousWithinAt_dyadic_comp {f : BoundedContinuousFunction ℝ ℝ}
    {s : Set ℝ} {T₀ : ℝ} (a : ℝ) (u : ℝ → ℝ) (hs : s ∈ 𝓝[Icc (0 : ℝ) 1] T₀) (hT₀ : T₀ ∈ s)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hu_cont : ContinuousOn u s) (hu_nn : ∀ T' ∈ s, 0 ≤ u T')
    (h_eq : ∀ T' ∈ s, ∀ x, fwdDensity T' x = dyadicDensity ⌊u T'⌋₊ (u T' - ⌊u T'⌋₊) a x) :
    ContinuousWithinAt (fun T' ↦ ∫ x in (0 : ℝ)..1, f x * fwdDensity T' x) (Icc 0 1) T₀ := by
  have hcomp := (continuousOn_integral_dyadicDensity_param f ha0 ha1).comp hu_cont hu_nn
  rw [ContinuousWithinAt, show ∫ x in (0 : ℝ)..1, f x * fwdDensity T₀ x =
      ∫ x in (0 : ℝ)..1, f x * dyadicDensity ⌊u T₀⌋₊ (u T₀ - ⌊u T₀⌋₊) a x by
    congr 1; ext x; rw [h_eq T₀ hT₀ x]]
  refine ((hcomp T₀ hT₀).mono_left (nhdsWithin_le_iff.mpr hs)).congr' (EventuallyEq.symm ?_)
  filter_upwards [hs] with T' hT'; congr 1; ext x; rw [h_eq T' hT' x]

private lemma fwdDensity_ge_three_fourths {T' : ℝ} (hT' : 3 / 4 ≤ T') (x : ℝ) :
    fwdDensity T' x = 1 := by
  rw [fwdDensity_def, ite_eq_right (fun h ↦ by linarith [h.2]),
    ite_eq_right (fun h ↦ by linarith [h.2])]

/-- Weak continuity of `T' ↦ fwdCounterexampleP t T'` on `[0, 1]` for every `t : ℝ`. -/
theorem continuousOn_fwdCounterexampleP (t : ℝ) :
    ContinuousOn (fwdCounterexampleP t) (Icc (0 : ℝ) 1) := by
  intro T₀ hT₀
  rw [ContinuousWithinAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  change ContinuousWithinAt
    (fun T' ↦ ∫ x, f x ∂(fwdCounterexampleP t T' : Measure ℝ)) (Icc 0 1) T₀
  simp_rw [integral_fwdCounterexampleP t f]
  rcases eq_or_lt_of_le hT₀.1 with rfl | hgt0
  · exact tendsto_fwdDensity_of_scale_lt f (Or.inl rfl)
  · rcases lt_trichotomy T₀ (1 / 2) with hlt2 | rfl | hgt2
    · refine continuousWithinAt_dyadic_comp (3 / 4)
        (fun T' ↦ 1 / (4 * min T' (1 / 2 - T')) - 1)
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt0, hlt2⟩)) ⟨hgt0, hlt2⟩ (by norm_num)
        (by norm_num) (fun T' hT' ↦ ContinuousAt.continuousWithinAt <| by
          have hne : 4 * min T' (1 / 2 - T') ≠ 0 := (scale1_bounds hT').1.ne'
          fun_prop (disch := assumption))
        (fun T' hT' ↦
          sub_nonneg.mpr ((one_le_div (scale1_bounds hT').1).mpr (scale1_bounds hT').2))
        fun T' hT' x ↦ by rw [fwdDensity_def, ite_eq_left hT']
    · exact tendsto_fwdDensity_of_scale_lt f (Or.inr (Or.inl rfl))
    · rcases lt_trichotomy T₀ (3 / 4) with hlt3 | rfl | hgt3
      · refine continuousWithinAt_dyadic_comp (1 / 2)
          (fun T' ↦ 1 / (8 * min (T' - 1 / 2) (3 / 4 - T')) - 1)
          (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt2, hlt3⟩)) ⟨hgt2, hlt3⟩ (by norm_num)
          (by norm_num) (fun T' hT' ↦ ContinuousAt.continuousWithinAt <| by
            have hne : 8 * min (T' - 1 / 2) (3 / 4 - T') ≠ 0 := (scale2_bounds hT').1.ne'
            fun_prop (disch := assumption))
          (fun T' hT' ↦
            sub_nonneg.mpr ((one_le_div (scale2_bounds hT').1).mpr (scale2_bounds hT').2))
          fun T' hT' x ↦ by
            rw [fwdDensity_def, ite_eq_right (fun h ↦ by linarith [h.2, hT'.1]), ite_eq_left hT']
      · exact tendsto_fwdDensity_of_scale_lt f (Or.inr (Or.inr rfl))
      · have hcongr : (fun T' ↦ ∫ x in (0 : ℝ)..1, f x * fwdDensity T' x) =ᶠ[𝓝[Icc 0 1] T₀]
            fun _ ↦ ∫ x in (0 : ℝ)..1, f x := by
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt3)] with T' hT'
          simp_rw [fwdDensity_ge_three_fourths (mem_Ioi.mp hT').le, mul_one]
        exact continuousWithinAt_const.congr_of_eventuallyEq hcongr
          (by simp_rw [fwdDensity_ge_three_fourths hgt3.le, mul_one])

private lemma aciDivergence_fwdCounterexampleP (T' : ℝ) :
    aciDivergence (fwdCounterexampleP 0 1) (fwdCounterexampleP 0 T') =
      if T' ∈ Ioo (0 : ℝ) (1 / 2) then ENNReal.ofReal (-2⁻¹ * Real.log (7 / 16))
      else if T' ∈ Ioo (1 / 2 : ℝ) (3 / 4) then ENNReal.ofReal (-2⁻¹ * Real.log (3 / 4))
      else 0 := by
  let ν : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have h1_eq : (fun x ↦ ENNReal.ofReal (fwdDensity 1 x)) = fun _ ↦ ENNReal.ofReal 1 := by
    ext x; rw [fwdDensity_ge_three_fourths (by norm_num)]
  have _ : IsProbabilityMeasure (ν.withDensity (fun _ : ℝ ↦ ENNReal.ofReal 1)) := by
    rw [← h1_eq]; exact isProbabilityMeasure_fwdDensity 1
  have _ := isProbabilityMeasure_fwdDensity T'; have _ : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have h_pos (x : ℝ) : 0 < fwdDensity T' x ∧ 0 < (1 : ℝ) :=
    ⟨lt_of_lt_of_le (by norm_num) (fwdDensity_bounds T' x).1, one_pos⟩
  have heq : logLikelihoodRatio (fwdDensity T') (fun _ ↦ 1) =
      fun x ↦ Real.log (fwdDensity T' x) := by ext x; rw [logLikelihoodRatio_apply, div_one]
  have h_int : Integrable (logLikelihoodRatio (fwdDensity T') (fun _ ↦ 1))
      (ν.withDensity (fun _ ↦ ENNReal.ofReal 1)) := by
    rw [heq]; refine Integrable.of_bound
      (Real.measurable_log.comp (measurable_fwdDensity T')).aestronglyMeasurable
      (max |Real.log (1 / 4)| |Real.log 2|) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; have hhi := Real.log_le_log (h_pos x).1 (fwdDensity_bounds T' x).2
    have hlo := Real.log_le_log (by norm_num) (fwdDensity_bounds T' x).1
    have hm1 : |Real.log (1 / 4)| ≤ max |Real.log (1 / 4)| |Real.log 2| := le_max_left _ _
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (1 / 4))],
      hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hkl := ProbabilityTheory.klDiv_withDensity_eq_ofReal_neg_integral ν
    (measurable_fwdDensity T') measurable_const h_pos h_int
  rw [aciDivergence_def, fwdCounterexampleP_def, fwdCounterexampleP_def, h1_eq, hkl,
    show ν.withDensity (fun _ : ℝ ↦ ENNReal.ofReal 1) = ν by
      simp only [ENNReal.ofReal_one]; exact withDensity_one,
    show ∫ x, logLikelihoodRatio (fwdDensity T') (fun _ ↦ 1) x ∂ν =
      ∫ x in (0 : ℝ)..1, Real.log (fwdDensity T' x) by
        rw [heq, show ν = volume.restrict (Ico (0 : ℝ) 1) from rfl,
          Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one],
    integral_comp_fwdDensity T' Real.measurable_log]
  split_ifs <;> first
    | (congr 1; rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num) | simp

/-- Exact piecewise evaluation of `forwardCirMetric fwdCounterexampleP 1 0 τ` on `[0, 1]`. -/
theorem forwardCirMetric_fwdCounterexampleP (τ : ℝ) :
    forwardCirMetric fwdCounterexampleP 1 0 τ =
      if τ ∈ Ioo (0 : ℝ) (1 / 2) then -2⁻¹ * Real.log (7 / 16)
      else if τ ∈ Ioo (1 / 2 : ℝ) (3 / 4) then -2⁻¹ * Real.log (3 / 4) else 0 := by
  rw [forwardCirMetric_def, cirMetric_def, aciMetric_def, zero_add, sub_zero, mul_one,
    aciDivergence_fwdCounterexampleP τ]
  split_ifs <;> first
    | exact ENNReal.toReal_ofReal (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (Real.log_nonpos (by norm_num) (by norm_num))) | simp

private lemma c2_lt_c1 :
    0 < -2⁻¹ * Real.log (3 / 4) ∧ -2⁻¹ * Real.log (3 / 4) < -2⁻¹ * Real.log (7 / 16) :=
  ⟨by have := Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num); nlinarith,
   by have := Real.log_lt_log (by norm_num : (0 : ℝ) < 7 / 16) (by norm_num : (7 / 16 : ℝ) < 3 / 4)
      nlinarith⟩

/-- Positivity and exact value of `maxForwardCir fwdCounterexampleP 1 0`. -/
theorem maxForwardCir_fwdCounterexampleP :
    maxForwardCir fwdCounterexampleP 1 0 = -2⁻¹ * Real.log (7 / 16) ∧
      0 < maxForwardCir fwdCounterexampleP 1 0 := by
  obtain ⟨hc₂, hc₂₁⟩ := c2_lt_c1; set c₁ : ℝ := -2⁻¹ * Real.log (7 / 16)
  have hmem4 : c₁ ∈ forwardCirMetric fwdCounterexampleP 1 0 '' Icc 0 1 := ⟨1 / 4,
    ⟨by norm_num, by norm_num⟩,
    by rw [forwardCirMetric_fwdCounterexampleP, ite_eq_left ⟨by norm_num, by norm_num⟩]⟩
  have hbdd : ∀ y ∈ forwardCirMetric fwdCounterexampleP 1 0 '' Icc 0 1, y ≤ c₁ := by
    rintro _ ⟨τ, _, rfl⟩; rw [forwardCirMetric_fwdCounterexampleP]
    split_ifs <;> [rfl; exact hc₂₁.le; exact (hc₂.trans hc₂₁).le]
  have hmax : maxForwardCir fwdCounterexampleP 1 0 = c₁ :=
    le_antisymm (csSup_le ⟨c₁, hmem4⟩ hbdd) (le_csSup ⟨c₁, hbdd⟩ hmem4)
  exact ⟨hmax, hmax ▸ hc₂.trans hc₂₁⟩

/-- `fwdCounterexampleP` is weakly continuous in `t` for every `T'` and weakly continuous on
`[0, 1]` as a function of `T'` (hence `forwardCirMetric` is lower semicontinuous and Borel
measurable on `[0, 1]`), has `0 < maxForwardCir`, and satisfies
`approxObjForwardCirLen = objForwardCirLen`, while `forwardCirMetric` fails `AntitoneOn` and
its maximum strictly differs from its value at `τ = 0`. -/
theorem forwardCir_eq12_counterexample :
    (∀ T', Continuous (fun t ↦ fwdCounterexampleP t T')) ∧
    ContinuousOn (fwdCounterexampleP 0) (Icc (0 : ℝ) 1) ∧
    LowerSemicontinuousOn (forwardCirMetric fwdCounterexampleP 1 0) (Icc (0 : ℝ) 1) ∧
    Measurable (fun τ : Icc (0 : ℝ) 1 ↦ forwardCirMetric fwdCounterexampleP 1 0 τ) ∧
    0 < maxForwardCir fwdCounterexampleP 1 0 ∧
    approxObjForwardCirLen fwdCounterexampleP 1 0 = objForwardCirLen fwdCounterexampleP 1 0 ∧
    ¬ AntitoneOn (forwardCirMetric fwdCounterexampleP 1 0) (Icc (0 : ℝ) 1) ∧
    maxForwardCir fwdCounterexampleP 1 0 ≠ forwardCirMetric fwdCounterexampleP 1 0 0 := by
  have hcont := continuousOn_fwdCounterexampleP 0
  have hfin : ∀ τ ∈ Icc (0 : ℝ) 1,
      aciDivergence (fwdCounterexampleP 0 1) (fwdCounterexampleP 0 (0 + τ * (1 - 0))) ≠ ⊤ :=
    fun τ _ ↦ by
      rw [zero_add, sub_zero, mul_one, aciDivergence_fwdCounterexampleP]; split_ifs <;> simp
  obtain ⟨hM_eq, hM_pos⟩ := maxForwardCir_fwdCounterexampleP
  set c₁ : ℝ := -2⁻¹ * Real.log (7 / 16); set c₂ : ℝ := -2⁻¹ * Real.log (3 / 4)
  obtain ⟨hc₂, hc₂₁⟩ := c2_lt_c1; change 0 < c₂ at hc₂; change c₂ < c₁ at hc₂₁
  have hf1 : ∀ τ ∈ Ioo (0 : ℝ) (1 / 2), forwardCirMetric fwdCounterexampleP 1 0 τ = c₁ :=
    fun _ h ↦ by rw [forwardCirMetric_fwdCounterexampleP, ite_eq_left h]
  have hf2 : ∀ τ ∈ Ioo (1 / 2 : ℝ) (3 / 4), forwardCirMetric fwdCounterexampleP 1 0 τ = c₂ :=
    fun _ h ↦ by rw [forwardCirMetric_fwdCounterexampleP,
      ite_eq_right (fun k ↦ by linarith [k.2, h.1]), ite_eq_left h]
  have hf3 : ∀ τ, 3 / 4 ≤ τ → forwardCirMetric fwdCounterexampleP 1 0 τ = 0 := fun _ h ↦ by
    rw [forwardCirMetric_fwdCounterexampleP, ite_eq_right (fun k ↦ by linarith [k.2]),
      ite_eq_right (fun k ↦ by linarith [k.2])]
  have h_subj1 : ∀ ε ∈ Ioo 0 c₂, subjForwardCirLen fwdCounterexampleP 1 0 ε = 3 / 4 :=
    fun ε hε ↦ by
      rw [subjForwardCirLen_def, ite_eq_right (not_le.mpr (hM_eq ▸ hε.2.trans hc₂₁)),
        sub_zero, one_mul]
      exact sSup_Icc_eq_of_gt _ (5 / 8) (3 / 4) ε (by norm_num) (by norm_num) (by norm_num)
        (fun τ hτ ↦ (hf2 τ ⟨by linarith [hτ.1], hτ.2⟩).symm ▸ hε.2)
        fun τ _ hge ↦ (hf3 τ hge).symm ▸ hε.1.le
  have h_subj2 : ∀ ε ∈ Ioo c₂ c₁, subjForwardCirLen fwdCounterexampleP 1 0 ε = 1 / 2 :=
    fun ε hε ↦ by
      rw [subjForwardCirLen_def, ite_eq_right (not_le.mpr (hM_eq ▸ hε.2)), sub_zero, one_mul]
      exact sSup_Icc_eq_of_gt _ (1 / 4) (1 / 2) ε (by norm_num) (by norm_num) (by norm_num)
        (fun τ hτ ↦ (hf1 τ ⟨by linarith [hτ.1], hτ.2⟩).symm ▸ hε.2) fun τ _ hge ↦ by
          rw [forwardCirMetric_fwdCounterexampleP]; split_ifs with h1
          · exact absurd h1.2 (not_lt.mpr hge)
          · exact hε.1.le
          · exact (hc₂.trans hε.1).le
  have hobj : objForwardCirLen fwdCounterexampleP 1 0 = c₁⁻¹ * (c₁ / 2 + c₂ / 4) := by
    have hanti := subjForwardCirLen_antitone fwdCounterexampleP zero_le_one
    rw [objForwardCirLen_def, hM_eq, ← intervalIntegral.integral_add_adjacent_intervals
        (hanti.intervalIntegrable (a := 0) (b := c₂))
        (hanti.intervalIntegrable (a := c₂) (b := c₁)),
      intervalIntegral_const_of_eqOn_Ioo hc₂.le h_subj1,
      intervalIntegral_const_of_eqOn_Ioo hc₂₁.le h_subj2]; ring
  have happrox : approxObjForwardCirLen fwdCounterexampleP 1 0 = c₁⁻¹ * (c₁ / 2 + c₂ / 4) := by
    rw [approxObjForwardCirLen_def, hM_eq, sub_zero, one_div, intervalIntegral_step4
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) ≤ 1) le_rfl hf1 hf2
      (fun τ hτ ↦ hf3 τ hτ.1.le) (fun _ h ↦ False.elim (lt_irrefl _ (h.1.trans h.2)))]; ring
  have hnot_anti : ¬ AntitoneOn (forwardCirMetric fwdCounterexampleP 1 0) (Icc (0 : ℝ) 1) := by
    intro hanti; have hle := hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 2 : ℝ) ≤ 5 / 8)
    rw [forwardCirMetric_fwdCounterexampleP, forwardCirMetric_fwdCounterexampleP] at hle
    norm_num at hle; linarith [Real.log_neg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)]
  have hneq0 : maxForwardCir fwdCounterexampleP 1 0 ≠
      forwardCirMetric fwdCounterexampleP 1 0 0 := by
    rw [hM_eq, forwardCirMetric_fwdCounterexampleP]; norm_num; exact (hc₂.trans hc₂₁).ne'
  exact ⟨fun _ ↦ continuous_const, hcont,
    lowerSemicontinuousOn_forwardCirMetric zero_le_one hcont hfin,
    measurableOn_forwardCirMetric zero_le_one hcont, hM_pos, happrox.trans hobj.symm, hnot_anti,
    hneq0⟩

end ForwardErratum

end Papers.arxiv_2510_21889
