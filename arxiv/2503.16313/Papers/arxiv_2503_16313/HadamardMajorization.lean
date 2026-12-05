module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16313.WeightedMajorant

import Mathlib.Analysis.Complex.AbsMax

/-!
# Hadamard Majorant Series Estimates, Theorem D, Lemma 1, and Theorem 3 (`arXiv:2503.16313`)

Formalizes Section 4A Part 2 (`main.tex` lines 590, 620–692) of R. S. Khasyanov, *Area functional
and majorant series estimates in the class of bounded functions in the disk* (`arXiv:2503.16313v1`):
shared analytic/Bohr bridges, Theorem D, Bombieri's `id_0` evaluation
`R_{id_0}(a) = 1 / (1 + 2a)` on `(1/2, 1)` and its `a = 1` disproof, the repaired Lemma 1, and
the repaired Theorem 3. (The five Section 4A errata
disproofs are formalized downstream in `HadamardErrata`.)

## Main declarations

- **Shared bridges**: `shiftOp_neg_self_isAnalyticOnDisc_and_norm_le`,
  `exists_isAnalyticOrderOnDisc_extremal_moebius`, `bohrRadiusInit_eq_sSup_bohrBombieriInit`,
  `le_bohrRadiusInit_of_bohrBombieriInit_le`, `bohrRadiusInit_le_of_one_lt_bohrBombieriInit`,
  `weightRatioInf_shift`.
- **Theorem D & Bombieri's `id_0`**: `bohrBombieriInit_hadamardShiftOp_eq_of_le_weightRatioInf`,
  `hadamardShiftOp_invOneSub_zero_eq_id`, `bohrBombieriInit_id_zero`, `bohrRadiusInit_id_zero`,
  `bohrRadiusInit_id_zero_one`, `not_bohrRadiusInit_id_zero_at_one`.
- **Repaired Lemma 1 & Theorem 3**: `weightedCoeffSq_shift_le_of_isAnalyticOrderOnDisc`,
  `bohrBombieriInit_hadamardShiftOp_le_and_ge`.

## Source correspondence

`main.tex` (`arXiv:2503.16313v1`): line 590 (`R_{id_0}`),
Theorem D (`\label{thB}`, 620–623), Lemma 1 (`\label{cond}`, 656–671), Theorem 3
(`\label{mainth}`, 632–651, 674–692).

## Formalization Notes

- Line 590 claims $R_{id_0}(1) = 1/3$, whereas $R_{id_0}(1) = 1$
  (`not_bohrRadiusInit_id_zero_at_one`).
- Definition 4 omits normalization by $\|f\|_\infty$, falsifying literal Theorem D and Theorem 3
  at $a = 1$ (formalized in `HadamardErrata`: `not_bohrBombieriInitUnnorm_theorem_d`,
  `not_bohrBombieriInitUnnorm_main_theorem`).
- Lemma 1 omits the base factor $c_{m+1}$ (formalized in `HadamardErrata`:
  `not_weightedCoeffSq_lemma_one_missing_base`).
- Both Lemma 1 and Theorem 3 exempt $s = 2, c_{m+1} = 1$ from `\eqref{cond}`/`\eqref{cond0}`
  (formalized in `HadamardErrata`: `not_weightedCoeffSq_lemma_one_of_s_eq_two`,
  `not_bohrBombieriInit_main_theorem_of_s_eq_two`).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Shared Bridges and Analytic Helper Lemmas -/

section SharedBridges

/-- Shifting an `m`-vanishing unit-disc contraction `f` down by `m` yields a holomorphic
unit-disc contraction `g = shiftOp m (-m) f` with `taylorCoeffZero g k = taylorCoeffZero f (k + m)`.
-/
theorem shiftOp_neg_self_isAnalyticOnDisc_and_norm_le {m : ℕ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m 1 f) (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    DifferentiableOn ℂ (shiftOp m (-(m : ℤ)) f) (Metric.ball (0 : ℂ) 1) ∧
      (∀ k : ℕ, taylorCoeffZero (shiftOp m (-(m : ℤ)) f) k = taylorCoeffZero f (k + m)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖shiftOp m (-(m : ℤ)) f z‖ ≤ 1) := by
  have hml : 0 ≤ (m : ℤ) + -(m : ℤ) := by omega
  have hg_diff := differentiableOn_shiftOp hml one_pos hf
  refine ⟨hg_diff, fun k ↦ ?_, fun z₀ hz₀ ↦ ?_⟩
  · rw [taylorCoeffZero_shiftOp hml one_pos hf k,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ((m : ℤ) + -(m : ℤ)).toNat ≤ k) h]
    congr 1; omega
  · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simpa [shiftOp_of_nonneg] using hb z₀ hz₀
    · have htend : Tendsto (fun R : ℝ ↦ (R ^ m)⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
        simpa using (((continuous_pow m).tendsto (1 : ℝ)).inv₀ (by positivity)).mono_left
          nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz₀)] with R ⟨hR_lo, hR_hi⟩
      have hR_pos : 0 < R := (norm_nonneg z₀).trans_lt hR_lo
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ⟨hg_diff.mono (ball_subset_ball hR_hi.le), hg_diff.continuousOn.mono
          (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_hi))⟩ (fun w hw ↦ ?_)
        (closure_ball (0 : ℂ) hR_pos.ne' |>.symm ▸ mem_closedBall_zero_iff.mpr hR_lo.le)
      rw [frontier_ball (0 : ℂ) hR_pos.ne', mem_sphere_zero_iff_norm] at hw
      rw [shiftOp_neg_of_ne_zero m (by omega) f (norm_pos_iff.mp (hw ▸ hR_pos)), norm_mul,
        norm_zpow, hw, zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hR_pos.le m))
        (hb w (by rw [mem_ball_zero_iff, hw]; exact hR_hi))

/-- Extremal Möbius map `f_a(z) = z ^ m * ((z + a) / (1 + a * z))` in `IsAnalyticOrderOnDisc m 1`
with `discSupNorm f_a = 1`, `taylorCoeffZero f_a m = a`, and
`‖taylorCoeffZero f_a (n + m + 1)‖ = (1 - a ^ 2) * a ^ n`. -/
theorem exists_isAnalyticOrderOnDisc_extremal_moebius (m : ℕ) {a : ℝ}
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f ∧
      BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm f = 1 ∧
      taylorCoeffZero f m = (a : ℂ) ∧
      (∀ n : ℕ, ‖taylorCoeffZero f (n + m + 1)‖ = (1 - a ^ 2) * a ^ n) := by
  let g : ℂ → ℂ := fun z ↦ (z + (a : ℂ)) / (1 + (a : ℂ) * z)
  let f : ℂ → ℂ := fun z ↦ z ^ m * g z
  have hna : ‖-(a : ℂ)‖ < 1 := by simp [Real.norm_of_nonneg ha.1, ha.2]
  have hg_eq : g = discMoebius (-(a : ℂ)) := funext fun z ↦ (discMoebius_neg_ofReal a z).symm
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    hg_eq ▸ differentiableOn_discMoebius hna
  have hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (if m ≤ k then taylorCoeffZero g (k - m) else 0) * z ^ k) (f z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun k hk ↦ by
      simp [show ¬ m ≤ k from (Finset.mem_range.mp hk).not_ge], sub_zero]
    refine ((hasSum_taylorCoeffZero_mul_pow hg_diff hz).mul_left (z ^ m)).congr_fun fun n ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left m n) h, Nat.add_sub_cancel, pow_add]
    ring
  have hf_coeff := taylorCoeffZero_eq_of_hasSum_on_ball hf_sum
  have hf_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦ by
    have hg1 : ‖g z‖ ≤ 1 := hg_eq ▸ (mem_ball_zero_iff.mp (mapsTo_discMoebius_ball hna hz)).le
    simpa only [f, norm_mul, norm_pow, one_mul] using mul_le_mul (pow_le_one₀ (norm_nonneg z)
      (mem_ball_zero_iff.mp hz).le) hg1 (norm_nonneg _) zero_le_one
  have hbdd := bddAbove_norm_image_ball_of_forall_norm_le hf_le
  have hsup : discSupNorm f = 1 := by
    refine le_antisymm (discSupNorm_le hf_le) ?_
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ m * ((r + a) / (1 + a * r))) 1 :=
      (continuous_pow m).continuousAt.mul (((continuous_id.add continuous_const).continuousAt).div
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
        (by linarith [ha.1]))
    have htend : Tendsto (fun r : ℝ ↦ r ^ m * ((r + a) / (1 + a * r))) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have h1 : (1 : ℝ) ^ m * ((1 + a) / (1 + a * 1)) = 1 := by
        have h1a : 1 + a ≠ 0 := by linarith [ha.1]
        field_simp [h1a]; ring
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h1])
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hpos : 0 ≤ r ^ m * ((r + a) / (1 + a * r)) :=
      mul_nonneg (pow_nonneg hr0.le m) (div_nonneg (by linarith [ha.1]) (by nlinarith [ha.1]))
    have hfr : ‖f (r : ℂ)‖ = r ^ m * ((r + a) / (1 + a * r)) := by
      rw [show f (r : ℂ) = ((r ^ m * ((r + a) / (1 + a * r)) : ℝ) : ℂ) by
        dsimp only [f, g]; push_cast; ring, norm_real, Real.norm_of_nonneg hpos]
    exact hfr ▸ norm_le_discSupNorm hbdd
      (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)
  refine ⟨f, isAnalyticOrderOnDisc_iff.mpr ⟨(differentiableOn_id.pow m).mul hg_diff, fun k hk ↦ ?_⟩,
    hbdd, hsup, ?_, fun n ↦ ?_⟩
  · rw [hf_coeff k]; simp [hk.not_ge]
  · rw [hf_coeff m, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), Nat.sub_self]
    exact taylorCoeffZero_add_div_one_add_mul_zero a
  · rw [hf_coeff (n + m + 1), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ n + m + 1) h),
      show n + m + 1 - m = n + 1 by omega]
    simpa using norm_taylorCoeffZero_add_div_one_add_mul_of_one_le ha (by omega : 1 ≤ n + 1)

/-- Characterization of `bohrRadiusInit` in terms of `BddAbove` and `bohrBombieriInit ≤ 1`. -/
theorem bohrRadiusInit_eq_sSup_bohrBombieriInit (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ)
    (t s₂ a : ℝ) :
    bohrRadiusInit T₁ T₂ m t s₂ a =
      sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R,
        BddAbove { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
          BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
          ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) ∧
          q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) } ∧
        bohrBombieriInit T₁ T₂ m t r a ≤ 1 } := by
  rw [bohrRadiusInit_def]; congr 1; ext R
  refine and_congr_right fun _ ↦ forall₂_congr fun r _ ↦ ?_
  rw [bohrBombieriInit_def T₁ T₂ m t r a]
  refine ⟨fun h ↦ ?_, fun ⟨hbdd, hle⟩ f hf hfb hpos ha ↦
    (div_le_one hpos).mp ((le_csSup hbdd ⟨f, hf, hfb, hpos, ha, rfl⟩).trans hle)⟩
  have hmem : ∀ q ∈ { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
      BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
      ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) ∧
      q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) }, q ≤ 1 := by
    rintro _ ⟨f, hf, hfb, hpos, ha, rfl⟩; exact (div_le_one hpos).mpr (h f hf hfb hpos ha)
  exact ⟨⟨1, hmem⟩, Real.sSup_le hmem zero_le_one⟩

/-- Sufficient `bohrBombieriInit ≤ 1` criterion for lower bounds on `bohrRadiusInit`. -/
theorem le_bohrRadiusInit_of_bohrBombieriInit_le (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ)
    (t s₂ a R : ℝ) (hR : R ∈ Set.Ico (0 : ℝ) s₂)
    (hbound : ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f →
      BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) → 0 < discSupNorm (T₁ f) →
      ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) →
      ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) ≤ 1) :
    R ≤ bohrRadiusInit T₁ T₂ m t s₂ a := by
  rw [bohrRadiusInit_def]
  exact le_csSup ⟨s₂, fun _ h ↦ h.1.2.le⟩
    ⟨hR, fun r hr f hf hfb hpos ha ↦ (div_le_one hpos).mp (hbound r hr f hf hfb hpos ha)⟩

/-- Upper-bound criterion: if `1 < bohrBombieriInit T₁ T₂ m t r a` at `0 ≤ r`, then
`bohrRadiusInit T₁ T₂ m t s₂ a ≤ r`. -/
theorem bohrRadiusInit_le_of_one_lt_bohrBombieriInit (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ)
    (t s₂ a r : ℝ) (hr0 : 0 ≤ r) (hlt : 1 < bohrBombieriInit T₁ T₂ m t r a) :
    bohrRadiusInit T₁ T₂ m t s₂ a ≤ r := by
  rw [bohrBombieriInit_def] at hlt
  set S : Set ℝ := { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
    BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
    ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) ∧
    q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) }
  have hne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hlt; linarith
  obtain ⟨_, ⟨f, hf, hfb, hpos, ha, rfl⟩, hq1⟩ := exists_lt_of_lt_csSup hne hlt
  have hgt : discSupNorm (T₁ f) < ‖T₂ (majorantFun f) (r : ℂ)‖ := (one_lt_div hpos).mp hq1
  rw [bohrRadiusInit_def]
  refine Real.sSup_le (fun R hR ↦ ?_) hr0
  by_contra hltR; push Not at hltR
  linarith [hR.2 r ⟨hr0, hltR.le⟩ f hf hfb hpos ha]

/-- Index-shift invariance `weightRatioInf (fun k ↦ c (k + m)) j = weightRatioInf c (j + m)`. -/
theorem weightRatioInf_shift (c : ℕ → ℝ) (m j : ℕ) :
    weightRatioInf (fun k ↦ c (k + m)) j = weightRatioInf c (j + m) := by
  rw [weightRatioInf_def, weightRatioInf_def]; congr 1; ext y
  refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨k + m, Set.mem_Ici.mpr (by have := Set.mem_Ici.mp hk; omega),
      by simpa only [show k + 1 + m = k + m + 1 by omega] using h⟩,
    fun ⟨n, hn, h⟩ ↦ ⟨n - m, Set.mem_Ici.mpr (by have := Set.mem_Ici.mp hn; omega), by
      dsimp only; have := Set.mem_Ici.mp hn
      rw [show n - m + m = n by omega, show n - m + 1 + m = n + 1 by omega]; exact h⟩⟩

private lemma taylorCoeffZero_pow (m n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ m) n = if n = m then 1 else 0 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ z ^ m)
    (a := fun k ↦ if k = m then (1 : ℂ) else 0) (fun z _ ↦ by
      simpa only [one_mul] using (hasSum_ite_eq m (z ^ m)).congr_fun fun k ↦ by
        by_cases h : k = m <;> simp [h]) n

private lemma parseval_tail_zero_of_norm_eq_one {m : ℕ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m 1 f) (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hfm : ‖taylorCoeffZero f m‖ = 1) (k : ℕ) :
    taylorCoeffZero f (k + m + 1) = 0 := by
  obtain ⟨hg_diff, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
  have hg0 : ‖shiftOp m (-(m : ℤ)) f 0‖ = 1 := by
    rw [← taylorCoeffZero_zero (shiftOp m (-(m : ℤ)) f), hg_coeff 0, Nat.zero_add, hfm]
  have hpar := tsum_norm_taylorCoeffZero_sq_le_of_norm_le hg_diff hg_le
  have hsum := summable_norm_taylorCoeffZero_sq_of_norm_le hg_diff hg_le
  rw [hsum.tsum_eq_zero_add, taylorCoeffZero_zero, hg0, one_pow] at hpar
  have hle := ((summable_nat_add_iff 1).mpr hsum).le_tsum k fun _ _ ↦ sq_nonneg _
  rw [show k + m + 1 = k + 1 + m by omega, ← hg_coeff (k + 1)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma tsum_mul_le_sqrt_mul_sqrt_of_nonneg {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hv0 : ∀ n, 0 ≤ v n) (hu : Summable (fun n ↦ u n ^ 2))
    (hv : Summable (fun n ↦ v n ^ 2)) :
    Summable (fun n ↦ u n * v n) ∧
      ∑' n, u n * v n ≤ Real.sqrt ((∑' n, u n ^ 2) * (∑' n, v n ^ 2)) := by
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, u n * v n ≤
      Real.sqrt ((∑' n, u n ^ 2) * (∑' n, v n ^ 2)) := fun N ↦
    Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v).trans
      (mul_le_mul (hu.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
        (hv.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hsum := summable_of_sum_range_le (fun n ↦ mul_nonneg (hu0 n) (hv0 n)) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma hasSum_hadamard_tail_real {m : ℕ} {t : ℝ} (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ}
    (hh : IsAnalyticOrderOnDisc m t h) (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hh_c : ∀ n, m + 1 ≤ n → taylorCoeffZero h n = (c n : ℂ)) {u : ℝ} (hu0 : 0 ≤ u)
    (hut : u < t) :
    HasSum (fun k : ℕ ↦ c (k + m + 1) * u ^ (k + m + 1))
      ((h (u : ℂ)).re - c m * u ^ m) := by
  have hmem : (u : ℂ) ∈ Metric.ball (0 : ℂ) t := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hu0]; exact hut
  have hsum := hasSum_taylorCoeffZero_mul_pow_ball ht hh.differentiableOn hmem
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun k hk ↦ by
    rw [hh.taylorCoeffZero_eq_zero (Finset.mem_range.mp hk), zero_mul], sub_zero] at hsum
  have hre : HasSum (fun n : ℕ ↦ c (n + m) * u ^ (n + m)) (h (u : ℂ)).re :=
    (Complex.reCLM.hasSum hsum).congr_fun fun n ↦ by
      have hc : taylorCoeffZero h (n + m) = (c (n + m) : ℂ) :=
        n.casesOn (by simpa using hh_cm) fun k ↦ hh_c (k + 1 + m) (by omega)
      simp only [Complex.reCLM_apply, hc, ← ofReal_pow, ← ofReal_mul, ofReal_re]
  simpa only [Finset.sum_range_one, Nat.zero_add, add_assoc, add_comm 1 m] using
    (hasSum_nat_add_iff' (f := fun n : ℕ ↦ c (n + m) * u ^ (n + m)) 1).mpr hre

private lemma summable_hadamardShiftOp_real {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {s : ℝ}
    (hs : 0 < s) {h f : ℂ → ℂ} {c : ℕ → ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s)) (hc_nn : ∀ n, m ≤ n → 0 ≤ c n)
    (hh_c : ∀ n, m ≤ n → taylorCoeffZero h n = (c n : ℂ)) (hf : IsAnalyticOrderOnDisc m 1 f)
    {r : ℝ} (hr0 : 0 ≤ r) (hrs : r < s) :
    Summable (fun n : ℕ ↦ c (n + m) * ‖taylorCoeffZero f (n + m)‖ *
      r ^ ((n + m : ℤ) + l).toNat) := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) (s * 1) := by
    rw [mul_one, mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hrs
  refine (hasSum_hadamardShiftOp hml hs one_pos hh (hf.majorantFun one_pos)
    hmem).summable.norm.congr fun n ↦ ?_
  rw [hh_c (n + m) (Nat.le_add_left m n),
    taylorCoeffZero_majorantFun one_pos hf.differentiableOn (n + m),
    ← ofReal_pow, ← ofReal_mul, ← ofReal_mul, norm_real, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (hc_nn _ (Nat.le_add_left m n)) (norm_nonneg _)) (pow_nonneg hr0 _))]

private lemma hasSum_weightedCoeffSq_moebius_of_sq {m : ℕ} {t : ℝ} (ht : 0 < t) {h : ℂ → ℂ}
    {c : ℕ → ℝ} (hh : IsAnalyticOrderOnDisc m t h) (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hh_c : ∀ n, m + 1 ≤ n → taylorCoeffZero h n = (c n : ℂ)) {a x : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hx0 : 0 < x) (hax : (a * x) ^ 2 < t) :
    HasSum (fun k : ℕ ↦ c (k + m + 1) *
        ‖taylorCoeffZero (fun w : ℂ ↦ (w + (a : ℂ)) / (1 + (a : ℂ) * w)) (k + 1)‖ ^ 2 *
        x ^ (2 * (k + 1)))
      ((1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) * x ^ (-(2 * (m : ℤ))) *
        ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c m * (a * x) ^ (2 * m))) := by
  have htail := hasSum_hadamard_tail_real ht hh hh_cm hh_c (sq_nonneg (a * x)) hax
  rw [← pow_mul (a * x) 2 m] at htail
  refine (htail.mul_left ((1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
      x ^ (-(2 * (m : ℤ))))).congr_fun fun k ↦ ?_
  rw [norm_taylorCoeffZero_add_div_one_add_mul_of_one_le ⟨ha0.le, ha1⟩ (by omega : 1 ≤ k + 1),
    Nat.add_sub_cancel, ← pow_mul (a * x) 2 (k + m + 1), mul_pow a x,
    show (-(2 * (m : ℤ))) = -(((2 * m : ℕ) : ℤ)) by omega, zpow_neg, zpow_natCast,
    zpow_neg, zpow_natCast, show 2 * (k + m + 1) = 2 * m + 2 * (k + 1) by omega,
    pow_add a, pow_add x]
  have hpow : a ^ (2 * m) ≠ 0 ∧ x ^ (2 * m) ≠ 0 := ⟨pow_ne_zero _ ha0.ne', pow_ne_zero _ hx0.ne'⟩
  rw [mul_pow, ← pow_mul a k 2, mul_comm k 2, show 2 * (k + 1) = 2 * k + 2 by omega,
    pow_add a (2 * k) 2, pow_add x (2 * k) 2]
  field_simp [ha0.ne', hpow.1, hpow.2]

private lemma weightedCoeffSq_shift_core {m : ℕ} {t : ℝ} (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ}
    (hh : IsAnalyticOrderOnDisc m t h) (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hc : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ))
    {x a M : ℝ} (hx0 : 0 < x) (ha0 : 0 < a) (ha1 : a < 1) (hax : (a * x) ^ 2 < t)
    (hcase : (x ^ 2 ≤ weightRatioInf c (m + 1) ∧ M = 1) ∨
      (∃ s : ℕ, 2 ≤ s ∧ M = (c (m + s) / c (m + 1)) * x ^ (2 * (s - 1)) ∧
        x ^ 2 ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m)) ∧
        ∀ n, 1 ≤ n → n < s → c (m + 1) * x ^ 2 ≤ c (n + m) * x ^ (2 * n) ∧
          c (n + m) * x ^ (2 * n) ≤ c (m + s) * x ^ (2 * s)))
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m 1 f)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hf_m : ‖taylorCoeffZero f m‖ = a) :
    Summable (fun k : ℕ ↦ c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
      x ^ (2 * (k + m + 1))) ∧
    (∑' k : ℕ, c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 * x ^ (2 * (k + m + 1))) ≤
      M * (1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
        ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c m * (a * x) ^ (2 * m)) := by
  obtain ⟨hg_diff, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
  let g := shiftOp m (-(m : ℤ)) f
  have hg0_norm : ‖g 0‖ = a := by
    rw [← taylorCoeffZero_zero g]; dsimp only [g]; rw [hg_coeff 0, Nat.zero_add, hf_m]
  obtain ⟨u, hu, hsub⟩ := exists_norm_eq_one_isSubordinate_add_div_one_add_mul hg_diff hg_le
    (by rwa [hg0_norm])
  rw [hg0_norm] at hsub
  let g_a : ℂ → ℂ := fun w ↦ (w + (a : ℂ)) / (1 + (a : ℂ) * w)
  have hga_eq : g_a = discMoebius (-(a : ℂ)) := funext fun w ↦ (discMoebius_neg_ofReal a w).symm
  have hga_diff : DifferentiableOn ℂ g_a (Metric.ball (0 : ℂ) 1) :=
    hga_eq ▸ differentiableOn_discMoebius (by simp [Real.norm_of_nonneg ha0.le, ha1])
  have hga_sum := hasSum_weightedCoeffSq_moebius_of_sq ht hh hh_cm (fun n hn ↦ (hc n hn).2)
    ha0 ha1 hx0 hax
  let c_sh : ℕ → ℝ := fun k ↦ c (k + m)
  have hc_sh : ∀ k, 1 ≤ k → 0 < c_sh k := fun k hk ↦ (hc (k + m) (by omega)).1
  have hsum_ga : Summable (fun k : ℕ ↦ c_sh (k + 1) * ‖taylorCoeffZero g_a (k + 1)‖ ^ 2 *
      x ^ (2 * (k + 1))) :=
    hga_sum.summable.congr fun k ↦ by dsimp only [c_sh]; rw [show k + 1 + m = k + m + 1 by omega]
  have hsub_pair : Summable (fun k : ℕ ↦ c_sh (k + 1) *
        ‖taylorCoeffZero (fun w ↦ u * g w) (k + 1)‖ ^ 2 * x ^ (2 * (k + 1))) ∧
      weightedCoeffSq c_sh x (fun w ↦ u * g w) ≤ M * weightedCoeffSq c_sh x g_a := by
    rcases hcase with ⟨hx_hi, rfl⟩ | ⟨s, hs, rfl, hx_mem, hcond⟩
    · have hhi_sh : x ^ 2 ≤ weightRatioInf c_sh 1 := by
        rw [weightRatioInf_shift, add_comm 1 m]; exact hx_hi
      exact ⟨summable_weightedCoeffSq_of_isSubordinate hsub hga_diff hc_sh hx0.le hhi_sh hsum_ga,
        by simpa only [one_mul] using
          weightedCoeffSq_le_of_isSubordinate hsub hga_diff hc_sh hx0.le hhi_sh hsum_ga⟩
    · have hx_sh : x ^ 2 ∈ Set.Icc (weightRatioInf c_sh (s - 1)) (weightRatioInf c_sh s) := by
        rw [weightRatioInf_shift, weightRatioInf_shift, show s - 1 + m = s + m - 1 by omega]
        exact hx_mem
      have hle_ug := weightedCoeffSq_le_div_mul_of_isSubordinate hsub hga_diff hs hx0.le hc_sh
        (fun n hn hns ↦ by dsimp only [c_sh]; rw [add_comm 1 m, add_comm s m]; exact hcond n hn hns)
        hx_sh hsum_ga
      rw [show c_sh s / c_sh 1 = c (m + s) / c (m + 1) by
        dsimp only [c_sh]; rw [add_comm s m, add_comm 1 m],
        show 2 * s - 2 = 2 * (s - 1) by omega] at hle_ug
      exact ⟨summable_weightedCoeffSq_of_isSubordinate_of_mem_Icc hsub hga_diff hs hc_sh hx0.le
        hx_sh hsum_ga, hle_ug⟩
  have hsumA_sh : Summable (fun k : ℕ ↦ c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
      x ^ (2 * (k + 1))) := hsub_pair.1.congr fun k ↦ by
    dsimp only [c_sh]
    rw [norm_taylorCoeffZero_const_mul_of_norm_eq_one hu, hg_coeff (k + 1),
      show k + 1 + m = k + m + 1 by omega]
  refine ⟨(hsumA_sh.mul_right (x ^ (2 * m))).congr fun k ↦ by
    rw [mul_assoc, ← pow_add, show 2 * (k + 1) + 2 * m = 2 * (k + m + 1) by omega], ?_⟩
  have htsumA_eq : (∑' k : ℕ, c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
      x ^ (2 * (k + m + 1))) = x ^ (2 * m) * weightedCoeffSq c_sh x (fun w ↦ u * g w) := by
    rw [weightedCoeffSq_def, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    dsimp only [c_sh]
    rw [norm_taylorCoeffZero_const_mul_of_norm_eq_one hu, hg_coeff (k + 1),
      show k + 1 + m = k + m + 1 by omega, show 2 * (k + m + 1) = 2 * m + 2 * (k + 1) by omega,
      pow_add]; ring
  have hga_tsum : weightedCoeffSq c_sh x g_a = (1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
      x ^ (-(2 * (m : ℤ))) * ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c m * (a * x) ^ (2 * m)) := by
    rw [weightedCoeffSq_def]
    exact (hga_sum.congr_fun fun k ↦ by
      dsimp only [c_sh]; rw [show k + 1 + m = k + m + 1 by omega]).tsum_eq
  rw [htsumA_eq]
  refine (mul_le_mul_of_nonneg_left (hsub_pair.2.trans_eq (by rw [hga_tsum]))
    (pow_nonneg hx0.le _)).trans_eq ?_
  have ha2m : a ^ (2 * m) ≠ 0 := pow_ne_zero _ ha0.ne'
  have hx2m : x ^ (2 * m) ≠ 0 := pow_ne_zero _ hx0.ne'
  simp only [show -(2 * (m : ℤ)) = -((2 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  field_simp [ha2m, hx2m]

private lemma cauchy_schwarz_tail_bound {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {t : ℝ}
    (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ} (hh : IsAnalyticOrderOnDisc m t h)
    (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hh_c : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) {r a M : ℝ}
    (hr0 : 0 < r) (hra : r < a) (ha1 : a < 1) (hrt : r < t) (hM : 0 ≤ M) {f : ℂ → ℂ}
    (hsumA : Summable (fun k : ℕ ↦ c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
      (Real.sqrt (r / a)) ^ (2 * (k + m + 1))))
    (hleA : (∑' k : ℕ, c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
        (Real.sqrt (r / a)) ^ (2 * (k + m + 1))) ≤
      M * (1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
        ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)) :
    (∑' k : ℕ, c (k + 1 + m) * ‖taylorCoeffZero f (k + 1 + m)‖ *
        r ^ ((k + 1 + m : ℤ) + l).toNat) ≤
      Real.sqrt M * ((1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
        ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)) := by
  have ha0 : 0 < a := hr0.trans hra
  let ρ : ℝ := Real.sqrt (r / a)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hr0 ha0)
  have hρ_sq : ρ ^ 2 = r / a := Real.sq_sqrt (div_nonneg hr0.le ha0.le)
  have htail := hasSum_hadamard_tail_real ht hh hh_cm (fun n hn ↦ (hh_c n hn).2)
    (mul_pos ha0 hr0).le ((mul_le_of_le_one_left hr0.le ha1.le).trans_lt hrt)
  let A : ℕ → ℝ := fun k ↦ Real.sqrt (c (k + m + 1)) * ‖taylorCoeffZero f (k + m + 1)‖ *
    ρ ^ (k + m + 1)
  let B : ℕ → ℝ := fun k ↦ Real.sqrt (c (k + m + 1)) * (r / ρ) ^ (k + m + 1)
  have hA_sq : (fun k : ℕ ↦ A k ^ 2) = fun k ↦
      c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 * ρ ^ (2 * (k + m + 1)) := funext fun k ↦
    by dsimp only [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (hh_c (k + m + 1) (by omega)).1.le,
      ← pow_mul ρ (k + m + 1) 2, mul_comm (k + m + 1) 2]
  have hB_sq_eq : (fun k : ℕ ↦ B k ^ 2) = fun k ↦ c (k + m + 1) * (a * r) ^ (k + m + 1) :=
    funext fun k ↦ by
      dsimp only [B]
      rw [mul_pow, Real.sq_sqrt (hh_c (k + m + 1) (by omega)).1.le,
        show ((r / ρ) ^ (k + m + 1)) ^ 2 = ((r / ρ) ^ 2) ^ (k + m + 1) by
          rw [← pow_mul, mul_comm, pow_mul],
        show (r / ρ) ^ 2 = a * r by rw [div_pow, hρ_sq]; field_simp [ha0.ne', hr0.ne']]
  have hB_tsum : ∑' k : ℕ, B k ^ 2 = (h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m := by
    rw [hB_sq_eq]; exact htail.tsum_eq
  have hH_nn : 0 ≤ (h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m :=
    hB_tsum ▸ tsum_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨_, hCS⟩ := tsum_mul_le_sqrt_mul_sqrt_of_nonneg (fun k ↦ by dsimp [A]; positivity)
    (fun k ↦ by dsimp [B]; positivity) (hA_sq ▸ hsumA) (hB_sq_eq ▸ htail.summable)
  have htail_eq : (∑' k : ℕ, c (k + 1 + m) * ‖taylorCoeffZero f (k + 1 + m)‖ *
      r ^ ((k + 1 + m : ℤ) + l).toNat) = r ^ l * ∑' k, A k * B k := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have hpow_r : r ^ ((k + 1 + m : ℤ) + l).toNat = r ^ l * r ^ (k + m + 1) := by
      rw [← zpow_natCast r, Int.toNat_of_nonneg (by omega),
        show ((k + 1 + m : ℤ) + l) = l + ((k + m + 1 : ℕ) : ℤ) by omega,
        zpow_add₀ hr0.ne', zpow_natCast]
    have hsqrt_c := Real.mul_self_sqrt (hh_c (k + m + 1) (by omega)).1.le
    have hρ_r : ρ ^ (k + m + 1) * (r / ρ) ^ (k + m + 1) = r ^ (k + m + 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hρ_pos.ne']
    rw [hpow_r, show k + 1 + m = k + m + 1 by omega]; dsimp only [A, B]
    calc c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ * (r ^ l * r ^ (k + m + 1))
        = r ^ l * ((Real.sqrt (c (k + m + 1)) * Real.sqrt (c (k + m + 1))) *
            ‖taylorCoeffZero f (k + m + 1)‖ * (ρ ^ (k + m + 1) * (r / ρ) ^ (k + m + 1))) := by
            rw [hsqrt_c, hρ_r]; ring
      _ = r ^ l * (A k * B k) := by dsimp only [A, B]; ring
  have h1a : 0 ≤ 1 / a - a := sub_nonneg.mpr (by rw [le_div_iff₀ ha0]; nlinarith)
  have hprod_le : (∑' k, A k ^ 2) * (∑' k, B k ^ 2) ≤
      (Real.sqrt M * (1 / a - a) * a ^ (-(m : ℤ)) *
        ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)) ^ 2 := by
    rw [hA_sq, hB_tsum]
    refine (mul_le_mul_of_nonneg_right hleA hH_nn).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM,
      show (a ^ (-(m : ℤ))) ^ 2 = a ^ (-(2 * (m : ℤ))) by
        rw [sq, ← zpow_add₀ ha0.ne']; congr 1; omega]
    ring
  rw [htail_eq]
  exact (mul_le_mul_of_nonneg_left (hCS.trans (Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩))
    (zpow_nonneg hr0.le _)).trans_eq (by ring)

private lemma tail_moebius_eq_hadamard {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {s : ℝ}
    (hs : 0 < s) {h : ℂ → ℂ} {c : ℕ → ℝ} (hh : IsAnalyticOrderOnDisc m s h)
    (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hh_c : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) {r a : ℝ}
    (hr0 : 0 ≤ r) (hra : r < a) (ha1 : a ≤ 1) (hrs : r < s) :
    (∑' k : ℕ, c (k + m + 1) * ((1 - a ^ 2) * a ^ k) * r ^ ((k + m + 1 : ℤ) + l).toNat) =
      (1 / a - a) * a ^ (-(m : ℤ)) * r ^ l * ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m) := by
  have ha_pos : 0 < a := hr0.trans_lt hra
  have htail := hasSum_hadamard_tail_real hs hh hh_cm (fun n hn ↦ (hh_c n hn).2)
    (mul_nonneg ha_pos.le hr0) ((mul_le_of_le_one_left hr0 ha1).trans_lt hrs)
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hzero : ∀ k : ℕ, (0 : ℝ) ^ ((k + m + 1 : ℤ) + l).toNat = 0 := fun k ↦
      zero_pow (by omega)
    have hval0 : (h 0).re - c m * 0 ^ m = 0 := by
      simpa only [mul_zero, ofReal_zero] using htail.unique (by
        rw [show (fun k : ℕ ↦ c (k + m + 1) * (a * 0) ^ (k + m + 1)) = fun _ ↦ 0 from
          funext fun k ↦ by simp [zero_pow (by omega : k + m + 1 ≠ 0)]]; exact hasSum_zero)
    simp [hzero, hval0]
  · refine (tsum_congr fun k ↦ ?_).trans
        (htail.mul_left ((1 / a - a) * a ^ (-(m : ℤ)) * r ^ l)).tsum_eq
    have hpow_r : r ^ ((k + m + 1 : ℤ) + l).toNat = r ^ (k + m + 1) * r ^ l := by
      rw [← zpow_natCast r, Int.toNat_of_nonneg (by omega),
        show (k + m + 1 : ℤ) + l = ((k + m + 1 : ℕ) : ℤ) + l by omega,
        zpow_add₀ hr_pos.ne', zpow_natCast]
    have hpow_a : (1 / a - a) * a ^ (-(m : ℤ)) * a ^ (k + m + 1) = (1 - a ^ 2) * a ^ k := by
      rw [← zpow_natCast a, mul_assoc (1 / a - a), ← zpow_add₀ ha_pos.ne',
        show -(m : ℤ) + (k + m + 1 : ℕ) = (k + 1 : ℕ) by omega, zpow_natCast, pow_succ']
      field_simp [ha_pos.ne']
    rw [hpow_r, mul_pow]
    linear_combination -c (k + m + 1) * r ^ (k + m + 1) * r ^ l * hpow_a

private lemma hadamardShiftOp_majorantFun_le_of_case {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l)
    {t : ℝ} (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ} (hh : IsAnalyticOrderOnDisc m t h)
    (hc_cm : 0 ≤ c m) (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hc : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ))
    {r a M : ℝ} (hr0 : 0 ≤ r) (hra : r < a) (ha1 : a ≤ 1) (hrt : r < t) (hM : 0 ≤ M)
    (hcase : (r / a ≤ weightRatioInf c (m + 1) ∧ M = 1) ∨
      (∃ s : ℕ, 2 ≤ s ∧ M = (c (m + s) / c (m + 1)) * (r / a) ^ (s - 1) ∧
        r / a ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m)) ∧
        ∀ n, 1 ≤ n → n < s → c (m + 1) * (r / a) ≤ c (n + m) * (r / a) ^ n ∧
          c (n + m) * (r / a) ^ n ≤ c (m + s) * (r / a) ^ s))
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m 1 f)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hf_m : ‖taylorCoeffZero f m‖ = a) :
    ‖hadamardShiftOp h m l (majorantFun f) (r : ℂ)‖ ≤
      r ^ ((m : ℤ) + l).toNat * c m * a +
        Real.sqrt M * ((1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
          ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)) := by
  have hc_nn : ∀ n, m ≤ n → 0 ≤ c n := fun n hn ↦
    (eq_or_lt_of_le hn).elim (fun e ↦ e ▸ hc_cm) fun hlt ↦ (hc n hlt).1.le
  have hh_c : ∀ n, m ≤ n → taylorCoeffZero h n = (c n : ℂ) := fun n hn ↦
    (eq_or_lt_of_le hn).elim (fun e ↦ e ▸ hh_cm) fun hlt ↦ (hc n hlt).2
  have ha_pos : 0 < a := hr0.trans_lt hra
  rw [norm_hadamardShiftOp_majorantFun_ofReal_eq hml ht one_pos hh.differentiableOn hc_nn hh_c
    hf hr0 (by simpa using hrt),
    (summable_hadamardShiftOp_real hml ht hh.differentiableOn hc_nn hh_c hf hr0 hrt
      ).tsum_eq_zero_add, Nat.zero_add, Nat.cast_zero, zero_add, hf_m,
    show c m * a * r ^ ((m : ℤ) + l).toNat = r ^ ((m : ℤ) + l).toNat * c m * a by ring]
  gcongr
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · simp [show ∀ k : ℕ, k + 1 + m = k + m + 1 by intro; omega,
      parseval_tail_zero_of_norm_eq_one hf hb hf_m]
  · rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have hzero : ∀ k : ℕ, (0 : ℝ) ^ ((k + 1 + m : ℤ) + l).toNat = 0 := fun k ↦
        zero_pow (by omega)
      have htail := hasSum_hadamard_tail_real ht hh hh_cm (fun n hn ↦ (hc n hn).2) le_rfl
        (by simpa using ht)
      have hval0 : (h 0).re - c m * 0 ^ m = 0 := by
        simpa only [mul_zero, ofReal_zero] using htail.unique (by
          rw [show (fun k : ℕ ↦ c (k + m + 1) * (0 : ℝ) ^ (k + m + 1)) = fun _ ↦ 0 from
            funext fun k ↦ by simp [zero_pow (by omega : k + m + 1 ≠ 0)]]; exact hasSum_zero)
      simp [hzero, hval0]
    · let ρ : ℝ := Real.sqrt (r / a)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hr_pos ha_pos)
      have hρ_sq : ρ ^ 2 = r / a := Real.sq_sqrt (div_nonneg hr_pos.le ha_pos.le)
      have haρ : (a * ρ) ^ 2 = a * r := by rw [mul_pow, hρ_sq]; field_simp [ha_pos.ne']
      have hcase' : (ρ ^ 2 ≤ weightRatioInf c (m + 1) ∧ M = 1) ∨
          (∃ s : ℕ, 2 ≤ s ∧ M = (c (m + s) / c (m + 1)) * ρ ^ (2 * (s - 1)) ∧
            ρ ^ 2 ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m)) ∧
            ∀ n, 1 ≤ n → n < s → c (m + 1) * ρ ^ 2 ≤ c (n + m) * ρ ^ (2 * n) ∧
              c (n + m) * ρ ^ (2 * n) ≤ c (m + s) * ρ ^ (2 * s)) := by
        rcases hcase with hD | ⟨s, hs, rfl, hmem, hcond⟩
        · exact Or.inl (by rwa [hρ_sq])
        · refine Or.inr ⟨s, hs, by rw [pow_mul ρ 2 (s - 1), hρ_sq], by rwa [hρ_sq],
            fun n hn hns ↦ by rw [hρ_sq, pow_mul, hρ_sq, pow_mul, hρ_sq]; exact hcond n hn hns⟩
      obtain ⟨hsumA, hleA⟩ := weightedCoeffSq_shift_core ht hh hh_cm hc hρ_pos ha_pos ha_lt
        (haρ ▸ (mul_le_of_le_one_left hr_pos.le ha1).trans_lt hrt) hcase' hf hb hf_m
      rw [haρ, pow_mul (a * ρ) 2 m, haρ] at hleA
      exact cauchy_schwarz_tail_bound hml ht hh hh_cm hc hr_pos hra ha_lt hrt hM hsumA hleA

private lemma exists_extremal_hadamardShiftOp {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {t : ℝ}
    (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ} (hh : IsAnalyticOrderOnDisc m t h)
    (hc_cm : 0 ≤ c m) (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hc : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) {r a : ℝ}
    (hr0 : 0 ≤ r) (hra : r < a) (ha1 : a ≤ 1) (hrt : r < t) :
    ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f ∧
      BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (id f) = 1 ∧
      ‖taylorCoeffZero f m‖ = a ∧
      ‖hadamardShiftOp h m l (majorantFun f) (r : ℂ)‖ =
        r ^ ((m : ℤ) + l).toNat * c m * a +
          (1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
            ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m) := by
  have hc_nn : ∀ n, m ≤ n → 0 ≤ c n := fun n hn ↦
    (eq_or_lt_of_le hn).elim (fun e ↦ e ▸ hc_cm) fun hlt ↦ (hc n hlt).1.le
  have hh_c : ∀ n, m ≤ n → taylorCoeffZero h n = (c n : ℂ) := fun n hn ↦
    (eq_or_lt_of_le hn).elim (fun e ↦ e ▸ hh_cm) fun hlt ↦ (hc n hlt).2
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have hf_pow : IsAnalyticOrderOnDisc m 1 (fun z : ℂ ↦ z ^ m) :=
      isAnalyticOrderOnDisc_iff.mpr ⟨differentiableOn_id.pow m, fun k hk ↦ by
        rw [taylorCoeffZero_pow]; simp [hk.ne]⟩
    have hfm : ‖taylorCoeffZero (fun z : ℂ ↦ z ^ m) m‖ = 1 := by rw [taylorCoeffZero_pow]; simp
    refine ⟨fun z : ℂ ↦ z ^ m, hf_pow, bddAbove_norm_image_ball_pow m,
      discSupNorm_pow_eq_one m, hfm, ?_⟩
    rw [norm_hadamardShiftOp_majorantFun_ofReal_eq hml ht one_pos hh.differentiableOn hc_nn hh_c
      hf_pow hr0 (by simpa using hrt),
      (summable_hadamardShiftOp_real hml ht hh.differentiableOn hc_nn hh_c hf_pow hr0 hrt
        ).tsum_eq_zero_add]
    have hzero : ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ z ^ m) (k + 1 + m) = 0 := fun k ↦ by
      rw [taylorCoeffZero_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp [hfm, hzero]; ring
  · obtain ⟨f, hf, hbdd, hsup, hfm, hfn⟩ := exists_isAnalyticOrderOnDisc_extremal_moebius m
      ⟨(hr0.trans_lt hra).le, ha_lt⟩
    have hfm_norm : ‖taylorCoeffZero f m‖ = a := by
      rw [hfm, norm_real, Real.norm_of_nonneg (hr0.trans_lt hra).le]
    refine ⟨f, hf, hbdd, hsup, hfm_norm, ?_⟩
    rw [norm_hadamardShiftOp_majorantFun_ofReal_eq hml ht one_pos hh.differentiableOn hc_nn hh_c
      hf hr0 (by simpa using hrt),
      (summable_hadamardShiftOp_real hml ht hh.differentiableOn hc_nn hh_c hf hr0 hrt
        ).tsum_eq_zero_add, Nat.zero_add, Nat.cast_zero, zero_add, hfm_norm,
      ← tail_moebius_eq_hadamard hml ht hh hh_cm hc hr0 hra ha1 hrt]
    congr 1
    · ring
    · exact tsum_congr fun k ↦ by
        rw [show k + 1 + m = k + m + 1 by omega, hfn k,
          show ((k + 1 : ℕ) : ℤ) + (m : ℤ) + l = (k : ℤ) + m + 1 + l by omega]

end SharedBridges

/-! ### 2. Theorem D and Bombieri's `id_0` Evaluation -/

section TheoremDAndBombieri

/-- **Theorem D (`\label{thB}`, `main.tex:620-623`)**: Exact value of `bohrBombieriInit id
(hadamardShiftOp h m l) m 1 r a` when `r / a ≤ weightRatioInf c (m + 1)` and `0 ≤ r < a ≤ 1`,
`r < s`. -/
theorem bohrBombieriInit_hadamardShiftOp_eq_of_le_weightRatioInf {m : ℕ} {l : ℤ}
    (hml : 0 ≤ (m : ℤ) + l) {s : ℝ} (hs : 0 < s) {h : ℂ → ℂ} {c : ℕ → ℝ}
    (hh : IsAnalyticOrderOnDisc m s h)
    (hc : ∀ n, m ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) {r a : ℝ}
    (hr0 : 0 ≤ r) (hra : r < a) (ha1 : a ≤ 1) (hrs : r < s)
    (hhi : r / a ≤ weightRatioInf c (m + 1)) :
    bohrBombieriInit id (hadamardShiftOp h m l) m 1 r a =
      r ^ ((m : ℤ) + l).toNat * c m * a +
        (1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
          ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m) := by
  rw [bohrBombieriInit_eq_sSup_unit (fun _ _ _ _ ↦ rfl)
    (fun c' _ g z ↦ hadamardShiftOp_const_mul h m l (c' : ℂ) g z)]
  have hub : ∀ q ∈ { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f ∧
      BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (id f) = 1 ∧
      ‖taylorCoeffZero f m‖ = a ∧ q = ‖hadamardShiftOp h m l (majorantFun f) (r : ℂ)‖ },
      q ≤ r ^ ((m : ℤ) + l).toNat * c m * a + (1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
        ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m) := by
    rintro _ ⟨f, hf, hbdd, hsup, hfm, rfl⟩
    simpa only [Real.sqrt_one, one_mul] using hadamardShiftOp_majorantFun_le_of_case hml hs hh
      (hc m le_rfl).1.le (hc m le_rfl).2 (fun n hn ↦ hc n (by omega)) hr0 hra ha1 hrs zero_le_one
      (Or.inl ⟨hhi, rfl⟩) hf (fun z hz ↦ (norm_le_discSupNorm hbdd hz).trans hsup.le) hfm
  obtain ⟨f, hf, hbdd, hsup, hfm, hval⟩ := exists_extremal_hadamardShiftOp hml hs hh
    (hc m le_rfl).1.le (hc m le_rfl).2 (fun n hn ↦ hc n (by omega)) hr0 hra ha1 hrs
  exact le_antisymm (csSup_le ⟨_, ⟨f, hf, hbdd, hsup, hfm, hval.symm⟩⟩ hub)
    (le_csSup ⟨_, hub⟩ ⟨f, hf, hbdd, hsup, hfm, hval.symm⟩)

private lemma differentiableOn_invOneSub :
    DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w)⁻¹) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const 1).sub differentiableOn_id).inv fun _ hw heq ↦ by
    rw [mem_ball_zero_iff] at hw
    linarith [congrArg norm (sub_eq_zero.mp heq), norm_one (α := ℂ)]

private lemma taylorCoeffZero_invOneSub (n : ℕ) :
    taylorCoeffZero (fun w : ℂ ↦ (1 - w)⁻¹) n = 1 :=
  taylorCoeffZero_eq_of_hasSum_on_ball (a := fun _ ↦ (1 : ℂ)) (fun _ hw ↦ by
    simpa only [one_mul] using hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hw)) n

/-- On `Metric.ball (0 : ℂ) 1`, `hadamardShiftOp (fun w ↦ (1 - w)⁻¹) 0 0 f z = f z` for any
holomorphic `f`. -/
theorem hadamardShiftOp_invOneSub_zero_eq_id {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardShiftOp (fun w ↦ (1 - w)⁻¹) 0 0 f z = f z := by
  rw [hadamardShiftOp_apply, shiftOp_of_nonneg 0 le_rfl, Int.toNat_zero, pow_zero, one_mul,
    hadamardProd_apply, ← (hasSum_taylorCoeffZero_mul_pow hf hz).tsum_eq]
  exact tsum_congr fun n ↦ by rw [taylorCoeffZero_invOneSub n, one_mul]

/-- Exact evaluation `bohrBombieriInit id id 0 1 r a = a + (1 - a ^ 2) * r / (1 - a * r)` for
`0 ≤ r < a ≤ 1`. -/
theorem bohrBombieriInit_id_zero {r a : ℝ} (hr0 : 0 ≤ r) (hra : r < a) (ha1 : a ≤ 1) :
    bohrBombieriInit id id 0 1 r a = a + (1 - a ^ 2) * r / (1 - a * r) := by
  have hr1 : r < 1 := hra.trans_le ha1
  have ha_pos : 0 < a := hr0.trans_lt hra
  have hcongr : bohrBombieriInit id id 0 1 r a =
      bohrBombieriInit id (hadamardShiftOp (fun w ↦ (1 - w)⁻¹) 0 0) 0 1 r a := by
    rw [bohrBombieriInit_def, bohrBombieriInit_def]; congr 1; ext q
    refine exists_congr fun f ↦ and_congr_right fun hf ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [hadamardShiftOp_invOneSub_zero_eq_id
      (differentiableOn_majorantFun one_pos (isAnalyticOrderOnDisc_zero.mp hf))
      (by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1)]; rfl
  have hinf : weightRatioInf (fun _ : ℕ ↦ (1 : ℝ)) 1 = 1 := by
    rw [weightRatioInf_def, show ((fun _ : ℕ ↦ (1 : ℝ) / (1 : ℝ)) '' Set.Ici 1) = {(1 : ℝ)} by
      ext y; simp, csInf_singleton]
  have hth := bohrBombieriInit_hadamardShiftOp_eq_of_le_weightRatioInf (m := 0) (l := 0) le_rfl
    one_pos (isAnalyticOrderOnDisc_zero.mpr differentiableOn_invOneSub)
    (fun n _ ↦ ⟨one_pos, taylorCoeffZero_invOneSub n⟩)
    hr0 hra ha1 hr1 (by rw [hinf, div_le_one ha_pos]; exact hra.le)
  rw [hcongr, hth]
  have h1ar : 1 - a * r ≠ 0 := sub_ne_zero.mpr ((mul_le_of_le_one_left hr0 ha1).trans_lt hr1).ne'
  have hre : ((1 - ((a * r : ℝ) : ℂ))⁻¹).re = (1 - a * r)⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ofReal_re]
  simp only [Nat.cast_zero, zero_add, Int.toNat_zero, pow_zero, one_mul, mul_one, neg_zero,
    zpow_zero]
  rw [hre]; field_simp [ha_pos.ne', h1ar]; ring

private lemma majorantFun_div_discSupNorm_le_inv_one_sub {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hfb : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))) (hpos : 0 < discSupNorm f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖majorantFun f (r : ℂ)‖ / discSupNorm f ≤ (1 - r)⁻¹ := by
  have hle : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖(discSupNorm f : ℂ)⁻¹ * f z‖ ≤ 1 := fun z hz ↦ by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_discSupNorm hfb hz
  rw [norm_majorantFun_ofReal_eq f hr0, show majorantSeries r f / discSupNorm f =
      majorantSeries r (fun w ↦ (discSupNorm f : ℂ)⁻¹ * f w) by
    rw [majorantSeries_const_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_eq_div], majorantSeries_def, ← (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq]
  refine (summable_norm_taylorCoeffZero_mul_pow_of_nonneg (hf.const_mul _) hr0 hr1).tsum_le_tsum
    (fun n ↦ ?_) (hasSum_geometric_of_lt_one hr0 hr1).summable
  have hle_one : ‖taylorCoeffZero (fun w ↦ (discSupNorm f : ℂ)⁻¹ * f w) n‖ ≤ 1 := by
    rcases n with _ | k
    · rw [taylorCoeffZero_zero]; exact hle 0 (mem_ball_self one_pos)
    · have hmaps : Set.MapsTo (fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z) (Metric.ball (0 : ℂ) 1)
          (Metric.closedBall (0 : ℂ) 1) := fun z hz ↦ mem_closedBall_zero_iff.mpr (hle z hz)
      exact (norm_taylorCoeffZero_le_one_sub_norm_sq (n := k + 1) (hf.const_mul _) hmaps
        (Nat.succ_pos k)).trans (sub_le_self 1 (sq_nonneg _))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle_one (pow_nonneg hr0 n)

/-- **Bombieri's `R_{id_0}(a)` evaluation (`main.tex:590`, `a ∈ (1 / 2, 1)`):**
`bohrRadiusInit id id 0 1 1 a = 1 / (1 + 2 * a)`. -/
theorem bohrRadiusInit_id_zero {a : ℝ} (ha : a ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    bohrRadiusInit id id 0 1 1 a = 1 / (1 + 2 * a) := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hR_pos : 0 < 1 / (1 + 2 * a) := by positivity
  have hR_lt_a : 1 / (1 + 2 * a) < a := by rw [div_lt_iff₀ (by linarith [ha.1])]; nlinarith [ha.1]
  have hlo : 1 / (1 + 2 * a) ≤ bohrRadiusInit id id 0 1 1 a := by
    rw [bohrRadiusInit_eq_sSup_bohrBombieriInit]
    refine le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨⟨hR_pos.le, hR_lt_a.trans ha.2⟩, fun r hr ↦ ?_⟩
    have hra : r < a := hr.2.trans_lt hR_lt_a
    refine ⟨⟨(1 - r)⁻¹, ?_⟩, ?_⟩
    · rintro _ ⟨f, hf, hfb, hpos, _, rfl⟩
      exact majorantFun_div_discSupNorm_le_inv_one_sub (isAnalyticOrderOnDisc_zero.mp hf) hfb hpos
        hr.1 (hra.trans ha.2)
    · rw [bohrBombieriInit_id_zero hr.1 hra ha.2.le]
      have h1ar : 0 < 1 - a * r := by nlinarith [ha.2, hra]
      have hdiff : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
          (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by field_simp [h1ar.ne']; ring
      have hle1 : (1 + 2 * a) * r - 1 ≤ 0 := by
        linarith [(le_div_iff₀' (by linarith [ha.1] : 0 < 1 + 2 * a)).mp hr.2]
      linarith [div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2.le) hle1) h1ar.le]
  have hhi : bohrRadiusInit id id 0 1 1 a ≤ 1 / (1 + 2 * a) := by
    refine ge_of_tendsto (continuous_id.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (1 / (1 + 2 * a)) ≤ 𝓝 (1 / (1 + 2 * a)))) ?_
    filter_upwards [Ioo_mem_nhdsGT hR_lt_a] with r ⟨hr_lo, hr_hi⟩
    have h1ar : 0 < 1 - a * r := by nlinarith [ha.2, hr_hi]
    have h1_lt : 0 < (1 + 2 * a) * r - 1 := by
      linarith [(div_lt_iff₀' (by linarith [ha.1] : 0 < 1 + 2 * a)).mp hr_lo]
    have hdiff : a + (1 - a ^ 2) * r / (1 - a * r) - 1 =
        (1 - a) * ((1 + 2 * a) * r - 1) / (1 - a * r) := by field_simp [h1ar.ne']; ring
    exact bohrRadiusInit_le_of_one_lt_bohrBombieriInit id id 0 1 1 a r (hR_pos.le.trans hr_lo.le)
      (by rw [bohrBombieriInit_id_zero (hR_pos.le.trans hr_lo.le) hr_hi ha.2.le]
          linarith [div_pos (mul_pos (sub_pos.mpr ha.2) h1_lt) h1ar])
  exact le_antisymm hhi hlo

/-- At `a = 1`, `bohrRadiusInit id id 0 1 1 1 = 1` (since Parseval forces `f` constant). -/
theorem bohrRadiusInit_id_zero_one : bohrRadiusInit id id 0 1 1 1 = 1 := by
  have hhi : bohrRadiusInit id id 0 1 1 1 ≤ 1 := by
    rw [bohrRadiusInit_def]; exact Real.sSup_le (fun _ h ↦ h.1.2.le) zero_le_one
  refine le_antisymm hhi (le_of_tendsto
    (continuous_id.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)) ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R ⟨hR0, hR1⟩
  refine le_bohrRadiusInit_of_bohrBombieriInit_le id id 0 1 1 1 R ⟨hR0.le, hR1⟩
    fun r hr f hf hfb hpos hfm ↦ (div_le_one hpos).mpr ?_
  dsimp only [id_eq] at hfb hpos hfm ⊢
  have hf_diff := isAnalyticOrderOnDisc_zero.mp hf
  let g : ℂ → ℂ := fun z ↦ (discSupNorm f : ℂ)⁻¹ * f z
  have hg_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [g]
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
    exact norm_le_discSupNorm hfb hz
  have hg0 : ‖taylorCoeffZero g 0‖ = 1 := by
    dsimp only [g]
    rw [taylorCoeffZero_const_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hpos.le,
      hfm, one_mul, inv_mul_cancel₀ hpos.ne']
  have hf_zero : ∀ k : ℕ, taylorCoeffZero f (k + 1) = 0 := fun k ↦ by
    have hg_zero := parseval_tail_zero_of_norm_eq_one (isAnalyticOrderOnDisc_zero.mpr
      (hf_diff.const_mul _)) hg_le hg0 k
    rw [Nat.add_zero, taylorCoeffZero_const_mul] at hg_zero
    exact (mul_eq_zero.mp hg_zero).resolve_left (inv_ne_zero (ofReal_ne_zero.mpr hpos.ne'))
  rw [norm_majorantFun_ofReal_eq f hr.1, majorantSeries_def,
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf_diff hr.1
      (hr.2.trans_lt hR1)).tsum_eq_zero_add]
  simp only [pow_zero, mul_one, hf_zero, norm_zero, zero_mul, tsum_zero, add_zero,
    taylorCoeffZero_zero]
  exact norm_le_discSupNorm hfb (mem_ball_self one_pos)

/-- Disproof of the `a = 1` endpoint claimed in `main.tex:590`: `R_{id_0}(1) = 1 ≠ 1 / 3`. -/
theorem not_bohrRadiusInit_id_zero_at_one :
    bohrRadiusInit id id 0 1 1 1 ≠ 1 / (1 + 2 * (1 : ℝ)) := by
  rw [bohrRadiusInit_id_zero_one]; norm_num

end TheoremDAndBombieri

/-! ### 3. Repaired Weighted Subordination Lemma 1 and Theorem 3 -/

section RepairedMainResults

/-- **Repaired Lemma 1 (`\label{cond}`, `main.tex:656-664`)**: weighted quadratic coefficient
bound for `IsAnalyticOrderOnDisc m 1 f` with `‖f‖_∞ ≤ 1`, `‖a_m‖ = a`, and the corrected base
factor `c (m + 1) * x ^ 2` in `\eqref{cond}`. -/
theorem weightedCoeffSq_shift_le_of_isAnalyticOrderOnDisc {m s : ℕ} (hs : 2 ≤ s) {t : ℝ}
    (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ} (hh : IsAnalyticOrderOnDisc m t h)
    (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hc : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ))
    {x a : ℝ} (hx0 : 0 ≤ x) (ha0 : 0 < a) (hax : (a * x) ^ 2 < t)
    (hx_mem : x ^ 2 ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m)))
    (hcond : ∀ n, 1 ≤ n → n < s →
      c (m + 1) * x ^ 2 ≤ c (n + m) * x ^ (2 * n) ∧
      c (n + m) * x ^ (2 * n) ≤ c (m + s) * x ^ (2 * s))
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m 1 f)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hf_m : ‖taylorCoeffZero f m‖ = a) :
    Summable (fun k : ℕ ↦ c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
      x ^ (2 * (k + m + 1))) ∧
    (∑' k : ℕ, c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 * x ^ (2 * (k + m + 1))) ≤
      (c (m + s) / c (m + 1)) * x ^ (2 * (s - 1)) * (1 / a - a) ^ 2 * a ^ (-(2 * (m : ℤ))) *
        ((h (((a * x) ^ 2 : ℝ) : ℂ)).re - c m * (a * x) ^ (2 * m)) := by
  obtain ⟨_, hg_coeff, hg_le⟩ := shiftOp_neg_self_isAnalyticOnDisc_and_norm_le hf hb
  have hg0_norm : ‖shiftOp m (-(m : ℤ)) f 0‖ = a := by
    rw [← taylorCoeffZero_zero (shiftOp m (-(m : ℤ)) f), hg_coeff 0, Nat.zero_add, hf_m]
  have ha1 : a ≤ 1 := hg0_norm ▸ hg_le 0 (mem_ball_self one_pos)
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · have hzero : (fun k : ℕ ↦ c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
        x ^ (2 * (k + m + 1))) = fun _ ↦ 0 := funext fun k ↦ by
      simp [parseval_tail_zero_of_norm_eq_one hf hb hf_m k]
    rw [hzero]; exact ⟨summable_zero, by simp⟩
  · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · have hzero : (fun k : ℕ ↦ c (k + m + 1) * ‖taylorCoeffZero f (k + m + 1)‖ ^ 2 *
          (0 : ℝ) ^ (2 * (k + m + 1))) = fun _ ↦ 0 := funext fun k ↦ by
        simp [zero_pow (by omega : 2 * (k + m + 1) ≠ 0)]
      rw [hzero]; exact ⟨summable_zero, by simp [zero_pow (by omega : 2 * (s - 1) ≠ 0)]⟩
    · exact weightedCoeffSq_shift_core ht hh hh_cm hc hx_pos ha0 ha_lt hax
        (Or.inr ⟨s, hs, rfl, hx_mem, hcond⟩) hf hb hf_m

/-- **Repaired Theorem 3 (`\label{mainth}`, `main.tex:632-651`)**:
two-sided bounds on `bohrBombieriInit id (hadamardShiftOp h m l) m 1 r a - lead` on the `s`-th
ratio interval `r / a ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m))` under
repaired `\eqref{cond0}`. -/
theorem bohrBombieriInit_hadamardShiftOp_le_and_ge {m s : ℕ} {l : ℤ} (hs : 2 ≤ s)
    (hml : 0 ≤ (m : ℤ) + l) {t : ℝ} (ht : 0 < t) {h : ℂ → ℂ} {c : ℕ → ℝ}
    (hh : IsAnalyticOrderOnDisc m t h) (hc_cm : 0 ≤ c m) (hh_cm : taylorCoeffZero h m = (c m : ℂ))
    (hc : ∀ n, m + 1 ≤ n → 0 < c n ∧ taylorCoeffZero h n = (c n : ℂ)) {r a : ℝ}
    (hr0 : 0 ≤ r) (hra : r < a) (ha1 : a ≤ 1) (hrt : r < t)
    (hcond : ∀ n, 1 ≤ n → n < s →
      c (m + 1) * (r / a) ≤ c (n + m) * (r / a) ^ n ∧
      c (n + m) * (r / a) ^ n ≤ c (m + s) * (r / a) ^ s)
    (hr_mem : r / a ∈ Set.Icc (weightRatioInf c (s + m - 1)) (weightRatioInf c (s + m))) :
    let lead : ℝ := r ^ ((m : ℤ) + l).toNat * c m * a
    let tail : ℝ := (1 / a - a) * a ^ (-(m : ℤ)) * r ^ l *
      ((h ((a * r : ℝ) : ℂ)).re - c m * (a * r) ^ m)
    tail ≤ bohrBombieriInit id (hadamardShiftOp h m l) m 1 r a - lead ∧
      bohrBombieriInit id (hadamardShiftOp h m l) m 1 r a - lead ≤
        Real.sqrt ((c (m + s) / c (m + 1)) * (r / a) ^ (s - 1)) * tail := by
  intro lead tail
  rw [bohrBombieriInit_eq_sSup_unit (fun _ _ _ _ ↦ rfl)
    (fun c' _ g z ↦ hadamardShiftOp_const_mul h m l (c' : ℂ) g z)]
  set S : Set ℝ := { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m 1 f ∧
    BddAbove (norm '' (id f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (id f) = 1 ∧
    ‖taylorCoeffZero f m‖ = a ∧ q = ‖hadamardShiftOp h m l (majorantFun f) (r : ℂ)‖ }
  have ha_pos : 0 < a := hr0.trans_lt hra
  set M : ℝ := (c (m + s) / c (m + 1)) * (r / a) ^ (s - 1)
  have hM : 0 ≤ M := mul_nonneg (div_nonneg (hc (m + s) (by omega)).1.le
    (hc (m + 1) (by omega)).1.le) (pow_nonneg (div_nonneg hr0 ha_pos.le) _)
  have hub : ∀ q ∈ S, q ≤ lead + Real.sqrt M * tail := by
    rintro _ ⟨f, hf, hbdd, hsup, hfm, rfl⟩
    exact hadamardShiftOp_majorantFun_le_of_case hml ht hh hc_cm hh_cm hc hr0 hra ha1 hrt hM
      (Or.inr ⟨s, hs, rfl, hr_mem, hcond⟩) hf
      (fun z hz ↦ (norm_le_discSupNorm hbdd hz).trans hsup.le) hfm
  obtain ⟨f, hf, hbdd, hsup, hfm, hval⟩ := exists_extremal_hadamardShiftOp hml ht hh hc_cm hh_cm
    hc hr0 hra ha1 hrt
  have hmem : lead + tail ∈ S := ⟨f, hf, hbdd, hsup, hfm, hval.symm⟩
  exact ⟨by linarith [le_csSup ⟨lead + Real.sqrt M * tail, hub⟩ hmem],
    by linarith [csSup_le ⟨lead + tail, hmem⟩ hub]⟩

end RepairedMainResults

end Papers.arxiv_2503_16313
