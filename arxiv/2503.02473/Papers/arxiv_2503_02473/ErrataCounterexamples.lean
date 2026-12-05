module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Basic
public import Papers.arxiv_2503_02473.HazardCondition
public import Papers.arxiv_2503_02473.WinnerProcess
public import Papers.arxiv_2503_02473.WinnerTheorem

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Counterexamples for Source Discrepancies

This module provides explicit, compiling counterexamples for the false unguarded statements in
Davydov–Rotar (`arXiv:2503.02473`), complementing `exists_conditionH1_atomic` (`Basic.lean`,
Remark 1), `exists_finite_law_argmaxFunctional_ne` (`WinnerLaw.lean`, finite-$\gamma$
Proposition 3), and `exists_conditionH1_conditionH3_not_tendsto_uniformVagueError`
(`UniformVagueErratum.lean`, uniform vague error vs. $\mathbf{H_3}$):

1. **Tail exponent sign (`main.tex:492`)**: `not_exists_measure_tailSet_eq_rpow_pos` and
   `not_exists_measure_Ico_top_eq_rpow_pos` prove that no measure on $\mathbb{R}_+$ can have tail
   $\gamma([t, \infty]) = t^\alpha$ or $\gamma([t, \infty)) = t^\alpha$ for $\alpha > 0$.
2. **Corollary 2 for finite $\gamma$ (`main.tex:304-315`)**:
   `exists_conditionH1_conditionH2_finite_not_tendsto_maxFin` constructs independent non-atomic
   variables satisfying $\mathbf{H_1}$ and $\mathbf{H_2}$ with finite limit intensity
   $\gamma(\mathbb{R}_+) = 1 < \infty$ for which the row maxima $\max_{j \le n} X_{n,j}$ have no
   weak limit in `ProbabilityMeasure RPlus` (contradicting the unguarded Corollary 2 claim that
   $\max_{j \le n} X_{n,j} \Longrightarrow M(\zeta)$ under all hypotheses of Theorem 1).

## Source correspondence

- `main.tex`:
  - Line 492 ($\gamma([t, \infty)) = t^\alpha$): `not_exists_measure_tailSet_eq_rpow_pos`,
    `not_exists_measure_Ico_top_eq_rpow_pos`.
  - Lines 304–315 (Corollary 2 with $\gamma(\mathbb{R}_+) < \infty$):
    `exists_conditionH1_conditionH2_finite_not_tendsto_maxFin`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Shared Lebesgue measure on `[0, 1]` and unit-weight $\mathbf{H_1}$ -/

section SharedH1

/-- Lebesgue probability measure on `[0, 1]`. -/
def lebesgueUnit : ProbabilityMeasure I :=
  ⟨(volume : Measure ℝ).comap (Subtype.val : I → ℝ), by
    have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    constructor
    rw [hemb.comap_apply]
    have himg : (Subtype.val : I → ℝ) '' Set.univ = Set.Icc (0 : ℝ) 1 := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
    rw [himg, Real.volume_Icc]
    norm_num⟩

/-- Lebesgue probability measure on `[0, 1]` is atomless (`NullSingletonClass`). -/
theorem lebesgueUnit_nullSingleton : NullSingletonClass (lebesgueUnit : Measure I) := by
  constructor
  intro t
  have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  change ((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) {t} = 0
  rw [hemb.comap_apply, Set.image_singleton, Real.volume_singleton]

private lemma lebesgueUnit_real_Iic (t : I) :
    (lebesgueUnit : Measure I).real (Set.Iic t) = (t : ℝ) := by
  have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [measureReal_def]
  change (((volume : Measure ℝ).comap (Subtype.val : I → ℝ)) (Set.Iic t)).toReal = (t : ℝ)
  rw [hemb.comap_apply]
  have himg : (Subtype.val : I → ℝ) '' Set.Iic t = Set.Icc (0 : ℝ) (t : ℝ) := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2.1, hy⟩,
      fun ⟨hx0, hxt⟩ ↦ ⟨⟨x, hx0, hxt.trans t.2.2⟩, hxt, rfl⟩⟩
  rw [himg, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal t.2.1]

/-- For unit weights $c_j = 1$, the partial sum $d_n = \sum_{j=1}^n c_j$ equals $n$. -/
theorem rowSum_ones (n : ℕ) :
    rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n = (n : ℝ) := by
  change ∑ j : Fin n, arrayWeights (fun _ : ℕ ↦ (1 : ℝ)) n j = (n : ℝ)
  simp_rw [arrayWeights_apply]
  simp

private lemma rowMax_ones_le (n : ℕ) :
    rowMax (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n ≤ 1 := by
  change (if hn : 0 < n then
    (Finset.univ.image (arrayWeights (fun _ : ℕ ↦ (1 : ℝ)) n)).max'
      (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)
    else 0) ≤ 1
  split_ifs with hn
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rw [arrayWeights_apply]
  · exact zero_le_one

/-- Unit weights $c_j = 1$ satisfy Condition $\mathbf{H_1}$ with limit Lebesgue measure
`lebesgueUnit` on `[0, 1]`. -/
theorem conditionH1_ones :
    ConditionH1 (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) (arrayWeights_pos fun _ ↦ zero_lt_one)
      lebesgueUnit := by
  have hc := arrayWeights_pos (fun _ : ℕ ↦ zero_lt_one)
  have hd_top : Tendsto (rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ)))) atTop atTop := by
    have heq : rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) = (Nat.cast : ℕ → ℝ) :=
      funext rowSum_ones
    rw [heq]
    exact (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)
  have hMd_top : Tendsto
      (fun n ↦ rowMax (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n /
        rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd_top)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
    rw [Real.norm_of_nonneg (div_nonneg (rowMax_nonneg hc n) (rowSum_pos hc hn_pos).le)]
    exact div_le_div_of_nonneg_right (rowMax_ones_le n) (rowSum_pos hc hn_pos).le
  refine ⟨hd_top, hMd_top, ?_⟩
  have : NullSingletonClass (lebesgueUnit : Measure I) := lebesgueUnit_nullSingleton
  rw [tendsto_sum_le_iff_of_nullSingleton]
  intro t
  rw [lebesgueUnit_real_Iic t]
  have h_eq : ∀ᶠ n : ℕ in atTop,
      partialWeightRatio (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n t =
        (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hfloor_le : Nat.floor ((n : ℝ) * (t : ℝ)) ≤ n := by
      rw [← Nat.lt_succ_iff, Nat.floor_lt (mul_nonneg hn_pos.le t.2.1)]
      have hnt : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le t.2.2
      push_cast
      linarith
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ (gridPoint n j : ℝ) ≤ (t : ℝ)) =
        (Finset.range (Nat.floor ((n : ℝ) * (t : ℝ)))).attach.image
          fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) hfloor_le⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      have hcond : (gridPoint n j : ℝ) ≤ (t : ℝ) ↔ j.1 < Nat.floor ((n : ℝ) * (t : ℝ)) := by
        change ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) ≤ (t : ℝ) ↔ _
        rw [div_le_iff₀ hn_pos, mul_comm (t : ℝ) (n : ℝ),
          ← Nat.le_floor_iff (mul_nonneg hn_pos.le t.2.1)]
        omega
      rw [hcond]
      exact ⟨fun hj ↦ ⟨j.1, hj, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ by simpa [← hkj] using hk⟩
    have hcard :
        (Finset.univ.filter fun j : Fin n ↦ (gridPoint n j : ℝ) ≤ (t : ℝ)).card =
          Nat.floor ((n : ℝ) * (t : ℝ)) := by
      rw [hfilt, Finset.card_image_of_injective _ (fun a b hab ↦ by
        ext; exact congrArg Fin.val hab), Finset.card_attach, Finset.card_range]
    change (if n = 0 then (0 : ℝ) else
      (∑ j : Fin n with (gridPoint n j : ℝ) ≤ (t : ℝ),
        arrayWeights (fun _ : ℕ ↦ (1 : ℝ)) n j) /
        rowSum (arrayWeights (fun _ : ℕ ↦ (1 : ℝ))) n) =
      (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) / (n : ℝ)
    rw [ite_eq_right hn.ne', rowSum_ones]
    have hsum : (∑ j : Fin n with (gridPoint n j : ℝ) ≤ (t : ℝ),
        arrayWeights (fun _ : ℕ ↦ (1 : ℝ)) n j) =
        (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) := by
      simp only [arrayWeights_apply, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [hsum]
  have hlim : Tendsto (fun n : ℕ ↦ (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) / (n : ℝ))
      atTop (𝓝 (t : ℝ)) := by
    have hinv_zero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    have hdiff : Tendsto (fun n : ℕ ↦ (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) / (n : ℝ) - (t : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hinv_zero
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnt_nn : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg hn_pos.le t.2.1
      have hlo : (n : ℝ) * (t : ℝ) - 1 < (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))]
      have hhi : (Nat.floor ((n : ℝ) * (t : ℝ)) : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
        Nat.floor_le hnt_nn
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [le_sub_iff_add_le]
        have h1 : (-(1 / (n : ℝ)) + (t : ℝ)) = ((n : ℝ) * (t : ℝ) - 1) / (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        rw [h1]
        exact div_le_div_of_nonneg_right hlo.le hn_pos.le
      · rw [sub_le_iff_le_add]
        have h1 : (1 / (n : ℝ) + (t : ℝ)) = ((n : ℝ) * (t : ℝ) + 1) / (n : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    simpa using hdiff.add_const (t : ℝ)
  exact hlim.congr' (h_eq.mono fun _ h ↦ h.symm)

end SharedH1

/-! ### 2. Tail exponent sign in `main.tex:492` -/

section TailExponentErratum

/-- **Disproof of `main.tex:492` (closed tail $[t, \infty]$)**: for any $\alpha > 0$, no measure on
$\mathbb{R}_+$ satisfies $\gamma([t, \infty]) = t^\alpha$ for all $t > 0$. -/
theorem not_exists_measure_tailSet_eq_rpow_pos {α : ℝ} (hα : 0 < α) :
    ¬ ∃ γ : Measure RPlus,
      ∀ (t : ℝ) (ht : 0 < t), γ (RPlus.tailSet t ht) = ENNReal.ofReal (t ^ α) := by
  rintro ⟨γ, hγ⟩
  have hsub : RPlus.tailSet (2 : ℝ) (by norm_num) ⊆ RPlus.tailSet (1 : ℝ) zero_lt_one := by
    intro x hx
    rw [RPlus.mem_tailSet] at hx ⊢
    exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans hx
  have hle : γ (RPlus.tailSet (2 : ℝ) (by norm_num)) ≤ γ (RPlus.tailSet (1 : ℝ) zero_lt_one) :=
    measure_mono hsub
  rw [hγ 2 (by norm_num), hγ 1 zero_lt_one, Real.one_rpow, ENNReal.ofReal_one] at hle
  have hle_real : (2 : ℝ) ^ α ≤ 1 := ENNReal.ofReal_le_one.mp hle
  have hgt_real : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
  linarith

/-- **Disproof of `main.tex:492` (half-open tail $[t, \infty)$)**: for any $\alpha > 0$, no measure
on $\mathbb{R}_+$ satisfies $\gamma([t, \infty)) = t^\alpha$ for all $t > 0$. -/
theorem not_exists_measure_Ico_top_eq_rpow_pos {α : ℝ} (hα : 0 < α) :
    ¬ ∃ γ : Measure RPlus,
      ∀ (t : ℝ) (ht : 0 < t),
        γ (RPlus.tailSet t ht \ {RPlus.top}) = ENNReal.ofReal (t ^ α) := by
  rintro ⟨γ, hγ⟩
  have hsub :
      RPlus.tailSet (2 : ℝ) (by norm_num) \ {RPlus.top} ⊆
        RPlus.tailSet (1 : ℝ) zero_lt_one \ {RPlus.top} := by
    intro x hx
    refine ⟨?_, hx.2⟩
    have hx' := hx.1
    rw [RPlus.mem_tailSet] at hx' ⊢
    exact (ENNReal.ofReal_le_ofReal (by norm_num)).trans hx'
  have hle :
      γ (RPlus.tailSet (2 : ℝ) (by norm_num) \ {RPlus.top}) ≤
        γ (RPlus.tailSet (1 : ℝ) zero_lt_one \ {RPlus.top}) :=
    measure_mono hsub
  rw [hγ 2 (by norm_num), hγ 1 zero_lt_one, Real.one_rpow, ENNReal.ofReal_one] at hle
  have hle_real : (2 : ℝ) ^ α ≤ 1 := ENNReal.ofReal_le_one.mp hle
  have hgt_real : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
  linarith

end TailExponentErratum

/-! ### 3. Counterexample to unguarded Corollary 2 for finite $\gamma$ (`main.tex:304-315`) -/

section FiniteCorollary2Erratum

private lemma nullSingleton_map_toRPlus_Icc {a b : ℝ} (ha : 0 < a) :
    NullSingletonClass ((volume.restrict (Set.Icc a b)).map toRPlus) := by
  constructor
  intro y
  rw [Measure.map_apply measurable_toRPlus (measurableSet_singleton y),
    Measure.restrict_apply (measurable_toRPlus (measurableSet_singleton y))]
  by_cases hy : y = RPlus.top
  · subst hy
    have hemp : (toRPlus ⁻¹' {RPlus.top}) ∩ Set.Icc a b = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨htop, hx⟩
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      rw [toRPlus_of_pos hx_pos] at htop
      exact ENNReal.ofReal_ne_top (congrArg RPlus.val htop)
    rw [hemp, measure_empty]
  · have hy_ne_top : y.val ≠ ⊤ := fun h ↦ hy (RPlus.ext h)
    let r : ℝ := y.val.toReal
    have hr : 0 < r := ENNReal.toReal_pos y.pos.ne' hy_ne_top
    have hy_eq : y = RPlus.ofReal hr := RPlus.ext (ENNReal.ofReal_toReal hy_ne_top).symm
    have hsub : (toRPlus ⁻¹' {y}) ∩ Set.Icc a b ⊆ {r} := by
      rintro x ⟨hx_pre, hx_icc⟩
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx_icc.1
      have h1 : toRPlus x = y := hx_pre
      rw [toRPlus_of_pos hx_pos, hy_eq] at h1
      have h2 := (ENNReal.ofReal_eq_ofReal_iff hx_pos.le hr.le).mp (congrArg RPlus.val h1)
      simp [h2]
    exact measure_mono_null hsub Real.volume_singleton

private lemma prob_map_toRPlus_Icc {a b : ℝ} (_hab : a ≤ b) :
    ((volume.restrict (Set.Icc a b)).map toRPlus) Set.univ = ENNReal.ofReal (b - a) := by
  rw [Measure.map_apply measurable_toRPlus MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]

private lemma one_sub_inv_rpow_ge_exp_neg_two {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-2) ≤ (1 - (n : ℝ)⁻¹) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_pos : 0 < 1 - (n : ℝ)⁻¹ := by
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn_ge
    linarith
  have hlog : 1 - (1 - (n : ℝ)⁻¹)⁻¹ ≤ Real.log (1 - (n : ℝ)⁻¹) :=
    Real.one_sub_inv_le_log_of_pos h1_pos
  have hstep : -2 ≤ (n : ℝ) * Real.log (1 - (n : ℝ)⁻¹) := by
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hid : (n : ℝ) * (1 - (1 - (n : ℝ)⁻¹)⁻¹) = -((n : ℝ) / ((n : ℝ) - 1)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']
      ring
    have hbd : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hn1_pos]; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog hn_pos.le
    rw [hid] at hmul
    linarith
  have hexp : Real.exp (-2) ≤ Real.exp ((n : ℝ) * Real.log (1 - (n : ℝ)⁻¹)) :=
    Real.exp_le_exp.mpr hstep
  rwa [mul_comm (n : ℝ) _, Real.exp_mul, Real.exp_log h1_pos, Real.rpow_natCast] at hexp

/-- **Counterexample to unguarded Corollary 2 for finite $\gamma$** (`main.tex:304-315`):
setting $c_{n,j} = 1$, $\mu = \mathrm{Leb}[0, 1]$, and independent $X_{n,j}$ with distribution
$Q_{n,j} = n^{-1} \gamma_0 + (1 - n^{-1}) \mathrm{Unif}([1/(2n), 1/n])$ (where $\gamma_0 =
\mathrm{Unif}([1, 2])$), the conditions $\mathbf{H_1}$ and $\mathbf{H_2}$ of Theorem 1 hold with
finite atomless $\gamma = \gamma_0$ ($\gamma(\mathbb{R}_+) = 1 < \infty$), yet $\max_{j \le n}
X_{n,j}$ has mass $\ge e^{-2}$ in $(0, 1/n]$ and therefore has no weak limit in
`ProbabilityMeasure RPlus`. -/
theorem exists_conditionH1_conditionH2_finite_not_tendsto_maxFin :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (X : (n : ℕ) → Fin n → Ω n → RPlus) (_ : ∀ n j, Measurable (X n j))
      (_ : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n))
      (Q : (n : ℕ) → Fin n → Measure RPlus) (_ : ∀ n j, IsProbabilityMeasure (Q n j))
      (_ : ∀ n j, HasLaw (X n j) (Q n j) (P n))
      (_ : ∀ n j, NullSingletonClass (Q n j))
      (c : (n : ℕ) → Fin n → ℝ) (hc : ∀ n j, 0 < c n j)
      (μ : ProbabilityMeasure I) (γ : LocallyFiniteMeasure RPlus),
      NullSingletonClass (μ : Measure I) ∧
      (γ : Measure RPlus) Set.univ < ∞ ∧
      ConditionH1 c hc μ ∧ ConditionH2 c Q γ ∧
      ¬ ∃ ν : ProbabilityMeasure RPlus,
          Tendsto
            (fun n ↦ if hn : 0 < n then
              ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
            else ν)
            atTop (𝓝 ν) := by
  let β₀ : Measure RPlus := (volume.restrict (Set.Icc (1 : ℝ) 2)).map toRPlus
  have hβ₀_univ : β₀ Set.univ = 1 := by
    dsimp [β₀]
    rw [prob_map_toRPlus_Icc (by norm_num : (1 : ℝ) ≤ 2)]
    norm_num
  have hβ₀_prob : IsProbabilityMeasure β₀ := ⟨hβ₀_univ⟩
  have hβ₀_atomless : NullSingletonClass β₀ := nullSingleton_map_toRPlus_Icc zero_lt_one
  let βn : ℕ → Measure RPlus := fun n ↦
    ENNReal.ofReal (2 * (n : ℝ)) •
      (volume.restrict (Set.Icc (1 / (2 * (n : ℝ))) (1 / (n : ℝ)))).map toRPlus
  have hβn_univ (n : ℕ) (hn : 2 ≤ n) : βn n Set.univ = 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos (by linarith)
    dsimp [βn]
    rw [smul_apply, smul_eq_mul, prob_map_toRPlus_Icc hle,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (n : ℝ))]
    have hmul : (2 * (n : ℝ)) * (1 / (n : ℝ) - 1 / (2 * (n : ℝ))) = 1 := by
      field_simp [hn_pos.ne']
      ring
    rw [hmul, ENNReal.ofReal_one]
  let Q_prob : (n : ℕ) → Fin n → ProbabilityMeasure RPlus := fun n _ ↦
    ⟨if 2 ≤ n then
        ENNReal.ofReal ((n : ℝ)⁻¹) • β₀ + ENNReal.ofReal (1 - (n : ℝ)⁻¹) • βn n
      else β₀, by
      constructor
      split_ifs with hn
      · have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hinv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hβ₀_univ,
          hβn_univ n hn, mul_one, mul_one,
          ← ENNReal.ofReal_add (inv_nonneg.mpr (Nat.cast_nonneg n)) (sub_nonneg.mpr hinv_le)]
        norm_num
      · exact hβ₀_univ⟩
  let Q : (n : ℕ) → Fin n → Measure RPlus := fun n j ↦ (Q_prob n j : Measure RPlus)
  have hQ_prob : ∀ n j, IsProbabilityMeasure (Q n j) := fun n j ↦ (Q_prob n j).prop
  have hQ_atomless : ∀ n j, NullSingletonClass (Q n j) := by
    intro n j
    constructor
    intro y
    change (Q_prob n j : Measure RPlus) {y} = 0
    dsimp [Q_prob]
    split_ifs with hn
    · have hβn_y : βn n {y} = 0 := by
        dsimp [βn]
        have h_atom := (nullSingleton_map_toRPlus_Icc
          (by positivity : 0 < 1 / (2 * (n : ℝ))) (b := 1 / (n : ℝ))).measure_singleton y
        rw [smul_apply, smul_eq_mul, h_atom, mul_zero]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hβ₀_atomless.measure_singleton y, hβn_y, mul_zero, mul_zero, add_zero]
    · exact hβ₀_atomless.measure_singleton y
  let Ω : ℕ → Type := fun n ↦ Fin n → RPlus
  let P : (n : ℕ) → Measure (Ω n) := fun n ↦ Measure.pi (fun j : Fin n ↦ Q n j)
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ by dsimp [P]; infer_instance
  let X : (n : ℕ) → Fin n → Ω n → RPlus := fun _ j ω ↦ ω j
  have hX_meas : ∀ n j, Measurable (X n j) := fun n j ↦ measurable_pi_apply j
  have hX_ind : ∀ n, iIndepFun (fun j ω ↦ X n j ω) (P n) := fun n ↦
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ n j, HasLaw (X n j) (Q n j) (P n) := fun n j ↦
    { aemeasurable := (hX_meas n j).aemeasurable
      map_eq := (measurePreserving_eval (fun i : Fin n ↦ Q n i) j).map_eq }
  let c : (n : ℕ) → Fin n → ℝ := arrayWeights (fun _ ↦ 1)
  have hc : ∀ n j, 0 < c n j := arrayWeights_pos fun _ ↦ zero_lt_one
  let γ : LocallyFiniteMeasure RPlus := ⟨β₀, inferInstance⟩
  have hγ_fin : (γ : Measure RPlus) Set.univ < ∞ := by
    change β₀ Set.univ < ∞; rw [hβ₀_univ]; exact ENNReal.one_lt_top
  have hγ_top : (γ : Measure RPlus) {RPlus.top} = 0 := hβ₀_atomless.measure_singleton RPlus.top
  have h_unif (t : ℝ) (ht : 0 < t) :
      Tendsto (uniformVagueError c Q γ t ht) atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
    have h_zero : ∀ᶠ n : ℕ in atTop, uniformVagueError c Q γ t ht n = 0 := by
      filter_upwards [eventually_ge_atTop (max N 2)] with n hn
      have hn_N : N ≤ n := (le_max_left N 2).trans hn
      have hn_2 : 2 ≤ n := (le_max_right N 2).trans hn
      have hn_pos : 0 < n := by omega
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hnt_inv : 1 / (n : ℝ) < t := by
        have hlt_R : t⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn_N)
        have := inv_strictAnti₀ (inv_pos.mpr ht) hlt_R
        simpa [one_div] using this
      have hβn_fin : IsFiniteMeasure (βn n) := ⟨by rw [hβn_univ n hn_2]; exact ENNReal.one_lt_top⟩
      have h_int_βn (f : C_c(RPlus, ℝ)) (hf_supp : tsupport f ⊆ RPlus.tailSet t ht) :
          ∫ x, f x ∂(βn n) = 0 := by
        have h_ae : f =ᵐ[βn n] 0 := by
          have hsupp_null : βn n (RPlus.tailSet t ht) = 0 := by
            dsimp [βn]
            rw [smul_apply, smul_eq_mul,
              Measure.map_apply measurable_toRPlus (RPlus.measurableSet_tailSet ht),
              Measure.restrict_apply (measurable_toRPlus (RPlus.measurableSet_tailSet ht))]
            have hemp : (toRPlus ⁻¹' RPlus.tailSet t ht) ∩
                Set.Icc (1 / (2 * (n : ℝ))) (1 / (n : ℝ)) = ∅ := by
              ext x
              simp only [Set.mem_inter_iff, Set.mem_preimage,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨hx_tail, hx_icc⟩
              have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_icc.1
              rw [toRPlus_of_pos hx_pos, RPlus.ofReal_mem_tailSet_iff] at hx_tail
              linarith [hx_icc.2]
            rw [hemp, measure_empty, mul_zero]
          filter_upwards [ae_iff.mpr (by
            have : { x : RPlus | ¬ (x ∉ RPlus.tailSet t ht) } = RPlus.tailSet t ht := by
              ext x; simp
            rw [this]; exact hsupp_null)] with x hx
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf_supp hm)
        rw [integral_congr_ae h_ae]
        simp
      have h_diff_zero (f : C_c(RPlus, ℝ)) (hf_supp : tsupport f ⊆ RPlus.tailSet t ht)
          (j : Fin n) :
          |(rowSum c n / c n j) * ∫ x, f x ∂(Q n j) - ∫ x, f x ∂(γ : Measure RPlus)| = 0 := by
        have hf_int0 : Integrable f β₀ :=
          f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
        have hf_intn : Integrable f (βn n) :=
          f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
        have hQ_eq : Q n j = ENNReal.ofReal ((n : ℝ)⁻¹) • β₀ +
            ENNReal.ofReal (1 - (n : ℝ)⁻¹) • βn n := by
          change (Q_prob n j : Measure RPlus) = _
          dsimp [Q_prob]; rw [ite_eq_left hn_2]
        have h_int_Q : ∫ x, f x ∂(Q n j) =
            (n : ℝ)⁻¹ * ∫ x, f x ∂β₀ + (1 - (n : ℝ)⁻¹) * ∫ x, f x ∂(βn n) := by
          rw [hQ_eq, integral_add_measure (hf_int0.smul_measure ENNReal.ofReal_ne_top)
            (hf_intn.smul_measure ENNReal.ofReal_ne_top),
            integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
            ENNReal.toReal_ofReal (inv_nonneg.mpr hn_posR.le),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by
              exact_mod_cast (by omega : 1 ≤ n))))]
        have h_ratio : rowSum c n / c n j = (n : ℝ) := by
          change rowSum (arrayWeights (fun _ ↦ 1)) n / 1 = (n : ℝ)
          rw [rowSum_ones, div_one]
        rw [h_int_Q, h_int_βn f hf_supp, mul_zero, add_zero, h_ratio, ← mul_assoc,
          mul_inv_cancel₀ hn_posR.ne', one_mul]
        change |∫ x, f x ∂β₀ - ∫ x, f x ∂β₀| = 0
        rw [sub_self, abs_zero]
      change (⨆ (f : C_c(RPlus, ℝ)) (_ : tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1),
        ⨆ j : Fin n, |(rowSum c n / c n j) * ∫ x, f x ∂(Q n j) -
          ∫ x, f x ∂(γ : Measure RPlus)|) = 0
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have hterm_zero (f : C_c(RPlus, ℝ)) :
          (⨆ (_ : tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1),
            ⨆ j : Fin n,
              |(rowSum c n / c n j) * ∫ x, f x ∂(Q n j) - ∫ x, f x ∂(γ : Measure RPlus)|) = 0 := by
        by_cases hf : tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1
        · have : Nonempty (tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1) := ⟨hf⟩
          rw [ciSup_const]
          exact le_antisymm (ciSup_le fun j ↦ (h_diff_zero f hf.1 j).le)
            (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
        · have : IsEmpty (tsupport f ⊆ RPlus.tailSet t ht ∧ ∀ x, |f x| ≤ 1) := ⟨hf⟩
          rw [Real.iSup_of_isEmpty]
      simp_rw [hterm_zero]
      exact ciSup_const
    exact tendsto_const_nhds.congr' (h_zero.mono fun _ h ↦ h.symm)
  have hH2 : ConditionH2 c Q γ := by
    refine ⟨hβ₀_atomless, hγ_top, ?_, h_unif⟩
    intro j
    rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    obtain ⟨t, ht, hsupp⟩ := RPlus.exists_pos_subset_tailSet_of_isCompact f.hasCompactSupport
    obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
    have h_ev : ∀ᶠ n : ℕ in atTop,
        ∫ x, f x ∂(if hj : j < n then
            scaledLocallyFiniteMeasure (rowSum c n / c n ⟨j, hj⟩) ⟨Q n ⟨j, hj⟩, inferInstance⟩
          else 0 : LocallyFiniteMeasure RPlus) = ∫ x, f x ∂(γ : Measure RPlus) := by
      filter_upwards [eventually_ge_atTop (max (max N 2) (j + 1))] with n hn
      have hn_N : N ≤ n := (le_max_left N 2).trans ((le_max_left _ _).trans hn)
      have hn_2 : 2 ≤ n := (le_max_right N 2).trans ((le_max_left _ _).trans hn)
      have hj_lt : j < n := Nat.lt_of_succ_le ((le_max_right _ _).trans hn)
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnt_inv : 1 / (n : ℝ) < t := by
        have hlt_R : t⁻¹ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn_N)
        have := inv_strictAnti₀ (inv_pos.mpr ht) hlt_R
        simpa [one_div] using this
      rw [dite_eq_left hj_lt]
      have hβn_fin : IsFiniteMeasure (βn n) := ⟨by rw [hβn_univ n hn_2]; exact ENNReal.one_lt_top⟩
      have h_int_βn : ∫ x, f x ∂(βn n) = 0 := by
        have h_ae : f =ᵐ[βn n] 0 := by
          have hsupp_null : βn n (RPlus.tailSet t ht) = 0 := by
            dsimp [βn]
            rw [smul_apply, smul_eq_mul,
              Measure.map_apply measurable_toRPlus (RPlus.measurableSet_tailSet ht),
              Measure.restrict_apply (measurable_toRPlus (RPlus.measurableSet_tailSet ht))]
            have hemp : (toRPlus ⁻¹' RPlus.tailSet t ht) ∩
                Set.Icc (1 / (2 * (n : ℝ))) (1 / (n : ℝ)) = ∅ := by
              ext x
              simp only [Set.mem_inter_iff, Set.mem_preimage,
                Set.mem_empty_iff_false, iff_false]
              rintro ⟨hx_tail, hx_icc⟩
              have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_icc.1
              rw [toRPlus_of_pos hx_pos, RPlus.ofReal_mem_tailSet_iff] at hx_tail
              linarith [hx_icc.2]
            rw [hemp, measure_empty, mul_zero]
          filter_upwards [ae_iff.mpr (by
            have : { x : RPlus | ¬ (x ∉ RPlus.tailSet t ht) } = RPlus.tailSet t ht := by
              ext x; simp
            rw [this]; exact hsupp_null)] with x hx
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)
        rw [integral_congr_ae h_ae]
        simp
      have hscaled :
          (scaledLocallyFiniteMeasure (rowSum c n / c n ⟨j, hj_lt⟩)
            ⟨Q n ⟨j, hj_lt⟩, inferInstance⟩ : Measure RPlus) =
            Real.toNNReal (n : ℝ) • Q n ⟨j, hj_lt⟩ := by
        change Real.toNNReal (rowSum c n / c n ⟨j, hj_lt⟩) • Q n ⟨j, hj_lt⟩ = _
        have hr : rowSum c n / c n ⟨j, hj_lt⟩ = (n : ℝ) := by
          change rowSum (arrayWeights (fun _ ↦ 1)) n / 1 = (n : ℝ)
          rw [rowSum_ones, div_one]
        rw [hr]
      rw [hscaled, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ hn_posR.le]
      have hQ_eq : Q n ⟨j, hj_lt⟩ = ENNReal.ofReal ((n : ℝ)⁻¹) • β₀ +
          ENNReal.ofReal (1 - (n : ℝ)⁻¹) • βn n := by
        change (Q_prob n ⟨j, hj_lt⟩ : Measure RPlus) = _
        dsimp [Q_prob]; rw [ite_eq_left hn_2]
      have hf_int0 : Integrable f β₀ :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hf_intn : Integrable f (βn n) :=
        f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      rw [hQ_eq, integral_add_measure (hf_int0.smul_measure ENNReal.ofReal_ne_top)
        (hf_intn.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        h_int_βn, mul_zero, add_zero, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_posR.le),
        ← mul_assoc, mul_inv_cancel₀ hn_posR.ne', one_mul]
      rfl
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  refine ⟨Ω, inferInstance, P, hP_prob, X, hX_meas, hX_ind, Q, hQ_prob, hlaw, hQ_atomless, c, hc,
    lebesgueUnit, γ, lebesgueUnit_nullSingleton, hγ_fin, conditionH1_ones, hH2, ?_⟩
  rintro ⟨ν, hν⟩
  let U : ℕ → Set RPlus := fun k ↦ { y : RPlus | (RPlus.invToReal y : ℝ) < (k : ℝ) + 2 }
  have hU_open (k : ℕ) : IsOpen (U k) :=
    (isOpen_lt (continuous_subtype_val.comp RPlus.invToRealEquiv.continuous) continuous_const)
  have hU_mono : Monotone U := fun a b hab y hy ↦ by
    dsimp [U] at hy ⊢
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hU_union : (⋃ k : ℕ, U k) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, mem_ofPred_eq]
    obtain ⟨k, hk⟩ := exists_nat_gt (RPlus.invToReal y : ℝ)
    exact ⟨k, by linarith⟩
  have hν_tend : Tendsto (fun k ↦ (ν : Measure RPlus) (U k)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := (ν : Measure RPlus)) hU_mono
    rwa [hU_union, measure_univ] at h1
  have hlt1 : ENNReal.ofReal (1 - Real.exp (-2)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 (Real.exp_pos (-2)))
  obtain ⟨k, hk⟩ := (hν_tend.eventually_const_lt hlt1).exists
  have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (hU_open k)
  have h_upper : ∀ᶠ n : ℕ in atTop,
      ((if hn : 0 < n then
          ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
        else ν : ProbabilityMeasure RPlus) : Measure RPlus) (U k) ≤
        ENNReal.ofReal (1 - Real.exp (-2)) := by
    filter_upwards [eventually_ge_atTop (max (k + 2) 2)] with n hn
    have hk_le : k + 2 ≤ n := (le_max_left _ _).trans hn
    have hn_2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : 0 < n := by omega
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let Mf : Ω n → RPlus := fun ω ↦ maxFin hn_pos (fun j ↦ X n j ω)
    let P_obj : ProbabilityMeasure (Ω n) := ⟨P n, hP_prob n⟩
    have hMf_eq : Mf = maxFunctional ∘ empiricalPointProcess n X := by
      funext ω
      have h_sample : empiricalPointProcess n (empiricalSample (fun j ↦ X n j ω)) () =
          empiricalPointProcess n X ω := by
        ext1; simp only [toMeasure_empiricalPointProcess, empiricalSample_self]
      change maxFin hn_pos (fun j ↦ X n j ω) = maxFunctional (empiricalPointProcess n X ω)
      rw [← h_sample]
      exact (maxFunctional_empiricalPointProcess hn_pos).symm
    have hMf_meas : Measurable Mf := by
      rw [hMf_eq]
      exact measurable_maxFunctional.comp (measurable_empiricalPointProcess n (hX_meas n))
    have hmap_eq :
        ((if hn : 0 < n then
            ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
          else ν : ProbabilityMeasure RPlus) : Measure RPlus) = (P n).map Mf := by
      rw [dite_eq_left hn_pos]
      exact ProbabilityMeasure.toMeasure_map P_obj
    rw [hmap_eq, Measure.map_apply hMf_meas (hU_open k).measurableSet]
    let S : Set RPlus := { y : RPlus | (n : ℝ) ≤ (RPlus.invToReal y : ℝ) }
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const
        (continuous_subtype_val.comp RPlus.invToRealEquiv.continuous).measurable
    let E : Set (Ω n) := Set.univ.pi fun _ : Fin n ↦ S
    have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ hS_meas
    have hE_disj : Disjoint E (Mf ⁻¹' U k) := by
      rw [Set.disjoint_left]
      intro ω hωE hωU
      have h_all : ∀ j : Fin n, RPlus.invToReal (X n j ω) ≥ ⟨n, hn_posR.le⟩ :=
        fun j ↦ hωE j (Set.mem_univ j)
      have h_all_le : ∀ j : Fin n, X n j ω ≤ RPlus.ofReal (one_div_pos.mpr hn_posR) := by
        intro j
        rw [RPlus.le_iff_val_le]
        have h1 : (RPlus.invToReal (X n j ω) : ℝ) ≥ (n : ℝ) := h_all j
        change (X n j ω).val⁻¹.toReal ≥ (n : ℝ) at h1
        by_contra hgt
        push Not at hgt
        have hne_top : (X n j ω).val⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr (X n j ω).pos).ne
        have h_inv_lt : (X n j ω).val⁻¹ < (ENNReal.ofReal (1 / (n : ℝ)))⁻¹ :=
          ENNReal.inv_strictAnti hgt
        have h_toReal := (ENNReal.toReal_lt_toReal hne_top
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hn_posR))).ne).mpr
          h_inv_lt
        have heq_n : (ENNReal.ofReal (1 / (n : ℝ)))⁻¹.toReal = (n : ℝ) := by
          rw [← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr hn_posR),
            ENNReal.toReal_ofReal (by positivity), one_div, inv_inv]
        linarith
      have hmax_le : Mf ω ≤ RPlus.ofReal (one_div_pos.mpr hn_posR) :=
        (maxFin_le_iff hn_pos (fun j ↦ X n j ω) _).mpr h_all_le
      have hmem_inv : (RPlus.invToReal (Mf ω) : ℝ) ≥ (n : ℝ) := by
        have hx_val : (Mf ω).val ≤ ENNReal.ofReal (1 / (n : ℝ)) := hmax_le
        have hne_top : (Mf ω).val⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.mpr (Mf ω).pos).ne
        have h_inv_ge : (ENNReal.ofReal (1 / (n : ℝ)))⁻¹ ≤ (Mf ω).val⁻¹ :=
          ENNReal.inv_le_inv.mpr hx_val
        have h_toReal := (ENNReal.toReal_le_toReal
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hn_posR))).ne
          hne_top).mpr h_inv_ge
        have heq_n : (ENNReal.ofReal (1 / (n : ℝ)))⁻¹.toReal = (n : ℝ) := by
          rw [← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr hn_posR),
            ENNReal.toReal_ofReal (by positivity), one_div, inv_inv]
        exact heq_n ▸ h_toReal
      have hU_mem : (RPlus.invToReal (Mf ω) : ℝ) < (k : ℝ) + 2 := hωU
      have hk_cast : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hk_le
      linarith
    have hP_pre_le : P n (Mf ⁻¹' U k) ≤ 1 - P n E := by
      have hsub_compl : Mf ⁻¹' U k ⊆ Eᶜ := hE_disj.subset_compl_left
      calc P n (Mf ⁻¹' U k) ≤ P n (Eᶜ) := measure_mono hsub_compl
        _ = 1 - P n E := by rw [measure_compl hE_meas (measure_ne_top (P n) E), measure_univ]
    have hQ_S (j : Fin n) : Q n j S = ENNReal.ofReal (1 - (n : ℝ)⁻¹) := by
      have hβ₀_S : β₀ S = 0 := by
        dsimp [β₀]
        rw [Measure.map_apply measurable_toRPlus hS_meas,
          Measure.restrict_apply (measurable_toRPlus hS_meas)]
        have hemp : (toRPlus ⁻¹' S) ∩ Set.Icc (1 : ℝ) 2 = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hxS, hxIcc⟩
          have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hxIcc.1
          change (n : ℝ) ≤ (RPlus.invToReal (toRPlus x) : ℝ) at hxS
          rw [toRPlus_of_pos hx_pos, RPlus.invToReal_ofReal] at hxS
          have h_inv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxIcc.1
          have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2
          linarith
        rw [hemp, measure_empty]
      have hβn_S : βn n S = 1 := by
        dsimp [βn]
        rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_toRPlus hS_meas,
          Measure.restrict_apply (measurable_toRPlus hS_meas)]
        have hsub : Set.Icc (1 / (2 * (n : ℝ))) (1 / (n : ℝ)) ⊆ toRPlus ⁻¹' S := by
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
          change (n : ℝ) ≤ (RPlus.invToReal (toRPlus x) : ℝ)
          rw [toRPlus_of_pos hx_pos, RPlus.invToReal_ofReal]
          have h1 : (n : ℝ) = (1 / (n : ℝ))⁻¹ := by simp [one_div]
          rw [h1]
          exact inv_anti₀ hx_pos hx.2
        rw [Set.inter_eq_right.mpr hsub, Real.volume_Icc]
        have hmul : (2 * (n : ℝ)) * (1 / (n : ℝ) - 1 / (2 * (n : ℝ))) = 1 := by
          field_simp [hn_posR.ne']; ring
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (n : ℝ)), hmul, ENNReal.ofReal_one]
      have hQ_eq : Q n j = ENNReal.ofReal ((n : ℝ)⁻¹) • β₀ +
          ENNReal.ofReal (1 - (n : ℝ)⁻¹) • βn n := by
        change (Q_prob n j : Measure RPlus) = _
        dsimp [Q_prob]; rw [ite_eq_left hn_2]
      rw [hQ_eq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        hβ₀_S, hβn_S, mul_zero, zero_add, mul_one]
    have hPE : P n E = ENNReal.ofReal ((1 - (n : ℝ)⁻¹) ^ n) := by
      dsimp [P, E]
      rw [Measure.pi_pi]
      simp_rw [hQ_S, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1_nn : 0 ≤ 1 - (n : ℝ)⁻¹ := by
        have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2
        have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn_ge2
        linarith
      exact (ENNReal.ofReal_pow h1_nn n).symm
    have hPE_ge : ENNReal.ofReal (Real.exp (-2)) ≤ P n E := by
      rw [hPE]
      exact ENNReal.ofReal_le_ofReal (one_sub_inv_rpow_ge_exp_neg_two hn_2)
    have h_sub_le : 1 - P n E ≤ ENNReal.ofReal (1 - Real.exp (-2)) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos (-2)).le]
      exact tsub_le_tsub_left hPE_ge (ENNReal.ofReal 1)
    exact hP_pre_le.trans h_sub_le
  have hliminf_le : Filter.liminf (fun n ↦
      ((if hn : 0 < n then
          ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
        else ν : ProbabilityMeasure RPlus) : Measure RPlus) (U k)) atTop ≤
      ENNReal.ofReal (1 - Real.exp (-2)) := by
    calc Filter.liminf (fun n ↦
          ((if hn : 0 < n then
              ProbabilityMeasure.map ⟨P n, inferInstance⟩ (fun ω ↦ maxFin hn (fun j ↦ X n j ω))
            else ν : ProbabilityMeasure RPlus) : Measure RPlus) (U k)) atTop
        ≤ Filter.liminf (fun _ : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-2))) atTop :=
          Filter.liminf_le_liminf h_upper
      _ = ENNReal.ofReal (1 - Real.exp (-2)) := Filter.liminf_const _
  exact not_lt_of_ge (hliminf.trans hliminf_le) hk

end FiniteCorollary2Erratum

end Papers.arxiv_2503_02473

end
