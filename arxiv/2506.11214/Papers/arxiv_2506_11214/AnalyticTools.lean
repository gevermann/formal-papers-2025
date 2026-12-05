module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_11214.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Analytic, Series, Complexity-Inversion, Descent, and Taylor Tools

Self-contained proofs of the multilinear operator norm characterization, convex series-integral
comparison, complexity rate-inversion inequality, normalized-direction objective descent, and
higher-order Taylor gradient residual bound for `arXiv:2506.11214v2` (*Complexity of normalized
stochastic first-order methods with momentum under heavy-tailed noise*, Mathematics of Operations
Research, DOI `10.1287/moor.2025.1081`) under standard Lean axioms.

## Main declarations

- **Multilinear operator norm**:
  `Papers.arxiv_2506_11214.norm_continuousMultilinearMap_eq_sSup_unit`,
  `Papers.arxiv_2506_11214.isGreatest_continuousMultilinearMap_unit`.
- **Convex series-integral bounds (Lemma 2)**:
  `Papers.arxiv_2506_11214.intervalIntegrable_of_convexOn_Icc`,
  `Papers.arxiv_2506_11214.sum_Icc_le_intervalIntegral_of_convexOn`,
  `Papers.arxiv_2506_11214.sum_Icc_inv_rpow_one_le`,
  `Papers.arxiv_2506_11214.sum_Icc_inv_le`,
  `Papers.arxiv_2506_11214.sum_Icc_inv_rpow_ne_one_le`,
  `Papers.arxiv_2506_11214.sum_range_inv_add_one_le_two_log`,
  `Papers.arxiv_2506_11214.sum_range_inv_add_four_le_two_log`.
- **Complexity rate inversion & Young constant (Lemma 3)**:
  `Papers.arxiv_2506_11214.rpow_neg_mul_log_le`,
  `Papers.arxiv_2506_11214.rpow_neg_mul_log_le_of_one_le`,
  `Papers.arxiv_2506_11214.one_le_young_alpha_const`.
- **Normalized-direction descent (Lemma 4)**:
  `Papers.arxiv_2506_11214.BasicAssumption.apply_sub_normalizedDir_le`.
- **Higher-order Taylor gradient residual bound (Lemma 5)**:
  `Papers.arxiv_2506_11214.HighOrderSmoothAssumption.norm_taylorGradResidual_le`.

## References

Read against `main.tex` (`arXiv:2506.11214v2`):
- Section 2 (`\label{def:pnorm}`, lines 199–201):
  `norm_continuousMultilinearMap_eq_sSup_unit`, `isGreatest_continuousMultilinearMap_unit`.
- Section 5.1, Lemma 2 (`\label{upbd:series-ka}`, lines 763–781):
  `intervalIntegrable_of_convexOn_Icc`, `sum_Icc_le_intervalIntegral_of_convexOn`,
  `sum_Icc_inv_rpow_one_le`, `sum_Icc_inv_le`, `sum_Icc_inv_rpow_ne_one_le`,
  `sum_range_inv_add_one_le_two_log`, `sum_range_inv_add_four_le_two_log`.
- Section 5.1, Lemma 3 (`\label{lem:rate-complexity}`, lines 785–799):
  `rpow_neg_mul_log_le`, `rpow_neg_mul_log_le_of_one_le`, `one_le_young_alpha_const`.
- Section 5.1, Lemma 4 (`\label{lem:ppt-desc}`, lines 804–821):
  `BasicAssumption.apply_sub_normalizedDir_le`.
- Section 5.1, Lemma 5 (`\label{lem:grad-desc-near-high}`, lines 825–853; self-contained proof
  in `v2`):
  `HighOrderSmoothAssumption.norm_taylorGradResidual_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset MeasureTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

/-! ### Multilinear operator norm over the unit ball -/

/-- For `p ≥ 1`, the operator norm of a real-valued `p`-linear form `T` on `ℝⁿ` equals the
supremum of `T(h₁, …, hₚ)` (without absolute values) over unit-ball tuples `‖hᵢ‖ ≤ 1`. -/
theorem norm_continuousMultilinearMap_eq_sSup_unit {n p : ℕ} (hp : 1 ≤ p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    ‖T‖ = sSup { r : ℝ | ∃ h : Fin p → EuclideanSpace ℝ (Fin n), (∀ i, ‖h i‖ ≤ 1) ∧ r = T h } := by
  set S : Set ℝ :=
    { r : ℝ | ∃ h : Fin p → EuclideanSpace ℝ (Fin n), (∀ i, ‖h i‖ ≤ 1) ∧ r = T h }
  have i₀ : Fin p := ⟨0, by omega⟩
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨0, fun _ ↦ by simp, ?_⟩
    exact (T.map_coord_zero i₀ rfl).symm
  have hS_bdd : BddAbove S := by
    refine ⟨‖T‖, ?_⟩
    rintro r ⟨h, hh, rfl⟩
    calc
      T h ≤ |T h| := le_abs_self (T h)
      _ = ‖T h‖ := (Real.norm_eq_abs (T h)).symm
      _ ≤ ‖T‖ * ∏ _i : Fin p, (1 : ℝ) := T.le_opNorm_mul_prod_of_le hh
      _ = ‖T‖ := by simp
  apply le_antisymm
  · refine T.opNorm_le_bound (le_csSup hS_bdd h0_mem) fun m ↦ ?_
    by_cases hzero : ∃ i, m i = 0
    · obtain ⟨i, hi⟩ := hzero
      rw [T.map_coord_zero i hi, norm_zero,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · push Not at hzero
      let u : Fin p → EuclideanSpace ℝ (Fin n) := fun i ↦ ‖m i‖⁻¹ • m i
      have hu_norm : ∀ i, ‖u i‖ ≤ 1 := by
        intro i
        have hpos : 0 < ‖m i‖ := norm_pos_iff.mpr (hzero i)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hm_eq : m = fun i ↦ ‖m i‖ • u i := by
        ext i j
        have hpos : 0 < ‖m i‖ := norm_pos_iff.mpr (hzero i)
        simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
      have habs_mem : |T u| ∈ S := by
        rcases le_or_gt 0 (T u) with hTu | hTu
        · exact ⟨u, hu_norm, abs_of_nonneg hTu⟩
        · let u' : Fin p → EuclideanSpace ℝ (Fin n) := Function.update u i₀ (-u i₀)
          have hu'_norm : ∀ i, ‖u' i‖ ≤ 1 := by
            intro i
            by_cases hi : i = i₀
            · subst hi; simpa [u'] using hu_norm i
            · simpa [u', hi] using hu_norm i
          have hu'_val : T u' = -T u := by
            have hupd : u' = Function.update u i₀ ((-1 : ℝ) • u i₀) := by simp [u']
            rw [hupd, T.map_update_smul, Function.update_eq_self]
            ring
          exact ⟨u', hu'_norm, by rw [abs_of_neg hTu, hu'_val]⟩
      have habs_le : |T u| ≤ sSup S := le_csSup hS_bdd habs_mem
      have hprod_nonneg : 0 ≤ ∏ i, ‖m i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (m i)
      calc
        ‖T m‖ = |(∏ i, ‖m i‖) * T u| := by
          conv_lhs => rw [hm_eq]
          rw [T.map_smul_univ, Real.norm_eq_abs, smul_eq_mul]
        _ = (∏ i, ‖m i‖) * |T u| := by rw [abs_mul, abs_of_nonneg hprod_nonneg]
        _ ≤ sSup S * ∏ i, ‖m i‖ := by
          rw [mul_comm (sSup S)]
          exact mul_le_mul_of_nonneg_left habs_le hprod_nonneg
  · refine csSup_le ⟨0, h0_mem⟩ ?_
    rintro r ⟨h, hh, rfl⟩
    calc
      T h ≤ |T h| := le_abs_self (T h)
      _ = ‖T h‖ := (Real.norm_eq_abs (T h)).symm
      _ ≤ ‖T‖ * ∏ _i : Fin p, (1 : ℝ) := T.le_opNorm_mul_prod_of_le hh
      _ = ‖T‖ := by simp

/-- For `p ≥ 1`, the operator norm `‖T‖` is attained as the maximum of `T(h₁, …, hₚ)` over
unit-ball tuples `‖hᵢ‖ ≤ 1` in `ℝⁿ`. -/
theorem isGreatest_continuousMultilinearMap_unit {n p : ℕ} (hp : 1 ≤ p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ) :
    IsGreatest
      { r : ℝ | ∃ h : Fin p → EuclideanSpace ℝ (Fin n), (∀ i, ‖h i‖ ≤ 1) ∧ r = T h } ‖T‖ := by
  let K : Set (Fin p → EuclideanSpace ℝ (Fin n)) :=
    Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK_compact : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK_nonempty : K.Nonempty := ⟨0, fun _ _ ↦ by simp⟩
  have himg_eq :
      T '' K = { r : ℝ | ∃ h : Fin p → EuclideanSpace ℝ (Fin n), (∀ i, ‖h i‖ ≤ 1) ∧ r = T h } := by
    ext r
    simp [K, eq_comm]
  rw [← himg_eq, norm_continuousMultilinearMap_eq_sSup_unit hp T, ← himg_eq]
  have hT_compact : IsCompact (T '' K) := hK_compact.image T.cont
  exact ⟨hT_compact.sSup_mem (hK_nonempty.image T), fun x hx ↦ le_csSup hT_compact.bddAbove hx⟩

/-! ### Convex series-integral bounds and shifted harmonic sums -/

/-- A real function convex on a closed interval `[c, d]` with `c < d` is bounded on `(c, d)`. -/
private theorem bdd_on_Ioo_of_convexOn_Icc {c d : ℝ} (hcd : c < d) {ζ : ℝ → ℝ}
    (hζ : ConvexOn ℝ (Set.Icc c d) ζ) : ∃ M : ℝ, ∀ x ∈ Set.Ioo c d, ‖ζ x‖ ≤ M := by
  let m : ℝ := (c + d) / 2
  have hc_mem : c ∈ Set.Icc c d := ⟨le_rfl, hcd.le⟩
  have hd_mem : d ∈ Set.Icc c d := ⟨hcd.le, le_rfl⟩
  let U : ℝ := max (ζ c) (ζ d)
  let L : ℝ := ζ m - |ζ m - ζ c| - |ζ m - ζ d|
  have hsec : ∀ {x e : ℝ}, x ∈ Set.Icc c d → e ∈ Set.Icc c d → x ≠ e → e - m ≠ 0 →
      0 ≤ (m - x) / (e - m) → (m - x) / (e - m) ≤ 1 → ζ m - |ζ m - ζ e| ≤ ζ x := by
    intro x e hx_m he_m hne hem ht₀ ht₁
    let t : ℝ := (m - x) / (e - m)
    have h1t : 0 < 1 + t := by change 0 ≤ t at ht₀; linarith
    have hw_sum : 1 / (1 + t) + t / (1 + t) = 1 := by field_simp
    have hxe : e - m + (m - x) ≠ 0 := fun h0 ↦ hne (by linarith)
    have hm_comb : (1 / (1 + t)) • x + (t / (1 + t)) • e = m := by
      simp only [smul_eq_mul, t]; field_simp; ring
    have hconv := hζ.2 hx_m he_m (by positivity) (div_nonneg ht₀ h1t.le) hw_sum
    rw [hm_comb] at hconv; simp only [smul_eq_mul] at hconv
    have hmul : (1 + t) * ζ m ≤ ζ x + t * ζ e := by
      calc (1 + t) * ζ m ≤ (1 + t) * (1 / (1 + t) * ζ x + t / (1 + t) * ζ e) :=
            mul_le_mul_of_nonneg_left hconv h1t.le
        _ = ζ x + t * ζ e := by field_simp
    have habs : t * (ζ e - ζ m) ≤ |ζ m - ζ e| := by
      calc t * (ζ e - ζ m) ≤ t * |ζ e - ζ m| := mul_le_mul_of_nonneg_left (le_abs_self _) ht₀
        _ ≤ 1 * |ζ e - ζ m| := mul_le_mul_of_nonneg_right ht₁ (abs_nonneg _)
        _ = |ζ m - ζ e| := by rw [one_mul, abs_sub_comm]
    linarith
  refine ⟨max |L| |U|, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Set.Icc c d := ⟨hx.1.le, hx.2.le⟩
  have hupper : ζ x ≤ U := by
    have hsub : 0 < d - c := sub_pos.mpr hcd
    have hw₁ : 0 ≤ (d - x) / (d - c) := div_nonneg (sub_nonneg.mpr hx.2.le) hsub.le
    have hw₂ : 0 ≤ (x - c) / (d - c) := div_nonneg (sub_nonneg.mpr hx.1.le) hsub.le
    have hw_sum : (d - x) / (d - c) + (x - c) / (d - c) = 1 := by field_simp; ring
    have hx_comb : ((d - x) / (d - c)) • c + ((x - c) / (d - c)) • d = x := by
      simp only [smul_eq_mul]; field_simp; ring
    have hconv := hζ.2 hc_mem hd_mem hw₁ hw₂ hw_sum
    rw [hx_comb] at hconv; simp only [smul_eq_mul] at hconv
    have hcU : ζ c ≤ U := le_max_left _ _
    have hdU : ζ d ≤ U := le_max_right _ _
    calc ζ x ≤ (d - x) / (d - c) * ζ c + (x - c) / (d - c) * ζ d := hconv
      _ ≤ (d - x) / (d - c) * U + (x - c) / (d - c) * U := by gcongr
      _ = U := by rw [← add_mul, hw_sum, one_mul]
  have hlower : L ≤ ζ x := by
    rcases le_total x m with hxm | hmx
    · have hdm : 0 < d - m := by dsimp [m]; linarith
      have hs := hsec hx_mem hd_mem hx.2.ne hdm.ne'
        (div_nonneg (sub_nonneg.mpr hxm) hdm.le)
        ((div_le_one hdm).mpr (by dsimp [m]; linarith [hx.1]))
      dsimp [L]; linarith [abs_nonneg (ζ m - ζ c)]
    · have hcm : c - m < 0 := by dsimp [m]; linarith
      have ht₀ : 0 ≤ (m - x) / (c - m) := div_nonneg_of_nonpos (by linarith) hcm.le
      have ht₁ : (m - x) / (c - m) ≤ 1 :=
        (div_le_one_of_neg hcm).mpr (by dsimp [m]; linarith [hx.2])
      have hs := hsec hx_mem hc_mem hx.1.ne' hcm.ne ht₀ ht₁
      dsimp [L]; linarith [abs_nonneg (ζ m - ζ d)]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le L, le_max_left |L| |U|],
    by linarith [le_abs_self U, le_max_right |L| |U|]⟩

/-- Any function convex on `[c, d]` with `c < d` is interval integrable on `[c, d]`. -/
private theorem intervalIntegrable_of_convexOn {c d : ℝ} (hcd : c < d) {ζ : ℝ → ℝ}
    (hζ : ConvexOn ℝ (Set.Icc c d) ζ) : IntervalIntegrable ζ volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le]
  have hcont : ContinuousOn ζ (Set.Ioo c d) := by
    simpa [interior_Icc] using hζ.continuousOn_interior
  obtain ⟨M, hM⟩ := bdd_on_Ioo_of_convexOn_Icc hcd hζ
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioo c d) volume := by
    simp [integrableOn_const_iff]
  exact hconst.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hM))

/-- Any function convex on `[a - 1/2, b + 1/2]` for integers `a ≤ b` is interval integrable on
`[a - 1/2, b + 1/2]` without auxiliary measurability or integrability assumptions. -/
theorem intervalIntegrable_of_convexOn_Icc {a b : ℤ} (hab : a ≤ b) {ζ : ℝ → ℝ}
    (hζ : ConvexOn ℝ (Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)) ζ) :
    IntervalIntegrable ζ volume ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) := by
  have hab' : (a : ℝ) ≤ (b : ℝ) := Int.cast_le.mpr hab
  exact intervalIntegrable_of_convexOn (by linarith) hζ

/-- Midpoint integral lower bound `ζ(r) ≤ ∫_{r - 1/2}^{r + 1/2} ζ(τ) dτ` on a unit interval. -/
private theorem le_intervalIntegral_unit_of_convexOn {r : ℝ} {ζ : ℝ → ℝ}
    (hζ : ConvexOn ℝ (Set.Icc (r - 1 / 2) (r + 1 / 2)) ζ) :
    ζ r ≤ ∫ τ in (r - 1 / 2)..(r + 1 / 2), ζ τ := by
  have hint : IntervalIntegrable ζ volume (r - 1 / 2) (r + 1 / 2) :=
    intervalIntegrable_of_convexOn (by linarith) hζ
  have hint_add : IntervalIntegrable (fun u : ℝ ↦ ζ (r + u)) volume (-(1 / 2 : ℝ)) (1 / 2) := by
    convert hint.comp_add_left r using 2 <;> ring
  have hint_sub : IntervalIntegrable (fun u : ℝ ↦ ζ (r - u)) volume (-(1 / 2 : ℝ)) (1 / 2) := by
    convert (hint.comp_sub_left r).symm using 2 <;> ring
  have hpoint : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 2 * ζ r ≤ ζ (r + u) + ζ (r - u) := by
    intro u hu
    have hmem1 : r + u ∈ Set.Icc (r - 1 / 2) (r + 1 / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmem2 : r - u ∈ Set.Icc (r - 1 / 2) (r + 1 / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hw0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hw1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hmid := hζ.2 hmem1 hmem2 hw0 hw0 hw1
    have hcomb : (1 / 2 : ℝ) • (r + u) + (1 / 2 : ℝ) • (r - u) = r := by
      simp only [smul_eq_mul]; ring
    rw [hcomb] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  have hmono :
      (∫ _u in (-(1 / 2 : ℝ))..(1 / 2), 2 * ζ r) ≤
        ∫ u in (-(1 / 2 : ℝ))..(1 / 2), (ζ (r + u) + ζ (r - u)) :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hint_add.add hint_sub) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hint_add hint_sub,
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left] at hmono
  have ha1 : r + -(1 / 2 : ℝ) = r - 1 / 2 := by ring
  have hb2 : r - -(1 / 2 : ℝ) = r + 1 / 2 := by ring
  rw [ha1, hb2] at hmono
  simp only [smul_eq_mul] at hmono
  linarith

/-- For any integers `a ≤ b` and any function `ζ` convex on `[a - 1/2, b + 1/2]`,
`∑_{r=a}^b ζ(r) ≤ ∫_{a - 1/2}^{b + 1/2} ζ(τ) dτ`. -/
theorem sum_Icc_le_intervalIntegral_of_convexOn {a b : ℤ} (hab : a ≤ b) {ζ : ℝ → ℝ}
    (hζ : ConvexOn ℝ (Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)) ζ) :
    ∑ r ∈ Finset.Icc a b, ζ (r : ℝ) ≤ ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), ζ τ := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton] at hζ ⊢
    exact le_intervalIntegral_unit_of_convexOn hζ
  | succ m ih =>
    set k : ℤ := a + m
    have hak : a ≤ k := by omega
    have hk1 : a + ↑(m + 1) = k + 1 := by omega
    rw [hk1] at hζ ⊢
    have hk_cast : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    have hsub1 :
        Set.Icc ((a : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ⊆
          Set.Icc ((a : ℝ) - 1 / 2) (((k + 1 : ℤ) : ℝ) + 1 / 2) := by
      intro x hx
      exact ⟨hx.1, hx.2.trans (by rw [hk_cast]; linarith)⟩
    have hsub2 :
        Set.Icc (((k + 1 : ℤ) : ℝ) - 1 / 2) (((k + 1 : ℤ) : ℝ) + 1 / 2) ⊆
          Set.Icc ((a : ℝ) - 1 / 2) (((k + 1 : ℤ) : ℝ) + 1 / 2) := by
      have hak' : (a : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hak
      intro x hx
      exact ⟨le_trans (by rw [hk_cast]; linarith) hx.1, hx.2⟩
    have hζ1 : ConvexOn ℝ (Set.Icc ((a : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) ζ :=
      hζ.subset hsub1 (convex_Icc _ _)
    have hζ2 : ConvexOn ℝ (Set.Icc (((k + 1 : ℤ) : ℝ) - 1 / 2) (((k + 1 : ℤ) : ℝ) + 1 / 2)) ζ :=
      hζ.subset hsub2 (convex_Icc _ _)
    have hint1 : IntervalIntegrable ζ volume ((a : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
      intervalIntegrable_of_convexOn_Icc hak hζ1
    have hmid_eq : ((k + 1 : ℤ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by rw [hk_cast]; ring
    have hint2 : IntervalIntegrable ζ volume ((k : ℝ) + 1 / 2) (((k + 1 : ℤ) : ℝ) + 1 / 2) := by
      rw [← hmid_eq]
      exact intervalIntegrable_of_convexOn (by linarith) hζ2
    have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : k + 1 ∉ Finset.Icc a k := by simp
    rw [hIcc, Finset.sum_insert hnot_mem, add_comm]
    calc
      (∑ r ∈ Finset.Icc a k, ζ (r : ℝ)) + ζ ((k + 1 : ℤ) : ℝ)
        ≤ (∫ τ in ((a : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ζ τ) +
            ∫ τ in (((k + 1 : ℤ) : ℝ) - 1 / 2)..(((k + 1 : ℤ) : ℝ) + 1 / 2), ζ τ :=
        add_le_add (ih hak hζ1) (le_intervalIntegral_unit_of_convexOn hζ2)
      _ = (∫ τ in ((a : ℝ) - 1 / 2)..((k : ℝ) + 1 / 2), ζ τ) +
            ∫ τ in ((k : ℝ) + 1 / 2)..(((k + 1 : ℤ) : ℝ) + 1 / 2), ζ τ := by
        rw [hmid_eq]
      _ = ∫ τ in ((a : ℝ) - 1 / 2)..(((k + 1 : ℤ) : ℝ) + 1 / 2), ζ τ :=
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- Convexity of `τ ↦ 1 / τ^β` on `(0, ∞)` for `β ≥ 0`. -/
private theorem convexOn_Ioi_one_div_rpow {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (Set.Ioi 0) (fun τ : ℝ ↦ 1 / τ ^ β) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hxy0 : 0 < a • x + b • y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hy0
    · have h1 : 0 < a * x := mul_pos ha' hx0
      have h2 : 0 ≤ b * y := mul_nonneg hb hy0.le
      simp only [smul_eq_mul]
      linarith
  have hlog_conc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hlin : -β * Real.log (a • x + b • y) ≤ a * (-β * Real.log x) + b * (-β * Real.log y) := by
    have := mul_le_mul_of_nonneg_left hlog_conc hβ
    simp only [smul_eq_mul] at this ⊢
    linarith
  have hexp1 :
      Real.exp (-β * Real.log (a • x + b • y)) ≤
        Real.exp (a * (-β * Real.log x) + b * (-β * Real.log y)) :=
    Real.exp_le_exp.mpr hlin
  have hexp2 :
      Real.exp (a * (-β * Real.log x) + b * (-β * Real.log y)) ≤
        a • Real.exp (-β * Real.log x) + b • Real.exp (-β * Real.log y) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hrew : ∀ z : ℝ, 0 < z → Real.exp (-β * Real.log z) = 1 / z ^ β := by
    intro z hz
    rw [one_div, ← Real.rpow_neg hz.le, Real.rpow_def_of_pos hz, mul_comm]
  dsimp only
  rw [← hrew _ hxy0, ← hrew _ hx0, ← hrew _ hy0]
  exact hexp1.trans hexp2

/-- Reindexing `∑_{r ∈ Finset.Icc a b} g r` from `ℕ` to `ℤ`. -/
private theorem sum_Icc_nat_eq_sum_Icc_int {a b : ℕ} (g : ℝ → ℝ) :
    ∑ r ∈ Finset.Icc a b, g (r : ℝ) = ∑ r ∈ Finset.Icc (a : ℤ) (b : ℤ), g (r : ℝ) := by
  refine Finset.sum_nbij (fun r : ℕ ↦ (r : ℤ)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    exact ⟨Int.ofNat_le.mpr hr.1, Int.ofNat_le.mpr hr.2⟩
  · intro r₁ _ r₂ _ h
    exact Int.ofNat.inj h
  · intro r hr
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hr ⊢
    refine ⟨r.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg (by omega)⟩ <;> omega
  · intro r _
    simp

/-- Harmonic series integral upper bound `∑_{r=a}^b 1 / r ≤ ln(b + 1/2) - ln(a - 1/2)` for
positive integers `1 ≤ a ≤ b`. -/
theorem sum_Icc_inv_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ Finset.Icc a b, (1 : ℝ) / (r : ℝ) ≤
      Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) - 1 / 2) := by
  have ha_pos : 0 < (a : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
    linarith
  have hb_pos : 0 < (b : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hsub : Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) ⊆ Set.Ioi 0 := by
    intro x hx
    exact lt_of_lt_of_le ha_pos hx.1
  have hconv : ConvexOn ℝ (Set.Icc (((a : ℤ) : ℝ) - 1 / 2) (((b : ℤ) : ℝ) + 1 / 2))
      (fun τ : ℝ ↦ 1 / τ) := by
    have hc := (convexOn_Ioi_one_div_rpow (β := 1) zero_le_one).subset hsub (convex_Icc _ _)
    simpa using hc
  rw [sum_Icc_nat_eq_sum_Icc_int (fun τ ↦ 1 / τ)]
  calc
    ∑ r ∈ Finset.Icc (a : ℤ) (b : ℤ), (1 : ℝ) / (r : ℝ)
      ≤ ∫ τ in (((a : ℤ) : ℝ) - 1 / 2)..(((b : ℤ) : ℝ) + 1 / 2), (1 : ℝ) / τ :=
      sum_Icc_le_intervalIntegral_of_convexOn (Int.ofNat_le.mpr hab) hconv
    _ = ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), (1 : ℝ) / τ := by simp
    _ = Real.log (((b : ℝ) + 1 / 2) / ((a : ℝ) - 1 / 2)) :=
      integral_one_div_of_pos ha_pos hb_pos
    _ = Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) - 1 / 2) :=
      Real.log_div hb_pos.ne' ha_pos.ne'

/-- `β = 1` branch `∑_{r=a}^b 1 / r^1 ≤ ln(b + 1/2) - ln(a - 1/2)` for `1 ≤ a ≤ b`. -/
theorem sum_Icc_inv_rpow_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ Finset.Icc a b, (1 : ℝ) / (r : ℝ) ^ (1 : ℝ) ≤
      Real.log ((b : ℝ) + 1 / 2) - Real.log ((a : ℝ) - 1 / 2) := by
  simpa using sum_Icc_inv_le ha hab

/-- `β ∈ (0, 1) ∪ (1, ∞)` branch
`∑_{r=a}^b 1 / r^β ≤ (1 / (1 - β)) ((b + 1/2)^{1 - β} - (a - 1/2)^{1 - β})` for `1 ≤ a ≤ b`. -/
theorem sum_Icc_inv_rpow_ne_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1) :
    ∑ r ∈ Finset.Icc a b, (1 : ℝ) / (r : ℝ) ^ β ≤
      (1 / (1 - β)) * (((b : ℝ) + 1 / 2) ^ (1 - β) - ((a : ℝ) - 1 / 2) ^ (1 - β)) := by
  have hβ_pos : 0 < β := by
    rcases hβ with h1 | h2
    · exact h1.1
    · exact lt_trans zero_lt_one h2
  have hβ_ne : β ≠ 1 := by
    rcases hβ with h1 | h2
    · exact h1.2.ne
    · exact h2.ne'
  have ha_pos : 0 < (a : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
    linarith
  have hab_le : (a : ℝ) - 1 / 2 ≤ (b : ℝ) + 1 / 2 := by
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have hsub : Set.Icc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) ⊆ Set.Ioi 0 :=
    fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hconv : ConvexOn ℝ (Set.Icc (((a : ℤ) : ℝ) - 1 / 2) (((b : ℤ) : ℝ) + 1 / 2))
      (fun τ : ℝ ↦ 1 / τ ^ β) := by
    simpa using (convexOn_Ioi_one_div_rpow hβ_pos.le).subset hsub (convex_Icc _ _)
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc ((a : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2) := by
    rw [Set.uIcc_of_le hab_le]
    intro h0
    linarith [h0.1]
  have hcongr :
      (∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), (1 : ℝ) / τ ^ β) =
        ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), τ ^ (-β) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hab_le] at hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le ha_pos hτ.1
    rw [one_div, Real.rpow_neg hτ_pos.le]
  rw [sum_Icc_nat_eq_sum_Icc_int (fun τ ↦ 1 / τ ^ β)]
  calc
    ∑ r ∈ Finset.Icc (a : ℤ) (b : ℤ), (1 : ℝ) / (r : ℝ) ^ β
      ≤ ∫ τ in (((a : ℤ) : ℝ) - 1 / 2)..(((b : ℤ) : ℝ) + 1 / 2), (1 : ℝ) / τ ^ β :=
      sum_Icc_le_intervalIntegral_of_convexOn (Int.ofNat_le.mpr hab) hconv
    _ = ∫ τ in ((a : ℝ) - 1 / 2)..((b : ℝ) + 1 / 2), τ ^ (-β) := by
      simpa using hcongr
    _ = (((b : ℝ) + 1 / 2) ^ (-β + 1) - ((a : ℝ) - 1 / 2) ^ (-β + 1)) / (-β + 1) :=
      integral_rpow (Or.inr ⟨by intro h; apply hβ_ne; linarith, h0_not_mem⟩)
    _ = (1 / (1 - β)) * (((b : ℝ) + 1 / 2) ^ (1 - β) - ((a : ℝ) - 1 / 2) ^ (1 - β)) := by
      have hexp : -β + 1 = 1 - β := by ring
      rw [hexp]
      ring

/-- Shifted harmonic bound `∑_{k=0}^{K-1} 1 / (k + 1) ≤ 2 ln K` for `K ≥ 3`. -/
theorem sum_range_inv_add_one_le_two_log {K : ℕ} (hK : 3 ≤ K) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ≤ 2 * Real.log (K : ℝ) := by
  have hbij :
      ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) =
        ∑ r ∈ Finset.Icc 1 K, (1 : ℝ) / (r : ℝ) := by
    refine Finset.sum_nbij (fun k : ℕ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      dsimp only at h
      omega
    · intro r hr
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hr ⊢
      exact ⟨r - 1, by omega, by omega⟩
    · intro k _
      push_cast
      rfl
  have hK_real : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : 0 < (K : ℝ) := by linarith
  rw [hbij]
  calc
    ∑ r ∈ Finset.Icc 1 K, (1 : ℝ) / (r : ℝ)
      ≤ Real.log ((K : ℝ) + 1 / 2) - Real.log ((1 : ℝ) - 1 / 2) := by
      simpa using sum_Icc_inv_le (a := 1) (b := K) le_rfl (by omega)
    _ = Real.log (((K : ℝ) + 1 / 2) / (1 / 2)) := by
      have hnum : (K : ℝ) + 1 / 2 ≠ 0 := by positivity
      have hden : (1 / 2 : ℝ) ≠ 0 := by norm_num
      norm_num [← Real.log_div hnum hden]
    _ = Real.log (2 * (K : ℝ) + 1) := by congr 1; ring
    _ ≤ Real.log ((K : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log (K : ℝ) := by rw [Real.log_pow]; norm_num

/-- Shifted harmonic bound `∑_{k=0}^{K-1} 1 / (k + 4) ≤ 2 ln K` for `K ≥ 5`. -/
theorem sum_range_inv_add_four_le_two_log {K : ℕ} (hK : 5 ≤ K) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 4) ≤ 2 * Real.log (K : ℝ) := by
  calc
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 4)
      ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    _ ≤ 2 * Real.log (K : ℝ) := sum_range_inv_add_one_le_two_log (by omega)

/-! ### Complexity rate inversion and Young's constant -/

/-- Antitonicity of `τ ↦ τ^{-β} ln τ` on `[e^{1/β}, ∞)` for `β > 0`. -/
private theorem antitoneOn_rpow_neg_mul_log {β : ℝ} (hβ : 0 < β) :
    AntitoneOn (fun τ : ℝ ↦ τ ^ (-β) * Real.log τ) (Set.Ici (Real.exp (1 / β))) := by
  intro τ₁ hτ₁ τ₂ hτ₂ h12
  have hexp_pos : 0 < Real.exp (1 / β) := Real.exp_pos _
  have hτ₁_pos : 0 < τ₁ := lt_of_lt_of_le hexp_pos hτ₁
  have hτ₂_pos : 0 < τ₂ := lt_of_lt_of_le hτ₁_pos h12
  have hlog₁ : 1 ≤ β * Real.log τ₁ := by
    have hlog_ge : 1 / β ≤ Real.log τ₁ := by
      rw [← Real.log_exp (1 / β)]
      exact Real.log_le_log hexp_pos hτ₁
    have := mul_le_mul_of_nonneg_left hlog_ge hβ.le
    rwa [mul_one_div_cancel hβ.ne'] at this
  let r : ℝ := (τ₂ / τ₁) ^ β
  have hr_ge : 1 ≤ r := by
    dsimp [r]
    exact Real.one_le_rpow ((one_le_div hτ₁_pos).mpr h12) hβ.le
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
  have hlog_r : β * (Real.log τ₂ - Real.log τ₁) ≤ r - 1 := by
    calc
      β * (Real.log τ₂ - Real.log τ₁)
        = β * Real.log (τ₂ / τ₁) := by rw [Real.log_div hτ₂_pos.ne' hτ₁_pos.ne']
      _ = Real.log r := by rw [← Real.log_rpow (div_pos hτ₂_pos hτ₁_pos)]
      _ ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hprod : r - 1 ≤ (r - 1) * (β * Real.log τ₁) :=
    le_mul_of_one_le_right (sub_nonneg.mpr hr_ge) hlog₁
  have hcomb : β * Real.log τ₂ ≤ r * (β * Real.log τ₁) := by linarith
  have hlog₂_le : Real.log τ₂ ≤ r * Real.log τ₁ := by
    have hmul : β * Real.log τ₂ ≤ β * (r * Real.log τ₁) := by linarith
    exact le_of_mul_le_mul_left hmul hβ
  have hmul := mul_le_mul_of_nonneg_left hlog₂_le (Real.rpow_nonneg hτ₂_pos.le (-β))
  calc
    τ₂ ^ (-β) * Real.log τ₂ ≤ τ₂ ^ (-β) * (r * Real.log τ₁) := hmul
    _ = (τ₂ ^ (-β) * (τ₂ ^ β / τ₁ ^ β)) * Real.log τ₁ := by
      dsimp [r]
      rw [Real.div_rpow hτ₂_pos.le hτ₁_pos.le, mul_assoc]
    _ = τ₁ ^ (-β) * Real.log τ₁ := by
      have hcancel : τ₂ ^ (-β) * τ₂ ^ β = 1 := by
        rw [← Real.rpow_add hτ₂_pos, neg_add_cancel, Real.rpow_zero]
      rw [mul_div_assoc', hcancel, one_div, ← Real.rpow_neg hτ₁_pos.le]

/-- Complexity rate-inversion bound: for `β ∈ (0, 1)`, `u ∈ (0, e⁻¹)`, and
`v ≥ (u⁻¹ ln(1 / u))^{1/β}`, one has `v^{-β} ln v ≤ 2 u / β`. -/
theorem rpow_neg_mul_log_le {β u v : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hu₀ : 0 < u) (hu₁ : u < Real.exp (-1))
    (hv : (u⁻¹ * Real.log (1 / u)) ^ (1 / β) ≤ v) :
    v ^ (-β) * Real.log v ≤ 2 * u / β := by
  have h1_div_β : 1 < 1 / β := (one_lt_div hβ₀).mpr hβ₁
  have hexp_lt : Real.exp 1 < Real.exp (1 / β) := Real.exp_lt_exp.mpr h1_div_β
  have hinv_u_gt : Real.exp 1 < 1 / u := by
    have hlt := one_div_lt_one_div_of_lt hu₀ hu₁
    rwa [one_div, Real.exp_neg, inv_inv] at hlt
  have hlog_gt_one : 1 < Real.log (1 / u) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (1 / u) := Real.log_lt_log (Real.exp_pos 1) hinv_u_gt
  have hlog_pos : 0 < Real.log (1 / u) := lt_trans zero_lt_one hlog_gt_one
  have hbase_gt : Real.exp 1 < u⁻¹ * Real.log (1 / u) := by
    have hu_inv : Real.exp 1 < u⁻¹ := by simpa [one_div] using hinv_u_gt
    calc
      Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
      _ < u⁻¹ * Real.log (1 / u) :=
        mul_lt_mul'' hu_inv hlog_gt_one (Real.exp_pos 1).le zero_le_one
  have hbase_pos : 0 < u⁻¹ * Real.log (1 / u) := lt_trans (Real.exp_pos 1) hbase_gt
  let v₀ : ℝ := (u⁻¹ * Real.log (1 / u)) ^ (1 / β)
  have hv₀_gt : Real.exp (1 / β) < v₀ := by
    have hexp_rpow : (Real.exp 1) ^ (1 / β) = Real.exp (1 / β) := by
      rw [← Real.exp_mul, one_mul]
    rw [← hexp_rpow]
    exact Real.rpow_lt_rpow (Real.exp_pos 1).le hbase_gt (lt_trans zero_lt_one h1_div_β)
  have hv_gt_exp1 : Real.exp 1 < v := lt_trans hexp_lt (lt_of_lt_of_le hv₀_gt hv)
  have hv₀_mem : v₀ ∈ Set.Ici (Real.exp (1 / β)) := hv₀_gt.le
  have hv_mem : v ∈ Set.Ici (Real.exp (1 / β)) := (hv₀_gt.trans_le hv).le
  have hanti : v ^ (-β) * Real.log v ≤ v₀ ^ (-β) * Real.log v₀ :=
    antitoneOn_rpow_neg_mul_log hβ₀ hv₀_mem hv_mem hv
  have hv₀_rpow : v₀ ^ (-β) = u / Real.log (1 / u) := by
    dsimp [v₀]
    rw [← Real.rpow_mul hbase_pos.le, one_div_mul_eq_div, neg_div, div_self hβ₀.ne',
      Real.rpow_neg_one, mul_inv, inv_inv, ← div_eq_mul_inv]
  have hv₀_log : Real.log v₀ = (1 / β) * (Real.log (1 / u) + Real.log (Real.log (1 / u))) := by
    dsimp [v₀]
    rw [Real.log_rpow hbase_pos, Real.log_mul (inv_ne_zero hu₀.ne') hlog_pos.ne', one_div u]
  have hlog_log_le : Real.log (Real.log (1 / u)) ≤ Real.log (1 / u) := by
    linarith [Real.log_le_sub_one_of_pos hlog_pos]
  calc
    v ^ (-β) * Real.log v ≤ v₀ ^ (-β) * Real.log v₀ := hanti
    _ = (u / Real.log (1 / u)) * ((1 / β) * (Real.log (1 / u) + Real.log (Real.log (1 / u)))) := by
      rw [hv₀_rpow, hv₀_log]
    _ ≤ (u / Real.log (1 / u)) * ((1 / β) * (2 * Real.log (1 / u))) := by
      have hfac1 : 0 ≤ u / Real.log (1 / u) := div_nonneg hu₀.le hlog_pos.le
      have hfac2 : 0 ≤ 1 / β := by positivity
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hfac2) hfac1
      linarith
    _ = 2 * u / β := by
      have hne : Real.log (1 / u) ≠ 0 := hlog_pos.ne'
      have hβne : β ≠ 0 := hβ₀.ne'
      field_simp

/-- Companion rate-inversion bound valid for all `u > 0` and `v ≥ 1` once the threshold
`v ≥ (u⁻¹ ln(1 / u))^{1/β}` holds whenever `u < e⁻¹`. -/
theorem rpow_neg_mul_log_le_of_one_le {β u v : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hu₀ : 0 < u) (hv₁ : 1 ≤ v)
    (hv : u < Real.exp (-1) → (u⁻¹ * Real.log (1 / u)) ^ (1 / β) ≤ v) :
    v ^ (-β) * Real.log v ≤ 2 * u / β := by
  rcases lt_or_ge u (Real.exp (-1)) with hu₁ | hu₁
  · exact rpow_neg_mul_log_le hβ₀ hβ₁ hu₀ hu₁ (hv hu₁)
  · have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv₁
    have hvβ_pos : 0 < v ^ β := Real.rpow_pos_of_pos hv_pos β
    have hlog_bound : β * Real.log v ≤ v ^ β * Real.exp (-1) := by
      have hquot_pos : 0 < v ^ β / Real.exp 1 := div_pos hvβ_pos (Real.exp_pos 1)
      have hle := Real.log_le_sub_one_of_pos hquot_pos
      rw [Real.log_div hvβ_pos.ne' (Real.exp_pos 1).ne', Real.log_rpow hv_pos,
        Real.log_exp] at hle
      rw [Real.exp_neg, ← div_eq_mul_inv]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_bound (Real.rpow_nonneg hv_pos.le (-β))
    have hcancel : v ^ (-β) * (v ^ β * Real.exp (-1)) = Real.exp (-1) := by
      rw [← mul_assoc, ← Real.rpow_add hv_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [← mul_assoc, mul_comm (v ^ (-β)) β, mul_assoc, hcancel] at hmul
    have hdiv : v ^ (-β) * Real.log v ≤ Real.exp (-1) / β :=
      (le_div_iff₀' hβ₀).mpr hmul
    calc
      v ^ (-β) * Real.log v ≤ Real.exp (-1) / β := hdiv
      _ ≤ u / β := div_le_div_of_nonneg_right hu₁ hβ₀.le
      _ ≤ 2 * u / β := div_le_div_of_nonneg_right (by linarith) hβ₀.le

/-- Lower bound `1 ≤ (α - 1) (2 / α)^{α / (α - 1)}` for `α ∈ (1, 2]`. -/
theorem one_le_young_alpha_const {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) :
    1 ≤ (α - 1) * (2 / α) ^ (α / (α - 1)) := by
  have hα_pos : 0 < α := lt_trans zero_lt_one hα₁
  have hsub_pos : 0 < α - 1 := sub_pos.mpr hα₁
  let s : ℝ := (2 - α) / α
  let p : ℝ := α / (α - 1)
  have hs_ge : -1 ≤ s := by
    have : 0 ≤ s := div_nonneg (sub_nonneg.mpr hα₂) hα_pos.le
    linarith
  have hp_ge : 1 ≤ p := (one_le_div hsub_pos).mpr (by linarith)
  have hbern := one_add_mul_self_le_rpow_one_add hs_ge hp_ge
  have h1s : 1 + s = 2 / α := by dsimp [s]; field_simp; ring
  have h1ps : 1 + p * s = 1 / (α - 1) := by dsimp [p, s]; field_simp; ring
  rw [h1s, h1ps] at hbern
  have hmul := mul_le_mul_of_nonneg_left hbern hsub_pos.le
  rwa [mul_one_div_cancel hsub_pos.ne'] at hmul

/-! ### Normalized-direction descent -/

/-- Along `x⁺ = x - η (m / ‖m‖)` with `η > 0`, `L₁`-smoothness of `f` yields
`f(x⁺) ≤ f(x) - η ‖∇ f(x)‖ + 2 η ‖∇ f(x) - m‖ + (L₁ / 2) η²`. -/
theorem BasicAssumption.apply_sub_normalizedDir_le {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {μ : Measure Ξ} {fLow L₁ σ α : ℝ} (h : BasicAssumption f G μ fLow L₁ σ α)
    (x m : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η) :
    f (x - η • normalizedDir m) ≤
      f x - η * ‖∇ f x‖ + 2 * η * ‖∇ f x - m‖ + L₁ / 2 * η ^ 2 := by
  let d : EuclideanSpace ℝ (Fin n) := normalizedDir m
  have hquad := h.apply_le_quadratic_upper x (x - η • d)
  have hsub_eq : x - η • d - x = -(η • d) := by abel
  rw [hsub_eq] at hquad
  have hnorm_step : ‖-(η • d)‖ ^ 2 ≤ η ^ 2 := by
    have hnd : ‖-(η • d)‖ ≤ η := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
      exact mul_le_of_le_one_right hη.le (norm_normalizedDir_le_one m)
    exact pow_le_pow_left₀ (norm_nonneg _) hnd 2
  have hquad_term : L₁ / 2 * ‖-(η • d)‖ ^ 2 ≤ L₁ / 2 * η ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_step (by linarith [h.L₁_pos])
  have hinner_split :
      ⟪∇ f x, -(η • d)⟫_ℝ = -η * ‖m‖ + η * ⟪∇ f x - m, -d⟫_ℝ := by
    have hgrad_decomp : ∇ f x = m + (∇ f x - m) := by abel
    conv_lhs => rw [hgrad_decomp]
    rw [inner_add_left, inner_neg_right, real_inner_smul_right,
      inner_neg_right, real_inner_smul_right, inner_neg_right]
    have hm_inner : ⟪m, d⟫_ℝ = ‖m‖ := inner_self_normalizedDir m
    rw [hm_inner]
    ring
  have hcs : ⟪∇ f x - m, -d⟫_ℝ ≤ ‖∇ f x - m‖ := by
    calc
      ⟪∇ f x - m, -d⟫_ℝ ≤ ‖∇ f x - m‖ * ‖-d‖ := real_inner_le_norm _ _
      _ = ‖∇ f x - m‖ * ‖d‖ := by rw [norm_neg]
      _ ≤ ‖∇ f x - m‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_normalizedDir_le_one m) (norm_nonneg _)
      _ = ‖∇ f x - m‖ := mul_one _
  have htri : ‖∇ f x‖ - ‖∇ f x - m‖ ≤ ‖m‖ := by
    have := norm_le_norm_sub_add (∇ f x) m
    linarith
  have hlin1 : η * ⟪∇ f x - m, -d⟫_ℝ ≤ η * ‖∇ f x - m‖ :=
    mul_le_mul_of_nonneg_left hcs hη.le
  have hlin2 : η * (‖∇ f x‖ - ‖∇ f x - m‖) ≤ η * ‖m‖ :=
    mul_le_mul_of_nonneg_left htri hη.le
  linarith

/-! ### Higher-order Taylor gradient residual bound -/

/-- Prepending `v` to `Fin.snoc (fun _ ↦ v) u` yields `Fin.snoc (fun _ ↦ v) u` at the next
dimension. -/
private theorem cons_snoc_const {E : Type*} (r : ℕ) (v u : E) :
    @Fin.cons (r + 1) (fun _ ↦ E) v (@Fin.snoc r (fun _ ↦ E) (fun _ ↦ v) u) =
      @Fin.snoc (r + 1) (fun _ ↦ E) (fun _ ↦ v) u := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · change @Fin.cons (r + 1) (fun _ ↦ E) v (@Fin.snoc r (fun _ ↦ E) (fun _ ↦ v) u)
        (Fin.last r).succ = _
    rw [Fin.cons_succ, Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp
    · change @Fin.cons (r + 1) (fun _ ↦ E) v (@Fin.snoc r (fun _ ↦ E) (fun _ ↦ v) u)
          k.castSucc.succ = v
      rw [Fin.cons_succ, Fin.snoc_castSucc]

/-- One-dimensional integration-by-parts Taylor expansion on `[0, 1]` for an explicit derivative
chain `γ 0, …, γ (m + 1)`. -/
private theorem taylor_one_dim_unit {γ : ℕ → ℝ → ℝ} {m : ℕ}
    (hderiv : ∀ r < m + 1, ∀ t : ℝ, HasDerivAt (γ r) (γ (r + 1) t) t)
    (hcont : Continuous (γ (m + 1))) :
    γ 0 1 =
      (∑ r ∈ Finset.range (m + 1), (1 / (r.factorial : ℝ)) * γ r 0) +
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ m / (m.factorial : ℝ)) * γ (m + 1) t := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, div_self one_ne_zero, one_mul, pow_zero]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hderiv 0 Nat.zero_lt_one t) (hcont.intervalIntegrable 0 1)
    linarith
  | succ k ih =>
    have hcont_k1 : Continuous (γ (k + 1)) :=
      Differentiable.continuous fun t ↦
        (hderiv (k + 1) (Nat.lt_succ_self _) t).differentiableAt
    have hih := ih (fun r hr t ↦ hderiv r (Nat.lt_succ_of_lt hr) t) hcont_k1
    let u : ℝ → ℝ := fun t ↦ -((1 - t) ^ (k + 1) / ((k + 1).factorial : ℝ))
    let u' : ℝ → ℝ := fun t ↦ (1 - t) ^ k / (k.factorial : ℝ)
    have hu_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) t := h1.pow (k + 1)
      have h3 := (h2.div_const ((k + 1).factorial : ℝ)).neg
      refine h3.congr_deriv ?_
      dsimp [u']
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      dsimp [u']
      exact (((continuous_const.sub continuous_id).pow k).div_const _).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv
      (fun t _ ↦ hderiv (k + 1) (Nat.lt_succ_self _) t) hu'_int (hcont.intervalIntegrable 0 1)
    have hu1 : u 1 = 0 := by simp [u]
    have hu0 : u 0 = -(1 / ((k + 1).factorial : ℝ)) := by simp [u]
    have hneg_int :
        (∫ t in (0 : ℝ)..1, u t * γ (k + 2) t) =
          -(∫ t in (0 : ℝ)..1, ((1 - t) ^ (k + 1) / ((k + 1).factorial : ℝ)) * γ (k + 2) t) := by
      simp_rw [u, neg_mul]
      exact intervalIntegral.integral_neg
    rw [hu1, zero_mul, hu0, hneg_int] at hibp
    rw [hih, Finset.sum_range_succ _ (k + 1)]
    dsimp [u'] at hibp
    linarith

/-- Under `HighOrderSmoothAssumption f p Lₚ`, the `p`-th order Taylor residual of `∇ f` satisfies
`‖ℛ_p(y, x)‖ ≤ Lₚ ‖y - x‖^p / p!` for all `x, y ∈ ℝⁿ`. -/
theorem HighOrderSmoothAssumption.norm_taylorGradResidual_le {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Lₚ : ℝ}
    (h : HighOrderSmoothAssumption f p Lₚ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖taylorGradResidual p f y x‖ ≤ Lₚ * ‖y - x‖ ^ p / (Nat.factorial p : ℝ) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 2 := ⟨p - 2, by have := h.two_le_p; omega⟩
  let v : EuclideanSpace ℝ (Fin n) := y - x
  have hinner_bound : ∀ u : EuclideanSpace ℝ (Fin n),
      |⟪taylorGradResidual (q + 2) f y x, u⟫_ℝ| ≤
        (Lₚ * ‖v‖ ^ (q + 2) / ((q + 2).factorial : ℝ)) * ‖u‖ := by
    intro u
    let mVec : ∀ r : ℕ, Fin (r + 1) → EuclideanSpace ℝ (Fin n) :=
      fun r ↦ @Fin.snoc r (fun _ ↦ EuclideanSpace ℝ (Fin n)) (fun _ ↦ v) u
    let γ : ℕ → ℝ → ℝ := fun r t ↦ iteratedFDeriv ℝ (r + 1) f (x + t • v) (mVec r)
    have hγ_riesz : ∀ r t, γ r t = ⟪rieszGradDiag (r + 1) f (x + t • v) v, u⟫_ℝ :=
      fun r t ↦ (inner_rieszGradDiag_succ f (x + t • v) v u).symm
    have hγ_deriv : ∀ r < q + 1, ∀ t : ℝ, HasDerivAt (γ r) (γ (r + 1) t) t := by
      intro r hr t
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ (r + 1) f) :=
        h.contDiff_f.differentiable_iteratedFDeriv (by exact_mod_cast Nat.succ_lt_succ hr)
      let ev : (EuclideanSpace ℝ (Fin n) [×(r + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin n)) ℝ (mVec r)
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using (hasDerivAt_id' t).smul_const v |>.const_add x
      refine ((ev.hasFDerivAt.comp (x + t • v)
        (hdiff (x + t • v)).hasFDerivAt).comp_hasDerivAt t hline).congr_deriv ?_
      change ev (fderiv ℝ (iteratedFDeriv ℝ (r + 1) f) (x + t • v) v) =
        iteratedFDeriv ℝ (r + 2) f (x + t • v) (mVec (r + 1))
      have hcons : @Fin.cons (r + 1) (fun _ ↦ EuclideanSpace ℝ (Fin n)) v (mVec r) =
          mVec (r + 1) := cons_snoc_const r v u
      rw [← hcons, iteratedFDeriv_succ_apply_left]; simp [ev, Fin.tail_cons]
    have hγ_cont : Continuous (γ (q + 1)) := by
      let ev : (EuclideanSpace ℝ (Fin n) [×(q + 2)]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin (q + 2) ↦ EuclideanSpace ℝ (Fin n)) ℝ
          (mVec (q + 1))
      exact ev.continuous.comp ((h.contDiff_f.continuous_iteratedFDeriv le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have htaylor := taylor_one_dim_unit (m := q) hγ_deriv hγ_cont
    have hγ0_one : γ 0 1 = ⟪∇ f y, u⟫_ℝ := by
      rw [hγ_riesz 0 1, rieszGradDiag_one, one_smul, add_sub_cancel]
    have hsum_riesz :
        ⟪∑ r ∈ Finset.Icc 1 (q + 2),
            ((Nat.factorial (r - 1) : ℝ)⁻¹) • rieszGradDiag r f x v, u⟫_ℝ =
          ∑ r ∈ Finset.range (q + 2), (1 / (r.factorial : ℝ)) * γ r 0 := by
      rw [sum_inner]
      refine Finset.sum_nbij (fun r : ℕ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; dsimp only at heq; omega
      · intro k hk
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hk ⊢
        exact ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel, real_inner_smul_left, one_div]
        rw [hγ_riesz k 0, zero_smul, add_zero]
    have hkernel_int :
        (∫ t in (0 : ℝ)..1, (1 - t) ^ q / (q.factorial : ℝ)) = 1 / ((q + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ q) 1]
      norm_num [integral_pow]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      field_simp
    have hres_eq :
        ⟪taylorGradResidual (q + 2) f y x, u⟫_ℝ =
          ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ q / (q.factorial : ℝ)) * (γ (q + 1) t - γ (q + 1) 0) := by
      rw [taylorGradResidual_def, inner_sub_left, ← hγ0_one]
      change γ 0 1 - ⟪∑ r ∈ Finset.Icc 1 (q + 2),
        ((Nat.factorial (r - 1) : ℝ)⁻¹) • rieszGradDiag r f x v, u⟫_ℝ = _
      rw [hsum_riesz, Finset.sum_range_succ, htaylor]
      have hker_cont : Continuous fun t : ℝ ↦ (1 - t) ^ q / (q.factorial : ℝ) :=
        ((continuous_const.sub continuous_id).pow q).div_const _
      have hint_main : IntervalIntegrable
          (fun t : ℝ ↦ ((1 - t) ^ q / (q.factorial : ℝ)) * γ (q + 1) t) volume 0 1 :=
        (hker_cont.mul hγ_cont).intervalIntegrable 0 1
      have hint_const : IntervalIntegrable
          (fun t : ℝ ↦ ((1 - t) ^ q / (q.factorial : ℝ)) * γ (q + 1) 0) volume 0 1 :=
        (hker_cont.mul continuous_const).intervalIntegrable 0 1
      have hsub_int :
          (∫ t in (0 : ℝ)..1, ((1 - t) ^ q / (q.factorial : ℝ)) * (γ (q + 1) t - γ (q + 1) 0)) =
            (∫ t in (0 : ℝ)..1, ((1 - t) ^ q / (q.factorial : ℝ)) * γ (q + 1) t) -
              (∫ t in (0 : ℝ)..1, (1 - t) ^ q / (q.factorial : ℝ)) * γ (q + 1) 0 := by
        simp_rw [mul_sub]
        rw [intervalIntegral.integral_sub hint_main hint_const, intervalIntegral.integral_mul_const]
      rw [hsub_int, hkernel_int]; ring
    have hpoint_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖((1 - t) ^ q / (q.factorial : ℝ)) * (γ (q + 1) t - γ (q + 1) 0)‖ ≤
          (Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ / (q.factorial : ℝ)) * ((1 - t) ^ q * t) := by
      intro t ht
      have h1mt : 0 ≤ (1 - t) ^ q / (q.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) q) (Nat.cast_nonneg _)
      have hprod_m : ∏ i : Fin (q + 2), ‖mVec (q + 1) i‖ = ‖v‖ ^ (q + 1) * ‖u‖ := by
        dsimp [mVec]; rw [Fin.prod_univ_castSucc]; simp
      have hlip : ‖iteratedFDeriv ℝ (q + 2) f (x + t • v) - iteratedFDeriv ℝ (q + 2) f x‖ ≤
          Lₚ * (t * ‖v‖) := by
        have hstep := h.iteratedFDeriv_lipschitz (x + t • v) x
        have hsub_tv : x + t • v - x = t • v := by abel
        rwa [hsub_tv, norm_smul, Real.norm_of_nonneg ht.1] at hstep
      have hdiff_le : |γ (q + 1) t - γ (q + 1) 0| ≤ Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ * t := by
        have hdiff_eval : γ (q + 1) t - γ (q + 1) 0 =
            (iteratedFDeriv ℝ (q + 2) f (x + t • v) - iteratedFDeriv ℝ (q + 2) f x)
              (mVec (q + 1)) := by simp [γ]
        rw [hdiff_eval, ← Real.norm_eq_abs]
        calc ‖(iteratedFDeriv ℝ (q + 2) f (x + t • v) - iteratedFDeriv ℝ (q + 2) f x)
              (mVec (q + 1))‖
            ≤ ‖iteratedFDeriv ℝ (q + 2) f (x + t • v) - iteratedFDeriv ℝ (q + 2) f x‖ *
                ∏ i : Fin (q + 2), ‖mVec (q + 1) i‖ := ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ (Lₚ * (t * ‖v‖)) * (‖v‖ ^ (q + 1) * ‖u‖) := by
            rw [hprod_m]; exact mul_le_mul_of_nonneg_right hlip (by positivity)
          _ = Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ * t := by rw [pow_succ]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1mt]
      calc ((1 - t) ^ q / (q.factorial : ℝ)) * |γ (q + 1) t - γ (q + 1) 0|
          ≤ ((1 - t) ^ q / (q.factorial : ℝ)) * (Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ * t) :=
          mul_le_mul_of_nonneg_left hdiff_le h1mt
        _ = (Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ / (q.factorial : ℝ)) * ((1 - t) ^ q * t) := by ring
    have hbeta_int :
        (∫ t in (0 : ℝ)..1, (1 - t) ^ q * t) =
          1 / (((q + 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ)) := by
      have hrew : (fun t : ℝ ↦ (1 - t) ^ q * t) = fun t ↦ (1 - t) ^ q - (1 - t) ^ (q + 1) := by
        ext t; rw [pow_succ]; ring
      have hint_q : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ q) volume 0 1 :=
        ((continuous_const.sub continuous_id).pow q).intervalIntegrable 0 1
      have hint_q1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (q + 1)) volume 0 1 :=
        ((continuous_const.sub continuous_id).pow (q + 1)).intervalIntegrable 0 1
      rw [hrew, intervalIntegral.integral_sub hint_q hint_q1,
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ q) 1,
        intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ (q + 1)) 1]
      norm_num [integral_pow]
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hq2 : ((q : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp; ring
    rw [hres_eq, ← Real.norm_eq_abs]
    have hint_rhs : IntervalIntegrable
        (fun t : ℝ ↦ (Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ / (q.factorial : ℝ)) * ((1 - t) ^ q * t))
        volume 0 1 :=
      (continuous_const.mul
        (((continuous_const.sub continuous_id).pow q).mul continuous_id)).intervalIntegrable 0 1
    calc ‖∫ t in (0 : ℝ)..1, ((1 - t) ^ q / (q.factorial : ℝ)) * (γ (q + 1) t - γ (q + 1) 0)‖
        ≤ ∫ t in (0 : ℝ)..1,
            (Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ / (q.factorial : ℝ)) * ((1 - t) ^ q * t) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun t ht ↦ hpoint_bound t ⟨ht.1.le, ht.2⟩) hint_rhs
      _ = (Lₚ * ‖v‖ ^ (q + 2) * ‖u‖ / (q.factorial : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ q * t :=
        intervalIntegral.integral_const_mul _ _
      _ = (Lₚ * ‖v‖ ^ (q + 2) / ((q + 2).factorial : ℝ)) * ‖u‖ := by
        rw [hbeta_int, Nat.factorial_succ (q + 1), Nat.factorial_succ q,
          Nat.cast_mul, Nat.cast_mul]
        have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq2 : ((q + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        field_simp
  let rVec := taylorGradResidual (q + 2) f y x
  by_cases hr0 : rVec = 0
  · have hpos : 0 ≤ Lₚ * ‖y - x‖ ^ (q + 2) / ((q + 2).factorial : ℝ) := by
      have := h.Lₚ_pos; positivity
    simpa [rVec, hr0] using hpos
  · have hr_pos : 0 < ‖rVec‖ := norm_pos_iff.mpr hr0
    have hspec := hinner_bound rVec
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖rVec‖), sq] at hspec
    exact le_of_mul_le_mul_right hspec hr_pos

end Papers.arxiv_2506_11214
