module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jéfferson L. R. Bastos, Danilo Caprio,
   Oyran Raizzaro, "Backward Julia sets for a class of p-adic Hénon like maps",
   arXiv:2511.20535 (v1), https://arxiv.org/abs/2511.20535. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Core Definitions, Haar Measure, and Partition Sets for $p$-adic Hénon-like Maps

Foundational definitions and structural lemmas for the formalization of Bastos, Caprio, and
Raizzaro (`arXiv:2511.20535v1`) on backward filled Julia sets of the $p$-adic Hénon-like map
$f_c : \mathbb{Q}_p^2 \to \mathbb{Q}_p^2$, $f_c(x, y) = (xy + c, x)$, under standard Lean axioms.

## Main declarations

- **Borel & normalized Haar measures**: `instMeasurableSpacePadic`, `instBorelSpacePadic`,
  `padicUnitBall`, `padicHaar`, `padicPlaneHaar`, `padicHaar_closedBall_one`,
  `padicHaar_range_coe_padicInt`, `padicHaar_closedBall_zpow`, `padicHaar_closedBall_zero`,
  `padicHaar_closedBall_of_mem_range_norm`, `padicHaar_sphere_zpow`,
  `padicHaar_setOf_norm_eq_zpow`, `padicPlaneHaar_prod`.
- **Value-group & golden-ratio helpers**: `exists_norm_eq_zpow`,
  `not_exists_norm_mem_Ioo_one_prime`, `norm_ne_rpow_inv_goldenRatio`,
  `norm_ne_rpow_inv_goldenRatio_of_lt_one`.
- **Hénon-like map, orbits, `backwardDomain`, and Julia sets**: `henonLikeMap`,
  `forwardJuliaSet`, `isFixedPt_henonLikeMap_iff`,
  `not_exists_isFixedPt_henonLikeMap_of_not_isSquare`,
  `isFixedPt_henonLikeMap_unique_of_sub_four_mul_eq_zero`,
  `isFixedPt_henonLikeMap_iff_of_sq_eq`, `fixedPt_henonLikeMap_ne_of_ne_zero`,
  `henonLikeMap_neg_one_cycle`, `backwardStep`, `backwardDomain`, `mem_backwardDomain_iff`,
  `backwardJuliaSet`, `backwardStep_mem_backwardJuliaSet_iff`,
  `subset_backwardJuliaSet_of_mapsTo_isBounded`.
- **Shifted Fibonacci & golden-ratio convergents**: `paperFib`, `paperFib_cassini`,
  `paperFib_cassini_even`, `paperFib_cassini_odd`, `paperFib_cross_even`, `paperFib_cross_odd`,
  `paperFib_div_even_strictMono`, `paperFib_div_odd_strictAnti`, `paperFib_div_lt_goldenRatio`,
  `goldenRatio_lt_paperFib_div`, `exists_paperFib_ratio_bracket_lt`,
  `exists_paperFib_ratio_bracket_gt`.
- **Real-power / integer-power equivalences**: `eq_rpow_inv_iff_pow_eq`,
  `lt_rpow_inv_iff_pow_lt`, `rpow_inv_lt_iff_lt_pow`.
- **Partition sets (`|c| < 1`, `|c| > 1`, `|c| = 1`)**: `unitSphereSet`, `paramSphereSet`,
  `smallParamB`, `smallParamP`, `smallParamA`, `largeParamJ0`, `largeParamJ`, `largeParamJUnion`,
  `largeParamC0`, `largeParamCSeq`, `largeParamDSeq`, `largeParamC`, `largeParamBSlice`,
  `largeParamASlice`, `largeParamF`, `largeParamG`, `largeParamH`, `largeParamM`,
  `largeParamMUnion`, `unitParamC0`, `unitParamF`, `unitParamG`, `unitParamH`, `unitParamM`,
  `unitParamMUnion`.

## Source correspondence

- `artigo_24_11_2025.tex`: Sections 1–6 (`henonLikeMap`,
  `forwardJuliaSet`, `backwardDomain`, `backwardJuliaSet`, normalized Haar measure, shifted
  Fibonacci identities, and all partition sets for `‖c‖ < 1`, `‖c‖ > 1`, and `‖c‖ = 1`).

## Formalization Notes

None in this foundational definitions module; source discrepancies are documented alongside the
relevant main theorems in downstream modules.
-/

public section

namespace Papers.arxiv_2511_20535

open scoped Pointwise Topology ENNReal NNReal
open MeasureTheory Set Filter

/-! ### Section 1: Borel & Normalized Haar Measures on `ℚ_[p]` and `ℚ_[p] × ℚ_[p]` -/

section HaarMeasure

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Borel measurable space structure on `ℚ_[p]`, scoped to `Papers.arxiv_2511_20535`. -/
noncomputable scoped instance instMeasurableSpacePadic :
    MeasurableSpace ℚ_[p] := borel ℚ_[p]

/-- `ℚ_[p]` is a Borel space under `instMeasurableSpacePadic`, scoped to
`Papers.arxiv_2511_20535`. -/
scoped instance instBorelSpacePadic : BorelSpace ℚ_[p] := ⟨rfl⟩

/-- The compact unit ball `Metric.closedBall (0 : ℚ_[p]) 1` as a positive compact set in `ℚ_[p]`.
-/
@[expose] noncomputable def padicUnitBall : TopologicalSpace.PositiveCompacts ℚ_[p] where
  carrier := Metric.closedBall (0 : ℚ_[p]) 1
  isCompact' := isCompact_closedBall (0 : ℚ_[p]) 1
  interior_nonempty' := ⟨0, interior_maximal Metric.ball_subset_closedBall
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩

theorem padicUnitBall_def :
    (padicUnitBall p : Set ℚ_[p]) = Metric.closedBall (0 : ℚ_[p]) 1 := rfl
@[simp, grind =] theorem coe_padicUnitBall :
    (padicUnitBall p : Set ℚ_[p]) = Metric.closedBall (0 : ℚ_[p]) 1 := rfl

/-- The additive Haar measure on `ℚ_[p]` normalized so `Metric.closedBall (0 : ℚ_[p]) 1` has
measure `1`. -/
@[expose] noncomputable def padicHaar : Measure ℚ_[p] := Measure.addHaarMeasure (padicUnitBall p)
theorem padicHaar_def : padicHaar p = Measure.addHaarMeasure (padicUnitBall p) := rfl

/-- The normalized product Haar measure on `ℚ_[p] × ℚ_[p]`. -/
@[expose] noncomputable def padicPlaneHaar : Measure (ℚ_[p] × ℚ_[p]) :=
  (padicHaar p).prod (padicHaar p)
theorem padicPlaneHaar_def : padicPlaneHaar p = (padicHaar p).prod (padicHaar p) := rfl

/-- `padicHaar p` is an additive Haar measure on `ℚ_[p]`. -/
scoped instance instIsAddHaarMeasurePadicHaar : (padicHaar p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure (padicUnitBall p)
/-- `padicHaar p` is a regular measure on `ℚ_[p]`. -/
scoped instance instRegularPadicHaar : (padicHaar p).Regular := Measure.regular_addHaarMeasure
/-- `padicHaar p` is sigma-finite on `ℚ_[p]`. -/
scoped instance instSigmaFinitePadicHaar : SigmaFinite (padicHaar p) :=
  Measure.sigmaFinite_addHaarMeasure
/-- `padicPlaneHaar p` is an additive Haar measure on `ℚ_[p] × ℚ_[p]`. -/
scoped instance instIsAddHaarMeasurePadicPlaneHaar : (padicPlaneHaar p).IsAddHaarMeasure := by
  rw [padicPlaneHaar_def]; infer_instance

theorem padicHaar_closedBall_one : padicHaar p (Metric.closedBall (0 : ℚ_[p]) 1) = 1 := by
  simpa [padicHaar_def, padicUnitBall_def] using
    Measure.addHaarMeasure_self (K₀ := padicUnitBall p)

theorem padicHaar_range_coe_padicInt : padicHaar p (Set.range ((↑) : ℤ_[p] → ℚ_[p])) = 1 := by
  have hrange : Set.range ((↑) : ℤ_[p] → ℚ_[p]) = Metric.closedBall (0 : ℚ_[p]) 1 := by
    ext x; simp only [Set.mem_range, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ PadicInt.norm_le_one z, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [hrange, padicHaar_closedBall_one]

private lemma padicHaar_closedBall_eq_zero (a : ℚ_[p]) (r : ℝ) :
    padicHaar p (Metric.closedBall a r) = padicHaar p (Metric.closedBall (0 : ℚ_[p]) r) := by
  have hpre : Metric.closedBall a r = (fun x : ℚ_[p] ↦ -a + x) ⁻¹' Metric.closedBall 0 r := by
    ext x; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_neg_add]
  rw [hpre, MeasureTheory.measure_preimage_add (padicHaar p) (-a)]

private lemma norm_sub_natCast_fin_eq_one {i j : Fin p} (hij : i ≠ j) :
    ‖((i : ℕ) : ℚ_[p]) - ((j : ℕ) : ℚ_[p])‖ = 1 := by
  wlog hlt : (j : ℕ) < i with H
  · rw [norm_sub_rev]
    exact H p hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_injective.ne hij))
  have hndvd : ¬ p ∣ ((i : ℕ) - j) :=
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
  rw [← Nat.cast_sub hlt.le, Padic.norm_natCast_eq_one_iff]
  exact (hp.out.coprime_iff_not_dvd).mpr hndvd

private lemma closedBall_zpow_add_one_eq_iUnion (m : ℤ) :
    Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m + 1)) =
      ⋃ i : Fin p, (((i : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ (-m - 1)) +ᵥ
        Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m) := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  ext z
  simp only [Set.mem_iUnion, Set.mem_vadd_set, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · intro hz
    have hmul_le : ‖(p : ℚ_[p]) ^ (m + 1) * z‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_zpow]
      calc (p : ℝ) ^ (-(m + 1)) * ‖z‖ ≤ (p : ℝ) ^ (-(m + 1)) * (p : ℝ) ^ (m + 1) := by gcongr
        _ = 1 := by rw [← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero]
    let w : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (m + 1) * z, hmul_le⟩
    let i : Fin p := ⟨w.appr 1, by simpa using w.appr_lt 1⟩
    refine ⟨i, z - ((i : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ (-m - 1), ?_, by rw [vadd_eq_add]; ring⟩
    have happr := w.appr_spec 1
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def,
      PadicInt.coe_sub, PadicInt.coe_natCast] at happr
    have hmul_inv : (p : ℚ_[p]) ^ (-m - 1) * (p : ℚ_[p]) ^ (m + 1) = 1 := by
      rw [← zpow_add₀ hp_ne, show (-m - 1) + (m + 1) = 0 by omega, zpow_zero]
    have hdiff : z - ((i : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ (-m - 1) =
        (p : ℚ_[p]) ^ (-m - 1) * ((w : ℚ_[p]) - (w.appr 1 : ℚ_[p])) := by
      change z - (w.appr 1 : ℚ_[p]) * (p : ℚ_[p]) ^ (-m - 1) =
        (p : ℚ_[p]) ^ (-m - 1) * ((p : ℚ_[p]) ^ (m + 1) * z - (w.appr 1 : ℚ_[p]))
      calc z - (w.appr 1 : ℚ_[p]) * (p : ℚ_[p]) ^ (-m - 1)
          = ((p : ℚ_[p]) ^ (-m - 1) * (p : ℚ_[p]) ^ (m + 1)) * z -
            (p : ℚ_[p]) ^ (-m - 1) * (w.appr 1 : ℚ_[p]) := by rw [hmul_inv, one_mul, mul_comm]
        _ = _ := by ring
    rw [hdiff, norm_mul, Padic.norm_p_zpow, show -(-m - 1) = m + 1 by omega]
    calc (p : ℝ) ^ (m + 1) * ‖(w : ℚ_[p]) - (w.appr 1 : ℚ_[p])‖
        ≤ (p : ℝ) ^ (m + 1) * (p : ℝ) ^ (-1 : ℤ) := by gcongr; simpa using happr
      _ = (p : ℝ) ^ m := by rw [← zpow_add₀ hp_pos.ne', show m + 1 + (-1 : ℤ) = m by omega]
  · rintro ⟨i, y, hy, rfl⟩
    rw [vadd_eq_add]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, Padic.norm_p_zpow, show -(-m - 1) = m + 1 by omega]
      exact mul_le_of_le_one_left (zpow_nonneg hp_pos.le _) (Padic.norm_int_le_one (i : ℕ))
    · exact hy.trans (zpow_le_zpow_right₀ (mod_cast hp.out.one_le) (by omega))

private lemma padicHaar_closedBall_zpow_succ (m : ℤ) :
    padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (m + 1))) =
      (p : ℝ≥0∞) * padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m)) := by
  let c : Fin p → ℚ_[p] := fun i ↦ ((i : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ (-m - 1)
  let B : Set ℚ_[p] := Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ m)
  let S : Fin p → Set ℚ_[p] := fun i ↦ c i +ᵥ B
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij; change Disjoint (S i) (S j); rw [Set.disjoint_iff]
    rintro x ⟨⟨y, hy, hyx⟩, ⟨z, hz, hzx⟩⟩
    have hy' : ‖y‖ ≤ (p : ℝ) ^ m := by simpa [B] using hy
    have hz' : ‖z‖ ≤ (p : ℝ) ^ m := by simpa [B] using hz
    have hdiff_eq : c i - c j = z - y := by
      have h1 : c i + y = x := hyx; have h2 : c j + z = x := hzx; linear_combination h1 - h2
    have hnorm_lhs : ‖c i - c j‖ = (p : ℝ) ^ (m + 1) := by
      have hfac : c i - c j = (((i : ℕ) : ℚ_[p]) - ((j : ℕ) : ℚ_[p])) *
          (p : ℚ_[p]) ^ (-m - 1) := by simp only [c]; ring
      rw [hfac, norm_mul, norm_sub_natCast_fin_eq_one p hij, one_mul, Padic.norm_p_zpow,
        show -(-m - 1) = m + 1 by omega]
    have hnorm_rhs : ‖z - y‖ ≤ (p : ℝ) ^ m := by
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans (max_le hz' (by simpa [norm_neg] using hy'))
    have hlt : (p : ℝ) ^ m < (p : ℝ) ^ (m + 1) :=
      zpow_lt_zpow_right₀ (mod_cast hp.out.one_lt) (by omega)
    rw [hdiff_eq] at hnorm_lhs; linarith
  have hmeas : ∀ i : Fin p, MeasurableSet (S i) :=
    fun i ↦ Metric.isClosed_closedBall.measurableSet.const_vadd (c i)
  rw [closedBall_zpow_add_one_eq_iUnion p m, measure_iUnion hdisj hmeas]
  have hterm : ∀ i : Fin p, padicHaar p (S i) = padicHaar p B :=
    fun i ↦ measure_vadd (padicHaar p) (c i) B
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem padicHaar_closedBall_zpow (a : ℚ_[p]) (m : ℤ) :
    padicHaar p (Metric.closedBall a ((p : ℝ) ^ m)) = ENNReal.ofReal ((p : ℝ) ^ m) := by
  rw [padicHaar_closedBall_eq_zero]
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hnonneg : ∀ k : ℕ, padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (k : ℤ))) =
      ENNReal.ofReal ((p : ℝ) ^ (k : ℤ)) := by
    intro k; induction k with
    | zero => simpa using padicHaar_closedBall_one p
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, padicHaar_closedBall_zpow_succ, ih,
        zpow_add₀ hp_pos.ne', zpow_one, ENNReal.ofReal_mul (by positivity), mul_comm,
        ENNReal.ofReal_natCast]
  have hneg : ∀ k : ℕ, padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(k : ℤ)))) =
      ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) := by
    intro k; induction k with
    | zero => simpa using padicHaar_closedBall_one p
    | succ k ih =>
      have hsucc := padicHaar_closedBall_zpow_succ p (-(k + 1 : ℕ) : ℤ)
      rw [show (-(k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega, ih] at hsucc
      have hmul : padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(k + 1 : ℕ) : ℤ))) =
          (p : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) := by
        calc _ = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) *
              padicHaar p (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ (-(k + 1 : ℕ) : ℤ)))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hp_ne hp_top, one_mul]
          _ = _ := by rw [← hsucc]
      rw [hmul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le), mul_comm, ← zpow_sub_one₀ hp_pos.ne']
      congr 2; omega
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact hnonneg k
  · exact hneg k

theorem padicHaar_closedBall_zero (a : ℚ_[p]) : padicHaar p (Metric.closedBall a 0) = 0 := by
  rw [Metric.closedBall_zero]; exact measure_singleton a

theorem padicHaar_closedBall_of_mem_range_norm (a : ℚ_[p]) {r : ℝ}
    (hr : r ∈ Set.range (fun x : ℚ_[p] ↦ ‖x‖)) :
    padicHaar p (Metric.closedBall a r) = ENNReal.ofReal r := by
  rcases hr with ⟨x, hx⟩; dsimp only at hx; rw [← hx]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero, padicHaar_closedBall_zero, ENNReal.ofReal_zero]
  · rw [Padic.norm_eq_zpow_neg_valuation hx0, padicHaar_closedBall_zpow]

theorem padicHaar_sphere_zpow (a : ℚ_[p]) (m : ℤ) :
    padicHaar p {x : ℚ_[p] | ‖x - a‖ = (p : ℝ) ^ m} =
      ENNReal.ofReal (((p : ℝ) - 1) * (p : ℝ) ^ (m - 1)) := by
  have hsub : Metric.closedBall a ((p : ℝ) ^ (m - 1)) ⊆ Metric.closedBall a ((p : ℝ) ^ m) :=
    Metric.closedBall_subset_closedBall (zpow_le_zpow_right₀ (mod_cast hp.out.one_le) (by omega))
  have hsphere : {x : ℚ_[p] | ‖x - a‖ = (p : ℝ) ^ m} =
      Metric.closedBall a ((p : ℝ) ^ m) \ Metric.closedBall a ((p : ℝ) ^ (m - 1)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, dist_eq_norm, not_le]
    constructor
    · intro hx; exact ⟨hx.le, hx ▸ zpow_lt_zpow_right₀ (mod_cast hp.out.one_lt) (by omega)⟩
    · rintro ⟨hle, hlt⟩
      have hne : x - a ≠ 0 := fun h0 ↦ by
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ (m - 1) := zpow_pos (mod_cast hp.out.pos) _
        simp only [h0, norm_zero] at hlt; linarith
      rw [Padic.norm_eq_zpow_neg_valuation hne] at hle hlt ⊢
      have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
      rw [zpow_le_zpow_iff_right₀ h1p] at hle; rw [zpow_lt_zpow_iff_right₀ h1p] at hlt
      rw [show -(x - a).valuation = m by omega]
  rw [hsphere, measure_sdiff hsub Metric.isClosed_closedBall.nullMeasurableSet
    (by rw [padicHaar_closedBall_zpow]; exact ENNReal.ofReal_ne_top),
    padicHaar_closedBall_zpow, padicHaar_closedBall_zpow]
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  rw [← ENNReal.ofReal_sub _ (zpow_nonneg hp_pos.le _)]
  congr 1
  have hm : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = 1 + (m - 1) by omega, zpow_add₀ hp_pos.ne', zpow_one]
  linarith

theorem padicHaar_setOf_norm_eq_zpow (m : ℤ) :
    padicHaar p {x : ℚ_[p] | ‖x‖ = (p : ℝ) ^ m} =
      ENNReal.ofReal (((p : ℝ) - 1) * (p : ℝ) ^ (m - 1)) := by
  simpa only [sub_zero] using padicHaar_sphere_zpow p 0 m

@[simp, grind =] theorem padicPlaneHaar_prod (s t : Set ℚ_[p]) :
    padicPlaneHaar p (s ×ˢ t) = padicHaar p s * padicHaar p t := by
  rw [padicPlaneHaar_def, Measure.prod_prod]

end HaarMeasure

/-! ### Section 2: $p$-adic Norm Value-Group & Golden-Ratio Irrationality Helpers -/

section NormHelpers

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_norm_eq_zpow {x : ℚ_[p]} (hx : x ≠ 0) : ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m :=
  ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩

theorem not_exists_norm_mem_Ioo_one_prime :
    ¬ ∃ x : ℚ_[p], 1 < ‖x‖ ∧ ‖x‖ < (p : ℝ) := by
  rintro ⟨x, hx1, hxp⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by simp only [h0, norm_zero] at hx1; linarith
  obtain ⟨m, hm⟩ := exists_norm_eq_zpow hx0; rw [hm] at hx1 hxp
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hm0 : 0 < m := by rwa [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ h1p] at hx1
  have hm1 : m < 1 := by
    nth_rw 2 [← zpow_one (p : ℝ)] at hxp; rwa [zpow_lt_zpow_iff_right₀ h1p] at hxp
  omega

private lemma norm_ne_rpow_inv_goldenRatio_aux {x y : ℚ_[p]} (hx0 : x ≠ 0) (hx1 : ‖x‖ ≠ 1) :
    ‖y‖ ≠ ‖x‖ ^ (Real.goldenRatio)⁻¹ := by
  intro heq
  have hy0 : y ≠ 0 := fun hy0 ↦ by
    have hpos : 0 < ‖x‖ ^ (Real.goldenRatio)⁻¹ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _
    rw [hy0, norm_zero] at heq; linarith
  obtain ⟨a, ha⟩ := exists_norm_eq_zpow hx0; obtain ⟨b, hb⟩ := exists_norm_eq_zpow hy0
  have ha_ne : a ≠ 0 := fun ha0 ↦ hx1 (by rw [ha, ha0, zpow_zero])
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have hp_ne_one : (p : ℝ) ≠ 1 := mod_cast hp.out.ne_one
  have hrhs : ((p : ℝ) ^ a) ^ (Real.goldenRatio)⁻¹ =
      (p : ℝ) ^ ((a : ℝ) * (Real.goldenRatio)⁻¹) := by
    rw [← Real.rpow_intCast (p : ℝ) a, ← Real.rpow_mul hp_pos.le]
  rw [ha, hb, hrhs, ← Real.rpow_intCast (p : ℝ) b] at heq
  have hexp : (b : ℝ) = (a : ℝ) * (Real.goldenRatio)⁻¹ :=
    (Real.rpow_right_inj hp_pos hp_ne_one).mp heq
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  have ha_div : (Real.goldenRatio)⁻¹ = (b : ℝ) / (a : ℝ) := by
    rw [hexp, mul_div_cancel_left₀ _ haR]
  have hphi : Real.goldenRatio = (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
    push_cast; rw [← inv_inv Real.goldenRatio, ha_div, inv_div]
  exact Real.goldenRatio_irrational ⟨(a : ℚ) / (b : ℚ), hphi.symm⟩

theorem norm_ne_rpow_inv_goldenRatio {x y : ℚ_[p]} (hx : 1 < ‖x‖) :
    ‖y‖ ≠ ‖x‖ ^ (Real.goldenRatio)⁻¹ :=
  norm_ne_rpow_inv_goldenRatio_aux
    (fun h0 ↦ by simp only [h0, norm_zero] at hx; linarith) hx.ne'

theorem norm_ne_rpow_inv_goldenRatio_of_lt_one {x y : ℚ_[p]} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    ‖y‖ ≠ ‖x‖ ^ (Real.goldenRatio)⁻¹ :=
  norm_ne_rpow_inv_goldenRatio_aux hx0 hx1.ne

end NormHelpers

/-! ### Section 3: Hénon-Like Map, Forward/Backward Orbits, `backwardDomain`, Julia Sets -/

section HenonMap

variable {p : ℕ} [hp : Fact p.Prime]

/-- The $p$-adic Hénon-like map $f_c(x, y) = (x y + c, x)$ on $\mathbb{Q}_p^2$. -/
@[expose] noncomputable def henonLikeMap (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) : ℚ_[p] × ℚ_[p] :=
  (z.1 * z.2 + c, z.1)

theorem henonLikeMap_def (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    henonLikeMap c z = (z.1 * z.2 + c, z.1) := rfl
@[simp, grind =] theorem henonLikeMap_apply (c x y : ℚ_[p]) :
    henonLikeMap c (x, y) = (x * y + c, x) := rfl
@[simp, grind =] theorem henonLikeMap_fst (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    (henonLikeMap c z).1 = z.1 * z.2 + c := rfl
@[simp, grind =] theorem henonLikeMap_snd (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    (henonLikeMap c z).2 = z.1 := rfl

/-- The forward filled Julia set $\mathcal{K}^+(f_c)$ of points with bounded forward orbit. -/
@[expose] def forwardJuliaSet (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z | Bornology.IsBounded (Set.range fun n : ℕ ↦ (henonLikeMap c)^[n] z)}
theorem forwardJuliaSet_def (c : ℚ_[p]) :
    forwardJuliaSet c =
      {z | Bornology.IsBounded (Set.range fun n : ℕ ↦ (henonLikeMap c)^[n] z)} := rfl
@[simp, grind =] theorem mem_forwardJuliaSet_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ forwardJuliaSet c ↔
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (henonLikeMap c)^[n] z) := Iff.rfl

theorem isFixedPt_henonLikeMap_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    Function.IsFixedPt (henonLikeMap c) z ↔ z.2 = z.1 ∧ z.1 ^ 2 - z.1 + c = 0 := by
  rcases z with ⟨x, y⟩
  simp only [Function.IsFixedPt, henonLikeMap_apply, Prod.ext_iff]
  constructor
  · rintro ⟨hxy, hyx⟩; refine ⟨hyx.symm, ?_⟩
    calc x ^ 2 - x + c = (x * y + c) - x + x * (x - y) := by ring
      _ = 0 := by rw [hxy, hyx, sub_self, mul_zero, add_zero]
  · rintro ⟨hyx, hquad⟩; refine ⟨?_, hyx.symm⟩
    calc x * y + c = (x ^ 2 - x + c) + x - x * (x - y) := by ring
      _ = x := by rw [hquad, hyx, sub_self, mul_zero, zero_add, sub_zero]

theorem not_exists_isFixedPt_henonLikeMap_of_not_isSquare {c : ℚ_[p]}
    (h : ¬ IsSquare (1 - 4 * c)) : ¬ ∃ z, Function.IsFixedPt (henonLikeMap c) z := by
  rintro ⟨z, hz⟩; rw [isFixedPt_henonLikeMap_iff] at hz
  refine h ⟨2 * z.1 - 1, ?_⟩
  calc 1 - 4 * c = (2 * z.1 - 1) * (2 * z.1 - 1) - 4 * (z.1 ^ 2 - z.1 + c) := by ring
    _ = (2 * z.1 - 1) * (2 * z.1 - 1) := by rw [hz.2, mul_zero, sub_zero]

theorem isFixedPt_henonLikeMap_unique_of_sub_four_mul_eq_zero {c : ℚ_[p]}
    (h : 1 - 4 * c = 0) (z : ℚ_[p] × ℚ_[p]) :
    Function.IsFixedPt (henonLikeMap c) z ↔ z = (2⁻¹, 2⁻¹) := by
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  rw [isFixedPt_henonLikeMap_iff]; rcases z with ⟨x, y⟩; simp only [Prod.ext_iff]
  constructor
  · rintro ⟨hyx, hq⟩
    have hsq : (2 * x - 1) ^ 2 = 0 := by
      calc (2 * x - 1) ^ 2 = 4 * (x ^ 2 - x + c) + (1 - 4 * c) := by ring
        _ = 0 := by rw [hq, h]; ring
    have hx : x = 2⁻¹ := mul_left_cancel₀ h2 (by
      calc 2 * x = (2 * x - 1) + 1 := by ring
        _ = 2 * 2⁻¹ := by rw [sq_eq_zero_iff.mp hsq, zero_add, mul_inv_cancel₀ h2])
    exact ⟨hx, hyx.trans hx⟩
  · rintro ⟨rfl, rfl⟩; refine ⟨rfl, ?_⟩
    have hc : c = (4 : ℚ_[p])⁻¹ := mul_left_cancel₀ (by norm_num : (4 : ℚ_[p]) ≠ 0) (by
      calc 4 * c = 1 - (1 - 4 * c) := by ring
        _ = 4 * 4⁻¹ := by rw [h, sub_zero]; norm_num)
    rw [hc]; norm_num

theorem isFixedPt_henonLikeMap_iff_of_sq_eq {c q : ℚ_[p]}
    (hq : q ^ 2 = 1 - 4 * c) (z : ℚ_[p] × ℚ_[p]) :
    Function.IsFixedPt (henonLikeMap c) z ↔
      z = ((1 - q) / 2, (1 - q) / 2) ∨ z = ((1 + q) / 2, (1 + q) / 2) := by
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  rw [isFixedPt_henonLikeMap_iff]; rcases z with ⟨x, y⟩; simp only [Prod.ext_iff]
  have hc : c = (1 - q ^ 2) / 4 := mul_left_cancel₀ (by norm_num : (4 : ℚ_[p]) ≠ 0) (by
    calc 4 * c = 1 - (1 - 4 * c) := by ring
      _ = 4 * ((1 - q ^ 2) / 4) := by rw [hq]; ring)
  constructor
  · rintro ⟨hyx, hquad⟩
    have hdiff : (2 * x - 1 - q) * (2 * x - 1 + q) = 0 := by
      calc (2 * x - 1 - q) * (2 * x - 1 + q)
          = 4 * (x ^ 2 - x + c) + (1 - 4 * c - q ^ 2) := by ring
        _ = 0 := by rw [hquad, hq]; ring
    rcases mul_eq_zero.mp hdiff with hmp | hpm
    · right
      have hx : x = (1 + q) / 2 := mul_left_cancel₀ h2 (by
        calc 2 * x = (2 * x - 1 - q) + 2 * ((1 + q) / 2) := by field_simp [h2]; ring
          _ = 2 * ((1 + q) / 2) := by rw [hmp, zero_add])
      exact ⟨hx, hyx.trans hx⟩
    · left
      have hx : x = (1 - q) / 2 := mul_left_cancel₀ h2 (by
        calc 2 * x = (2 * x - 1 + q) + 2 * ((1 - q) / 2) := by field_simp [h2]; ring
          _ = 2 * ((1 - q) / 2) := by rw [hpm, zero_add])
      exact ⟨hx, hyx.trans hx⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨rfl, by rw [hc]; ring⟩

theorem fixedPt_henonLikeMap_ne_of_ne_zero {q : ℚ_[p]} (hq0 : q ≠ 0) :
    ((1 - q) / 2, (1 - q) / 2) ≠ ((1 + q) / 2, (1 + q) / 2) := by
  intro h; have hfst : (1 - q) / 2 = (1 + q) / 2 := (Prod.ext_iff.mp h).1
  have h2 : (2 : ℚ_[p]) ≠ 0 := by norm_num
  have hq2 : 2 * q = 0 := by
    calc 2 * q = 2 * ((1 + q) / 2) - 2 * ((1 - q) / 2) := by ring
      _ = 0 := by rw [← hfst, sub_self]
  exact hq0 ((mul_eq_zero.mp hq2).resolve_left h2)

theorem henonLikeMap_neg_one_cycle (c : ℚ_[p]) :
    henonLikeMap c (-1, -1) = (1 + c, -1) ∧
      (henonLikeMap c)^[2] (-1, -1) = (-1, 1 + c) ∧
      (henonLikeMap c)^[3] (-1, -1) = (-1, -1) := by
  refine ⟨by simp, by simp [Function.iterate_succ_apply'], by simp [Function.iterate_succ_apply']⟩

/-- The single-step backward formula $f_c^{-1}(x, y) = (y, (x - c)/y)$ on $\mathbb{Q}_p^2$. -/
@[expose] noncomputable def backwardStep (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) : ℚ_[p] × ℚ_[p] :=
  (z.2, (z.1 - c) / z.2)

theorem backwardStep_def (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    backwardStep c z = (z.2, (z.1 - c) / z.2) := rfl
@[simp, grind =] theorem backwardStep_apply (c x y : ℚ_[p]) :
    backwardStep c (x, y) = (y, (x - c) / y) := rfl
@[simp, grind =] theorem backwardStep_fst (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    (backwardStep c z).1 = z.2 := rfl
@[simp, grind =] theorem backwardStep_snd (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    (backwardStep c z).2 = (z.1 - c) / z.2 := rfl

theorem henonLikeMap_eq_iff_of_snd_ne_zero {c : ℚ_[p]} {w z : ℚ_[p] × ℚ_[p]} (hz : z.2 ≠ 0) :
    henonLikeMap c w = z ↔ w = backwardStep c z := by
  rcases w with ⟨u, v⟩; rcases z with ⟨x, y⟩; simp only at hz
  simp only [henonLikeMap_apply, backwardStep_apply, Prod.ext_iff]
  constructor
  · rintro ⟨hxy, rfl⟩; exact ⟨rfl, (eq_div_iff hz).mpr (by linear_combination hxy)⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨by rw [mul_div_cancel₀ _ hz, sub_add_cancel], rfl⟩

@[simp] theorem henonLikeMap_backwardStep_of_snd_ne_zero {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z.2 ≠ 0) : henonLikeMap c (backwardStep c z) = z :=
  (henonLikeMap_eq_iff_of_snd_ne_zero hz).mpr rfl

@[simp] theorem backwardStep_henonLikeMap_of_fst_ne_zero {c : ℚ_[p]} {w : ℚ_[p] × ℚ_[p]}
    (hw : w.1 ≠ 0) : backwardStep c (henonLikeMap c w) = w := by
  rcases w with ⟨u, v⟩; simp only at hw; simp [backwardStep_apply, henonLikeMap_apply, hw]

theorem existsUnique_henonLikeMap_eq_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    (∃! w, henonLikeMap c w = z) ↔ z.2 ≠ 0 := by
  constructor
  · rintro ⟨w, hw, huniq⟩ hz0
    rcases z with ⟨x, y⟩; simp only at hz0; subst hz0
    have hxc : x = c := by
      have h1 : w.1 * w.2 + c = x := (Prod.ext_iff.mp hw).1
      have h2 : w.1 = 0 := (Prod.ext_iff.mp hw).2
      rw [h2, zero_mul, zero_add] at h1; exact h1.symm
    subst hxc
    exact zero_ne_one (congrArg Prod.snd ((huniq (0, 0) (by simp)).trans
      (huniq (0, 1) (by simp)).symm))
  · intro hz
    exact ⟨backwardStep c z, henonLikeMap_backwardStep_of_snd_ne_zero hz,
      fun w hw ↦ (henonLikeMap_eq_iff_of_snd_ne_zero hz).mp hw⟩

/-- The domain $\mathsf{Q} \subset \mathbb{Q}_p^2$ of points having a unique $n$-th preimage
under `henonLikeMap c` for every $n \in \mathbb{N}$. -/
@[expose] def backwardDomain (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z | ∀ n : ℕ, ∃! w, (henonLikeMap c)^[n] w = z}
theorem backwardDomain_def (c : ℚ_[p]) :
    backwardDomain c = {z | ∀ n : ℕ, ∃! w, (henonLikeMap c)^[n] w = z} := rfl
theorem mem_backwardDomain_iff_existsUnique (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ backwardDomain c ↔ ∀ n : ℕ, ∃! w, (henonLikeMap c)^[n] w = z := Iff.rfl

private lemma iterate_henonLikeMap_eq_iff_of_forall_snd_ne_zero (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p])
    (n : ℕ) (h : ∀ k < n, ((backwardStep c)^[k] z).2 ≠ 0) (w : ℚ_[p] × ℚ_[p]) :
    (henonLikeMap c)^[n] w = z ↔ w = (backwardStep c)^[n] z := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)),
      Function.iterate_succ_apply']
    exact henonLikeMap_eq_iff_of_snd_ne_zero (h n (Nat.lt_succ_self n))

private lemma existsUnique_iff_of_iff {α : Type*} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    (∃! x, P x) ↔ (∃! x, Q x) := by simp only [ExistsUnique, h]

theorem mem_backwardDomain_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ backwardDomain c ↔ ∀ n : ℕ, ((backwardStep c)^[n] z).2 ≠ 0 := by
  constructor
  · intro hz n
    suffices h : ∀ k : ℕ, ((backwardStep c)^[k] z).2 ≠ 0 ∧
        ∀ w, (henonLikeMap c)^[k] w = z ↔ w = (backwardStep c)^[k] z from (h n).1
    intro k; induction k with
    | zero =>
      exact ⟨by simpa using (existsUnique_henonLikeMap_eq_iff c z).mp (hz 1), fun _ ↦ by simp⟩
    | succ k ih =>
      have hk1 : ∃! w, (henonLikeMap c)^[k + 1 + 1] w = z := hz (k + 2)
      have hstep : (∃! w, (henonLikeMap c)^[k + 1 + 1] w = z) ↔
          ∃! w, henonLikeMap c w = (backwardStep c)^[k + 1] z :=
        existsUnique_iff_of_iff fun w ↦ by
          rw [Function.iterate_add_apply (henonLikeMap c) k 2 w,
            Function.iterate_succ_apply' (henonLikeMap c) 1 w, Function.iterate_one,
            ih.2 (henonLikeMap c (henonLikeMap c w)),
            henonLikeMap_eq_iff_of_snd_ne_zero ih.1, Function.iterate_succ_apply']
      have hsnd : ((backwardStep c)^[k + 1] z).2 ≠ 0 :=
        (existsUnique_henonLikeMap_eq_iff c ((backwardStep c)^[k + 1] z)).mp (hstep.mp hk1)
      refine ⟨hsnd, fun w ↦ ?_⟩
      rw [Function.iterate_succ_apply, ih.2 (henonLikeMap c w), Function.iterate_succ_apply',
        henonLikeMap_eq_iff_of_snd_ne_zero ih.1]
  · intro h n
    exact ⟨(backwardStep c)^[n] z,
      (iterate_henonLikeMap_eq_iff_of_forall_snd_ne_zero c z n (fun k _ ↦ h k) _).mpr rfl,
      fun w hw ↦ (iterate_henonLikeMap_eq_iff_of_forall_snd_ne_zero c z n (fun k _ ↦ h k) w).mp hw⟩

theorem mem_backwardDomain_iff_snd_ne_zero_and_fst_ne (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ backwardDomain c ↔ z.2 ≠ 0 ∧ ∀ n : ℕ, ((backwardStep c)^[n] z).1 ≠ c := by
  rw [mem_backwardDomain_iff]
  constructor
  · intro h; refine ⟨by simpa using h 0, fun n hfst ↦ ?_⟩
    have hn1 := h (n + 1)
    rw [Function.iterate_succ_apply', backwardStep_snd, hfst, sub_self, zero_div] at hn1
    exact hn1 rfl
  · rintro ⟨hz2, hfst⟩ n; induction n with
    | zero => simpa using hz2
    | succ n ih =>
      rw [Function.iterate_succ_apply', backwardStep_snd]
      exact div_ne_zero (sub_ne_zero.mpr (hfst n)) ih

theorem henonLikeMap_iterate_backwardStep_iterate {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) (n : ℕ) :
    (henonLikeMap c)^[n] ((backwardStep c)^[n] z) = z :=
  (iterate_henonLikeMap_eq_iff_of_forall_snd_ne_zero c z n
    (fun k _ ↦ (mem_backwardDomain_iff c z).mp hz k) _).mpr rfl

theorem backwardStep_mem_backwardDomain {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) : backwardStep c z ∈ backwardDomain c := by
  rw [mem_backwardDomain_iff] at hz ⊢
  intro n; rw [← Function.iterate_succ_apply]; exact hz (n + 1)

theorem backwardStep_iterate_mem_backwardDomain {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) (n : ℕ) : (backwardStep c)^[n] z ∈ backwardDomain c := by
  induction n with
  | zero => simpa using hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact backwardStep_mem_backwardDomain ih

theorem backwardStep_mem_backwardDomain_iff {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (hz2 : z.2 ≠ 0) :
    backwardStep c z ∈ backwardDomain c ↔ z ∈ backwardDomain c := by
  rw [mem_backwardDomain_iff, mem_backwardDomain_iff]
  constructor
  · intro h n; cases n with
    | zero => simpa using hz2
    | succ n => rw [Function.iterate_succ_apply]; exact h n
  · intro h n; rw [← Function.iterate_succ_apply]; exact h (n + 1)

theorem henonLikeMap_mem_backwardDomain {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) (hz1 : z.1 ≠ 0) : henonLikeMap c z ∈ backwardDomain c := by
  rw [← backwardStep_mem_backwardDomain_iff (c := c) (z := henonLikeMap c z) (by simpa using hz1),
    backwardStep_henonLikeMap_of_fst_ne_zero hz1]
  exact hz

private lemma backwardStep_neg_one_one (c : ℚ_[p]) :
    (backwardStep c)^[1] (-1, -1) = (-1, 1 + c) := by
  simp [backwardStep_apply]; ring

private lemma backwardStep_neg_one_two {c : ℚ_[p]} (hc : c ≠ -1) :
    (backwardStep c)^[2] (-1, -1) = (1 + c, -1) := by
  have h1c_ne : (1 + c : ℚ_[p]) ≠ 0 := fun h0 ↦ hc (by linear_combination h0)
  rw [Function.iterate_succ_apply', backwardStep_neg_one_one]
  simp only [backwardStep_apply, Prod.ext_iff, true_and]
  rw [show (-1 - c : ℚ_[p]) = -(1 + c) by ring, neg_div, div_self h1c_ne]

private lemma iterate_backwardStep_neg_one_mod_three {c : ℚ_[p]} (hc : c ≠ -1) (k : ℕ) :
    (backwardStep c)^[k] (-1, -1) = (backwardStep c)^[k % 3] (-1, -1) := by
  have h3c : (backwardStep c)^[3] (-1, -1) = (-1, -1) := by
    rw [Function.iterate_succ_apply', backwardStep_neg_one_two hc]; simp [backwardStep_apply]
  induction k using Nat.strong_induction_on with | ind k ih =>
  by_cases hk : k < 3
  · rw [Nat.mod_eq_of_lt hk]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hk)
    rw [Function.iterate_add_apply, h3c, ih m (by omega)]; congr 1; omega

theorem neg_one_mem_backwardDomain_iff (c : ℚ_[p]) : (-1, -1) ∈ backwardDomain c ↔ c ≠ -1 := by
  rw [mem_backwardDomain_iff]
  constructor
  · intro h hc; have h1 := h 1; rw [backwardStep_neg_one_one, hc] at h1; exact h1 (by simp)
  · intro hc n
    have h1c_ne : (1 + c : ℚ_[p]) ≠ 0 := fun h0 ↦ hc (by linear_combination h0)
    rw [iterate_backwardStep_neg_one_mod_three hc n]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases n % 3
    · simp
    · rw [backwardStep_neg_one_one]; exact h1c_ne
    · rw [backwardStep_neg_one_two hc]; norm_num

/-- The backward filled Julia set $\mathcal{K}^-(f_c) \subset \mathsf{Q}$. -/
@[expose] def backwardJuliaSet (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c |
    Bornology.IsBounded ((fun n : ℕ ↦ (backwardStep c)^[n] z) '' Set.Ici 1)}
theorem backwardJuliaSet_def (c : ℚ_[p]) :
    backwardJuliaSet c = {z ∈ backwardDomain c |
      Bornology.IsBounded ((fun n : ℕ ↦ (backwardStep c)^[n] z) '' Set.Ici 1)} := rfl
@[simp, grind =] theorem mem_backwardJuliaSet_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ backwardJuliaSet c ↔ z ∈ backwardDomain c ∧
      Bornology.IsBounded ((fun n : ℕ ↦ (backwardStep c)^[n] z) '' Set.Ici 1) := Iff.rfl

theorem backwardJuliaSet_subset_backwardDomain (c : ℚ_[p]) :
    backwardJuliaSet c ⊆ backwardDomain c := fun _ hz ↦ hz.1

theorem mem_backwardJuliaSet_iff_range (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ backwardJuliaSet c ↔ z ∈ backwardDomain c ∧
      Bornology.IsBounded (Set.range fun n : ℕ ↦ (backwardStep c)^[n] z) := by
  have hunion : Set.range (fun n : ℕ ↦ (backwardStep c)^[n] z) =
      insert z ((fun n : ℕ ↦ (backwardStep c)^[n] z) '' Set.Ici 1) := by
    ext w; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨n, rfl⟩; cases n with
      | zero => left; simp
      | succ n => right; exact ⟨n + 1, Nat.succ_pos n, rfl⟩
    · rintro (rfl | ⟨n, _, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n, rfl⟩
  rw [mem_backwardJuliaSet_iff, hunion, Bornology.isBounded_insert]

theorem backwardStep_mem_backwardJuliaSet_iff {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) :
    backwardStep c z ∈ backwardJuliaSet c ↔ z ∈ backwardJuliaSet c := by
  rw [mem_backwardJuliaSet_iff_range, mem_backwardJuliaSet_iff_range]
  have hQ : backwardStep c z ∈ backwardDomain c := backwardStep_mem_backwardDomain hz
  have hrange : Set.range (fun n : ℕ ↦ (backwardStep c)^[n] z) =
      insert z (Set.range fun n : ℕ ↦ (backwardStep c)^[n] (backwardStep c z)) := by
    ext w; simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨n, rfl⟩; cases n with
      | zero => left; simp
      | succ n => right; exact ⟨n, by rw [← Function.iterate_succ_apply]⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n + 1, by rw [Function.iterate_succ_apply]⟩
  rw [hrange, Bornology.isBounded_insert]
  exact ⟨fun h ↦ ⟨hz, h.2⟩, fun h ↦ ⟨hQ, h.2⟩⟩

theorem backwardStep_iterate_mem_backwardJuliaSet_iff {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardDomain c) (n : ℕ) :
    (backwardStep c)^[n] z ∈ backwardJuliaSet c ↔ z ∈ backwardJuliaSet c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      backwardStep_mem_backwardJuliaSet_iff (backwardStep_iterate_mem_backwardDomain hz n), ih]

theorem henonLikeMap_mem_backwardJuliaSet {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (hz : z ∈ backwardJuliaSet c) (hz1 : z.1 ≠ 0) :
    henonLikeMap c z ∈ backwardJuliaSet c := by
  have hQ : henonLikeMap c z ∈ backwardDomain c := henonLikeMap_mem_backwardDomain hz.1 hz1
  rw [← backwardStep_mem_backwardJuliaSet_iff hQ, backwardStep_henonLikeMap_of_fst_ne_zero hz1]
  exact hz

theorem notMem_backwardJuliaSet_of_tendsto_norm_atTop {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]}
    (ht : Tendsto (fun n : ℕ ↦ ‖(backwardStep c)^[n] z‖) atTop atTop) :
    z ∉ backwardJuliaSet c := by
  intro hz; rw [mem_backwardJuliaSet_iff_range] at hz
  obtain ⟨r, hr⟩ := hz.2.subset_closedBall (0 : ℚ_[p] × ℚ_[p])
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp ht) (r + 1)
  have hmem : (backwardStep c)^[N] z ∈ Metric.closedBall (0 : ℚ_[p] × ℚ_[p]) r := hr ⟨N, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [hN N le_rfl]

theorem subset_backwardJuliaSet_of_mapsTo_isBounded {c : ℚ_[p]} {S : Set (ℚ_[p] × ℚ_[p])}
    (hQ : S ⊆ backwardDomain c) (hinv : Set.MapsTo (backwardStep c) S S)
    (hbdd : Bornology.IsBounded S) : S ⊆ backwardJuliaSet c := by
  intro z hz; rw [mem_backwardJuliaSet_iff_range]
  refine ⟨hQ hz, hbdd.subset ?_⟩
  rintro _ ⟨n, rfl⟩; exact hinv.iterate n hz

theorem neg_one_mem_backwardJuliaSet {c : ℚ_[p]} (hc : c ≠ -1) :
    (-1, -1) ∈ backwardJuliaSet c := by
  rw [mem_backwardJuliaSet_iff_range]
  refine ⟨(neg_one_mem_backwardDomain_iff c).mpr hc, ?_⟩
  have hsub : (Set.range fun n : ℕ ↦ (backwardStep c)^[n] (-1, -1)) ⊆
      ({(-1, -1), (-1, 1 + c), (1 + c, -1)} : Set (ℚ_[p] × ℚ_[p])) := by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [iterate_backwardStep_neg_one_mod_three hc n]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    interval_cases n % 3
    · simp
    · rw [backwardStep_neg_one_one]; simp
    · rw [backwardStep_neg_one_two hc]; simp
  exact (by simp : ({(-1, -1), (-1, 1 + c), (1 + c, -1)} :
    Set (ℚ_[p] × ℚ_[p])).Finite).isBounded.subset hsub

theorem norm_backwardStep_snd_of_norm_ne {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (hne : ‖z.1‖ ≠ ‖c‖) :
    ‖(backwardStep c z).2‖ = max ‖z.1‖ ‖c‖ / ‖z.2‖ := by
  rw [backwardStep_snd, norm_div, sub_eq_add_neg,
    Padic.add_eq_max_of_ne (by simpa [norm_neg] using hne), norm_neg]

theorem norm_backwardStep_snd_of_norm_lt {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (hlt : ‖c‖ < ‖z.1‖) :
    ‖(backwardStep c z).2‖ = ‖z.1‖ / ‖z.2‖ := by
  rw [norm_backwardStep_snd_of_norm_ne hlt.ne', max_eq_left hlt.le]

theorem norm_backwardStep_snd_of_lt_norm {c : ℚ_[p]} {z : ℚ_[p] × ℚ_[p]} (hlt : ‖z.1‖ < ‖c‖) :
    ‖(backwardStep c z).2‖ = ‖c‖ / ‖z.2‖ := by
  rw [norm_backwardStep_snd_of_norm_ne hlt.ne, max_eq_right hlt.le]

end HenonMap

/-! ### Section 4: Shifted Fibonacci Sequence, Cassini Identities, Golden-Ratio Convergents -/

section ShiftedFibonacci

/-- The paper's shifted Fibonacci sequence $(F_n)_{n \ge 0}$ with $F_0 = F_1 = 1$. -/
@[expose] def paperFib (n : ℕ) : ℕ := Nat.fib (n + 1)

theorem paperFib_def (n : ℕ) : paperFib n = Nat.fib (n + 1) := rfl
@[simp, grind =] theorem paperFib_zero : paperFib 0 = 1 := rfl
@[simp, grind =] theorem paperFib_one : paperFib 1 = 1 := rfl
@[simp, grind =] theorem paperFib_two : paperFib 2 = 2 := rfl
theorem paperFib_add_two (n : ℕ) : paperFib (n + 2) = paperFib (n + 1) + paperFib n := by
  simp only [paperFib_def]; rw [Nat.fib_add_two, add_comm]
@[simp] theorem paperFib_pos (n : ℕ) : 0 < paperFib n := Nat.fib_pos.mpr (Nat.succ_pos n)
theorem paperFib_pos_real (n : ℕ) : (0 : ℝ) < (paperFib n : ℝ) := Nat.cast_pos.mpr (paperFib_pos n)
theorem paperFib_mono : Monotone paperFib := fun _ _ h ↦ Nat.fib_mono (Nat.add_le_add_right h 1)
theorem paperFib_le_succ (n : ℕ) : paperFib n ≤ paperFib (n + 1) := paperFib_mono (Nat.le_succ n)

theorem paperFib_cassini (n : ℕ) :
    (paperFib (n + 2) : ℤ) * paperFib n - (paperFib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 2) := by
  induction n with
  | zero => simp [paperFib_def, Nat.fib_add_two]
  | succ n ih =>
    have hrec : (paperFib (n + 3) : ℤ) = (paperFib (n + 2) : ℤ) + paperFib (n + 1) := by
      exact_mod_cast paperFib_add_two (n + 1)
    have hrec' : (paperFib (n + 2) : ℤ) = (paperFib (n + 1) : ℤ) + paperFib n := by
      exact_mod_cast paperFib_add_two n
    calc (paperFib (n + 3) : ℤ) * paperFib (n + 1) - (paperFib (n + 2) : ℤ) ^ 2
        = -((paperFib (n + 2) : ℤ) * paperFib n - (paperFib (n + 1) : ℤ) ^ 2) := by
          linear_combination (paperFib (n + 1) : ℤ) * hrec - (paperFib (n + 2) : ℤ) * hrec'
      _ = (-1 : ℤ) ^ (n + 3) := by rw [ih, pow_succ]; ring

theorem paperFib_relation_two (n : ℕ) :
    (paperFib (n + 3) : ℤ) * paperFib n - (paperFib (n + 2) : ℤ) * paperFib (n + 1) =
      (-1 : ℤ) ^ (n + 2) := by
  have hrec : (paperFib (n + 3) : ℤ) = (paperFib (n + 2) : ℤ) + paperFib (n + 1) := by
    exact_mod_cast paperFib_add_two (n + 1)
  have hrec' : (paperFib (n + 2) : ℤ) = (paperFib (n + 1) : ℤ) + paperFib n := by
    exact_mod_cast paperFib_add_two n
  calc (paperFib (n + 3) : ℤ) * paperFib n - (paperFib (n + 2) : ℤ) * paperFib (n + 1)
      = (paperFib (n + 2) : ℤ) * paperFib n - (paperFib (n + 1) : ℤ) ^ 2 := by
        linear_combination (paperFib n : ℤ) * hrec - (paperFib (n + 1) : ℤ) * hrec'
    _ = (-1 : ℤ) ^ (n + 2) := paperFib_cassini n

theorem paperFib_cassini_even (n : ℕ) :
    (paperFib (2 * n + 2) : ℤ) * paperFib (2 * n) - (paperFib (2 * n + 1) : ℤ) ^ 2 = 1 := by
  simpa [show 2 * n + 2 = 2 * (n + 1) by omega] using paperFib_cassini (2 * n)

theorem paperFib_cassini_odd {n : ℕ} (hn : 1 ≤ n) :
    (paperFib (2 * n) : ℤ) ^ 2 - (paperFib (2 * n + 1) : ℤ) * paperFib (2 * n - 1) = 1 := by
  have h := paperFib_cassini (2 * n - 1)
  have hpow : (-1 : ℤ) ^ (2 * n - 1 + 2) = -1 := by
    rw [show 2 * n - 1 + 2 = 2 * n + 1 by omega]; exact Odd.neg_one_pow ⟨n, rfl⟩
  rw [hpow, show 2 * n - 1 + 2 = 2 * n + 1 by omega, show 2 * n - 1 + 1 = 2 * n by omega] at h
  linarith

theorem paperFib_cross_even {n : ℕ} (hn : 1 ≤ n) :
    (paperFib (2 * n + 1) : ℤ) * paperFib (2 * n - 2) -
      (paperFib (2 * n) : ℤ) * paperFib (2 * n - 1) = 1 := by
  have h := paperFib_relation_two (2 * n - 2)
  have hpow : (-1 : ℤ) ^ (2 * n - 2 + 2) = 1 := by
    rw [show 2 * n - 2 + 2 = 2 * n by omega]; exact Even.neg_one_pow ⟨n, by omega⟩
  rw [hpow, show 2 * n - 2 + 3 = 2 * n + 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega,
    show 2 * n - 2 + 1 = 2 * n - 1 by omega] at h
  exact h

theorem paperFib_cross_odd {n : ℕ} (hn : 1 ≤ n) :
    (paperFib (2 * n + 1) : ℤ) * paperFib (2 * n) -
      (paperFib (2 * n + 2) : ℤ) * paperFib (2 * n - 1) = 1 := by
  have h := paperFib_relation_two (2 * n - 1)
  have hpow : (-1 : ℤ) ^ (2 * n - 1 + 2) = -1 := by
    rw [show 2 * n - 1 + 2 = 2 * n + 1 by omega]; exact Odd.neg_one_pow ⟨n, rfl⟩
  rw [hpow, show 2 * n - 1 + 3 = 2 * n + 2 by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega,
    show 2 * n - 1 + 1 = 2 * n by omega] at h
  linarith

theorem paperFib_cross_succ_even (n : ℕ) :
    (paperFib (2 * n + 3) : ℤ) * paperFib (2 * n) -
      (paperFib (2 * n + 2) : ℤ) * paperFib (2 * n + 1) = 1 := by
  simpa [show 2 * n + 2 = 2 * (n + 1) by omega] using paperFib_relation_two (2 * n)

theorem paperFib_div_even_lt_succ (n : ℕ) :
    (paperFib (2 * n + 1) : ℝ) / paperFib (2 * n) <
      (paperFib (2 * n + 3) : ℝ) / paperFib (2 * n + 2) := by
  rw [div_lt_div_iff₀ (paperFib_pos_real _) (paperFib_pos_real _)]
  have hcross : (paperFib (2 * n + 3) : ℝ) * paperFib (2 * n) -
      (paperFib (2 * n + 2) : ℝ) * paperFib (2 * n + 1) = 1 := by
    exact_mod_cast paperFib_cross_succ_even n
  linarith

theorem paperFib_div_even_strictMono :
    StrictMono fun n : ℕ ↦ (paperFib (2 * n + 1) : ℝ) / paperFib (2 * n) :=
  strictMono_nat_of_lt_succ paperFib_div_even_lt_succ

theorem paperFib_div_odd_succ_lt (n : ℕ) :
    (paperFib (2 * n + 4) : ℝ) / paperFib (2 * n + 3) <
      (paperFib (2 * n + 2) : ℝ) / paperFib (2 * n + 1) := by
  rw [div_lt_div_iff₀ (paperFib_pos_real _) (paperFib_pos_real _)]
  have hrel : (paperFib (2 * n + 3) : ℝ) * paperFib (2 * n + 2) -
      (paperFib (2 * n + 4) : ℝ) * paperFib (2 * n + 1) = 1 := by
    have h := paperFib_cross_odd (n := n + 1) (by omega)
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega, show 2 * (n + 1) = 2 * n + 2 by omega] at h
    exact_mod_cast h
  linarith

theorem paperFib_div_odd_strictAnti :
    StrictAnti fun n : ℕ ↦ (paperFib (2 * n + 2) : ℝ) / paperFib (2 * n + 1) :=
  strictAnti_nat_of_succ_lt paperFib_div_odd_succ_lt

private lemma paperFib_succ_sub_goldenRatio_mul (m : ℕ) :
    (paperFib (m + 1) : ℝ) - Real.goldenRatio * (paperFib m : ℝ) = Real.goldenConj ^ (m + 1) := by
  simpa [paperFib_def] using Real.fib_succ_sub_goldenRatio_mul_fib (m + 1)

theorem paperFib_div_lt_goldenRatio (n : ℕ) :
    (paperFib (2 * n + 1) : ℝ) / paperFib (2 * n) < Real.goldenRatio := by
  rw [div_lt_iff₀ (paperFib_pos_real _), ← sub_lt_zero, paperFib_succ_sub_goldenRatio_mul (2 * n)]
  have hpow : 0 < (-Real.goldenConj) ^ (2 * n + 1) := pow_pos (neg_pos.mpr Real.goldenConj_neg) _
  have heq : (-Real.goldenConj) ^ (2 * n + 1) = -(Real.goldenConj ^ (2 * n + 1)) := by
    rw [neg_pow, Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul]
  linarith

theorem goldenRatio_lt_paperFib_div (n : ℕ) :
    Real.goldenRatio < (paperFib (2 * n + 2) : ℝ) / paperFib (2 * n + 1) := by
  rw [lt_div_iff₀ (paperFib_pos_real _), ← sub_pos, paperFib_succ_sub_goldenRatio_mul (2 * n + 1)]
  have heq : Real.goldenConj ^ (2 * n + 2) = (-Real.goldenConj) ^ (2 * n + 2) := by
    rw [neg_pow, Even.neg_one_pow ⟨n + 1, by omega⟩, one_mul]
  rw [heq]; exact pow_pos (neg_pos.mpr Real.goldenConj_neg) _

theorem tendsto_paperFib_succ_div_goldenRatio :
    Tendsto (fun m : ℕ ↦ (paperFib (m + 1) : ℝ) / paperFib m) atTop (𝓝 Real.goldenRatio) := by
  have hsub : ∀ m : ℕ, (paperFib (m + 1) : ℝ) / paperFib m - Real.goldenRatio =
      Real.goldenConj ^ (m + 1) / paperFib m := fun m ↦ by
    have hpos : (0 : ℝ) < paperFib m := paperFib_pos_real m
    calc (paperFib (m + 1) : ℝ) / paperFib m - Real.goldenRatio
        = ((paperFib (m + 1) : ℝ) - Real.goldenRatio * paperFib m) / paperFib m := by
          rw [sub_div, mul_div_cancel_right₀ _ hpos.ne']
      _ = Real.goldenConj ^ (m + 1) / paperFib m := by rw [paperFib_succ_sub_goldenRatio_mul]
  have hzero : Tendsto (fun m : ℕ ↦ Real.goldenConj ^ (m + 1) / paperFib m) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ Real.goldenConj ^ (m + 1)) atTop (𝓝 0) := by
      have habs : |Real.goldenConj| < 1 :=
        abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, Real.goldenConj_neg.trans zero_lt_one⟩
      exact (tendsto_pow_atTop_nhds_zero_iff.mpr habs).comp (tendsto_add_atTop_nat 1)
    have hbound : ∀ m : ℕ, |Real.goldenConj ^ (m + 1) / paperFib m| ≤
        |Real.goldenConj ^ (m + 1)| := fun m ↦ by
      rw [abs_div, Nat.abs_cast]
      exact div_le_self (abs_nonneg _) (by exact_mod_cast paperFib_pos m)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hpow.abs.neg)
      (by simpa using hpow.abs)
      (Eventually.of_forall fun m ↦ neg_le_of_abs_le (hbound m))
      (Eventually.of_forall fun m ↦ le_trans (le_abs_self _) (hbound m))
  have hadd : Tendsto (fun m : ℕ ↦ Real.goldenConj ^ (m + 1) / paperFib m + Real.goldenRatio)
      atTop (𝓝 Real.goldenRatio) := by
    simpa using hzero.add_const Real.goldenRatio
  refine hadd.congr fun m ↦ ?_; linarith [hsub m]

theorem tendsto_paperFib_div_succ_goldenRatio_inv :
    Tendsto (fun m : ℕ ↦ (paperFib m : ℝ) / paperFib (m + 1)) atTop
      (𝓝 (Real.goldenRatio)⁻¹) := by
  have heq : (fun m : ℕ ↦ (paperFib m : ℝ) / paperFib (m + 1)) =
      fun m : ℕ ↦ ((paperFib (m + 1) : ℝ) / paperFib m)⁻¹ := by ext m; rw [inv_div]
  rw [heq]; exact tendsto_paperFib_succ_div_goldenRatio.inv₀ Real.goldenRatio_ne_zero

theorem exists_paperFib_ratio_bracket_lt {r : ℝ} (hr : r < (Real.goldenRatio)⁻¹) :
    ∃ n : ℕ, 1 ≤ n ∧ r < (paperFib (2 * n) : ℝ) / paperFib (2 * n + 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ (paperFib (2 * n) : ℝ) / paperFib (2 * n + 1)) atTop
      (𝓝 (Real.goldenRatio)⁻¹) :=
    tendsto_paperFib_div_succ_goldenRatio_inv.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds hr)).exists_forall_of_atTop
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

theorem exists_paperFib_ratio_bracket_gt {r : ℝ} (hr : (Real.goldenRatio)⁻¹ < r) :
    ∃ n : ℕ, 1 ≤ n ∧ (paperFib (2 * n - 1) : ℝ) / paperFib (2 * n) < r := by
  have hlim : Tendsto (fun n : ℕ ↦ (paperFib (2 * n - 1) : ℝ) / paperFib (2 * n)) atTop
      (𝓝 (Real.goldenRatio)⁻¹) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun n : ℕ ↦ (paperFib (2 * (n + 1) - 1) : ℝ) / paperFib (2 * (n + 1))) =
        fun n : ℕ ↦ (paperFib (2 * n + 1) : ℝ) / paperFib (2 * n + 2) := by
      ext n; rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
    rw [heq]
    exact tendsto_paperFib_div_succ_goldenRatio_inv.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hr)).exists_forall_of_atTop
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

theorem goldenRatio_inv_lt_paperFib_div (n : ℕ) :
    (Real.goldenRatio)⁻¹ < (paperFib (2 * n) : ℝ) / paperFib (2 * n + 1) := by
  rw [← inv_div]
  exact inv_strictAnti₀ (div_pos (paperFib_pos_real _) (paperFib_pos_real _))
    (paperFib_div_lt_goldenRatio n)

theorem paperFib_div_lt_goldenRatio_inv (n : ℕ) :
    (paperFib (2 * n + 1) : ℝ) / paperFib (2 * n + 2) < (Real.goldenRatio)⁻¹ := by
  rw [← inv_div]
  exact inv_strictAnti₀ Real.goldenRatio_pos (goldenRatio_lt_paperFib_div n)

end ShiftedFibonacci

/-! ### Section 5: Real-Power Equivalence Helpers & Partition Sets -/

section RpowHelpers

theorem eq_rpow_inv_iff_pow_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    b = a ^ ((k : ℝ)⁻¹) ↔ b ^ k = a := by
  rw [Real.eq_rpow_inv hb ha (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_natCast]

theorem lt_rpow_inv_iff_pow_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    b < a ^ ((k : ℝ)⁻¹) ↔ b ^ k < a := by
  rw [Real.lt_rpow_inv_iff_of_pos hb ha (Nat.cast_pos.mpr hk), Real.rpow_natCast]

theorem rpow_inv_lt_iff_lt_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    a ^ ((k : ℝ)⁻¹) < b ↔ a < b ^ k := by
  rw [Real.rpow_inv_lt_iff_of_pos ha hb (Nat.cast_pos.mpr hk), Real.rpow_natCast]

end RpowHelpers

section PartitionSets

variable {p : ℕ} [Fact p.Prime]

/-! #### Small-parameter sets (`‖c‖ < 1`, Section 3 & Section 4) -/

/-- Unit-sphere locus `{(x, y) ∈ Q | ‖x‖ = 1 ∧ ‖y‖ = 1}`. -/
@[expose] def unitSphereSet (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1}
theorem unitSphereSet_def (c : ℚ_[p]) :
    unitSphereSet c = {z ∈ backwardDomain c | ‖z.1‖ = 1 ∧ ‖z.2‖ = 1} := rfl
@[simp, grind =] theorem mem_unitSphereSet_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitSphereSet c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := Iff.rfl

/-- Parameter-sphere locus `{(x, y) ∈ Q | ‖x‖ = ‖c‖ ∧ ‖y‖ = ‖c‖}`. -/
@[expose] def paramSphereSet (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ = ‖c‖ ∧ ‖z.2‖ = ‖c‖}
theorem paramSphereSet_def (c : ℚ_[p]) :
    paramSphereSet c = {z ∈ backwardDomain c | ‖z.1‖ = ‖c‖ ∧ ‖z.2‖ = ‖c‖} := rfl
@[simp, grind =] theorem mem_paramSphereSet_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ paramSphereSet c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ = ‖c‖ ∧ ‖z.2‖ = ‖c‖ := Iff.rfl

/-- Small-parameter outer region `{(x, y) ∈ Q | 1 < ‖x‖ ∧ 1 < ‖y‖}`. -/
@[expose] def smallParamB (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ 1 < ‖z.2‖}
theorem smallParamB_def (c : ℚ_[p]) :
    smallParamB c = {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ 1 < ‖z.2‖} := rfl
@[simp, grind =] theorem mem_smallParamB_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ smallParamB c ↔ z ∈ backwardDomain c ∧ 1 < ‖z.1‖ ∧ 1 < ‖z.2‖ := Iff.rfl

/-- Small-parameter inner region `{(x, y) ∈ Q | ‖x‖ < 1 ∧ ‖y‖ < 1} \ paramSphereSet c`. -/
@[expose] def smallParamP (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1} \ paramSphereSet c
theorem smallParamP_def (c : ℚ_[p]) :
    smallParamP c = {z ∈ backwardDomain c | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1} \ paramSphereSet c := rfl
@[simp, grind =] theorem mem_smallParamP_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ smallParamP c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 ∧
      ¬ (‖z.1‖ = ‖c‖ ∧ ‖z.2‖ = ‖c‖) := by
  simp only [smallParamP_def, Set.mem_sdiff, Set.mem_ofPred_eq, mem_paramSphereSet_iff]; tauto

/-- Complementary small-parameter region in `backwardDomain c`. -/
@[expose] def smallParamA (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  backwardDomain c \ (smallParamB c ∪ smallParamP c ∪ paramSphereSet c ∪ unitSphereSet c)
theorem smallParamA_def (c : ℚ_[p]) :
    smallParamA c =
      backwardDomain c \
        (smallParamB c ∪ smallParamP c ∪ paramSphereSet c ∪ unitSphereSet c) := rfl
@[simp, grind =] theorem mem_smallParamA_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ smallParamA c ↔ z ∈ backwardDomain c ∧ z ∉ smallParamB c ∧ z ∉ smallParamP c ∧
      z ∉ paramSphereSet c ∧ z ∉ unitSphereSet c := by
  simp only [smallParamA_def, Set.mem_sdiff, Set.mem_union, not_or]; tauto

/-! #### Large-parameter sets (`‖c‖ > 1`) -/

/-- Core invariant box `{(x, y) ∈ Q | ‖x‖ < ‖c‖ ∧ 1 < ‖y‖ < ‖c‖}` for `1 < ‖c‖`. -/
@[expose] def largeParamJ0 (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ < ‖c‖}
theorem largeParamJ0_def (c : ℚ_[p]) :
    largeParamJ0 c = {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ < ‖c‖} := rfl
@[simp, grind =] theorem mem_largeParamJ0_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamJ0 c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ < ‖c‖ ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ < ‖c‖ := Iff.rfl

/-- Sequence of preimage regions `(J_i)` absorbing into `largeParamJ0 c` for `1 < ‖c‖`. -/
@[expose] def largeParamJ (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => largeParamJ0 c
  | 1 => {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.2‖ < ‖c‖ ∧ ‖z.2‖ < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ * ‖z.2‖}
  | 2 => {z ∈ backwardDomain c |
      ‖c‖ < ‖z.2‖ ∧ ‖z.1‖ < ‖c‖ * ‖z.2‖ ∧ ‖z.1‖ < ‖z.2‖ ^ 2 ∧ ‖z.2‖ ^ 2 < ‖c‖ * ‖z.1‖}
  | k + 3 => let n := k / 2 + 1
    if Even k then {z ∈ backwardDomain c |
      ‖c‖ * ‖z.2‖ ^ paperFib (2 * n - 1) < ‖z.1‖ ^ paperFib (2 * n - 2) ∧
        ‖z.2‖ ^ paperFib (2 * n) < ‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1) ∧
        ‖z.2‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ^ paperFib (2 * n) ∧
        ‖z.1‖ ^ paperFib (2 * n) < ‖c‖ * ‖z.2‖ ^ paperFib (2 * n + 1)}
    else {z ∈ backwardDomain c |
      ‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1) < ‖z.2‖ ^ paperFib (2 * n) ∧
        ‖z.1‖ ^ paperFib (2 * n) < ‖c‖ * ‖z.2‖ ^ paperFib (2 * n + 1) ∧
        ‖z.1‖ ^ paperFib (2 * n + 1) < ‖z.2‖ ^ paperFib (2 * n + 2) ∧
        ‖z.2‖ ^ paperFib (2 * n + 2) < ‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)}

@[simp, grind =] theorem largeParamJ_zero (c : ℚ_[p]) : largeParamJ c 0 = largeParamJ0 c := rfl
@[simp, grind =] theorem mem_largeParamJ_one_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamJ c 1 ↔ z ∈ backwardDomain c ∧
      ‖c‖ < ‖z.1‖ ∧ ‖z.2‖ < ‖c‖ ∧ ‖z.2‖ < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ * ‖z.2‖ := Iff.rfl
@[simp, grind =] theorem mem_largeParamJ_two_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamJ c 2 ↔ z ∈ backwardDomain c ∧
      ‖c‖ < ‖z.2‖ ∧ ‖z.1‖ < ‖c‖ * ‖z.2‖ ∧ ‖z.1‖ < ‖z.2‖ ^ 2 ∧ ‖z.2‖ ^ 2 < ‖c‖ * ‖z.1‖ := Iff.rfl
@[simp, grind =]
theorem mem_largeParamJ_two_mul_add_three_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamJ c (2 * n + 3) ↔ z ∈ backwardDomain c ∧
      ‖c‖ * ‖z.2‖ ^ paperFib (2 * (n + 1) - 1) < ‖z.1‖ ^ paperFib (2 * (n + 1) - 2) ∧
      ‖z.2‖ ^ paperFib (2 * (n + 1)) < ‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 1) ∧
      ‖z.2‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.1‖ ^ paperFib (2 * (n + 1)) ∧
      ‖z.1‖ ^ paperFib (2 * (n + 1)) < ‖c‖ * ‖z.2‖ ^ paperFib (2 * (n + 1) + 1) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp only [largeParamJ, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2), Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamJ_two_mul_add_four_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamJ c (2 * n + 4) ↔ z ∈ backwardDomain c ∧
      ‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 1) < ‖z.2‖ ^ paperFib (2 * (n + 1)) ∧
      ‖z.1‖ ^ paperFib (2 * (n + 1)) < ‖c‖ * ‖z.2‖ ^ paperFib (2 * (n + 1) + 1) ∧
      ‖z.1‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.2‖ ^ paperFib (2 * (n + 1) + 2) ∧
      ‖z.2‖ ^ paperFib (2 * (n + 1) + 2) < ‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) + 1) := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 + 1 = n + 1 := by omega
  rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega]
  simp only [largeParamJ, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Union `⋃ i, largeParamJ c i` of all large-parameter invariant regions. -/
@[expose] def largeParamJUnion (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) := ⋃ i : ℕ, largeParamJ c i
theorem largeParamJUnion_def (c : ℚ_[p]) : largeParamJUnion c = ⋃ i : ℕ, largeParamJ c i := rfl
@[simp, grind =] theorem mem_largeParamJUnion_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamJUnion c ↔ ∃ i : ℕ, z ∈ largeParamJ c i := Set.mem_iUnion

/-- Initial boundary set `C_0` of the large-parameter partition. -/
@[expose] def largeParamC0 (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ (‖z.2‖ = 1 ∨ ‖z.2‖ = ‖c‖)} ∪
    {z ∈ backwardDomain c | ‖z.1‖ = ‖c‖ ∧ ‖z.2‖ ≤ ‖c‖}
theorem largeParamC0_def (c : ℚ_[p]) :
    largeParamC0 c = {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ (‖z.2‖ = 1 ∨ ‖z.2‖ = ‖c‖)} ∪
      {z ∈ backwardDomain c | ‖z.1‖ = ‖c‖ ∧ ‖z.2‖ ≤ ‖c‖} := rfl
@[simp, grind =] theorem mem_largeParamC0_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamC0 c ↔ z ∈ backwardDomain c ∧
      ((‖z.1‖ < ‖c‖ ∧ (‖z.2‖ = 1 ∨ ‖z.2‖ = ‖c‖)) ∨ (‖z.1‖ = ‖c‖ ∧ ‖z.2‖ ≤ ‖c‖)) := by
  simp only [largeParamC0_def, Set.mem_union, Set.mem_ofPred_eq]; tauto

/-- Sequence of boundary curve sets `(C_i)` for `1 < ‖c‖`. -/
@[expose] def largeParamCSeq (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => largeParamC0 c
  | k + 1 => let n := k / 2
    if Even k then {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 2) ∧
        ‖z.2‖ = (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹)}
    else {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 3) ∧
        ‖z.2‖ = (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹)}

@[simp, grind =]
theorem largeParamCSeq_zero (c : ℚ_[p]) : largeParamCSeq c 0 = largeParamC0 c := rfl
@[simp, grind =]
theorem mem_largeParamCSeq_two_mul_add_one_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamCSeq c (2 * n + 1) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * n) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 2) ∧
      ‖z.2‖ = (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp only [largeParamCSeq, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
    Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamCSeq_two_mul_add_two_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamCSeq c (2 * n + 2) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 3) ∧
      ‖z.2‖ = (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹) := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega]
  simp only [largeParamCSeq, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Sequence of boundary curve sets `(D_i)` (empty for `i < 2`) when `1 < ‖c‖`. -/
@[expose] def largeParamDSeq (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => ∅
  | 1 => ∅
  | 2 => {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ 2 ∧ ‖z.2‖ = ‖c‖}
  | k + 3 => let n := k / 2 + 1
    if Even k then {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * n + 1) ∧
        ‖z.2‖ = (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n - 2)) ^ ((paperFib (2 * n - 1) : ℝ)⁻¹)}
    else {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * n + 2) ∧
        ‖z.2‖ = (‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1)) ^ ((paperFib (2 * n) : ℝ)⁻¹)}

@[simp, grind =] theorem largeParamDSeq_zero (c : ℚ_[p]) : largeParamDSeq c 0 = ∅ := rfl
@[simp, grind =] theorem largeParamDSeq_one (c : ℚ_[p]) : largeParamDSeq c 1 = ∅ := rfl
@[simp, grind =] theorem mem_largeParamDSeq_two_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamDSeq c 2 ↔
      z ∈ backwardDomain c ∧ ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ 2 ∧ ‖z.2‖ = ‖c‖ := Iff.rfl
@[simp, grind =]
theorem mem_largeParamDSeq_two_mul_add_three_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamDSeq c (2 * n + 3) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * (n + 1)) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * (n + 1) + 1) ∧
      ‖z.2‖ = (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 2)) ^
        ((paperFib (2 * (n + 1) - 1) : ℝ)⁻¹) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp only [largeParamDSeq, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
    Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamDSeq_two_mul_add_four_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamDSeq c (2 * n + 4) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * (n + 1) + 2) ∧
      ‖z.2‖ = (‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 1)) ^
        ((paperFib (2 * (n + 1)) : ℝ)⁻¹) := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 + 1 = n + 1 := by omega
  rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega]
  simp only [largeParamDSeq, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Union `⋃ i, largeParamCSeq c i ∪ largeParamDSeq c (i + 2)` of all boundary curve sets. -/
@[expose] def largeParamC (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  ⋃ i : ℕ, largeParamCSeq c i ∪ largeParamDSeq c (i + 2)
theorem largeParamC_def (c : ℚ_[p]) :
    largeParamC c = ⋃ i : ℕ, largeParamCSeq c i ∪ largeParamDSeq c (i + 2) := rfl
@[simp, grind =] theorem mem_largeParamC_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamC c ↔ ∃ i : ℕ, z ∈ largeParamCSeq c i ∨ z ∈ largeParamDSeq c (i + 2) := by
  simp [largeParamC_def]

/-- Odd-index sub-slices `(B_k)` partitioning the odd regions `largeParamJ c (2 * n + 1)`. -/
@[expose] def largeParamBSlice (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => ∅
  | 1 => {z ∈ backwardDomain c |
      ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ 2 ∧ ‖c‖⁻¹ * ‖z.1‖ < ‖z.2‖ ∧ ‖z.2‖ < ‖c‖}
  | k + 2 => let n := k / 2 + 1
    if Even k then {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 1) ∧
        (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹) < ‖z.2‖ ∧
        ‖z.2‖ < (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n - 2)) ^ ((paperFib (2 * n - 1) : ℝ)⁻¹)}
    else {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * n + 2) ∧
        (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹) < ‖z.2‖ ∧
        ‖z.2‖ < (‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1)) ^ ((paperFib (2 * n) : ℝ)⁻¹)}

@[simp, grind =] theorem largeParamBSlice_zero (c : ℚ_[p]) : largeParamBSlice c 0 = ∅ := rfl
@[simp, grind =] theorem mem_largeParamBSlice_one_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamBSlice c 1 ↔ z ∈ backwardDomain c ∧
      ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ 2 ∧ ‖c‖⁻¹ * ‖z.1‖ < ‖z.2‖ ∧ ‖z.2‖ < ‖c‖ := Iff.rfl
@[simp, grind =]
theorem mem_largeParamBSlice_two_mul_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamBSlice c (2 * (n + 1)) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * (n + 1)) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * (n + 1) + 1) ∧
      (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * (n + 1))) ^ ((paperFib (2 * (n + 1) + 1) : ℝ)⁻¹) < ‖z.2‖ ∧
      ‖z.2‖ < (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 2)) ^
        ((paperFib (2 * (n + 1) - 1) : ℝ)⁻¹) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  simp only [largeParamBSlice, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
    show 2 * n + 2 = 2 * (n + 1) by omega, Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamBSlice_two_mul_add_three_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamBSlice c (2 * n + 3) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * (n + 1) + 2) ∧
      (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * (n + 1))) ^ ((paperFib (2 * (n + 1) + 1) : ℝ)⁻¹) < ‖z.2‖ ∧
      ‖z.2‖ < (‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 1)) ^
        ((paperFib (2 * (n + 1)) : ℝ)⁻¹) := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 + 1 = n + 1 := by omega
  rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega]
  simp only [largeParamBSlice, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Even-index sub-slices `(A_k)` partitioning the even regions `largeParamJ c (2 * n + 2)`. -/
@[expose] def largeParamASlice (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => ∅
  | 1 => {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ 2 ∧
      ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < (‖c‖ * ‖z.1‖) ^ ((2 : ℝ)⁻¹)}
  | 2 => {z ∈ backwardDomain c | ‖c‖ ^ 2 < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ 3 ∧
      ‖c‖⁻¹ * ‖z.1‖ < ‖z.2‖ ∧ ‖z.2‖ < (‖c‖ * ‖z.1‖) ^ ((2 : ℝ)⁻¹)}
  | k + 3 => let n := k / 2 + 1
    if Even k then {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 2) ∧
        (‖c‖ * ‖z.1‖ ^ paperFib (2 * n - 1)) ^ ((paperFib (2 * n) : ℝ)⁻¹) < ‖z.2‖ ∧
        ‖z.2‖ < (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹)}
    else {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n + 2) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * n + 3) ∧
        (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹) < ‖z.2‖ ∧
        ‖z.2‖ < (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹)}

@[simp, grind =] theorem largeParamASlice_zero (c : ℚ_[p]) : largeParamASlice c 0 = ∅ := rfl
@[simp, grind =] theorem mem_largeParamASlice_one_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamASlice c 1 ↔ z ∈ backwardDomain c ∧ ‖c‖ < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ 2 ∧
      ‖c‖ < ‖z.2‖ ∧ ‖z.2‖ < (‖c‖ * ‖z.1‖) ^ ((2 : ℝ)⁻¹) := Iff.rfl
@[simp, grind =] theorem mem_largeParamASlice_two_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamASlice c 2 ↔ z ∈ backwardDomain c ∧ ‖c‖ ^ 2 < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ 3 ∧
      ‖c‖⁻¹ * ‖z.1‖ < ‖z.2‖ ∧ ‖z.2‖ < (‖c‖ * ‖z.1‖) ^ ((2 : ℝ)⁻¹) := Iff.rfl
@[simp, grind =]
theorem mem_largeParamASlice_two_mul_add_three_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamASlice c (2 * n + 3) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * (n + 1) + 2) ∧
      (‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) - 1)) ^ ((paperFib (2 * (n + 1)) : ℝ)⁻¹) < ‖z.2‖ ∧
      ‖z.2‖ < (‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) + 1)) ^
        ((paperFib (2 * (n + 1) + 2) : ℝ)⁻¹) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp only [largeParamASlice, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
    Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamASlice_two_mul_add_four_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamASlice c (2 * n + 4) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * (n + 1) + 2) < ‖z.1‖ ∧ ‖z.1‖ < ‖c‖ ^ paperFib (2 * (n + 1) + 3) ∧
      (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * (n + 1))) ^ ((paperFib (2 * (n + 1) + 1) : ℝ)⁻¹) < ‖z.2‖ ∧
      ‖z.2‖ < (‖c‖ * ‖z.1‖ ^ paperFib (2 * (n + 1) + 1)) ^
        ((paperFib (2 * (n + 1) + 2) : ℝ)⁻¹) := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 + 1 = n + 1 := by omega
  rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega]
  simp only [largeParamASlice, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Escape region `{(x, y) ∈ Q | ‖x‖ < ‖c‖ ∧ ‖y‖ < 1}` for `1 < ‖c‖`. -/
@[expose] def largeParamF (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ ‖z.2‖ < 1}
theorem largeParamF_def (c : ℚ_[p]) :
    largeParamF c = {z ∈ backwardDomain c | ‖z.1‖ < ‖c‖ ∧ ‖z.2‖ < 1} := rfl
@[simp, grind =] theorem mem_largeParamF_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamF c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ < ‖c‖ ∧ ‖z.2‖ < 1 := Iff.rfl

/-- Escape region `{(x, y) ∈ Q | ‖x‖ ≤ ‖c‖ ∧ ‖c‖ < ‖y‖}` for `1 < ‖c‖`. -/
@[expose] def largeParamG (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ ≤ ‖c‖ ∧ ‖c‖ < ‖z.2‖}
theorem largeParamG_def (c : ℚ_[p]) :
    largeParamG c = {z ∈ backwardDomain c | ‖z.1‖ ≤ ‖c‖ ∧ ‖c‖ < ‖z.2‖} := rfl
@[simp, grind =] theorem mem_largeParamG_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamG c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ ≤ ‖c‖ ∧ ‖c‖ < ‖z.2‖ := Iff.rfl

/-- Escape region `{(x, y) ∈ Q | ‖c‖ < ‖x‖ ∧ ‖y‖ ≤ 1}` for `1 < ‖c‖`. -/
@[expose] def largeParamH (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.2‖ ≤ 1}
theorem largeParamH_def (c : ℚ_[p]) :
    largeParamH c = {z ∈ backwardDomain c | ‖c‖ < ‖z.1‖ ∧ ‖z.2‖ ≤ 1} := rfl
@[simp, grind =] theorem mem_largeParamH_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamH c ↔ z ∈ backwardDomain c ∧ ‖c‖ < ‖z.1‖ ∧ ‖z.2‖ ≤ 1 := Iff.rfl

/-- Sequence of escape regions `(M_i)` for `1 < ‖c‖` (empty at `0`). -/
@[expose] def largeParamM (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => ∅
  | k + 1 => let n := k / 2
    if Even k then {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n) < ‖z.1‖ ∧
        ‖c‖ ^ Nat.fib (2 * n) < ‖z.2‖ ∧ ‖z.2‖ ≤ ‖c‖ ^ paperFib (2 * n + 1) ∧
        ‖z.2‖ < (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹)}
    else {z ∈ backwardDomain c |
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 3) ∧
        (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹) < ‖z.2‖}

@[simp, grind =] theorem largeParamM_zero (c : ℚ_[p]) : largeParamM c 0 = ∅ := rfl
@[simp, grind =] theorem mem_largeParamM_one_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamM c 1 ↔ z ∈ backwardDomain c ∧
      ‖c‖ < ‖z.1‖ ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ ≤ ‖c‖ ∧ ‖z.2‖ < ‖c‖⁻¹ * ‖z.1‖ := by
  have he0 : Even 0 := ⟨0, rfl⟩
  simp only [largeParamM, he0, ↓reduceIte, Nat.zero_div, mul_zero, paperFib_zero, pow_one,
    Nat.fib_zero, pow_zero, zero_add, paperFib_one, Nat.cast_one, inv_one, Real.rpow_one,
    Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamM_two_mul_add_one_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamM c (2 * n + 1) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * n) < ‖z.1‖ ∧
      ‖c‖ ^ Nat.fib (2 * n) < ‖z.2‖ ∧ ‖z.2‖ ≤ ‖c‖ ^ paperFib (2 * n + 1) ∧
      ‖z.2‖ < (‖c‖⁻¹ * ‖z.1‖ ^ paperFib (2 * n)) ^ ((paperFib (2 * n + 1) : ℝ)⁻¹) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp only [largeParamM, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2), Set.mem_sep_iff]
@[simp, grind =]
theorem mem_largeParamM_two_mul_add_two_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamM c (2 * n + 2) ↔ z ∈ backwardDomain c ∧
      ‖c‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖c‖ ^ paperFib (2 * n + 3) ∧
      (‖c‖ * ‖z.1‖ ^ paperFib (2 * n + 1)) ^ ((paperFib (2 * n + 2) : ℝ)⁻¹) < ‖z.2‖ := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega]
  simp only [largeParamM, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Union `⋃ i ≥ 1, largeParamM c i` of the large-parameter escape sets. -/
@[expose] def largeParamMUnion (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) := ⋃ i ∈ Set.Ici 1, largeParamM c i
theorem largeParamMUnion_def (c : ℚ_[p]) :
    largeParamMUnion c = ⋃ i ∈ Set.Ici 1, largeParamM c i := rfl
@[simp, grind =] theorem mem_largeParamMUnion_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ largeParamMUnion c ↔ ∃ i ≥ 1, z ∈ largeParamM c i := by simp [largeParamMUnion_def]

/-! #### Unit-parameter sets (`‖c‖ = 1`) -/

/-- Unit-sphere boundary set `{(x, y) ∈ Q | max ‖x‖ ‖y‖ = 1}` for `‖c‖ = 1`. -/
@[expose] def unitParamC0 (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | max ‖z.1‖ ‖z.2‖ = 1}
theorem unitParamC0_def (c : ℚ_[p]) :
    unitParamC0 c = {z ∈ backwardDomain c | max ‖z.1‖ ‖z.2‖ = 1} := rfl
@[simp, grind =] theorem mem_unitParamC0_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamC0 c ↔ z ∈ backwardDomain c ∧ max ‖z.1‖ ‖z.2‖ = 1 := Iff.rfl

theorem unitParamC0_eq_largeParamC0 {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    unitParamC0 c = largeParamC0 c := by
  ext ⟨x, y⟩; simp only [mem_unitParamC0_iff, mem_largeParamC0_iff, hc]
  constructor
  · rintro ⟨hQ, hmax⟩; refine ⟨hQ, ?_⟩
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [max_eq_right hxy] at hmax
      rcases lt_or_eq_of_le (hxy.trans_eq hmax) with hlt | heq
      · left; exact ⟨hlt, Or.inl hmax⟩
      · right; exact ⟨heq, hmax.le⟩
    · rw [max_eq_left hyx] at hmax; right; exact ⟨hmax, hyx.trans_eq hmax⟩
  · rintro ⟨hQ, ⟨hlt, hy1 | hy1⟩ | ⟨hx1, hle⟩⟩
    · exact ⟨hQ, by rw [hy1]; exact max_eq_right hlt.le⟩
    · exact ⟨hQ, by rw [hy1]; exact max_eq_right hlt.le⟩
    · exact ⟨hQ, by rw [hx1]; exact max_eq_left hle⟩

/-- Unit-parameter open unit polydisc `{(x, y) ∈ Q | ‖x‖ < 1 ∧ ‖y‖ < 1}`. -/
@[expose] def unitParamF (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1}
theorem unitParamF_def (c : ℚ_[p]) :
    unitParamF c = {z ∈ backwardDomain c | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1} := rfl
@[simp, grind =] theorem mem_unitParamF_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamF c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := Iff.rfl

/-- Unit-parameter region `{(x, y) ∈ Q | ‖x‖ ≤ 1 ∧ 1 < ‖y‖}`. -/
@[expose] def unitParamG (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | ‖z.1‖ ≤ 1 ∧ 1 < ‖z.2‖}
theorem unitParamG_def (c : ℚ_[p]) :
    unitParamG c = {z ∈ backwardDomain c | ‖z.1‖ ≤ 1 ∧ 1 < ‖z.2‖} := rfl
@[simp, grind =] theorem mem_unitParamG_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamG c ↔ z ∈ backwardDomain c ∧ ‖z.1‖ ≤ 1 ∧ 1 < ‖z.2‖ := Iff.rfl

/-- Unit-parameter region `{(x, y) ∈ Q | 1 < ‖x‖ ∧ ‖y‖ ≤ 1}`. -/
@[expose] def unitParamH (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) :=
  {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ ‖z.2‖ ≤ 1}
theorem unitParamH_def (c : ℚ_[p]) :
    unitParamH c = {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ ‖z.2‖ ≤ 1} := rfl
@[simp, grind =] theorem mem_unitParamH_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamH c ↔ z ∈ backwardDomain c ∧ 1 < ‖z.1‖ ∧ ‖z.2‖ ≤ 1 := Iff.rfl

/-- Sequence of escape regions `(M_i)` for `‖c‖ = 1` (empty at `0`). -/
@[expose] def unitParamM (c : ℚ_[p]) : ℕ → Set (ℚ_[p] × ℚ_[p])
  | 0 => ∅
  | 1 => {z ∈ backwardDomain c | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖z.2‖}
  | 2 => {z ∈ backwardDomain c | 1 < ‖z.2‖ ∧ ‖z.2‖ ^ 2 ≤ ‖z.1‖}
  | k + 3 => let n := k / 2 + 1
    if Even k then {z ∈ backwardDomain c |
      ‖z.2‖ ^ paperFib (2 * n - 1) < ‖z.1‖ ^ paperFib (2 * n - 2) ∧
        ‖z.1‖ ^ paperFib (2 * n - 1) < ‖z.2‖ ^ paperFib (2 * n) ∧
        ‖z.1‖ ^ paperFib (2 * n) ≤ ‖z.2‖ ^ paperFib (2 * n + 1)}
    else {z ∈ backwardDomain c |
      ‖z.1‖ ^ paperFib (2 * n - 1) < ‖z.2‖ ^ paperFib (2 * n) ∧
        ‖z.2‖ ^ paperFib (2 * n + 1) < ‖z.1‖ ^ paperFib (2 * n) ∧
        ‖z.2‖ ^ paperFib (2 * n + 2) ≤ ‖z.1‖ ^ paperFib (2 * n + 1)}

@[simp, grind =] theorem unitParamM_zero (c : ℚ_[p]) : unitParamM c 0 = ∅ := rfl
@[simp, grind =] theorem mem_unitParamM_one_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamM c 1 ↔ z ∈ backwardDomain c ∧ 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ ‖z.2‖ := Iff.rfl
@[simp, grind =] theorem mem_unitParamM_two_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamM c 2 ↔ z ∈ backwardDomain c ∧ 1 < ‖z.2‖ ∧ ‖z.2‖ ^ 2 ≤ ‖z.1‖ := Iff.rfl
@[simp, grind =]
theorem mem_unitParamM_two_mul_add_three_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamM c (2 * n + 3) ↔ z ∈ backwardDomain c ∧
      ‖z.2‖ ^ paperFib (2 * (n + 1) - 1) < ‖z.1‖ ^ paperFib (2 * (n + 1) - 2) ∧
      ‖z.1‖ ^ paperFib (2 * (n + 1) - 1) < ‖z.2‖ ^ paperFib (2 * (n + 1)) ∧
      ‖z.1‖ ^ paperFib (2 * (n + 1)) ≤ ‖z.2‖ ^ paperFib (2 * (n + 1) + 1) := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  simp only [unitParamM, he, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2), Set.mem_sep_iff]
@[simp, grind =]
theorem mem_unitParamM_two_mul_add_four_iff (c : ℚ_[p]) (n : ℕ) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamM c (2 * n + 4) ↔ z ∈ backwardDomain c ∧
      ‖z.1‖ ^ paperFib (2 * (n + 1) - 1) < ‖z.2‖ ^ paperFib (2 * (n + 1)) ∧
      ‖z.2‖ ^ paperFib (2 * (n + 1) + 1) < ‖z.1‖ ^ paperFib (2 * (n + 1)) ∧
      ‖z.2‖ ^ paperFib (2 * (n + 1) + 2) ≤ ‖z.1‖ ^ paperFib (2 * (n + 1) + 1) := by
  have hne : ¬ Even (2 * n + 1) := by simp
  have hdiv : (2 * n + 1) / 2 + 1 = n + 1 := by omega
  rw [show 2 * n + 4 = (2 * n + 1) + 3 by omega]
  simp only [unitParamM, hne, ↓reduceIte, hdiv, Set.mem_sep_iff]

/-- Union `⋃ i ≥ 1, unitParamM c i` of the unit-parameter escape sets. -/
@[expose] def unitParamMUnion (c : ℚ_[p]) : Set (ℚ_[p] × ℚ_[p]) := ⋃ i ∈ Set.Ici 1, unitParamM c i
theorem unitParamMUnion_def (c : ℚ_[p]) :
    unitParamMUnion c = ⋃ i ∈ Set.Ici 1, unitParamM c i := rfl
@[simp, grind =] theorem mem_unitParamMUnion_iff (c : ℚ_[p]) (z : ℚ_[p] × ℚ_[p]) :
    z ∈ unitParamMUnion c ↔ ∃ i ≥ 1, z ∈ unitParamM c i := by simp [unitParamMUnion_def]

end PartitionSets

end Papers.arxiv_2511_20535
