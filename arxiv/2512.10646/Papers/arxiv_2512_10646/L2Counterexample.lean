module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2512_10646.Chapeau
public import Papers.arxiv_2512_10646.OrderIdeal
public import Papers.arxiv_2512_10646.WeakAlgDual

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The `L^2[0, 1]` Non-Well-Capped Dual Cone Counterexample

Section 2 counterexample without countability (`eigenform_final.tex`, lines 326–327, 344):
the weak-* dual positive cone of `L^2([0, 1])` has no extremal rays and is not well-capped.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `unitIntervalMeasure`, `L2Unit`, `nonnegConeL2Unit`, `mem_nonnegConeL2Unit`.
* `no_isExtremeRay_L2Unit_nonneg`, `orderIdeal_nonneg_L2Unit_eq_top`.
* `continuous_of_positiveLinearMap_L2Unit`: Klee's automatic continuity on `L^2([0, 1])`.
* `no_isExtremeRay_weakAlgDual_positiveCone_L2Unit`,
  `not_isWellCapped_weakAlgDual_positiveCone_L2Unit`,
  `not_isWellCapped_weakAlgDual_positiveCone_orderIdeal_L2Unit`,
  `dualPositiveCone`, `no_isExtremeRay_dualPositiveCone_orderIdeal_L2Unit`,
  `not_isWellCapped_dualPositiveCone_orderIdeal_L2Unit_of_locallyConvex`.

## References

* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`, Section 2
  (`eigenform_final.tex`, lines 326–327, 344).
* V. L. Klee, Jr., *Boundedness and continuity of linear functionals*, Duke Math. J. 22 (1955),
  Theorem B (`[Klee55b, Thm. B]`).
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

section L2Counterexample

/-- Lebesgue measure restricted to the closed unit interval `[0, 1]`. -/
noncomputable abbrev unitIntervalMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- The real Hilbert space `L^2([0, 1])` with respect to Lebesgue measure. -/
abbrev L2Unit : Type := Lp ℝ 2 unitIntervalMeasure

local instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by simp⟩

local instance instNullSingletonClassUnitInterval : NullSingletonClass unitIntervalMeasure :=
  ⟨fun x ↦ by simp [unitIntervalMeasure]⟩

local instance instPosSMulMonoL2Unit : PosSMulMono ℝ L2Unit where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c g, hfg] with x hcf hcg hle
    rw [hcf, hcg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hle hc

private lemma L2Unit_inner_def (f g : L2Unit) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂unitIntervalMeasure := by
  rw [L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]

/-- The positive cone `{f : L2Unit | 0 ≤ f}` in `L^2([0, 1])`. -/
noncomputable abbrev nonnegConeL2Unit : _root_.PointedCone ℝ L2Unit :=
  _root_.PointedCone.positive ℝ L2Unit

/-- Membership characterization for `nonnegConeL2Unit`. -/
@[grind =]
theorem mem_nonnegConeL2Unit {f : L2Unit} : f ∈ nonnegConeL2Unit ↔ 0 ≤ f :=
  _root_.PointedCone.mem_positive ℝ L2Unit

private noncomputable def restrictL2Unit (s : Set ℝ) (hs : MeasurableSet s) (f : L2Unit) :
    L2Unit :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

private lemma restrictL2Unit_coeFn (s : Set ℝ) (hs : MeasurableSet s) (f : L2Unit) :
    (restrictL2Unit s hs f : ℝ → ℝ) =ᵐ[unitIntervalMeasure] s.indicator f :=
  MemLp.coeFn_toLp _

private lemma restrictL2Unit_nonneg {s : Set ℝ} (hs : MeasurableSet s) {f : L2Unit}
    (hf : 0 ≤ f) : 0 ≤ restrictL2Unit s hs f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [restrictL2Unit_coeFn s hs f, (Lp.coeFn_nonneg f).mpr hf] with x h1 h2
  rw [h1]
  exact Set.indicator_apply_nonneg (fun _ ↦ by simpa using h2)

private lemma restrictL2Unit_Ioc_split {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (f : L2Unit) :
    restrictL2Unit (Ioc 0 c) measurableSet_Ioc f +
      restrictL2Unit (Ioc c 1) measurableSet_Ioc f = f := by
  refine Lp.ext ?_
  have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae unitIntervalMeasure :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
  filter_upwards [Lp.coeFn_add (restrictL2Unit (Ioc 0 c) measurableSet_Ioc f)
      (restrictL2Unit (Ioc c 1) measurableSet_Ioc f),
    restrictL2Unit_coeFn (Ioc 0 c) measurableSet_Ioc f,
    restrictL2Unit_coeFn (Ioc c 1) measurableSet_Ioc f,
    ae_restrict_mem measurableSet_Icc, h0] with x hadd h1 h2 hxIcc hx0
  rw [hadd, Pi.add_apply, h1, h2]
  have hxIoc : x ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hx0), hxIcc.2⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) c) (Ioc c 1) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hunion : Ioc (0 : ℝ) c ∪ Ioc c 1 = Ioc (0 : ℝ) 1 := Ioc_union_Ioc_eq_Ioc hc0.le hc1.le
  have hind : (Ioc (0 : ℝ) c ∪ Ioc c 1).indicator (f : ℝ → ℝ) x =
      (Ioc (0 : ℝ) c).indicator (f : ℝ → ℝ) x + (Ioc c 1).indicator (f : ℝ → ℝ) x :=
    congrFun (Set.indicator_union_of_disjoint hdisj (f : ℝ → ℝ)) x
  rw [← hind, hunion, Set.indicator_of_mem hxIoc]

private lemma restrictL2Unit_inner_eq_zero_of_disjoint {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hd : Disjoint s t) (f : L2Unit) :
    ⟪restrictL2Unit s hs f, restrictL2Unit t ht f⟫_ℝ = 0 := by
  rw [L2Unit_inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [restrictL2Unit_coeFn s hs f, restrictL2Unit_coeFn t ht f] with x h1 h2
  rw [h1, h2]
  by_cases hxs : x ∈ s
  · have hxt : x ∉ t := Set.disjoint_left.mp hd hxs
    simp [hxt]
  · simp [hxs]

private lemma norm_sq_restrictL2Unit_Ioc {t : ℝ} (ht : 0 ≤ t) (f : L2Unit) :
    ‖restrictL2Unit (Ioc 0 t) measurableSet_Ioc f‖ ^ 2 =
      ∫ x in (0 : ℝ)..t, (f x) ^ 2 ∂unitIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2Unit_inner_def, intervalIntegral.integral_of_le ht]
  have hae : (fun x ↦ (restrictL2Unit (Ioc 0 t) measurableSet_Ioc f x) *
      (restrictL2Unit (Ioc 0 t) measurableSet_Ioc f x)) =ᵐ[unitIntervalMeasure]
      (Ioc 0 t).indicator (fun x ↦ (f x) ^ 2) := by
    filter_upwards [restrictL2Unit_coeFn (Ioc 0 t) measurableSet_Ioc f] with x hx
    rw [hx]
    by_cases hxt : x ∈ Ioc (0 : ℝ) t
    · simp [hxt, sq]
    · simp [hxt]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc]

private lemma norm_sq_L2Unit_eq_intervalIntegral (f : L2Unit) :
    ‖f‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 ∂unitIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2Unit_inner_def,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    Measure.restrict_restrict_of_subset Subset.rfl]
  simp_rw [sq]

/-- The positive cone `{f : L2Unit | 0 ≤ f}` in `L^2([0, 1])` contains no extremal rays
(`eigenform_final.tex`, Section 2, line 326). -/
theorem no_isExtremeRay_L2Unit_nonneg :
    ∀ f : L2Unit, ¬ PointedCone.IsExtremeRay nonnegConeL2Unit f := by
  intro f hf
  obtain ⟨hf0, hfne, hray⟩ := hf
  have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfne)
  have hint_sq : Integrable (fun x ↦ (f x) ^ 2) unitIntervalMeasure :=
    (Lp.memLp f).integrable_sq
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, (f x) ^ 2 ∂unitIntervalMeasure
  have hF_cont : Continuous F :=
    intervalIntegral.continuous_primitive (fun a b ↦ hint_sq.intervalIntegrable) 0
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = ‖f‖ ^ 2 := (norm_sq_L2Unit_eq_intervalIntegral f).symm
  have hmid_mem : (1 / 2 : ℝ) * ‖f‖ ^ 2 ∈ Icc (F 0) (F 1) := by
    rw [hF0, hF1]; constructor <;> linarith
  obtain ⟨c, hcIcc, hFc⟩ :=
    intermediate_value_Icc (zero_le_one (α := ℝ)) hF_cont.continuousOn hmid_mem
  have hc0 : 0 < c := lt_of_le_of_ne hcIcc.1 fun h0 ↦ by rw [← h0, hF0] at hFc; linarith
  have hc1 : c < 1 := lt_of_le_of_ne hcIcc.2 fun h1 ↦ by rw [h1, hF1] at hFc; linarith
  let f₁ : L2Unit := restrictL2Unit (Ioc 0 c) measurableSet_Ioc f
  let f₂ : L2Unit := restrictL2Unit (Ioc c 1) measurableSet_Ioc f
  have hsum : f₁ + f₂ = f := restrictL2Unit_Ioc_split hc0 hc1 f
  have hf₁_nonneg : f₁ ∈ nonnegConeL2Unit :=
    mem_nonnegConeL2Unit.mpr (restrictL2Unit_nonneg measurableSet_Ioc (mem_nonnegConeL2Unit.mp hf0))
  have hf₂_nonneg : f₂ ∈ nonnegConeL2Unit :=
    mem_nonnegConeL2Unit.mpr (restrictL2Unit_nonneg measurableSet_Ioc (mem_nonnegConeL2Unit.mp hf0))
  have hf₁_norm : ‖f₁‖ ^ 2 = (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
    rw [norm_sq_restrictL2Unit_Ioc hc0.le f]; exact hFc
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sq, mul_zero] at hf₁_norm; linarith
  have horth : ⟪f₁, f₂⟫_ℝ = 0 :=
    restrictL2Unit_inner_eq_zero_of_disjoint measurableSet_Ioc measurableSet_Ioc
      (Set.Ioc_disjoint_Ioc_of_le le_rfl) f
  have hf₂_norm : ‖f₂‖ ^ 2 = (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
    have hpyth : ‖f‖ ^ 2 = ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 := by rw [← hsum, norm_add_sq_real, horth]; ring
    linarith
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sq, mul_zero] at hf₂_norm; linarith
  obtain ⟨⟨a, _, ha_eq⟩, ⟨b, _, hb_eq⟩⟩ := hray hf₁_nonneg hf₂_nonneg hsum
  have hab_inner : a * b * ‖f‖ ^ 2 = 0 := by
    have h1 : ⟪a • f, b • f⟫_ℝ = 0 := by rw [← ha_eq, ← hb_eq, horth]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
    linarith
  have hab0 : a = 0 ∨ b = 0 := by
    have hmul0 : a * b = 0 := (mul_eq_zero.mp hab_inner).resolve_right hnorm_pos.ne'
    exact mul_eq_zero.mp hmul0
  rcases hab0 with rfl | rfl
  · simp [ha_eq] at hf₁_ne
  · simp [hb_eq] at hf₂_ne

/-- The positive cone `{f : L2Unit | 0 ≤ f}` generates all of `L^2([0, 1])` as an order ideal:
`orderIdeal {f : L2Unit | 0 ≤ f} = ⊤` (`eigenform_final.tex`, Section 2, line 344). -/
theorem orderIdeal_nonneg_L2Unit_eq_top : orderIdeal {f : L2Unit | 0 ≤ f} = ⊤ := by
  rw [eq_top_iff]
  intro f _
  exact (ordConnected_orderIdeal _).out
    ((orderIdeal _).neg_mem (mem_orderIdeal_of_mem (abs_nonneg f)))
    (mem_orderIdeal_of_mem (abs_nonneg f))
    ⟨neg_le.mp (neg_le_abs f), le_abs_self f⟩

/-- **Klee's automatic continuity theorem for `L^2([0, 1])`** (`[Klee55b, Thm. B]`, cited at
`eigenform_final.tex`, line 344): every positive linear functional on `L^2([0, 1])` is continuous.
-/
theorem continuous_of_positiveLinearMap_L2Unit (φ : L2Unit →ₚ[ℝ] ℝ) : Continuous φ := by
  have hbdd_unit : ∃ C : ℝ, ∀ f : L2Unit, 0 ≤ f → ‖f‖ ≤ 1 → φ f ≤ C := by
    by_contra! hunbdd
    choose g hg0 hgnorm hgphi using fun n : ℕ ↦ hunbdd ((n : ℝ) * (2 : ℝ) ^ n)
    let f : ℕ → L2Unit := fun n ↦ ((2 : ℝ)⁻¹ ^ n) • g n
    have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ smul_nonneg (by positivity) (hg0 n)
    have hf_norm : ∀ n : ℕ, ‖f n‖ ≤ (2 : ℝ)⁻¹ ^ n := fun n ↦ by
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hgnorm n)
    have hf_sum : Summable f :=
      Summable.of_norm_bounded summable_geometric_two (by simpa [one_div] using hf_norm)
    let h : L2Unit := ∑' n : ℕ, f n
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 h) :=
      hf_sum.hasSum.tendsto_sum_nat
    have hle_h : ∀ n : ℕ, f n ≤ h := fun n ↦ by
      refine (isClosed_Ici (a := f n)).mem_of_tendsto htend ?_
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
      exact Finset.single_le_sum (fun k _ ↦ hf_nonneg k)
        (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hN))
    obtain ⟨M, hM⟩ := exists_nat_gt (φ h)
    have hM_le : (M : ℝ) ≤ φ h := by
      have h1 : (M : ℝ) ≤ φ (f M) := by
        dsimp only [f]
        rw [map_smul, smul_eq_mul]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
        have hmul : (2 : ℝ)⁻¹ ^ M * ((M : ℝ) * (2 : ℝ) ^ M) ≤ (2 : ℝ)⁻¹ ^ M * φ (g M) :=
          mul_le_mul_of_nonneg_left (hgphi M).le (by positivity)
        have hcancel : (2 : ℝ)⁻¹ ^ M * ((M : ℝ) * (2 : ℝ) ^ M) = (M : ℝ) := by
          rw [inv_pow]
          field_simp [hpos2.ne']
        linarith
      exact h1.trans (φ.monotone' (hle_h M))
    linarith
  obtain ⟨C, hC⟩ := hbdd_unit
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  refine (φ.toLinearMap.mkContinuous C' fun u ↦ ?_).continuous
  rw [Real.norm_eq_abs]
  have hneg_le : -φ (|u|) ≤ φ u := by
    have h1 : φ (-|u|) ≤ φ u := φ.monotone' (neg_le.mp (neg_le_abs u))
    rwa [map_neg] at h1
  have habs_le : |φ u| ≤ φ (|u|) :=
    abs_le.mpr ⟨hneg_le, φ.monotone' (le_abs_self u)⟩
  have hphi_abs : φ (|u|) ≤ C' * ‖u‖ := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let w : L2Unit := ‖u‖⁻¹ • |u|
      have hw0 : 0 ≤ w := smul_nonneg (inv_nonneg.mpr hnorm_pos.le) (abs_nonneg u)
      have hnorm_abs_le : ‖|u|‖ ≤ ‖u‖ := HasSolidNorm.solid (abs_abs u).le
      have hwnorm : ‖w‖ ≤ 1 := by
        dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
        calc
          ‖u‖⁻¹ * ‖|u|‖ ≤ ‖u‖⁻¹ * ‖u‖ :=
            mul_le_mul_of_nonneg_left hnorm_abs_le (inv_nonneg.mpr hnorm_pos.le)
          _ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
      have hw_le : φ w ≤ C' := (hC w hw0 hwnorm).trans (le_max_left C 0)
      have hscale : φ (|u|) = ‖u‖ * φ w := by
        dsimp only [w]
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
      rw [hscale]
      exact (mul_le_mul_of_nonneg_left hw_le hnorm_pos.le).trans_eq (mul_comm _ _)
  exact habs_le.trans hphi_abs

private noncomputable def rieszRepOfPositiveCone
    (ξ : WeakAlgDual.positiveCone L2Unit) : L2Unit :=
  let φ : L2Unit →ₚ[ℝ] ℝ := WeakAlgDual.positiveConeEquiv ξ
  let ψ : StrongDual ℝ L2Unit := ⟨φ.toLinearMap, continuous_of_positiveLinearMap_L2Unit φ⟩
  (InnerProductSpace.toDual ℝ L2Unit).symm ψ

private lemma rieszRepOfPositiveCone_inner (ξ : WeakAlgDual.positiveCone L2Unit) (f : L2Unit) :
    ⟪rieszRepOfPositiveCone ξ, f⟫_ℝ = ξ.1 f := by
  dsimp only [rieszRepOfPositiveCone]
  exact InnerProductSpace.toDual_symm_apply

private lemma rieszRepOfPositiveCone_nonneg (ξ : WeakAlgDual.positiveCone L2Unit) :
    0 ≤ rieszRepOfPositiveCone ξ := by
  set g := rieszRepOfPositiveCone ξ
  have hneg_ae : ((g⁻ : L2Unit) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun x ↦ (g x)⁻ := by
    have hsup : ⇑((-g) ⊔ 0) =ᵐ[unitIntervalMeasure] ⇑(-g) ⊔ ⇑(0 : L2Unit) :=
      Lp.coeFn_sup (-g) 0
    filter_upwards [hsup, Lp.coeFn_neg g, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx hneg h0
    change ((-g) ⊔ 0 : L2Unit) x = (-g x) ⊔ 0
    rw [hx, Pi.sup_apply, hneg, Pi.neg_apply, h0, Pi.zero_apply]
  have hinner_neg : ⟪g, g⁻⟫_ℝ = -‖g⁻‖ ^ 2 := by
    rw [L2Unit_inner_def, ← real_inner_self_eq_norm_sq, L2Unit_inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hneg_ae] with x hx
    rw [hx]
    rcases le_total 0 (g x) with hgx | hgx
    · rw [negPart_eq_zero.mpr hgx]; ring
    · rw [negPart_eq_neg.mpr hgx]; ring
  have hnonneg : 0 ≤ ⟪g, g⁻⟫_ℝ := by
    rw [rieszRepOfPositiveCone_inner]
    exact ξ.2 g⁻ (negPart_nonneg g)
  have hnorm_zero : g⁻ = 0 := by
    have hsq : ‖g⁻‖ ^ 2 ≤ 0 := by linarith
    have h0 : ‖g⁻‖ = 0 := by nlinarith [norm_nonneg g⁻]
    exact norm_eq_zero.mp h0
  have hdecomp : g = g⁺ := by
    have h := posPart_sub_negPart g; rw [hnorm_zero, sub_zero] at h; exact h.symm
  rw [hdecomp]
  exact posPart_nonneg g

private lemma rieszRepOfPositiveCone_eq_zero_iff (ξ : WeakAlgDual.positiveCone L2Unit) :
    rieszRepOfPositiveCone ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro hg
    ext f
    rw [← rieszRepOfPositiveCone_inner, hg, inner_zero_left]; rfl
  · intro hξ
    subst hξ
    apply ext_inner_right ℝ
    intro f
    rw [rieszRepOfPositiveCone_inner, inner_zero_left]; rfl

/-- The weak-* dual positive cone `(V^*)^+` of `V = L^2([0, 1])` has no extremal rays
(`eigenform_final.tex`, Section 2, line 344). -/
theorem no_isExtremeRay_weakAlgDual_positiveCone_L2Unit :
    ∀ ξ : WeakAlgDual L2Unit,
      ¬ PointedCone.IsExtremeRay (WeakAlgDual.positiveCone L2Unit) ξ := by
  intro ξ hξ
  let ξc : WeakAlgDual.positiveCone L2Unit := ⟨ξ, hξ.mem⟩
  let g : L2Unit := rieszRepOfPositiveCone ξc
  apply no_isExtremeRay_L2Unit_nonneg g
  refine ⟨mem_nonnegConeL2Unit.mpr (rieszRepOfPositiveCone_nonneg ξc), ?_,
    fun y z hy hz hsum ↦ ?_⟩
  · intro hg0
    exact hξ.ne_zero (congrArg Subtype.val ((rieszRepOfPositiveCone_eq_zero_iff ξc).mp hg0))
  · let ηy : WeakAlgDual L2Unit :=
      WeakAlgDual.ofDual (InnerProductSpace.toDual ℝ L2Unit y).toLinearMap
    let ηz : WeakAlgDual L2Unit :=
      WeakAlgDual.ofDual (InnerProductSpace.toDual ℝ L2Unit z).toLinearMap
    have hηy_mem : ηy ∈ WeakAlgDual.positiveCone L2Unit := by
      intro f hf
      change ⟪y, f⟫_ℝ ≥ 0
      rw [L2Unit_inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [(Lp.coeFn_nonneg y).mpr (mem_nonnegConeL2Unit.mp hy),
        (Lp.coeFn_nonneg f).mpr hf] with x hxy hxf
      exact mul_nonneg (by simpa using hxy) (by simpa using hxf)
    have hηz_mem : ηz ∈ WeakAlgDual.positiveCone L2Unit := by
      intro f hf
      change ⟪z, f⟫_ℝ ≥ 0
      rw [L2Unit_inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [(Lp.coeFn_nonneg z).mpr (mem_nonnegConeL2Unit.mp hz),
        (Lp.coeFn_nonneg f).mpr hf] with x hxz hxf
      exact mul_nonneg (by simpa using hxz) (by simpa using hxf)
    have hη_sum : ηy + ηz = ξ := by
      ext f
      change ⟪y, f⟫_ℝ + ⟪z, f⟫_ℝ = ξ f
      rw [← inner_add_left, hsum, rieszRepOfPositiveCone_inner ξc f]
    obtain ⟨⟨a, ha, hya⟩, ⟨b, hb, hzb⟩⟩ := hξ.eq_smul_of_add_eq hηy_mem hηz_mem hη_sum
    refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
    · apply ext_inner_right ℝ
      intro f
      rw [inner_smul_left, RCLike.conj_to_real, rieszRepOfPositiveCone_inner ξc f]
      exact congrArg (fun φ : WeakAlgDual L2Unit ↦ φ f) hya
    · apply ext_inner_right ℝ
      intro f
      rw [inner_smul_left, RCLike.conj_to_real, rieszRepOfPositiveCone_inner ξc f]
      exact congrArg (fun φ : WeakAlgDual L2Unit ↦ φ f) hzb

/-- Without countability of a dominating set, Lemma 2 fails: for
`V = L^2([0, 1])` and `A = V^+`, the weak-* dual positive cone `(V^*)^+` is **not** well-capped
(`eigenform_final.tex`, Section 2, line 344). -/
theorem not_isWellCapped_weakAlgDual_positiveCone_L2Unit :
    ¬ PointedCone.IsWellCapped (WeakAlgDual.positiveCone L2Unit) := by
  intro hcap
  let oneL2 : L2Unit := Lp.const 2 unitIntervalMeasure (1 : ℝ)
  let ξ₀ : WeakAlgDual L2Unit :=
    WeakAlgDual.ofDual (InnerProductSpace.toDual ℝ L2Unit oneL2).toLinearMap
  have hξ₀_mem : ξ₀ ∈ WeakAlgDual.positiveCone L2Unit := by
    intro f hf
    change ⟪oneL2, f⟫_ℝ ≥ 0
    rw [L2Unit_inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Lp.coeFn_const 2 unitIntervalMeasure (1 : ℝ),
      (Lp.coeFn_nonneg f).mpr hf] with x h1 hxf
    rw [h1]; simpa using hxf
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have hval : ξ₀ oneL2 = 0 := congrArg (fun φ : WeakAlgDual L2Unit ↦ φ oneL2) h0
    have hnorm1 : ‖oneL2‖ = 1 := by
      dsimp only [oneL2]
      rw [Lp.norm_const' 2 unitIntervalMeasure (1 : ℝ) (by norm_num) (by norm_num)]
      simp [unitIntervalMeasure, Measure.real]
    have hinner : ξ₀ oneL2 = 1 := by
      change ⟪oneL2, oneL2⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hnorm1, one_pow]
    linarith
  obtain ⟨ξ, hray⟩ := hcap.exists_isExtremeRay ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩
  exact no_isExtremeRay_weakAlgDual_positiveCone_L2Unit ξ hray

/-- For `V = L^2([0, 1])` and `A = V^+`, the weak-* dual positive cone `(V_A^*)^+` of the order
ideal `V_A = orderIdeal {f : L2Unit | 0 ≤ f}` also has no extremal rays and is not well-capped
(`eigenform_final.tex`, Section 2, line 344). -/
theorem not_isWellCapped_weakAlgDual_positiveCone_orderIdeal_L2Unit :
    ¬ PointedCone.IsWellCapped
      (WeakAlgDual.positiveCone (orderIdeal {f : L2Unit | 0 ≤ f})) := by
  intro hcap
  apply not_isWellCapped_weakAlgDual_positiveCone_L2Unit
  rw [PointedCone.isWellCapped_iff] at hcap ⊢
  intro ξ₀ hξ₀
  let incl : orderIdeal {f : L2Unit | 0 ≤ f} →ₗ[ℝ] L2Unit :=
    (orderIdeal {f : L2Unit | 0 ≤ f}).subtype
  let equivTop : orderIdeal {f : L2Unit | 0 ≤ f} ≃ₗ[ℝ] L2Unit :=
    LinearEquiv.ofTop _ orderIdeal_nonneg_L2Unit_eq_top
  let pullback : WeakAlgDual (orderIdeal {f : L2Unit | 0 ≤ f}) →L[ℝ] WeakAlgDual L2Unit :=
    WeakAlgDual.dualMap equivTop.symm.toLinearMap
  have hpull_apply : ∀ (η : WeakAlgDual (orderIdeal {f : L2Unit | 0 ≤ f})) (f : L2Unit),
      pullback η f = η (equivTop.symm f) := fun _ _ ↦ rfl
  let η₀ : WeakAlgDual (orderIdeal {f : L2Unit | 0 ≤ f}) := WeakAlgDual.dualMap incl ξ₀
  have hη₀_mem : η₀ ∈ WeakAlgDual.positiveCone (orderIdeal {f : L2Unit | 0 ≤ f}) :=
    fun u hu ↦ hξ₀ u.1 hu
  obtain ⟨B, hB, hη₀B⟩ := hcap η₀ hη₀_mem
  refine ⟨pullback '' B, ?_, ⟨η₀, hη₀B, ?_⟩⟩
  · refine ⟨?_, hB.isCompact.image pullback.continuous, hB.convex.linear_image pullback.toLinearMap,
      ?_⟩
    · rintro _ ⟨η, hηB, rfl⟩ f hf
      rw [hpull_apply]
      exact hB.subset hηB (equivTop.symm f) hf
    · have himg_sdiff :
          (WeakAlgDual.positiveCone L2Unit : Set (WeakAlgDual L2Unit)) \ (pullback '' B) =
            pullback '' ((WeakAlgDual.positiveCone (orderIdeal {f : L2Unit | 0 ≤ f}) :
              Set (WeakAlgDual (orderIdeal {f : L2Unit | 0 ≤ f}))) \ B) := by
        ext ξ
        constructor
        · rintro ⟨hξ_pos, hξ_not⟩
          refine ⟨WeakAlgDual.dualMap incl ξ, ⟨fun u hu ↦ hξ_pos u.1 hu, fun hmem ↦ hξ_not ?_⟩, ?_⟩
          · refine ⟨WeakAlgDual.dualMap incl ξ, hmem, ?_⟩
            ext f
            rw [hpull_apply, WeakAlgDual.dualMap_apply]
            change ξ (equivTop (equivTop.symm f)) = ξ f
            rw [LinearEquiv.apply_symm_apply]
          · ext f
            rw [hpull_apply, WeakAlgDual.dualMap_apply]
            change ξ (equivTop (equivTop.symm f)) = ξ f
            rw [LinearEquiv.apply_symm_apply]
        · rintro ⟨η, ⟨hη_pos, hη_not⟩, rfl⟩
          refine ⟨fun f hf ↦ hη_pos (equivTop.symm f) hf, ?_⟩
          rintro ⟨η', hη'B, heq⟩
          apply hη_not
          have hη_eq : η' = η := by
            ext u
            have h1 := congrArg (fun φ : WeakAlgDual L2Unit ↦ φ (equivTop u)) heq
            rw [hpull_apply, hpull_apply, LinearEquiv.symm_apply_apply] at h1
            exact h1
          rwa [← hη_eq]
      rw [himg_sdiff]
      exact hB.convex_sdiff.linear_image pullback.toLinearMap
  · ext f
    rw [hpull_apply]; change ξ₀ (equivTop (equivTop.symm f)) = ξ₀ f
    rw [LinearEquiv.apply_symm_apply]

/-- The pointed cone `(V*)⁺` of positive linear functionals in `Module.Dual ℝ V`. -/
def dualPositiveCone (V : Type*) [AddCommGroup V] [PartialOrder V] [Module ℝ V] :
    _root_.PointedCone ℝ (Module.Dual ℝ V) where
  carrier := {ξ : Module.Dual ℝ V | ∀ u : V, 0 ≤ u → 0 ≤ ξ u}
  zero_mem' _ _ := le_rfl
  add_mem' {_ _} hξ hη u hu := add_nonneg (hξ u hu) (hη u hu)
  smul_mem' c {_} hξ u hu := mul_nonneg c.2 (hξ u hu)

@[simp]
theorem mem_dualPositiveCone {V : Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]
    {ξ : Module.Dual ℝ V} : ξ ∈ dualPositiveCone V ↔ ∀ u : V, 0 ≤ u → 0 ≤ ξ u :=
  Iff.rfl

/-- For `V = L^2([0, 1])` and `A = V^+`, the algebraic dual positive cone `(V_A^*)^+` has no
extremal rays (`eigenform_final.tex`, Section 2, line 344). -/
theorem no_isExtremeRay_dualPositiveCone_orderIdeal_L2Unit :
    ∀ ξ : Module.Dual ℝ (orderIdeal {f : L2Unit | 0 ≤ f}),
      ¬ PointedCone.IsExtremeRay (dualPositiveCone (orderIdeal {f : L2Unit | 0 ≤ f})) ξ := by
  intro ξ hξ
  let equivTop : orderIdeal {f : L2Unit | 0 ≤ f} ≃ₗ[ℝ] L2Unit :=
    LinearEquiv.ofTop _ orderIdeal_nonneg_L2Unit_eq_top
  let pullback : Module.Dual ℝ (orderIdeal {f : L2Unit | 0 ≤ f}) ≃ₗ[ℝ] WeakAlgDual L2Unit :=
    { toFun := fun η ↦ WeakAlgDual.ofDual (η.comp equivTop.symm.toLinearMap)
      map_add' := fun _ _ ↦ by ext f; rfl
      map_smul' := fun _ _ ↦ by ext f; rfl
      invFun := fun φ ↦ (WeakAlgDual.toDual φ).comp equivTop.toLinearMap
      left_inv := fun η ↦ by
        ext u
        change η (equivTop.symm (equivTop u)) = η u
        rw [LinearEquiv.symm_apply_apply]
      right_inv := fun φ ↦ by
        ext f
        change φ (equivTop (equivTop.symm f)) = φ f
        rw [LinearEquiv.apply_symm_apply] }
  have hmem_iff : ∀ η : Module.Dual ℝ (orderIdeal {f : L2Unit | 0 ≤ f}),
      pullback η ∈ WeakAlgDual.positiveCone L2Unit ↔
        η ∈ dualPositiveCone (orderIdeal {f : L2Unit | 0 ≤ f}) := by
    intro η
    constructor
    · intro h u hu
      have heq : pullback η (equivTop u) = η u := by
        change η (equivTop.symm (equivTop u)) = η u
        rw [LinearEquiv.symm_apply_apply]
      rw [← heq]
      exact h (equivTop u) hu
    · intro h f hf
      exact h (equivTop.symm f) hf
  apply no_isExtremeRay_weakAlgDual_positiveCone_L2Unit (pullback ξ)
  refine ⟨(hmem_iff ξ).mpr hξ.mem,
    fun h0 ↦ hξ.ne_zero (pullback.injective (h0.trans (map_zero pullback).symm)),
    fun y z hy hz hsum ↦ ?_⟩
  obtain ⟨⟨a, ha, hya⟩, ⟨b, hb, hzb⟩⟩ := hξ.eq_smul_of_add_eq
    ((hmem_iff (pullback.symm y)).mp (by simpa using hy))
    ((hmem_iff (pullback.symm z)).mp (by simpa using hz))
    (pullback.injective (by simpa [map_add] using hsum))
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · simpa [map_smul] using congrArg pullback hya
  · simpa [map_smul] using congrArg pullback hzb

/-- For `V = L^2([0, 1])` and `A = V^+`, the algebraic dual positive cone `(V_A^*)^+` is **not**
well-capped in **any** Hausdorff locally convex topology on `V_A^*` (expressed via any Hausdorff
locally convex space `E` linearly equivalent to `V_A^*`, `eigenform_final.tex`, line 344). -/
theorem not_isWellCapped_dualPositiveCone_orderIdeal_L2Unit_of_locallyConvex
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (e : Module.Dual ℝ (orderIdeal {f : L2Unit | 0 ≤ f}) ≃ₗ[ℝ] E) :
    ¬ PointedCone.IsWellCapped
      ((dualPositiveCone (orderIdeal {f : L2Unit | 0 ≤ f})).map e.toLinearMap) := by
  intro hcap
  let oneL2 : L2Unit := Lp.const 2 unitIntervalMeasure (1 : ℝ)
  let equivTop : orderIdeal {f : L2Unit | 0 ≤ f} ≃ₗ[ℝ] L2Unit :=
    LinearEquiv.ofTop _ orderIdeal_nonneg_L2Unit_eq_top
  let ξ₀ : Module.Dual ℝ (orderIdeal {f : L2Unit | 0 ≤ f}) :=
    (InnerProductSpace.toDual ℝ L2Unit oneL2).toLinearMap.comp equivTop.toLinearMap
  have hξ₀_mem : ξ₀ ∈ dualPositiveCone (orderIdeal {f : L2Unit | 0 ≤ f}) := by
    intro u hu
    change ⟪oneL2, (u : L2Unit)⟫_ℝ ≥ 0
    rw [L2Unit_inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [Lp.coeFn_const 2 unitIntervalMeasure (1 : ℝ),
      (Lp.coeFn_nonneg (u : L2Unit)).mpr hu] with x h1 hux
    rw [h1]; simpa using hux
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have hval : ξ₀ (equivTop.symm oneL2) = 0 :=
      congrArg (fun φ : Module.Dual ℝ (orderIdeal {f : L2Unit | 0 ≤ f}) ↦
        φ (equivTop.symm oneL2)) h0
    have hnorm1 : ‖oneL2‖ = 1 := by
      dsimp only [oneL2]
      rw [Lp.norm_const' 2 unitIntervalMeasure (1 : ℝ) (by norm_num) (by norm_num)]
      simp [unitIntervalMeasure, Measure.real]
    have hinner : ξ₀ (equivTop.symm oneL2) = 1 := by
      change ⟪oneL2, (equivTop (equivTop.symm oneL2))⟫_ℝ = 1
      rw [LinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq, hnorm1, one_pow]
    linarith
  obtain ⟨y, hy_ray⟩ := hcap.exists_isExtremeRay
    ⟨e ξ₀, ⟨ξ₀, hξ₀_mem, rfl⟩, fun h0 ↦ hξ₀_ne (e.injective (h0.trans (map_zero e).symm))⟩
  apply no_isExtremeRay_dualPositiveCone_orderIdeal_L2Unit (e.symm y)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hy_ray.mem
  refine ⟨by simpa [← hξ_eq] using hξ_mem,
    fun h0 ↦ hy_ray.ne_zero (e.symm.injective (h0.trans (map_zero e.symm).symm)),
    fun u v hu hv hsum ↦ ?_⟩
  obtain ⟨⟨a, ha, hua⟩, ⟨b, hb, hvb⟩⟩ := hy_ray.eq_smul_of_add_eq
    ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (by simpa [map_add] using congrArg e hsum)
  refine ⟨⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
  · simpa [map_smul] using congrArg e.symm hua
  · simpa [map_smul] using congrArg e.symm hvb

end L2Counterexample

end Papers.arxiv_2512_10646
