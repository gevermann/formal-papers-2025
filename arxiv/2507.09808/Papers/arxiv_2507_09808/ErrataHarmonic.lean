module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09808.Preliminaries
public import Papers.arxiv_2507_09808.FrankWolfe
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexample: Non-Summable Absolute Influences in Fully-Corrective Frank-Wolfe

Constructive Lean 4 counterexample showing that the hypotheses of the fc-FW convergence theorem
in Di Yu, Shane G. Henderson, and Raghu Pasupathy, "Frank-Wolfe Recursions for the Emergency
Response Problem on Measure Spaces" (`arXiv:2507.09808v1`, `CC BY 4.0`) do not imply `ℓ¹`
summability `∑_k |h_{μ_k}(x_star k)| < ∞` even when every `x_star k` globally minimizes `h_{μ_k}`
over `X` (both for `A₀ = ∅` and for `A₀ = {μ₀}`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `not_summable_abs_influence_fcFW`: fc-FW counterexample on `X = [0, 1] × {0}` with
  `J(μ) = (1 / 2) * ∑' m, (μ.real S_m) ^ 2` where `|h_{μ_{k+1}}(x_star (k+1))| = 1 / (k + 1)`.
- `not_summable_abs_influence_fcFW_singleton_init`: corresponding counterexample with
  `A 0 = {μ 0}` (`μ 0 ∈ measureConvexHull (A 0)`).

## Source correspondence

- Section 3.2: `not_summable_abs_influence_fcFW`,
  `not_summable_abs_influence_fcFW_singleton_init`.

## Formalization Notes

Documents the `ℓ¹` vs. `ℓ²` summability discrepancy in `\label{thm:convfcFW}`; see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2507_09808

private noncomputable def errataStrip (m : ℕ) : Set Plane2 :=
  {x : Plane2 | x 0 ∈ Ioc (1 / ((m : ℝ) + 2)) (1 / ((m : ℝ) + 1))}

private theorem measurableSet_errataStrip (m : ℕ) : MeasurableSet (errataStrip m) := by
  have hcont : Continuous (fun x : Plane2 ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
      (PiLp.continuous_ofLp 2 _)
  exact measurableSet_Ioc.preimage hcont.measurable

private theorem errataStrip_pairwiseDisjoint :
    Pairwise (fun i j ↦ Disjoint (errataStrip i) (errataStrip j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h1 : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by
      have : i + 1 ≤ j := Nat.succ_le_of_lt hlt
      exact_mod_cast Nat.add_le_add_right this 1
    have h2 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith [hxi.1, hxj.2]
  · have h1 : (j : ℝ) + 2 ≤ (i : ℝ) + 1 := by
      have : j + 1 ≤ i := Nat.succ_le_of_lt hlt
      exact_mod_cast Nat.add_le_add_right this 1
    have h2 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith [hxj.1, hxi.2]

private noncomputable def errataStripPt (m : ℕ) : Plane2 :=
  WithLp.toLp 2 ![1 / ((m : ℝ) + 1), 0]

private theorem errataStripPt_mem_strip {m k : ℕ} :
    errataStripPt m ∈ errataStrip k ↔ m = k := by
  constructor
  · intro hm
    by_contra hne
    have hmem : errataStripPt m ∈ errataStrip m := by
      simp only [errataStrip, errataStripPt, mem_ofPred_eq, mem_Ioc, Matrix.cons_val_zero]
      exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith), le_rfl⟩
    exact (Set.disjoint_left.mp (errataStrip_pairwiseDisjoint hne)) hmem hm
  · rintro rfl
    simp only [errataStrip, errataStripPt, mem_ofPred_eq, mem_Ioc, Matrix.cons_val_zero]
    exact ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith), le_rfl⟩

private theorem errataStripPt_mem_unitSeg (m : ℕ) :
    errataStripPt m ∈ {x : Plane2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0} := by
  simp only [errataStripPt, mem_ofPred_eq, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨by positivity,
    div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩, trivial⟩

private theorem errataStripPt_injective : Function.Injective errataStripPt := by
  intro m₁ m₂ h
  have hmem : errataStripPt m₁ ∈ errataStrip m₂ :=
    h ▸ errataStripPt_mem_strip.mpr rfl
  exact errataStripPt_mem_strip.mp hmem

private theorem tsum_measureReal_strip_le {σ : Measure Plane2} [IsFiniteMeasure σ] :
    Summable (fun m : ℕ ↦ (σ.real (errataStrip m)) ^ 2) ∧
      Summable (fun m : ℕ ↦ σ.real (errataStrip m)) := by
  have hsum_enn : ∑' m : ℕ, σ (errataStrip m) = σ (⋃ m : ℕ, errataStrip m) :=
    (measure_iUnion errataStrip_pairwiseDisjoint measurableSet_errataStrip).symm
  have hle_enn : ∑' m : ℕ, σ (errataStrip m) ≤ σ univ :=
    hsum_enn ▸ measure_mono (subset_univ _)
  have hne_top : (∑' m : ℕ, σ (errataStrip m)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top σ univ) hle_enn
  have hsumm_enn : Summable (fun m : ℕ ↦ σ.real (errataStrip m)) :=
    ENNReal.summable_toReal hne_top
  have hsq : Summable (fun m : ℕ ↦ (σ.real (errataStrip m)) ^ 2) := by
    have hmul : Summable (fun m : ℕ ↦ σ.real univ * σ.real (errataStrip m)) :=
      hsumm_enn.mul_left (σ.real univ)
    refine hmul.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    have hle1 : σ.real (errataStrip m) ≤ σ.real univ := measureReal_mono (subset_univ _)
    calc (σ.real (errataStrip m)) ^ 2 = σ.real (errataStrip m) * σ.real (errataStrip m) := sq _
      _ ≤ σ.real univ * σ.real (errataStrip m) :=
          mul_le_mul_of_nonneg_right hle1 measureReal_nonneg
  exact ⟨hsq, hsumm_enn⟩

private theorem strip_pos_neg_sum_le {σ₁ σ₂ : Measure Plane2} {X : Set Plane2} {b : ℝ}
    (h₁ : σ₁ ∈ fixedMassMeasures X b) (h₂ : σ₂ ∈ fixedMassMeasures X b) (hb : b = 1)
    (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ m ∈ s, P m → σ₂.real (errataStrip m) ≤ σ₁.real (errataStrip m)) :
    ∑ m ∈ s.filter P, ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2) ≤
      2 * tvDist X σ₁ σ₂ := by
  have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
  have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
  let sP : Finset ℕ := s.filter P
  let S_P : Set Plane2 := ⋃ m ∈ sP, errataStrip m
  have hS_meas : MeasurableSet S_P :=
    Finset.measurableSet_biUnion sP (fun m _ ↦ measurableSet_errataStrip m)
  have hdisj : (sP : Set ℕ).PairwiseDisjoint errataStrip :=
    fun i _ j _ hij ↦ errataStrip_pairwiseDisjoint hij
  have hsum_eq : ∀ (σ : Measure Plane2), IsFiniteMeasure σ →
      ∑ m ∈ sP, σ.real (errataStrip m) = σ.real S_P := by
    intro σ _
    rw [Measure.real, measure_biUnion_finset hdisj (fun m _ ↦ measurableSet_errataStrip m),
      ENNReal.toReal_sum (fun m _ ↦ measure_ne_top σ _)]
    rfl
  have hterm_le : ∀ m ∈ sP,
      (σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2 ≤
        2 * (σ₁.real (errataStrip m) - σ₂.real (errataStrip m)) := by
    intro m hm
    have hle := hP m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    have ha : σ₁.real (errataStrip m) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (hb ▸ real_univ_of_mem_fixedMassMeasures h₁)
    have hbm : σ₂.real (errataStrip m) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (hb ▸ real_univ_of_mem_fixedMassMeasures h₂)
    nlinarith
  calc ∑ m ∈ sP, ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2)
      ≤ ∑ m ∈ sP, 2 * (σ₁.real (errataStrip m) - σ₂.real (errataStrip m)) :=
        Finset.sum_le_sum hterm_le
    _ = 2 * (σ₁.real S_P - σ₂.real S_P) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_eq σ₁ ‹_›, hsum_eq σ₂ ‹_›]
    _ ≤ 2 * |σ₁.real S_P - σ₂.real S_P| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
    _ ≤ 2 * tvDist X σ₁ σ₂ :=
        mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_tvDist_of_compl_zero
          (compl_eq_zero_of_mem_fixedMassMeasures h₁)
          (compl_eq_zero_of_mem_fixedMassMeasures h₂) hS_meas) zero_le_two

/-- Non-summable absolute influences along fully-corrective Frank-Wolfe:
on `X = [0, 1] × {0}` with `b = 1` and `J(μ) = (1 / 2) ∑' m, (μ.real (errataStrip m))^2`,
running fc-FW from `μ 0 = δ_{errataStripPt 0}`, `A 0 = ∅` with global influence minimizers
`x_star k = errataStripPt (k + 1)` yields `μ k = k⁻¹ ∑_{i = 1}^{k} δ_{errataStripPt i}` for
`k ≥ 1`, giving `|h_{μ k}(x_star k)| = 1 / k`, which is not summable. -/
theorem not_summable_abs_influence_fcFW :
    ∃ (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ)
      (A : ℕ → Set (Measure Plane2)) (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2),
      0 < b ∧ 0 < tvDiam X b ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      IsLSmooth X b L J ∧ IsConvexOnMeasures X b J ∧
      (∃ J_lb : ℝ, ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) ∧
      A 0 = ∅ ∧ IsFcFWSequence X b J A μ x_star ∧
      (∀ k x, x ∈ X → influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x) ∧
      ¬ Summable (fun k : ℕ ↦ |influenceFunction J b (μ k) (x_star k)|) := by
  classical
  let X : Set Plane2 := {x : Plane2 | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 = 0}
  let b : ℝ := 1
  let L : ℝ := 3
  let J : Measure Plane2 → ℝ := fun σ ↦ (1 / 2 : ℝ) * ∑' m : ℕ, (σ.real (errataStrip m)) ^ 2
  have hX_eq : X = Set.image (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) (Icc 0 1) := by
    ext x
    simp only [X, mem_ofPred_eq, mem_Icc, mem_image]
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨x 0, hx0, ?_⟩
      ext i; fin_cases i <;> simp [hx1]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, rfl⟩
  have hX_comp : IsCompact X := by
    rw [hX_eq]
    have hcont : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 ![t, 0] : Plane2)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_id
      · exact continuous_const
    exact isCompact_Icc.image hcont
  have hX_cvx : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    simp only [X, mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩, ?_⟩
    rw [hx.2, hy.2]; ring
  have hptX : ∀ m : ℕ, errataStripPt m ∈ X := errataStripPt_mem_unitSeg
  have h01_ne : errataStripPt 0 ≠ errataStripPt 1 :=
    fun h ↦ absurd (errataStripPt_injective h) (by norm_num)
  have hR_pos : 0 < tvDiam X b := by
    rw [tvDiam_eq_of_nontrivial zero_le_one (hptX 0) (hptX 1) h01_ne]
    exact zero_lt_one
  let U : Set Plane2 := ⋃ m : ℕ, errataStrip m
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion measurableSet_errataStrip
  have hvm_and_inf : ∀ {σ : Measure Plane2} (hσ : σ ∈ fixedMassMeasures X b),
      let φ : Plane2 → ℝ :=
        fun z ↦ ∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ.real (errataStrip m)) z
      Measurable φ ∧ (∀ ν ∈ fixedMassMeasures X b, Integrable φ ν) ∧
        (∀ ν ∈ fixedMassMeasures X b,
          HasDirectionalDeriv J σ ν (∫ z, φ z ∂ν - ∫ z, φ z ∂σ)) ∧
        (∀ x ∈ X, influenceFunction J b σ x =
          (∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ.real (errataStrip m)) x) -
            ∑' m : ℕ, (σ.real (errataStrip m)) ^ 2) := by
    intro σ hσ
    have : IsFiniteMeasure σ := isFiniteMeasure_of_mem_fixedMassMeasures hσ
    let φ : Plane2 → ℝ :=
      fun z ↦ ∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ.real (errataStrip m)) z
    have hφ_meas : Measurable φ :=
      Measurable.tsum fun m ↦ measurable_const.indicator (measurableSet_errataStrip m)
    have hφ_bdd : ∀ z : Plane2, ‖φ z‖ ≤ b := by
      intro z
      rw [Real.norm_eq_abs]
      by_cases hex : ∃ m : ℕ, z ∈ errataStrip m
      · obtain ⟨m, hm⟩ := hex
        have htsum : φ z = σ.real (errataStrip m) := by
          dsimp [φ]
          rw [tsum_eq_single m]
          · exact Set.indicator_of_mem hm _
          · intro n hne
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (errataStrip_pairwiseDisjoint hne.symm) hm) _
        rw [htsum, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq (real_univ_of_mem_fixedMassMeasures hσ)
      · have hzero : φ z = 0 := by
          dsimp [φ]
          have h0 : ∀ m : ℕ, (errataStrip m).indicator (fun _ ↦ σ.real (errataStrip m)) z = 0 :=
            fun m ↦ Set.indicator_of_notMem (fun hm ↦ hex ⟨m, hm⟩) _
          simp_rw [h0, tsum_zero]
        rw [hzero, abs_zero]
        norm_num [b]
    have hφ_int : ∀ ν ∈ fixedMassMeasures X b, Integrable φ ν := by
      intro ν hν
      have : IsFiniteMeasure ν := isFiniteMeasure_of_mem_fixedMassMeasures hν
      exact Integrable.of_bound hφ_meas.aestronglyMeasurable b (Eventually.of_forall hφ_bdd)
    have hint_tsum : ∀ {ν : Measure Plane2}, IsFiniteMeasure ν →
        ∫ z, φ z ∂ν = ∑' m : ℕ, σ.real (errataStrip m) * ν.real (errataStrip m) := by
      intro ν hfin
      have hφ_int_ν : Integrable φ ν :=
        Integrable.of_bound hφ_meas.aestronglyMeasurable b (Eventually.of_forall hφ_bdd)
      have hU_int : ∫ z, φ z ∂ν = ∫ z in U, φ z ∂ν := by
        rw [← integral_add_compl hU_meas hφ_int_ν]
        have hzero : ∫ z in Uᶜ, φ z ∂ν = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
          dsimp [φ]
          have hterm0 : ∀ m : ℕ,
              (errataStrip m).indicator (fun _ ↦ σ.real (errataStrip m)) z = 0 :=
            fun m ↦ Set.indicator_of_notMem (fun hm ↦ hz (mem_iUnion_of_mem m hm)) _
          simp_rw [hterm0, tsum_zero]
        rw [hzero, add_zero]
      have hhasSum := hasSum_integral_iUnion measurableSet_errataStrip errataStrip_pairwiseDisjoint
        hφ_int_ν.integrableOn
      have hterm : ∀ m : ℕ, ∫ z in errataStrip m, φ z ∂ν =
          σ.real (errataStrip m) * ν.real (errataStrip m) := by
        intro m
        have hcongr : Set.EqOn φ (fun _ ↦ σ.real (errataStrip m)) (errataStrip m) := by
          intro z hz
          dsimp [φ]
          rw [tsum_eq_single m (fun n hne ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (errataStrip_pairwiseDisjoint hne.symm) hz) _)]
          exact Set.indicator_of_mem hz _
        rw [setIntegral_congr_fun (measurableSet_errataStrip m) hcongr,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      simp_rw [hterm] at hhasSum
      rw [hU_int, hhasSum.tsum_eq]
    have hdir_all : ∀ ν ∈ fixedMassMeasures X b,
        HasDirectionalDeriv J σ ν (∫ z, φ z ∂ν - ∫ z, φ z ∂σ) := by
      intro ν hν
      have : IsFiniteMeasure ν := isFiniteMeasure_of_mem_fixedMassMeasures hν
      rw [hint_tsum ‹_›, hint_tsum ‹_›]
      have hs1 : Summable (fun m : ℕ ↦ (σ.real (errataStrip m)) ^ 2) :=
        (tsum_measureReal_strip_le (σ := σ)).1
      have hs2 : Summable (fun m : ℕ ↦ (ν.real (errataStrip m)) ^ 2) :=
        (tsum_measureReal_strip_le (σ := ν)).1
      have hprod : Summable (fun m : ℕ ↦ σ.real (errataStrip m) * ν.real (errataStrip m)) := by
        have hmul : Summable (fun m : ℕ ↦ b * ν.real (errataStrip m)) :=
          (tsum_measureReal_strip_le (σ := ν)).2.mul_left b
        refine hmul.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
          (fun m ↦ mul_le_mul_of_nonneg_right
            ((measureReal_mono (subset_univ _)).trans_eq (real_univ_of_mem_fixedMassMeasures hσ))
            measureReal_nonneg)
      have hdiff_s : Summable (fun m : ℕ ↦
          σ.real (errataStrip m) * ν.real (errataStrip m) - (σ.real (errataStrip m)) ^ 2) :=
        hprod.sub hs1
      have hquad_s :
          Summable (fun m : ℕ ↦ (ν.real (errataStrip m) - σ.real (errataStrip m)) ^ 2) := by
        have heq : (fun m : ℕ ↦ (ν.real (errataStrip m) - σ.real (errataStrip m)) ^ 2) =
            fun m ↦ (ν.real (errataStrip m)) ^ 2 -
              2 * (σ.real (errataStrip m) * ν.real (errataStrip m)) +
              (σ.real (errataStrip m)) ^ 2 := by
          ext m; ring
        rw [heq]
        exact (hs2.sub (hprod.mul_left 2)).add hs1
      have hquot : (fun t : ℝ ↦ (J (convexCombMeasure t σ ν) - J σ) / t) =ᶠ[𝓝[>] (0 : ℝ)]
          fun t ↦ (∑' m : ℕ, σ.real (errataStrip m) * ν.real (errataStrip m) -
              ∑' m : ℕ, σ.real (errataStrip m) * σ.real (errataStrip m)) +
            (1 / 2 : ℝ) * t * ∑' m : ℕ, (ν.real (errataStrip m) - σ.real (errataStrip m)) ^ 2 := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have ht0 : t ≠ 0 := ht.1.ne'
        have hterm_eq : ∀ m : ℕ, ((convexCombMeasure t σ ν).real (errataStrip m)) ^ 2 =
            (σ.real (errataStrip m)) ^ 2 +
              2 * t * (σ.real (errataStrip m) * ν.real (errataStrip m) -
                (σ.real (errataStrip m)) ^ 2) +
              t ^ 2 * (ν.real (errataStrip m) - σ.real (errataStrip m)) ^ 2 := by
          intro m
          rw [convexCombMeasure_real_apply ⟨ht.1.le, ht.2.le⟩]
          ring
        dsimp [J]
        simp_rw [hterm_eq]
        rw [Summable.tsum_add (hs1.add (hdiff_s.mul_left (2 * t))) (hquad_s.mul_left (t ^ 2)),
          Summable.tsum_add hs1 (hdiff_s.mul_left (2 * t)),
          tsum_mul_left, tsum_mul_left, hprod.tsum_sub hs1]
        have hsq_eq : ∑' m : ℕ, σ.real (errataStrip m) * σ.real (errataStrip m) =
            ∑' m : ℕ, (σ.real (errataStrip m)) ^ 2 := by
          congr 1; ext m; ring
        rw [hsq_eq]
        field_simp [ht0]
        ring
      have htend_lin : Tendsto (fun t : ℝ ↦
          (∑' m : ℕ, σ.real (errataStrip m) * ν.real (errataStrip m) -
              ∑' m : ℕ, σ.real (errataStrip m) * σ.real (errataStrip m)) +
            (1 / 2 : ℝ) * t * ∑' m : ℕ, (ν.real (errataStrip m) - σ.real (errataStrip m)) ^ 2)
          (𝓝[>] 0)
          (𝓝 (∑' m : ℕ, σ.real (errataStrip m) * ν.real (errataStrip m) -
            ∑' m : ℕ, σ.real (errataStrip m) * σ.real (errataStrip m))) := by
        have hcont : Continuous (fun t : ℝ ↦
            (∑' m : ℕ, σ.real (errataStrip m) * ν.real (errataStrip m) -
                ∑' m : ℕ, σ.real (errataStrip m) * σ.real (errataStrip m)) +
              (1 / 2 : ℝ) * t *
                ∑' m : ℕ, (ν.real (errataStrip m) - σ.real (errataStrip m)) ^ 2) := by
          fun_prop
        have hc0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using hc0
      exact htend_lin.congr' hquot.symm
    refine ⟨hφ_meas, hφ_int, hdir_all, fun x hx ↦ ?_⟩
    have hdir_pt := hdir_all (scaledDirac b x) (scaledDirac_mem_fixedMassMeasures zero_le_one hx)
    have hdirac_int : ∫ z, φ z ∂(scaledDirac b x) = φ x := by
      have : IsFiniteMeasure (scaledDirac b x) :=
        isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hx)
      rw [scaledDirac_def, integral_smul_measure, integral_dirac' φ x hφ_meas.stronglyMeasurable,
        smul_eq_mul, show b = 1 from rfl, ENNReal.toReal_ofReal zero_le_one, one_mul]
    have hself_int : ∫ z, φ z ∂σ = ∑' m : ℕ, (σ.real (errataStrip m)) ^ 2 := by
      rw [hint_tsum ‹_›]
      congr 1; ext m; ring
    rw [influenceFunction_def, hdir_pt.vonMisesDeriv_eq, hdirac_int, hself_int]
  have hvm : HasVonMisesDeriv X b J := fun σ hσ ↦ by
    obtain ⟨hm, hi, hd, _⟩ := hvm_and_inf hσ
    exact ⟨_, hm, hi, hd⟩
  have hinf : ∀ {σ : Measure Plane2} (hσ : σ ∈ fixedMassMeasures X b) {x : Plane2} (hx : x ∈ X),
      influenceFunction J b σ x =
        (∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ.real (errataStrip m)) x) -
          ∑' m : ℕ, (σ.real (errataStrip m)) ^ 2 := by
    intro σ hσ x hx
    exact (hvm_and_inf hσ).2.2.2 x hx
  have hLsm : IsLSmooth X b L J := by
    refine ⟨by norm_num [L], hvm, fun σ₁ h₁ σ₂ h₂ x hx ↦ ?_⟩
    have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
    have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
    rw [hinf h₁ hx, hinf h₂ hx]
    have hterm1 : |∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₁.real (errataStrip m)) x -
        ∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₂.real (errataStrip m)) x| ≤
        tvDist X σ₁ σ₂ := by
      by_cases hex : ∃ m : ℕ, x ∈ errataStrip m
      · obtain ⟨m, hm⟩ := hex
        have h1 : ∑' k : ℕ, (errataStrip k).indicator (fun _ ↦ σ₁.real (errataStrip k)) x =
            σ₁.real (errataStrip m) := by
          rw [tsum_eq_single m (fun n hne ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (errataStrip_pairwiseDisjoint hne.symm) hm) _)]
          exact Set.indicator_of_mem hm _
        have h2 : ∑' k : ℕ, (errataStrip k).indicator (fun _ ↦ σ₂.real (errataStrip k)) x =
            σ₂.real (errataStrip m) := by
          rw [tsum_eq_single m (fun n hne ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (errataStrip_pairwiseDisjoint hne.symm) hm) _)]
          exact Set.indicator_of_mem hm _
        rw [h1, h2]
        exact abs_measureReal_sub_le_tvDist_of_compl_zero
          (compl_eq_zero_of_mem_fixedMassMeasures h₁)
          (compl_eq_zero_of_mem_fixedMassMeasures h₂) (measurableSet_errataStrip m)
      · have h1 : ∑' k : ℕ, (errataStrip k).indicator (fun _ ↦ σ₁.real (errataStrip k)) x = 0 := by
          have h0 : ∀ k, (errataStrip k).indicator (fun _ ↦ σ₁.real (errataStrip k)) x = 0 :=
            fun k ↦ Set.indicator_of_notMem (fun hk ↦ hex ⟨k, hk⟩) _
          simp_rw [h0, tsum_zero]
        have h2 : ∑' k : ℕ, (errataStrip k).indicator (fun _ ↦ σ₂.real (errataStrip k)) x = 0 := by
          have h0 : ∀ k, (errataStrip k).indicator (fun _ ↦ σ₂.real (errataStrip k)) x = 0 :=
            fun k ↦ Set.indicator_of_notMem (fun hk ↦ hex ⟨k, hk⟩) _
          simp_rw [h0, tsum_zero]
        rw [h1, h2, sub_zero, abs_zero]
        exact tvDist_nonneg X σ₁ σ₂
    have hterm2 : |∑' m : ℕ, (σ₁.real (errataStrip m)) ^ 2 -
        ∑' m : ℕ, (σ₂.real (errataStrip m)) ^ 2| ≤ 2 * tvDist X σ₁ σ₂ := by
      have hs1 : Summable (fun m : ℕ ↦ (σ₁.real (errataStrip m)) ^ 2) :=
        (tsum_measureReal_strip_le (σ := σ₁)).1
      have hs2 : Summable (fun m : ℕ ↦ (σ₂.real (errataStrip m)) ^ 2) :=
        (tsum_measureReal_strip_le (σ := σ₂)).1
      have hpartial : ∀ s : Finset ℕ,
          |∑ m ∈ s, ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2)| ≤
            2 * tvDist X σ₁ σ₂ := by
        intro s
        let P : ℕ → Prop := fun m ↦ σ₂.real (errataStrip m) ≤ σ₁.real (errataStrip m)
        let Q : ℕ → Prop := fun m ↦ σ₁.real (errataStrip m) < σ₂.real (errataStrip m)
        have hsum_split :
            ∑ m ∈ s, ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2) =
              ∑ m ∈ s.filter P,
                  ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2) -
              ∑ m ∈ s.filter Q,
                  ((σ₂.real (errataStrip m)) ^ 2 - (σ₁.real (errataStrip m)) ^ 2) := by
          have hdisj : Disjoint (s.filter P) (s.filter Q) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ by dsimp [P, Q] at h1 h2; linarith)
          have hunion : s.filter P ∪ s.filter Q = s := by
            ext m
            simp only [Finset.mem_union, Finset.mem_filter, P, Q]
            exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
              fun h ↦ (le_or_gt (σ₂.real (errataStrip m)) (σ₁.real (errataStrip m))).elim
                (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩
          have hadd := Finset.sum_union hdisj (f := fun m ↦
            (σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2)
          rw [hunion] at hadd
          have hneg : ∑ m ∈ s.filter Q, ((σ₁.real (errataStrip m)) ^ 2 -
                (σ₂.real (errataStrip m)) ^ 2) =
              -(∑ m ∈ s.filter Q, ((σ₂.real (errataStrip m)) ^ 2 -
                (σ₁.real (errataStrip m)) ^ 2)) := by
            rw [← Finset.sum_neg_distrib]
            congr 1; ext m; ring
          linarith
        have hpos_nn : 0 ≤ ∑ m ∈ s.filter P, ((σ₁.real (errataStrip m)) ^ 2 -
            (σ₂.real (errataStrip m)) ^ 2) := by
          refine Finset.sum_nonneg fun m hm ↦ ?_
          have hle : σ₂.real (errataStrip m) ≤ σ₁.real (errataStrip m) :=
            (Finset.mem_filter.mp hm).2
          nlinarith [measureReal_nonneg (μ := σ₁) (s := errataStrip m),
            measureReal_nonneg (μ := σ₂) (s := errataStrip m)]
        have hneg_nn : 0 ≤ ∑ m ∈ s.filter Q, ((σ₂.real (errataStrip m)) ^ 2 -
            (σ₁.real (errataStrip m)) ^ 2) := by
          refine Finset.sum_nonneg fun m hm ↦ ?_
          have hlt : σ₁.real (errataStrip m) < σ₂.real (errataStrip m) :=
            (Finset.mem_filter.mp hm).2
          nlinarith [measureReal_nonneg (μ := σ₁) (s := errataStrip m),
            measureReal_nonneg (μ := σ₂) (s := errataStrip m)]
        have hpos_le := strip_pos_neg_sum_le h₁ h₂ rfl s P (fun _ _ hp ↦ hp)
        have hneg_le : ∑ m ∈ s.filter Q, ((σ₂.real (errataStrip m)) ^ 2 -
            (σ₁.real (errataStrip m)) ^ 2) ≤ 2 * tvDist X σ₁ σ₂ := by
          rw [tvDist_comm]
          exact strip_pos_neg_sum_le h₂ h₁ rfl s Q (fun _ _ hq ↦ hq.le)
        rw [hsum_split, abs_le]
        constructor <;> linarith
      have htend : Tendsto (fun s : Finset ℕ ↦
          |∑ m ∈ s, ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2)|) atTop
          (𝓝 |∑' m : ℕ, ((σ₁.real (errataStrip m)) ^ 2 - (σ₂.real (errataStrip m)) ^ 2)|) :=
        (hs1.sub hs2).hasSum.abs
      rw [← hs1.tsum_sub hs2]
      exact le_of_tendsto htend (Eventually.of_forall hpartial)
    calc |((∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₁.real (errataStrip m)) x) -
            ∑' m : ℕ, (σ₁.real (errataStrip m)) ^ 2) -
          ((∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₂.real (errataStrip m)) x) -
            ∑' m : ℕ, (σ₂.real (errataStrip m)) ^ 2)|
        = |((∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₁.real (errataStrip m)) x) -
            ∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₂.real (errataStrip m)) x) -
            (∑' m : ℕ, (σ₁.real (errataStrip m)) ^ 2 -
              ∑' m : ℕ, (σ₂.real (errataStrip m)) ^ 2)| := by ring_nf
      _ ≤ |∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₁.real (errataStrip m)) x -
            ∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ σ₂.real (errataStrip m)) x| +
          |∑' m : ℕ, (σ₁.real (errataStrip m)) ^ 2 -
            ∑' m : ℕ, (σ₂.real (errataStrip m)) ^ 2| := abs_sub _ _
      _ ≤ tvDist X σ₁ σ₂ + 2 * tvDist X σ₁ σ₂ := add_le_add hterm1 hterm2
      _ = L * tvDist X σ₁ σ₂ := by norm_num [L]; ring
  have hcvx : IsConvexOnMeasures X b J := by
    intro σ₁ h₁ σ₂ h₂ t ht
    have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
    have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
    have hs1 : Summable (fun m : ℕ ↦ (σ₁.real (errataStrip m)) ^ 2) :=
      (tsum_measureReal_strip_le (σ := σ₁)).1
    have hs2 : Summable (fun m : ℕ ↦ (σ₂.real (errataStrip m)) ^ 2) :=
      (tsum_measureReal_strip_le (σ := σ₂)).1
    have hcomb_mem := convexCombMeasure_mem_fixedMassMeasures h₁ h₂ ht
    have : IsFiniteMeasure (convexCombMeasure t σ₁ σ₂) :=
      isFiniteMeasure_of_mem_fixedMassMeasures hcomb_mem
    have hsc : Summable (fun m : ℕ ↦ ((convexCombMeasure t σ₁ σ₂).real (errataStrip m)) ^ 2) :=
      (tsum_measureReal_strip_le (σ := convexCombMeasure t σ₁ σ₂)).1
    have hterm_le : ∀ m : ℕ, ((convexCombMeasure t σ₁ σ₂).real (errataStrip m)) ^ 2 ≤
        (1 - t) * (σ₁.real (errataStrip m)) ^ 2 + t * (σ₂.real (errataStrip m)) ^ 2 := by
      intro m
      rw [convexCombMeasure_real_apply ht]
      nlinarith [sq_nonneg (σ₁.real (errataStrip m) - σ₂.real (errataStrip m)),
        mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    dsimp [J]
    have hsum_le := hsc.tsum_le_tsum hterm_le ((hs1.mul_left (1 - t)).add (hs2.mul_left t))
    rw [Summable.tsum_add (hs1.mul_left (1 - t)) (hs2.mul_left t), tsum_mul_left, tsum_mul_left]
      at hsum_le
    linarith
  let A : ℕ → Set (Measure Plane2)
    | 0 => ∅
    | k + 1 => (Finset.Icc 1 (k + 1)).image (fun i ↦ scaledDirac 1 (errataStripPt i))
  let x_star : ℕ → Plane2 := fun k ↦ errataStripPt (k + 1)
  let μ : ℕ → Measure Plane2
    | 0 => scaledDirac 1 (errataStripPt 0)
    | k + 1 =>
        ∑ i ∈ Finset.Icc 1 (k + 1),
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) • scaledDirac 1 (errataStripPt i)
  have hμ0_mem : μ 0 ∈ fixedMassMeasures X b :=
    scaledDirac_mem_fixedMassMeasures zero_le_one (hptX 0)
  have hμ_succ_hull : ∀ k : ℕ, μ (k + 1) ∈ measureConvexHull (A (k + 1)) := by
    intro k
    let n : ℕ := k + 1
    let w : Fin n → ℝ := fun _ ↦ 1 / ((k : ℝ) + 1)
    let σ : Fin n → Measure Plane2 := fun j ↦ scaledDirac 1 (errataStripPt (j.1 + 1))
    refine ⟨n, w, σ, ?_, ?_, ?_, ?_⟩
    · intro j; dsimp [w]; positivity
    · simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
      push_cast
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    · intro j
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc]
      exact ⟨j.1 + 1, ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)⟩, rfl⟩
    · dsimp [μ, σ, w]
      have hbij : Finset.Icc 1 (k + 1) = (Finset.univ : Finset (Fin n)).map
          ⟨fun j : Fin n ↦ j.1 + 1, fun j₁ j₂ h ↦ Fin.ext (by
            have : j₁.1 + 1 = j₂.1 + 1 := h
            exact Nat.succ.inj this)⟩ := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨⟨i - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.zero_lt_one) h2⟩,
            Nat.succ_pred_eq_of_pos h1⟩
        · rintro ⟨j, rfl⟩
          exact ⟨Nat.succ_pos _, Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)⟩
      rw [hbij, Finset.sum_map]
      rfl
  have hμ_mem : ∀ k : ℕ, μ k ∈ fixedMassMeasures X b := by
    intro k
    rcases k with _ | k
    · exact hμ0_mem
    · refine mem_fixedMassMeasures_of_mem_measureConvexHull ?_ (hμ_succ_hull k)
      intro σ hσ
      simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc] at hσ
      rcases hσ with ⟨i, _, rfl⟩
      exact scaledDirac_mem_fixedMassMeasures zero_le_one (hptX i)
  have hμ0_strip : ∀ m : ℕ, (μ 0).real (errataStrip m) = if m = 0 then 1 else 0 := by
    intro m
    change (scaledDirac 1 (errataStripPt 0)).real (errataStrip m) = _
    rw [scaledDirac_real_apply 1 zero_le_one]
    by_cases hm : m = 0
    · subst hm; simp [errataStripPt_mem_strip.mpr rfl]
    · have hnm : errataStripPt 0 ∉ errataStrip m :=
        fun h ↦ hm (errataStripPt_mem_strip.mp h).symm
      simp [hm, hnm]
  have hμ_succ_strip : ∀ k m : ℕ, (μ (k + 1)).real (errataStrip m) =
      if m ∈ Finset.Icc 1 (k + 1) then 1 / ((k : ℝ) + 1) else 0 := by
    intro k m
    have hsum_apply : ∀ (t : Finset ℕ),
        (∑ i ∈ t, ENNReal.ofReal (1 / ((k : ℝ) + 1)) • scaledDirac 1 (errataStripPt i))
          (errataStrip m) =
          ∑ i ∈ t, ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
            scaledDirac 1 (errataStripPt i) (errataStrip m) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, smul_apply, smul_eq_mul]
    change (∑ i ∈ Finset.Icc 1 (k + 1),
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) • scaledDirac 1 (errataStripPt i)).real
      (errataStrip m) = _
    rw [Measure.real, hsum_apply]
    have hnn : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hterm : ∀ i : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1)) *
        scaledDirac 1 (errataStripPt i) (errataStrip m) =
        if i = m then ENNReal.ofReal (1 / ((k : ℝ) + 1)) else 0 := by
      intro i
      rw [scaledDirac_apply, ENNReal.ofReal_one, one_mul,
        Measure.dirac_apply' _ (measurableSet_errataStrip m)]
      by_cases him : i = m
      · subst him
        simp [errataStripPt_mem_strip.mpr rfl]
      · have hnm : errataStripPt i ∉ errataStrip m :=
          fun h ↦ him (errataStripPt_mem_strip.mp h)
        simp [him, hnm]
    simp_rw [hterm, Finset.sum_ite_eq']
    split_ifs with hm
    · rw [ENNReal.toReal_ofReal hnn]
    · simp
  have hμ0_inf : ∀ x ∈ X, influenceFunction J b (μ 0) x =
      (if x ∈ errataStrip 0 then (1 : ℝ) else 0) - 1 := by
    intro x hx
    rw [hinf hμ0_mem hx]
    have hs1 : ∑' m : ℕ, (errataStrip m).indicator (fun _ ↦ (μ 0).real (errataStrip m)) x =
        if x ∈ errataStrip 0 then (1 : ℝ) else 0 := by
      rw [tsum_eq_single 0]
      · rw [hμ0_strip 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        by_cases hx0 : x ∈ errataStrip 0 <;> simp [hx0]
      · intro m hm
        rw [hμ0_strip m, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
        simp
    have hs2 : ∑' m : ℕ, ((μ 0).real (errataStrip m)) ^ 2 = 1 := by
      rw [tsum_eq_single 0]
      · rw [hμ0_strip 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; norm_num
      · intro m hm
        rw [hμ0_strip m, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]; norm_num
    rw [hs1, hs2]
  have hμ_succ_inf : ∀ (k : ℕ) (x : Plane2), x ∈ X →
      influenceFunction J b (μ (k + 1)) x =
        (if ∃ m ∈ Finset.Icc 1 (k + 1), x ∈ errataStrip m then (1 / ((k : ℝ) + 1) : ℝ) else 0) -
          1 / ((k : ℝ) + 1) := by
    intro k x hx
    rw [hinf (hμ_mem (k + 1)) hx]
    have hs1 : ∑' m : ℕ,
        (errataStrip m).indicator (fun _ ↦ (μ (k + 1)).real (errataStrip m)) x =
        if ∃ m ∈ Finset.Icc 1 (k + 1), x ∈ errataStrip m then (1 / ((k : ℝ) + 1) : ℝ) else 0 := by
      have hterm : ∀ m : ℕ,
          (errataStrip m).indicator (fun _ ↦ (μ (k + 1)).real (errataStrip m)) x =
            if m ∈ Finset.Icc 1 (k + 1) ∧ x ∈ errataStrip m then 1 / ((k : ℝ) + 1) else 0 := by
        intro m
        rw [hμ_succ_strip k m]
        by_cases hm : m ∈ Finset.Icc 1 (k + 1) <;> by_cases hxm : x ∈ errataStrip m <;>
          simp [hm, hxm]
      simp_rw [hterm]
      split_ifs with hex
      · obtain ⟨m, hm1, hm2⟩ := hex
        rw [tsum_eq_single m]
        · simp [hm1, hm2]
        · intro n hne
          have hdisj : x ∉ errataStrip n :=
            Set.disjoint_left.mp (errataStrip_pairwiseDisjoint hne.symm) hm2
          simp [hdisj]
      · have h0 : ∀ m,
            (if m ∈ Finset.Icc 1 (k + 1) ∧ x ∈ errataStrip m then 1 / ((k : ℝ) + 1) else 0) = 0 :=
          fun m ↦ ite_eq_right_iff.mpr (fun ⟨h1, h2⟩ ↦ absurd ⟨m, h1, h2⟩ hex)
        simp_rw [h0, tsum_zero]
    have hs2 : ∑' m : ℕ, ((μ (k + 1)).real (errataStrip m)) ^ 2 = 1 / ((k : ℝ) + 1) := by
      have hfin : ∑' m : ℕ, ((μ (k + 1)).real (errataStrip m)) ^ 2 =
          ∑ m ∈ Finset.Icc 1 (k + 1), (1 / ((k : ℝ) + 1)) ^ 2 := by
        have hterm : ∀ m : ℕ, ((μ (k + 1)).real (errataStrip m)) ^ 2 =
            if m ∈ Finset.Icc 1 (k + 1) then (1 / ((k : ℝ) + 1)) ^ 2 else 0 := by
          intro m
          rw [hμ_succ_strip k m]
          split_ifs <;> simp
        simp_rw [hterm]
        exact (tsum_eq_sum (s := Finset.Icc 1 (k + 1))
          (fun m hm ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hm))).trans
          (Finset.sum_congr rfl (fun m hm ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hm h)))
      rw [hfin, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      push_cast
      field_simp [hpos.ne']
    rw [hs1, hs2]
  have hfc : IsFcFWSequence X b J A μ x_star := by
    refine ⟨hμ0_mem, empty_subset _, fun k ↦ ?_⟩
    have hA_eq : A (k + 1) = insert (scaledDirac b (x_star k)) (A k) := by
      rcases k with _ | k
      · ext σ; simp [A, x_star, b]
      · ext σ
        simp only [A, x_star, b, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc, mem_insert_iff]
        constructor
        · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
          rcases eq_or_lt_of_le hi2 with rfl | hlt
          · left; rfl
          · right; exact ⟨i, ⟨hi1, Nat.lt_succ_iff.mp hlt⟩, rfl⟩
        · rintro (rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩)
          · exact ⟨k + 2, ⟨by omega, le_rfl⟩, rfl⟩
          · exact ⟨i, ⟨hi1, by omega⟩, rfl⟩
    have hinf_le_zero : influenceFunction J b (μ k) (x_star k) ≤ 0 := by
      rcases k with _ | k
      · rw [hμ0_inf (x_star 0) (hptX 1)]
        have h0 : x_star 0 ∉ errataStrip 0 :=
          fun h ↦ absurd (errataStripPt_mem_strip.mp h) (by norm_num)
        simp [h0]
      · rw [hμ_succ_inf k (x_star (k + 1)) (hptX (k + 2))]
        have hnot : ¬ ∃ m ∈ Finset.Icc 1 (k + 1), x_star (k + 1) ∈ errataStrip m := by
          rintro ⟨m, hm1, hm2⟩
          have heq := errataStripPt_mem_strip.mp hm2
          have := (Finset.mem_Icc.mp hm1).2
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_sub, neg_nonpos]
        positivity
    have hmin_hull : ∀ ν ∈ measureConvexHull (A (k + 1)), J (μ (k + 1)) ≤ J ν := by
      intro ν hν
      have hν_mem := mem_fixedMassMeasures_of_mem_measureConvexHull (by
        intro σ hσ
        simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc] at hσ
        rcases hσ with ⟨i, _, rfl⟩
        exact scaledDirac_mem_fixedMassMeasures zero_le_one (hptX i)) hν
      have : IsFiniteMeasure ν := isFiniteMeasure_of_mem_fixedMassMeasures hν_mem
      have hsum_Icc : ∑ m ∈ Finset.Icc 1 (k + 1), ν.real (errataStrip m) = 1 := by
        rcases hν with ⟨n, w, σ, hw0, hsum, hmem, rfl⟩
        have hcoe : ∀ (s : Set Plane2), MeasurableSet s →
            (∑ i : Fin n, ENNReal.ofReal (w i) • σ i).real s =
              ∑ i : Fin n, w i * (σ i).real s := by
          intro s _
          have h1 : ∀ t : Finset (Fin n),
              (∑ i ∈ t, ENNReal.ofReal (w i) • σ i) s =
                ∑ i ∈ t, ENNReal.ofReal (w i) * σ i s := by
            intro t
            induction t using Finset.induction with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih, smul_apply,
                smul_eq_mul]
          rw [Measure.real, h1 Finset.univ, ENNReal.toReal_sum]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hσi : σ i ∈ fixedMassMeasures X b := by
              have hi := hmem i
              simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc] at hi
              rcases hi with ⟨m, _, hmeq⟩
              rw [← hmeq]
              exact scaledDirac_mem_fixedMassMeasures zero_le_one (hptX m)
            have : IsFiniteMeasure (σ i) := isFiniteMeasure_of_mem_fixedMassMeasures hσi
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 i), Measure.real]
          · intro i _
            have hσi : σ i ∈ fixedMassMeasures X b := by
              have hi := hmem i
              simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc] at hi
              rcases hi with ⟨m, _, hmeq⟩
              rw [← hmeq]
              exact scaledDirac_mem_fixedMassMeasures zero_le_one (hptX m)
            have : IsFiniteMeasure (σ i) := isFiniteMeasure_of_mem_fixedMassMeasures hσi
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (σ i) s)
        let S_k : Set Plane2 := ⋃ m ∈ Finset.Icc 1 (k + 1), errataStrip m
        have hS_k_meas : MeasurableSet S_k :=
          Finset.measurableSet_biUnion (Finset.Icc 1 (k + 1))
            (fun m _ ↦ measurableSet_errataStrip m)
        have hsum_eq_Sk : ∑ m ∈ Finset.Icc 1 (k + 1),
            (∑ i : Fin n, ENNReal.ofReal (w i) • σ i).real (errataStrip m) =
            (∑ i : Fin n, ENNReal.ofReal (w i) • σ i).real S_k := by
          have hdisj_k : (Finset.Icc 1 (k + 1) : Set ℕ).PairwiseDisjoint errataStrip :=
            fun i _ j _ hij ↦ errataStrip_pairwiseDisjoint hij
          rw [Measure.real,
            measure_biUnion_finset hdisj_k (fun m _ ↦ measurableSet_errataStrip m),
            ENNReal.toReal_sum (fun m _ ↦ measure_ne_top _ _)]
          rfl
        rw [hsum_eq_Sk, hcoe S_k hS_k_meas]
        have hσi_S : ∀ i : Fin n, (σ i).real S_k = 1 := by
          intro i
          have hi := hmem i
          simp only [A, Finset.mem_coe, Finset.mem_image, Finset.mem_Icc] at hi
          rcases hi with ⟨m, hm1, hmeq⟩
          rw [← hmeq, scaledDirac_real_apply 1 zero_le_one]
          have hmem_Sk : errataStripPt m ∈ S_k :=
            mem_biUnion (Finset.mem_Icc.mpr hm1) (errataStripPt_mem_strip.mpr rfl)
          simp [hmem_Sk]
        simp_rw [hσi_S, mul_one, hsum]
      have hcs : (1 : ℝ) / ((k : ℝ) + 1) ≤
          ∑ m ∈ Finset.Icc 1 (k + 1), (ν.real (errataStrip m)) ^ 2 := by
        have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 (k + 1))
          (f := fun m ↦ ν.real (errataStrip m))
        rw [hsum_Icc, one_pow, Nat.card_Icc] at hsq
        simp only [Nat.add_sub_cancel] at hsq
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hkpos, mul_comm]
        push_cast at hsq
        exact hsq
      have hJ_μ : J (μ (k + 1)) = (1 / 2 : ℝ) * (1 / ((k : ℝ) + 1)) := by
        dsimp [J]
        congr 1
        have hfin : ∑' m : ℕ, ((μ (k + 1)).real (errataStrip m)) ^ 2 =
            ∑ m ∈ Finset.Icc 1 (k + 1), (1 / ((k : ℝ) + 1)) ^ 2 := by
          have hterm : ∀ m : ℕ, ((μ (k + 1)).real (errataStrip m)) ^ 2 =
              if m ∈ Finset.Icc 1 (k + 1) then (1 / ((k : ℝ) + 1)) ^ 2 else 0 := by
            intro m; rw [hμ_succ_strip k m]; split_ifs <;> simp
          simp_rw [hterm]
          exact (tsum_eq_sum (s := Finset.Icc 1 (k + 1))
            (fun m hm ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hm))).trans
            (Finset.sum_congr rfl (fun m hm ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hm h)))
        rw [hfin, Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        push_cast; field_simp [hpos.ne']
      have hJ_ν_ge : (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 1 (k + 1), (ν.real (errataStrip m)) ^ 2 ≤
          J ν := by
        dsimp [J]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (tsum_measureReal_strip_le (σ := ν)).1.sum_le_tsum (Finset.Icc 1 (k + 1))
          (fun _ _ ↦ sq_nonneg _)
      linarith
    exact ⟨hptX (k + 1), hinf_le_zero, hA_eq, hμ_succ_hull k, hmin_hull⟩
  have hglobal_min : ∀ k x, x ∈ X →
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x := by
    intro k x hx
    rcases k with _ | k
    · rw [hμ0_inf (x_star 0) (hptX 1), hμ0_inf x hx]
      have h0 : x_star 0 ∉ errataStrip 0 :=
        fun h ↦ absurd (errataStripPt_mem_strip.mp h) (by norm_num)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      split_ifs <;> linarith
    · rw [hμ_succ_inf k (x_star (k + 1)) (hptX (k + 2)), hμ_succ_inf k x hx]
      have hnot : ¬ ∃ m ∈ Finset.Icc 1 (k + 1), x_star (k + 1) ∈ errataStrip m := by
        rintro ⟨m, hm1, hm2⟩
        have heq := errataStripPt_mem_strip.mp hm2
        have := (Finset.mem_Icc.mp hm1).2
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      split_ifs with hex
      · have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · exact le_rfl
  have hnot_summable : ¬ Summable (fun k : ℕ ↦ |influenceFunction J b (μ k) (x_star k)|) := by
    intro hsum
    have hshift : Summable (fun k : ℕ ↦ |influenceFunction J b (μ (k + 1)) (x_star (k + 1))|) :=
      (summable_nat_add_iff 1).mpr hsum
    have heq : (fun k : ℕ ↦ |influenceFunction J b (μ (k + 1)) (x_star (k + 1))|) =
        fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
      ext k
      rw [hμ_succ_inf k (x_star (k + 1)) (hptX (k + 2))]
      have hnot : ¬ ∃ m ∈ Finset.Icc 1 (k + 1), x_star (k + 1) ∈ errataStrip m := by
        rintro ⟨m, hm1, hm2⟩
        have heq := errataStripPt_mem_strip.mp hm2
        have := (Finset.mem_Icc.mp hm1).2
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [heq, show (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) =
      fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) by ext k; push_cast; rfl] at hshift
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)
  exact ⟨X, b, L, J, A, μ, x_star, zero_lt_one, hR_pos, ⟨errataStripPt 0, hptX 0⟩, hX_comp,
    hX_cvx, hLsm, hcvx, ⟨0, fun _ _ ↦ mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ sq_nonneg _)⟩,
    rfl, hfc, hglobal_min, hnot_summable⟩

/-- Non-summable absolute influences along fully-corrective Frank-Wolfe initialized with
`μ 0 ∈ measureConvexHull (A 0)` (`A 0 = {μ 0}`), obtained by shifting
`not_summable_abs_influence_fcFW` by one iteration. -/
theorem not_summable_abs_influence_fcFW_singleton_init :
    ∃ (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ)
      (A : ℕ → Set (Measure Plane2)) (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2),
      0 < b ∧ 0 < tvDiam X b ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      IsLSmooth X b L J ∧ IsConvexOnMeasures X b J ∧
      (∃ J_lb : ℝ, ∀ ν ∈ fixedMassMeasures X b, J_lb ≤ J ν) ∧
      μ 0 ∈ measureConvexHull (A 0) ∧ IsFcFWSequence X b J A μ x_star ∧
      (∀ k x, x ∈ X → influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x) ∧
      ¬ Summable (fun k : ℕ ↦ |influenceFunction J b (μ k) (x_star k)|) := by
  obtain ⟨X, b, L, J, A, μ, x_star, hb, hR, hXne, hXcmp, hXcvx, hLsm, hcvx, hlb, _, hfc,
    hmin, hnot⟩ := not_summable_abs_influence_fcFW
  refine ⟨X, b, L, J, fun k ↦ A (k + 1), fun k ↦ μ (k + 1), fun k ↦ x_star (k + 1),
    hb, hR, hXne, hXcmp, hXcvx, hLsm, hcvx, hlb, (hfc.2.2 0).2.2.2.1,
    ⟨isFcFWSequence_mem_fixedMassMeasures hb.le hfc 1,
      isFcFWSequence_active_subset hb.le hfc 1, fun k ↦ hfc.2.2 (k + 1)⟩,
    fun k x hx ↦ hmin (k + 1) x hx, ?_⟩
  intro hsum
  exact hnot ((summable_nat_add_iff 1).mp hsum)

end Papers.arxiv_2507_09808
