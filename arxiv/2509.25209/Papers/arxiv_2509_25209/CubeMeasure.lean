module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25209.GeneralMinimax
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Normalized Lebesgue Measure on the Unit Hypercube

This module identifies the normalized Haar probability measure `unitBallMeasure (Fin d → ℝ)` on
`Metric.closedBall (0 : Fin d → ℝ) 1` with the normalized Lebesgue measure on the unit hypercube
`[-1, 1]^d` (`OR_Max_final.tex`, lines 1136 and 1220, `arXiv:2509.25209v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2509_25209.unitBallMeasure_pi_eq_normalized_volume`: identifies
  `unitBallMeasure (Fin d → ℝ)` with `(volume ([-1, 1]^d))⁻¹ • volume.restrict ([-1, 1]^d)`.

## Formalization notes

* None.
-/

public section

open Filter Set Metric MeasureTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2509_25209

section UnitCubeMeasure

/-- On `Fin d → ℝ` equipped with the `ℓ_∞` norm, `unitBallMeasure (Fin d → ℝ)` coincides with the
normalized Lebesgue measure on the unit hypercube `[-1, 1]^d` (`OR_Max_final.tex`, lines 1136 and
1220). -/
theorem unitBallMeasure_pi_eq_normalized_volume (d : ℕ) :
    unitBallMeasure (Fin d → ℝ) =
      (volume (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1))⁻¹ •
        volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1
  let μ := unitBallMeasure (Fin d → ℝ)
  let ν : Measure (Fin d → ℝ) := (volume Q)⁻¹ • volume.restrict Q
  have hvol2 : volume (Set.Icc (-1 : ℝ) 1) = 2 := by rw [Real.volume_Icc]; norm_num
  have hvolQ : volume Q = (2 : ℝ≥0∞) ^ d := by dsimp [Q]; rw [volume_pi_pi]; simp [hvol2]
  have : IsProbabilityMeasure ν := ⟨by simp [ν, hvolQ, ENNReal.inv_mul_cancel]⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
  · have : NeZero d := ⟨hd_pos.ne'⟩
    have hd_eq : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
    have hcball_pi : ∀ (x : Fin d → ℝ) {r : ℝ}, 0 ≤ r →
        Metric.closedBall x r = Set.pi Set.univ fun i ↦ Set.Icc (x i - r) (x i + r) := by
      intro x r hr; ext y
      simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, abs_le,
        Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
      exact forall_congr' fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hball_eq : Metric.closedBall (0 : Fin d → ℝ) 1 = Q := by
      simpa [Q] using hcball_pi 0 zero_le_one
    have hvol_cball : ∀ (x : Fin d → ℝ) {r : ℝ}, 0 ≤ r →
        (volume Q)⁻¹ * volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ d) := by
      intro x r hr
      rw [hvolQ, hcball_pi x hr, volume_pi_pi]
      have hlen : ∀ i : Fin d, volume (Set.Icc (x i - r) (x i + r)) = 2 * ENNReal.ofReal r := by
        intro i
        rw [Real.volume_Icc, show (x i + r) - (x i - r) = 2 * r by ring,
          ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
        ← mul_assoc, ← ENNReal.ofReal_pow hr]
      rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), one_mul]
    have hν_ball : ∀ {x : Fin d → ℝ} {r : ℝ}, 0 ≤ r → Metric.closedBall x r ⊆ Q →
        ν (Metric.closedBall x r) = ENNReal.ofReal (r ^ d) := by
      intro x r hr hsub; dsimp [ν]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall,
        inter_eq_left.mpr hsub, hvol_cball x hr]
    have h_double : ∀ x : Fin d → ℝ,
        ∃ᶠ r in 𝓝[>] 0, ν (Metric.closedBall x (3 * r)) ≤
          (6 : ℝ≥0) ^ d * ν (Metric.closedBall x r) := by
      intro x
      by_cases hx : x ∈ Q
      · refine Eventually.frequently ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
        have hr0 : 0 < r := hr.1
        have hr1 : r < 1 := hr.2
        have hup : ν (Metric.closedBall x (3 * r)) ≤ ENNReal.ofReal ((3 * r) ^ d) := by
          dsimp [ν]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall]
          exact (mul_le_mul_right (measure_mono inter_subset_left) _).trans_eq
            (hvol_cball x (by positivity))
        have hinter : Metric.closedBall x r ∩ Q =
            Set.pi Set.univ fun i ↦ Set.Icc (max (-1) (x i - r)) (min 1 (x i + r)) := by
          rw [hcball_pi x hr0.le]; ext y
          simp only [Q, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
          exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨max_le (h2 i).1 (h1 i).1, le_min (h2 i).2 (h1 i).2⟩,
            fun h ↦ ⟨fun i ↦ ⟨(le_max_right _ _).trans (h i).1, (h i).2.trans (min_le_right _ _)⟩,
              fun i ↦ ⟨(le_max_left _ _).trans (h i).1, (h i).2.trans (min_le_left _ _)⟩⟩⟩
        have hlen : ∀ i : Fin d, r ≤ min 1 (x i + r) - max (-1) (x i - r) := by
          intro i
          have hxi : -1 ≤ x i ∧ x i ≤ 1 := by simpa [Q] using hx i
          rw [le_sub_iff_add_le, add_comm]
          refine le_min ?_ ?_
          · rw [← le_sub_iff_add_le]
            exact max_le (by linarith [hr1]) (by linarith [hxi.2])
          · rw [← le_sub_iff_add_le]
            exact max_le (by linarith [hxi.1]) (by linarith [hr0])
        have hlow : ((2 : ℝ≥0∞) ^ d)⁻¹ * ENNReal.ofReal (r ^ d) ≤ ν (Metric.closedBall x r) := by
          dsimp [ν]
          rw [hvolQ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall,
            hinter, volume_pi_pi]
          gcongr
          rw [ENNReal.ofReal_pow hr0.le,
            show ENNReal.ofReal r ^ d = ∏ _i : Fin d, ENNReal.ofReal r by simp]
          exact Finset.prod_le_prod
            fun i _ ↦ (Real.volume_Icc ▸ ENNReal.ofReal_le_ofReal (hlen i))
        calc ν (Metric.closedBall x (3 * r))
            ≤ ENNReal.ofReal ((3 * r) ^ d) := hup
          _ = (6 : ℝ≥0∞) ^ d * (((2 : ℝ≥0∞) ^ d)⁻¹ * ENNReal.ofReal (r ^ d)) := by
              rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
                show ENNReal.ofReal (3 : ℝ) = 3 by norm_num,
                show (6 : ℝ≥0∞) ^ d = (3 : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ d by rw [← mul_pow]; norm_num,
                ← mul_assoc, mul_assoc ((3 : ℝ≥0∞) ^ d),
                ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top (by norm_num)), mul_one]
          _ ≤ (6 : ℝ≥0) ^ d * ν (Metric.closedBall x r) := by simpa using mul_le_mul_right hlow _
      · obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.isOpen_iff.mp isClosed_closedBall.isOpen_compl x (hball_eq ▸ hx)
        refine Eventually.frequently ?_
        filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 4)] with r hr
        have hsub_compl : Metric.closedBall x (3 * r) ⊆ Qᶜ := fun y hy ↦ hball_eq ▸ hδ_sub (by
          rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith [hr.1, hr.2])
        have hzero : ν (Metric.closedBall x (3 * r)) = 0 := by
          dsimp [ν]
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_closedBall,
            Set.disjoint_iff_inter_eq_empty.mp (Set.subset_compl_iff_disjoint_right.mp hsub_compl),
            measure_empty, mul_zero]
        simp [hzero]
    let v := Vitali.vitaliFamily ν ((6 : ℝ≥0) ^ d) h_double
    let Q₀ : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-1 : ℝ) 1
    have hQ₀_open : IsOpen Q₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hQ₀_sub : Q₀ ⊆ Q := fun x hx i hi ↦ Set.Ioo_subset_Icc_self (hx i hi)
    have hν_le_μ : ∀ s : Set (Fin d → ℝ), MeasurableSet s → s ⊆ Q₀ → ν s ≤ μ s := by
      intro s _ hs_sub
      rw [s.measure_eq_iInf_isOpen μ]
      refine le_iInf fun U ↦ le_iInf fun hsU ↦ le_iInf fun hU_open ↦ ?_
      let V := U ∩ Q₀
      let f : (Fin d → ℝ) → Set (Set (Fin d → ℝ)) := fun x ↦
        { a | ∃ r > 0, Metric.closedBall x (3 * r) ⊆ Q ∧ a = Metric.closedBall x r ∧ a ⊆ V }
      have hf : v.FineSubfamilyOn f s := by
        intro x hx ε hε
        obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.isOpen_iff.mp (hU_open.inter hQ₀_open) x ⟨hsU hx, hs_sub hx⟩
        let r := min (ε / 2) (δ / 4)
        have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
        have h3r_sub : Metric.closedBall x (3 * r) ⊆ Q := fun y hy ↦ hQ₀_sub (hδ_sub (by
          rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
          linarith [min_le_right (ε / 2) (δ / 4)])).2
        have hr_sub_V : Metric.closedBall x r ⊆ V :=
          (Metric.closedBall_subset_ball (by linarith [min_le_right (ε / 2) (δ / 4)])).trans hδ_sub
        have hmem_v : Metric.closedBall x r ∈ v.setsAt x := by
          refine ⟨isClosed_closedBall, (Metric.nonempty_ball.2 hr_pos).mono
            Metric.ball_subset_interior_closedBall, r, Subset.rfl, ?_⟩
          rw [hν_ball (by positivity) h3r_sub,
            hν_ball hr_pos.le (hr_sub_V.trans (Set.inter_subset_right.trans hQ₀_sub)),
            mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            show ENNReal.ofReal (3 : ℝ) = 3 by norm_num]
          push_cast
          gcongr
          norm_num
        exact ⟨Metric.closedBall x r, ⟨hmem_v, r, hr_pos, h3r_sub, rfl, hr_sub_V⟩,
          Metric.closedBall_subset_closedBall (by linarith [min_le_left (ε / 2) (δ / 4)])⟩
      have := hf.index_countable.to_subtype
      have hcov_eq : ∀ p : hf.index, ν (hf.covering p) = μ (hf.covering p) := by
        intro p
        rcases hf.covering_mem p.2 with ⟨r, hr, _, hcov, hrV⟩
        have hr_sub_Q : Metric.closedBall p.1.1 r ⊆ Q :=
          hcov ▸ hrV.trans (Set.inter_subset_right.trans hQ₀_sub)
        rw [hcov, hν_ball hr.le hr_sub_Q]
        exact ((unitBallMeasure_closedBall_of_subset (Fin d → ℝ) hr.le
          (hball_eq.symm ▸ hr_sub_Q)).trans (by rw [hd_eq])).symm
      calc ν s ≤ ∑' p : hf.index, ν (hf.covering p) :=
            hf.measure_le_tsum_of_absolutelyContinuous Measure.AbsolutelyContinuous.rfl
        _ = ∑' p : hf.index, μ (hf.covering p) := tsum_congr hcov_eq
        _ = μ (⋃ p : hf.index, hf.covering p) :=
            (measure_iUnion hf.covering_disjoint_subtype fun p ↦ hf.measurableSet_u p.2).symm
        _ ≤ μ U := measure_mono (iUnion_subset fun p ↦ by
            rcases hf.covering_mem p.2 with ⟨_, _, _, hcov, hrV⟩
            exact hcov ▸ hrV.trans Set.inter_subset_left)
    have hνQ₀ : ν Q₀ = 1 := by
      have hvolQ₀ : volume Q₀ = (2 : ℝ≥0∞) ^ d := by
        have hvol2' : volume (Set.Ioo (-1 : ℝ) 1) = 2 := by rw [Real.volume_Ioo]; norm_num
        dsimp [Q₀]; rw [volume_pi_pi]; simp [hvol2']
      dsimp [ν]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hQ₀_open.measurableSet,
        inter_eq_left.mpr hQ₀_sub, hvolQ₀, hvolQ, ENNReal.inv_mul_cancel (by positivity)
          (ENNReal.pow_ne_top (by norm_num))]
    have hμQ₀ : μ Q₀ = 1 :=
      le_antisymm prob_le_one (hνQ₀ ▸ hν_le_μ Q₀ hQ₀_open.measurableSet Subset.rfl)
    have hνQ₀_compl : ν Q₀ᶜ = 0 := (prob_compl_eq_zero_iff hQ₀_open.measurableSet).mpr hνQ₀
    have hν_le_μ_all : ∀ s : Set (Fin d → ℝ), MeasurableSet s → ν s ≤ μ s := by
      intro s hs
      have h1 : ν s = ν (s ∩ Q₀) := by
        have h := measure_inter_add_sdiff s hQ₀_open.measurableSet (μ := ν)
        have h0 : ν (s \ Q₀) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hνQ₀_compl
        rw [h0, add_zero] at h
        exact h.symm
      exact h1 ▸ (hν_le_μ (s ∩ Q₀)
        (hs.inter hQ₀_open.measurableSet) Set.inter_subset_right).trans
        (measure_mono Set.inter_subset_left)
    ext s hs
    refine le_antisymm ?_ (hν_le_μ_all s hs)
    have hcompl := hν_le_μ_all sᶜ hs.compl
    rw [measure_compl hs (measure_ne_top ν _), measure_compl hs (measure_ne_top μ _),
      measure_univ, measure_univ] at hcompl
    exact (ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).mp hcompl

end UnitCubeMeasure

end Papers.arxiv_2509_25209
