module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.PotentialEnergy
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Potential Continuity, Evans Barriers, and Subharmonic Maximum Principle

Logarithmic potential barriers and regularity theorems for finite Borel measures supported on
`deltaSet = [-1, 1]`: Maria's continuity theorem, existence of Evans barriers for countable
unions of compact zero-capacity sets, local Lebesgue integrability and ball-average subharmonicity
of `extLogPotential` / `logPotential`, connectivity of `ball 0 R \ (ofReal '' F)`, and the
upper-semicontinuous subharmonic maximum principle.

## Main declarations

* `Papers.arxiv_2501_09199.continuous_logPotential_of_continuousOn_support`: Maria's continuity
  theorem for `logPotential μ` from continuity of `extLogPotential μ` on a compact support `K`.
* `Papers.arxiv_2501_09199.exists_evansBarrier_of_compact_seq`: Evans barrier measure for a
  countable sequence of compact zero-capacity sets in `deltaSet`.
* `Papers.arxiv_2501_09199.ae_extLogPotential_lt_top_ball`,
  `Papers.arxiv_2501_09199.integrableOn_logPotential_ball`,
  `Papers.arxiv_2501_09199.setAverage_ball_logPotential_le`: local integrability and
  ball-average subharmonicity for finite measures supported on `deltaSet`.
* `Papers.arxiv_2501_09199.nonempty_ball_sdiff_ofReal`,
  `Papers.arxiv_2501_09199.isPreconnected_ball_sdiff_ofReal`,
  `Papers.arxiv_2501_09199.harmonic_sub_extLogPotential_le_of_frontier_le`: domain
  connectivity and the u.s.c. subharmonic maximum principle.

## Source correspondence

Foundational logarithmic potential barriers supporting Section 2 of `arXiv:2501.09199`
(`main.tex`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Polynomial ProbabilityTheory Set TauCeti
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Maria's Continuity Theorem -/

private lemma integrable_neg_log_norm_sub_of_notMem_compact {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hsupp : μ Kᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' K) :
    (∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ)) ∧ Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ := by
  have hnoatom : ∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ) := by
    filter_upwards [mem_ae_iff.2 hsupp] with t ht heq
    exact hz ⟨t, ht, heq.symm⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) K := fun t ht ↦
    (((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun s : ℝ ↦ ‖z - (s : ℂ)‖) t).log
      (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz ⟨t, ht, h.symm⟩)).ne').neg).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨hnoatom, Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
    -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable C ?_⟩
  filter_upwards [mem_ae_iff.2 hsupp] with t ht using hC t ht

private lemma extLogPotential_eq_coe_logPotential_of_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    (hlt : ∀ x ∈ K, extLogPotential μ (x : ℂ) < ⊤) (z : ℂ) :
    (∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ)) ∧ Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ ∧
      extLogPotential μ z = (logPotential μ z : EReal) := by
  by_cases hz : z ∈ Complex.ofReal '' K
  · rcases hz with ⟨x, hx, rfl⟩
    exact extLogPotential_eq_coe_logPotential_of_lt_top hK hsupp (hlt x hx)
  · obtain ⟨hnoatom, hint⟩ := integrable_neg_log_norm_sub_of_notMem_compact hK hsupp hz
    exact ⟨hnoatom, hint, extLogPotential_eq_coe_logPotential_of_integrable hK hsupp hnoatom hint⟩

private lemma lowerSemicontinuous_logPotential_of_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hsupp : μ Kᶜ = 0)
    (heq : ∀ z : ℂ, extLogPotential μ z = (logPotential μ z : EReal)) :
    LowerSemicontinuous (logPotential μ) := by
  have hlsc := lowerSemicontinuous_extLogPotential hK hsupp
  intro z₀ a ha
  have ha' : (a : EReal) < extLogPotential μ z₀ := by rw [heq z₀]; exact EReal.coe_lt_coe_iff.2 ha
  filter_upwards [hlsc z₀ (a : EReal) ha'] with z hz
  exact EReal.coe_lt_coe_iff.1 (heq z ▸ hz)

/-- **Maria Continuity Theorem**: if a finite Borel measure `μ` supported on a compact subset
`K ⊆ deltaSet` has finite extended logarithmic potential `extLogPotential μ` on `K` whose
restriction to `K` is continuous, then `extLogPotential μ` agrees everywhere with `logPotential μ`
and `logPotential μ` is continuous on all of `ℂ`. -/
theorem continuous_logPotential_of_continuousOn_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ deltaSet) (hsupp : μ Kᶜ = 0)
    (hlt : ∀ x ∈ K, extLogPotential μ (x : ℂ) < ⊤)
    (hcont : ContinuousOn (fun x : ℝ ↦ (extLogPotential μ (x : ℂ)).toReal) K) :
    Continuous (logPotential μ) ∧ ∀ z : ℂ, extLogPotential μ z = (logPotential μ z : EReal) := by
  have heq : ∀ z : ℂ, extLogPotential μ z = (logPotential μ z : EReal) :=
    fun z ↦ (extLogPotential_eq_coe_logPotential_of_support hK hsupp hlt z).2.2
  refine ⟨continuous_iff_continuousAt.2 fun z₀ ↦ ?_, heq⟩
  by_cases hz₀ : z₀ ∈ Complex.ofReal '' K
  · rcases hz₀ with ⟨x₀, hx₀, rfl⟩
    have hK_ne : K.Nonempty := ⟨x₀, hx₀⟩
    have hlsc := lowerSemicontinuous_logPotential_of_eq hK hsupp heq
    have hμx₀ : μ {x₀} = 0 := by
      have hno := (extLogPotential_eq_coe_logPotential_of_lt_top hK hsupp (hlt x₀ hx₀)).1
      simpa [ae_iff, eq_comm] using hno
    have hball_tend : Tendsto (fun n : ℕ ↦ μ (Metric.ball x₀ (((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, Metric.ball x₀ (((n : ℝ) + 1)⁻¹)) = {x₀} := by
        ext y; simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy n ↦ ?_⟩
        · by_contra hne
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
          have hn' := hy n; rw [one_div] at hn; linarith
        · subst hy; simpa [dist_self] using (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
      rw [← hμx₀, ← hinter]
      exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_ball.nullMeasurableSet)
        (fun m n hmn ↦ Metric.ball_subset_ball (by gcongr)) ⟨0, measure_ne_top μ _⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hreal_tend : Tendsto (fun n : ℕ ↦ Real.log 2 * μ.real (Metric.ball x₀ (((n : ℝ) + 1)⁻¹)))
        atTop (𝓝 0) := by
      have hto : Tendsto (fun n : ℕ ↦ μ.real (Metric.ball x₀ (((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) :=
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hball_tend
      simpa using tendsto_const_nhds.mul hto
    obtain ⟨N, hN⟩ := (hreal_tend.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).exists
    let r : ℝ := ((N : ℝ) + 1)⁻¹
    have hr : 0 < r := by positivity
    have hr_mass : Real.log 2 * μ.real (Metric.ball x₀ r) < ε / 4 := hN
    let S₁ : Set ℝ := Metric.ball x₀ r
    let G : ℂ → ℝ := fun w ↦ ∫ t in S₁ᶜ, -Real.log ‖w - (t : ℂ)‖ ∂μ
    have hG_cont : ContinuousAt G (x₀ : ℂ) := by
      let M : ℝ := max |Real.log (3 * r / 4)| |Real.log (‖(x₀ : ℂ)‖ + r / 4 + 1)|
      have : IsFiniteMeasure (μ.restrict S₁ᶜ) := inferInstance
      refine continuousAt_of_dominated (bound := fun _ ↦ M)
        (Eventually.of_forall fun w ↦ (by fun_prop : Measurable fun t : ℝ ↦
          -Real.log ‖w - (t : ℂ)‖).aestronglyMeasurable) ?_ (integrable_const M) ?_
      · filter_upwards [closedBall_mem_nhds (x₀ : ℂ) (by positivity : 0 < r / 4)] with w hw
        filter_upwards [ae_restrict_mem measurableSet_ball.compl,
          ae_restrict_of_ae (mem_ae_iff.2 hsupp)] with t htS htK
        have hwx : ‖w - (x₀ : ℂ)‖ ≤ r / 4 := by rwa [mem_closedBall, dist_eq_norm] at hw
        have htx : r ≤ ‖(x₀ : ℂ) - (t : ℂ)‖ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at htS
          rwa [← Complex.ofReal_sub, Complex.norm_real]
        have hlow : 3 * r / 4 ≤ ‖w - (t : ℂ)‖ := by
          have htri : ‖(x₀ : ℂ) - (t : ℂ)‖ ≤ ‖w - (x₀ : ℂ)‖ + ‖w - (t : ℂ)‖ := by
            simpa [norm_sub_rev, add_comm] using norm_sub_le (w - (t : ℂ)) (w - (x₀ : ℂ))
          linarith
        have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact (mem_deltaSet_iff t).1 (hKsub htK)
        have hhigh : ‖w - (t : ℂ)‖ ≤ ‖(x₀ : ℂ)‖ + r / 4 + 1 := by
          calc ‖w - (t : ℂ)‖ = ‖(w - (x₀ : ℂ)) + (x₀ : ℂ) - (t : ℂ)‖ := by ring_nf
            _ ≤ ‖w - (x₀ : ℂ)‖ + ‖(x₀ : ℂ)‖ + ‖(t : ℂ)‖ :=
                (norm_sub_le _ _).trans (by linarith [norm_add_le (w - (x₀ : ℂ)) (x₀ : ℂ)])
            _ ≤ ‖(x₀ : ℂ)‖ + r / 4 + 1 := by linarith
        have h3r : 0 < 3 * r / 4 := by positivity
        rw [Real.norm_eq_abs, abs_neg, abs_le]
        exact ⟨by linarith [Real.log_le_log h3r hlow, neg_abs_le (Real.log (3 * r / 4)),
            le_max_left |Real.log (3 * r / 4)| |Real.log (‖(x₀ : ℂ)‖ + r / 4 + 1)|],
          by linarith [Real.log_le_log (h3r.trans_le hlow) hhigh,
            le_abs_self (Real.log (‖(x₀ : ℂ)‖ + r / 4 + 1)),
            le_max_right |Real.log (3 * r / 4)| |Real.log (‖(x₀ : ℂ)‖ + r / 4 + 1)|]⟩
      · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with t htS
        have hne : (x₀ : ℂ) - (t : ℂ) ≠ 0 := fun h ↦
          htS (by simpa [S₁, Complex.ofReal_injective (sub_eq_zero.1 h), dist_self] using hr)
        exact ((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun w : ℂ ↦ ‖w - (t : ℂ)‖)
          (x₀ : ℂ)).log (norm_pos_iff.2 hne).ne').neg
    obtain ⟨δ₁, hδ₁, hG_bd⟩ := Metric.continuousAt_iff.1 hG_cont (ε / 4) (by positivity)
    have hcont_lp : ContinuousWithinAt (fun x : ℝ ↦ logPotential μ (x : ℂ)) K x₀ :=
      (hcont x₀ hx₀).congr (fun x _ ↦ by rw [heq (x : ℂ), EReal.toReal_coe])
        (by rw [heq (x₀ : ℂ), EReal.toReal_coe])
    obtain ⟨δ₂, hδ₂, hlp_bd⟩ := Metric.continuousWithinAt_iff.1 hcont_lp (ε / 4) (by positivity)
    obtain ⟨δ₃, hδ₃, hlsc_bd⟩ := Metric.mem_nhds_iff.1
      (hlsc (x₀ : ℂ) (logPotential μ (x₀ : ℂ) - ε) (by linarith))
    refine ⟨min (δ₁ / 2) (min (δ₂ / 2) δ₃), lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) hδ₃),
      fun z hz ↦ ?_⟩
    have hlo : logPotential μ (x₀ : ℂ) - ε < logPotential μ z :=
      hlsc_bd (Metric.ball_subset_ball (min_le_right _ _ |>.trans (min_le_right _ _)) hz)
    obtain ⟨x', hx'K, hx'min⟩ := hK.exists_isMinOn hK_ne
      (by fun_prop : Continuous fun t : ℝ ↦ ‖z - (t : ℂ)‖).continuousOn
    have hx'dist : dist x' x₀ ≤ 2 * dist z (x₀ : ℂ) := by
      have hdist_eq : dist x' x₀ = ‖(x' : ℂ) - (x₀ : ℂ)‖ := by
        rw [Real.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hdist_eq]
      calc ‖(x' : ℂ) - (x₀ : ℂ)‖ ≤ ‖z - (x' : ℂ)‖ + ‖z - (x₀ : ℂ)‖ := by
            simpa [norm_sub_rev, add_comm] using norm_sub_le (z - (x₀ : ℂ)) (z - (x' : ℂ))
        _ ≤ ‖z - (x₀ : ℂ)‖ + ‖z - (x₀ : ℂ)‖ := add_le_add (isMinOn_iff.1 hx'min x₀ hx₀) le_rfl
        _ = 2 * dist z (x₀ : ℂ) := by rw [Complex.dist_eq]; ring
    have hz_x₀ : dist z (x₀ : ℂ) < δ₁ / 2 :=
      lt_of_lt_of_le (Metric.mem_ball.1 hz) (min_le_left _ _)
    have hz_x₀' : dist z (x₀ : ℂ) < δ₂ / 2 :=
      lt_of_lt_of_le (Metric.mem_ball.1 hz) ((min_le_right _ _).trans (min_le_left _ _))
    have hG_z : dist (G z) (G (x₀ : ℂ)) < ε / 4 := hG_bd (lt_trans hz_x₀ (half_lt_self hδ₁))
    have hG_x' : dist (G (x' : ℂ)) (G (x₀ : ℂ)) < ε / 4 := hG_bd (by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
      linarith)
    have hlp_x' : dist (logPotential μ (x' : ℂ)) (logPotential μ (x₀ : ℂ)) < ε / 4 :=
      hlp_bd hx'K (by linarith)
    have hprop_z := extLogPotential_eq_coe_logPotential_of_support hK hsupp hlt z
    have hprop_x' := extLogPotential_eq_coe_logPotential_of_support hK hsupp hlt (x' : ℂ)
    have hsplit_z : logPotential μ z = (∫ t in S₁, -Real.log ‖z - (t : ℂ)‖ ∂μ) + G z := by
      rw [logPotential_def, ← integral_add_compl measurableSet_ball hprop_z.2.1]
    have hsplit_x' : logPotential μ (x' : ℂ) =
        (∫ t in S₁, -Real.log ‖(x' : ℂ) - (t : ℂ)‖ ∂μ) + G (x' : ℂ) := by
      rw [logPotential_def, ← integral_add_compl measurableSet_ball hprop_x'.2.1]
    have hS₁_le : ∫ t in S₁, -Real.log ‖z - (t : ℂ)‖ ∂μ ≤
        Real.log 2 * μ.real S₁ + ∫ t in S₁, -Real.log ‖(x' : ℂ) - (t : ℂ)‖ ∂μ := by
      have hae_le : ∀ᵐ t : ℝ ∂(μ.restrict S₁),
          -Real.log ‖z - (t : ℂ)‖ ≤ Real.log 2 + (-Real.log ‖(x' : ℂ) - (t : ℂ)‖) := by
        filter_upwards [ae_restrict_of_ae (mem_ae_iff.2 hsupp), ae_restrict_of_ae hprop_z.1,
          ae_restrict_of_ae hprop_x'.1] with t htK hzt hx't
        have hle_2 : ‖(x' : ℂ) - (t : ℂ)‖ ≤ 2 * ‖z - (t : ℂ)‖ := by
          have htri : ‖(x' : ℂ) - (t : ℂ)‖ ≤ ‖z - (x' : ℂ)‖ + ‖z - (t : ℂ)‖ := by
            simpa [norm_sub_rev, add_comm] using norm_sub_le (z - (t : ℂ)) (z - (x' : ℂ))
          linarith [isMinOn_iff.1 hx'min t htK]
        have hlog := Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hx't)) hle_2
        rw [Real.log_mul (by norm_num) (norm_pos_iff.2 (sub_ne_zero.2 hzt)).ne'] at hlog
        linarith
      calc ∫ t in S₁, -Real.log ‖z - (t : ℂ)‖ ∂μ
          ≤ ∫ t in S₁, (Real.log 2 + -Real.log ‖(x' : ℂ) - (t : ℂ)‖) ∂μ :=
            integral_mono_ae hprop_z.2.1.integrableOn
              ((integrableOn_const (measure_ne_top μ _)).add hprop_x'.2.1.integrableOn) hae_le
        _ = Real.log 2 * μ.real S₁ + ∫ t in S₁, -Real.log ‖(x' : ℂ) - (t : ℂ)‖ ∂μ := by
            rw [integral_add (integrableOn_const (measure_ne_top μ _)) hprop_x'.2.1.integrableOn,
              setIntegral_const, smul_eq_mul, mul_comm]
    rw [Real.dist_eq, abs_sub_lt_iff] at hG_z hG_x' hlp_x' ⊢
    exact ⟨by linarith, by linarith⟩
  · have hopen : IsOpen (Complex.ofReal '' K)ᶜ :=
      (hK.image Complex.continuous_ofReal).isClosed.isOpen_compl
    exact (continuousOn_logPotential_compl hK hsupp).continuousAt (hopen.mem_nhds hz₀)

/-! ### Part 2: Evans Barrier for Countable Zero-Capacity Sequences -/

private lemma exists_prod_X_sub_C_of_monic_deg :
    ∀ {n : ℕ} {P : ℂ[X]}, P.Monic → P.natDegree = n →
      ∃ ξ : Fin n → ℂ, P = ∏ i : Fin n, (X - C (ξ i))
  | 0, _, hP, hdeg => ⟨Fin.elim0, by simpa using eq_one_of_monic_natDegree_zero hP hdeg⟩
  | n + 1, P, hP, hdeg => by
    have hdeg_pos : 0 < P.degree := by
      rw [degree_eq_natDegree hP.ne_zero, hdeg]; exact Nat.cast_pos.2 (Nat.succ_pos n)
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.2 hw
    have hmon_w : (X - C w : ℂ[X]).Monic := monic_X_sub_C w
    have hQ_mon : Q.Monic := hmon_w.of_mul_monic_left (hPQ ▸ hP)
    have hQ_deg : Q.natDegree = n := by
      have h1 : P.natDegree = (X - C w).natDegree + Q.natDegree := by
        rw [hPQ, hmon_w.natDegree_mul hQ_mon]
      rw [hdeg, natDegree_X_sub_C] at h1; omega
    obtain ⟨ξ, rfl⟩ := exists_prod_X_sub_C_of_monic_deg hQ_mon hQ_deg
    exact ⟨Fin.snoc ξ w, by rw [Fin.prod_univ_castSucc]; simp [hPQ, mul_comm]⟩

private lemma tsum_two_inv_pow_add_two_eq_one :
    ∑' p : ℕ × ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (p.1 + p.2 + 2) = 1 := by
  have hsub : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hrow (k : ℕ) :
      ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + j + 2) = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    have hpow (j : ℕ) :
        ((2 : ℝ≥0∞)⁻¹) ^ (k + j + 2) = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ * (2⁻¹) ^ j) := by
      rw [show k + j + 2 = (k + 1) + (j + 1) by omega, pow_add, pow_succ' _ j]
    have hmul : ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ * (2⁻¹) ^ j) =
        ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ * ∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ j) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp_rw [hpow]
    rw [hmul, ENNReal.tsum_geometric, hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      mul_one]
  rw [tsum_prod' (f := fun p : ℕ × ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (p.1 + p.2 + 2))]
  simp_rw [hrow, pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private noncomputable def evansDeg {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (m : ℕ) : ℕ :=
  let target : ℝ := 2⁻¹ * Real.exp (-((2 ^ m : ℕ) : ℝ))
  let htend : Tendsto (fun n : ℕ ↦
      (Complex.chebyshevNumber (n + 1) (Complex.ofReal '' K)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 0) :=
    hcap ▸ Complex.tendsto_chebyshevNumber_rpow_inv
      (hKc.image Complex.continuous_ofReal).isBounded
  Classical.choose ((htend.eventually (Iio_mem_nhds (by positivity : 0 < target))).exists) + 1

private lemma evansDeg_pos {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (m : ℕ) :
    0 < evansDeg hKc hcap m := by
  dsimp only [evansDeg]; exact Nat.succ_pos _

private lemma evansDeg_spec {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (m : ℕ) :
    (Complex.chebyshevNumber (evansDeg hKc hcap m) (Complex.ofReal '' K)) ^
        (((evansDeg hKc hcap m : ℕ) : ℝ)⁻¹) <
      2⁻¹ * Real.exp (-((2 ^ m : ℕ) : ℝ)) := by
  let target : ℝ := 2⁻¹ * Real.exp (-((2 ^ m : ℕ) : ℝ))
  have htend : Tendsto (fun n : ℕ ↦
      (Complex.chebyshevNumber (n + 1) (Complex.ofReal '' K)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 0) :=
    hcap ▸ Complex.tendsto_chebyshevNumber_rpow_inv
      (hKc.image Complex.continuous_ofReal).isBounded
  exact Classical.choose_spec
    ((htend.eventually (Iio_mem_nhds (by positivity : 0 < target))).exists)

private noncomputable def evansPoly {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ) : ℂ[X] :=
  Classical.choose (Complex.exists_monic_chebyshevPolynomial
    (hKc.image Complex.continuous_ofReal) (hne.image _) (evansDeg hKc hcap m))

private lemma evansPoly_spec {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ) :
    (evansPoly hKc hcap hne m).Monic ∧
      (evansPoly hKc hcap hne m).natDegree = evansDeg hKc hcap m ∧
      ∀ z ∈ Complex.ofReal '' K, ‖(evansPoly hKc hcap hne m).eval z‖ ≤
        Complex.chebyshevNumber (evansDeg hKc hcap m) (Complex.ofReal '' K) :=
  Classical.choose_spec (Complex.exists_monic_chebyshevPolynomial
    (hKc.image Complex.continuous_ofReal) (hne.image _) (evansDeg hKc hcap m))

private noncomputable def evansRoots {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ) :
    Fin (evansDeg hKc hcap m) → ℂ :=
  Classical.choose (exists_prod_X_sub_C_of_monic_deg
    (evansPoly_spec hKc hcap hne m).1 (evansPoly_spec hKc hcap hne m).2.1)

private lemma evansRoots_spec {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ) :
    evansPoly hKc hcap hne m =
      ∏ i : Fin (evansDeg hKc hcap m), (X - C (evansRoots hKc hcap hne m i)) :=
  Classical.choose_spec (exists_prod_X_sub_C_of_monic_deg
    (evansPoly_spec hKc hcap hne m).1 (evansPoly_spec hKc hcap hne m).2.1)

private noncomputable def evansPts {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ)
    (i : Fin (evansDeg hKc hcap m)) : ℝ :=
  Classical.choose (hKc.exists_isMinOn hne
    (by fun_prop : Continuous fun y : ℝ ↦ ‖(y : ℂ) - evansRoots hKc hcap hne m i‖).continuousOn)

private lemma evansPts_spec {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ)
    (i : Fin (evansDeg hKc hcap m)) :
    evansPts hKc hcap hne m i ∈ K ∧
      IsMinOn (fun y : ℝ ↦ ‖(y : ℂ) - evansRoots hKc hcap hne m i‖) K
        (evansPts hKc hcap hne m i) :=
  Classical.choose_spec (hKc.exists_isMinOn hne
    (by fun_prop : Continuous fun y : ℝ ↦ ‖(y : ℂ) - evansRoots hKc hcap hne m i‖).continuousOn)

private noncomputable def evansAtomMeasure {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ) :
    Measure ℝ :=
  ((evansDeg hKc hcap m : ℝ≥0∞)⁻¹) •
    Measure.sum fun i : Fin (evansDeg hKc hcap m) ↦ Measure.dirac (evansPts hKc hcap hne m i)

private lemma evansAtomMeasure_univ_le_one {K : Set ℝ} (hKc : IsCompact K)
    (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0) (hne : K.Nonempty) (m : ℕ) :
    evansAtomMeasure hKc hcap hne m Set.univ ≤ 1 := by
  dsimp only [evansAtomMeasure]
  rw [smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact (ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (evansDeg_pos hKc hcap m).ne')
    (ENNReal.natCast_ne_top _)).le

private lemma evansAtomMeasure_compl_deltaSet {K : Set ℝ} (hKc : IsCompact K)
    (hKsub : K ⊆ deltaSet) (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0)
    (hne : K.Nonempty) (m : ℕ) :
    evansAtomMeasure hKc hcap hne m deltaSetᶜ = 0 := by
  dsimp only [evansAtomMeasure]
  rw [smul_apply, smul_eq_mul, Measure.sum_apply _ isClosed_deltaSet.measurableSet.compl,
    tsum_fintype, Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
  rw [Measure.dirac_apply' _ isClosed_deltaSet.measurableSet.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 (hKsub (evansPts_spec hKc hcap hne m i).1))]

private lemma two_pow_le_lintegral_evansAtomMeasure {K : Set ℝ} (hKc : IsCompact K)
    (hKsub : K ⊆ deltaSet) (hcap : Complex.logCapacity (Complex.ofReal '' K) = 0)
    (hne : K.Nonempty) (m : ℕ) {x : ℝ} (hx : x ∈ K) :
    ((2 ^ m : ℕ) : ℝ≥0∞) ≤ ∫⁻ y, shiftedLogKernel x y ∂(evansAtomMeasure hKc hcap hne m) := by
  dsimp only [evansAtomMeasure]
  let deg := evansDeg hKc hcap m
  let P := evansPoly hKc hcap hne m
  let ξ := evansRoots hKc hcap hne m
  let w := evansPts hKc hcap hne m
  let target : ℝ := 2⁻¹ * Real.exp (-((2 ^ m : ℕ) : ℝ))
  have hdeg_pos : 0 < deg := evansDeg_pos hKc hcap m
  have hdeg₀ : (Complex.chebyshevNumber deg (Complex.ofReal '' K)) ^ ((deg : ℝ)⁻¹) < target :=
    evansDeg_spec hKc hcap m
  have hP := evansPoly_spec hKc hcap hne m
  have hξ := evansRoots_spec hKc hcap hne m
  have hw_spec := evansPts_spec hKc hcap hne m
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_dirac' _ (measurable_shiftedLogKernel_apply x)]
  by_cases hhit : ∃ i : Fin deg, x = w i
  · obtain ⟨i₀, rfl⟩ := hhit
    have hsum_top : (∑ i : Fin deg, shiftedLogKernel (w i₀) (w i)) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = shiftedLogKernel (w i₀) (w i₀) := (shiftedLogKernel_self _).symm
        _ ≤ ∑ i : Fin deg, shiftedLogKernel (w i₀) (w i) :=
            Finset.single_le_sum (f := fun i ↦ shiftedLogKernel (w i₀) (w i))
              (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
    rw [hsum_top, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))]
    exact le_top
  · push Not at hhit
    have hne_ξ (i : Fin deg) : (x : ℂ) ≠ ξ i := fun heq ↦ by
      have h0 : ‖(w i : ℂ) - ξ i‖ ≤ ‖(x : ℂ) - ξ i‖ := isMinOn_iff.1 (hw_spec i).2 x hx
      rw [heq, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h0
      exact hhit i (Complex.ofReal_injective (heq.trans h0.symm))
    have hprod_pos : 0 < ∏ i : Fin deg, ‖(x : ℂ) - ξ i‖ :=
      Finset.prod_pos fun i _ ↦ norm_pos_iff.2 (sub_ne_zero.2 (hne_ξ i))
    have hprod_eq : ‖P.eval (x : ℂ)‖ = ∏ i : Fin deg, ‖(x : ℂ) - ξ i‖ := by
      dsimp only [P, ξ]; rw [hξ, eval_prod, norm_prod]; simp; rfl
    have hpow_lt : (∏ i : Fin deg, ‖(x : ℂ) - ξ i‖) ^ ((deg : ℝ)⁻¹) < target := by
      calc (∏ i : Fin deg, ‖(x : ℂ) - ξ i‖) ^ ((deg : ℝ)⁻¹)
          = ‖P.eval (x : ℂ)‖ ^ ((deg : ℝ)⁻¹) := by rw [hprod_eq]
        _ ≤ (Complex.chebyshevNumber deg (Complex.ofReal '' K)) ^ ((deg : ℝ)⁻¹) := by
            have := hP.2.2 (x : ℂ) ⟨x, hx, rfl⟩; gcongr
        _ < target := hdeg₀
    have hlog_gt : ((2 ^ m : ℕ) : ℝ) <
        (deg : ℝ)⁻¹ * ∑ i : Fin deg, (-Real.log ‖(x : ℂ) - ξ i‖) := by
      have hlt_exp : (∏ i : Fin deg, ‖(x : ℂ) - ξ i‖) ^ ((deg : ℝ)⁻¹) <
          Real.exp (-((2 ^ m : ℕ) : ℝ)) :=
        hpow_lt.trans_le (by dsimp only [target]; linarith [Real.exp_pos (-((2 ^ m : ℕ) : ℝ))])
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hprod_pos _) hlt_exp
      rw [Real.log_rpow hprod_pos, Real.log_exp,
        Real.log_prod (fun i _ ↦ (norm_pos_iff.2 (sub_ne_zero.2 (hne_ξ i))).ne')] at hlog
      rw [Finset.sum_neg_distrib, mul_neg]
      linarith
    have hterm (i : Fin deg) : -Real.log ‖(x : ℂ) - ξ i‖ ≤ Real.log 2 - Real.log |x - w i| := by
      have hpos_w : 0 < |x - w i| := abs_pos.2 (sub_ne_zero.2 (hhit i))
      have hnorm : |x - w i| = ‖(x : ℂ) - (w i : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(x : ℂ) - (w i : ℂ)‖ ≤ 2 * ‖(x : ℂ) - ξ i‖ := by
        have htri : ‖(x : ℂ) - (w i : ℂ)‖ ≤ ‖(x : ℂ) - ξ i‖ + ‖(w i : ℂ) - ξ i‖ := by
          simpa [sub_sub_sub_cancel_right] using norm_sub_le ((x : ℂ) - ξ i) ((w i : ℂ) - ξ i)
        linarith [isMinOn_iff.1 (hw_spec i).2 x hx]
      have hdiv := Real.log_le_log (half_pos hpos_w)
        (by linarith : |x - w i| / 2 ≤ ‖(x : ℂ) - ξ i‖)
      rw [Real.log_div hpos_w.ne' (by norm_num)] at hdiv
      linarith
    have hnn (i : Fin deg) (_ : i ∈ Finset.univ) : 0 ≤ Real.log 2 - Real.log |x - w i| := by
      have hx_d := (mem_deltaSet_iff x).1 (hKsub hx)
      have hw_d := (mem_deltaSet_iff (w i)).1 (hKsub (hw_spec i).1)
      exact sub_nonneg.2 (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 (hhit i)))
        (abs_le.2 ⟨by linarith, by linarith⟩))
    have hreal_le : ((2 ^ m : ℕ) : ℝ) ≤
        (deg : ℝ)⁻¹ * ∑ i : Fin deg, (Real.log 2 - Real.log |x - w i|) :=
      hlog_gt.le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
        (by positivity))
    have hdeg_r : (0 : ℝ) < deg := Nat.cast_pos.2 hdeg_pos
    calc ((2 ^ m : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((2 ^ m : ℕ) : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((deg : ℝ)⁻¹ * ∑ i : Fin deg, (Real.log 2 - Real.log |x - w i|)) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = (deg : ℝ≥0∞)⁻¹ * ∑ i : Fin deg, shiftedLogKernel x (w i) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hdeg_r,
            ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg hnn]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (shiftedLogKernel_of_ne (hhit i)).symm

/-- **Evans Barrier Theorem**: for any sequence of compact zero-capacity sets `K k ⊆ deltaSet`,
there exists a finite Borel measure `η` supported on `deltaSet` with `η Set.univ ≤ 1` such that
`extLogPotential η (x : ℂ) = ⊤` on every `K k` and `-log (‖z‖ + 1) ≤ extLogPotential η z`
everywhere on `ℂ`. -/
theorem exists_evansBarrier_of_compact_seq {K : ℕ → Set ℝ} (hKc : ∀ k, IsCompact (K k))
    (hKsub : ∀ k, K k ⊆ deltaSet) (hcap : ∀ k, Complex.logCapacity (Complex.ofReal '' K k) = 0) :
    ∃ η : Measure ℝ, IsFiniteMeasure η ∧ η deltaSetᶜ = 0 ∧ η Set.univ ≤ 1 ∧
      (∀ k : ℕ, ∀ x ∈ K k, extLogPotential η (x : ℂ) = ⊤) ∧
      (∀ z : ℂ, -((Real.log (‖z‖ + 1) : ℝ) : EReal) ≤ extLogPotential η z) := by
  classical
  let w : ℕ × ℕ → ℝ≥0∞ := fun p ↦ ((2 : ℝ≥0∞)⁻¹) ^ (p.1 + p.2 + 2)
  let atom : ℕ → ℕ → Measure ℝ := fun k m ↦
    if hne : (K k).Nonempty then evansAtomMeasure (hKc k) (hcap k) hne m else 0
  let ν : ℕ × ℕ → Measure ℝ := fun p ↦ w p • atom p.1 (p.1 + p.2 + 2)
  let η : Measure ℝ := Measure.sum ν
  have hatom_univ (k m : ℕ) : atom k m Set.univ ≤ 1 := by
    dsimp only [atom]; split_ifs with hne
    · exact evansAtomMeasure_univ_le_one (hKc k) (hcap k) hne m
    · simp
  have hatom_compl (k m : ℕ) : atom k m deltaSetᶜ = 0 := by
    dsimp only [atom]; split_ifs with hne
    · exact evansAtomMeasure_compl_deltaSet (hKc k) (hKsub k) (hcap k) hne m
    · simp
  have hη_univ : η Set.univ ≤ 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    calc ∑' p : ℕ × ℕ, w p * atom p.1 (p.1 + p.2 + 2) Set.univ
        ≤ ∑' p : ℕ × ℕ, w p := tsum_le_tsum fun p ↦ mul_le_of_le_one_right zero_le
          (hatom_univ p.1 (p.1 + p.2 + 2))
      _ = 1 := tsum_two_inv_pow_add_two_eq_one
  have : IsFiniteMeasure η := ⟨lt_of_le_of_lt hη_univ (by norm_num)⟩
  have hη_supp : η deltaSetᶜ = 0 := by
    rw [Measure.sum_apply _ isClosed_deltaSet.measurableSet.compl]
    simp [ν, hatom_compl]
  refine ⟨η, inferInstance, hη_supp, hη_univ, fun k x hx ↦ ?_, fun z ↦ ?_⟩
  · by_contra hnt
    have hlt : extLogPotential η (x : ℂ) < ⊤ := lt_top_iff_ne_top.2 hnt
    rw [extLogPotential_lt_top_iff_lintegral_shiftedLogKernel hη_supp (hKsub k hx),
      lintegral_sum_measure] at hlt
    have hrow : (∑' j : ℕ, ∫⁻ y, shiftedLogKernel x y ∂(ν (k, j))) ≤
        ∑' p : ℕ × ℕ, ∫⁻ y, shiftedLogKernel x y ∂(ν p) :=
      tsum_comp_le_tsum_of_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
        (fun p : ℕ × ℕ ↦ ∫⁻ y, shiftedLogKernel x y ∂(ν p))
    have hge (j : ℕ) : (1 : ℝ≥0∞) ≤ ∫⁻ y, shiftedLogKernel x y ∂(ν (k, j)) := by
      have hatom_eq : atom k (k + j + 2) =
          evansAtomMeasure (hKc k) (hcap k) ⟨x, hx⟩ (k + j + 2) := by
        dsimp only [atom]; split_ifs with hne
        · rfl
        · exact absurd ⟨x, hx⟩ hne
      dsimp only [ν, w]
      rw [lintegral_smul_measure, smul_eq_mul, hatom_eq]
      have hker := two_pow_le_lintegral_evansAtomMeasure (hKc k) (hKsub k) (hcap k)
        ⟨x, hx⟩ (k + j + 2) hx
      have hmul : (1 : ℝ≥0∞) =
          ((2 : ℝ≥0∞)⁻¹) ^ (k + j + 2) * ((2 ^ (k + j + 2) : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.inv_pow,
          ENNReal.inv_mul_cancel (pow_ne_zero _ (by norm_num)) (ENNReal.pow_ne_top (by norm_num))]
      exact hmul.le.trans (by gcongr)
    have htop : (⊤ : ℝ≥0∞) ≤ ∑' p : ℕ × ℕ, ∫⁻ y, shiftedLogKernel x y ∂(ν p) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
        ((tsum_le_tsum hge).trans hrow)
    exact hlt.ne (top_unique htop)
  · have hpos_log : 0 ≤ Real.log (‖z‖ + 1) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hneg_bd :
        ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂(η.map Complex.ofReal) ≤
          ENNReal.ofReal (Real.log (‖z‖ + 1)) := by
      rw [lintegral_map (by fun_prop) Complex.measurable_ofReal]
      calc ∫⁻ t : ℝ, ENNReal.ofReal (log⁺ ‖z - (t : ℂ)‖) ∂η
          ≤ ∫⁻ _t : ℝ, ENNReal.ofReal (Real.log (‖z‖ + 1)) ∂η := by
            refine lintegral_mono_ae ?_
            filter_upwards [mem_ae_iff.2 hη_supp] with t ht
            rw [mem_deltaSet_iff] at ht
            have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
            have hnorm : ‖z - (t : ℂ)‖ ≤ ‖z‖ + 1 := (norm_sub_le z (t : ℂ)).trans (by linarith)
            exact ENNReal.ofReal_le_ofReal
              ((Real.posLog_le_posLog (by linarith [norm_nonneg (z - (t : ℂ))]) hnorm).trans_eq
                (Real.posLog_eq_log
                  (by rw [abs_of_nonneg (by positivity)]; linarith [norm_nonneg z])))
        _ = ENNReal.ofReal (Real.log (‖z‖ + 1)) * η Set.univ := lintegral_const _
        _ ≤ ENNReal.ofReal (Real.log (‖z‖ + 1)) * 1 :=
            mul_le_mul_right hη_univ (ENNReal.ofReal (Real.log (‖z‖ + 1)))
        _ = ENNReal.ofReal (Real.log (‖z‖ + 1)) := mul_one _
    have hcoe_le :
        ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂(η.map Complex.ofReal) : ℝ≥0∞) : EReal) ≤
          ((Real.log (‖z‖ + 1) : ℝ) : EReal) :=
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg_bd).trans_eq
        (by rw [EReal.coe_ennreal_ofReal, max_eq_left hpos_log])
    rw [extLogPotential_def, extLogPotentialℂ_def]
    calc -((Real.log (‖z‖ + 1) : ℝ) : EReal)
        = (0 : EReal) - ((Real.log (‖z‖ + 1) : ℝ) : EReal) := by simp
      _ ≤ ((∫⁻ w, extLogPosKernel z w ∂(η.map Complex.ofReal) : ℝ≥0∞) : EReal) -
            ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂(η.map Complex.ofReal) : ℝ≥0∞) : EReal) :=
          EReal.sub_le_sub (EReal.coe_ennreal_nonneg _) hcoe_le

/-! ### Part 3: Local Integrability and Ball-Average Subharmonicity -/

private lemma integrableOn_ball_abs_log_norm_sub (z₀ a : ℂ) (r : ℝ) :
    IntegrableOn (fun z : ℂ ↦ |Real.log ‖z - a‖|) (Metric.ball z₀ r) volume := by
  let R : ℝ := ‖z₀ - a‖ + max r 0
  have hsub : Metric.ball z₀ r ⊆ Metric.ball a R := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    calc ‖z - a‖ = ‖(z - z₀) + (z₀ - a)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀ - a‖ := norm_add_le _ _
      _ < r + ‖z₀ - a‖ := by linarith
      _ ≤ R := by dsimp only [R]; linarith [le_max_left r 0]
  refine IntegrableOn.mono_set ?_ hsub
  refine (TauCeti.integrableOn_fun_norm_sub_addHaar (E := ℂ) (μ := volume)
    (f := fun y : ℝ ↦ |Real.log y|) (c := a) (r := R)).2 ?_
  rw [Complex.finrank_real_complex]
  have hcont : Continuous (fun y : ℝ ↦ |y * Real.log y|) := Real.continuous_mul_log.abs
  have hcongr : Set.EqOn (fun y : ℝ ↦ y ^ (2 - 1) • |Real.log y|)
      (fun y : ℝ ↦ |y * Real.log y|) (Ioo 0 R) := fun y hy ↦ by
    dsimp only; rw [pow_one, smul_eq_mul, abs_mul, abs_of_pos hy.1]
  exact ((hcont.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self).congr_fun
    hcongr.symm measurableSet_Ioo

private lemma integrable_prod_neg_log_norm_sub {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) (z₀ : ℂ) (r : ℝ) :
    Integrable (fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (Metric.ball z₀ r)).prod μ) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (Metric.ball z₀ r)).prod μ) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  let R₀ : ℝ := ‖z₀‖ + 1 + max r 0
  let C : ℝ := ∫ u in Metric.ball (0 : ℂ) R₀, |Real.log ‖u‖| ∂volume
  refine ⟨Eventually.of_forall fun t ↦ (integrableOn_ball_abs_log_norm_sub z₀ (t : ℂ) r).mono'
    (by fun_prop : Measurable fun z : ℂ ↦ -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs]), ?_⟩
  refine Integrable.of_bound hmeas.norm.prod_swap.integral_prod_right' C ?_
  filter_upwards [mem_ae_iff.2 hμ] with t ht
  rw [mem_deltaSet_iff] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hsub : Metric.ball z₀ r ⊆ Metric.ball (t : ℂ) R₀ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
    calc ‖z - (t : ℂ)‖ = ‖(z - z₀) + z₀ - (t : ℂ)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖(t : ℂ)‖ :=
          (norm_sub_le _ _).trans (by linarith [norm_add_le (z - z₀) z₀])
      _ < R₀ := by dsimp only [R₀]; linarith [le_max_left r 0]
  have hmp : MeasurePreserving (Homeomorph.addRight (-(t : ℂ))) volume volume := by
    simpa only [Homeomorph.coe_addRight, ← sub_eq_add_neg] using
      measurePreserving_sub_right volume (t : ℂ)
  have heq_int : ∫ z in Metric.ball (t : ℂ) R₀, |Real.log ‖z - (t : ℂ)‖| ∂volume = C := by
    have heq : (fun z : ℂ ↦ |Real.log ‖z - (t : ℂ)‖|) =
        (fun u : ℂ ↦ |Real.log ‖u‖|) ∘ Homeomorph.addRight (-(t : ℂ)) := by
      ext z; simp [sub_eq_add_neg]
    have hpre : Homeomorph.addRight (-(t : ℂ)) ⁻¹' Metric.ball (0 : ℂ) R₀ =
        Metric.ball (t : ℂ) R₀ := by
      ext z; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
    rw [heq, ← hpre]
    exact hmp.setIntegral_preimage_emb (Homeomorph.addRight (-(t : ℂ))).measurableEmbedding
      (fun u : ℂ ↦ |Real.log ‖u‖|) (Metric.ball (0 : ℂ) R₀)
  calc ∫ z in Metric.ball z₀ r, ‖-Real.log ‖z - (t : ℂ)‖‖ ∂volume
      = ∫ z in Metric.ball z₀ r, |Real.log ‖z - (t : ℂ)‖| ∂volume := by simp [Real.norm_eq_abs]
    _ ≤ ∫ z in Metric.ball (t : ℂ) R₀, |Real.log ‖z - (t : ℂ)‖| ∂volume :=
        setIntegral_mono_set (integrableOn_ball_abs_log_norm_sub (t : ℂ) (t : ℂ) R₀)
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hz ↦ hsub hz)
    _ = C := heq_int

private lemma ae_ball_im_ne_zero (z₀ : ℂ) (r : ℝ) :
    ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball z₀ r)), z.im ≠ 0 := by
  refine ae_restrict_of_ae ?_
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) =
      {z : ℂ | z.im = 0} := by ext z; simp
  have hnull : volume {z : ℂ | z.im = 0} = 0 := by
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rwa [ae_iff, show {z : ℂ | ¬ z.im ≠ 0} = {z : ℂ | z.im = 0} by ext; simp]

private lemma log_norm_sub_le_setAverage_ball {z₀ a : ℂ} (hza : z₀ ≠ a) {r : ℝ} (hr : 0 < r) :
    Real.log ‖z₀ - a‖ ≤ ⨍ z in Metric.ball z₀ r, Real.log ‖z - a‖ ∂volume := by
  have hpos_vol : 0 < volume.real (Metric.ball z₀ r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hr).ne' measure_ball_lt_top.ne
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  let hε : ℕ → ℂ → ℝ := fun m w ↦
    Real.log (1 + ‖((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)‖ ^ 2)
  let φ : ℕ → ℂ → ℝ := fun m w ↦ (2 : ℝ)⁻¹ * (Real.log (ε m) + hε m w)
  have hφ_eq (m : ℕ) (w : ℂ) : φ m w = (2 : ℝ)⁻¹ * Real.log (‖w - a‖ ^ 2 + ε m) := by
    have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
    have hsqrt_pos : 0 < Real.sqrt (ε m) := Real.sqrt_pos.2 hε_pos
    have hnsq : ‖((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)‖ ^ 2 = (ε m)⁻¹ * ‖w - a‖ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos,
        mul_pow, inv_pow, Real.sq_sqrt hε_pos.le]
    have hprod : ε m * (1 + ‖((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)‖ ^ 2) =
        ‖w - a‖ ^ 2 + ε m := by
      rw [hnsq]; field_simp [hε_pos.ne']; ring
    dsimp only [φ, hε]
    rw [← hprod, Real.log_mul hε_pos.ne' (by positivity)]
  have hsub_m (m : ℕ) : φ m z₀ ≤ ⨍ z in Metric.ball z₀ r, φ m z ∂volume := by
    have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
    let g : ℂ → ℂ := fun w ↦ ((Real.sqrt (ε m) : ℝ)⁻¹ : ℂ) * (w - a)
    have hg_an (w : ℂ) : AnalyticAt ℂ g w :=
      analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
    have hh_cd : ContDiffOn ℝ 2 (hε m) (Metric.ball z₀ r) := fun w _ ↦ by
      have hgn : ContDiffAt ℝ 2 (fun u : ℂ ↦ ‖g u‖ ^ 2) w :=
        ((hg_an w).contDiffAt.restrict_scalars ℝ).norm_sq ℝ
      have hq : ContDiffAt ℝ 2 (fun u : ℂ ↦ 1 + ‖g u‖ ^ 2) w := contDiffAt_const.add hgn
      exact (hq.log (by positivity)).contDiffWithinAt
    have hh_cont : ContinuousOn (hε m) (Metric.closedBall z₀ r) :=
      (Continuous.log (by fun_prop) fun _ ↦ by positivity).continuousOn
    have hh_lap (w : ℂ) (_ : w ∈ Metric.ball z₀ r) : 0 ≤ Laplacian.laplacian (hε m) w := by
      rw [TauCeti.laplacian_log_one_add_norm_sq_of_analyticAt (hg_an w)]; positivity
    have havg :=
      TauCeti.le_setAverage_ball_of_laplacian_nonneg (μ := volume) hh_cd hh_cont hh_lap hr
    have hint_h : IntegrableOn (hε m) (Metric.ball z₀ r) volume :=
      (hh_cont.integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
    have hconst_int : IntegrableOn (fun _ : ℂ ↦ Real.log (ε m)) (Metric.ball z₀ r) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hadd_avg : ⨍ z in Metric.ball z₀ r, φ m z ∂volume =
        (2 : ℝ)⁻¹ * (Real.log (ε m) + ⨍ z in Metric.ball z₀ r, hε m z ∂volume) := by
      rw [show (fun z ↦ φ m z) = fun z ↦ (2 : ℝ)⁻¹ * (Real.log (ε m) + hε m z) from rfl,
        setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul,
        integral_add hconst_int hint_h, setIntegral_const, smul_eq_mul]
      field_simp [hpos_vol.ne']
    dsimp only [φ]; rw [hadd_avg]; linarith
  have hz₀_tend : Tendsto (fun m : ℕ ↦ φ m z₀) atTop (𝓝 (Real.log ‖z₀ - a‖)) := by
    have hpos : 0 < ‖z₀ - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hza))
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, ← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hhalf := ((Real.continuousAt_log hpos.ne').tendsto.comp
      (by simpa using tendsto_const_nhds.add hε_tend)).const_mul (2 : ℝ)⁻¹
    rw [Real.log_pow, show (2 : ℝ)⁻¹ * ((2 : ℕ) * Real.log ‖z₀ - a‖) =
      Real.log ‖z₀ - a‖ by push_cast; ring] at hhalf
    exact hhalf.congr fun m ↦ (hφ_eq m z₀).symm
  let R₀ : ℝ := ‖z₀ - a‖ + r + 1
  let B : ℂ → ℝ := fun z ↦ |Real.log ‖z - a‖| + (2 : ℝ)⁻¹ * |Real.log (R₀ ^ 2 + 1)|
  have hB_int : Integrable B (volume.restrict (Metric.ball z₀ r)) :=
    (integrableOn_ball_abs_log_norm_sub z₀ a r).add (integrableOn_const measure_ball_lt_top.ne)
  have havg_tend : Tendsto (fun m : ℕ ↦ ⨍ z in Metric.ball z₀ r, φ m z ∂volume) atTop
      (𝓝 (⨍ z in Metric.ball z₀ r, Real.log ‖z - a‖ ∂volume)) := by
    simp_rw [setAverage_eq, smul_eq_mul]
    refine Tendsto.const_mul (volume.real (Metric.ball z₀ r))⁻¹
      (tendsto_integral_of_dominated_convergence B ?_ hB_int ?_ ?_)
    · refine fun m ↦ Continuous.aestronglyMeasurable ?_
      rw [show φ m = fun z ↦ (2 : ℝ)⁻¹ * Real.log (‖z - a‖ ^ 2 + ε m) from funext (hφ_eq m)]
      exact continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (by dsimp only [ε]; positivity)).ne')
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (Measure.ae_ne volume a)] with z hz hza'
      rw [hφ_eq m z, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      have hε_pos : 0 < ε m := by dsimp only [ε]; positivity
      have hε_le : ε m ≤ 1 := by dsimp only [ε]; exact inv_le_one_of_one_le₀ (by linarith)
      have hzn : ‖z - a‖ ≤ R₀ := by
        rw [mem_ball, dist_eq_norm] at hz
        calc ‖z - a‖ = ‖(z - z₀) + (z₀ - a)‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀ - a‖ := norm_add_le _ _
          _ ≤ R₀ := by dsimp only [R₀]; linarith
      have hz_pos : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hza')
      have hlo : 2 * Real.log ‖z - a‖ ≤ Real.log (‖z - a‖ ^ 2 + ε m) := by
        rw [show (2 : ℝ) * Real.log ‖z - a‖ = Real.log (‖z - a‖ ^ 2) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (sq_pos_of_pos hz_pos) (by linarith)
      have hhi : Real.log (‖z - a‖ ^ 2 + ε m) ≤ Real.log (R₀ ^ 2 + 1) :=
        Real.log_le_log (by positivity) (by nlinarith [norm_nonneg (z - a), hzn, hε_le])
      have habs_log : |Real.log (‖z - a‖ ^ 2 + ε m)| ≤
          2 * |Real.log ‖z - a‖| + |Real.log (R₀ ^ 2 + 1)| :=
        abs_le.2 ⟨by linarith [neg_abs_le (Real.log ‖z - a‖), abs_nonneg (Real.log (R₀ ^ 2 + 1))],
          by linarith [le_abs_self (Real.log (R₀ ^ 2 + 1)), abs_nonneg (Real.log ‖z - a‖)]⟩
      dsimp only [B]; linarith
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a)] with z hza'
      have hpos : 0 < ‖z - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hza'))
      have hε_tend : Tendsto ε atTop (𝓝 0) := by
        simpa only [ε, ← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
      have hhalf := ((Real.continuousAt_log hpos.ne').tendsto.comp
        (by simpa using tendsto_const_nhds.add hε_tend)).const_mul (2 : ℝ)⁻¹
      rw [Real.log_pow, show (2 : ℝ)⁻¹ * ((2 : ℕ) * Real.log ‖z - a‖) =
        Real.log ‖z - a‖ by push_cast; ring] at hhalf
      exact hhalf.congr fun m ↦ (hφ_eq m z).symm
  exact le_of_tendsto_of_tendsto hz₀_tend havg_tend (Eventually.of_forall hsub_m)

/-- For any finite Borel measure `μ` supported on `deltaSet`, `extLogPotential μ` is finite
Lebesgue-a.e. on every open ball `Metric.ball z₀ r`. -/
theorem ae_extLogPotential_lt_top_ball {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) {z₀ : ℂ} {r : ℝ} :
    ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball z₀ r)), extLogPotential μ z < ⊤ := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (Metric.ball z₀ r)).prod μ) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦ -Real.log ‖p.1 - (p.2 : ℂ)‖).aestronglyMeasurable
  have hint_ae : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball z₀ r)),
      Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ :=
    ((integrable_prod_iff hmeas).1 (integrable_prod_neg_log_norm_sub hμ z₀ r)).1
  filter_upwards [hint_ae, ae_ball_im_ne_zero z₀ r] with z hint hzim
  have hnoatom : ∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ) :=
    Eventually.of_forall fun t heq ↦ hzim (by rw [heq]; simp)
  rw [extLogPotential_eq_coe_logPotential_of_integrable isCompact_deltaSet hμ hnoatom hint]
  exact EReal.coe_lt_top _

/-- For any finite Borel measure `μ` supported on `deltaSet`, `logPotential μ` is integrable on
every open ball `Metric.ball z₀ r`. -/
theorem integrableOn_logPotential_ball {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) {z₀ : ℂ} {r : ℝ} :
    IntegrableOn (logPotential μ) (Metric.ball z₀ r) volume := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have heq : logPotential μ = fun z : ℂ ↦ ∫ t : ℝ, -Real.log ‖z - (t : ℂ)‖ ∂μ :=
    funext (logPotential_def μ)
  rw [IntegrableOn, heq]
  exact (integrable_prod_neg_log_norm_sub hμ z₀ r).integral_prod_left

/-- **Ball-average subharmonicity of `-extLogPotential μ`**: for any finite Borel measure `μ`
supported on `deltaSet` and any `0 < r`, the ball average of `logPotential μ` on `ball z₀ r`
is at most `extLogPotential μ z₀`. -/
theorem setAverage_ball_logPotential_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    ((⨍ z in Metric.ball z₀ r, logPotential μ z ∂volume : ℝ) : EReal) ≤
      extLogPotential μ z₀ := by
  by_cases htop : extLogPotential μ z₀ = ⊤
  · rw [htop]; exact le_top
  obtain ⟨hnoatom, hint_z₀, heq_z₀⟩ :=
    extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hμ (lt_top_iff_ne_top.2 htop)
  rw [heq_z₀, EReal.coe_le_coe_iff]
  have hpos_vol : 0 < volume.real (Metric.ball z₀ r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos_vol]
  have : IsFiniteMeasure (volume.restrict (Metric.ball z₀ r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint_prod : Integrable (fun p : ℂ × ℝ ↦ Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (Metric.ball z₀ r)).prod μ) :=
    (integrable_prod_neg_log_norm_sub hμ z₀ r).neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)
  have hneg_eq (w : ℂ) : -logPotential μ w = ∫ t : ℝ, Real.log ‖w - (t : ℂ)‖ ∂μ := by
    rw [logPotential_def, ← integral_neg]; simp_rw [neg_neg]
  have hint_left : Integrable (fun t : ℝ ↦ volume.real (Metric.ball z₀ r) *
      Real.log ‖z₀ - (t : ℂ)‖) μ :=
    (hint_z₀.neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)).const_mul _
  have hint_right : Integrable (fun t : ℝ ↦ ∫ z in Metric.ball z₀ r,
      Real.log ‖z - (t : ℂ)‖ ∂volume) μ := hint_prod.integral_prod_right
  have hle_neg : volume.real (Metric.ball z₀ r) * (-logPotential μ z₀) ≤
      ∫ z in Metric.ball z₀ r, -logPotential μ z ∂volume := by
    calc volume.real (Metric.ball z₀ r) * (-logPotential μ z₀)
        = ∫ t : ℝ, (volume.real (Metric.ball z₀ r) * Real.log ‖z₀ - (t : ℂ)‖) ∂μ := by
          rw [hneg_eq, ← integral_const_mul]
      _ ≤ ∫ t : ℝ, (∫ z in Metric.ball z₀ r, Real.log ‖z - (t : ℂ)‖ ∂volume) ∂μ := by
          refine integral_mono_ae hint_left hint_right ?_
          filter_upwards [hnoatom] with t hne
          have havg := log_norm_sub_le_setAverage_ball hne hr
          rwa [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol] at havg
      _ = ∫ z in Metric.ball z₀ r, (∫ t : ℝ, Real.log ‖z - (t : ℂ)‖ ∂μ) ∂volume :=
          (integral_integral_swap hint_prod).symm
      _ = ∫ z in Metric.ball z₀ r, -logPotential μ z ∂volume := by simp_rw [← hneg_eq]
  rw [integral_neg] at hle_neg
  linarith

/-! ### Part 4: Slit-Disk Connectivity and Subharmonic Maximum Principle -/

/-- For `2 < R` and `F ⊆ deltaSet`, `ball (0 : ℂ) R \ (Complex.ofReal '' F)` is nonempty. -/
theorem nonempty_ball_sdiff_ofReal {R : ℝ} (hR : 2 < R) {F : Set ℝ} (_hF : F ⊆ deltaSet) :
    (Metric.ball (0 : ℂ) R \ (Complex.ofReal '' F)).Nonempty := by
  refine ⟨Complex.I, ?_, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_I]; linarith
  · rintro ⟨t, _, heq⟩
    have := congrArg Complex.im heq
    simp at this

/-- For `2 < R` and `F ⊆ deltaSet`, `ball (0 : ℂ) R \ (Complex.ofReal '' F)` is preconnected in
`ℂ`. -/
theorem isPreconnected_ball_sdiff_ofReal {R : ℝ} (hR : 2 < R) {F : Set ℝ} (hF : F ⊆ deltaSet) :
    IsPreconnected (Metric.ball (0 : ℂ) R \ (Complex.ofReal '' F)) := by
  let B : Set ℂ := Metric.ball (0 : ℂ) R
  let Ω : Set ℂ := B \ (Complex.ofReal '' F)
  let H_pos : Set ℂ := {w : ℂ | 0 < w.im} ∩ B
  let H_neg : Set ℂ := {w : ℂ | w.im < 0} ∩ B
  let R_gt : Set ℂ := {w : ℂ | 1 < w.re} ∩ B
  let C₀ : Set ℂ := (H_pos ∪ R_gt) ∪ H_neg
  have hw_plus : (3 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∈ B := by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      Complex.sq_norm]
    norm_num [Complex.normSq_apply]; nlinarith
  have hw_minus : (3 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I ∈ B := by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      Complex.sq_norm]
    norm_num [Complex.normSq_apply]; nlinarith
  have hC₀_conn : IsPreconnected C₀ := by
    have hH_pos : IsPreconnected H_pos :=
      ((convex_halfSpace_im_gt 0).inter (convex_ball 0 R)).isPreconnected
    have hH_neg : IsPreconnected H_neg :=
      ((convex_halfSpace_im_lt 0).inter (convex_ball 0 R)).isPreconnected
    have hR_gt : IsPreconnected R_gt :=
      ((convex_halfSpace_re_gt 1).inter (convex_ball 0 R)).isPreconnected
    have h1 : IsPreconnected (H_pos ∪ R_gt) :=
      hH_pos.union' ⟨(3 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I,
        ⟨by simp, hw_plus⟩, ⟨by norm_num, hw_plus⟩⟩ hR_gt
    exact h1.union' ⟨(3 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I,
      Or.inr ⟨by norm_num, hw_minus⟩, ⟨by simp, hw_minus⟩⟩ hH_neg
  have hC₀_sub : C₀ ⊆ Ω := by
    rintro w ((⟨hw, hwB⟩ | ⟨hw, hwB⟩) | ⟨hw, hwB⟩)
    · refine ⟨hwB, fun ⟨t, _, heq⟩ ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hw; rw [← heq] at hw; simp at hw
    · refine ⟨hwB, fun ⟨t, ht, heq⟩ ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hw; rw [← heq] at hw
      simp only [Complex.ofReal_re] at hw
      linarith [((mem_deltaSet_iff t).1 (hF ht)).2]
    · refine ⟨hwB, fun ⟨t, _, heq⟩ ↦ ?_⟩
      rw [Set.mem_ofPred_eq] at hw; rw [← heq] at hw; simp at hw
  let ray : ℂ → Set ℂ := fun z ↦ {w : ℂ | w.re = z.re ∧ 0 ≤ w.im} ∩ B
  have hray_conv (z : ℂ) : Convex ℝ {w : ℂ | w.re = z.re ∧ 0 ≤ w.im} := by
    intro a ha b hb u v hu hv huv
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    exact ⟨by rw [ha.1, hb.1]; linear_combination z.re * huv, by nlinarith [ha.2, hb.2]⟩
  let T : Ω → Set ℂ := fun z ↦ if z.1.im = 0 then C₀ ∪ ray z.1 else C₀
  have hT_conn (z : Ω) : IsPreconnected (T z) := by
    by_cases him : z.1.im = 0
    · simp only [T, him, ↓reduceIte]
      have hz_re : |z.1.re| < R :=
        (Complex.abs_re_le_norm z.1).trans_lt (by simpa [B] using z.2.1)
      let w₀ : ℂ := z.1 + (((R - |z.1.re|) / 2 : ℝ) : ℂ) * Complex.I
      have hw₀B : w₀ ∈ B := by
        rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by linarith),
          Complex.sq_norm, Complex.normSq_apply]
        dsimp only [w₀]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, mul_one, him, zero_add]
        have hsq : z.1.re * z.1.re = |z.1.re| ^ 2 := by rw [← sq, sq_abs]
        have hgap : 0 < (R - |z.1.re|) / 2 := by linarith
        nlinarith [abs_nonneg z.1.re]
      refine hC₀_conn.union' ⟨w₀, Or.inl (Or.inl ⟨?_, hw₀B⟩), ?_, hw₀B⟩
        ((hray_conv z.1).inter (convex_ball 0 R)).isPreconnected
      · simp [w₀, him]; linarith
      · simp [w₀, him]; linarith
    · simp only [T, him, ↓reduceIte]; exact hC₀_conn
  have h_inter : ((3 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) ∈ ⋂ z : Ω, T z := by
    rw [Set.mem_iInter]
    intro z
    have hmemC : (3 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∈ C₀ :=
      Or.inl (Or.inl ⟨by simp, hw_plus⟩)
    by_cases him : z.1.im = 0
    · simp only [T, him, ↓reduceIte]; exact Or.inl hmemC
    · simp only [T, him, ↓reduceIte]; exact hmemC
  have h_eq : Ω = ⋃ z : Ω, T z := by
    refine Set.Subset.antisymm (fun w hw ↦ Set.mem_iUnion.2 ?_) (Set.iUnion_subset fun z ↦ ?_)
    · rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · exact ⟨⟨w, hw⟩, by simp [T, hlt.ne, C₀, H_neg, hw.1, hlt]⟩
      · exact ⟨⟨w, hw⟩, by simp [T, heq, ray, hw.1]⟩
      · exact ⟨⟨w, hw⟩, by simp [T, hgt.ne', C₀, H_pos, hw.1, hgt]⟩
    · by_cases him : z.1.im = 0
      · simp only [T, him, ↓reduceIte]
        refine Set.union_subset hC₀_sub fun w ⟨⟨hre, him_w⟩, hwB⟩ ↦ ⟨hwB, fun ⟨t, ht, heq⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le him_w with h0 | hpos
        · exact z.2.2 (by
            rw [show z.1 = w from Complex.ext hre.symm (him.trans h0)]
            exact ⟨t, ht, heq⟩)
        · rw [← heq] at hpos; simp at hpos
      · simp only [T, him, ↓reduceIte]; exact hC₀_sub
  change IsPreconnected Ω
  rw [h_eq]
  exact isPreconnected_iUnion ⟨_, h_inter⟩ hT_conn

private lemma upperSemicontinuousOn_harmonic_sub_extLogPotential {U : Set ℂ} (hUopen : IsOpen U)
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f U) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) :
    UpperSemicontinuousOn (fun z : ℂ ↦ (f z : EReal) - extLogPotential μ z) U := by
  have hlsc := lowerSemicontinuous_extLogPotential isCompact_deltaSet hμ
  intro z₀ hz₀ a ha
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · refine Eventually.of_forall fun z ↦ lt_top_iff_ne_top.2 ?_
    dsimp only
    have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ z).ne'
    rcases eq_or_ne (extLogPotential μ z) ⊤ with htop | hntop
    · rw [htop]; simp
    · let p := (extLogPotential μ z).toReal
      have hp : extLogPotential μ z = (p : EReal) := (EReal.coe_toReal hntop hbot).symm
      rw [hp, ← EReal.coe_sub]; exact EReal.coe_ne_top _
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · exact absurd ha not_lt_bot
  let r : ℝ := a.toReal
  have har : a = (r : EReal) := (EReal.coe_toReal ha_top ha_bot).symm
  rw [har] at ha ⊢
  dsimp only at ha ⊢
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, f z₀ - r < t ∧ (t : EReal) < extLogPotential μ z₀ := by
    rcases eq_or_ne (extLogPotential μ z₀) ⊤ with htop | hntop
    · exact ⟨f z₀ - r + 1, by linarith, htop ▸ EReal.coe_lt_top _⟩
    · have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ z₀).ne'
      let p := (extLogPotential μ z₀).toReal
      have hp : extLogPotential μ z₀ = (p : EReal) := (EReal.coe_toReal hntop hbot).symm
      rw [hp, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at ha
      refine ⟨(f z₀ - r + p) / 2, by linarith, ?_⟩
      rw [hp, EReal.coe_lt_coe_iff]; linarith
  let ε : ℝ := (t - (f z₀ - r)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hf_cont : ContinuousAt f z₀ := hf.continuousOn.continuousAt (hUopen.mem_nhds hz₀)
  have hf_ev : ∀ᶠ z in 𝓝 z₀, f z < f z₀ + ε := hf_cont.tendsto (Iio_mem_nhds (by linarith))
  have hp_ev : ∀ᶠ z in 𝓝 z₀, (t : EReal) < extLogPotential μ z := hlsc z₀ (t : EReal) ht2
  filter_upwards [nhdsWithin_le_nhds (hf_ev.and hp_ev)] with z ⟨hfz, hpz⟩
  have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ z).ne'
  rcases eq_or_ne (extLogPotential μ z) ⊤ with htop | hntop
  · rw [htop]; simp [EReal.bot_lt_coe]
  · let p := (extLogPotential μ z).toReal
    have hp : extLogPotential μ z = (p : EReal) := (EReal.coe_toReal hntop hbot).symm
    rw [hp, EReal.coe_lt_coe_iff] at hpz
    rw [hp, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    dsimp only [ε] at hfz; linarith

/-- **Upper-semicontinuous subharmonic maximum principle**: if `f` is harmonic on a bounded
preconnected open set `U ⊆ ℂ`, `μ` is a finite Borel measure supported on `deltaSet`, and
`f z - extLogPotential μ z ≤ C + ε` near every boundary point `ξ ∈ frontier U`, then
`f z - extLogPotential μ z ≤ C` everywhere on `U`. -/
theorem harmonic_sub_extLogPotential_le_of_frontier_le {U : Set ℂ} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hUconn : IsPreconnected U) {f : ℂ → ℝ}
    (hf : HarmonicOnNhd f U) {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ deltaSetᶜ = 0)
    {C : ℝ} (hfront : ∀ ξ ∈ frontier U, ∀ ε > 0, ∃ V ∈ 𝓝 ξ, ∀ z ∈ V ∩ U,
      (f z : EReal) - extLogPotential μ z ≤ ((C + ε : ℝ) : EReal)) :
    ∀ z ∈ U, (f z : EReal) - extLogPotential μ z ≤ (C : EReal) := by
  let u : ℂ → EReal := fun z ↦ (f z : EReal) - extLogPotential μ z
  have husc := upperSemicontinuousOn_harmonic_sub_extLogPotential hUopen hf hμ
  have hK_comp : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUbdd.closure
  have hu_lt_top (z : ℂ) : u z < ⊤ := lt_top_iff_ne_top.2 (by
    dsimp only [u]
    have hbot := (bot_lt_extLogPotential_of_compact isCompact_deltaSet hμ z).ne'
    rcases eq_or_ne (extLogPotential μ z) ⊤ with htop | hntop
    · rw [htop]; simp
    · let p := (extLogPotential μ z).toReal
      have hp : extLogPotential μ z = (p : EReal) := (EReal.coe_toReal hntop hbot).symm
      rw [hp, ← EReal.coe_sub]; exact EReal.coe_ne_top _)
  have hex_ub : ∃ B : ℝ, ∀ z ∈ U, u z ≤ (B : EReal) := by
    have hcov_ex (ξ : ℂ) (hξ : ξ ∈ closure U) :
        ∃ V : Set ℂ, IsOpen V ∧ ξ ∈ V ∧ ∃ b : ℝ, ∀ z ∈ V ∩ U, u z ≤ (b : EReal) := by
      by_cases hξU : ξ ∈ U
      · let b : ℝ := if u ξ = ⊥ then 0 else (u ξ).toReal + 1
        have hlt_b : u ξ < (b : EReal) := by
          by_cases hbot : u ξ = ⊥
          · rw [hbot]; exact EReal.bot_lt_coe _
          · simp only [b, hbot, ↓reduceIte]
            let v := (u ξ).toReal
            have hv : u ξ = (v : EReal) := (EReal.coe_toReal (hu_lt_top ξ).ne hbot).symm
            rw [hv, EReal.coe_lt_coe_iff]; change v < v + 1; linarith
        have hnhd := husc ξ hξU (b : EReal) hlt_b
        rw [nhdsWithin_eq_nhds.2 (hUopen.mem_nhds hξU)] at hnhd
        obtain ⟨V, hVU, hVo, hξV⟩ := _root_.mem_nhds_iff.1 hnhd
        exact ⟨V, hVo, hξV, b, fun z hz ↦ (hVU hz.1).le⟩
      · have hξF : ξ ∈ frontier U := ⟨hξ, fun hi ↦ hξU (interior_subset hi)⟩
        obtain ⟨V', hV', hV'bd⟩ := hfront ξ hξF 1 one_pos
        obtain ⟨V, hVV', hVo, hξV⟩ := _root_.mem_nhds_iff.1 hV'
        exact ⟨V, hVo, hξV, C + 1, fun z ⟨hzV, hzU⟩ ↦ hV'bd z ⟨hVV' hzV, hzU⟩⟩
    choose V hVo hξV b hb using fun ξ : closure U ↦ hcov_ex ξ.1 ξ.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun ξ : closure U ↦ V ξ)
      (fun ξ ↦ hVo ξ) (fun ξ hξ ↦ Set.mem_iUnion.2 ⟨⟨ξ, hξ⟩, hξV ⟨ξ, hξ⟩⟩)
    let B : ℝ := Finset.sup' (insert 0 (t.image fun ξ ↦ b ξ)) (Finset.insert_nonempty _ _) id
    refine ⟨B, fun z hzU ↦ ?_⟩
    obtain ⟨ξ, hξt, hzV⟩ := Set.mem_iUnion₂.1 (ht (subset_closure hzU))
    have hle_b : u z ≤ (b ξ : EReal) := hb ξ z ⟨hzV, hzU⟩
    exact hle_b.trans (EReal.coe_le_coe_iff.2
      (Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hξt))))
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, hz₀U, hz₀C⟩ := hnot
  obtain ⟨B, hB⟩ := hex_ub
  let M : EReal := sSup (u '' U)
  have hM_gt : (C : EReal) < M := hz₀C.trans_le (le_sSup ⟨z₀, hz₀U, rfl⟩)
  have hM_le : M ≤ (B : EReal) := by
    refine sSup_le ?_; rintro _ ⟨z, hz, rfl⟩; exact hB z hz
  have hM_top : M ≠ ⊤ := (hM_le.trans_lt (EReal.coe_lt_top B)).ne
  have hM_bot : M ≠ ⊥ := ((EReal.bot_lt_coe C).trans hM_gt).ne'
  let m : ℝ := M.toReal
  have hmM : M = (m : EReal) := (EReal.coe_toReal hM_top hM_bot).symm
  have hmC : C < m := by rwa [hmM, EReal.coe_lt_coe_iff] at hM_gt
  have hex_seq (n : ℕ) : ∃ z ∈ U, ((m - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) < u z := by
    have hlt_M : ((m - ((n : ℝ) + 1)⁻¹ : ℝ) : EReal) < sSup (u '' U) := by
      change _ < M; rw [hmM, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    obtain ⟨_, ⟨z, hzU, rfl⟩, hy⟩ := lt_sSup_iff.1 hlt_M
    exact ⟨z, hzU, hy⟩
  choose z_seq hz_seqU hz_seq_gt using hex_seq
  obtain ⟨ξ, hξcl, φ, hφ_mono, hφ_tend⟩ :=
    hK_comp.tendsto_subseq (fun n ↦ subset_closure (hz_seqU n))
  have hξU : ξ ∈ U := by
    by_contra hξnU
    have hξF : ξ ∈ frontier U := ⟨hξcl, fun hi ↦ hξnU (interior_subset hi)⟩
    let ε : ℝ := (m - C) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨V, hV, hVbd⟩ := hfront ξ hξF ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hφ_tend.eventually hV)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 2)
    let N : ℕ := max N₀ N₁
    have h_cmp : ((m - ((φ N : ℝ) + 1)⁻¹ : ℝ) : EReal) < ((C + ε : ℝ) : EReal) :=
      (hz_seq_gt (φ N)).trans_le (hVbd (z_seq (φ N)) ⟨hN₁ N (le_max_right N₀ N₁), hz_seqU (φ N)⟩)
    rw [EReal.coe_lt_coe_iff] at h_cmp
    have hNφ : N₀ ≤ φ N := (le_max_left N₀ N₁).trans (hφ_mono.id_le N)
    have hinv_le : ((φ N : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by gcongr
    rw [one_div] at hN₀; dsimp only [ε] at h_cmp hN₀; linarith
  have hξ_eq : u ξ = M := by
    refine le_antisymm (le_sSup ⟨ξ, hξU, rfl⟩) ?_
    by_contra hlt_M
    push Not at hlt_M
    obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, u ξ < (r : EReal) ∧ r < m := by
      by_cases hbot : u ξ = ⊥
      · exact ⟨m - 1, by rw [hbot]; exact EReal.bot_lt_coe _, by linarith⟩
      · let v := (u ξ).toReal
        have hv : u ξ = (v : EReal) := (EReal.coe_toReal (hu_lt_top ξ).ne hbot).symm
        rw [hv, hmM, EReal.coe_lt_coe_iff] at hlt_M
        exact ⟨(v + m) / 2, by rw [hv, EReal.coe_lt_coe_iff]; linarith, by linarith⟩
    have hnhd := husc ξ hξU (r : EReal) hr_gt
    rw [nhdsWithin_eq_nhds.2 (hUopen.mem_nhds hξU)] at hnhd
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hφ_tend.eventually hnhd)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by linarith : 0 < m - r)
    let N : ℕ := max N₀ N₁
    have hgt_r := (hz_seq_gt (φ N)).trans (hN₁ N (le_max_right N₀ N₁))
    rw [EReal.coe_lt_coe_iff] at hgt_r
    have hNφ : N₀ ≤ φ N := (le_max_left N₀ N₁).trans (hφ_mono.id_le N)
    have hinv_le : ((φ N : ℝ) + 1)⁻¹ ≤ ((N₀ : ℝ) + 1)⁻¹ := by gcongr
    rw [one_div] at hN₀; linarith
  let S : Set ℂ := {z ∈ U | u z = M}
  have hS_ne : (U ∩ S).Nonempty := ⟨ξ, hξU, hξU, hξ_eq⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    intro a ⟨haU, haS⟩
    have ha_lt : u a < M := lt_of_le_of_ne (le_sSup ⟨a, haU, rfl⟩) fun h ↦ haS ⟨haU, h⟩
    have hnhd := husc a haU M ha_lt
    rw [nhdsWithin_eq_nhds.2 (hUopen.mem_nhds haU)] at hnhd
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hnhd.and (hUopen.mem_nhds haU))
    exact ⟨r, hr, fun z hz ↦ ⟨(hball hz).2, fun ⟨_, hzu⟩ ↦ (hball hz).1.ne hzu⟩⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro a ⟨haU, haM⟩
    obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.1 hUopen a haU
    let ρ : ℝ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hcbU : Metric.closedBall a ρ ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hballU
    have hball_aU : Metric.ball a ρ ⊆ U := Metric.ball_subset_closedBall.trans hcbU
    have hpot_lt : extLogPotential μ a < ⊤ := by
      by_contra htop
      have htop' : extLogPotential μ a = ⊤ := top_le_iff.1 (not_lt.1 htop)
      have hubot : u a = ⊥ := by dsimp only [u]; rw [htop']; simp
      rw [hubot, hmM] at haM
      exact EReal.bot_ne_coe _ haM
    obtain ⟨_, _, heq_a⟩ :=
      extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hμ hpot_lt
    have hm_eq : m = f a - logPotential μ a := by
      dsimp only [u] at haM
      rw [heq_a, ← EReal.coe_sub, hmM, EReal.coe_eq_coe_iff] at haM
      exact haM.symm
    have hf_avg : ⨍ z in Metric.ball a ρ, f z ∂volume = f a :=
      (hf.mono hcbU).setAverage_ball_eq hρ
    have hpot_avg : ⨍ z in Metric.ball a ρ, logPotential μ z ∂volume ≤ logPotential μ a := by
      have h1 := setAverage_ball_logPotential_le hμ hρ (z₀ := a)
      rwa [heq_a, EReal.coe_le_coe_iff] at h1
    have hf_int : IntegrableOn f (Metric.ball a ρ) volume :=
      ((hf.continuousOn.mono hcbU).integrableOn_compact
        (isCompact_closedBall a ρ)).mono_set Metric.ball_subset_closedBall
    have hpot_int : IntegrableOn (logPotential μ) (Metric.ball a ρ) volume :=
      integrableOn_logPotential_ball hμ
    have hg_int : IntegrableOn (fun z : ℂ ↦ f z - logPotential μ z) (Metric.ball a ρ) volume :=
      hf_int.sub hpot_int
    have hpos_vol : 0 < volume.real (Metric.ball a ρ) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume a hρ).ne' measure_ball_lt_top.ne
    have hg_avg : m ≤ ⨍ z in Metric.ball a ρ, (f z - logPotential μ z) ∂volume := by
      rw [setAverage_eq, smul_eq_mul, integral_sub hf_int hpot_int, mul_sub]
      rw [setAverage_eq, smul_eq_mul] at hf_avg hpot_avg
      linarith
    have hae_le : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball a ρ)),
        0 ≤ m - (f z - logPotential μ z) := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_extLogPotential_lt_top_ball hμ (z₀ := a) (r := ρ)] with z hz hltz
      obtain ⟨_, _, heqz⟩ :=
        extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hμ hltz
      have hzu : ((f z - logPotential μ z : ℝ) : EReal) ≤ (m : EReal) := by
        rw [EReal.coe_sub, ← heqz, ← hmM]
        exact le_sSup ⟨z, hball_aU hz, rfl⟩
      rw [EReal.coe_le_coe_iff] at hzu; linarith
    have hdiff_int : Integrable (fun z : ℂ ↦ m - (f z - logPotential μ z))
        (volume.restrict (Metric.ball a ρ)) :=
      (integrableOn_const measure_ball_lt_top.ne).sub hg_int
    have hint_nonpos : ∫ z in Metric.ball a ρ, (m - (f z - logPotential μ z)) ∂volume ≤ 0 := by
      rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) hg_int,
        setIntegral_const, smul_eq_mul]
      rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol] at hg_avg
      linarith
    have hint_zero : ∫ z in Metric.ball a ρ, (m - (f z - logPotential μ z)) ∂volume = 0 :=
      le_antisymm hint_nonpos (integral_nonneg_of_ae hae_le)
    have hae_eq_u : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball a ρ)), u z = M := by
      have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_le hdiff_int).1 hint_zero
      filter_upwards [hae_zero, ae_extLogPotential_lt_top_ball hμ (z₀ := a) (r := ρ)] with
        z hz hltz
      obtain ⟨_, _, heqz⟩ :=
        extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hμ hltz
      change m - (f z - logPotential μ z) = 0 at hz
      dsimp only [u]; rw [heqz, ← EReal.coe_sub, hmM, EReal.coe_eq_coe_iff]; linarith
    refine ⟨ρ, hρ, fun w hw ↦ ⟨hball_aU hw, ?_⟩⟩
    refine le_antisymm (le_sSup ⟨w, hball_aU hw, rfl⟩) ?_
    by_contra hlt_w
    push Not at hlt_w
    have hwU : w ∈ U := hball_aU hw
    have hnhd := husc w hwU M hlt_w
    rw [nhdsWithin_eq_nhds.2 (hUopen.mem_nhds hwU)] at hnhd
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.1 (hnhd.and (isOpen_ball.mem_nhds hw))
    have hnull_sub : Metric.ball w δ ⊆ {z : ℂ | z ∈ Metric.ball a ρ ∧ u z ≠ M} := fun z hz ↦
      ⟨(hδball hz).2, (hδball hz).1.ne⟩
    have hnull : volume (Metric.ball w δ) = 0 := by
      have hzero : volume.restrict (Metric.ball a ρ) {z : ℂ | u z ≠ M} = 0 := by
        simpa [ae_iff] using hae_eq_u
      rw [Measure.restrict_apply' measurableSet_ball] at hzero
      refine measure_mono_null (fun z hz ↦ ?_) hzero
      have hsub := hnull_sub hz
      exact ⟨hsub.2, hsub.1⟩
    exact (measure_ball_pos volume w hδ).ne' hnull
  have hU_sub_S : U ⊆ S := by
    have hdisj := (isPreconnected_iff_subset_of_disjoint.1 hUconn) S (U \ S)
      hS_open hUS_open
      (fun z hz ↦ by by_cases hzS : z ∈ S <;> [exact Or.inl hzS; exact Or.inr ⟨hz, hzS⟩])
      (by ext z; simp)
    rcases hdisj with h1 | h2
    · exact h1
    · obtain ⟨x, hxU, hxS⟩ := hS_ne
      exact False.elim ((h2 hxU).2 hxS)
  have hfront_ne : (frontier U).Nonempty := by
    by_contra hfe
    rw [Set.not_nonempty_iff_eq_empty] at hfe
    have hcl : IsClosed U := closure_subset_iff_isClosed.1 fun z hz ↦ by
      by_contra hzU
      have hzf : z ∈ frontier U := ⟨hz, fun hi ↦ hzU (interior_subset hi)⟩
      rw [hfe] at hzf
      exact hzf
    have hUniv : U = Set.univ := IsClopen.eq_univ ⟨hcl, hUopen⟩ ⟨z₀, hz₀U⟩
    obtain ⟨R, hR⟩ := hUbdd.exists_norm_le
    have hbd := hR _ (by rw [hUniv]; trivial : ((max R 0 + 1 : ℝ) : ℂ) ∈ U)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hbd
    linarith [le_max_left R 0]
  obtain ⟨ζ, hζ⟩ := hfront_ne
  let ε : ℝ := (m - C) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨V, hV, hVbd⟩ := hfront ζ hζ ε hε
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff_nhds.1 hζ.1 V hV
  have hle_bd := hVbd z ⟨hzV, hzU⟩
  have hzu : u z = M := (hU_sub_S hzU).2
  change u z ≤ ((C + ε : ℝ) : EReal) at hle_bd
  rw [hzu, hmM, EReal.coe_le_coe_iff] at hle_bd
  dsimp only [ε] at hle_bd
  linarith

end Papers.arxiv_2501_09199
