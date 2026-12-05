module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2506_02383.MetricEntropy

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
import PaperLib.Dynamics.TopologicalEntropy.Metric
import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Classical Entropy Bounds, Nonsingular Equality, and Rescaled Conjugacy Invariance

Establishes the continuous-time Bowen--Dinaburg spanning formula for the classical topological
entropy of a $C^1$ vector field on a closed Riemannian manifold, proves `e(X) ≤ e^*(X)` with
equality when `singSet X = ∅`, and proves rescaled topological conjugacy invariance of `e^*(X)`.

## Main declarations

- `Papers.arxiv_2506_02383.flowSpanMincard`, `Papers.arxiv_2506_02383.flowTopEntropyEReal`,
  `Papers.arxiv_2506_02383.coverEntropy_time_one_eq_flowBowenSpan`,
  `Papers.arxiv_2506_02383.topologicalEntropy_eq_flowBowenSpan`: continuous-time Bowen--Dinaburg
  formula `e(X) = lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log R(t, ε)` (`\eqref{bolso}`).
- `Papers.arxiv_2506_02383.ergodic_time_one_measure_singSet_eq_zero_or_eq_dirac`,
  `Papers.arxiv_2506_02383.kolmogorovSinaiEntropy_time_one_le_rescaledMetricEntropyEReal`,
  `Papers.arxiv_2506_02383.topologicalEntropy_le_rescaledTopEntropy`,
  `Papers.arxiv_2506_02383.topologicalEntropy_eq_rescaledTopEntropy_of_singSet_eq_empty`: Main
  Theorem Items (2) and (3).
- `Papers.arxiv_2506_02383.IsRescaledConj.image_regSet`,
  `Papers.arxiv_2506_02383.IsRescaledConj.continuousOn_regSet`,
  `Papers.arxiv_2506_02383.IsRescaledConj.rescaledTopEntropy_eq`: Main Theorem Item (5).

## Source correspondence & errata

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 2.1 (`\eqref{bolso}`, `\eqref{kubrick}`) and Section 4 (Proofs of
Items (2), (3), and (5)). Line 1081 (Item (5)): `R^*(t, ε, X) ≤ R^*(t, δ, Y)` need not hold on
global superlevel sets `M_ε, N_δ` since `h⁻¹(M_ε)` need not lie in `N_δ`; the proof localizes via
`rescaledTopEntropyEReal_eq_iSup_compact` to compact subsets `K ⊆ regSet X` using
`ContinuousOn h.symm (regSet X)`.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle ExpGrowth Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Manifold MeasureTheory NNReal

noncomputable section

/-! ### Continuous-Time Bowen–Dinaburg Definitions (`\eqref{bolso}`) -/

section FlowBowenDefs

variable {M : Type*} [PseudoMetricSpace M]

/-- Minimal cardinality `R(t, ε)` in `ℕ∞` of a finite continuous-time `(t, ε)`-spanning set. -/
def flowSpanMincard (φ : Flow ℝ M) (t ε : ℝ) : ℕ∞ :=
  ⨅ (F : Finset M) (_ : Dynamics.IsFlowSpanning φ t ε Set.univ F), (F.card : ℕ∞)

/-- Definitional unfolding of `flowSpanMincard`. -/
lemma flowSpanMincard_def (φ : Flow ℝ M) (t ε : ℝ) : flowSpanMincard φ t ε =
    ⨅ (F : Finset M) (_ : Dynamics.IsFlowSpanning φ t ε Set.univ F), (F.card : ℕ∞) := by
  unfold flowSpanMincard; rfl

/-- Cardinality upper bound for `flowSpanMincard`. -/
lemma flowSpanMincard_le_card {φ : Flow ℝ M} {t ε : ℝ} {F : Finset M}
    (h : Dynamics.IsFlowSpanning φ t ε Set.univ F) : flowSpanMincard φ t ε ≤ F.card :=
  iInf₂_le F h

/-- Antitonicity of `flowSpanMincard` in the radius `ε`. -/
lemma flowSpanMincard_antitone_radius (φ : Flow ℝ M) (t : ℝ) :
    Antitone (fun ε : ℝ ↦ flowSpanMincard φ t ε) := fun _ _ hε ↦ by
  dsimp only; nth_rw 2 [flowSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ flowSpanMincard_le_card ?_
  rw [Dynamics.isFlowSpanning_iff] at hF ⊢
  exact hF.trans (iUnion₂_mono fun _ _ _ hy ↦ lt_of_lt_of_le hy hε)

/-- Monotonicity of `flowSpanMincard` in the time horizon `t`. -/
lemma flowSpanMincard_mono_time (φ : Flow ℝ M) (ε : ℝ) :
    Monotone (fun t : ℝ ↦ flowSpanMincard φ t ε) := fun _ _ ht ↦ by
  dsimp only; nth_rw 2 [flowSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ flowSpanMincard_le_card ?_
  rw [Dynamics.isFlowSpanning_iff] at hF ⊢
  exact hF.trans (iUnion₂_mono fun x _ y hy ↦ (Dynamics.flowBowenDist_mono φ ht x y).trans_lt hy)

/-- Scale-`ε` continuous-time spanning growth rate `limsup_{t → ∞} t⁻¹ log R(t, ε)` in `EReal`. -/
def flowTopEntropyScale (φ : Flow ℝ M) (ε : ℝ) : EReal :=
  Filter.limsup (fun t : ℝ ↦ enatLogRate (flowSpanMincard φ t ε) t) atTop

/-- Definitional unfolding of `flowTopEntropyScale`. -/
lemma flowTopEntropyScale_def (φ : Flow ℝ M) (ε : ℝ) : flowTopEntropyScale φ ε =
    Filter.limsup (fun t : ℝ ↦ enatLogRate (flowSpanMincard φ t ε) t) atTop := by
  unfold flowTopEntropyScale; rfl

/-- Continuous-time Bowen--Dinaburg entropy `lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log R(t, ε)`. -/
def flowTopEntropyEReal (φ : Flow ℝ M) : EReal :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), flowTopEntropyScale φ ε

/-- Definitional unfolding of `flowTopEntropyEReal`. -/
lemma flowTopEntropyEReal_def (φ : Flow ℝ M) :
    flowTopEntropyEReal φ = ⨆ ε ∈ Set.Ioi (0 : ℝ), flowTopEntropyScale φ ε := by
  unfold flowTopEntropyEReal; rfl

/-- Nonnegativity of `flowTopEntropyScale`. -/
lemma flowTopEntropyScale_nonneg (φ : Flow ℝ M) (ε : ℝ) : 0 ≤ flowTopEntropyScale φ ε := by
  rw [flowTopEntropyScale_def]; exact le_limsup_of_frequently_le
    ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun _ ht ↦ enatLogRate_nonneg ht)

/-- Nonnegativity of `flowTopEntropyEReal`. -/
lemma flowTopEntropyEReal_nonneg (φ : Flow ℝ M) : 0 ≤ flowTopEntropyEReal φ := by
  rw [flowTopEntropyEReal_def]
  exact le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one) (flowTopEntropyScale_nonneg φ 1)

/-- Antitonicity of `flowTopEntropyScale` in the radius `ε`. -/
lemma flowTopEntropyScale_antitone (φ : Flow ℝ M) : Antitone (flowTopEntropyScale φ) :=
  fun _ _ hε ↦ by
    rw [flowTopEntropyScale_def, flowTopEntropyScale_def]; refine Filter.limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact enatLogRate_mono_left ht (flowSpanMincard_antitone_radius φ t hε)

/-- Monotone right-hand limit characterization of `flowTopEntropyEReal`. -/
theorem tendsto_flowTopEntropyScale (φ : Flow ℝ M) :
    Tendsto (flowTopEntropyScale φ) (𝓝[>] 0) (𝓝 (flowTopEntropyEReal φ)) := by
  rw [flowTopEntropyEReal_def, ← sSup_image]
  exact (flowTopEntropyScale_antitone φ).tendsto_nhdsGT 0

private lemma iterate_flow_one_eq {X_sp : Type*} [TopologicalSpace X_sp] (φ : Flow ℝ X_sp) :
    ∀ (k : ℕ) (z : X_sp), (φ 1)^[k] z = φ (k : ℝ) z
  | 0, _ => by simp
  | k + 1, z => by
      rw [Function.iterate_succ_apply', iterate_flow_one_eq φ k z, ← Flow.map_add]
      congr 1; push_cast; ring

private lemma metricSpanMincard_time_one_le_flowSpanMincard (φ : Flow ℝ M) (n : ℕ) (ε : ℝ) :
    Dynamics.metricSpanMincard (φ 1) Set.univ n ε ≤ flowSpanMincard φ (n : ℝ) ε := by
  rw [flowSpanMincard_def]; refine le_iInf₂ fun F hF ↦ ?_
  rw [Dynamics.metricSpanMincard_def]
  refine iInf₂_le F (Dynamics.isMetricSpanning_iff.mpr fun y hy ↦ ?_)
  obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF hy)
  refine ⟨x, hxF, Dynamics.mem_bowenBall_iff.mpr fun k hk ↦ ?_⟩
  rw [iterate_flow_one_eq, iterate_flow_one_eq, dist_comm]
  have hk_mem : (k : ℝ) ∈ Icc (0 : ℝ) (max (n : ℝ) 0) :=
    ⟨Nat.cast_nonneg k, (Nat.cast_le.mpr hk.le).trans (le_max_left _ _)⟩
  exact (Dynamics.dist_le_flowBowenDist φ hk_mem x y).trans_lt hyx

private lemma one_le_metricSpanMincard_univ [Nonempty M] (T : M → M) (n : ℕ) (ε : ℝ) :
    1 ≤ Dynamics.metricSpanMincard T Set.univ n ε := by
  rw [Dynamics.metricSpanMincard_def]; refine le_iInf₂ fun F hF ↦ ?_
  obtain ⟨x, hxF, _⟩ := (Dynamics.isMetricSpanning_iff.mp hF) (Classical.arbitrary M) (mem_univ _)
  exact_mod_cast Finset.card_pos.mpr ⟨x, hxF⟩

private lemma ereal_log_div_nat_eq_enatLogRate {m : ℕ∞} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.log (m : ℝ≥0∞) / (n : EReal) = enatLogRate m (n : ℝ) := by
  have hn_ereal_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast (Nat.cast_pos.mpr hn : 0 < _)
  cases m with
  | top => simp [EReal.top_div_of_pos_ne_top hn_ereal_pos (EReal.coe_ne_top n)]
  | coe k =>
    have hk_pos : 0 < k := by exact_mod_cast hm
    rw [enatLogRate_coe_of_pos hk_pos,
      show ((k : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) by
        rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe],
      ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hk_pos),
      show (n : EReal) = ((n : ℝ) : EReal) by norm_cast, EReal.coe_div]

private lemma expGrowthSup_le_limsup_enatLogRate (c : ℕ → ℕ∞) (f : ℝ → ℕ∞)
    (hc : ∀ n, 1 ≤ n → 1 ≤ c n) (hle : ∀ n, 1 ≤ n → c n ≤ f (n : ℝ)) :
    expGrowthSup (fun n ↦ (c n : ℝ≥0∞)) ≤
      Filter.limsup (fun t : ℝ ↦ enatLogRate (f t) t) atTop := by
  have hev_eq : (fun n : ℕ ↦ ENNReal.log (c n : ℝ≥0∞) / (n : EReal)) =ᶠ[atTop]
      (fun n : ℕ ↦ enatLogRate (c n) (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ereal_log_div_nat_eq_enatLogRate (hc n hn) hn
  rw [show expGrowthSup (fun n ↦ (c n : ℝ≥0∞)) =
      Filter.limsup (fun n : ℕ ↦ enatLogRate (c n) (n : ℝ)) atTop from Filter.limsup_congr hev_eq]
  refine (Filter.limsup_le_limsup (v := fun n : ℕ ↦ enatLogRate (f (n : ℝ)) (n : ℝ)) ?_).trans ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact enatLogRate_mono_left (Nat.cast_pos.mpr hn) (hle n hn)
  · rw [show Filter.limsup (fun n : ℕ ↦ enatLogRate (f (n : ℝ)) (n : ℝ)) atTop =
        Filter.limsup (fun t : ℝ ↦ enatLogRate (f t) t) (Filter.map (Nat.cast : ℕ → ℝ) atTop) by
      rw [limsup_eq, limsup_eq]; rfl]
    exact Filter.limsup_le_limsup_of_le tendsto_natCast_atTop_atTop

end FlowBowenDefs

/-! ### Bowen–Dinaburg Equality, Ergodic Variational Bound, and Main Theorem Items (2) & (3) -/

private theorem coverEntropy_eq_iSup_ergodic {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] {f : Y → Y} (hf : Continuous f) :
    Dynamics.coverEntropy f (Set.univ : Set Y) =
      ⨆ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (_ : Ergodic f μ),
        (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal) := by
  rw [Dynamics.variationalPrinciple_coverEntropy_metric hf]
  set S : EReal := ⨆ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (_ : Ergodic f μ),
    (MeasureTheory.kolmogorovSinaiEntropy f μ : EReal)
  refine le_antisymm (iSup_le fun ν ↦ iSup_le fun _ ↦ iSup_le fun hν_mp ↦ ?_)
    (iSup_le fun μ ↦ iSup_le fun hμ_prob ↦ iSup_le fun hErg ↦
      le_iSup_of_le μ (le_iSup_of_le hμ_prob (le_iSup_of_le hErg.toMeasurePreserving le_rfl)))
  obtain ⟨ω₀, hω₀_erg⟩ := (ae_ergodic_ergodicComponentKernel hν_mp).exists
  have hS_nonneg : 0 ≤ S := (EReal.coe_ennreal_nonneg _).trans
    (le_iSup_of_le (ergodicComponentKernel ν f ω₀)
      (le_iSup_of_le inferInstance (le_iSup_of_le hω₀_erg le_rfl)))
  rcases eq_top_or_lt_top S with hS_top | hS_lt_top
  · rw [hS_top]; exact le_top
  · set R : ℝ := S.toReal
    have hR_nonneg : 0 ≤ R := EReal.toReal_nonneg hS_nonneg
    have hR_enn : ((ENNReal.ofReal R : ℝ≥0∞) : EReal) = S := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hR_nonneg]
      exact EReal.coe_toReal hS_lt_top.ne (lt_of_lt_of_le EReal.bot_lt_zero hS_nonneg).ne'
    rw [← hR_enn, EReal.coe_ennreal_le_coe_ennreal_iff, MeasureTheory.kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun P hP ↦ ENNReal.ofReal_le_ofReal ?_
    have hae_le : ∀ᵐ z ∂ν,
        MeasureTheory.dynamicalPartitionEntropy f (ergodicComponentKernel ν f z) P ≤ R := by
      filter_upwards [ae_ergodic_ergodicComponentKernel hν_mp] with z hErg_z
      let μ_z := ergodicComponentKernel ν f z
      have h1 : ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy f μ_z P) ≤
          MeasureTheory.kolmogorovSinaiEntropy f μ_z := by
        rw [MeasureTheory.kolmogorovSinaiEntropy_def]
        exact le_iSup₂ (f := fun Q (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
          ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy f μ_z Q)) P hP
      have h2 : (MeasureTheory.kolmogorovSinaiEntropy f μ_z : EReal) ≤ S :=
        le_iSup_of_le μ_z (le_iSup_of_le inferInstance (le_iSup_of_le hErg_z le_rfl))
      rw [← hR_enn, EReal.coe_ennreal_le_coe_ennreal_iff] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hR_nonneg).mp (h1.trans h2)
    rw [hν_mp.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP]
    exact (integral_mono_ae (integrable_dynamicalPartitionEntropy_ergodicComponent hν_mp hP)
      (integrable_const R) hae_le).trans_eq (by simp)

section ClosedManifoldEntropyBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]

section ClosedRiemannianBowenDinaburg

variable [IsRiemannianManifold I M]

/-- **Continuous-Time Bowen--Dinaburg Formula (`\eqref{bolso}`, extended `EReal` form)**: on a
nonempty closed Riemannian manifold `M`, `Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ =
flowTopEntropyEReal (flowOfVecField X hv)`. -/
theorem coverEntropy_time_one_eq_flowBowenSpan [Nonempty M] (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ =
      flowTopEntropyEReal (flowOfVecField X hv) := by
  let φ := flowOfVecField X hv
  obtain ⟨C_dist, L_dist, hC_dist, hL_dist, hdist_exp⟩ := exists_exp_dist_flowOfVecField_bound X hv
  set K₁ := C_dist * Real.exp L_dist
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le <| by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hC_dist (Real.one_le_exp hL_dist) zero_le_one (zero_le_one.trans hC_dist)
  have hlip_unit : ∀ (x y : M) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      dist (φ r x) (φ r y) ≤ K₁ * dist x y := fun x y r hr ↦ by
    refine (hdist_exp x y r).trans ?_; rw [abs_of_nonneg hr.1]; dsimp only [K₁]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hr.2])) (zero_le_one.trans hC_dist)) dist_nonneg
  apply le_antisymm
  · rw [Dynamics.coverEntropy_eq_sSup_metricSpan, sSup_image, flowTopEntropyEReal_def]
    refine iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε ?_
    rw [flowTopEntropyScale_def]
    exact expGrowthSup_le_limsup_enatLogRate
      (fun n ↦ Dynamics.metricSpanMincard (φ 1) Set.univ n ε) (fun t ↦ flowSpanMincard φ t ε)
      (fun n _ ↦ one_le_metricSpanMincard_univ (φ 1) n ε)
      (fun n _ ↦ metricSpanMincard_time_one_le_flowSpanMincard φ n ε)
  · rw [flowTopEntropyEReal_def]; refine iSup₂_le fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε
    set δ := ε / (2 * K₁)
    have hδ_pos : 0 < δ := div_pos hε_pos (mul_pos two_pos hK₁_pos)
    have hflow_le_disc : ∀ {t : ℝ}, 0 ≤ t → flowSpanMincard φ t ε ≤
        Dynamics.metricSpanMincard (φ 1) Set.univ (Nat.floor t + 1) δ := fun {t} ht0 ↦ by
      rw [Dynamics.metricSpanMincard_def]; refine le_iInf₂ fun F hF ↦ flowSpanMincard_le_card ?_
      rw [Dynamics.isMetricSpanning_iff] at hF; rw [Dynamics.isFlowSpanning_iff]
      intro y hy; obtain ⟨x, hxF, hyx⟩ := hF y hy; refine Set.mem_iUnion₂.mpr ⟨x, hxF, ?_⟩
      rw [Dynamics.mem_flowBowenBall_iff, Dynamics.flowBowenDist_eq_sSup_Icc φ ht0]
      refine lt_of_le_of_lt (csSup_le ((nonempty_Icc.mpr ht0).image _) ?_) (half_lt_self hε_pos)
      rintro _ ⟨s, hs, rfl⟩; set k := Nat.floor s; set r := s - (k : ℝ)
      have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le hs.1),
        by dsimp only [r, k]; linarith [Nat.lt_floor_add_one s]⟩
      have hdist_k : dist (φ (k : ℝ) x) (φ (k : ℝ) y) < δ := by
        have h1 := (Dynamics.mem_bowenBall_iff.mp hyx) k (Nat.lt_succ_of_le (Nat.floor_mono hs.2))
        rwa [iterate_flow_one_eq, iterate_flow_one_eq, dist_comm] at h1
      calc dist (φ s x) (φ s y) = dist (φ r (φ (k : ℝ) x)) (φ r (φ (k : ℝ) y)) := by
              rw [show s = r + (k : ℝ) by dsimp only [r]; ring, Flow.map_add, Flow.map_add]
        _ ≤ K₁ * dist (φ (k : ℝ) x) (φ (k : ℝ) y) := hlip_unit _ _ r hr_mem
        _ ≤ K₁ * δ := mul_le_mul_of_nonneg_left hdist_k.le hK₁_pos.le
        _ = ε / 2 := by dsimp only [δ]; field_simp
    set a := expGrowthSup (fun n ↦ (Dynamics.metricSpanMincard (φ 1) Set.univ n δ : ℝ≥0∞))
    refine le_trans (b := a) ?_ (by
      rw [Dynamics.coverEntropy_eq_sSup_metricSpan]; exact le_sSup ⟨δ, mem_Ioi.mpr hδ_pos, rfl⟩)
    have ha_nonneg : 0 ≤ a := by
      have hev : (fun _ : ℕ ↦ (0 : EReal)) ≤ᶠ[atTop] fun n : ℕ ↦
          ENNReal.log (Dynamics.metricSpanMincard (φ 1) Set.univ n δ : ℝ≥0∞) / (n : EReal) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [ereal_log_div_nat_eq_enatLogRate (one_le_metricSpanMincard_univ (φ 1) n δ) hn]
        exact enatLogRate_nonneg (Nat.cast_pos.mpr hn)
      exact le_limsup_of_frequently_le hev.frequently
    cases ha_eq : a with
    | bot => rw [ha_eq] at ha_nonneg; exact absurd ha_nonneg (not_le_of_gt EReal.bot_lt_zero)
    | top => exact le_top
    | coe r =>
      have hr_nonneg : 0 ≤ r := by rwa [ha_eq, EReal.coe_nonneg] at ha_nonneg
      rw [flowTopEntropyScale_def, ← EReal.le_of_forall_lt_iff_le]; intro z hz
      have hrz : r < z := EReal.coe_lt_coe_iff.mp hz
      set b := (r + z) / 2
      have hrb : r < b := by dsimp only [b]; linarith
      have hbz : b < z := by dsimp only [b]; linarith
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((expGrowthSup_le_iff.mp ha_eq.le) (b : EReal) (EReal.coe_lt_coe_iff.mpr hrb))
      refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ bot_le) ?_
      filter_upwards [eventually_ge_atTop (max (max (1 : ℝ) (N₀ : ℝ)) (b / (z - b)))] with t ht
      have ht0 : 0 < t :=
        zero_lt_one.trans_le ((le_max_left 1 (N₀ : ℝ)).trans ((le_max_left _ _).trans ht))
      have htN : (N₀ : ℝ) ≤ t := (le_max_right 1 (N₀ : ℝ)).trans ((le_max_left _ _).trans ht)
      have hbt : b ≤ t * (z - b) :=
        (div_le_iff₀ (sub_pos.mpr hbz)).mp ((le_max_right _ _).trans ht)
      set n := Nat.floor t + 1
      have hn_le_t1 : (n : ℝ) ≤ t + 1 := by
        dsimp only [n]; push_cast; linarith [Nat.floor_le ht0.le]
      have hcard_exp : (flowSpanMincard φ t ε : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (z * t)) :=
        ((ENat.toENNReal_mono (hflow_le_disc ht0.le)).trans
          (hN₀ n (Nat.le_succ_of_le (Nat.le_floor htN)))).trans <| by
          rw [show (b : EReal) * (n : EReal) = ((b * (n : ℝ) : ℝ) : EReal) by norm_cast,
            EReal.exp_coe]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      exact enatLogRate_le_coe_of_nonneg ht0 (hr_nonneg.trans hrz.le) hcard_exp

/-- **Continuous-Time Bowen--Dinaburg Formula (`\eqref{bolso}`, `ℝ`-valued form)**:
`e(X) = (lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log R(t, ε)).toReal`. -/
theorem topologicalEntropy_eq_flowBowenSpan (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    topologicalEntropy X hv = (flowTopEntropyEReal (flowOfVecField X hv)).toReal := by
  rcases isEmpty_or_nonempty M with hM | _
  · have huniv : (Set.univ : Set M) = ∅ := Set.univ_eq_empty_iff.mpr hM
    have hcard0 : ∀ t ε : ℝ, flowSpanMincard (flowOfVecField X hv) t ε = 0 := fun t ε ↦
      nonpos_iff_eq_zero.mp <| by
        simpa using flowSpanMincard_le_card (F := ∅) (by simp [Dynamics.isFlowSpanning_iff, huniv])
    have hereal0 : flowTopEntropyEReal (flowOfVecField X hv) = 0 :=
      le_antisymm (by simp [flowTopEntropyEReal_def, flowTopEntropyScale_def, hcard0])
        (flowTopEntropyEReal_nonneg _)
    simp [topologicalEntropy_def, hereal0, huniv]
  · rw [topologicalEntropy_def, coverEntropy_time_one_eq_flowBowenSpan X hv]

end ClosedRiemannianBowenDinaburg

section BorelErgodic

variable [MeasurableSpace M] [BorelSpace M]

/-- **Ergodic Singularity Dichotomy**: any `(flowOfVecField X hv 1)`-ergodic Borel probability
measure `μ` satisfies `μ (singSet X) = 0` or `μ = Measure.dirac p` for some `p ∈ singSet X`. -/
theorem ergodic_time_one_measure_singSet_eq_zero_or_eq_dirac (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {μ : Measure M}
    [IsProbabilityMeasure μ] (hErg : Ergodic (flowOfVecField X hv 1) μ) :
    μ (singSet X) = 0 ∨ ∃ p ∈ singSet X, μ = Measure.dirac p := by
  have hsing_meas : MeasurableSet (singSet X) := (isClosed_singSet hv.continuous).measurableSet
  have hsing_inv : flowOfVecField X hv 1 ⁻¹' singSet X = singSet X := by
    ext x; exact flowOfVecField_mem_singSet_iff X hv 1 x
  rcases hErg.prob_eq_zero_or_one hsing_meas.nullMeasurableSet (by rw [hsing_inv]) with h0 | h1
  · exact Or.inl h0
  · right
    have hcompl0 : μ (singSet X)ᶜ = 0 := (prob_compl_eq_zero_iff hsing_meas).mpr h1
    have hzero_one : ∀ {A : Set M}, MeasurableSet A → μ A = 0 ∨ μ A = 1 := fun {A} hA ↦ by
      have hAS_inv : flowOfVecField X hv 1 ⁻¹' (A ∩ singSet X) = A ∩ singSet X := by
        ext x; simp only [Set.mem_preimage, Set.mem_inter_iff]
        refine ⟨fun ⟨hfxA, hfxS⟩ ↦ ?_, fun ⟨hxA, hxS⟩ ↦ ?_⟩
        · have hxS : x ∈ singSet X := (flowOfVecField_mem_singSet_iff X hv 1 x).mp hfxS
          exact ⟨(flowOfVecField_eq_self_iff X hv x).mpr (mem_singSet_iff.mp hxS) 1 ▸ hfxA, hxS⟩
        · rw [(flowOfVecField_eq_self_iff X hv x).mpr (mem_singSet_iff.mp hxS) 1]; exact ⟨hxA, hxS⟩
      rw [← measure_inter_add_sdiff A hsing_meas,
        measure_mono_null (s := A \ singSet X) (fun _ hx ↦ hx.2) hcompl0, add_zero]
      exact hErg.prob_eq_zero_or_one (hA.inter hsing_meas).nullMeasurableSet (by rw [hAS_inv])
    have hex_pt : ∃ p ∈ singSet X, ∀ r : ℝ, 0 < r → μ (Metric.ball p r) = 1 := by
      by_contra hno; push Not at hno
      have hall : ∀ p : M, ∃ r > 0, p ∈ singSet X → μ (Metric.ball p r) ≠ 1 := fun p ↦ by
        by_cases hp : p ∈ singSet X
        · obtain ⟨r, hr, hne⟩ := hno p hp; exact ⟨r, hr, fun _ ↦ hne⟩
        · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hp h)⟩
      choose r hr_pos hr_ne1 using hall
      obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
        (isClosed_singSet hv.continuous).isCompact.elim_finite_subcover_image
          (fun p _ ↦ Metric.isOpen_ball (x := p) (ε := r p))
          (fun p hp ↦ Set.mem_biUnion hp (Metric.mem_ball_self (hr_pos p)))
      have hμ_le : μ (singSet X) ≤ ∑ p ∈ hFfin.toFinset, μ (Metric.ball p (r p)) :=
        (measure_mono (hFcov.trans fun _ hy ↦ by simpa using hy)).trans
          (measure_biUnion_finset_le _ _)
      have hsum0 : ∑ p ∈ hFfin.toFinset, μ (Metric.ball p (r p)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ (hzero_one Metric.isOpen_ball.measurableSet).resolve_right
          (hr_ne1 p (hFsub (hFfin.mem_toFinset.mp hp)))
      rw [h1, hsum0] at hμ_le; exact absurd hμ_le (by simp)
    obtain ⟨p, hpS, hp_ball⟩ := hex_pt
    have hμ_compl_p : μ {p}ᶜ = 0 := by
      have hsub : ({p}ᶜ : Set M) ⊆ ⋃ n : ℕ, (Metric.ball p (1 / ((n : ℝ) + 1)))ᶜ := fun y hy ↦ by
        have hpos : 0 < dist y p := dist_pos.mpr (by simpa using hy)
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist y p)
        refine Set.mem_iUnion.mpr ⟨n, fun hmem ↦ ?_⟩
        have hlt : 1 / ((n : ℝ) + 1) < dist y p :=
          (div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ hpos).mp (by linarith))
        linarith [Metric.mem_ball.mp hmem]
      exact measure_mono_null hsub <| measure_iUnion_null fun n ↦
        (prob_compl_eq_zero_iff Metric.isOpen_ball.measurableSet).mpr (hp_ball _ (by positivity))
    have hμ_p : μ {p} = 1 := (prob_compl_eq_zero_iff (MeasurableSet.singleton p)).mp hμ_compl_p
    refine ⟨p, hpS, Measure.ext fun S hS ↦ ?_⟩; rw [Measure.dirac_apply' p hS]
    by_cases hpE : p ∈ S
    · rw [Set.indicator_of_mem hpE, Pi.one_apply]
      exact le_antisymm prob_le_one (hμ_p ▸ measure_mono (Set.singleton_subset_iff.mpr hpE))
    · rw [Set.indicator_of_notMem hpE]
      exact measure_mono_null
        (fun _ hy ↦ by rw [mem_compl_iff, mem_singleton_iff]; rintro rfl; exact hpE hy) hμ_compl_p

/-- **Katok Covering Comparison (`e_μ(X) ≤ e^*_μ(X)`, lines 985--1008)**: for any Borel probability
measure `μ` that is ergodic for `flowOfVecField X hv 1`,
`(kolmogorovSinaiEntropy (flowOfVecField X hv 1) μ : EReal) ≤ rescaledMetricEntropyEReal X φ μ`. -/
theorem kolmogorovSinaiEntropy_time_one_le_rescaledMetricEntropyEReal
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) {μ : Measure M}
    [IsProbabilityMeasure μ] (hErg : Ergodic (flowOfVecField X hv 1) μ) :
    (MeasureTheory.kolmogorovSinaiEntropy (flowOfVecField X hv 1) μ : EReal) ≤
      rescaledMetricEntropyEReal X (flowOfVecField X hv) μ := by
  let φ := flowOfVecField X hv
  by_cases hX0 : X = 0
  · have hfix : ∀ x : M, φ 1 x = x := fun x ↦
      (flowOfVecField_eq_self_iff X hv x).mpr (by simp [hX0]) 1
    rw [Dynamics.kolmogorovSinaiEntropy_eq_zero_of_ae_eq_id (Eventually.of_forall hfix)]
    simpa using rescaledMetricEntropyEReal_nonneg X φ μ
  · have hsup_pos : 0 < supNorm X := supNorm_pos_of_ne_zero hv.continuous hX0
    set δ₀ : ℝ := 1 / 2; set δ_enn : ℝ≥0∞ := ENNReal.ofReal δ₀
    have hδ₀_mem : δ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hδ_enn_lt_one : δ_enn < 1 := ENNReal.ofReal_lt_one.mpr hδ₀_mem.2
    have hone_le_katok : ∀ (n : ℕ) (r : ℝ),
        1 ≤ MeasureTheory.katokBallMincard μ (φ 1) n r δ_enn := fun n r ↦ by
      rw [MeasureTheory.katokBallMincard_def]; refine le_iInf₂ fun S hScov ↦ ?_
      have hpos_meas : 0 < μ (⋃ x ∈ S, Dynamics.bowenBall (φ 1) n x r) :=
        (tsub_pos_of_lt hδ_enn_lt_one).trans hScov
      have hSne : S.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hpos_meas
      exact_mod_cast hSne.card_pos
    have hball_le_rescaled : ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
        MeasureTheory.katokBallMincard μ (φ 1) n (ε * supNorm X) δ_enn ≤
          rescaledMetricCoverMincard X φ μ (n : ℝ) ε δ₀ := fun n {ε} hε ↦ by
      rw [rescaledMetricCoverMincard_def]; refine le_iInf₂ fun F ⟨hFreg, hFcov⟩ ↦
        MeasureTheory.katokBallMincard_le_card (lt_of_lt_of_le hFcov (measure_mono ?_))
      refine iUnion₂_mono fun x hxF y hy ↦ Dynamics.mem_bowenBall_iff.mpr fun k hk ↦ ?_
      rw [iterate_flow_one_eq, iterate_flow_one_eq, dist_comm]
      have hk_mem : (k : ℝ) ∈ Icc (0 : ℝ) (max (n : ℝ) 0) :=
        ⟨Nat.cast_nonneg k, (Nat.cast_le.mpr hk.le).trans (le_max_left _ _)⟩
      exact ((mem_rescaledBowenBall_iff_forall hv (hFreg hxF)).mp hy (k : ℝ) hk_mem).trans_le
        (mul_le_mul_of_nonneg_left (norm_le_supNorm hv.continuous _) hε.le)
    set M_enn : ℝ≥0∞ := (rescaledMetricEntropyEReal X φ μ).toENNReal
    have hM_coe : (M_enn : EReal) = rescaledMetricEntropyEReal X φ μ :=
      EReal.coe_toENNReal (rescaledMetricEntropyEReal_nonneg X φ μ)
    have hkatok_le : ∀ ε' : ℝ, 0 < ε' →
        MeasureTheory.katokUpperScaleEntropy μ (φ 1) ε' δ_enn ≤ M_enn := fun ε' hε' ↦ by
      set ε := ε' / supNorm X
      have hε_pos : 0 < ε := div_pos hε' hsup_pos
      rw [← div_mul_cancel₀ ε' hsup_pos.ne', MeasureTheory.katokUpperScaleEntropy_def]
      refine EReal.toENNReal_le_toENNReal ((expGrowthSup_le_limsup_enatLogRate
        (fun n ↦ MeasureTheory.katokBallMincard μ (φ 1) n (ε * supNorm X) δ_enn)
        (fun t ↦ rescaledMetricCoverMincard X φ μ t ε δ₀)
        (fun n _ ↦ hone_le_katok n (ε * supNorm X))
        (fun n _ ↦ hball_le_rescaled n hε_pos)).trans ?_)
      rw [rescaledMetricEntropyEReal_def]
      exact le_iSup₂_of_le δ₀ hδ₀_mem (le_iSup₂_of_le ε (mem_Ioi.mpr hε_pos) le_rfl)
    rw [← hM_coe, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_of_tendsto (MeasureTheory.tendsto_katokUpperScaleEntropy_eq_kolmogorovSinaiEntropy
      hErg (ENNReal.ofReal_pos.mpr hδ₀_mem.1) hδ_enn_lt_one) ?_
    filter_upwards [self_mem_nhdsWithin] with ε' hε' using hkatok_le ε' hε'

end BorelErgodic

/-- **Main Theorem Item (2) (extended `EReal` form)**: `Dynamics.coverEntropy
(flowOfVecField X hv 1) Set.univ ≤ rescaledTopEntropyEReal X (flowOfVecField X hv)`. -/
theorem coverEntropy_time_one_le_rescaledTopEntropyEReal (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ ≤
      rescaledTopEntropyEReal X (flowOfVecField X hv) := by
  let φ := flowOfVecField X hv
  rcases isEmpty_or_nonempty M with hM | _
  · simp [Set.univ_eq_empty_iff.mpr hM]
  · let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
    have hf_cont : Continuous (φ 1) := φ.continuous continuous_const continuous_id
    rw [coverEntropy_eq_iSup_ergodic hf_cont]
    refine iSup_le fun μ ↦ iSup_le fun _ ↦ iSup_le fun hErg ↦ ?_
    rcases ergodic_time_one_measure_singSet_eq_zero_or_eq_dirac X hv hErg with
      hμ0 | ⟨p, hpS, rfl⟩
    · exact (kolmogorovSinaiEntropy_time_one_le_rescaledMetricEntropyEReal X hv hErg).trans
        (rescaledMetricEntropyEReal_le_rescaledTopEntropyEReal X hv μ hμ0)
    · have hae_id : ∀ᵐ x ∂(Measure.dirac p), φ 1 x = x :=
        (ae_dirac_iff (p := fun x ↦ φ 1 x = x)
          (isClosed_eq hf_cont continuous_id).measurableSet).mpr
          ((flowOfVecField_eq_self_iff X hv p).mpr (mem_singSet_iff.mp hpS) 1)
      rw [Dynamics.kolmogorovSinaiEntropy_eq_zero_of_ae_eq_id hae_id]
      simpa using rescaledTopEntropyEReal_nonneg X φ

variable [IsRiemannianManifold I M]

/-- Finiteness of `Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ` on a closed Riemannian
manifold `M`. -/
theorem coverEntropy_time_one_lt_top (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ < ⊤ :=
  lt_of_le_of_lt (coverEntropy_time_one_le_rescaledTopEntropyEReal X hv)
    (rescaledTopEntropyEReal_lt_top X hv)

/-- **Main Theorem Item (2)**: `topologicalEntropy X hv ≤ rescaledTopEntropy X hv` for every $C^1$
vector field `X` on a closed Riemannian manifold `M`. -/
theorem topologicalEntropy_le_rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    topologicalEntropy X hv ≤ rescaledTopEntropy X hv := by
  let φ := flowOfVecField X hv
  rcases isEmpty_or_nonempty M with hM | _
  · simp [topologicalEntropy_def, Set.univ_eq_empty_iff.mpr hM, rescaledTopEntropy_nonneg X hv]
  · rw [topologicalEntropy_def, rescaledTopEntropy_def]
    exact EReal.toReal_le_toReal (coverEntropy_time_one_le_rescaledTopEntropyEReal X hv)
      (lt_of_lt_of_le EReal.bot_lt_zero (Dynamics.coverEntropy_nonneg (φ 1) Set.univ_nonempty)).ne'
      (rescaledTopEntropyEReal_lt_top X hv).ne

/-- **Main Theorem Item (3)**: if `X` is a nonsingular $C^1$ vector field (`singSet X = ∅`) on a
closed Riemannian manifold `M`, then `topologicalEntropy X hv = rescaledTopEntropy X hv`. -/
theorem topologicalEntropy_eq_rescaledTopEntropy_of_singSet_eq_empty
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hsing : singSet X = ∅) : topologicalEntropy X hv = rescaledTopEntropy X hv := by
  let φ := flowOfVecField X hv
  refine le_antisymm (topologicalEntropy_le_rescaledTopEntropy X hv) ?_
  rcases isEmpty_or_nonempty M with hM | _
  · have hspan0 : ∀ t ε : ℝ, rescaledSpanMincard X φ t ε = 0 := fun t ε ↦ nonpos_iff_eq_zero.mp <|
      by simpa using rescaledSpanMincard_le_card (F := ∅)
          (by simp [isRescaledSpanning_iff, Set.eq_empty_of_isEmpty (levelSet X ε)])
    have hereal0 : rescaledTopEntropyEReal X φ = 0 :=
      le_antisymm (by simp [rescaledTopEntropyEReal_def, rescaledTopEntropyScale_def, hspan0])
        (rescaledTopEntropyEReal_nonneg X φ)
    rw [rescaledTopEntropy_def, hereal0, EReal.toReal_zero]; exact topologicalEntropy_nonneg X hv
  · have huniv_reg : (Set.univ : Set M) ⊆ regSet X := by
      rw [regSet_eq_compl_singSet, hsing, compl_empty]
    obtain ⟨m, hm_pos, hm_lev⟩ :=
      exists_pos_forall_lt_levelSet_of_isCompact hv isCompact_univ huniv_reg
    have hm_norm : ∀ z : M, m ≤ ‖X z‖ := fun z ↦ mem_levelSet_iff.mp (hm_lev m le_rfl (mem_univ z))
    have hcard_le : ∀ (t : ℝ) {ε : ℝ}, 0 < ε →
        rescaledSpanMincard X φ t ε ≤ flowSpanMincard φ t (m * ε) := fun t {ε} hε ↦ by
      rw [flowSpanMincard_def]; refine le_iInf₂ fun F hF ↦ rescaledSpanMincard_le_card ?_
      rw [Dynamics.isFlowSpanning_iff] at hF; rw [isRescaledSpanning_iff]
      refine ⟨(Set.subset_univ _).trans huniv_reg, fun y _ ↦ ?_⟩
      obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ y))
      refine Set.mem_iUnion₂.mpr ⟨x, hxF,
        (mem_rescaledBowenBall_iff_forall hv (huniv_reg (Set.mem_univ x))).mpr fun s hs ↦ ?_⟩
      calc dist (φ s x) (φ s y) ≤ Dynamics.flowBowenDist φ t x y :=
            Dynamics.dist_le_flowBowenDist φ hs x y
        _ < m * ε := hyx
        _ = ε * m := mul_comm m ε
        _ ≤ ε * ‖X (φ s x)‖ := mul_le_mul_of_nonneg_left (hm_norm (φ s x)) hε.le
    have hereal_le : rescaledTopEntropyEReal X φ ≤ Dynamics.coverEntropy (φ 1) Set.univ := by
      rw [coverEntropy_time_one_eq_flowBowenSpan X hv, rescaledTopEntropyEReal_def]
      refine iSup₂_le fun ε hε ↦ ?_; have hε_pos : 0 < ε := hε; rw [flowTopEntropyEReal_def]
      refine le_iSup₂_of_le (m * ε) (mem_Ioi.mpr (mul_pos hm_pos hε_pos)) ?_
      rw [rescaledTopEntropyScale_def, flowTopEntropyScale_def]; refine Filter.limsup_le_limsup ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact enatLogRate_mono_left ht (hcard_le t hε_pos)
    rw [rescaledTopEntropy_def, topologicalEntropy_def]
    exact EReal.toReal_le_toReal hereal_le
      (lt_of_lt_of_le EReal.bot_lt_zero (rescaledTopEntropyEReal_nonneg X φ)).ne'
      (coverEntropy_time_one_lt_top X hv).ne

end ClosedManifoldEntropyBounds

/-! ### Rescaled Topological Conjugacy Invariance (Main Theorem Item (5)) -/

section RescaledConjugacy

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {N : Type*} [MetricSpace N] [ChartedSpace H₁ N] [RiemannianBundle (fun y : N ↦ TangentSpace I₁ y)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M : Type*} [MetricSpace M] [ChartedSpace H₂ M] [RiemannianBundle (fun x : M ↦ TangentSpace I₂ x)]

/-- Every rescaled continuous map `h : N → M` is continuous at every `y ∈ regSet Y`. -/
theorem IsRescaledContinuous.continuousAt_of_mem_regSet
    {Y : (y : N) → TangentSpace I₁ y} {X : (x : M) → TangentSpace I₂ x} {h : N → M}
    (hh : IsRescaledContinuous Y X h) {y : N} (hy : y ∈ regSet Y) : ContinuousAt h y := by
  rw [Metric.continuousAt_iff]; intro r hr
  have hy_pos : 0 < ‖Y y‖ := norm_pos_iff.mpr ((mem_regSet_iff (X := Y)).mp hy)
  by_cases hX0 : X (h y) = 0
  · obtain ⟨δ, hδ_pos, hδ⟩ := (isRescaledContinuous_iff.mp hh) 1 zero_lt_one
    refine ⟨δ * ‖Y y‖, mul_pos hδ_pos hy_pos, fun y' hy' ↦ ?_⟩
    rw [dist_comm] at hy' ⊢; have h0 := hδ y y' hy'.le
    rw [hX0, norm_zero, mul_zero] at h0; exact lt_of_le_of_lt h0 hr
  · have hx_pos : 0 < ‖X (h y)‖ := norm_pos_iff.mpr hX0
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (isRescaledContinuous_iff.mp hh) (r / (2 * ‖X (h y)‖)) (by positivity)
    refine ⟨δ * ‖Y y‖, mul_pos hδ_pos hy_pos, fun y' hy' ↦ ?_⟩; rw [dist_comm] at hy' ⊢
    calc dist (h y) (h y') ≤ (r / (2 * ‖X (h y)‖)) * ‖X (h y)‖ := hδ y y' hy'.le
      _ < r := by rw [show (r / (2 * ‖X (h y)‖)) * ‖X (h y)‖ = r / 2 by field_simp]; linarith

/-- Every rescaled continuous map `h : N → M` is continuous on the regular locus `regSet Y`. -/
theorem IsRescaledContinuous.continuousOn_regSet
    {Y : (y : N) → TangentSpace I₁ y} {X : (x : M) → TangentSpace I₂ x} {h : N → M}
    (hh : IsRescaledContinuous Y X h) : ContinuousOn h (regSet Y) :=
  fun _ hy ↦ (hh.continuousAt_of_mem_regSet hy).continuousWithinAt

/-- Symmetry of `IsRescaledHomeomorph`. -/
theorem IsRescaledHomeomorph.symm
    {Y : (y : N) → TangentSpace I₁ y} {X : (x : M) → TangentSpace I₂ x} {h : N ≃ M}
    (hh : IsRescaledHomeomorph Y X h) : IsRescaledHomeomorph X Y h.symm := by
  rw [isRescaledHomeomorph_iff] at hh ⊢; exact ⟨hh.2, hh.1⟩

variable [CompleteSpace E₁] [IsManifold I₁ 1 N] [BoundarylessManifold I₁ N] [CompactSpace N]
  [CompleteSpace E₂] [IsManifold I₂ 1 M] [BoundarylessManifold I₂ M] [CompactSpace M]
  {Y : (y : N) → TangentSpace I₁ y}
  {hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N))}
  {X : (x : M) → TangentSpace I₂ x}
  {hX : ContMDiff I₂ I₂.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I₂ M))}
  {h : N ≃ M}

/-- Symmetry of `IsRescaledConj`. -/
theorem IsRescaledConj.symm (hconj : IsRescaledConj Y hY X hX h) :
    IsRescaledConj X hX Y hY h.symm := by
  rw [isRescaledConj_iff] at hconj ⊢; refine ⟨hconj.1.symm, fun t x ↦ ?_⟩
  have h1 := congrArg h.symm (hconj.2 t (h.symm x))
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1; exact h1.symm

/-- A rescaled topological conjugacy preserves singularities (`h y ∈ singSet X ↔ y ∈ singSet Y`). -/
lemma IsRescaledConj.mem_singSet_iff (hconj : IsRescaledConj Y hY X hX h) (y : N) :
    h y ∈ singSet X ↔ y ∈ singSet Y := by
  rw [Papers.arxiv_2506_02383.mem_singSet_iff, Papers.arxiv_2506_02383.mem_singSet_iff,
    ← flowOfVecField_eq_self_iff X hX (h y), ← flowOfVecField_eq_self_iff Y hY y]
  exact forall_congr' fun t ↦ by rw [(isRescaledConj_iff.mp hconj).2 t y, h.injective.eq_iff]

/-- A rescaled topological conjugacy preserves regular points (`h y ∈ regSet X ↔ y ∈ regSet Y`). -/
lemma IsRescaledConj.mem_regSet_iff (hconj : IsRescaledConj Y hY X hX h) (y : N) :
    h y ∈ regSet X ↔ y ∈ regSet Y := by
  simp only [regSet_eq_compl_singSet, Set.mem_compl_iff, hconj.mem_singSet_iff]

/-- A rescaled topological conjugacy maps `singSet Y` onto `singSet X`. -/
theorem IsRescaledConj.image_singSet (hconj : IsRescaledConj Y hY X hX h) :
    h '' singSet Y = singSet X := by
  ext x; refine ⟨?_, fun hx ↦ ⟨h.symm x, ?_, h.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩; exact (hconj.mem_singSet_iff y).mpr hy
  · exact (hconj.mem_singSet_iff (h.symm x)).mp (by rwa [h.apply_symm_apply])

/-- A rescaled topological conjugacy maps `regSet Y` onto `regSet X` (`h(N^*) = M^*`). -/
theorem IsRescaledConj.image_regSet (hconj : IsRescaledConj Y hY X hX h) :
    h '' regSet Y = regSet X := by
  ext x; refine ⟨?_, fun hx ↦ ⟨h.symm x, ?_, h.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩; exact (hconj.mem_regSet_iff y).mpr hy
  · exact (hconj.mem_regSet_iff (h.symm x)).mp (by rwa [h.apply_symm_apply])

/-- A rescaled topological conjugacy `h : N ≃ M` is continuous on the regular locus `regSet Y`. -/
theorem IsRescaledConj.continuousOn_regSet (hconj : IsRescaledConj Y hY X hX h) :
    ContinuousOn h (regSet Y) :=
  (isRescaledHomeomorph_iff.mp (isRescaledConj_iff.mp hconj).1).1.continuousOn_regSet

variable [IsContinuousRiemannianBundle E₁ (fun y : N ↦ TangentSpace I₁ y)]
  [IsContinuousRiemannianBundle E₂ (fun x : M ↦ TangentSpace I₂ x)]

private lemma rescaledTopEntropyEReal_le_of_isRescaledConj (hconj : IsRescaledConj Y hY X hX h) :
    rescaledTopEntropyEReal X (flowOfVecField X hX) ≤
      rescaledTopEntropyEReal Y (flowOfVecField Y hY) := by
  classical
  let ψ := flowOfVecField Y hY; let φ := flowOfVecField X hX
  rw [rescaledTopEntropyEReal_eq_iSup_compact X hX]; refine iSup₂_le fun K ⟨hK, hKreg⟩ ↦ ?_
  set K_N : Set N := h.symm '' K
  have hK_N_comp : IsCompact K_N :=
    hK.image_of_continuousOn (hconj.symm.continuousOn_regSet.mono hKreg)
  have hK_N_reg : K_N ⊆ regSet Y := (Set.image_mono hKreg).trans hconj.symm.image_regSet.subset
  rw [rescaledTopEntropyOnEReal_def]; refine iSup₂_le fun ε hε ↦ ?_
  have hε_pos : 0 < ε := hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (isRescaledContinuous_iff.mp (isRescaledHomeomorph_iff.mp (isRescaledConj_iff.mp hconj).1).1)
      (ε / 2) (half_pos hε_pos)
  have hcard_le : ∀ t : ℝ,
      rescaledSpanMincardOn X φ t ε K ≤ rescaledSpanMincardOn Y ψ t δ K_N := fun t ↦ by
    rw [rescaledSpanMincardOn_def Y ψ t δ K_N]; refine le_iInf₂ fun F hF ↦ ?_
    rw [isRescaledSpanningOn_iff] at hF
    refine (rescaledSpanMincardOn_le_card (F := F.image h) ?_).trans
      (Nat.cast_le.mpr Finset.card_image_le)
    rw [isRescaledSpanningOn_iff]
    refine ⟨by rw [Finset.coe_image]; exact (Set.image_mono hF.1).trans hconj.image_regSet.subset,
      fun x' hx'K ↦ ?_⟩
    obtain ⟨y, hyF, hy'_ball⟩ := Set.mem_iUnion₂.mp (hF.2 ⟨x', hx'K, rfl⟩)
    have hy_reg : y ∈ regSet Y := hF.1 hyF
    have hhy_reg : h y ∈ regSet X := (hconj.mem_regSet_iff y).mpr hy_reg
    refine Set.mem_iUnion₂.mpr ⟨h y, Finset.mem_image_of_mem h hyF,
      (mem_rescaledBowenBall_iff_forall hX hhy_reg).mpr fun s hs ↦ ?_⟩
    have hy'_dist := (mem_rescaledBowenBall_iff_forall hY hy_reg).mp hy'_ball s hs
    have hflow_inter := (isRescaledConj_iff.mp hconj).2
    calc dist (φ s (h y)) (φ s x') = dist (φ s (h y)) (φ s (h (h.symm x'))) := by
            rw [h.apply_symm_apply]
      _ = dist (h (ψ s y)) (h (ψ s (h.symm x'))) := by
            rw [hflow_inter s y, hflow_inter s (h.symm x')]
      _ ≤ (ε / 2) * ‖X (φ s (h y))‖ := by
            rw [hflow_inter s y]; exact hδ (ψ s y) (ψ s (h.symm x')) hy'_dist.le
      _ < ε * ‖X (φ s (h y))‖ :=
          mul_lt_mul_of_pos_right (half_lt_self hε_pos) (norm_flowOfVecField_pos X hX hhy_reg s)
  calc rescaledTopEntropyOnScale X φ ε K ≤ rescaledTopEntropyOnScale Y ψ δ K_N := by
          rw [rescaledTopEntropyOnScale_def, rescaledTopEntropyOnScale_def]
          refine Filter.limsup_le_limsup ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          exact enatLogRate_mono_left ht (hcard_le t)
    _ ≤ rescaledTopEntropyOnEReal Y ψ K_N := by
          rw [rescaledTopEntropyOnEReal_def]
          exact le_iSup₂ (f := fun r (_ : r ∈ Set.Ioi (0 : ℝ)) ↦
            rescaledTopEntropyOnScale Y ψ r K_N) δ (mem_Ioi.mpr hδ_pos)
    _ ≤ rescaledTopEntropyEReal Y ψ := by
          rw [rescaledTopEntropyEReal_eq_iSup_compact Y hY]
          exact le_iSup₂ (f := fun S (_ : IsCompact S ∧ S ⊆ regSet Y) ↦
            rescaledTopEntropyOnEReal Y ψ S) K_N ⟨hK_N_comp, hK_N_reg⟩

/-- **Main Theorem Item (5) (extended `EReal` form)**: rescaled topologically conjugate $C^1$
vector fields on closed manifolds have equal extended rescaled topological entropy. -/
theorem IsRescaledConj.rescaledTopEntropyEReal_eq (hconj : IsRescaledConj Y hY X hX h) :
    rescaledTopEntropyEReal X (flowOfVecField X hX) =
      rescaledTopEntropyEReal Y (flowOfVecField Y hY) :=
  le_antisymm (rescaledTopEntropyEReal_le_of_isRescaledConj hconj)
    (rescaledTopEntropyEReal_le_of_isRescaledConj hconj.symm)

/-- **Main Theorem Item (5)**: rescaled topologically conjugate $C^1$ vector fields on closed
manifolds have equal rescaled topological entropy (`rescaledTopEntropy X hX =
rescaledTopEntropy Y hY`). -/
theorem IsRescaledConj.rescaledTopEntropy_eq (hconj : IsRescaledConj Y hY X hX h) :
    rescaledTopEntropy X hX = rescaledTopEntropy Y hY := by
  rw [rescaledTopEntropy_def, rescaledTopEntropy_def, hconj.rescaledTopEntropyEReal_eq]

end RescaledConjugacy

end

end Papers.arxiv_2506_02383
