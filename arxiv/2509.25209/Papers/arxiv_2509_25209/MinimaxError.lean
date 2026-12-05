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

public import Papers.arxiv_2509_25209.CubeMeasure
public import Papers.arxiv_2509_25209.GeneralMinimax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Minimax Global Worst-Case Error Estimates on the Unit Cube

This module formalizes the exact `ℓ_∞` unit-cube minimax estimates from Section 4 (Equation (13),
Theorem 7, lines 1211–1293) of Simon Foucart, *"Learning the
Maximum of a Hölder Function from Inexact Data"* (`arXiv:2509.25209v1`), building on
`Papers.arxiv_2509_25209.GeneralMinimax` and `Papers.arxiv_2509_25209.CubeMeasure` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2509_25209.cubeVoronoiCell`,
  `Papers.arxiv_2509_25209.lpNorm_rpow_eq_sum_voronoi_layercake`: tie-broken Voronoi cells on
  `[-1, 1]^d` and the Voronoi layer-cake identity (Equation (13)) for
  `‖u_{0,ε}‖_{L_p(X)}^p`.
* `Papers.arxiv_2509_25209.thmXCube`, `Papers.arxiv_2509_25209.thmXCube_pOne_alphaOne`,
  `Papers.arxiv_2509_25209.thmXCube_witness`: exact minimax `L_p` lower bound on `[-1, 1]^d`
  under uniform noise `ε_m = ε₀` and `p ∈ [1, ∞)`, with equality achieved by regular grid centers
  when `M = N^d`, the closed-form noiseless bound `(d / (d + α * p))^{1/p} * M^{-α/d}` when
  `ε₀ = 0`, the explicit `p = 1, α = 1` specialization `ε₀ + (d / (d + 1)) * M^{-1/d}`, and a
  non-degenerate joint-hypothesis witness on `d = 2`, `M = 4 = 2^2`, `α = 1 / 2`, `ε₀ = 1 / 8`,
  `p = 2`.

## Source correspondence

* `OR_Max_final.tex` (`arXiv:2509.25209v1`): Section 4
  (lines 1211–1293), Equation (13), and Theorem 7.

## Formalization notes

* None.
-/

public section

open Filter Set Metric MeasureTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2509_25209

section CubeVoronoi

/-- Tie-broken Voronoi cell `Ṽ_m` on `Metric.closedBall (0 : E) 1` where `m` is the smallest index
minimizing `dist x (sites m)`. -/
def cubeVoronoiCell {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (sites : Fin M → E) (m : Fin M) : Set E :=
  Metric.closedBall (0 : E) 1 ∩
    { x | (∀ n < m, dist x (sites m) < dist x (sites n)) ∧
          (∀ n > m, dist x (sites m) ≤ dist x (sites n)) }

/-- Membership characterization for the tie-broken Voronoi cell `cubeVoronoiCell`. -/
theorem mem_cubeVoronoiCell_iff {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (sites : Fin M → E) (m : Fin M) (x : E) :
    x ∈ cubeVoronoiCell sites m ↔
      x ∈ Metric.closedBall (0 : E) 1 ∧
      (∀ n < m, dist x (sites m) < dist x (sites n)) ∧
      (∀ n > m, dist x (sites m) ≤ dist x (sites n)) :=
  Iff.rfl

private lemma cubeVoronoiCell_measurableSet {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {M : ℕ}
    (sites : Fin M → E) (m : Fin M) :
    MeasurableSet (cubeVoronoiCell sites m) := by
  have hlt : MeasurableSet {x : E | ∀ n < m, dist x (sites m) < dist x (sites n)} := by
    rw [show {x : E | ∀ n < m, dist x (sites m) < dist x (sites n)} =
        ⋂ (n : Fin M) (_ : n < m), {x : E | dist x (sites m) < dist x (sites n)} by ext x; simp]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet
  have hle : MeasurableSet {x : E | ∀ n > m, dist x (sites m) ≤ dist x (sites n)} := by
    rw [show {x : E | ∀ n > m, dist x (sites m) ≤ dist x (sites n)} =
        ⋂ (n : Fin M) (_ : n > m), {x : E | dist x (sites m) ≤ dist x (sites n)} by ext x; simp]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      (isClosed_le (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).measurableSet
  exact measurableSet_closedBall.inter (hlt.inter hle)

private lemma cubeVoronoiCell_pairwiseDisjoint {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (sites : Fin M → E) :
    Pairwise fun m₁ m₂ ↦ Disjoint (cubeVoronoiCell sites m₁) (cubeVoronoiCell sites m₂) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · linarith [hx₁.2.2 m₂ hlt, hx₂.2.1 m₁ hlt]
  · exact hne rfl
  · linarith [hx₂.2.2 m₁ hgt, hx₁.2.1 m₂ hgt]

private lemma cubeVoronoiCell_iUnion {E : Type*} [NormedAddCommGroup E] {M : ℕ} [NeZero M]
    (sites : Fin M → E) :
    (⋃ m : Fin M, cubeVoronoiCell sites m) = Metric.closedBall (0 : E) 1 := by
  ext x
  simp only [mem_iUnion, cubeVoronoiCell, mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  obtain ⟨m₀, _, hm₀⟩ :=
    Finset.exists_min_image Finset.univ (fun k : Fin M ↦ dist x (sites k)) Finset.univ_nonempty
  let S_min := Finset.univ.filter (fun k : Fin M ↦ dist x (sites k) = dist x (sites m₀))
  have hS_ne : S_min.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, rfl⟩⟩
  let m := S_min.min' hS_ne
  have hm_mem : dist x (sites m) = dist x (sites m₀) :=
    (Finset.mem_filter.mp (Finset.min'_mem S_min hS_ne)).2
  refine ⟨m, hx, fun n hnm ↦ ?_, fun n hmn ↦ hm_mem.le.trans (hm₀ n (Finset.mem_univ n))⟩
  have hle : dist x (sites m) ≤ dist x (sites n) := hm_mem.le.trans (hm₀ n (Finset.mem_univ n))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  exact not_lt_of_ge (Finset.min'_le S_min n
    (Finset.mem_filter.mpr ⟨Finset.mem_univ n, heq.symm.trans hm_mem⟩)) hnm

private lemma sum_unitBallMeasure_real_cubeVoronoiCell (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : ℕ} [NeZero M] (sites : Fin M → E) :
    ∑ m : Fin M, (unitBallMeasure E).real (cubeVoronoiCell sites m) = 1 := by
  have hsum : (unitBallMeasure E) (⋃ m : Fin M, cubeVoronoiCell sites m) =
      ∑ m : Fin M, (unitBallMeasure E) (cubeVoronoiCell sites m) := by
    rw [measure_iUnion (cubeVoronoiCell_pairwiseDisjoint sites)
      (cubeVoronoiCell_measurableSet sites), tsum_fintype]
  rw [cubeVoronoiCell_iUnion, unitBallMeasure_closedBall_unit] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_one, ENNReal.toReal_sum fun m _ ↦ measure_ne_top _ _] at hreal
  exact hreal.symm

private lemma zeroDataUpperFun_eq_on_cubeVoronoiCell {E : Type*} [NormedAddCommGroup E]
    {M : ℕ} [NeZero M] (sites : Fin M → E) (α : ℝ≥0) (ε₀ : ℝ≥0) {m : Fin M} {x : E}
    (hx : x ∈ cubeVoronoiCell sites m) :
    zeroDataUpperFun sites α (fun _ ↦ ε₀) x = (ε₀ : ℝ) + dist x (sites m) ^ (α : ℝ) := by
  rw [zeroDataUpperFun_def]
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ m)) ?_
  refine Finset.le_inf' Finset.univ_nonempty _ fun n _ ↦ ?_
  have hdist : dist x (sites m) ≤ dist x (sites n) := by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact (hx.2.1 n hlt).le
    · exact le_rfl
    · exact hx.2.2 n hgt
  gcongr

private lemma rpow_lt_iff_lt_rpow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    x ^ z < y ↔ x < y ^ (1 / z) := by
  conv_lhs => rw [← Real.rpow_one y, ← one_div_mul_cancel hz.ne', Real.rpow_mul hy]
  exact Real.rpow_lt_rpow_iff hx (Real.rpow_nonneg hy _) hz

private lemma lt_rpow_iff_rpow_lt {y x z : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (hz : 0 < z) :
    y < x ^ z ↔ y ^ (1 / z) < x := by
  conv_lhs => rw [← Real.rpow_one y, ← one_div_mul_cancel hz.ne', Real.rpow_mul hy]
  exact Real.rpow_lt_rpow_iff (Real.rpow_nonneg hy _) hx hz

private lemma voronoi_layercake_cell {d M : ℕ} [NeZero M] {α : ℝ≥0} (hα0 : 0 < α)
    (ε₀ : ℝ≥0) {p : ℝ} (hp : 0 < p) (sites : Fin M → (Fin d → ℝ)) (m : Fin M) :
    let μ := unitBallMeasure (Fin d → ℝ)
    let φ : ℝ → ℝ := fun t ↦ μ.real (cubeVoronoiCell sites m \
      Metric.closedBall (sites m) ((t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)))
    IntegrableOn φ (Set.Ioi ((ε₀ : ℝ) ^ p)) ∧
      ∫ x in cubeVoronoiCell sites m,
        zeroDataUpperFun sites α (fun _ ↦ ε₀) x ^ p ∂μ =
        (ε₀ : ℝ) ^ p * μ.real (cubeVoronoiCell sites m) +
          ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ t := by
  intro μ φ
  let E := Fin d → ℝ
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (unitBallMeasure E))
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
  have hεp_nonneg : 0 ≤ (ε₀ : ℝ) ^ p := Real.rpow_nonneg ε₀.coe_nonneg p
  let gm : E → ℝ := fun x ↦ ((ε₀ : ℝ) + dist x (sites m) ^ (α : ℝ)) ^ p
  have hgm_cont : Continuous gm :=
    (continuous_const.add ((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr α.coe_nonneg)).rpow_const fun _ ↦ Or.inr hp.le
  have hgm_nonneg : ∀ x, 0 ≤ gm x := fun x ↦
    Real.rpow_nonneg (add_nonneg ε₀.coe_nonneg (Real.rpow_nonneg dist_nonneg _)) p
  have heq_on : ∫ x in cubeVoronoiCell sites m,
      zeroDataUpperFun sites α (fun _ ↦ ε₀) x ^ p ∂μ =
      ∫ x in cubeVoronoiCell sites m, gm x ∂μ := by
    refine setIntegral_congr_fun (cubeVoronoiCell_measurableSet sites m) fun x hx ↦ ?_
    dsimp [gm]; rw [zeroDataUpperFun_eq_on_cubeVoronoiCell sites α ε₀ hx]
  have hgm_int : Integrable gm (μ.restrict (cubeVoronoiCell sites m)) :=
    (integrable_of_continuous_unitBallMeasure hgm_cont).integrableOn
  let g_t : ℝ → ℝ := fun t ↦ (μ.restrict (cubeVoronoiCell sites m)).real {x | t < gm x}
  have hlayer : ∫ x in cubeVoronoiCell sites m, gm x ∂μ = ∫ t in Set.Ioi (0 : ℝ), g_t t :=
    hgm_int.integral_eq_integral_meas_lt (Eventually.of_forall hgm_nonneg)
  have hanti : Antitone g_t := fun _ _ hab ↦ measureReal_mono fun _ hx ↦ lt_of_le_of_lt hab hx
  have hint_Ioi : IntegrableOn g_t (Set.Ioi (0 : ℝ)) := by
    refine ⟨hanti.measurable.aestronglyMeasurable, ?_⟩
    have hlt := hgm_int.lintegral_lt_top
    rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hgm_nonneg)
      hgm_int.aemeasurable] at hlt
    dsimp [HasFiniteIntegral, g_t]
    simpa [Real.eNorm_ofReal_of_nonneg measureReal_nonneg, measureReal_def] using hlt
  have hagree : ∀ t ∈ Set.Ioi ((ε₀ : ℝ) ^ p), g_t t = φ t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hεp_nonneg ht
    have hdiff_pos : 0 < t ^ ((1 : ℝ) / p) - (ε₀ : ℝ) :=
      sub_pos.mpr ((rpow_lt_iff_lt_rpow ε₀.coe_nonneg ht0.le hp).mp ht)
    have hset : {x | t < gm x} =
        (Metric.closedBall (sites m) ((t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)))ᶜ := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
      dsimp [gm]
      rw [lt_rpow_iff_rpow_lt ht0.le (by positivity) hp, add_comm, ← sub_lt_iff_lt_add,
        lt_rpow_iff_rpow_lt hdiff_pos.le dist_nonneg hα_pos]
    dsimp [g_t, φ]
    rw [hset, measureReal_restrict_apply measurableSet_closedBall.compl, ← Set.sdiff_eq_compl_inter]
  have hint_tail : IntegrableOn φ (Set.Ioi ((ε₀ : ℝ) ^ p)) :=
    (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hεp_nonneg)).congr_fun hagree measurableSet_Ioi
  have hint_eq : ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), g_t t = ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ t :=
    setIntegral_congr_fun measurableSet_Ioi hagree
  have hsplit_Ioi : ∫ t in Set.Ioi (0 : ℝ), g_t t =
      (∫ t in Set.Ioc (0 : ℝ) ((ε₀ : ℝ) ^ p), g_t t) +
        ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), g_t t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hεp_nonneg]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hεp_nonneg))
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) ((ε₀ : ℝ) ^ p), g_t t =
      (ε₀ : ℝ) ^ p * μ.real (cubeVoronoiCell sites m) := by
    rcases eq_or_lt_of_le hεp_nonneg with h0 | hpos
    · rw [← h0, Set.Ioc_self, setIntegral_empty, zero_mul]
    · have hae_eq : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) ((ε₀ : ℝ) ^ p))),
          g_t t = μ.real (cubeVoronoiCell sites m) := by
        have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) ((ε₀ : ℝ) ^ p))),
            t ≠ (ε₀ : ℝ) ^ p :=
          ae_iff.mpr (measure_mono_null (fun t ht ↦ by simpa using ht) (measure_singleton _))
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht hne_t
        have hsub_all : ∀ x, t < gm x := fun x ↦ lt_of_lt_of_le (lt_of_le_of_ne ht.2 hne_t)
          (Real.rpow_le_rpow ε₀.coe_nonneg
            (le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _)) hp.le)
        have hset : {x | t < gm x} = Set.univ := Set.eq_univ_of_forall hsub_all
        dsimp [g_t]
        rw [hset, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
      rw [integral_congr_ae hae_eq, setIntegral_const, Real.volume_real_Ioc_of_le hpos.le,
        sub_zero, smul_eq_mul]
  refine ⟨hint_tail, ?_⟩
  rw [heq_on, hlayer, hsplit_Ioi, hpart1, hint_eq]

/-- Voronoi layer-cake identity (Equation (13), `OR_Max_final.tex`, lines 1245–1254) for
`‖u_{0,ε}‖_{L_p(X)}^p` on `X = [-1, 1]^d` under uniform noise `ε_m = ε₀`: splits into the
constant `ε₀^p` contribution on `(0, ε₀^p]` (where `{x ∈ Ṽ_m : u_{0,ε}(x)^p > t} = Ṽ_m`) and
the sum over Voronoi cells `Ṽ_m` of `∫_{ε₀^p}^∞ μ(Ṽ_m \ B(x^{(m)}, (t^{1/p} - ε₀)^{1/α})) dt`
on `(ε₀^p, ∞)` where `t^{1/p} - ε₀ > 0`. -/
theorem lpNorm_rpow_eq_sum_voronoi_layercake {d M : ℕ} [NeZero M] {α : ℝ≥0} (hα0 : 0 < α)
    (ε₀ : ℝ≥0) {p : ℝ} (hp : 0 < p) (sites : Fin M → (Fin d → ℝ)) :
    MeasureTheory.lpNorm (zeroDataUpperFun sites α (fun _ ↦ ε₀))
      (ENNReal.ofReal p) (unitBallMeasure (Fin d → ℝ)) ^ p =
      (ε₀ : ℝ) ^ p + ∑ m : Fin M, ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p),
        (unitBallMeasure (Fin d → ℝ)).real
          (cubeVoronoiCell sites m \
            Metric.closedBall (sites m) ((t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α))) := by
  let E := Fin d → ℝ
  set μ := unitBallMeasure E
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (unitBallMeasure E))
  rw [lpNorm_rpow_unitBallMeasure_eq_integral
    (continuous_zeroDataUpperFun sites α (fun _ ↦ ε₀))
    (zeroDataUpperFun_nonneg sites α (fun _ ↦ ε₀)) hp]
  let f : E → ℝ := fun x ↦ zeroDataUpperFun sites α (fun _ ↦ ε₀) x ^ p
  have hf_int : Integrable f μ := integrable_of_continuous_unitBallMeasure
    ((continuous_zeroDataUpperFun sites α (fun _ ↦ ε₀)).rpow_const fun _ ↦ Or.inr hp.le)
  have hpart : ∫ x, f x ∂μ = ∑ m : Fin M, ∫ x in cubeVoronoiCell sites m, f x ∂μ := by
    have huniv : ∫ x, f x ∂μ = ∫ x in Metric.closedBall (0 : E) 1, f x ∂μ := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [ae_mem_closedBall_unitBallMeasure E] with x hx hnot
      exact absurd hx hnot
    rw [huniv, ← cubeVoronoiCell_iUnion sites]
    exact integral_iUnion_fintype (cubeVoronoiCell_measurableSet sites)
      (cubeVoronoiCell_pairwiseDisjoint sites) (fun _ ↦ hf_int.integrableOn)
  rw [hpart, Finset.sum_congr rfl fun m _ ↦ (voronoi_layercake_cell hα0 ε₀ hp sites m).2,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_unitBallMeasure_real_cubeVoronoiCell, mul_one]

end CubeVoronoi

section CubeMinimax

private lemma thmXCube_lower {d M : ℕ} [NeZero M] {α : ℝ≥0} (hα0 : 0 < α)
    (ε₀ : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) (sites : Fin M → (Fin d → ℝ)) :
    let τ := ((ε₀ : ℝ) + 1 / (M : ℝ) ^ ((α : ℝ) / d)) ^ p
    τ - (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
        (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) ≤
      MeasureTheory.lpNorm (zeroDataUpperFun sites α (fun _ ↦ ε₀))
        (ENNReal.ofReal p) (unitBallMeasure (Fin d → ℝ)) ^ p := by
  classical
  intro τ
  let E := Fin d → ℝ
  set μ := unitBallMeasure E
  have hd_eq : Module.finrank ℝ E = d := Module.finrank_fin_fun ℝ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hB_pos : 0 < 1 / (M : ℝ) ^ ((α : ℝ) / d) := by positivity
  have hεp_lt_τ : (ε₀ : ℝ) ^ p < τ := Real.rpow_lt_rpow ε₀.coe_nonneg (by linarith) hp_pos
  rw [lpNorm_rpow_eq_sum_voronoi_layercake hα0 ε₀ hp_pos sites]
  let φ : Fin M → ℝ → ℝ := fun m t ↦ μ.real (cubeVoronoiCell sites m \
    Metric.closedBall (sites m) ((t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)))
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α))
      volume ((ε₀ : ℝ) ^ p) τ :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).sub
      continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
      |>.intervalIntegrable_of_Icc hεp_lt_τ.le
  have hcell_bound : ∀ m : Fin M,
      (τ - (ε₀ : ℝ) ^ p) * μ.real (cubeVoronoiCell sites m) -
        ∫ t in ((ε₀ : ℝ) ^ p)..τ, (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) ≤
        ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ m t := by
    intro m
    have hint_m : IntegrableOn (φ m) (Set.Ioi ((ε₀ : ℝ) ^ p)) :=
      (voronoi_layercake_cell hα0 ε₀ hp_pos sites m).1
    have hIoc_le : ∫ t in ((ε₀ : ℝ) ^ p)..τ, φ m t ≤
        ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ m t := by
      rw [intervalIntegral.integral_of_le hεp_lt_τ.le]
      exact setIntegral_mono_set hint_m (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        Ioc_subset_Ioi_self.eventuallySubset
    have htail2 : ∀ t ∈ Set.Ioc ((ε₀ : ℝ) ^ p) τ,
        μ.real (cubeVoronoiCell sites m) - (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) ≤
          φ m t := by
      intro t ht
      set r_t := (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)
      have hdiff_ge : μ.real (cubeVoronoiCell sites m) - μ.real (Metric.closedBall (sites m) r_t) ≤
          φ m t := by
        have h1 : cubeVoronoiCell sites m ⊆
            (cubeVoronoiCell sites m \ Metric.closedBall (sites m) r_t) ∪
              Metric.closedBall (sites m) r_t := fun x hx ↦
          if hb : x ∈ Metric.closedBall (sites m) r_t then Or.inr hb else Or.inl ⟨hx, hb⟩
        linarith [(measureReal_mono h1).trans (measureReal_union_le (μ := μ)
          (cubeVoronoiCell sites m \ Metric.closedBall (sites m) r_t)
          (Metric.closedBall (sites m) r_t))]
      have hbase0 : 0 ≤ t ^ ((1 : ℝ) / p) - (ε₀ : ℝ) := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ε₀.coe_nonneg p) ht.1.le
          (one_div_pos.mpr hp_pos).le
        rw [← Real.rpow_mul ε₀.coe_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
        exact sub_nonneg.mpr h1
      have hball : μ.real (Metric.closedBall (sites m) r_t) ≤
          (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) := by
        refine (unitBallMeasure_real_closedBall_le E (sites m)
          (Real.rpow_nonneg hbase0 _)).trans_eq ?_
        rw [hd_eq, ← Real.rpow_natCast, ← Real.rpow_mul hbase0, one_div_mul_eq_div]
      linarith
    have hmono : ∫ t in ((ε₀ : ℝ) ^ p)..τ,
        (μ.real (cubeVoronoiCell sites m) - (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α)) ≤
        ∫ t in ((ε₀ : ℝ) ^ p)..τ, φ m t := by
      rw [intervalIntegral.integral_of_le hεp_lt_τ.le, intervalIntegral.integral_of_le hεp_lt_τ.le]
      exact setIntegral_mono_on (intervalIntegrable_const.sub hint2).1
        (hint_m.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc htail2
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint2,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans hIoc_le
  have hsum_le : (τ - (ε₀ : ℝ) ^ p) -
      (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ, (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) ≤
      ∑ m : Fin M, ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ m t := by
    refine le_trans ?_ (Finset.sum_le_sum fun m _ ↦ hcell_bound m)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_unitBallMeasure_real_cubeVoronoiCell,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private noncomputable def regularGridCenter {d : ℕ} (N : ℕ) (k : Fin d → Fin N) : Fin d → ℝ :=
  fun i ↦ -1 + (2 * (k i : ℝ) + 1) / (N : ℝ)

private lemma regularGridCenter_dist_ge_of_ne {d N : ℕ} (hN : 0 < N)
    {k₁ k₂ : Fin d → Fin N} (hne : k₁ ≠ k₂) :
    2 / (N : ℝ) ≤ dist (regularGridCenter N k₁) (regularGridCenter N k₂) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have habs_ge : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have h1 : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have h1 : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hcoord : 2 / (N : ℝ) ≤ dist (regularGridCenter N k₁ i) (regularGridCenter N k₂ i) := by
    rw [Real.dist_eq]
    dsimp [regularGridCenter]
    have hdiff : -1 + (2 * (k₁ i : ℝ) + 1) / (N : ℝ) - (-1 + (2 * (k₂ i : ℝ) + 1) / (N : ℝ)) =
        2 * ((k₁ i : ℝ) - (k₂ i : ℝ)) / (N : ℝ) := by ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  exact hcoord.trans (dist_le_pi_dist _ _ i)

private lemma mem_closedBall_regularGridCenter_iff {d N : ℕ} (hN : 0 < N)
    (k : Fin d → Fin N) (x : Fin d → ℝ) :
    x ∈ Metric.closedBall (regularGridCenter N k) (1 / (N : ℝ)) ↔
      ∀ i : Fin d, -1 + 2 * (k i : ℝ) / (N : ℝ) ≤ x i ∧
        x i ≤ -1 + 2 * ((k i : ℝ) + 1) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  refine forall_congr' fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  dsimp [regularGridCenter]
  have hsub : -1 + (2 * (k i : ℝ) + 1) / (N : ℝ) - 1 / (N : ℝ) =
      -1 + 2 * (k i : ℝ) / (N : ℝ) := by ring
  have hadd : -1 + (2 * (k i : ℝ) + 1) / (N : ℝ) + 1 / (N : ℝ) =
      -1 + 2 * ((k i : ℝ) + 1) / (N : ℝ) := by ring
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma closedBall_regularGridCenter_subset_unit {d N : ℕ} (hN : 0 < N)
    (k : Fin d → Fin N) :
    Metric.closedBall (regularGridCenter N k) (1 / (N : ℝ)) ⊆
      Metric.closedBall (0 : Fin d → ℝ) 1 := by
  intro x hx
  rw [mem_closedBall_regularGridCenter_iff hN] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk0 : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
  have hkN : (k i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (k i).isLt
  have h1 : (0 : ℝ) ≤ 2 * (k i : ℝ) / (N : ℝ) := by positivity
  have h2 : 2 * ((k i : ℝ) + 1) / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hN_pos]; linarith
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

private lemma closedBall_unit_subset_iUnion_grid {d N : ℕ} (hN : 0 < N) :
    Metric.closedBall (0 : Fin d → ℝ) 1 ⊆
      ⋃ k : Fin d → Fin N, Metric.closedBall (regularGridCenter N k) (1 / (N : ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let idx : Fin d → ℕ := fun i ↦ min (N - 1) ⌊(x i + 1) * (N : ℝ) / 2⌋₊
  let k : Fin d → Fin N := fun i ↦
    ⟨idx i, lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN zero_lt_one)⟩
  rw [mem_iUnion]
  refine ⟨k, (mem_closedBall_regularGridCenter_iff hN k x).mpr fun i ↦ ?_⟩
  have hxi := abs_le.mp (hx i)
  have hx1_nonneg : 0 ≤ x i + 1 := by linarith [hxi.1]
  have hu_nonneg : 0 ≤ (x i + 1) * (N : ℝ) / 2 := by positivity
  have hu_le : (x i + 1) * (N : ℝ) / 2 ≤ (N : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hx2 : x i + 1 ≤ 2 := by linarith [hxi.2]
    nlinarith [hN_pos]
  have hk_lo : (k i : ℝ) ≤ (x i + 1) * (N : ℝ) / 2 :=
    (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le hu_nonneg)
  have hk_hi : (x i + 1) * (N : ℝ) / 2 ≤ (k i : ℝ) + 1 := by
    by_cases hcap : N - 1 ≤ ⌊(x i + 1) * (N : ℝ) / 2⌋₊
    · have hcast : (k i : ℝ) + 1 = (N : ℝ) := by
        dsimp [k, idx]
        rw [Nat.min_eq_left hcap, Nat.cast_sub (Nat.one_le_of_lt hN), Nat.cast_one]; ring
      linarith
    · push Not at hcap
      have hcast : (k i : ℝ) = (⌊(x i + 1) * (N : ℝ) / 2⌋₊ : ℝ) := by
        dsimp [k, idx]; rw [Nat.min_eq_right hcap.le]
      rw [hcast]
      exact (Nat.lt_floor_add_one _).le
  have hlo : 2 * (k i : ℝ) / (N : ℝ) ≤ x i + 1 := (div_le_iff₀ hN_pos).mpr (by linarith)
  have hhi : x i + 1 ≤ 2 * ((k i : ℝ) + 1) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma thmXCube_upper_of_pow {d M N : ℕ} [NeZero d] [NeZero M] (hM : M = N ^ d)
    {α : ℝ≥0} (hα0 : 0 < α) (ε₀ : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    let τ := ((ε₀ : ℝ) + 1 / (M : ℝ) ^ ((α : ℝ) / d)) ^ p
    ∃ sites : Fin M → (Fin d → ℝ),
      (∀ m, sites m ∈ Metric.closedBall (0 : Fin d → ℝ) 1) ∧
      MeasureTheory.lpNorm (zeroDataUpperFun sites α (fun _ ↦ ε₀))
        (ENNReal.ofReal p) (unitBallMeasure (Fin d → ℝ)) ^ p =
        τ - (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
          (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) := by
  intro τ
  let E := Fin d → ℝ
  set μ := unitBallMeasure E
  have hd_eq : Module.finrank ℝ E = d := Module.finrank_fin_fun ℝ
  have hN : 0 < N := by
    by_contra h0
    push Not at h0
    rw [Nat.eq_zero_of_le_zero h0, zero_pow (NeZero.pos d).ne'] at hM
    exact (NeZero.ne M) hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
  let e : Fin M ≃ (Fin d → Fin N) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin, hM])).symm
  let sites : Fin M → E := fun m ↦ regularGridCenter N (e m)
  refine ⟨sites, fun m ↦ closedBall_regularGridCenter_subset_unit hN (e m)
    (Metric.mem_closedBall_self (by positivity)), ?_⟩
  have hcell_sub : ∀ m : Fin M,
      cubeVoronoiCell sites m ⊆ Metric.closedBall (sites m) (1 / (N : ℝ)) := by
    intro m x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (closedBall_unit_subset_iUnion_grid hN hx.1)
    let m' : Fin M := e.symm k
    have hdist_le : dist x (sites m) ≤ dist x (sites m') := by
      rcases lt_trichotomy m' m with hlt | rfl | hgt
      · exact (hx.2.1 m' hlt).le
      · exact le_rfl
      · exact hx.2.2 m' hgt
    have hm'_eq : sites m' = regularGridCenter N k := by dsimp [sites, m']; rw [e.apply_symm_apply]
    rw [Metric.mem_closedBall] at hk ⊢
    exact hdist_le.trans (hm'_eq ▸ hk)
  have hball_meas : ∀ m : Fin M,
      μ.real (Metric.closedBall (sites m) (1 / (N : ℝ))) = 1 / (M : ℝ) := by
    intro m
    rw [unitBallMeasure_real_closedBall_of_subset E (by positivity)
      (closedBall_regularGridCenter_subset_unit hN (e m)), hd_eq,
      one_div, inv_pow, ← Nat.cast_pow, ← hM, one_div]
  have hcell_meas : ∀ m : Fin M, μ.real (cubeVoronoiCell sites m) = 1 / (M : ℝ) := by
    have hle : ∀ m : Fin M, μ.real (cubeVoronoiCell sites m) ≤ 1 / (M : ℝ) :=
      fun m ↦ (measureReal_mono (hcell_sub m)).trans_eq (hball_meas m)
    have hsum := sum_unitBallMeasure_real_cubeVoronoiCell E sites
    have hsum_ub : ∑ _m : Fin M, (1 / (M : ℝ)) = 1 := by simp
    intro m
    by_contra hne
    have hstrict := Finset.sum_lt_sum (fun k _ ↦ hle k)
      ⟨m, Finset.mem_univ m, lt_of_le_of_ne (hle m) hne⟩
    linarith
  have hball_sub_cell : ∀ m : Fin M,
      Metric.ball (sites m) (1 / (N : ℝ)) ⊆ cubeVoronoiCell sites m := by
    intro m x hx
    rw [Metric.mem_ball] at hx
    have htri_le : ∀ n : Fin M, n ≠ m → dist x (sites m) < dist x (sites n) := by
      intro n hne
      have hsep := regularGridCenter_dist_ge_of_ne hN (e.injective.ne hne)
      have htri : dist (sites n) (sites m) ≤ dist x (sites n) + dist x (sites m) := by
        simpa [dist_comm] using dist_triangle (sites n) x (sites m)
      have htwo : 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
      linarith
    exact ⟨closedBall_regularGridCenter_subset_unit hN (e m) (Metric.ball_subset_closedBall hx),
      fun n hnm ↦ htri_le n hnm.ne, fun n hmn ↦ (htri_le n hmn.ne').le⟩
  have hN_pow_eq : (1 / (N : ℝ)) ^ (α : ℝ) = 1 / (M : ℝ) ^ ((α : ℝ) / d) := by
    have hM_cast : (M : ℝ) = (N : ℝ) ^ (d : ℝ) := by rw [Real.rpow_natCast, ← Nat.cast_pow, hM]
    rw [hM_cast, ← Real.rpow_mul hN_pos.le, mul_div_cancel₀ _ hd_pos.ne',
      one_div, one_div, Real.inv_rpow hN_pos.le]
  have hτ_eq : τ = ((ε₀ : ℝ) + (1 / (N : ℝ)) ^ (α : ℝ)) ^ p := by dsimp [τ]; rw [hN_pow_eq]
  have hB_pos : 0 < 1 / (M : ℝ) ^ ((α : ℝ) / d) := by positivity
  have hεp_lt_τ : (ε₀ : ℝ) ^ p < τ := Real.rpow_lt_rpow ε₀.coe_nonneg (by linarith) hp_pos
  have hεp_nonneg : 0 ≤ (ε₀ : ℝ) ^ p := Real.rpow_nonneg ε₀.coe_nonneg p
  rw [lpNorm_rpow_eq_sum_voronoi_layercake hα0 ε₀ hp_pos sites]
  let φ : Fin M → ℝ → ℝ := fun m t ↦ μ.real (cubeVoronoiCell sites m \
    Metric.closedBall (sites m) ((t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)))
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α))
      volume ((ε₀ : ℝ) ^ p) τ :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).sub
      continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
      |>.intervalIntegrable_of_Icc hεp_lt_τ.le
  have hcell_eq : ∀ m : Fin M,
      ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ m t =
        (τ - (ε₀ : ℝ) ^ p) * (1 / (M : ℝ)) -
          ∫ t in ((ε₀ : ℝ) ^ p)..τ, (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) := by
    intro m
    have hint_m : IntegrableOn (φ m) (Set.Ioi ((ε₀ : ℝ) ^ p)) :=
      (voronoi_layercake_cell hα0 ε₀ hp_pos sites m).1
    have hsplit : ∫ t in Set.Ioi ((ε₀ : ℝ) ^ p), φ m t =
        (∫ t in ((ε₀ : ℝ) ^ p)..τ, φ m t) + ∫ t in Set.Ioi τ, φ m t := by
      rw [intervalIntegral.integral_of_le hεp_lt_τ.le, ← Set.Ioc_union_Ioi_eq_Ioi hεp_lt_τ.le]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_m.mono_set Ioc_subset_Ioi_self)
        (hint_m.mono_set (Set.Ioi_subset_Ioi hεp_lt_τ.le))
    have htail_zero : ∀ t ∈ Set.Ioi τ, φ m t = 0 := by
      intro t ht
      have ht_gt : τ < t := ht
      have ht0 : 0 < t := lt_trans (lt_of_le_of_lt hεp_nonneg hεp_lt_τ) ht_gt
      have hdiff_pos : 0 < t ^ ((1 : ℝ) / p) - (ε₀ : ℝ) :=
        sub_pos.mpr ((rpow_lt_iff_lt_rpow ε₀.coe_nonneg ht0.le hp_pos).mp
          (hεp_lt_τ.trans ht_gt))
      have hr_gt : 1 / (N : ℝ) < (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α) := by
        have hlt' : ((ε₀ : ℝ) + (1 / (N : ℝ)) ^ (α : ℝ)) ^ p < t := hτ_eq ▸ ht_gt
        rw [rpow_lt_iff_lt_rpow (by positivity) ht0.le hp_pos, add_comm, ← lt_sub_iff_add_lt,
          rpow_lt_iff_lt_rpow (by positivity) hdiff_pos.le hα_pos] at hlt'
        exact hlt'
      have hemp : cubeVoronoiCell sites m \
          Metric.closedBall (sites m) ((t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)) = ∅ :=
        Set.sdiff_eq_empty.mpr ((hcell_sub m).trans (Metric.closedBall_subset_closedBall hr_gt.le))
      dsimp [φ]; rw [hemp, measureReal_empty]
    have hIoi_zero : ∫ t in Set.Ioi τ, φ m t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi htail_zero, integral_zero]
    have hae_part2 : ∀ᵐ t ∂(volume.restrict (Set.Ioc ((ε₀ : ℝ) ^ p) τ)),
        φ m t = 1 / (M : ℝ) - (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) := by
      have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioc ((ε₀ : ℝ) ^ p) τ)), t ≠ τ :=
        ae_iff.mpr (measure_mono_null (fun t ht ↦ by simpa using ht) (measure_singleton _))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht hne_t
      have ht_gt : (ε₀ : ℝ) ^ p < t := ht.1
      have ht_lt : t < τ := lt_of_le_of_ne ht.2 hne_t
      have ht0 : 0 < t := lt_of_le_of_lt hεp_nonneg ht_gt
      set r_t := (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((1 : ℝ) / α)
      have hdiff_nonneg : 0 ≤ t ^ ((1 : ℝ) / p) - (ε₀ : ℝ) :=
        sub_nonneg.mpr ((rpow_lt_iff_lt_rpow ε₀.coe_nonneg ht0.le hp_pos).mp ht_gt).le
      have hr_lt : r_t < 1 / (N : ℝ) := by
        have hlt' : t < ((ε₀ : ℝ) + (1 / (N : ℝ)) ^ (α : ℝ)) ^ p := hτ_eq ▸ ht_lt
        rw [lt_rpow_iff_rpow_lt ht0.le (by positivity) hp_pos,
          add_comm, ← sub_lt_iff_lt_add,
            lt_rpow_iff_rpow_lt hdiff_nonneg (by positivity) hα_pos] at hlt'
        exact hlt'
      have hball_sub_cell' : Metric.closedBall (sites m) r_t ⊆ cubeVoronoiCell sites m :=
        (Metric.closedBall_subset_ball hr_lt).trans (hball_sub_cell m)
      dsimp [φ]
      rw [measureReal_sdiff hball_sub_cell' measurableSet_closedBall (measure_ne_top μ _),
        hcell_meas m,
        unitBallMeasure_real_closedBall_of_subset E (Real.rpow_nonneg hdiff_nonneg _)
          (hball_sub_cell'.trans fun _ hx ↦ hx.1),
        hd_eq, ← Real.rpow_natCast, ← Real.rpow_mul hdiff_nonneg, one_div_mul_eq_div]
    have hpart2 : ∫ t in ((ε₀ : ℝ) ^ p)..τ, φ m t =
        (τ - (ε₀ : ℝ) ^ p) * (1 / (M : ℝ)) -
          ∫ t in ((ε₀ : ℝ) ^ p)..τ, (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) := by
      rw [intervalIntegral.integral_of_le hεp_lt_τ.le, integral_congr_ae hae_part2,
        ← intervalIntegral.integral_of_le hεp_lt_τ.le,
        intervalIntegral.integral_sub intervalIntegrable_const hint2,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hsplit, hpart2, hIoi_zero, add_zero]
  rw [Finset.sum_congr rfl fun m _ ↦ hcell_eq m,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcancel : (M : ℝ) * ((τ - (ε₀ : ℝ) ^ p) * (1 / (M : ℝ))) = τ - (ε₀ : ℝ) ^ p := by
    rw [← mul_assoc, mul_comm (M : ℝ) (τ - (ε₀ : ℝ) ^ p), mul_assoc,
      mul_one_div_cancel hM_pos.ne', mul_one]
  rw [hcancel]
  ring

private lemma thmXCube_noiseless_formula {d M : ℕ} [NeZero d] [NeZero M]
    {α : ℝ≥0} (hα0 : 0 < α) {p : ℝ} (hp : 1 ≤ p) :
    let B := 1 / (M : ℝ) ^ ((α : ℝ) / d)
    (B ^ p - (M : ℝ) * ∫ t in (0 : ℝ)..(B ^ p), (t ^ ((1 : ℝ) / p) - 0) ^ ((d : ℝ) / α)) =
      ((d : ℝ) / ((d : ℝ) + (α : ℝ) * p)) * B ^ p := by
  intro B
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα0
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hB_pos : 0 < B := by positivity
  have hBp_pos : 0 < B ^ p := Real.rpow_pos_of_pos hB_pos p
  let q : ℝ := (d : ℝ) / ((α : ℝ) * p)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hneg1 : (-1 : ℝ) < q := by linarith
  have hq1_ne : q + 1 ≠ 0 := by dsimp [q]; positivity
  have hcongr : ∫ t in (0 : ℝ)..(B ^ p), (t ^ ((1 : ℝ) / p) - 0) ^ ((d : ℝ) / α) =
      ∫ t in (0 : ℝ)..(B ^ p), t ^ q := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hBp_pos.le] at ht
    rw [sub_zero, ← Real.rpow_mul ht.1]
    congr 1; dsimp [q]; field_simp [hp_pos.ne', hα_pos.ne']
  rw [hcongr, integral_rpow (Or.inl hneg1), Real.zero_rpow hq1_ne, sub_zero]
  have hpow : (B ^ p) ^ (q + 1) = (M : ℝ)⁻¹ * B ^ p := by
    rw [Real.rpow_add hBp_pos, Real.rpow_one]
    congr 1
    dsimp [B, q]
    rw [← Real.rpow_mul hB_pos.le,
      show p * ((d : ℝ) / ((α : ℝ) * p)) = (d : ℝ) / (α : ℝ) by field_simp [hp_pos.ne', hα_pos.ne']]
    dsimp [B]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul hM_pos.le,
      div_mul_div_cancel₀ hd_pos.ne', div_self hα_pos.ne', Real.rpow_one]
  rw [hpow, show (M : ℝ) * ((M : ℝ)⁻¹ * B ^ p / (q + 1)) = B ^ p / (q + 1) by
    rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]]
  dsimp [q]
  field_simp [hα_pos.ne', hp_pos.ne', hq1_ne]
  ring

/-- Exact minimax error bound (Theorem 7, `OR_Max_final.tex`, lines 1217–1235) on the
`ℓ_∞` unit cube `X = Metric.closedBall (0 : Fin d → ℝ) 1 = [-1, 1]^d` under uniform noise
`ε_m = ε₀` and `p ∈ [1, ∞)`: gives the exact lower bound for `inf ‖u_{0,ε}‖_{L_p(X)}^p`
(achieved by regular grid centers when `M = N^d`), and the closed-form lower bound
`(d / (d + α * p))^{1/p} * M^{-α/d}` (also sharp when `M = N^d`) in the noiseless case
`ε₀ = 0`. -/
theorem thmXCube {d M : ℕ} [NeZero d] [NeZero M] {α : ℝ≥0} (hα0 : 0 < α)
    (ε₀ : ℝ≥0) {p : ℝ} (hp : 1 ≤ p) :
    let ε : Fin M → ℝ≥0 := fun _ ↦ ε₀
    let S := { MeasureTheory.lpNorm (zeroDataUpperFun sites α ε)
      (ENNReal.ofReal p) (unitBallMeasure (Fin d → ℝ)) |
      (sites : Fin M → (Fin d → ℝ))
      (_ : ∀ m, sites m ∈ Metric.closedBall (0 : Fin d → ℝ) 1) }
    let τ := ((ε₀ : ℝ) + 1 / (M : ℝ) ^ ((α : ℝ) / d)) ^ p
    (τ - (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
        (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) ≤ sInf S ^ p ∧
      ((∃ N : ℕ, M = N ^ d) →
        τ - (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
          (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) = sInf S ^ p)) ∧
    (ε₀ = 0 →
      ((d : ℝ) / (d + (α : ℝ) * p)) ^ ((1 : ℝ) / p) * (1 / (M : ℝ) ^ ((α : ℝ) / d)) ≤ sInf S ∧
      ((∃ N : ℕ, M = N ^ d) →
        ((d : ℝ) / (d + (α : ℝ) * p)) ^ ((1 : ℝ) / p) *
          (1 / (M : ℝ) ^ ((α : ℝ) / d)) = sInf S)) := by
  intro ε S τ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hS_ne : S.Nonempty :=
    ⟨MeasureTheory.lpNorm (zeroDataUpperFun (fun _ ↦ (0 : Fin d → ℝ)) α ε)
        (ENNReal.ofReal p) (unitBallMeasure (Fin d → ℝ)),
      fun _ ↦ (0 : Fin d → ℝ), fun _ ↦ Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨sites, _, rfl⟩; exact MeasureTheory.lpNorm_nonneg⟩
  have hsInf_nonneg : 0 ≤ sInf S :=
    le_csInf hS_ne fun _ ⟨_, _, h⟩ ↦ h ▸ MeasureTheory.lpNorm_nonneg
  have hlow_all : ∀ s ∈ S,
      τ - (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
        (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α) ≤ s ^ p := by
    rintro _ ⟨sites, _, rfl⟩
    exact thmXCube_lower hα0 ε₀ hp sites
  set L := τ - (M : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
    (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((d : ℝ) / α)
  have hlow_sInf : L ≤ sInf S ^ p := by
    rcases le_or_gt L 0 with hL0 | hLpos
    · exact hL0.trans (Real.rpow_nonneg hsInf_nonneg p)
    · have hle_rpow : ∀ s ∈ S, L ^ ((1 : ℝ) / p) ≤ s := by
        intro s hs
        have hs0 : 0 ≤ s := le_trans hsInf_nonneg (csInf_le hS_bdd hs)
        have h1 := Real.rpow_le_rpow hLpos.le (hlow_all s hs) (one_div_pos.mpr hp_pos).le
        rwa [← Real.rpow_mul hs0, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hLpos.le _)
        (le_csInf hS_ne hle_rpow) hp_pos.le
      rwa [← Real.rpow_mul hLpos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
  have heq_grid : (∃ N : ℕ, M = N ^ d) → L = sInf S ^ p := by
    rintro ⟨N, hM⟩
    obtain ⟨sites, hsites, heq⟩ := thmXCube_upper_of_pow hM hα0 ε₀ hp
    have hpow_le : sInf S ^ p ≤
        MeasureTheory.lpNorm (zeroDataUpperFun sites α ε)
          (ENNReal.ofReal p) (unitBallMeasure (Fin d → ℝ)) ^ p :=
      Real.rpow_le_rpow hsInf_nonneg (csInf_le hS_bdd ⟨sites, hsites, rfl⟩) hp_pos.le
    exact le_antisymm hlow_sInf (hpow_le.trans_eq heq)
  refine ⟨⟨hlow_sInf, heq_grid⟩, fun hε₀ ↦ ?_⟩
  subst hε₀
  set B : ℝ := 1 / (M : ℝ) ^ ((α : ℝ) / d)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hformula := thmXCube_noiseless_formula (d := d) (M := M) hα0 hp
  dsimp only at hformula
  have hτ_zero : τ = B ^ p := by dsimp [τ, B]; simp only [zero_add]
  have hε_zero : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp_pos.ne'
  have hcoef_nonneg : 0 ≤ (d : ℝ) / ((d : ℝ) + (α : ℝ) * p) := by positivity
  have hrpow_eq : (((d : ℝ) / ((d : ℝ) + (α : ℝ) * p)) * B ^ p) ^ ((1 : ℝ) / p) =
      ((d : ℝ) / ((d : ℝ) + (α : ℝ) * p)) ^ ((1 : ℝ) / p) * B := by
    rw [Real.mul_rpow hcoef_nonneg (Real.rpow_nonneg hB_pos.le p),
      ← Real.rpow_mul hB_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  refine ⟨?_, fun hex ↦ ?_⟩
  · have hlow0 : ((d : ℝ) / ((d : ℝ) + (α : ℝ) * p)) * B ^ p ≤ sInf S ^ p := by
      have h1 := hlow_sInf; dsimp [L] at h1; rw [hτ_zero, hε_zero] at h1; exact hformula ▸ h1
    have h1 := Real.rpow_le_rpow (mul_nonneg hcoef_nonneg (Real.rpow_nonneg hB_pos.le p))
      hlow0 (one_div_pos.mpr hp_pos).le
    rwa [hrpow_eq, ← Real.rpow_mul hsInf_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
  · have heq0 : ((d : ℝ) / ((d : ℝ) + (α : ℝ) * p)) * B ^ p = sInf S ^ p := by
      have h1 := heq_grid hex; dsimp [L] at h1; rw [hτ_zero, hε_zero] at h1; exact hformula ▸ h1
    have h1 := congrArg (fun x : ℝ ↦ x ^ ((1 : ℝ) / p)) heq0
    rwa [hrpow_eq, ← Real.rpow_mul hsInf_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1

/-- Explicit `p = 1`, `α = 1` specialization of `thmXCube` (`OR_Max_final.tex`, lines 1292–1293):
on `[-1, 1]^d` under uniform noise `ε₀`, the minimal `L_1` error satisfies
`ε₀ + (d / (d + 1)) * M^{-1/d} ≤ inf_{sites} ‖u_{0,ε}‖_{L_1(X)}`, with equality when
`M = N^d`. -/
theorem thmXCube_pOne_alphaOne {d M : ℕ} [NeZero d] [NeZero M] (ε₀ : ℝ≥0) :
    let ε : Fin M → ℝ≥0 := fun _ ↦ ε₀
    let S := { MeasureTheory.lpNorm (zeroDataUpperFun sites 1 ε)
      1 (unitBallMeasure (Fin d → ℝ)) |
      (sites : Fin M → (Fin d → ℝ))
      (_ : ∀ m, sites m ∈ Metric.closedBall (0 : Fin d → ℝ) 1) }
    (ε₀ : ℝ) + ((d : ℝ) / ((d : ℝ) + 1)) * (1 / (M : ℝ) ^ ((1 : ℝ) / d)) ≤ sInf S ∧
      ((∃ N : ℕ, M = N ^ d) →
        (ε₀ : ℝ) + ((d : ℝ) / ((d : ℝ) + 1)) * (1 / (M : ℝ) ^ ((1 : ℝ) / d)) = sInf S) := by
  intro ε S
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hmain := (thmXCube (d := d) (M := M) (α := 1) zero_lt_one ε₀ le_rfl).1
  set B : ℝ := 1 / (M : ℝ) ^ ((1 : ℝ) / d)
  have hint :
      ∫ t in (ε₀ : ℝ)..((ε₀ : ℝ) + B), (t - (ε₀ : ℝ)) ^ (d : ℝ) =
      B ^ (d + 1) / ((d : ℝ) + 1) := by
    have hcongr : ∫ t in (ε₀ : ℝ)..((ε₀ : ℝ) + B), (t - (ε₀ : ℝ)) ^ (d : ℝ) =
        ∫ t in (ε₀ : ℝ)..((ε₀ : ℝ) + B), (t - (ε₀ : ℝ)) ^ d :=
      intervalIntegral.integral_congr fun t _ ↦ Real.rpow_natCast (t - (ε₀ : ℝ)) d
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ d) (ε₀ : ℝ),
      sub_self, add_sub_cancel_left, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
  have hBd : B ^ d = 1 / (M : ℝ) := by
    dsimp [B]
    rw [one_div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hval : ((ε₀ : ℝ) + B) - (M : ℝ) * (B ^ (d + 1) / ((d : ℝ) + 1)) =
      (ε₀ : ℝ) + ((d : ℝ) / ((d : ℝ) + 1)) * B := by
    rw [pow_succ, hBd]
    field_simp [hM_pos.ne']
    ring
  simp only [ENNReal.ofReal_one, Real.rpow_one, NNReal.coe_one, div_one] at hmain
  change ((ε₀ : ℝ) + B) - (M : ℝ) *
      (∫ t in (ε₀ : ℝ)..((ε₀ : ℝ) + B), (t - (ε₀ : ℝ)) ^ (d : ℝ)) ≤ sInf S ∧
    ((∃ N : ℕ, M = N ^ d) → ((ε₀ : ℝ) + B) - (M : ℝ) *
      (∫ t in (ε₀ : ℝ)..((ε₀ : ℝ) + B), (t - (ε₀ : ℝ)) ^ (d : ℝ)) = sInf S) at hmain
  rw [hint, hval] at hmain
  exact hmain

/-- Non-degenerate joint-hypothesis witness for `thmXCube` on `d = 2`, `M = 4 = 2 ^ 2`,
`α = 1 / 2`, `ε₀ = 1 / 8`, and `p = 2`. -/
theorem thmXCube_witness :
    let α : ℝ≥0 := 1 / 2
    let ε₀ : ℝ≥0 := 1 / 8
    let p : ℝ := 2
    let ε : Fin 4 → ℝ≥0 := fun _ ↦ ε₀
    let sites : Fin 4 → (Fin 2 → ℝ) :=
      ![ ![1 / 2, 1 / 2], ![1 / 2, -1 / 2], ![-1 / 2, 1 / 2], ![-1 / 2, -1 / 2] ]
    let S := { MeasureTheory.lpNorm (zeroDataUpperFun sites α ε)
      (ENNReal.ofReal p) (unitBallMeasure (Fin 2 → ℝ)) |
      (sites : Fin 4 → (Fin 2 → ℝ))
      (_ : ∀ m, sites m ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1) }
    let τ := ((ε₀ : ℝ) + 1 / (4 : ℝ) ^ ((α : ℝ) / 2)) ^ p
    (0 < α ∧ α ≤ 1) ∧ ((1 : ℝ) ≤ p) ∧ (∃ N : ℕ, (4 : ℕ) = N ^ 2) ∧
      (∀ m, sites m ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1) ∧
      (τ - (4 : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
          (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((2 : ℝ) / α) ≤ sInf S ^ p ∧
        τ - (4 : ℝ) * ∫ t in ((ε₀ : ℝ) ^ p)..τ,
          (t ^ ((1 : ℝ) / p) - (ε₀ : ℝ)) ^ ((2 : ℝ) / α) = sInf S ^ p) := by
  intro α ε₀ p ε sites S τ
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hp : (1 : ℝ) ≤ p := by norm_num [p]
  have hpow : ∃ N : ℕ, (4 : ℕ) = N ^ 2 := ⟨2, rfl⟩
  have hsites : ∀ m, sites m ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
    intro m
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    fin_cases m <;> intro i <;> fin_cases i <;> norm_num [sites]
  have hmain := (thmXCube (d := 2) (M := 4) hα0 ε₀ hp).1
  exact ⟨⟨hα0, hα1⟩, hp, hpow, hsites, hmain.1, hmain.2 hpow⟩

end CubeMinimax

end Papers.arxiv_2509_25209
