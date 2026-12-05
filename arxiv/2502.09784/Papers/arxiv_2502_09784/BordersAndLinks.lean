module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.JordanIndex
public import Papers.arxiv_2502_09784.PlanarLines

import Mathlib.Analysis.Complex.AbsMax

/-!
# Borders, Extended Modulus Principles, Links, and Tangent/Normal Lines (`arXiv:2502.09784v1`)

This module formalizes borders of compact planar sets, the extended maximum and minimum modulus
principles for Bishop-differentiable functions, constancy of `{0, 1}`-valued continuous maps on
`[0, 1]`, continuity of the Jordan curve index along curve links, and canonical tangent and normal
lines at smooth points of planar curves from Sections 3 and 4 of Douglas S. Bridges, *On the
Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Borders and extended modulus principles**: `compactInfNorm`, `compactSupNorm`, `IsBorder`,
  `isBorder_unitCircle_closedUnitBall`, `IsBorder.compactSupNorm_eq`,
  `IsBorder.compactInfNorm_eq_or_eq_zero`,
  `IsParamJordanCurve.isBorder_pathCarrier_closure_curveIn`.
- **Constancy on `[0, 1]`, index continuity, and links**: `constant_of_continuousOn_Icc_zero_one`,
  `IsParamJordanCurve.jordanCurveIndex_comp_eq_of_continuousOn`, `IsCurveLink`,
  `IsParamJordanCurve.jordanCurveIndex_eq_of_isCurveLink`.
- **Canonical tangent and normal lines**: `tangentLineAt`, `normalLineAt`, `tangentLineAtPoint`,
  `normalLineAtPoint`, `SatisfiesJ1.tangentLineAtPoint_apply`,
  `SatisfiesJ1.normalLineAtPoint_apply`, `IsSmoothParamAt.isLine_tangentLineAt`,
  `IsSmoothParamAt.isLine_normalLineAt`, `IsSmoothParamAt.intersectsUniquelyAt_normal_tangent`,
  `IsSmoothPointOf.isLine_tangentLineAtPoint`, `IsSmoothPointOf.isLine_normalLineAtPoint`,
  `IsSmoothPointOf.intersectsUniquelyAt_normalLineAtPoint_tangentLineAtPoint`.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 3 (lines 1562–1685):
  - Borders and extended modulus principles: `compactInfNorm`, `compactSupNorm`, `IsBorder`,
    `IsBorder.compactSupNorm_eq`, `IsBorder.compactInfNorm_eq_or_eq_zero`, `\label{nov02p2}`
    (`IsParamJordanCurve.isBorder_pathCarrier_closure_curveIn`).
  - Index continuity and links: `\label{aug16l1}` (`constant_of_continuousOn_Icc_zero_one`),
    `\label{aug16p2}` (`IsParamJordanCurve.jordanCurveIndex_comp_eq_of_continuousOn`),
    `IsCurveLink`, `IsParamJordanCurve.jordanCurveIndex_eq_of_isCurveLink`.
- `main.tex` (`arXiv:2502.09784v1`), Section 4:
  - Canonical tangent and normal lines at smooth points: `tangentLineAt`, `normalLineAt`,
    `tangentLineAtPoint`, `normalLineAtPoint`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology

/-! ### 1. Borders and the extended maximum and minimum modulus principles -/

section BordersAndModulus

/-- The infimum modulus `m(f, K) = sInf {‖f z‖ : z ∈ K}` of `f : ℂ → ℂ` on `K ⊆ ℂ`. -/
def compactInfNorm (f : ℂ → ℂ) (K : Set ℂ) : ℝ :=
  sInf ((fun z ↦ ‖f z‖) '' K)

theorem compactInfNorm_def (f : ℂ → ℂ) (K : Set ℂ) :
    compactInfNorm f K = sInf ((fun z ↦ ‖f z‖) '' K) := by rfl

/-- The supremum modulus `‖f‖_K = sSup {‖f z‖ : z ∈ K}` of `f : ℂ → ℂ` on `K ⊆ ℂ`. -/
def compactSupNorm (f : ℂ → ℂ) (K : Set ℂ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' K)

theorem compactSupNorm_def (f : ℂ → ℂ) (K : Set ℂ) :
    compactSupNorm f K = sSup ((fun z ↦ ‖f z‖) '' K) := by rfl

/-- A subset `B ⊆ ℂ` is a **border** for `K ⊆ ℂ` if `B` is located and totally bounded, `B ⊆ K`,
and `Metric.closedBall z (Metric.infDist z B) ⊆ K` for every `z ∈ K`. -/
def IsBorder (B K : Set ℂ) : Prop :=
  IsLocated B ∧ TotallyBounded B ∧ B ⊆ K ∧
    ∀ z ∈ K, Metric.closedBall z (Metric.infDist z B) ⊆ K

theorem isBorder_def (B K : Set ℂ) :
    IsBorder B K ↔
      IsLocated B ∧ TotallyBounded B ∧ B ⊆ K ∧
        ∀ z ∈ K, Metric.closedBall z (Metric.infDist z B) ⊆ K := by rfl

@[grind =]
theorem isBorder_iff {B K : Set ℂ} :
    IsBorder B K ↔
      IsLocated B ∧ TotallyBounded B ∧ B ⊆ K ∧
        ∀ z ∈ K, Metric.closedBall z (Metric.infDist z B) ⊆ K := by rfl

/-- Locatedness of a border `B` for `K`. -/
theorem IsBorder.isLocated {B K : Set ℂ} (h : IsBorder B K) : IsLocated B := h.1

/-- Total boundedness of a border `B` for `K`. -/
theorem IsBorder.totallyBounded {B K : Set ℂ} (h : IsBorder B K) : TotallyBounded B := h.2.1

/-- Inclusion `B ⊆ K` for a border `B` of `K`. -/
theorem IsBorder.subset {B K : Set ℂ} (h : IsBorder B K) : B ⊆ K := h.2.2.1

/-- Closed-ball inclusion `Metric.closedBall z (Metric.infDist z B) ⊆ K` for `z ∈ K`. -/
theorem IsBorder.closedBall_subset {B K : Set ℂ} (h : IsBorder B K) {z : ℂ} (hz : z ∈ K) :
    Metric.closedBall z (Metric.infDist z B) ⊆ K := h.2.2.2 z hz

/-- The unit circle `Metric.sphere (0 : ℂ) 1` is a border for `Metric.closedBall (0 : ℂ) 1`. -/
theorem isBorder_unitCircle_closedUnitBall :
    IsBorder (Metric.sphere (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
  refine ⟨IsLocated.of_nonempty ⟨1, by simp⟩,
    (isCompact_sphere (0 : ℂ) 1).totallyBounded, Metric.sphere_subset_closedBall,
    fun z hz w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hinf_le : Metric.infDist z (Metric.sphere (0 : ℂ) 1) ≤ 1 - ‖z‖ := by
    by_cases hz0 : z = 0
    · subst hz0
      simpa only [norm_zero, sub_zero, dist_zero_left, norm_one] using
        Metric.infDist_le_dist_of_mem (x := (0 : ℂ))
          (by simp : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1)
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u : ℂ := (‖z‖⁻¹ : ℝ) • z
      have hu : u ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hnorm_pos.ne']
      refine (Metric.infDist_le_dist_of_mem hu).trans_eq ?_
      have hsub : z - u = (1 - ‖z‖⁻¹ : ℝ) • z := by simp only [u, sub_smul, one_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hnorm_pos).mpr hz)),
        sub_mul, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
  have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
  linarith

/-- **Extended Maximum Modulus Principle**: if `B` is a border for `K ⊆ ℂ` and `f : ℂ → ℂ` is
Bishop-differentiable on `K`, then `compactSupNorm f K = compactSupNorm f B`. -/
theorem IsBorder.compactSupNorm_eq {B K : Set ℂ} (hB : IsBorder B K) {f : ℂ → ℂ}
    (hf : IsBishopDifferentiableOnCompact f K) :
    compactSupNorm f K = compactSupNorm f B := by
  obtain ⟨g, hg⟩ := isBishopDifferentiableOnCompact_iff.mp hf
  have hK_comp : IsCompact K := hg.isCompact
  have hf_cont : ContinuousOn f K := hg.continuousOn
  have hB_ne : B.Nonempty := hB.1.nonempty
  have hK_ne : K.Nonempty := hB_ne.mono hB.2.2.1
  have hK_bdd : BddAbove ((fun z ↦ ‖f z‖) '' K) :=
    (hK_comp.image_of_continuousOn (continuous_norm.comp_continuousOn hf_cont)).bddAbove
  have hB_bdd : BddAbove ((fun z ↦ ‖f z‖) '' B) := hK_bdd.mono (image_mono hB.2.2.1)
  apply le_antisymm
  · rw [compactSupNorm_def]
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨z, hzK, rfl⟩
    have hclB_le : ∀ w ∈ closure B, ‖f w‖ ≤ compactSupNorm f B := by
      have hS_closed : IsClosed {w ∈ K | ‖f w‖ ≤ compactSupNorm f B} :=
        (continuous_norm.comp_continuousOn hf_cont).preimage_isClosed_of_isClosed hK_comp.isClosed
          isClosed_Iic
      have hB_sub_S : B ⊆ {w ∈ K | ‖f w‖ ≤ compactSupNorm f B} := fun b hb ↦
        ⟨hB.2.2.1 hb, le_csSup hB_bdd ⟨b, hb, rfl⟩⟩
      exact fun w hw ↦ (closure_minimal hB_sub_S hS_closed hw).2
    by_cases hzB : z ∈ closure B
    · exact hclB_le z hzB
    · set U : Set ℂ := K \ closure B
      have hU_open : IsOpen U := by
        rw [Metric.isOpen_iff]
        rintro w ⟨hwK, hwB⟩
        have hr : 0 < Metric.infDist w B := (Metric.infDist_pos_iff_notMem_closure hB_ne).mp hwB
        refine ⟨Metric.infDist w B, hr, fun u hu ↦
          ⟨hB.2.2.2 w hwK (Metric.ball_subset_closedBall hu), fun huB ↦ ?_⟩⟩
        have hle : Metric.infDist w B ≤ dist w u := by
          rw [← Metric.infDist_closure]; exact Metric.infDist_le_dist_of_mem huB
        rw [Metric.mem_ball, dist_comm] at hu; linarith
      have hclU_sub : closure U ⊆ K := closure_minimal sdiff_subset hK_comp.isClosed
      have hfrU_sub : frontier U ⊆ closure B := fun w hw ↦ by
        rw [hU_open.frontier_eq] at hw; exact by_contra fun hwB ↦ hw.2 ⟨hclU_sub hw.1, hwB⟩
      have hd_cl : DiffContOnCl ℂ f U := ⟨fun w hw ↦ ?_, hf_cont.mono hclU_sub⟩
      · exact Complex.norm_le_of_forall_mem_frontier_norm_le
          (hK_comp.isBounded.subset sdiff_subset) hd_cl (fun w hw ↦ hclB_le w (hfrU_sub hw))
          (subset_closure ⟨hzK, hzB⟩)
      · have hd : HasDerivAt f (g w) w := (hg.hasDerivWithinAt hw.1).hasDerivAt
          (Filter.mem_of_superset (hU_open.mem_nhds hw) sdiff_subset)
        exact hd.differentiableAt.differentiableWithinAt
  · rw [compactSupNorm_def, compactSupNorm_def]
    exact csSup_le_csSup hK_bdd (hB_ne.image _) (image_mono hB.2.2.1)

private theorem compactSupNorm_inv_eq_inv_compactInfNorm {f : ℂ → ℂ} {S : Set ℂ}
    (hS : S.Nonempty) (hm_pos : 0 < compactInfNorm f S) :
    compactSupNorm (fun z ↦ (f z)⁻¹) S = (compactInfNorm f S)⁻¹ := by
  have hbdd_below : BddBelow ((fun z ↦ ‖f z‖) '' S) :=
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _⟩
  have hle_norm : ∀ z ∈ S, compactInfNorm f S ≤ ‖f z‖ :=
    fun z hz ↦ csInf_le hbdd_below ⟨z, hz, rfl⟩
  have hinv_bdd : BddAbove ((fun z ↦ ‖(f z)⁻¹‖) '' S) := by
    refine ⟨(compactInfNorm f S)⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [norm_inv]; exact inv_anti₀ hm_pos (hle_norm z hz)
  apply le_antisymm
  · rw [compactSupNorm_def]
    refine csSup_le (hS.image _) ?_
    rintro _ ⟨z, hz, rfl⟩; dsimp only; rw [norm_inv]; exact inv_anti₀ hm_pos (hle_norm z hz)
  · obtain ⟨z₀, hz₀⟩ := hS
    have hSn : S.Nonempty := ⟨z₀, hz₀⟩
    have hfz₀_pos : 0 < ‖f z₀‖ := hm_pos.trans_le (hle_norm z₀ hz₀)
    have hsup_pos : 0 < compactSupNorm (fun z ↦ (f z)⁻¹) S := by
      rw [compactSupNorm_def]
      exact lt_of_lt_of_le (by dsimp only; rw [norm_inv]; exact inv_pos.mpr hfz₀_pos)
        (le_csSup hinv_bdd ⟨z₀, hz₀, rfl⟩)
    have hinv_le : (compactSupNorm (fun z ↦ (f z)⁻¹) S)⁻¹ ≤ compactInfNorm f S := by
      rw [compactInfNorm_def]
      refine le_csInf (hSn.image _) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hfz_pos : 0 < ‖f z‖ := hm_pos.trans_le (hle_norm z hz)
      have hle_sup : ‖f z‖⁻¹ ≤ compactSupNorm (fun w ↦ (f w)⁻¹) S := by
        rw [compactSupNorm_def]; simpa only [norm_inv] using le_csSup hinv_bdd ⟨z, hz, rfl⟩
      exact (inv_le_comm₀ hsup_pos hfz_pos).mpr hle_sup
    exact (inv_le_comm₀ hm_pos hsup_pos).mpr hinv_le

/-- **Extended Minimum Modulus Principle**: if `B` is a border for `K ⊆ ℂ`, `f : ℂ → ℂ` is
Bishop-differentiable on `K`, and `0 < compactInfNorm f B`, then either
`compactInfNorm f K = compactInfNorm f B` or `compactInfNorm f K = 0`. -/
theorem IsBorder.compactInfNorm_eq_or_eq_zero {B K : Set ℂ} (hB : IsBorder B K) {f : ℂ → ℂ}
    (hf : IsBishopDifferentiableOnCompact f K) (hpos : 0 < compactInfNorm f B) :
    compactInfNorm f K = compactInfNorm f B ∨ compactInfNorm f K = 0 := by
  have hK_comp : IsCompact K := let ⟨_, hg⟩ := isBishopDifferentiableOnCompact_iff.mp hf
    hg.isCompact
  have hK_ne : K.Nonempty := hB.1.nonempty.mono hB.2.2.1
  by_cases hzero : ∃ z ∈ K, f z = 0
  · right
    obtain ⟨z₀, hz₀K, hfz₀⟩ := hzero
    rw [compactInfNorm_def]
    refine le_antisymm
      (csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _⟩
        ⟨z₀, hz₀K, by simp [hfz₀]⟩) ?_
    refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _
  · left
    push Not at hzero
    obtain ⟨zₘ, hzₘK, hmin⟩ := hK_comp.exists_isMinOn hK_ne
      (continuous_norm.comp_continuousOn hf.continuousOn)
    have hmK_pos : 0 < compactInfNorm f K := by
      refine (norm_pos_iff.mpr (hzero zₘ hzₘK)).trans_le ?_
      rw [compactInfNorm_def]
      refine le_csInf (hK_ne.image _) ?_; rintro _ ⟨z, hzK, rfl⟩; exact hmin hzK
    have hsup_eq := hB.compactSupNorm_eq (hf.inv hzero)
    rw [compactSupNorm_inv_eq_inv_compactInfNorm hK_ne hmK_pos,
      compactSupNorm_inv_eq_inv_compactInfNorm hB.1.nonempty hpos] at hsup_eq
    exact inv_injective hsup_eq

/-- For every parameterized Jordan curve `γ`, `pathCarrier γ a b` is a border for
`closure (curveIn γ a b)`. -/
theorem IsParamJordanCurve.isBorder_pathCarrier_closure_curveIn
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) :
    IsBorder (pathCarrier γ a b) (closure (curveIn γ a b)) :=
  ⟨isLocated_of_isCompact hγ.isParamPath.isCompact_pathCarrier
      hγ.isParamPath.nonempty_pathCarrier,
    hγ.isParamPath.isCompact_pathCarrier.totallyBounded,
    hγ.closure_curveIn_eq_union ▸ subset_union_right,
    fun _ hz ↦ hγ.closedBall_subset_closure_curveIn hz⟩

end BordersAndModulus

/-! ### 2. Constancy on `[0, 1]`, continuity of the index, and links -/

section IndexLinks

/-- Every pointwise continuous function `f : [0, 1] → ℝ` taking values in `{0, 1}` is constant on
`[0, 1]`. -/
theorem constant_of_continuousOn_Icc_zero_one {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (h01 : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 ∨ f x = 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x = f 0 := by
  by_contra hne
  have hsub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hx.2
  have hcont_sub : ContinuousOn f (Icc 0 x) := hf.mono hsub
  rcases h01 0 ⟨le_rfl, zero_le_one⟩ with hf0 | hf0 <;> rcases h01 x hx with hfx | hfx
  · exact hne (hfx.trans hf0.symm)
  · have hmem : (1 / 2 : ℝ) ∈ Icc (f 0) (f x) := by rw [hf0, hfx]; constructor <;> norm_num
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.1 hcont_sub hmem
    rcases h01 c (hsub hc) with h0 | h1 <;> linarith
  · have hmem : (1 / 2 : ℝ) ∈ Icc (f x) (f 0) := by rw [hf0, hfx]; constructor <;> norm_num
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx.1 hcont_sub hmem
    rcases h01 c (hsub hc) with h0 | h1 <;> linarith
  · exact hne (hfx.trans hf0.symm)

/-- If `γ` is a parameterized Jordan curve and `σ : [c, d] → -car(γ)` is pointwise continuous,
then `jordanCurveIndex γ a b (σ t)` is constant for `t ∈ [c, d]`. -/
theorem IsParamJordanCurve.jordanCurveIndex_comp_eq_of_continuousOn
    {γ : ℝ → ℂ} {a b c d : ℝ} (hγ : IsParamJordanCurve γ a b)
    {σ : ℝ → ℂ} (hcont : ContinuousOn σ (Icc c d))
    (hoff : ∀ t ∈ Icc c d, σ t ∈ metricCompl (pathCarrier γ a b))
    {t : ℝ} (ht : t ∈ Icc c d) :
    jordanCurveIndex γ a b (σ t) = jordanCurveIndex γ a b (σ c) := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hcd
  · rw [le_antisymm ht.2 ht.1]
  · let ψ : ℝ → ℝ := affineIntervalMap 0 1 c d
    let f : ℝ → ℝ := fun u ↦ (jordanCurveIndex γ a b (σ (ψ u)) : ℝ)
    have hψ_maps : MapsTo ψ (Icc 0 1) (Icc c d) := by
      rw [mapsTo_iff_image_subset, image_affineIntervalMap_Icc zero_lt_one hcd.le]
    have hσψ : ContinuousOn (σ ∘ ψ) (Icc 0 1) :=
      hcont.comp (contDiff_affineIntervalMap 0 1 c d 1).continuous.continuousOn hψ_maps
    have hf_cont : ContinuousOn f (Icc 0 1) := fun u hu ↦ by
      have hψu_off := hoff (ψ u) (hψ_maps hu)
      have hr_pos := (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mp
        hψu_off
      have hev : ∀ᶠ u' in 𝓝[Icc 0 1] u, f u' = f u := by
        filter_upwards [(hσψ u hu).eventually (Metric.ball_mem_nhds _ hr_pos)] with u' hu'
        dsimp only [f]; rw [(hγ.ball_subset_metricCompl_and_index_eq hψu_off).2 (σ (ψ u')) hu']
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
    have hf01 : ∀ u ∈ Icc (0 : ℝ) 1, f u = 0 ∨ f u = 1 := fun u _ ↦ by
      rcases jordanCurveIndex_eq_zero_or_one γ a b (σ (ψ u)) with h0 | h1
      · exact Or.inl (by simp [f, h0])
      · exact Or.inr (by simp [f, h1])
    set u₀ : ℝ := affineIntervalMap c d 0 1 t
    have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := by
      rw [← image_affineIntervalMap_Icc hcd zero_le_one]; exact mem_image_of_mem _ ht
    have hconst := constant_of_continuousOn_Icc_zero_one hf_cont hf01 hu₀
    simp only [f, show ψ u₀ = t from affineIntervalMap_symm_apply hcd zero_lt_one t,
      show ψ 0 = c from affineIntervalMap_left 0 1 c d] at hconst
    exact Nat.cast_injective hconst

/-- A **link** joining `z` and `z'` in `ℂ`: a pointwise continuous map `σ` on a proper compact
interval `[a, b]` (`a < b`) with `σ a = z` and `σ b = z'`. -/
def IsCurveLink (σ : ℝ → ℂ) (a b : ℝ) (z z' : ℂ) : Prop :=
  a < b ∧ ContinuousOn σ (Icc a b) ∧ σ a = z ∧ σ b = z'

theorem isCurveLink_def (σ : ℝ → ℂ) (a b : ℝ) (z z' : ℂ) :
    IsCurveLink σ a b z z' ↔ a < b ∧ ContinuousOn σ (Icc a b) ∧ σ a = z ∧ σ b = z' := by rfl

@[simp, grind =]
theorem isCurveLink_iff {σ : ℝ → ℂ} {a b : ℝ} {z z' : ℂ} :
    IsCurveLink σ a b z z' ↔ a < b ∧ ContinuousOn σ (Icc a b) ∧ σ a = z ∧ σ b = z' := by rfl

/-- Strict inequality `a < b` of the parameter endpoints of a curve link. -/
theorem IsCurveLink.lt {σ : ℝ → ℂ} {a b : ℝ} {z z' : ℂ} (h : IsCurveLink σ a b z z') : a < b :=
  h.1

/-- Pointwise continuity of a curve link on `[a, b]`. -/
theorem IsCurveLink.continuousOn {σ : ℝ → ℂ} {a b : ℝ} {z z' : ℂ} (h : IsCurveLink σ a b z z') :
    ContinuousOn σ (Icc a b) := h.2.1

/-- Initial value `σ a = z` of a curve link. -/
theorem IsCurveLink.apply_left {σ : ℝ → ℂ} {a b : ℝ} {z z' : ℂ} (h : IsCurveLink σ a b z z') :
    σ a = z := h.2.2.1

/-- Terminal value `σ b = z'` of a curve link. -/
theorem IsCurveLink.apply_right {σ : ℝ → ℂ} {a b : ℝ} {z z' : ℂ} (h : IsCurveLink σ a b z z') :
    σ b = z' := h.2.2.2

/-- If two points `z, z'` are joined by a link `σ` whose image lies in `-car(γ)` for a
parameterized Jordan curve `γ`, then `z` and `z'` have the same Jordan curve index. -/
theorem IsParamJordanCurve.jordanCurveIndex_eq_of_isCurveLink
    {γ : ℝ → ℂ} {a b c d : ℝ} (hγ : IsParamJordanCurve γ a b)
    {σ : ℝ → ℂ} {z z' : ℂ} (hσ : IsCurveLink σ c d z z')
    (hoff : ∀ t ∈ Icc c d, σ t ∈ metricCompl (pathCarrier γ a b)) :
    jordanCurveIndex γ a b z = jordanCurveIndex γ a b z' := by
  rw [← hσ.2.2.1, ← hσ.2.2.2]
  exact (hγ.jordanCurveIndex_comp_eq_of_continuousOn hσ.2.1 hoff ⟨hσ.1.le, le_rfl⟩).symm

end IndexLinks

/-! ### 3. Canonical tangent and normal lines at smooth points -/

section TangentAndNormalLines

/-- The **tangent line** $\gamma(t_0) + \mathbb{R} \gamma'(t_0)$ to a curve $\gamma : \mathbb{R}
\to \mathbb{C}$ at parameter $t_0$. -/
def tangentLineAt (γ : ℝ → ℂ) (t₀ : ℝ) : Set ℂ :=
  lineThrough (γ t₀) (deriv γ t₀)

theorem tangentLineAt_def (γ : ℝ → ℂ) (t₀ : ℝ) :
    tangentLineAt γ t₀ = lineThrough (γ t₀) (deriv γ t₀) := by rfl

/-- The **normal line** $\gamma(t_0) + \mathbb{R} (i \gamma'(t_0))$ to a curve $\gamma :
\mathbb{R} \to \mathbb{C}$ at parameter $t_0$. -/
def normalLineAt (γ : ℝ → ℂ) (t₀ : ℝ) : Set ℂ :=
  lineThrough (γ t₀) (Complex.I * deriv γ t₀)

theorem normalLineAt_def (γ : ℝ → ℂ) (t₀ : ℝ) :
    normalLineAt γ t₀ = lineThrough (γ t₀) (Complex.I * deriv γ t₀) := by rfl

/-- The **tangent line** to a curve $\gamma$ on $[a, b]$ at a point $\zeta_0 \in \mathbb{C}$,
evaluated at `Function.invFunOn γ (Set.Ioo a b) ζ₀`. -/
def tangentLineAtPoint (γ : ℝ → ℂ) (a b : ℝ) (ζ₀ : ℂ) : Set ℂ :=
  tangentLineAt γ (Function.invFunOn γ (Ioo a b) ζ₀)

theorem tangentLineAtPoint_def (γ : ℝ → ℂ) (a b : ℝ) (ζ₀ : ℂ) :
    tangentLineAtPoint γ a b ζ₀ = tangentLineAt γ (Function.invFunOn γ (Ioo a b) ζ₀) := by rfl

/-- The **normal line** to a curve $\gamma$ on $[a, b]$ at a point $\zeta_0 \in \mathbb{C}$,
evaluated at `Function.invFunOn γ (Set.Ioo a b) ζ₀`. -/
def normalLineAtPoint (γ : ℝ → ℂ) (a b : ℝ) (ζ₀ : ℂ) : Set ℂ :=
  normalLineAt γ (Function.invFunOn γ (Ioo a b) ζ₀)

theorem normalLineAtPoint_def (γ : ℝ → ℂ) (a b : ℝ) (ζ₀ : ℂ) :
    normalLineAtPoint γ a b ζ₀ = normalLineAt γ (Function.invFunOn γ (Ioo a b) ζ₀) := by rfl

/-- Under `SatisfiesJ1 γ a b`, `tangentLineAtPoint γ a b (γ t₀) = tangentLineAt γ t₀` for every
`t₀ ∈ (a, b)`. -/
@[simp]
theorem SatisfiesJ1.tangentLineAtPoint_apply {γ : ℝ → ℂ} {a b t₀ : ℝ}
    (hJ1 : SatisfiesJ1 γ a b) (ht₀ : t₀ ∈ Ioo a b) :
    tangentLineAtPoint γ a b (γ t₀) = tangentLineAt γ t₀ := by
  rw [tangentLineAtPoint_def, hJ1.invFunOn_Ioo_apply ht₀]

/-- Under `SatisfiesJ1 γ a b`, `normalLineAtPoint γ a b (γ t₀) = normalLineAt γ t₀` for every
`t₀ ∈ (a, b)`. -/
@[simp]
theorem SatisfiesJ1.normalLineAtPoint_apply {γ : ℝ → ℂ} {a b t₀ : ℝ}
    (hJ1 : SatisfiesJ1 γ a b) (ht₀ : t₀ ∈ Ioo a b) :
    normalLineAtPoint γ a b (γ t₀) = normalLineAt γ t₀ := by
  rw [normalLineAtPoint_def, hJ1.invFunOn_Ioo_apply ht₀]

/-- At any smooth parameter `t₀`, `tangentLineAt γ t₀` is a planar line. -/
theorem IsSmoothParamAt.isLine_tangentLineAt {γ : ℝ → ℂ} {a b t₀ : ℝ}
    (h : IsSmoothParamAt γ a b t₀) : IsLine (tangentLineAt γ t₀) :=
  isLine_lineThrough h.deriv_ne_zero

/-- At any smooth parameter `t₀`, `normalLineAt γ t₀` is a planar line. -/
theorem IsSmoothParamAt.isLine_normalLineAt {γ : ℝ → ℂ} {a b t₀ : ℝ}
    (h : IsSmoothParamAt γ a b t₀) : IsLine (normalLineAt γ t₀) :=
  isLine_lineThrough (mul_ne_zero Complex.I_ne_zero h.deriv_ne_zero)

/-- At any smooth parameter `t₀`, the normal line and tangent line intersect uniquely at
`γ t₀`. -/
theorem IsSmoothParamAt.intersectsUniquelyAt_normal_tangent {γ : ℝ → ℂ} {a b t₀ : ℝ}
    (h : IsSmoothParamAt γ a b t₀) :
    IntersectsUniquelyAt (normalLineAt γ t₀) (tangentLineAt γ t₀) (γ t₀) := by
  rw [normalLineAt_def, tangentLineAt_def,
    intersectsUniquelyAt_lineThrough_iff (mul_ne_zero Complex.I_ne_zero h.deriv_ne_zero)
      h.deriv_ne_zero]
  have him : (Complex.I * deriv γ t₀ * star (deriv γ t₀)).im = ‖deriv γ t₀‖ ^ 2 := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.I_mul_im, Complex.ofReal_re]
  rw [him]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr h.deriv_ne_zero)

/-- At any smooth point `ζ₀` of a curve satisfying `SatisfiesJ1`, `tangentLineAtPoint γ a b ζ₀`
is a planar line. -/
theorem IsSmoothPointOf.isLine_tangentLineAtPoint {γ : ℝ → ℂ} {a b : ℝ} {ζ₀ : ℂ}
    (h : IsSmoothPointOf γ a b ζ₀) (hJ1 : SatisfiesJ1 γ a b) :
    IsLine (tangentLineAtPoint γ a b ζ₀) := by
  obtain ⟨t₀, ht₀, rfl⟩ := isSmoothPointOf_iff.mp h
  rw [hJ1.tangentLineAtPoint_apply ht₀.mem_Ioo]; exact ht₀.isLine_tangentLineAt

/-- At any smooth point `ζ₀` of a curve satisfying `SatisfiesJ1`, `normalLineAtPoint γ a b ζ₀`
is a planar line. -/
theorem IsSmoothPointOf.isLine_normalLineAtPoint {γ : ℝ → ℂ} {a b : ℝ} {ζ₀ : ℂ}
    (h : IsSmoothPointOf γ a b ζ₀) (hJ1 : SatisfiesJ1 γ a b) :
    IsLine (normalLineAtPoint γ a b ζ₀) := by
  obtain ⟨t₀, ht₀, rfl⟩ := isSmoothPointOf_iff.mp h
  rw [hJ1.normalLineAtPoint_apply ht₀.mem_Ioo]; exact ht₀.isLine_normalLineAt

/-- At any smooth point `ζ₀` of a curve satisfying `SatisfiesJ1`, `normalLineAtPoint γ a b ζ₀` and
`tangentLineAtPoint γ a b ζ₀` intersect uniquely at `ζ₀`. -/
theorem IsSmoothPointOf.intersectsUniquelyAt_normalLineAtPoint_tangentLineAtPoint
    {γ : ℝ → ℂ} {a b : ℝ} {ζ₀ : ℂ} (h : IsSmoothPointOf γ a b ζ₀) (hJ1 : SatisfiesJ1 γ a b) :
    IntersectsUniquelyAt (normalLineAtPoint γ a b ζ₀) (tangentLineAtPoint γ a b ζ₀) ζ₀ := by
  obtain ⟨t₀, ht₀, rfl⟩ := isSmoothPointOf_iff.mp h
  rw [hJ1.normalLineAtPoint_apply ht₀.mem_Ioo, hJ1.tangentLineAtPoint_apply ht₀.mem_Ioo]
  exact ht₀.intersectsUniquelyAt_normal_tangent

end TangentAndNormalLines

end Papers.arxiv_2502_09784

end

end
