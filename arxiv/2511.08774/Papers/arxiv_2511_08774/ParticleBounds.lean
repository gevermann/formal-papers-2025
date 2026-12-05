module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.SmoothedParticle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Regularity Assumption and A Priori Particle ODE Bounds (Section 3.2)

Formalization in Lean with standard axioms of Assumption `assump_reg` and Lemma
`lemma_bound_wk_rhok` of Section 3.2 of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*.

## Main declarations

* `Papers.arxiv_2511_08774.HasRegData`: regularity assumption `assump_reg` on `V = Φ(Ω_ℓ)`.
* `Papers.arxiv_2511_08774.HasRegData.of_contDiffOn`: convenience constructor from `C^2 ∩ W^{2,∞}`
  velocity data.
* `Papers.arxiv_2511_08774.lemma_bound_wk_rhok`: uniform bounds and second-order regularity
  estimates on `ω_k(s)` and `ρ_k(s)` on `[t, T] ⊂ (-ℓ, +∞)`.

## Source correspondence

Formalizes Assumption `assump_reg` and Lemma `lemma_bound_wk_rhok` from Section 3.2 of
`arXiv:2511.08774v1`.

## Formalization Notes

None for Assumption `assump_reg` and Lemma `lemma_bound_wk_rhok` (pointwise boundedness of `g` is
included explicitly in `HasRegData` so evaluation at boundary lattice nodes `ξ_k = k ε` is
well-defined).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2511_08774

open TauCeti

section ParticleBounds

variable {d : ℕ}

/-- Regularity assumption `assump_reg` (Section 3.2) on an open set `V = Φ(Ω_ℓ)`:
`${\bf a} \in C^1(V) \cap W^{2,\infty}(V)$`, `$g \in L^\infty(\mathbb{R}^{d-1})$` (bounded
everywhere so lattice evaluations `$g(\xi_k)$` are uniformly controlled), and
`$a_0, S \in C^1(V) \cap W^{1,\infty}(V)$`. -/
structure HasRegData {d : ℕ} (V : Set (CoordinateSpace d))
    (a : CoordinateSpace d → CoordinateSpace d)
    (g : CoordinateSpace (d - 1) → ℝ)
    (a₀ S : CoordinateSpace d → ℝ) : Prop where
  a_contDiff : ContDiffOn ℝ 1 a V
  a_memLp : MemLp a ⊤ (volume.restrict V)
  fderiv_a_memLp : MemLp (fderiv ℝ a) ⊤ (volume.restrict V)
  fderiv_a_lip : ∃ K : ℝ≥0,
    ∀ x ∈ V, ∀ r > 0, ball x r ⊆ V → LipschitzOnWith K (fderiv ℝ a) (ball x r)
  g_memLp : MemLp g ⊤ volume
  g_bdd : ∃ Mg : ℝ, ∀ ξ : CoordinateSpace (d - 1), |g ξ| ≤ Mg
  a0_contDiff : ContDiffOn ℝ 1 a₀ V
  a0_memLp : MemLp a₀ ⊤ (volume.restrict V)
  fderiv_a0_memLp : MemLp (fderiv ℝ a₀) ⊤ (volume.restrict V)
  S_contDiff : ContDiffOn ℝ 1 S V
  S_memLp : MemLp S ⊤ (volume.restrict V)
  fderiv_S_memLp : MemLp (fderiv ℝ S) ⊤ (volume.restrict V)

private lemma norm_le_of_continuousOn_memLp_top {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {V : Set (CoordinateSpace n)} (hV : IsOpen V)
    {f : CoordinateSpace n → F} (hfc : ContinuousOn f V)
    (hfm : MemLp f ⊤ (volume.restrict V)) :
    ∃ M ≥ 0, ∀ x ∈ V, ‖f x‖ ≤ M := by
  let M : ℝ := (eLpNorm f ⊤ (volume.restrict V)).toReal
  refine ⟨M, ENNReal.toReal_nonneg, fun x hx ↦ ?_⟩
  by_contra hlt
  have hMlt : M < ‖f x‖ := not_le.mp hlt
  have hW_open : IsOpen (V ∩ f ⁻¹' {w : F | M < ‖w‖}) := by
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    have hcy : ContinuousAt f y := hfc.continuousAt (hV.mem_nhds hy.1)
    exact Filter.inter_mem (hV.mem_nhds hy.1)
      (hcy.preimage_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hy.2))
  have hpos_vol : 0 < volume (V ∩ f ⁻¹' {w : F | M < ‖w‖}) :=
    hW_open.measure_pos volume ⟨x, hx, hMlt⟩
  have hres_pos : 0 < volume.restrict V (V ∩ f ⁻¹' {w : F | M < ‖w‖}) := by
    rw [Measure.restrict_apply hW_open.measurableSet, inter_assoc, inter_comm _ V, ← inter_assoc,
      inter_self]
    exact hpos_vol
  have hae : ∀ᵐ y ∂(volume.restrict V), ‖f y‖ ≤ M := by
    have h1 := MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := volume.restrict V)
    rw [← MeasureTheory.eLpNorm_exponent_top hfm.aestronglyMeasurable] at h1
    have htop : eLpNorm f ⊤ (volume.restrict V) ≠ ⊤ := hfm.eLpNorm_lt_top.ne
    filter_upwards [h1] with y hy
    have heq : ENNReal.ofReal M = eLpNorm f ⊤ (volume.restrict V) := ENNReal.ofReal_toReal htop
    rw [← heq, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hy
    exact hy
  have hmeas_zero : volume.restrict V {y | ¬ ‖f y‖ ≤ M} = 0 := ae_iff.mp hae
  have hsub : V ∩ f ⁻¹' {w : F | M < ‖w‖} ⊆ {y | ¬ ‖f y‖ ≤ M} := fun y hy ↦ not_le.mpr hy.2
  exact hres_pos.ne' (le_antisymm ((measure_mono hsub).trans hmeas_zero.le) bot_le)

lemma HasRegData.exists_norm_a_le {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ M ≥ 0, ∀ x ∈ V, ‖a x‖ ≤ M :=
  norm_le_of_continuousOn_memLp_top hV hreg.a_contDiff.continuousOn hreg.a_memLp

lemma HasRegData.exists_norm_fderiv_a_le {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ M ≥ 0, ∀ x ∈ V, ‖fderiv ℝ a x‖ ≤ M :=
  norm_le_of_continuousOn_memLp_top hV
    (hreg.a_contDiff.continuousOn_fderiv_of_isOpen hV le_rfl) hreg.fderiv_a_memLp

lemma HasRegData.exists_norm_a0_le {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ M ≥ 0, ∀ x ∈ V, |a₀ x| ≤ M := by
  simpa only [Real.norm_eq_abs] using
    norm_le_of_continuousOn_memLp_top hV hreg.a0_contDiff.continuousOn hreg.a0_memLp

lemma HasRegData.exists_norm_fderiv_a0_le {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ M ≥ 0, ∀ x ∈ V, ‖fderiv ℝ a₀ x‖ ≤ M :=
  norm_le_of_continuousOn_memLp_top hV
    (hreg.a0_contDiff.continuousOn_fderiv_of_isOpen hV le_rfl) hreg.fderiv_a0_memLp

lemma HasRegData.exists_norm_S_le {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ M ≥ 0, ∀ x ∈ V, |S x| ≤ M := by
  simpa only [Real.norm_eq_abs] using
    norm_le_of_continuousOn_memLp_top hV hreg.S_contDiff.continuousOn hreg.S_memLp

lemma HasRegData.exists_norm_fderiv_S_le {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ M ≥ 0, ∀ x ∈ V, ‖fderiv ℝ S x‖ ≤ M :=
  norm_le_of_continuousOn_memLp_top hV
    (hreg.S_contDiff.continuousOn_fderiv_of_isOpen hV le_rfl) hreg.fderiv_S_memLp

lemma HasRegData.exists_abs_g_le {V : Set (CoordinateSpace d)}
    {a : CoordinateSpace d → CoordinateSpace d} {g : CoordinateSpace (d - 1) → ℝ}
    {a₀ S : CoordinateSpace d → ℝ} (hreg : HasRegData V a g a₀ S) :
    ∃ Mg ≥ 0, ∀ ξ : CoordinateSpace (d - 1), |g ξ| ≤ Mg := by
  obtain ⟨Mg, hMg⟩ := hreg.g_bdd
  exact ⟨max Mg 0, le_max_right _ _, fun ξ ↦ (hMg ξ).trans (le_max_left _ _)⟩

/-- Convenience constructor building `HasRegData` from `C^2` velocity with uniformly bounded second
derivative, continuous bounded `g`, and `C^1 ∩ W^{1,∞}` reaction/source data. -/
lemma HasRegData.of_contDiffOn {V : Set (CoordinateSpace d)} (hV : IsOpen V)
    {a : CoordinateSpace d → CoordinateSpace d} (ha2 : ContDiffOn ℝ 2 a V)
    (ha_mem : MemLp a ⊤ (volume.restrict V))
    (hda_mem : MemLp (fderiv ℝ a) ⊤ (volume.restrict V))
    (hd2a_mem : MemLp (iteratedFDeriv ℝ 2 a) ⊤ (volume.restrict V))
    {g : CoordinateSpace (d - 1) → ℝ} (hg_cont : Continuous g) (hg_mem : MemLp g ⊤ volume)
    {a₀ S : CoordinateSpace d → ℝ}
    (ha0_cd : ContDiffOn ℝ 1 a₀ V) (ha0_mem : MemLp a₀ ⊤ (volume.restrict V))
    (hda0_mem : MemLp (fderiv ℝ a₀) ⊤ (volume.restrict V))
    (hS_cd : ContDiffOn ℝ 1 S V) (hS_mem : MemLp S ⊤ (volume.restrict V))
    (hdS_mem : MemLp (fderiv ℝ S) ⊤ (volume.restrict V)) :
    HasRegData V a g a₀ S := by
  have hd2_cont : ContinuousOn (iteratedFDeriv ℝ 2 a) V :=
    ContinuousOn.continuousOn_iteratedFDeriv ha2 hV le_rfl
  obtain ⟨K, hK0, hK⟩ := norm_le_of_continuousOn_memLp_top hV hd2_cont hd2a_mem
  obtain ⟨Mg, _, hMg⟩ := norm_le_of_continuousOn_memLp_top isOpen_univ hg_cont.continuousOn
    (by simpa [Measure.restrict_univ] using hg_mem)
  let K₀ : ℝ≥0 := ⟨K, hK0⟩
  refine ⟨ha2.of_le (by norm_num), ha_mem, hda_mem, ⟨K₀, fun x hx r hr hball ↦ ?_⟩,
    hg_mem, ⟨Mg, fun ξ ↦ by simpa [Real.norm_eq_abs] using hMg ξ (mem_univ ξ)⟩,
    ha0_cd, ha0_mem, hda0_mem, hS_cd, hS_mem, hdS_mem⟩
  refine (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ ((ha2.fderiv_of_isOpen hV (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hV.mem_nhds (hball hy)))
    (fun y hy ↦ ?_)
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one (f := fderiv ℝ a),
    norm_iteratedFDeriv_fderiv]
  exact hK y (hball hy)

private lemma abs_fderivDivergence_le {a : CoordinateSpace d → CoordinateSpace d}
    {x : CoordinateSpace d} (ha : DifferentiableAt ℝ a x) :
    |MeasureTheory.fderivDivergence a x| ≤ (d : ℝ) * ‖fderiv ℝ a x‖ := by
  rw [MeasureTheory.fderivDivergence_apply]
  calc |∑ j : Fin d, fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j 1)|
      ≤ ∑ j : Fin d, |fderiv ℝ (fun y ↦ a y j) x (EuclideanSpace.single j 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ‖fderiv ℝ a x‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x ha.hasFDerivAt
        change |fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) x
            (EuclideanSpace.single j (1 : ℝ))| ≤ ‖fderiv ℝ a x‖
        rw [hp.fderiv, ← Real.norm_eq_abs]
        calc ‖(((fderiv ℝ a x) (EuclideanSpace.single j (1 : ℝ))) j : ℝ)‖
            ≤ ‖(fderiv ℝ a x) (EuclideanSpace.single j (1 : ℝ))‖ :=
              PiLp.norm_apply_le _ j
          _ ≤ ‖fderiv ℝ a x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
              (fderiv ℝ a x).le_opNorm _
          _ ≤ ‖fderiv ℝ a x‖ * 1 := by
              gcongr; rw [PiLp.norm_single, norm_one]
          _ = ‖fderiv ℝ a x‖ := mul_one _
    _ = (d : ℝ) * ‖fderiv ℝ a x‖ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma abs_fderivDivergence_sub_le {a : CoordinateSpace d → CoordinateSpace d}
    {x y : CoordinateSpace d} (hx : DifferentiableAt ℝ a x) (hy : DifferentiableAt ℝ a y) :
    |MeasureTheory.fderivDivergence a x - MeasureTheory.fderivDivergence a y| ≤
      (d : ℝ) * ‖fderiv ℝ a x - fderiv ℝ a y‖ := by
  rw [MeasureTheory.fderivDivergence_apply, MeasureTheory.fderivDivergence_apply,
    ← Finset.sum_sub_distrib]
  calc |∑ j : Fin d, (fderiv ℝ (fun z ↦ a z j) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun z ↦ a z j) y (EuclideanSpace.single j 1))|
      ≤ ∑ j : Fin d, |fderiv ℝ (fun z ↦ a z j) x (EuclideanSpace.single j 1) -
          fderiv ℝ (fun z ↦ a z j) y (EuclideanSpace.single j 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, ‖fderiv ℝ a x - fderiv ℝ a y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpx := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hx.hasFDerivAt
        have hpy := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y hy.hasFDerivAt
        change |fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) x
            (EuclideanSpace.single j (1 : ℝ)) -
            fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ a) y
              (EuclideanSpace.single j (1 : ℝ))| ≤ ‖fderiv ℝ a x - fderiv ℝ a y‖
        rw [hpx.fderiv, hpy.fderiv, ← Real.norm_eq_abs]
        calc ‖(((fderiv ℝ a x - fderiv ℝ a y) (EuclideanSpace.single j (1 : ℝ))) j : ℝ)‖
            ≤ ‖(fderiv ℝ a x - fderiv ℝ a y) (EuclideanSpace.single j (1 : ℝ))‖ :=
              PiLp.norm_apply_le _ j
          _ ≤ ‖fderiv ℝ a x - fderiv ℝ a y‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
              (fderiv ℝ a x - fderiv ℝ a y).le_opNorm _
          _ ≤ ‖fderiv ℝ a x - fderiv ℝ a y‖ * 1 := by
              gcongr; rw [PiLp.norm_single, norm_one]
          _ = ‖fderiv ℝ a x - fderiv ℝ a y‖ := mul_one _
    _ = (d : ℝ) * ‖fderiv ℝ a x - fderiv ℝ a y‖ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma lipschitzOn_comp_curve_of_ball_lipschitz
    {W : Type*} [NormedAddCommGroup W] {F : CoordinateSpace d → W}
    {V : Set (CoordinateSpace d)} (hV : IsOpen V) {K : ℝ≥0}
    (hF_lip : ∀ x ∈ V, ∀ r > 0, ball x r ⊆ V → LipschitzOnWith K F (ball x r))
    {γ : ℝ → CoordinateSpace d} {t' T' M_γ : ℝ} (ht'T' : t' ≤ T')
    (hγ_mem : ∀ s ∈ Icc t' T', γ s ∈ V)
    (hγ_lip : ∀ s₁ ∈ Icc t' T', ∀ s₂ ∈ Icc t' T', ‖γ s₁ - γ s₂‖ ≤ M_γ * |s₁ - s₂|)
    (hM_γ : 0 ≤ M_γ) :
    LipschitzOnWith (Real.toNNReal ((K : ℝ) * M_γ)) (fun s ↦ F (γ s)) (Icc t' T') := by
  have hγ_cont : ContinuousOn γ (Icc t' T') := fun s hs ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M_γ + 1), div_pos hε (by linarith), fun τ hτ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖γ τ - γ s‖ ≤ M_γ * |τ - s| := hγ_lip τ hτ s hs
      _ ≤ (M_γ + 1) * |τ - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M_γ + 1) * (ε / (M_γ + 1)) := mul_lt_mul_of_pos_left hdist (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  have hcomp_V : γ '' Icc t' T' ⊆ V := by rintro _ ⟨s, hs, rfl⟩; exact hγ_mem s hs
  have hcov : γ '' Icc t' T' ⊆ ⋃ p : {x : CoordinateSpace d // x ∈ V},
      ball p.1 ((Classical.choose (Metric.isOpen_iff.mp hV p.1 p.2)) / 2) := by
    rintro y hy
    have hyV : y ∈ V := hcomp_V hy
    let r := Classical.choose (Metric.isOpen_iff.mp hV y hyV)
    have hr : 0 < r := (Classical.choose_spec (Metric.isOpen_iff.mp hV y hyV)).1
    exact Set.mem_iUnion.mpr ⟨⟨y, hyV⟩, mem_ball_self (half_pos hr)⟩
  obtain ⟨S, hS⟩ := (isCompact_Icc.image_of_continuousOn hγ_cont).elim_finite_subcover _
    (fun _ ↦ isOpen_ball) hcov
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have h0 : γ t' ∈ γ '' Icc t' T' := ⟨t', ⟨le_rfl, ht'T'⟩, rfl⟩
    have h0' := hS h0
    simp [hEmp] at h0'
  let rad : {x : CoordinateSpace d // x ∈ V} → ℝ := fun p ↦
    (Classical.choose (Metric.isOpen_iff.mp hV p.1 p.2)) / 2
  have hrad_pos : ∀ p, 0 < rad p := fun p ↦
    half_pos (Classical.choose_spec (Metric.isOpen_iff.mp hV p.1 p.2)).1
  let r₀ : ℝ := S.inf' hS_ne rad
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ hrad_pos p
  let δ₀ : ℝ := r₀ / (2 * (M_γ + 1))
  have hδ₀ : 0 < δ₀ := div_pos hr₀ (by positivity)
  have hloc : ∀ u ∈ Icc t' T', ∀ v ∈ Icc t' T', |u - v| ≤ δ₀ →
      ‖F (γ u) - F (γ v)‖ ≤ (K : ℝ) * M_γ * |u - v| := by
    intro u hu v hv huv
    have hu_img : γ u ∈ γ '' Icc t' T' := ⟨u, hu, rfl⟩
    obtain ⟨p, hpS, hup⟩ := Set.mem_iUnion₂.mp (hS hu_img)
    let r := Classical.choose (Metric.isOpen_iff.mp hV p.1 p.2)
    have hr_spec := Classical.choose_spec (Metric.isOpen_iff.mp hV p.1 p.2)
    have hball_sub : ball p.1 r ⊆ V := hr_spec.2
    have hup' : dist (γ u) p.1 < r / 2 := hup
    have huv_dist : dist (γ v) (γ u) ≤ r₀ / 2 := by
      rw [dist_eq_norm]
      calc ‖γ v - γ u‖ ≤ M_γ * |v - u| := hγ_lip v hv u hu
        _ ≤ (M_γ + 1) * |u - v| := by rw [abs_sub_comm]; gcongr; linarith
        _ ≤ (M_γ + 1) * δ₀ := by gcongr
        _ = r₀ / 2 := by dsimp only [δ₀]; field_simp
    have hv_ball : γ v ∈ ball p.1 r := by
      rw [mem_ball]
      calc dist (γ v) p.1 ≤ dist (γ v) (γ u) + dist (γ u) p.1 := dist_triangle _ _ _
        _ < r₀ / 2 + r / 2 := add_lt_add_of_le_of_lt huv_dist hup'
        _ ≤ (r / 2) / 2 + r / 2 := by gcongr; exact Finset.inf'_le rad hpS
        _ < r := by linarith [hr_spec.1]
    have hu_ball : γ u ∈ ball p.1 r := by
      rw [mem_ball]
      exact hup'.trans (by linarith [hr_spec.1])
    have hlip_p := hF_lip p.1 p.2 r hr_spec.1 hball_sub
    have hdist_F := hlip_p.dist_le_mul (γ u) hu_ball (γ v) hv_ball
    rw [dist_eq_norm, dist_eq_norm] at hdist_F
    calc ‖F (γ u) - F (γ v)‖ ≤ (K : ℝ) * ‖γ u - γ v‖ := hdist_F
      _ ≤ (K : ℝ) * (M_γ * |u - v|) := mul_le_mul_of_nonneg_left (hγ_lip u hu v hv) K.coe_nonneg
      _ = (K : ℝ) * M_γ * |u - v| := (mul_assoc _ _ _).symm
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro s₁ hs₁ s₂ hs₂
  rw [Real.coe_toNNReal _ (mul_nonneg K.coe_nonneg hM_γ), Real.norm_eq_abs]
  wlog hs_le : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this hs₂ hs₁ (le_of_not_ge hs_le)
  obtain ⟨N, hN⟩ := exists_nat_gt ((s₂ - s₁) / δ₀)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let τ : ℕ → ℝ := fun i ↦ s₁ + (i : ℝ) / (M : ℝ) * (s₂ - s₁)
  have hτ_mem : ∀ i ≤ M, τ i ∈ Icc t' T' := fun i hi ↦ by
    have h01 : 0 ≤ (i : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg i) hM_pos.le
    have h11 : (i : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by exact_mod_cast hi)
    refine ⟨?_, ?_⟩
    · have : s₁ ≤ τ i := by dsimp only [τ]; nlinarith [sub_nonneg.mpr hs_le]
      exact hs₁.1.trans this
    · have : τ i ≤ s₂ := by dsimp only [τ]; nlinarith [sub_nonneg.mpr hs_le]
      exact this.trans hs₂.2
  have hτ0 : τ 0 = s₁ := by simp [τ]
  have hτM : τ M = s₂ := by simp [τ, hM_pos.ne']
  have hstep : ∀ i ∈ Finset.range M,
      ‖F (γ (τ (i + 1))) - F (γ (τ i))‖ ≤ (K : ℝ) * M_γ * (τ (i + 1) - τ i) := by
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    have hdiff : τ (i + 1) - τ i = (s₂ - s₁) / (M : ℝ) := by
      dsimp only [τ]; push_cast; ring
    have hdiff_nn : 0 ≤ τ (i + 1) - τ i := by
      rw [hdiff]; exact div_nonneg (sub_nonneg.mpr hs_le) hM_pos.le
    have hdiff_le : |τ (i + 1) - τ i| ≤ δ₀ := by
      rw [abs_of_nonneg hdiff_nn, hdiff, div_le_iff₀ hM_pos]
      have hdiv : (s₂ - s₁) / δ₀ < (M : ℝ) := by dsimp only [M]; push_cast; linarith
      calc s₂ - s₁ = ((s₂ - s₁) / δ₀) * δ₀ := (div_mul_cancel₀ _ hδ₀.ne').symm
        _ ≤ (M : ℝ) * δ₀ := mul_le_mul_of_nonneg_right hdiv.le hδ₀.le
        _ = δ₀ * (M : ℝ) := mul_comm _ _
    have hloc_i := hloc (τ (i + 1)) (hτ_mem (i + 1) hiM) (τ i) (hτ_mem i hiM.le) hdiff_le
    rwa [abs_of_nonneg hdiff_nn] at hloc_i
  have htele : F (γ s₂) - F (γ s₁) = ∑ i ∈ Finset.range M, (F (γ (τ (i + 1))) - F (γ (τ i))) := by
    rw [Finset.sum_range_sub (fun i ↦ F (γ (τ i))) M, hτM, hτ0]
  have htele_r : s₂ - s₁ = ∑ i ∈ Finset.range M, (τ (i + 1) - τ i) := by
    rw [Finset.sum_range_sub τ M, hτM, hτ0]
  rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hs_le), norm_sub_rev, htele]
  calc ‖∑ i ∈ Finset.range M, (F (γ (τ (i + 1))) - F (γ (τ i)))‖
      ≤ ∑ i ∈ Finset.range M, ‖F (γ (τ (i + 1))) - F (γ (τ i))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range M, (K : ℝ) * M_γ * (τ (i + 1) - τ i) := Finset.sum_le_sum hstep
    _ = (K : ℝ) * M_γ * (s₂ - s₁) := by rw [← Finset.mul_sum, htele_r]

/-- **Lemma `lemma_bound_wk_rhok`** (Section 3.2): under `assump_reg` on `V = Φ(Ω_ℓ)` and
`-\ell < t < 0 < T`, there exist constants `C₀, C₁, C₂, C₃₀, C₃₂ > 0` independent of `ε`, `h`,
and `k` such that for all `ε ≥ 0`, `k ∈ ℤ^{d-1}`, and `s ∈ [t, T]`:
- `C₀ ε^{d-1} ≤ ω_k(s) ≤ C₁ ε^{d-1}`;
- `ω_k'` is `(C₂ ε^{d-1})`-Lipschitz on `[t, T]` and `|ω_k''(s)| ≤ C₂ ε^{d-1}`;
- `|ρ_k(s)| ≤ C₃₀ ε^{d-1}` and `|ρ_k''(s)| ≤ C₃₂ ε^{d-1}`. -/
theorem lemma_bound_wk_rhok {hd : 2 ≤ d} {U : Set (CoordinateSpace d)} (hU : IsOpen U)
    {a : CoordinateSpace d → CoordinateSpace d} (ha : ContDiffOn ℝ 2 a U)
    {α β : ℝ} (hinc : HasIncomingBound hd a α β)
    {g : CoordinateSpace (d - 1) → ℝ} {S a₀ u : CoordinateSpace d → ℝ}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hΩ : omegaTube d ℓ ⊆ charDomain hd U a)
    (hreg : HasRegData (charFlow hd U a '' omegaTube d ℓ) a g a₀ S)
    (hu_diff : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ, DifferentiableAt ℝ u x)
    (hpde : ∀ x ∈ charFlow hd U a '' omegaTube d ℓ,
      MeasureTheory.fderivDivergence (fun y ↦ u y • a y) x + a₀ x * u x = S x)
    (hbc : ∀ ξ : CoordinateSpace (d - 1), u (toCoord hd 0 ξ) = g ξ)
    {t T : ℝ} (htℓ : -ℓ < t) (ht0 : t < 0) (h0T : 0 < T) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃₀ > 0, ∃ C₃₂ > 0,
      ∀ {ε : ℝ}, 0 ≤ ε → ∀ (k : Fin (d - 1) → ℤ),
        (∀ s ∈ Icc t T,
          C₀ * ε ^ (d - 1) ≤ partWeight hd U a ε k s ∧
          partWeight hd U a ε k s ≤ C₁ * ε ^ (d - 1)) ∧
        LipschitzOnWith (Real.toNNReal (C₂ * ε ^ (d - 1)))
          (fun s ↦ deriv (partWeight hd U a ε k) s) (Icc t T) ∧
        (∀ s ∈ Icc t T,
          |deriv (deriv (partWeight hd U a ε k)) s| ≤ C₂ * ε ^ (d - 1)) ∧
        (∀ s ∈ Icc t T, |partRho hd U a u ε k s| ≤ C₃₀ * ε ^ (d - 1)) ∧
        (∀ s ∈ Icc t T,
          |deriv (deriv (partRho hd U a u ε k)) s| ≤ C₃₂ * ε ^ (d - 1)) := by
  let V : Set (CoordinateSpace d) := charFlow hd U a '' omegaTube d ℓ
  have ha1 : ContDiffOn ℝ 1 a U := ha.of_le (by norm_num)
  have hV_open : IsOpen V := isOpen_image_charFlow_of_isOpen hU ha1 hinc (isOpen_omegaTube ℓ) hΩ
  obtain ⟨Ma, hMa_nn, hMa⟩ := hreg.exists_norm_a_le hV_open
  obtain ⟨Mda, hMda_nn, hMda⟩ := hreg.exists_norm_fderiv_a_le hV_open
  obtain ⟨K, hK⟩ := hreg.fderiv_a_lip
  obtain ⟨Mg, hMg_nn, hMg⟩ := hreg.exists_abs_g_le
  obtain ⟨Ma0, hMa0_0, hMa0⟩ := hreg.exists_norm_a0_le hV_open
  obtain ⟨Mda0, hMda0_0, hMda0⟩ := hreg.exists_norm_fderiv_a0_le hV_open
  obtain ⟨MS, hMS_nn, hMS⟩ := hreg.exists_norm_S_le hV_open
  obtain ⟨MdS, hMdS0, hMdS⟩ := hreg.exists_norm_fderiv_S_le hV_open
  let t' : ℝ := (-ℓ + t) / 2
  let T' : ℝ := T + 1
  have ht'ℓ : -ℓ < t' := by dsimp only [t']; linarith
  have ht't : t' < t := by dsimp only [t']; linarith
  have hTT' : T < T' := by dsimp only [T']; linarith
  have ht'0 : t' < 0 := ht't.trans ht0
  have h0T' : 0 < T' := h0T.trans hTT'
  let Mdiv : ℝ := (d : ℝ) * Mda
  have hMdiv0 : 0 ≤ Mdiv := mul_nonneg (Nat.cast_nonneg d) hMda_nn
  let C₀ : ℝ := α * Real.exp (-(Mdiv * (T - t)))
  let C₁ : ℝ := β * Real.exp (Mdiv * (T - t))
  let C₁' : ℝ := β * Real.exp (Mdiv * (T' - t'))
  have hC₀ : 0 < C₀ := mul_pos hinc.pos_alpha (Real.exp_pos _)
  have hC₁ : 0 < C₁ := mul_pos hinc.pos_beta (Real.exp_pos _)
  let C₂ : ℝ := max (((d : ℝ) * (K : ℝ) * Ma + Mdiv ^ 2) * C₁') 1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let E0 : ℝ := Real.exp (Ma0 * (T - t))
  let C₃₀ : ℝ := max (E0 * (β * Mg + (T - t) * (C₁ * MS * E0))) 1
  have hC₃₀ : 0 < C₃₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  let C₃₁ : ℝ := Ma0 * C₃₀ + MS * C₁
  let C₃₂ : ℝ := max (Mda0 * Ma * C₃₀ + Ma0 * C₃₁ + Mdiv * C₁ * MS + C₁ * MdS * Ma) 1
  have hC₃₂ : 0 < C₃₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃₀, hC₃₀, C₃₂, hC₃₂, fun {ε} hε k ↦ ?_⟩
  have hε_pow : 0 ≤ ε ^ (d - 1) := pow_nonneg hε (d - 1)
  have hmem_V : ∀ {s : ℝ}, -ℓ < s → partPos hd U a ε k s ∈ V := fun {s} hs ↦
    ⟨(s, transverseNode d ε k), (mem_omegaTube_iff.mpr hs), (partPos_def hd U a ε k s).symm⟩
  have hmem_dom : ∀ {s : ℝ}, -ℓ < s → (s, transverseNode d ε k) ∈ charDomain hd U a :=
    fun {s} hs ↦ hΩ (mem_omegaTube_iff.mpr hs)
  have hdiv_bound : ∀ y ∈ V, |MeasureTheory.fderivDivergence a y| ≤ Mdiv := fun y hy ↦ by
    have hdiff : DifferentiableAt ℝ a y :=
      (hreg.a_contDiff.differentiableOn one_ne_zero).differentiableAt (hV_open.mem_nhds hy)
    exact (abs_fderivDivergence_le hdiff).trans
      (mul_le_mul_of_nonneg_left (hMda y hy) (by positivity))
  obtain ⟨hode, _⟩ := prop_syst_u_k hU ha hℓ hΩ hu_diff hpde hbc ε k
  obtain ⟨hrho_ode, hrho_init⟩ := corr_syst_rho_k hU ha hℓ hΩ hu_diff hpde hbc ε k
  have hw_bounds_gen : ∀ {a₁ b₁ : ℝ}, -ℓ < a₁ → a₁ < 0 → 0 < b₁ → ∀ s ∈ Icc a₁ b₁,
      α * Real.exp (-(Mdiv * (b₁ - a₁))) * ε ^ (d - 1) ≤ partWeight hd U a ε k s ∧
      partWeight hd U a ε k s ≤ β * Real.exp (Mdiv * (b₁ - a₁)) * ε ^ (d - 1) := by
    intro a₁ b₁ ha₁ℓ ha₁0 hb₁0 s hs
    have hsℓ : -ℓ < s := ha₁ℓ.trans_le hs.1
    rw [partWeight_def, det_fderiv_charFlow_eq_exp hU ha (hmem_dom hsℓ)]
    have hI_int : |∫ τ in (0 : ℝ)..s,
        MeasureTheory.fderivDivergence a (charFlow hd U a (τ, transverseNode d ε k))| ≤
        Mdiv * (b₁ - a₁) := by
      have hle_M : ∀ τ ∈ uIoc 0 s,
          ‖MeasureTheory.fderivDivergence a
            (charFlow hd U a (τ, transverseNode d ε k))‖ ≤ Mdiv := by
        intro τ hτ
        have hτ' := Set.uIoc_subset_uIcc hτ
        have hτℓ : -ℓ < τ := by
          rcases le_total 0 s with h0s | hs0
          · rw [uIcc_of_le h0s] at hτ'; linarith [hτ'.1, ha₁ℓ, ha₁0]
          · rw [uIcc_of_ge hs0] at hτ'; linarith [hτ'.1, hs.1, ha₁ℓ]
        have hτV : charFlow hd U a (τ, transverseNode d ε k) ∈ V := by
          rw [← partPos_def]; exact hmem_V hτℓ
        simpa only [Real.norm_eq_abs] using hdiv_bound _ hτV
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hle_M
      rw [Real.norm_eq_abs] at hint_le
      have hs_abs : |s - 0| ≤ b₁ - a₁ := by
        rw [sub_zero, abs_le]
        exact ⟨by linarith [hs.1, hb₁0], by linarith [hs.2, ha₁0]⟩
      exact hint_le.trans (mul_le_mul_of_nonneg_left hs_abs hMdiv0)
    have hexp_ge : Real.exp (-(Mdiv * (b₁ - a₁))) ≤ Real.exp (∫ τ in (0 : ℝ)..s,
        MeasureTheory.fderivDivergence a (charFlow hd U a (τ, transverseNode d ε k))) :=
      Real.exp_le_exp.mpr (abs_le.mp hI_int).1
    have hexp_le : Real.exp (∫ τ in (0 : ℝ)..s,
        MeasureTheory.fderivDivergence a (charFlow hd U a (τ, transverseNode d ε k))) ≤
        Real.exp (Mdiv * (b₁ - a₁)) :=
      Real.exp_le_exp.mpr (abs_le.mp hI_int).2
    have ha₁_low := hinc.alpha_le_firstCoord (transverseNode d ε k)
    have ha₁_high : firstCoord (a (toCoord hd 0 (transverseNode d ε k))) ≤ β := by
      have hfc_le : firstCoord (a (toCoord hd 0 (transverseNode d ε k))) ≤
          ‖a (toCoord hd 0 (transverseNode d ε k))‖ := by
        rw [firstCoord_apply hd]
        exact (le_abs_self _).trans
          (PiLp.norm_apply_le (a (toCoord hd 0 (transverseNode d ε k))) ⟨0, by omega⟩)
      exact hfc_le.trans (hinc.norm_le (transverseNode d ε k))
    have hjac_low : α * Real.exp (-(Mdiv * (b₁ - a₁))) ≤
        firstCoord (a (toCoord hd 0 (transverseNode d ε k))) * Real.exp (∫ τ in (0 : ℝ)..s,
          MeasureTheory.fderivDivergence a (charFlow hd U a (τ, transverseNode d ε k))) :=
      mul_le_mul ha₁_low hexp_ge (Real.exp_pos _).le (lt_of_lt_of_le hinc.pos_alpha ha₁_low).le
    have hjac_high : firstCoord (a (toCoord hd 0 (transverseNode d ε k))) *
          Real.exp (∫ τ in (0 : ℝ)..s,
            MeasureTheory.fderivDivergence a (charFlow hd U a (τ, transverseNode d ε k))) ≤
        β * Real.exp (Mdiv * (b₁ - a₁)) :=
      mul_le_mul ha₁_high hexp_le (Real.exp_pos _).le hinc.pos_beta.le
    constructor
    · calc α * Real.exp (-(Mdiv * (b₁ - a₁))) * ε ^ (d - 1)
          = ε ^ (d - 1) * (α * Real.exp (-(Mdiv * (b₁ - a₁)))) := by ring
        _ ≤ ε ^ (d - 1) * _ := mul_le_mul_of_nonneg_left hjac_low hε_pow
    · calc ε ^ (d - 1) * _
          ≤ ε ^ (d - 1) * (β * Real.exp (Mdiv * (b₁ - a₁))) :=
            mul_le_mul_of_nonneg_left hjac_high hε_pow
        _ = β * Real.exp (Mdiv * (b₁ - a₁)) * ε ^ (d - 1) := by ring
  have hw_bounds : ∀ s ∈ Icc t T,
      C₀ * ε ^ (d - 1) ≤ partWeight hd U a ε k s ∧ partWeight hd U a ε k s ≤ C₁ * ε ^ (d - 1) :=
    hw_bounds_gen htℓ ht0 h0T
  have hw_bounds' : ∀ s ∈ Icc t' T',
      partWeight hd U a ε k s ≤ C₁' * ε ^ (d - 1) ∧ 0 ≤ partWeight hd U a ε k s := fun s hs ↦ by
    have h := hw_bounds_gen ht'ℓ ht'0 h0T' s hs
    exact ⟨h.2, (mul_nonneg (mul_nonneg hinc.pos_alpha.le (Real.exp_pos _).le) hε_pow).trans h.1⟩
  have hderiv_w : ∀ {s : ℝ}, -ℓ < s →
      deriv (partWeight hd U a ε k) s =
        MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s :=
    fun {s} hs ↦ (hode hs).2.1.deriv
  have hx_lip : ∀ s₁ ∈ Icc t' T', ∀ s₂ ∈ Icc t' T',
      ‖partPos hd U a ε k s₁ - partPos hd U a ε k s₂‖ ≤ Ma * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hdiff_I : ∀ τ ∈ Icc t' T', DifferentiableAt ℝ (partPos hd U a ε k) τ := fun τ hτ ↦
      (hode (ht'ℓ.trans_le hτ.1)).1.differentiableAt
    have hbd_I : ∀ τ ∈ Icc t' T', ‖deriv (partPos hd U a ε k) τ‖ ≤ Ma := fun τ hτ ↦ by
      rw [(hode (ht'ℓ.trans_le hτ.1)).1.deriv]
      exact hMa _ (hmem_V (ht'ℓ.trans_le hτ.1))
    simpa only [Real.norm_eq_abs] using
      (convex_Icc t' T').norm_image_sub_le_of_norm_deriv_le hdiff_I hbd_I hs₂ hs₁
  have hda_lip : LipschitzOnWith (Real.toNNReal ((K : ℝ) * Ma))
      (fun s ↦ fderiv ℝ a (partPos hd U a ε k s)) (Icc t' T') :=
    lipschitzOn_comp_curve_of_ball_lipschitz hV_open hK (ht'0.trans h0T').le
      (fun s hs ↦ hmem_V (ht'ℓ.trans_le hs.1)) hx_lip hMa_nn
  have hw_lip' : LipschitzOnWith (Real.toNNReal (C₂ * ε ^ (d - 1)))
      (fun s ↦ deriv (partWeight hd U a ε k) s) (Icc t' T') := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro s₁ hs₁ s₂ hs₂
    have hs₁ℓ : -ℓ < s₁ := ht'ℓ.trans_le hs₁.1
    have hs₂ℓ : -ℓ < s₂ := ht'ℓ.trans_le hs₂.1
    rw [Real.norm_eq_abs, hderiv_w hs₁ℓ, hderiv_w hs₂ℓ,
      Real.coe_toNNReal _ (mul_nonneg hC₂.le hε_pow)]
    have hsplit :
        MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) * partWeight hd U a ε k s₁ -
          MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂) * partWeight hd U a ε k s₂ =
        (MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) -
            MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)) *
          partWeight hd U a ε k s₁ +
        MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂) *
          (partWeight hd U a ε k s₁ - partWeight hd U a ε k s₂) := by ring
    have ha_d1 : DifferentiableAt ℝ a (partPos hd U a ε k s₁) :=
      (hreg.a_contDiff.differentiableOn one_ne_zero).differentiableAt
        (hV_open.mem_nhds (hmem_V hs₁ℓ))
    have ha_d2 : DifferentiableAt ℝ a (partPos hd U a ε k s₂) :=
      (hreg.a_contDiff.differentiableOn one_ne_zero).differentiableAt
        (hV_open.mem_nhds (hmem_V hs₂ℓ))
    have hterm1 : |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) -
          MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)| *
          |partWeight hd U a ε k s₁| ≤
        (d : ℝ) * (K : ℝ) * Ma * (C₁' * ε ^ (d - 1)) * |s₁ - s₂| := by
      have h1 : |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) -
            MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)| ≤
          (d : ℝ) * ((K : ℝ) * Ma * |s₁ - s₂|) := by
        have hda := hda_lip.norm_sub_le hs₁ hs₂
        rw [Real.coe_toNNReal _ (mul_nonneg K.coe_nonneg hMa_nn)] at hda
        exact (abs_fderivDivergence_sub_le ha_d1 ha_d2).trans
          (mul_le_mul_of_nonneg_left hda (by positivity))
      have h2 : |partWeight hd U a ε k s₁| ≤ C₁' * ε ^ (d - 1) := by
        rw [abs_of_nonneg (hw_bounds' s₁ hs₁).2]; exact (hw_bounds' s₁ hs₁).1
      calc |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) -
              MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)| *
              |partWeight hd U a ε k s₁|
          ≤ ((d : ℝ) * ((K : ℝ) * Ma * |s₁ - s₂|)) * (C₁' * ε ^ (d - 1)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (d : ℝ) * (K : ℝ) * Ma * (C₁' * ε ^ (d - 1)) * |s₁ - s₂| := by ring
    have hw_lip_val : |partWeight hd U a ε k s₁ - partWeight hd U a ε k s₂| ≤
        (Mdiv * C₁' * ε ^ (d - 1)) * |s₁ - s₂| := by
      have hw_diff : ∀ τ ∈ Icc t' T', DifferentiableAt ℝ (partWeight hd U a ε k) τ := fun τ hτ ↦
        (hode (ht'ℓ.trans_le hτ.1)).2.1.differentiableAt
      have hw_bd : ∀ τ ∈ Icc t' T',
          ‖deriv (partWeight hd U a ε k) τ‖ ≤ Mdiv * C₁' * ε ^ (d - 1) := fun τ hτ ↦ by
        rw [Real.norm_eq_abs, hderiv_w (ht'ℓ.trans_le hτ.1), abs_mul,
          abs_of_nonneg (hw_bounds' τ hτ).2, mul_assoc]
        exact mul_le_mul (hdiv_bound _ (hmem_V (ht'ℓ.trans_le hτ.1))) (hw_bounds' τ hτ).1
          (hw_bounds' τ hτ).2 hMdiv0
      simpa only [Real.norm_eq_abs] using
        (convex_Icc t' T').norm_image_sub_le_of_norm_deriv_le hw_diff hw_bd hs₂ hs₁
    have hterm2 : |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)| *
          |partWeight hd U a ε k s₁ - partWeight hd U a ε k s₂| ≤
        Mdiv * (Mdiv * C₁' * ε ^ (d - 1) * |s₁ - s₂|) :=
      mul_le_mul (hdiv_bound _ (hmem_V hs₂ℓ)) hw_lip_val (abs_nonneg _) hMdiv0
    calc |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) * partWeight hd U a ε k s₁ -
            MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂) * partWeight hd U a ε k s₂|
        ≤ |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₁) -
              MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)| *
            |partWeight hd U a ε k s₁| +
          |MeasureTheory.fderivDivergence a (partPos hd U a ε k s₂)| *
            |partWeight hd U a ε k s₁ - partWeight hd U a ε k s₂| := by
          rw [hsplit]; exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ (d : ℝ) * (K : ℝ) * Ma * (C₁' * ε ^ (d - 1)) * |s₁ - s₂| +
          Mdiv * (Mdiv * C₁' * ε ^ (d - 1) * |s₁ - s₂|) := add_le_add hterm1 hterm2
      _ = (((d : ℝ) * (K : ℝ) * Ma + Mdiv ^ 2) * C₁') * ε ^ (d - 1) * |s₁ - s₂| := by ring
      _ ≤ C₂ * ε ^ (d - 1) * |s₁ - s₂| := by gcongr; exact le_max_left _ _
  have hw_lip : LipschitzOnWith (Real.toNNReal (C₂ * ε ^ (d - 1)))
      (fun s ↦ deriv (partWeight hd U a ε k) s) (Icc t T) :=
    hw_lip'.mono (Icc_subset_Icc ht't.le hTT'.le)
  have hw_d2 : ∀ s ∈ Icc t T,
      |deriv (deriv (partWeight hd U a ε k)) s| ≤ C₂ * ε ^ (d - 1) := by
    intro s hs
    have hnhds : Icc t' T' ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht't.trans_le hs.1, hs.2.trans_lt hTT'⟩)
        Ioo_subset_Icc_self
    have hle := norm_deriv_le_of_lipschitzOn hnhds hw_lip'
    rwa [Real.norm_eq_abs, Real.coe_toNNReal _ (mul_nonneg hC₂.le hε_pow)] at hle
  have hrho_bd : ∀ s ∈ Icc t T, |partRho hd U a u ε k s| ≤ C₃₀ * ε ^ (d - 1) := by
    intro s hs
    let J : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, a₀ (partPos hd U a ε k r)
    have hJ_deriv : ∀ τ ∈ Icc t T, HasDerivAt J (a₀ (partPos hd U a ε k τ)) τ := by
      intro τ hτ
      have hτℓ : -ℓ < τ := htℓ.trans_le hτ.1
      have hcont_Ioi : ContinuousOn (fun r ↦ a₀ (partPos hd U a ε k r)) (Ioi (-ℓ)) := fun r hr ↦
        ((hreg.a0_contDiff.continuousOn.continuousAt
          (hV_open.mem_nhds (hmem_V hr))).comp_of_eq
          (hode hr).1.continuousAt rfl).continuousWithinAt
      have hsub_int : uIcc 0 τ ⊆ Ioi (-ℓ) := fun r hr ↦ by
        rcases le_total 0 τ with h0τ | hτ0
        · rw [uIcc_of_le h0τ] at hr; exact lt_of_lt_of_le (htℓ.trans ht0) hr.1
        · rw [uIcc_of_ge hτ0] at hr; exact lt_of_lt_of_le (htℓ.trans_le hτ.1) hr.1
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioi τ hτℓ
      exact intervalIntegral.integral_hasDerivAt_right
        ((hcont_Ioi.mono hsub_int).intervalIntegrable)
        ⟨Metric.ball τ r₀, Metric.ball_mem_nhds τ hr₀,
          (hcont_Ioi.mono hball).aestronglyMeasurable measurableSet_ball⟩
        (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hτℓ))
    let F : ℝ → ℝ := fun τ ↦ partRho hd U a u ε k τ * Real.exp (J τ)
    have hF_deriv : ∀ τ ∈ Icc t T,
        HasDerivAt F (partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ)) τ :=
      fun τ hτ ↦ (((hrho_ode (htℓ.trans_le hτ.1)).mul (hJ_deriv τ hτ).exp).congr_deriv
        (by ring))
    have hF_int_cont : ContinuousOn
        (fun τ ↦ partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ))
        (Icc t T) := fun τ hτ ↦ by
      have hτℓ : -ℓ < τ := htℓ.trans_le hτ.1
      exact (((hode hτℓ).2.1.continuousAt.mul
        ((hreg.S_contDiff.continuousOn.continuousAt
          (hV_open.mem_nhds (hmem_V hτℓ))).comp_of_eq
          (hode hτℓ).1.continuousAt rfl)).mul
        ((hJ_deriv τ hτ).exp.continuousAt)).continuousWithinAt
    have h0I : (0 : ℝ) ∈ Icc t T := ⟨ht0.le, h0T.le⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hF_deriv τ (ordConnected_Icc.uIcc_subset h0I hs hτ))
      ((hF_int_cont.mono (ordConnected_Icc.uIcc_subset h0I hs)).intervalIntegrable)
    have hJ_abs : ∀ τ ∈ Icc t T, |J τ| ≤ Ma0 * (T - t) := fun τ hτ ↦ by
      have hle_M : ∀ r ∈ uIoc 0 τ, ‖a₀ (partPos hd U a ε k r)‖ ≤ Ma0 := fun r hr ↦ by
        have hr_mem : r ∈ Icc t T := ordConnected_Icc.uIcc_subset h0I hτ (Set.uIoc_subset_uIcc hr)
        rw [Real.norm_eq_abs]; exact hMa0 _ (hmem_V (htℓ.trans_le hr_mem.1))
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle_M
      rw [Real.norm_eq_abs] at hint
      have hτ0 : |τ - 0| ≤ T - t := by
        rw [sub_zero, abs_le]; exact ⟨by linarith [hτ.1, h0T], by linarith [hτ.2, ht0]⟩
      exact hint.trans (mul_le_mul_of_nonneg_left hτ0 hMa0_0)
    have hF0 : |F 0| ≤ β * Mg * ε ^ (d - 1) := by
      have hJ0 : J 0 = 0 := by simp [J]
      simp only [F, hJ0, Real.exp_zero, mul_one, hrho_init, abs_mul, abs_of_nonneg hε_pow]
      have ha₁ : |firstCoord (a (toCoord hd 0 (transverseNode d ε k)))| ≤ β := by
        rw [abs_of_pos (hinc.firstCoord_pos _), firstCoord_apply hd]
        exact (le_abs_self _).trans
          ((PiLp.norm_apply_le (a (toCoord hd 0 (transverseNode d ε k))) ⟨0, by omega⟩).trans
            (hinc.norm_le _))
      calc ε ^ (d - 1) * |firstCoord (a (toCoord hd 0 (transverseNode d ε k)))| *
              |g (transverseNode d ε k)|
          ≤ ε ^ (d - 1) * β * Mg :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha₁ hε_pow)
              (hMg _) (abs_nonneg _) (mul_nonneg hε_pow hinc.pos_beta.le)
        _ = β * Mg * ε ^ (d - 1) := by ring
    have hInt_F : |∫ τ in (0 : ℝ)..s,
          partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ)| ≤
        (T - t) * (C₁ * MS * E0 * ε ^ (d - 1)) := by
      have hle_M : ∀ τ ∈ uIoc 0 s,
          ‖partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ)‖ ≤
            C₁ * MS * E0 * ε ^ (d - 1) := fun τ hτ ↦ by
        have hτ_mem : τ ∈ Icc t T := ordConnected_Icc.uIcc_subset h0I hs (Set.uIoc_subset_uIcc hτ)
        have hw_nn : 0 ≤ partWeight hd U a ε k τ :=
          (mul_nonneg hC₀.le hε_pow).trans (hw_bounds τ hτ_mem).1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn,
          abs_of_pos (Real.exp_pos _)]
        have hexp_τ : Real.exp (J τ) ≤ E0 := Real.exp_le_exp.mpr (abs_le.mp (hJ_abs τ hτ_mem)).2
        calc partWeight hd U a ε k τ * |S (partPos hd U a ε k τ)| * Real.exp (J τ)
            ≤ (C₁ * ε ^ (d - 1)) * MS * E0 :=
              mul_le_mul (mul_le_mul (hw_bounds τ hτ_mem).2
                (hMS _ (hmem_V (htℓ.trans_le hτ_mem.1))) (abs_nonneg _)
                (mul_nonneg hC₁.le hε_pow)) hexp_τ (Real.exp_pos _).le (by positivity)
          _ = C₁ * MS * E0 * ε ^ (d - 1) := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle_M
      rw [Real.norm_eq_abs] at hint
      have hs0 : |s - 0| ≤ T - t := by
        rw [sub_zero, abs_le]; exact ⟨by linarith [hs.1, h0T], by linarith [hs.2, ht0]⟩
      calc |∫ τ in (0 : ℝ)..s,
              partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ)|
          ≤ (C₁ * MS * E0 * ε ^ (d - 1)) * |s - 0| := hint
        _ ≤ (C₁ * MS * E0 * ε ^ (d - 1)) * (T - t) :=
            mul_le_mul_of_nonneg_left hs0 (by positivity)
        _ = (T - t) * (C₁ * MS * E0 * ε ^ (d - 1)) := mul_comm _ _
    have hFs_eq : F s = F 0 + ∫ τ in (0 : ℝ)..s,
        partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ) := by linarith [hFTC]
    have hFs_abs : |F s| ≤ (β * Mg + (T - t) * (C₁ * MS * E0)) * ε ^ (d - 1) := by
      rw [hFs_eq]
      calc |F 0 + ∫ τ in (0 : ℝ)..s,
              partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ)|
          ≤ |F 0| + |∫ τ in (0 : ℝ)..s,
              partWeight hd U a ε k τ * S (partPos hd U a ε k τ) * Real.exp (J τ)| :=
            abs_add_le _ _
        _ ≤ β * Mg * ε ^ (d - 1) + (T - t) * (C₁ * MS * E0 * ε ^ (d - 1)) :=
            add_le_add hF0 hInt_F
        _ = (β * Mg + (T - t) * (C₁ * MS * E0)) * ε ^ (d - 1) := by ring
    have hrho_eq : partRho hd U a u ε k s = F s * Real.exp (-J s) := by
      dsimp only [F]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_neg : Real.exp (-J s) ≤ E0 := by
      rw [Real.exp_le_exp]; linarith [(abs_le.mp (hJ_abs s hs)).1]
    rw [hrho_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |F s| * Real.exp (-J s)
        ≤ ((β * Mg + (T - t) * (C₁ * MS * E0)) * ε ^ (d - 1)) * E0 :=
          mul_le_mul hFs_abs hexp_neg (Real.exp_pos _).le ((abs_nonneg _).trans hFs_abs)
      _ = (E0 * (β * Mg + (T - t) * (C₁ * MS * E0))) * ε ^ (d - 1) := by ring
      _ ≤ C₃₀ * ε ^ (d - 1) := by gcongr; exact le_max_left _ _
  have hrho_d2 : ∀ s ∈ Icc t T,
      |deriv (deriv (partRho hd U a u ε k)) s| ≤ C₃₂ * ε ^ (d - 1) := by
    intro s hs
    have hsℓ : -ℓ < s := htℓ.trans_le hs.1
    have hderiv_rho : ∀ {τ : ℝ}, -ℓ < τ →
        deriv (partRho hd U a u ε k) τ =
          -a₀ (partPos hd U a ε k τ) * partRho hd U a u ε k τ +
            partWeight hd U a ε k τ * S (partPos hd U a ε k τ) :=
      fun {τ} hτ ↦ (hrho_ode hτ).deriv
    have hev : (fun τ ↦ deriv (partRho hd U a u ε k) τ) =ᶠ[𝓝 s]
        fun τ ↦ -a₀ (partPos hd U a ε k τ) * partRho hd U a u ε k τ +
          partWeight hd U a ε k τ * S (partPos hd U a ε k τ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hsℓ) fun τ hτ ↦ hderiv_rho hτ
    have hx_d := (hode hsℓ).1
    have hw_d := (hode hsℓ).2.1
    have hr_d := hrho_ode hsℓ
    have ha0_at : DifferentiableAt ℝ a₀ (partPos hd U a ε k s) :=
      (hreg.a0_contDiff.differentiableOn one_ne_zero).differentiableAt
        (hV_open.mem_nhds (hmem_V hsℓ))
    have hS_at : DifferentiableAt ℝ S (partPos hd U a ε k s) :=
      (hreg.S_contDiff.differentiableOn one_ne_zero).differentiableAt
        (hV_open.mem_nhds (hmem_V hsℓ))
    have ha0_comp := ha0_at.hasFDerivAt.comp_hasDerivAt s hx_d
    have hS_comp := hS_at.hasFDerivAt.comp_hasDerivAt s hx_d
    have hprod_d : HasDerivAt
        (fun τ ↦ -a₀ (partPos hd U a ε k τ) * partRho hd U a u ε k τ +
          partWeight hd U a ε k τ * S (partPos hd U a ε k τ))
        (-(fderiv ℝ a₀ (partPos hd U a ε k s)) (a (partPos hd U a ε k s)) *
            partRho hd U a u ε k s +
          -a₀ (partPos hd U a ε k s) * (-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
            partWeight hd U a ε k s * S (partPos hd U a ε k s)) +
          (MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s *
            S (partPos hd U a ε k s) +
          partWeight hd U a ε k s *
            (fderiv ℝ S (partPos hd U a ε k s)) (a (partPos hd U a ε k s)))) s :=
      ((ha0_comp.neg).mul hr_d).add (hw_d.mul hS_comp)
    rw [(hprod_d.congr_of_eventuallyEq hev).deriv]
    have hw_nn : 0 ≤ partWeight hd U a ε k s :=
      (mul_nonneg hC₀.le hε_pow).trans (hw_bounds s hs).1
    have hrho'_bd : |(-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
          partWeight hd U a ε k s * S (partPos hd U a ε k s))| ≤ C₃₁ * ε ^ (d - 1) := by
      calc |-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
              partWeight hd U a ε k s * S (partPos hd U a ε k s)|
          ≤ |-a₀ (partPos hd U a ε k s)| * |partRho hd U a u ε k s| +
              |partWeight hd U a ε k s| * |S (partPos hd U a ε k s)| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ Ma0 * (C₃₀ * ε ^ (d - 1)) + (C₁ * ε ^ (d - 1)) * MS := by
            rw [abs_neg, abs_of_nonneg hw_nn]
            exact add_le_add
              (mul_le_mul (hMa0 _ (hmem_V hsℓ)) (hrho_bd s hs) (abs_nonneg _) hMa0_0)
              (mul_le_mul (hw_bounds s hs).2 (hMS _ (hmem_V hsℓ)) (abs_nonneg _) (by positivity))
        _ = C₃₁ * ε ^ (d - 1) := by dsimp only [C₃₁]; ring
    have hw'_bd : |MeasureTheory.fderivDivergence a (partPos hd U a ε k s) *
          partWeight hd U a ε k s| ≤ Mdiv * C₁ * ε ^ (d - 1) := by
      rw [abs_mul, abs_of_nonneg hw_nn]
      calc |MeasureTheory.fderivDivergence a (partPos hd U a ε k s)| * partWeight hd U a ε k s
          ≤ Mdiv * (C₁ * ε ^ (d - 1)) :=
            mul_le_mul (hdiv_bound _ (hmem_V hsℓ)) (hw_bounds s hs).2 hw_nn hMdiv0
        _ = Mdiv * C₁ * ε ^ (d - 1) := by ring
    have ht1 : |-(fderiv ℝ a₀ (partPos hd U a ε k s) (a (partPos hd U a ε k s))) *
          partRho hd U a u ε k s| ≤ Mda0 * Ma * C₃₀ * ε ^ (d - 1) := by
      rw [abs_mul, abs_neg]
      have hfd : |fderiv ℝ a₀ (partPos hd U a ε k s) (a (partPos hd U a ε k s))| ≤ Mda0 * Ma := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ a₀ (partPos hd U a ε k s)).le_opNorm _).trans
          (mul_le_mul (hMda0 _ (hmem_V hsℓ)) (hMa _ (hmem_V hsℓ)) (norm_nonneg _) hMda0_0)
      calc |fderiv ℝ a₀ (partPos hd U a ε k s) (a (partPos hd U a ε k s))| *
              |partRho hd U a u ε k s|
          ≤ (Mda0 * Ma) * (C₃₀ * ε ^ (d - 1)) :=
            mul_le_mul hfd (hrho_bd s hs) (abs_nonneg _) (by positivity)
        _ = Mda0 * Ma * C₃₀ * ε ^ (d - 1) := by ring
    have ht2 : |-a₀ (partPos hd U a ε k s) * (-a₀ (partPos hd U a ε k s) *
          partRho hd U a u ε k s + partWeight hd U a ε k s * S (partPos hd U a ε k s))| ≤
        Ma0 * C₃₁ * ε ^ (d - 1) := by
      rw [abs_mul, abs_neg]
      calc |a₀ (partPos hd U a ε k s)| * |-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
              partWeight hd U a ε k s * S (partPos hd U a ε k s)|
          ≤ Ma0 * (C₃₁ * ε ^ (d - 1)) :=
            mul_le_mul (hMa0 _ (hmem_V hsℓ)) hrho'_bd (abs_nonneg _) hMa0_0
        _ = Ma0 * C₃₁ * ε ^ (d - 1) := by ring
    have ht3 : |MeasureTheory.fderivDivergence a (partPos hd U a ε k s) *
          partWeight hd U a ε k s * S (partPos hd U a ε k s)| ≤
        Mdiv * C₁ * MS * ε ^ (d - 1) := by
      rw [abs_mul]
      calc |MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s| *
              |S (partPos hd U a ε k s)|
          ≤ (Mdiv * C₁ * ε ^ (d - 1)) * MS :=
            mul_le_mul hw'_bd (hMS _ (hmem_V hsℓ)) (abs_nonneg _) (by positivity)
        _ = Mdiv * C₁ * MS * ε ^ (d - 1) := by ring
    have ht4 : |partWeight hd U a ε k s *
          fderiv ℝ S (partPos hd U a ε k s) (a (partPos hd U a ε k s))| ≤
        C₁ * MdS * Ma * ε ^ (d - 1) := by
      rw [abs_mul, abs_of_nonneg hw_nn]
      have hfd : |fderiv ℝ S (partPos hd U a ε k s) (a (partPos hd U a ε k s))| ≤ MdS * Ma := by
        rw [← Real.norm_eq_abs]
        exact ((fderiv ℝ S (partPos hd U a ε k s)).le_opNorm _).trans
          (mul_le_mul (hMdS _ (hmem_V hsℓ)) (hMa _ (hmem_V hsℓ)) (norm_nonneg _) hMdS0)
      calc partWeight hd U a ε k s *
              |fderiv ℝ S (partPos hd U a ε k s) (a (partPos hd U a ε k s))|
          ≤ (C₁ * ε ^ (d - 1)) * (MdS * Ma) :=
            mul_le_mul (hw_bounds s hs).2 hfd (abs_nonneg _) (by positivity)
        _ = C₁ * MdS * Ma * ε ^ (d - 1) := by ring
    calc |-(fderiv ℝ a₀ (partPos hd U a ε k s)) (a (partPos hd U a ε k s)) *
              partRho hd U a u ε k s +
            -a₀ (partPos hd U a ε k s) * (-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
              partWeight hd U a ε k s * S (partPos hd U a ε k s)) +
            (MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s *
              S (partPos hd U a ε k s) +
            partWeight hd U a ε k s *
              (fderiv ℝ S (partPos hd U a ε k s)) (a (partPos hd U a ε k s)))|
        ≤ (|-(fderiv ℝ a₀ (partPos hd U a ε k s)) (a (partPos hd U a ε k s)) *
              partRho hd U a u ε k s| +
            |-a₀ (partPos hd U a ε k s) * (-a₀ (partPos hd U a ε k s) * partRho hd U a u ε k s +
              partWeight hd U a ε k s * S (partPos hd U a ε k s))|) +
          (|MeasureTheory.fderivDivergence a (partPos hd U a ε k s) * partWeight hd U a ε k s *
              S (partPos hd U a ε k s)| +
            |partWeight hd U a ε k s *
              (fderiv ℝ S (partPos hd U a ε k s)) (a (partPos hd U a ε k s))|) :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ (Mda0 * Ma * C₃₀ * ε ^ (d - 1) + Ma0 * C₃₁ * ε ^ (d - 1)) +
          (Mdiv * C₁ * MS * ε ^ (d - 1) + C₁ * MdS * Ma * ε ^ (d - 1)) :=
          add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
      _ = (Mda0 * Ma * C₃₀ + Ma0 * C₃₁ + Mdiv * C₁ * MS + C₁ * MdS * Ma) * ε ^ (d - 1) := by ring
      _ ≤ C₃₂ * ε ^ (d - 1) := by gcongr; exact le_max_left _ _
  exact ⟨hw_bounds, hw_lip, hw_d2, hrho_bd, hrho_d2⟩

end ParticleBounds

end Papers.arxiv_2511_08774

