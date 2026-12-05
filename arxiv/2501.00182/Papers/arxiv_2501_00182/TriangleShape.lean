module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleEvolution
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reference-Triangle Shape Factors and Translation Fourier Integrals

This module defines the upward and downward reference-triangle shape factors `Φ_up(λ)` and
`Φ_down(λ)` for the equilateral triangulation of Section 3 (`arXiv:2501.00182v1`), establishes their
continuity, zero-frequency value `√3`, reflection symmetry `Φ_down(λ₁, λ₂) = Φ_up(λ₁, -λ₂)`,
strict distinctness `Φ_up(0, 2π/√3) ≠ Φ_down(0, 2π/√3)`, and tile-wise Fourier integral
factorization `setIntegral_triTile_exp`. All proofs rely exclusively on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `triShapeFactor`, `triShapeFactor_def`, `triShapeFactor_zero`, `continuous_triShapeFactor`:
  Upward/downward reference-triangle shape factors
  `Φ_k(λ) = ∫_{triTile (k, 0, 0)} exp(i λ·(x - c_{k,0,0})) dx` with `Φ_k(0, 0) = √3`.
* `triShapeFactor_down_eq`, `triShapeFactor_up_im_eval`, `triShapeFactor_up_ne_down`:
  Vertical reflection symmetry `Φ_down(λ₁, λ₂) = Φ_up(λ₁, -λ₂)`, explicit evaluation
  `Im Φ_up(0, 2π/√3) = -√3 / (2π)`, and proof that `Φ_up ≠ Φ_down`.
* `setIntegral_triTile_exp`: Translation factorization
  `∫_{triTile idx} exp(i λ·x) dx = exp(i λ·triCenter idx) * triShapeFactor idx.1 lam`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology

private lemma triTile_eq_translate_base (idx : TriIndex) :
    triTile idx =
      (fun x : ℝ × ℝ ↦
        (x.1 + ((triCenter idx).1 - (triCenter (idx.1, 0, 0)).1),
         x.2 + ((triCenter idx).2 - (triCenter (idx.1, 0, 0)).2))) ''
        triTile (idx.1, 0, 0) := by
  let δ : ℝ × ℝ :=
    ((triCenter idx).1 - (triCenter (idx.1, 0, 0)).1,
     (triCenter idx).2 - (triCenter (idx.1, 0, 0)).2)
  ext x
  simp only [Set.mem_image]
  constructor
  · intro hx
    refine ⟨(x.1 - δ.1, x.2 - δ.2), ?_, by ext <;> dsimp [δ] <;> ring⟩
    rcases idx with ⟨k, p, q⟩
    cases k
    · rw [mem_triTile_up] at hx ⊢
      have hd1 : (x.1 - δ.1) - (triCenter (.up, 0, 0)).1 =
          x.1 - (triCenter (.up, p, q)).1 := by dsimp [δ]; ring
      have hd2 : (x.2 - δ.2) - (triCenter (.up, 0, 0)).2 =
          x.2 - (triCenter (.up, p, q)).2 := by dsimp [δ]; ring
      dsimp only [δ] at hd1 hd2
      dsimp only at hx ⊢
      rw [hd1, hd2]
      exact hx
    · rw [mem_triTile_down_eq_interior, mem_triInterior_down] at hx ⊢
      have hd1 : (x.1 - δ.1) - (triCenter (.down, 0, 0)).1 =
          x.1 - (triCenter (.down, p, q)).1 := by dsimp [δ]; ring
      have hd2 : (x.2 - δ.2) - (triCenter (.down, 0, 0)).2 =
          x.2 - (triCenter (.down, p, q)).2 := by dsimp [δ]; ring
      dsimp only [δ] at hd1 hd2
      dsimp only at hx ⊢
      rw [hd1, hd2]
      exact hx
  · rintro ⟨y, hy, rfl⟩
    rcases idx with ⟨k, p, q⟩
    cases k
    · rw [mem_triTile_up] at hy ⊢
      have hd1 : (y.1 + δ.1) - (triCenter (.up, p, q)).1 =
          y.1 - (triCenter (.up, 0, 0)).1 := by dsimp [δ]; ring
      have hd2 : (y.2 + δ.2) - (triCenter (.up, p, q)).2 =
          y.2 - (triCenter (.up, 0, 0)).2 := by dsimp [δ]; ring
      dsimp only [δ] at hd1 hd2
      dsimp only at hy ⊢
      rw [hd1, hd2]
      exact hy
    · rw [mem_triTile_down_eq_interior, mem_triInterior_down] at hy ⊢
      have hd1 : (y.1 + δ.1) - (triCenter (.down, p, q)).1 =
          y.1 - (triCenter (.down, 0, 0)).1 := by dsimp [δ]; ring
      have hd2 : (y.2 + δ.2) - (triCenter (.down, p, q)).2 =
          y.2 - (triCenter (.down, 0, 0)).2 := by dsimp [δ]; ring
      dsimp only [δ] at hd1 hd2
      dsimp only at hy ⊢
      rw [hd1, hd2]
      exact hy

/-- Reference-triangle shape factor `Φ_k(λ)` for orientation `k : TriKind`, integrating
`e^{i λ · (x - c_{k,0,0})}` over the base tile `triTile (k, 0, 0)`. -/
def triShapeFactor (k : TriKind) (lam : ℝ × ℝ) : ℂ :=
  ∫ x in triTile (k, 0, 0),
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * ((x.1 - (triCenter (k, 0, 0)).1 : ℝ) : ℂ) +
       (lam.2 : ℂ) * ((x.2 - (triCenter (k, 0, 0)).2 : ℝ) : ℂ)))

theorem triShapeFactor_def (k : TriKind) (lam : ℝ × ℝ) :
    triShapeFactor k lam =
      ∫ x in triTile (k, 0, 0),
        Complex.exp (Complex.I *
          ((lam.1 : ℂ) * ((x.1 - (triCenter (k, 0, 0)).1 : ℝ) : ℂ) +
           (lam.2 : ℂ) * ((x.2 - (triCenter (k, 0, 0)).2 : ℝ) : ℂ))) := by
  dsimp [triShapeFactor]

@[simp]
theorem triShapeFactor_zero (k : TriKind) :
    triShapeFactor k (0, 0) = (triHeight : ℂ) := by
  have htri_nn : 0 ≤ triHeight := by rw [triHeight_def]; positivity
  rw [triShapeFactor_def]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero,
    MeasureTheory.setIntegral_const, Complex.real_smul, mul_one, Measure.real,
    volume_triTile, ENNReal.toReal_ofReal htri_nn]

theorem continuous_triShapeFactor (k : TriKind) : Continuous (triShapeFactor k) := by
  have hfin : volume (triTile (k, 0, 0)) < ⊤ := by
    rw [volume_triTile]; exact ENNReal.ofReal_lt_top
  let F : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun lam x ↦
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * ((x.1 - (triCenter (k, 0, 0)).1 : ℝ) : ℂ) +
       (lam.2 : ℂ) * ((x.2 - (triCenter (k, 0, 0)).2 : ℝ) : ℂ)))
  have hcont_fn : ∀ x, Continuous (fun lam ↦ F lam x) := fun x ↦
    Complex.continuous_exp.comp
      (continuous_const.mul (((Complex.continuous_ofReal.comp continuous_fst).mul
        continuous_const).add ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const)))
  have hcont_x : ∀ lam, Continuous (fun x ↦ F lam x) := fun lam ↦
    Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const))).add
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)))))
  have hm_x : ∀ lam, AEStronglyMeasurable (F lam) (volume.restrict (triTile (k, 0, 0))) :=
    fun lam ↦ (hcont_x lam).aestronglyMeasurable
  have hbd : ∀ lam, ∀ᵐ x ∂(volume.restrict (triTile (k, 0, 0))), ‖F lam x‖ ≤ (1 : ℝ) :=
    fun lam ↦ Eventually.of_forall fun x ↦ by
      have hre : (Complex.I *
          ((lam.1 : ℂ) * ((x.1 - (triCenter (k, 0, 0)).1 : ℝ) : ℂ) +
           (lam.2 : ℂ) * ((x.2 - (triCenter (k, 0, 0)).2 : ℝ) : ℂ))).re = 0 := by simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
  have hint1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (volume.restrict (triTile (k, 0, 0))) :=
    integrableOn_const hfin.ne
  exact continuous_of_dominated hm_x hbd hint1 (Eventually.of_forall fun x ↦ hcont_fn x)

private lemma setIntegral_triTile_eq_triInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (idx : TriIndex) {f : ℝ × ℝ → E} (hf : IntegrableOn f (triTile idx) volume) :
    ∫ x in triTile idx, f x = ∫ x in triInterior idx, f x := by
  have hsplit : triTile idx = triInterior idx ∪ (triTile idx \ triInterior idx) := by
    ext x; constructor
    · intro hx; by_cases hi : x ∈ triInterior idx
      · exact Or.inl hi
      · exact Or.inr ⟨hx, hi⟩
    · rintro (hx | hx)
      · exact triInterior_subset_triTile idx hx
      · exact hx.1
  have hdisj : Disjoint (triInterior idx) (triTile idx \ triInterior idx) :=
    disjoint_sdiff_self_right
  have hf_int : IntegrableOn f (triInterior idx) volume :=
    hf.mono_set (triInterior_subset_triTile idx)
  have hf_diff : IntegrableOn f (triTile idx \ triInterior idx) volume :=
    hf.mono_set Set.sdiff_subset
  have hzero : ∫ x in (triTile idx \ triInterior idx), f x = 0 :=
    setIntegral_measure_zero _ (volume_triTile_diff_triInterior idx)
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj ((measurableSet_triTile idx).diff (measurableSet_triInterior idx))
    hf_int hf_diff, hzero, add_zero]

private lemma integrableOn_triTile_up_exp (lam : ℝ × ℝ) :
    IntegrableOn
      (fun x : ℝ × ℝ ↦ Complex.exp (Complex.I *
        ((lam.1 : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
         (lam.2 : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ))))
      (triTile (.up, 0, 0)) volume := by
  have hfin : volume (triTile (.up, 0, 0)) ≠ ⊤ := by
    rw [volume_triTile]; exact ENNReal.ofReal_ne_top
  refine Measure.integrableOn_of_bounded hfin ?_ (M := 1) ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const))).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)))))
      ).aestronglyMeasurable
  · filter_upwards with x
    have hre : (Complex.I *
        ((lam.1 : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
         (lam.2 : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ))).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Vertical reflection symmetry relating the downward and upward shape factors:
`Φ_down(λ₁, λ₂) = Φ_up(λ₁, -λ₂)`. -/
theorem triShapeFactor_down_eq (lam : ℝ × ℝ) :
    triShapeFactor .down lam = triShapeFactor .up (lam.1, -lam.2) := by
  rw [triShapeFactor_def, triShapeFactor_def]
  let g_up : ℝ × ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
       ((-lam.2 : ℝ) : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ)))
  let g_dn : ℝ × ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I *
      ((lam.1 : ℂ) * ((x.1 - (triCenter (.down, 0, 0)).1 : ℝ) : ℂ) +
       (lam.2 : ℂ) * ((x.2 - (triCenter (.down, 0, 0)).2 : ℝ) : ℂ)))
  have hcont_dn : Continuous g_dn := Complex.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const))).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_snd.sub continuous_const)))))
  have hint_up : IntegrableOn g_up (triTile (.up, 0, 0)) volume :=
    integrableOn_triTile_up_exp (lam.1, -lam.2)
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hmeas_neg : Measurable (fun x : ℝ × ℝ ↦ (x.1, -x.2)) :=
    measurable_fst.prodMk measurable_snd.neg
  have hmap_neg : Measure.map (fun x : ℝ × ℝ ↦ (x.1, -x.2)) volume = volume := by
    change Measure.map (Prod.map id Neg.neg) volume = volume
    rw [hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      measurable_id measurable_neg,
      show (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun t ↦ by ring,
      Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have hpre_int :
      (fun x : ℝ × ℝ ↦ (x.1, -x.2)) ⁻¹' triInterior (.down, 0, 0) = triInterior (.up, 0, 0) := by
    ext x
    rw [Set.mem_preimage, mem_triInterior_down, mem_triInterior_up]
    have hcu : triCenter (.up, 0, 0) = (0, triThirdHeight) := by
      simp [triCenter_up, triCenterUp_def]
    have hcd : triCenter (.down, 0, 0) = (0, -triThirdHeight) := by
      simp [triCenter_down, triCenterDown_def]
    rw [hcu, hcd]
    dsimp only
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  change ∫ x in triTile (.down, 0, 0), g_dn x = ∫ x in triTile (.up, 0, 0), g_up x
  rw [setIntegral_triTile_eq_triInterior (.up, 0, 0) hint_up, mem_triTile_down_eq_interior]
  calc ∫ x in triInterior (.down, 0, 0), g_dn x
      = ∫ x in triInterior (.down, 0, 0), g_dn x
          ∂Measure.map (fun y : ℝ × ℝ ↦ (y.1, -y.2)) volume := by rw [hmap_neg]
    _ = ∫ y in (fun y : ℝ × ℝ ↦ (y.1, -y.2)) ⁻¹' triInterior (.down, 0, 0), g_dn (y.1, -y.2) :=
        setIntegral_map (measurableSet_triInterior (.down, 0, 0)) hcont_dn.aestronglyMeasurable
          hmeas_neg.aemeasurable
    _ = ∫ y in triInterior (.up, 0, 0), g_up y := by
        rw [hpre_int]
        refine setIntegral_congr_fun (measurableSet_triInterior (.up, 0, 0)) fun y _ ↦ ?_
        dsimp only [g_dn, g_up]
        have hcu : triCenter (.up, 0, 0) = (0, triThirdHeight) := by
          simp [triCenter_up, triCenterUp_def]
        have hcd : triCenter (.down, 0, 0) = (0, -triThirdHeight) := by
          simp [triCenter_down, triCenterDown_def]
        rw [hcu, hcd]
        congr 2
        push_cast
        ring

/-- Imaginary part of the upward shape factor at `λ = (0, 2π / √3)` equals `-√3 / (2π)`. -/
theorem triShapeFactor_up_im_eval :
    (triShapeFactor .up (0, 2 * Real.pi / triHeight)).im = -triHeight / (2 * Real.pi) := by
  let ω : ℝ := 2 * Real.pi / triHeight
  let h : ℝ := triThirdHeight
  let H : ℝ := triHeight
  have hh_pos : 0 < h := triThirdHeight_pos
  have hH_pos : 0 < H := by dsimp [H]; rw [triHeight_def]; positivity
  have hH_ne : H ≠ 0 := hH_pos.ne'
  have hH_eq : H = 3 * h := three_mul_triThirdHeight.symm
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  rw [triShapeFactor_def]
  have hcu : triCenter (.up, 0, 0) = (0, h) := by simp [triCenter_up, triCenterUp_def, h]
  let g : ℝ × ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I *
      (((0 : ℝ) : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
       (ω : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ)))
  have hint_g : IntegrableOn g (triTile (.up, 0, 0)) volume :=
    integrableOn_triTile_up_exp (0, ω)
  have him_comm :
      (∫ x in triTile (.up, 0, 0), g x).im =
        ∫ x in triInterior (.up, 0, 0), Real.sin (ω * (x.2 - h)) := by
    have him := congrArg Complex.imCLM
      (setIntegral_triTile_eq_triInterior (.up, 0, 0) hint_g)
    have hint_int : Integrable g (volume.restrict (triInterior (.up, 0, 0))) :=
      hint_g.mono_set (triInterior_subset_triTile (.up, 0, 0))
    have hclm := (Complex.imCLM.integral_comp_comm hint_int).symm
    change Complex.imCLM (∫ x in triTile (.up, 0, 0), g x) = _
    rw [him, hclm]
    refine setIntegral_congr_fun (measurableSet_triInterior (.up, 0, 0)) fun x _ ↦ ?_
    change (g x).im = Real.sin (ω * (x.2 - h))
    dsimp only [g]
    rw [hcu]
    have harg : Complex.I * (((0 : ℝ) : ℂ) * ((x.1 - 0 : ℝ) : ℂ) +
        (ω : ℂ) * ((x.2 - h : ℝ) : ℂ)) = ((ω * (x.2 - h) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.I_re,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
  rw [him_comm]
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Set.Ioo (-h) (2 * h) ∧
      p.1 ∈ Set.Ioo (-(2 * h - p.2) / H) ((2 * h - p.2) / H)}
  have hS_eq_split : S =
      (Prod.snd ⁻¹' Set.Ioo (-h) (2 * h)) ∩
      ({p : ℝ × ℝ | -(2 * h - p.2) / H < p.1} ∩ {p : ℝ × ℝ | p.1 < (2 * h - p.2) / H}) := by
    ext p; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo,
      and_assoc]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq_split]
    refine MeasurableSet.inter (measurableSet_Ioo.preimage measurable_snd)
      (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_lt
        (((measurable_const.sub measurable_snd).neg).div_const _) measurable_fst
    · exact measurableSet_lt measurable_fst
        ((measurable_const.sub measurable_snd).div_const _)
  have hpre_shift :
      (fun p : ℝ × ℝ ↦ (p.1, p.2 + h)) ⁻¹' triInterior (.up, 0, 0) = S := by
    ext p
    rw [Set.mem_preimage, mem_triInterior_up, hcu]
    dsimp only [S]
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, sub_zero, add_sub_cancel_right]
    rw [hH_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, by linarith⟩, ?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity : 0 < 3 * h)]; linarith
      · rw [lt_div_iff₀ (by positivity : 0 < 3 * h)]; linarith
    · rintro ⟨⟨h1, _⟩, h2, h3⟩
      rw [div_lt_iff₀ (by positivity : 0 < 3 * h)] at h2
      rw [lt_div_iff₀ (by positivity : 0 < 3 * h)] at h3
      exact ⟨h1, by linarith, by linarith⟩
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hmeas_shift : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.2 + h)) :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  have hmap_shift : Measure.map (fun p : ℝ × ℝ ↦ (p.1, p.2 + h)) volume = volume := by
    change Measure.map (Prod.map id (fun t ↦ t + h)) volume = volume
    rw [hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      measurable_id (measurable_add_const h), map_add_right_eq_self]
    simp
  have hsin_shift :
      (∫ x in triInterior (.up, 0, 0), Real.sin (ω * (x.2 - h))) =
        ∫ p in S, Real.sin (ω * p.2) := by
    have hcont_sin : Continuous (fun x : ℝ × ℝ ↦ Real.sin (ω * (x.2 - h))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_snd.sub continuous_const))
    calc ∫ x in triInterior (.up, 0, 0), Real.sin (ω * (x.2 - h))
        = ∫ x in triInterior (.up, 0, 0), Real.sin (ω * (x.2 - h))
            ∂Measure.map (fun p : ℝ × ℝ ↦ (p.1, p.2 + h)) volume := by rw [hmap_shift]
      _ = ∫ p in (fun p : ℝ × ℝ ↦ (p.1, p.2 + h)) ⁻¹' triInterior (.up, 0, 0),
            Real.sin (ω * ((p.2 + h) - h)) :=
          setIntegral_map (measurableSet_triInterior (.up, 0, 0)) hcont_sin.aestronglyMeasurable
            hmeas_shift.aemeasurable
      _ = ∫ p in S, Real.sin (ω * p.2) := by
          rw [hpre_shift]
          refine setIntegral_congr_fun hS_meas fun p _ ↦ by ring_nf
  have hvol_S : volume S < ⊤ := by
    rw [← hpre_shift, ← Measure.map_apply hmeas_shift (measurableSet_triInterior (.up, 0, 0)),
      hmap_shift]
    calc volume (triInterior (.up, 0, 0)) ≤ volume (triTile (.up, 0, 0)) :=
          measure_mono (triInterior_subset_triTile (.up, 0, 0))
      _ = ENNReal.ofReal triHeight := volume_triTile (.up, 0, 0)
      _ < ⊤ := ENNReal.ofReal_lt_top
  let φ : ℝ × ℝ → ℝ := S.indicator (fun p ↦ Real.sin (ω * p.2))
  have hφ_int : Integrable φ (volume.prod volume) := by
    rw [← hprod]
    refine (Measure.integrableOn_of_bounded hvol_S.ne ?_ (M := 1) ?_).integrable_indicator hS_meas
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable
    · filter_upwards with p; exact Real.abs_sin_le_one _
  have hsymm : (∫ p in S, Real.sin (ω * p.2)) =
      ∫ t : ℝ, ∫ x₁ : ℝ, φ (x₁, t) ∂volume ∂volume := by
    rw [← integral_indicator hS_meas, hprod]
    exact MeasureTheory.integral_prod_symm φ hφ_int
  have hslice_eval : (fun t : ℝ ↦ ∫ x₁ : ℝ, φ (x₁, t) ∂volume) =
      (Set.Ioo (-h) (2 * h)).indicator (fun t ↦ (2 / H) * (2 * h - t) * Real.sin (ω * t)) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (-h) (2 * h)
    · have hrow : (fun x₁ : ℝ ↦ φ (x₁, t)) =
          (Set.Ioo (-(2 * h - t) / H) ((2 * h - t) / H)).indicator
            (fun _ ↦ Real.sin (ω * t)) := by
        ext x₁
        by_cases hx : x₁ ∈ Set.Ioo (-(2 * h - t) / H) ((2 * h - t) / H)
        · have hp : (x₁, t) ∈ S := ⟨ht, hx⟩
          dsimp only [φ]
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hx]
        · have hp : (x₁, t) ∉ S := fun hmem ↦ hx hmem.2
          dsimp only [φ]
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hx]
      have hlen_nn : 0 ≤ (2 * h - t) / H - (-(2 * h - t) / H) := by
        have ht2 : t < 2 * h := ht.2
        have : 0 ≤ 2 * h - t := by linarith
        rw [show (2 * h - t) / H - (-(2 * h - t) / H) = 2 * (2 * h - t) / H by ring]
        positivity
      rw [hrow, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hlen_nn,
        Set.indicator_of_mem ht]
      ring
    · have hrow : (fun x₁ : ℝ ↦ φ (x₁, t)) = fun _ ↦ 0 := by
        ext x₁
        have hp : (x₁, t) ∉ S := fun hmem ↦ ht hmem.1
        simp [φ, Set.indicator_of_notMem hp]
      rw [hrow, integral_zero, Set.indicator_of_notMem ht]
  rw [hsin_shift, hsymm, hslice_eval, integral_indicator measurableSet_Ioo,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ 2 * h)]
  let F : ℝ → ℝ := fun t ↦
    (2 / H) * ((t - 2 * h) * Real.cos (ω * t) / ω - Real.sin (ω * t) / ω ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (-h) (2 * h),
      HasDerivAt F ((2 / H) * (2 * h - t) * Real.sin (ω * t)) t := fun t _ ↦ by
    have hid : HasDerivAt (fun u : ℝ ↦ u - 2 * h) 1 t := (hasDerivAt_id t).sub_const _
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (ω * u)) (-Real.sin (ω * t) * ω) t := by
      have hm : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      exact hm.cos
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (ω * u)) (Real.cos (ω * t) * ω) t := by
      have hm : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
        simpa using (hasDerivAt_id t).const_mul ω
      exact hm.sin
    have hnum1 : HasDerivAt (fun u : ℝ ↦ (u - 2 * h) * Real.cos (ω * u) / ω)
        ((1 * Real.cos (ω * t) + (t - 2 * h) * (-Real.sin (ω * t) * ω)) / ω) t :=
      (hid.mul hcos).div_const ω
    have hnum2 : HasDerivAt (fun u : ℝ ↦ Real.sin (ω * u) / ω ^ 2)
        ((Real.cos (ω * t) * ω) / ω ^ 2) t := hsin.div_const (ω ^ 2)
    have hF := (hnum1.sub hnum2).const_mul (2 / H)
    convert hF using 1
    field_simp [hω_ne, hH_ne]
    ring
  have hint_f : IntervalIntegrable
      (fun t : ℝ ↦ (2 / H) * (2 * h - t) * Real.sin (ω * t)) volume (-h) (2 * h) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f]
  have harg_hi : ω * (2 * h) = Real.pi / 3 + Real.pi := by
    dsimp [ω]; rw [show triHeight = H from rfl, hH_eq]; field_simp [hh_pos.ne']; ring
  have harg_lo : ω * (-h) = -(Real.pi - Real.pi / 3) := by
    dsimp [ω]; rw [show triHeight = H from rfl, hH_eq]; field_simp [hh_pos.ne']; ring
  have hsin_hi : Real.sin (ω * (2 * h)) = -Real.sqrt 3 / 2 := by
    rw [harg_hi, Real.sin_add_pi, Real.sin_pi_div_three]; ring
  have hcos_lo : Real.cos (ω * (-h)) = -1 / 2 := by
    rw [harg_lo, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin_lo : Real.sin (ω * (-h)) = -Real.sqrt 3 / 2 := by
    rw [harg_lo, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
  dsimp only [F]
  rw [hsin_hi, hcos_lo, hsin_lo]
  have hsub1 : 2 * h - 2 * h = 0 := sub_self _
  have hsub2 : -h - 2 * h = -H := by linarith [hH_eq]
  rw [hsub1, hsub2]
  dsimp only [ω]
  field_simp [hH_ne, Real.pi_ne_zero]
  ring

/-- The upward and downward triangle shape factors differ at `λ = (0, 2π / triHeight)`. -/
theorem triShapeFactor_up_ne_down :
    triShapeFactor .up (0, 2 * Real.pi / triHeight) ≠
      triShapeFactor .down (0, 2 * Real.pi / triHeight) := by
  let ω : ℝ := 2 * Real.pi / triHeight
  have him_up : (triShapeFactor .up (0, ω)).im = -triHeight / (2 * Real.pi) :=
    triShapeFactor_up_im_eval
  have him_dn : (triShapeFactor .down (0, ω)).im = triHeight / (2 * Real.pi) := by
    rw [triShapeFactor_down_eq, triShapeFactor_def]
    let g_neg : ℝ × ℝ → ℂ := fun x ↦
      Complex.exp (Complex.I *
        (((0 : ℝ) : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
         ((-ω : ℝ) : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ)))
    let g_pos : ℝ × ℝ → ℂ := fun x ↦
      Complex.exp (Complex.I *
        (((0 : ℝ) : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
         (ω : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ)))
    have hint_neg : IntegrableOn g_neg (triTile (.up, 0, 0)) volume :=
      integrableOn_triTile_up_exp (0, -ω)
    have hint_pos : IntegrableOn g_pos (triTile (.up, 0, 0)) volume :=
      integrableOn_triTile_up_exp (0, ω)
    have hclm1 := Complex.imCLM.integral_comp_comm hint_neg
    have hclm2 := Complex.imCLM.integral_comp_comm hint_pos
    change (∫ x in triTile (.up, 0, 0), g_neg x).im = _
    change Complex.imCLM (∫ x in triTile (.up, 0, 0), g_neg x) = _
    rw [← hclm1]
    have hneg_eq : (∫ x in triTile (.up, 0, 0), Complex.imCLM (g_neg x)) =
        -(∫ x in triTile (.up, 0, 0), Complex.imCLM (g_pos x)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (measurableSet_triTile (.up, 0, 0)) fun x _ ↦ ?_
      change (g_neg x).im = -(g_pos x).im
      dsimp only [g_neg, g_pos]
      have h1 : Complex.I * (((0 : ℝ) : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
          ((-ω : ℝ) : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ)) =
          (((-ω * (x.2 - (triCenter (.up, 0, 0)).2) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * (((0 : ℝ) : ℂ) * ((x.1 - (triCenter (.up, 0, 0)).1 : ℝ) : ℂ) +
          (ω : ℂ) * ((x.2 - (triCenter (.up, 0, 0)).2 : ℝ) : ℂ)) =
          (((ω * (x.2 - (triCenter (.up, 0, 0)).2) : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
      rw [neg_mul, Real.sin_neg]
    rw [hneg_eq, hclm2]
    change -(∫ x in triTile (.up, 0, 0), g_pos x).im = _
    have hg_pos_eq : (∫ x in triTile (.up, 0, 0), g_pos x) = triShapeFactor .up (0, ω) :=
      (triShapeFactor_def .up (0, ω)).symm
    rw [hg_pos_eq, him_up]
    ring
  intro heq
  have him_eq := congrArg Complex.im heq
  rw [him_up, him_dn, neg_div] at him_eq
  have hpos : 0 < triHeight / (2 * Real.pi) := by
    rw [triHeight_def]; positivity
  linarith

/-- Translation factorization of the Fourier integral over any triangle tile `triTile idx`:
`∫_{triTile idx} exp(i λ · x) dx = exp(i λ · triCenter idx) * triShapeFactor idx.1 lam`. -/
theorem setIntegral_triTile_exp (idx : TriIndex) (lam : ℝ × ℝ) :
    ∫ x in triTile idx,
        Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ))) =
      Complex.exp (Complex.I *
        ((lam.1 : ℂ) * (triCenter idx).1 + (lam.2 : ℂ) * (triCenter idx).2)) *
        triShapeFactor idx.1 lam := by
  let δ : ℝ × ℝ :=
    ((triCenter idx).1 - (triCenter (idx.1, 0, 0)).1,
     (triCenter idx).2 - (triCenter (idx.1, 0, 0)).2)
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hmap_add : Measure.map (fun x : ℝ × ℝ ↦ (x.1 + δ.1, x.2 + δ.2)) volume = volume := by
    change Measure.map (Prod.map (fun t ↦ t + δ.1) (fun t ↦ t + δ.2)) volume = volume
    rw [hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
      (measurable_add_const δ.1) (measurable_add_const δ.2),
      map_add_right_eq_self, map_add_right_eq_self]
  have hmeas_add : Measurable (fun x : ℝ × ℝ ↦ (x.1 + δ.1, x.2 + δ.2)) :=
    (measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const)
  have hpre : (fun x : ℝ × ℝ ↦ (x.1 + δ.1, x.2 + δ.2)) ⁻¹' triTile idx =
      triTile (idx.1, 0, 0) := by
    rw [triTile_eq_translate_base idx]
    ext y
    simp only [Set.mem_preimage, Set.mem_image, δ]
    constructor
    · rintro ⟨z, hz, heq⟩
      have h1 : z.1 = y.1 := by have := congrArg Prod.fst heq; dsimp at this; linarith
      have h2 : z.2 = y.2 := by have := congrArg Prod.snd heq; dsimp at this; linarith
      rwa [← Prod.ext h1 h2]
    · intro hy; exact ⟨y, hy, rfl⟩
  let g : ℝ × ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * ((lam.1 : ℂ) * (x.1 : ℂ) + (lam.2 : ℂ) * (x.2 : ℂ)))
  have hcont_g : Continuous g := Complex.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_fst)).add (continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_snd))))
  have hset_map : ∫ x in triTile idx, g x ∂volume =
      ∫ y in triTile (idx.1, 0, 0), g (y.1 + δ.1, y.2 + δ.2) ∂volume := by
    calc ∫ x in triTile idx, g x ∂volume
        = ∫ x in triTile idx, g x ∂Measure.map (fun y : ℝ × ℝ ↦ (y.1 + δ.1, y.2 + δ.2)) volume := by
          rw [hmap_add]
      _ = ∫ y in (fun y : ℝ × ℝ ↦ (y.1 + δ.1, y.2 + δ.2)) ⁻¹' triTile idx,
            g (y.1 + δ.1, y.2 + δ.2) ∂volume := by
          rw [setIntegral_map (measurableSet_triTile idx) hcont_g.aestronglyMeasurable
            hmeas_add.aemeasurable]
      _ = ∫ y in triTile (idx.1, 0, 0), g (y.1 + δ.1, y.2 + δ.2) ∂volume := by
          rw [hpre]
  rw [hset_map, triShapeFactor_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_triTile (idx.1, 0, 0)) fun y _ ↦ ?_
  dsimp only [g, δ]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end Papers.arxiv_2501_00182

end
