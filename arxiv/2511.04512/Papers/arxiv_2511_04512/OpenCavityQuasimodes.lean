module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victorita Dolean, Pierre Marchand, Axel
   Modave, Timothée Raynaud, "Preconditioning of GMRES for Helmholtz problems with quasimodes",
   arXiv:2511.04512 (v1), https://arxiv.org/abs/2511.04512v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04512.CavityPML

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Open-Cavity Exterior Domain Quasimodes and Section 4 Resonance Parameters

Formalizes the open-cavity quasimode construction and Section 4 parameter benchmarks (`sec:num`,
`def:quasimodes`, `eq:quasimodes`) of Dolean–Marchand–Modave–Raynaud (`arXiv:2511.04512v1`) under
standard Lean axioms:

* `openCavityExteriorDomain`, `openCavityExteriorDomain_unbounded`: the unbounded planar exterior
  domain `{x₁ > 0} ∪ ((0, L_O) × (-l_O, 0])` modeling an open rectangular cavity of length `L_O`
  and opening width `l_O`.
* `exists_openCavity_quasimodeFamily`, `exists_openCavity_closureSupportedQuasimodeFamily`:
  explicit smooth cutoff-extended quasimode families on `openCavityExteriorDomain L_O l_O` with
  wave numbers `k_j = 4 (j + 1) π / L_O → ∞`, unit `L²` norm, `O(k_j + 1)` distributional
  Helmholtz residual, and weak Dirichlet and Neumann boundary conditions on any `Γ ⊆ ∂Ω`.
* `section4_cavity_resonance_parameters`: rigorous rational-pi enclosures for `k_{0,3}` vs
  `23.591` (`|k_{0,3} - 23.591| < 10⁻³`) and `k_{0,13}` vs `102.11`
  (`|k_{0,13} - 102.11| < 2 × 10⁻³`) at `L_O = 1.3`, `l_O = 0.4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_04512

open Bornology Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Real

/-! ### 1. Open cavity exterior domain & quasimode family (`sec:num`) -/

section OpenCavityQuasimodes

/-- Unbounded open-cavity exterior domain (`main.tex`, lines 244–245): the upper half-plane
`{x₁ > 0}` together with the rectangular cavity `(0, L_O) × (-l_O, 0]` opening at `(0, L_O) × {0}`.
This domain is unbounded (`{x₁ > 0} ⊆ Ω_ext`), open, and contains `(0, L_O) × (-l_O, 0)` with
cavity walls `{0} × [-l_O, 0]`, `[0, L_O] × {-l_O}`, and `{L_O} × [-l_O, 0]`. -/
def openCavityExteriorDomain (L_O l_O : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∪
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < L_O ∧ -l_O < x 1 ∧ x 1 ≤ 0}, by
    have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
    have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < L_O ∧ -l_O < x 1} :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
          (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)))
    have heq : ({x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∪
        {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < L_O ∧ -l_O < x 1 ∧ x 1 ≤ 0}) =
        {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} ∪
          {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < L_O ∧ -l_O < x 1} := by
      ext x; simp only [mem_union, mem_ofPred_eq]
      constructor
      · rintro (h | ⟨h1', h2', h3', _⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1', h2', h3'⟩
      · rintro (h | ⟨h1', h2', h3'⟩)
        · exact Or.inl h
        · by_cases hx1 : 0 < x 1
          · exact Or.inl hx1
          · exact Or.inr ⟨h1', h2', h3', not_lt.mp hx1⟩
    rw [heq]
    exact h1.union h2⟩

theorem openCavityExteriorDomain_unbounded (L_O l_O : ℝ) :
    ¬ Bornology.IsBounded (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hb
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, max R 0 + 1]
  have hx : x ∈ (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Or.inl ?_
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, mem_ofPred_eq]
    positivity
  have hle := hR x hx
  have hge : max R 0 + 1 ≤ ‖x‖ := by
    have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] at h1
    linarith [le_abs_self (max R 0 + 1)]
  linarith [le_max_left R 0]

private lemma mp_toLp_symm_openBox2' (a b : Fin 2 → ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      (volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))))
      (Measure.pi fun i : Fin 2 ↦ volume.restrict (Ioo (a i) (b i))) := by
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (univ.pi fun i ↦ Ioo (a i) (b i)) =
      (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))) := by ext x; simp
  rw [← Measure.restrict_pi_pi, ← volume_pi, ← hpre]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).restrict_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

private lemma setIntegral_openBox2_prod' (a b : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ) :
    ∫ x in (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
      f 0 (x 0) * f 1 (x 1) =
      (∫ t in Ioo (a 0) (b 0), f 0 t) * (∫ t in Ioo (a 1) (b 1), f 1 t) := by
  have hprod : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f 0 (x 0) * f 1 (x 1)) =
      fun x ↦ ∏ i : Fin 2, f i (x i) := by ext x; simp [Fin.prod_univ_two]
  rw [hprod, ← Fin.prod_univ_two (f := fun i : Fin 2 ↦ ∫ t in Ioo (a i) (b i), f i t),
    ← integral_fintype_prod_eq_prod (μ := fun i ↦ volume.restrict (Ioo (a i) (b i))) f,
    ← (mp_toLp_symm_openBox2' a b).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
  rfl

private lemma intervalIntegral_sin_two_period {L_O : ℝ} (hL : 0 < L_O) (j : ℕ) :
    ∫ x in (L_O / 4)..(3 * L_O / 4),
      Real.sin (4 * ((j : ℝ) + 1) * π * x / L_O) ^ 2 = L_O / 4 := by
  let a : ℝ := L_O / 4
  let b : ℝ := 3 * L_O / 4
  let c : ℝ := 4 * ((j : ℝ) + 1) * π / L_O
  have h1 : ∀ x : ℝ, Real.sin (c * x) ^ 2 = (1 - Real.cos (2 * c * x)) / 2 := fun x ↦ by
    have harg : 2 * c * x = 2 * (c * x) := by ring
    rw [harg, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (c * x)
    linarith
  have hfn_eq : (fun x : ℝ ↦ Real.sin (4 * ((j : ℝ) + 1) * π * x / L_O) ^ 2) =
      fun x : ℝ ↦ (1 - Real.cos (2 * c * x)) / 2 := funext fun x ↦ by
    have hmul : 4 * ((j : ℝ) + 1) * π * x / L_O = c * x := by dsimp only [c]; ring
    rw [hmul, h1 x]
  rw [hfn_eq]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * c * x)) volume a b :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
  have h2c : 2 * c ≠ 0 := by positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.sin (2 * c * x) / (2 * c))
    (f' := fun x : ℝ ↦ Real.cos (2 * c * x))
    (a := a) (b := b)
    (fun x _ ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ Real.sin (2 * c * r) / (2 * c))
          ((Real.cos (2 * c * x) * (2 * c * 1)) / (2 * c)) x :=
        ((hasDerivAt_id x).const_mul (2 * c)).sin.div_const (2 * c)
      convert hd using 1
      field_simp [h2c, hc_ne])
    hint2
  have hsb : Real.sin (2 * c * b) = 0 := by
    have harg : 2 * c * b = ((6 * (j + 1) : ℕ) : ℝ) * π := by
      dsimp only [c, b]; push_cast; field_simp [hL.ne']; ring
    rw [harg, Real.sin_nat_mul_pi]
  have hsa : Real.sin (2 * c * a) = 0 := by
    have harg : 2 * c * a = ((2 * (j + 1) : ℕ) : ℝ) * π := by
      dsimp only [c, a]; push_cast; field_simp [hL.ne']
    rw [harg, Real.sin_nat_mul_pi]
  rw [hftc, hsb, hsa, zero_div, sub_self, sub_zero]
  dsimp only [a, b]; ring

private def cavityBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

private def cavityBumpX (L_O s : ℝ) : ℝ :=
  cavityBump ((s - L_O / 2) / L_O)

private def cavityBumpY (l_O t : ℝ) : ℝ :=
  cavityBump ((t + l_O / 2) / l_O)

private lemma contDiff_cavityBumpX (L_O : ℝ) : ContDiff ℝ ∞ (cavityBumpX L_O) :=
  (cavityBump.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.sub contDiff_const).div_const L_O)

private lemma contDiff_cavityBumpY (l_O : ℝ) : ContDiff ℝ ∞ (cavityBumpY l_O) :=
  (cavityBump.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.add contDiff_const).div_const l_O)

private lemma cavityBumpX_one {L_O : ℝ} (hL : 0 < L_O) {s : ℝ}
    (hs : s ∈ Icc (L_O / 4) (3 * L_O / 4)) : cavityBumpX L_O s = 1 := by
  apply cavityBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, div_le_iff₀ hL, abs_le]
  dsimp only [cavityBump]
  constructor <;> linarith [hs.1, hs.2]

private lemma cavityBumpY_one {l_O : ℝ} (hl : 0 < l_O) {t : ℝ}
    (ht : t ∈ Icc (-3 * l_O / 4) (-l_O / 4)) : cavityBumpY l_O t = 1 := by
  apply cavityBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hl, div_le_iff₀ hl, abs_le]
  dsimp only [cavityBump]
  constructor <;> linarith [ht.1, ht.2]

private lemma cavityBumpX_supp {L_O : ℝ} (hL : 0 < L_O) {s : ℝ}
    (hs : s ∉ Icc (L_O / 8) (7 * L_O / 8)) : cavityBumpX L_O s = 0 := by
  apply cavityBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, le_div_iff₀ hL]
  dsimp only [cavityBump]
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hlt | hgt
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

private lemma cavityBumpY_supp {l_O : ℝ} (hl : 0 < l_O) {t : ℝ}
    (ht : t ∉ Icc (-7 * l_O / 8) (-l_O / 8)) : cavityBumpY l_O t = 0 := by
  apply cavityBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hl, le_div_iff₀ hl]
  dsimp only [cavityBump]
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · exact le_trans (by linarith) (neg_le_abs _)
  · exact le_trans (by linarith) (le_abs_self _)

private def cavityCompactBox (L_O l_O : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) |
    x 0 ∈ Icc (L_O / 8) (7 * L_O / 8) ∧ x 1 ∈ Icc (-7 * l_O / 8) (-l_O / 8)}

private lemma isCompact_cavityCompactBox (L_O l_O : ℝ) :
    IsCompact (cavityCompactBox L_O l_O) := by
  have heq : cavityCompactBox L_O l_O =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ''
        (Set.pi univ fun i : Fin 2 ↦
          if i = 0 then Icc (L_O / 8) (7 * L_O / 8) else Icc (-7 * l_O / 8) (-l_O / 8)) := by
    ext x; simp only [cavityCompactBox, mem_ofPred_eq, mem_image, mem_univ_pi]
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨![x 0, x 1], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa using hx0
        · simpa using hx1
      · ext i; fin_cases i <;> rfl
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz 0, hz 1⟩
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).image
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous

private lemma cavityCompactBox_subset_openCavity {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) :
    cavityCompactBox L_O l_O ⊆
      (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun _ ⟨hx0, hx1⟩ ↦
    Or.inr ⟨by linarith [hx0.1], by linarith [hx0.2], by linarith [hx1.1], by linarith [hx1.2]⟩

private def cavityWaveNumber (L_O : ℝ) (j : ℕ) : ℝ :=
  4 * ((j : ℝ) + 1) * π / L_O

private def cavityRawMode (L_O l_O : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (cavityWaveNumber L_O j * x 0) * cavityBumpX L_O (x 0) * cavityBumpY l_O (x 1)

private lemma contDiff_cavityRawMode (L_O l_O : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (cavityRawMode L_O l_O j) := by
  have hlin : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).contDiff
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp hlin : ContDiff ℝ ∞ _)
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp hlin : ContDiff ℝ ∞ _)
  exact ((Real.contDiff_sin.comp (contDiff_const.mul hx0)).mul
    ((contDiff_cavityBumpX L_O).comp hx0)).mul ((contDiff_cavityBumpY l_O).comp hx1)

private lemma tsupport_cavityRawMode_subset {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (j : ℕ) :
    tsupport (cavityRawMode L_O l_O j) ⊆ cavityCompactBox L_O l_O := by
  refine closure_minimal (fun x hx ↦ ?_) (isCompact_cavityCompactBox L_O l_O).isClosed
  rw [Function.mem_support] at hx
  by_contra hxK
  simp only [cavityCompactBox, mem_ofPred_eq, not_and_or] at hxK
  rcases hxK with hx0 | hx1
  · exact hx (by simp [cavityRawMode, cavityBumpX_supp hL hx0])
  · exact hx (by simp [cavityRawMode, cavityBumpY_supp hl hx1])

private lemma setIntegral_sq_cavityRawMode_ge {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (j : ℕ) :
    (L_O / 4) * (l_O / 2) ≤
      ∫ x in (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2))),
        ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2 := by
  let Ω := openCavityExteriorDomain L_O l_O
  let Q_in := TauCeti.PDE.openBox ![L_O / 4, -3 * l_O / 4] ![3 * L_O / 4, -l_O / 4]
  have hQin_sub : (Q_in : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq] at hx
    have hx0 := hx 0
    have hx1 := hx 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
    exact Or.inr ⟨by linarith [hx0.1], by linarith [hx0.2],
      by linarith [hx1.1], by linarith [hx1.2]⟩
  have hint_Ω : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2) (Ω : Set (EuclideanSpace ℝ (Fin 2))) volume := by
    have hcpt : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2) := by
      refine HasCompactSupport.intro (isCompact_cavityCompactBox L_O l_O) fun x hxK ↦ ?_
      have h0 : cavityRawMode L_O l_O j x = 0 := by
        by_contra hne
        exact hxK (tsupport_cavityRawMode_subset hL hl j
          (subset_closure (Function.mem_support.mpr hne)))
      simp [h0]
    exact ((Complex.continuous_ofReal.comp
      (contDiff_cavityRawMode L_O l_O j).continuous).norm.pow 2).integrable_of_hasCompactSupport
        hcpt |>.integrableOn
  have hle : ∫ x in (Q_in : Set (EuclideanSpace ℝ (Fin 2))),
        ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2 ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2 :=
    setIntegral_mono_set hint_Ω (.of_forall fun _ ↦ sq_nonneg _)
      (ae_of_all _ fun x hx ↦ hQin_sub hx)
  have hQin_val : ∫ x in (Q_in : Set (EuclideanSpace ℝ (Fin 2))),
      ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2 = (L_O / 4) * (l_O / 2) := by
    have heq : EqOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sin (cavityWaveNumber L_O j * x 0) ^ 2 * 1)
        (Q_in : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      rw [TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq] at hx
      have hx0 := hx 0
      have hx1 := hx 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp [cavityRawMode, cavityBumpX_one hL ⟨hx0.1.le, hx0.2.le⟩,
        cavityBumpY_one hl ⟨hx1.1.le, hx1.2.le⟩]
    rw [setIntegral_congr_fun Q_in.isOpen.measurableSet heq]
    have hbox := setIntegral_openBox2_prod' ![L_O / 4, -3 * l_O / 4] ![3 * L_O / 4, -l_O / 4]
      (fun i : Fin 2 ↦ if i = 0 then
        fun t ↦ Real.sin (cavityWaveNumber L_O j * t) ^ 2 else fun _ ↦ (1 : ℝ))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero] at hbox
    rw [hbox, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith)]
    have h1_int : ∫ _ in (-3 * l_O / 4)..(-l_O / 4), (1 : ℝ) = l_O / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    rw [h1_int]
    have hsin_eq : (∫ t in (L_O / 4)..(3 * L_O / 4), Real.sin (cavityWaveNumber L_O j * t) ^ 2) =
        ∫ x in (L_O / 4)..(3 * L_O / 4), Real.sin (4 * ((j : ℝ) + 1) * π * x / L_O) ^ 2 := by
      congr 1; ext t; dsimp only [cavityWaveNumber]; ring_nf
    rw [hsin_eq, intervalIntegral_sin_two_period hL j]
  linarith

private def cavityNorm (L_O l_O : ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (∫ x in (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2))),
    ‖(cavityRawMode L_O l_O j x : ℂ)‖ ^ 2)

private lemma cavityNorm_pos {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (j : ℕ) :
    0 < cavityNorm L_O l_O j :=
  Real.sqrt_pos.mpr
    ((by positivity : 0 < (L_O / 4) * (l_O / 2)).trans_le (setIntegral_sq_cavityRawMode_ge hL hl j))

private lemma cavityNorm_ge {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) (j : ℕ) :
    Real.sqrt ((L_O / 4) * (l_O / 2)) ≤ cavityNorm L_O l_O j :=
  Real.sqrt_le_sqrt (setIntegral_sq_cavityRawMode_ge hL hl j)

private def cavityMode (L_O l_O : ℝ) (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((cavityRawMode L_O l_O j x / cavityNorm L_O l_O j : ℝ) : ℂ)

private lemma laplacian_cavityRawMode_add_sq (L_O l_O : ℝ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (cavityRawMode L_O l_O j) x + (cavityWaveNumber L_O j) ^ 2 * cavityRawMode L_O l_O j x =
      (2 * cavityWaveNumber L_O j * Real.cos (cavityWaveNumber L_O j * x 0) *
          deriv (cavityBumpX L_O) (x 0) +
        Real.sin (cavityWaveNumber L_O j * x 0) *
          deriv (deriv (cavityBumpX L_O)) (x 0)) * cavityBumpY l_O (x 1) +
      Real.sin (cavityWaveNumber L_O j * x 0) * cavityBumpX L_O (x 0) *
        deriv (deriv (cavityBumpY l_O)) (x 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let kj := cavityWaveNumber L_O j
  let χx := cavityBumpX L_O
  let χy := cavityBumpY l_O
  have hsm := contDiff_cavityRawMode L_O l_O j
  have hχx_cd : ContDiff ℝ ∞ χx := contDiff_cavityBumpX L_O
  have hχy_cd : ContDiff ℝ ∞ χy := contDiff_cavityBumpY l_O
  have hχx_c2 : ContDiff ℝ 2 χx := hχx_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hχy_c2 : ContDiff ℝ 2 χy := hχy_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ (cavityRawMode L_O l_O j)) x :=
    ((hsm.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ 2 _).fderiv_right
      (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf2, Fin.sum_univ_two]
  have hdf_w : Differentiable ℝ (fderiv ℝ (cavityRawMode L_O l_O j)) :=
    (hsm.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let fx : ℝ → ℝ := fun s ↦ Real.sin (kj * s) * χx s
  have hfx_cd : ContDiff ℝ ∞ fx :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul hχx_cd
  have hfx_c2 : ContDiff ℝ 2 fx := hfx_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfx_d1 : ∀ s : ℝ, deriv fx s =
      kj * Real.cos (kj * s) * χx s + Real.sin (kj * s) * deriv χx s := fun s ↦ by
    have hs1 : HasDerivAt (fun r : ℝ ↦ Real.sin (kj * r)) (Real.cos (kj * s) * (kj * 1)) s :=
      ((hasDerivAt_id s).const_mul kj).sin
    have hs2 : HasDerivAt χx (deriv χx s) s := ((hχx_cd.differentiable (by simp)) s).hasDerivAt
    rw [(hs1.fun_mul hs2).deriv]; ring
  have hfx_d2 : deriv (deriv fx) (x 0) =
      -(kj ^ 2) * Real.sin (kj * x 0) * χx (x 0) +
      2 * kj * Real.cos (kj * x 0) * deriv χx (x 0) +
      Real.sin (kj * x 0) * deriv (deriv χx) (x 0) := by
    rw [show deriv fx = fun s ↦ kj * Real.cos (kj * s) * χx s +
        Real.sin (kj * s) * deriv χx s from funext hfx_d1]
    have hd_a : HasDerivAt (fun s : ℝ ↦ kj * Real.cos (kj * s) * χx s)
        ((kj * (-Real.sin (kj * x 0) * (kj * 1))) * χx (x 0) +
          (kj * Real.cos (kj * x 0)) * deriv χx (x 0)) (x 0) :=
      (((hasDerivAt_id (x 0)).const_mul kj).cos.const_mul kj).fun_mul
        ((hχx_cd.differentiable (by simp)) (x 0)).hasDerivAt
    have hd_b : HasDerivAt (fun s : ℝ ↦ Real.sin (kj * s) * deriv χx s)
        ((Real.cos (kj * x 0) * (kj * 1)) * deriv χx (x 0) +
          Real.sin (kj * x 0) * deriv (deriv χx) (x 0)) (x 0) :=
      (((hasDerivAt_id (x 0)).const_mul kj).sin).fun_mul
        (ContDiff.differentiable_deriv_two hχx_c2 (x 0)).hasDerivAt
    rw [(hd_a.fun_add hd_b).deriv]; ring
  have hdir0 : fderiv ℝ (fun y ↦ fderiv ℝ (cavityRawMode L_O l_O j) y (b 0)) x (b 0) =
      deriv (deriv fx) (x 0) * χy (x 1) := by
    let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ (cavityRawMode L_O l_O j) y (b 0)
    have hg0_diff : DifferentiableAt ℝ g0 x := (hdf_w x).clm_apply (differentiableAt_const _)
    rw [← hg0_diff.lineDeriv_eq_fderiv, lineDeriv]
    have h_in : ∀ s : ℝ, g0 (x + s • b 0) = χy (x 1) * deriv fx (x 0 + s) := fun s ↦ by
      have hd_pt := (hsm.differentiable (by simp)) (x + s • b 0)
      dsimp only [g0]
      rw [← hd_pt.lineDeriv_eq_fderiv, lineDeriv]
      have hpath : (fun t : ℝ ↦ cavityRawMode L_O l_O j ((x + s • b 0) + t • b 0)) =
          fun t ↦ χy (x 1) * fx (x 0 + s + t) := by
        ext t
        have h0 : ((x + s • b 0) + t • b 0) 0 = x 0 + s + t := by
          simp [b, EuclideanSpace.basisFun_apply]
        have h1 : ((x + s • b 0) + t • b 0) 1 = x 1 := by
          simp [b, EuclideanSpace.basisFun_apply]
        simp only [cavityRawMode, fx, kj, χx, χy, h0, h1]; ring
      rw [hpath]
      have h0' := deriv_comp_const_add (fun r : ℝ ↦ χy (x 1) * fx r) (x 0 + s) 0
      simp only [add_zero] at h0'
      rw [h0', deriv_const_mul _ ((hfx_cd.differentiable (by simp)) _)]
    rw [funext h_in]
    have h0' := deriv_comp_const_add (fun u : ℝ ↦ χy (x 1) * deriv fx u) (x 0) 0
    simp only [add_zero] at h0'
    rw [h0', deriv_const_mul _ (ContDiff.differentiable_deriv_two hfx_c2 _)]
    ring
  have hdir1 : fderiv ℝ (fun y ↦ fderiv ℝ (cavityRawMode L_O l_O j) y (b 1)) x (b 1) =
      fx (x 0) * deriv (deriv χy) (x 1) := by
    let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ (cavityRawMode L_O l_O j) y (b 1)
    have hg1_diff : DifferentiableAt ℝ g1 x := (hdf_w x).clm_apply (differentiableAt_const _)
    rw [← hg1_diff.lineDeriv_eq_fderiv, lineDeriv]
    have h_in : ∀ s : ℝ, g1 (x + s • b 1) = fx (x 0) * deriv χy (x 1 + s) := fun s ↦ by
      have hd_pt := (hsm.differentiable (by simp)) (x + s • b 1)
      dsimp only [g1]
      rw [← hd_pt.lineDeriv_eq_fderiv, lineDeriv]
      have hpath : (fun t : ℝ ↦ cavityRawMode L_O l_O j ((x + s • b 1) + t • b 1)) =
          fun t ↦ fx (x 0) * χy (x 1 + s + t) := by
        ext t
        have h0 : ((x + s • b 1) + t • b 1) 0 = x 0 := by
          simp [b, EuclideanSpace.basisFun_apply]
        have h1 : ((x + s • b 1) + t • b 1) 1 = x 1 + s + t := by
          simp [b, EuclideanSpace.basisFun_apply]
        simp only [cavityRawMode, fx, kj, χx, χy, h0, h1]
      rw [hpath]
      have h0' := deriv_comp_const_add (fun r : ℝ ↦ fx (x 0) * χy r) (x 1 + s) 0
      simp only [add_zero] at h0'
      rw [h0', deriv_const_mul _ ((hχy_cd.differentiable (by simp)) _)]
    rw [funext h_in]
    have h0' := deriv_comp_const_add (fun u : ℝ ↦ fx (x 0) * deriv χy u) (x 1) 0
    simp only [add_zero] at h0'
    rw [h0', deriv_const_mul _ (ContDiff.differentiable_deriv_two hχy_c2 _)]
  rw [hdir0, hdir1, hfx_d2]
  simp only [cavityRawMode, fx, kj, χx, χy]
  ring

private lemma exists_bound_laplacian_cavityRawMode {L_O l_O : ℝ} (hL : 0 < L_O) (hl : 0 < l_O) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      |Δ (cavityRawMode L_O l_O j) x + (cavityWaveNumber L_O j) ^ 2 * cavityRawMode L_O l_O j x| ≤
        M₀ * (|cavityWaveNumber L_O j| + 1) := by
  let χx := cavityBumpX L_O
  let χy := cavityBumpY l_O
  have hχx_cd : ContDiff ℝ ∞ χx := contDiff_cavityBumpX L_O
  have hχy_cd : ContDiff ℝ ∞ χy := contDiff_cavityBumpY l_O
  have hχx_c2 : ContDiff ℝ (1 + 1 : ℕ) χx := hχx_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hχy_c2 : ContDiff ℝ (1 + 1 : ℕ) χy := hχy_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hχx1_cont : Continuous (deriv χx) :=
    ContDiff.continuous_deriv hχx_cd (WithTop.coe_le_coe.mpr le_top)
  have hχx2_cont : Continuous (deriv (deriv χx)) :=
    ContDiff.continuous_deriv (ContDiff.deriv' hχx_c2) le_rfl
  have hχy2_cont : Continuous (deriv (deriv χy)) :=
    ContDiff.continuous_deriv (ContDiff.deriv' hχy_c2) le_rfl
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := L_O / 8) (b := 7 * L_O / 8)).exists_bound_of_continuousOn
    hχx_cd.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := L_O / 8) (b := 7 * L_O / 8)).exists_bound_of_continuousOn
    hχx1_cont.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := L_O / 8) (b := 7 * L_O / 8)).exists_bound_of_continuousOn
    hχx2_cont.continuousOn
  obtain ⟨C0, hC0⟩ :=
    (isCompact_Icc (a := -7 * l_O / 8) (b := -l_O / 8)).exists_bound_of_continuousOn
      hχy_cd.continuous.continuousOn
  obtain ⟨C2, hC2⟩ :=
    (isCompact_Icc (a := -7 * l_O / 8) (b := -l_O / 8)).exists_bound_of_continuousOn
      hχy2_cont.continuousOn
  let M₀ : ℝ := 2 * max B1 0 * max C0 0 + max B2 0 * max C0 0 + max B0 0 * max C2 0 + 1
  refine ⟨M₀, by positivity, fun j x ↦ ?_⟩
  rw [laplacian_cavityRawMode_add_sq]
  by_cases hxK : x ∈ cavityCompactBox L_O l_O
  · have hb0 : |χx (x 0)| ≤ max B0 0 := (hB0 (x 0) hxK.1).trans (le_max_left _ _)
    have hb1 : |deriv χx (x 0)| ≤ max B1 0 := (hB1 (x 0) hxK.1).trans (le_max_left _ _)
    have hb2 : |deriv (deriv χx) (x 0)| ≤ max B2 0 := (hB2 (x 0) hxK.1).trans (le_max_left _ _)
    have hc0 : |χy (x 1)| ≤ max C0 0 := (hC0 (x 1) hxK.2).trans (le_max_left _ _)
    have hc2 : |deriv (deriv χy) (x 1)| ≤ max C2 0 := (hC2 (x 1) hxK.2).trans (le_max_left _ _)
    let kj := cavityWaveNumber L_O j
    have h1 : |2 * kj * Real.cos (kj * x 0) * deriv χx (x 0)| ≤ 2 * |kj| * max B1 0 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcos : |Real.cos (kj * x 0)| ≤ 1 := Real.abs_cos_le_one _
      calc 2 * |kj| * |Real.cos (kj * x 0)| * |deriv χx (x 0)|
          ≤ 2 * |kj| * 1 * max B1 0 := by gcongr
        _ = 2 * |kj| * max B1 0 := by ring
    have h2 : |Real.sin (kj * x 0) * deriv (deriv χx) (x 0)| ≤ max B2 0 := by
      rw [abs_mul]
      have hsin : |Real.sin (kj * x 0)| ≤ 1 := Real.abs_sin_le_one _
      calc |Real.sin (kj * x 0)| * |deriv (deriv χx) (x 0)|
          ≤ 1 * max B2 0 := by gcongr
        _ = max B2 0 := one_mul _
    have h3 : |Real.sin (kj * x 0) * χx (x 0) * deriv (deriv χy) (x 1)| ≤
        max B0 0 * max C2 0 := by
      rw [abs_mul, abs_mul]
      have hsin : |Real.sin (kj * x 0)| ≤ 1 := Real.abs_sin_le_one _
      calc |Real.sin (kj * x 0)| * |χx (x 0)| * |deriv (deriv χy) (x 1)|
          ≤ 1 * max B0 0 * max C2 0 := by gcongr
        _ = max B0 0 * max C2 0 := by ring
    have htri1 := abs_add_le
      ((2 * kj * Real.cos (kj * x 0) * deriv χx (x 0) +
        Real.sin (kj * x 0) * deriv (deriv χx) (x 0)) * χy (x 1))
      (Real.sin (kj * x 0) * χx (x 0) * deriv (deriv χy) (x 1))
    have htri2 := abs_add_le
      (2 * kj * Real.cos (kj * x 0) * deriv χx (x 0))
      (Real.sin (kj * x 0) * deriv (deriv χx) (x 0))
    rw [abs_mul] at htri1
    have hprod1 : (|2 * kj * Real.cos (kj * x 0) * deriv χx (x 0)| +
        |Real.sin (kj * x 0) * deriv (deriv χx) (x 0)|) * |χy (x 1)| ≤
        (2 * |kj| * max B1 0 + max B2 0) * max C0 0 := by
      gcongr
    have hsum := htri1.trans (add_le_add ((mul_le_mul_of_nonneg_right htri2 (abs_nonneg _)).trans
      hprod1) h3)
    refine hsum.trans ?_
    dsimp only [M₀, kj]
    have hdiff : 0 ≤ (2 * max B1 0 * max C0 0 + max B2 0 * max C0 0 +
          max B0 0 * max C2 0 + 1) * (|cavityWaveNumber L_O j| + 1) -
        ((2 * |cavityWaveNumber L_O j| * max B1 0 + max B2 0) * max C0 0 +
          max B0 0 * max C2 0) := by
      ring_nf; positivity
    linarith [sub_nonneg.mp hdiff]
  · simp only [cavityCompactBox, mem_ofPred_eq, not_and_or] at hxK
    have hzero : (2 * cavityWaveNumber L_O j * Real.cos (cavityWaveNumber L_O j * x 0) *
          deriv (cavityBumpX L_O) (x 0) +
        Real.sin (cavityWaveNumber L_O j * x 0) *
          deriv (deriv (cavityBumpX L_O)) (x 0)) * cavityBumpY l_O (x 1) +
      Real.sin (cavityWaveNumber L_O j * x 0) * cavityBumpX L_O (x 0) *
        deriv (deriv (cavityBumpY l_O)) (x 1) = 0 := by
      rcases hxK with hx0 | hx1
      · have hev : cavityBumpX L_O =ᶠ[𝓝 (x 0)] fun _ ↦ (0 : ℝ) := by
          have hop : IsOpen (Icc (L_O / 8) (7 * L_O / 8))ᶜ := isClosed_Icc.isOpen_compl
          filter_upwards [hop.mem_nhds hx0] with s hs
          exact cavityBumpX_supp hL hs
        have h0 : cavityBumpX L_O (x 0) = 0 := hev.eq_of_nhds
        have hd1 : deriv (cavityBumpX L_O) (x 0) = 0 := by rw [hev.deriv_eq]; simp
        have hd2 : deriv (deriv (cavityBumpX L_O)) (x 0) = 0 := by
          have hevd : deriv (cavityBumpX L_O) =ᶠ[𝓝 (x 0)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hev.eventually_nhds] with s hs
            rw [Filter.EventuallyEq.deriv_eq hs]; simp
          rw [hevd.deriv_eq]; simp
        simp [h0, hd1, hd2]
      · have hev : cavityBumpY l_O =ᶠ[𝓝 (x 1)] fun _ ↦ (0 : ℝ) := by
          have hop : IsOpen (Icc (-7 * l_O / 8) (-l_O / 8))ᶜ := isClosed_Icc.isOpen_compl
          filter_upwards [hop.mem_nhds hx1] with t ht
          exact cavityBumpY_supp hl ht
        have h0 : cavityBumpY l_O (x 1) = 0 := hev.eq_of_nhds
        have hd2 : deriv (deriv (cavityBumpY l_O)) (x 1) = 0 := by
          have hevd : deriv (cavityBumpY l_O) =ᶠ[𝓝 (x 1)] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hev.eventually_nhds] with t ht
            rw [Filter.EventuallyEq.deriv_eq ht]; simp
          rw [hevd.deriv_eq]; simp
        simp [h0, hd2]
    rw [hzero, abs_zero]
    positivity

private lemma eLpNorm_le_of_compact_bound
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKc : IsCompact K) {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hg_supp : ∀ x ∉ K, g x = 0) {B C : ℝ} (hB : 0 ≤ B)
    (hg_bound : ∀ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ≤ B)
    (hBC : B * (volume K).toReal ^ ((1 : ℝ) / 2) ≤ C) :
    eLpNorm g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ ENNReal.ofReal C := by
  let μK := (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict K
  have hvolK_lt : volume K < ⊤ := hKc.measure_lt_top
  have h_eq_K : eLpNorm g 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      eLpNorm g 2 μK := by
    rw [eLpNorm_congr_ae (g := K.indicator g)
      (.of_forall fun x ↦ by
        by_cases hxK : x ∈ K
        · simp [Set.indicator_of_mem hxK]
        · simp [Set.indicator_of_notMem hxK, hg_supp x hxK])]
    exact (eLpNorm_indicator_eq_eLpNorm_restrict hKc.measurableSet.nullMeasurableSet).le
  have hdom : eLpNorm g 2 μK ≤ (μK univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal B :=
    eLpNorm_le_of_ae_bound hg_meas.restrict (Filter.Eventually.of_forall fun x ↦ hg_bound x)
  have hμK_univ : μK univ = volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) K :=
    Measure.restrict_apply_univ K
  have hmeas : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) K ≤ volume K :=
    Measure.restrict_apply_le _ _
  have hfin : (μK univ) ^ (ENNReal.toReal 2)⁻¹ ≤
      ENNReal.ofReal ((volume K).toReal ^ ((1 : ℝ) / 2)) := by
    rw [hμK_univ, ENNReal.toReal_ofNat, ← one_div,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.rpow_le_rpow (hmeas.trans_eq (ENNReal.ofReal_toReal hvolK_lt.ne).symm)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine (h_eq_K.trans hdom).trans ((mul_le_mul_of_nonneg_right hfin (by positivity)).trans ?_)
  rw [mul_comm, ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal hBC

/-- Explicit smooth cutoff-extended quasimode family on the unbounded open-cavity domain
`openCavityExteriorDomain L_O l_O` (`main.tex`, lines 244–251, `def:quasimodes`):
compactly supported inside `K = [L_O / 8, 7 * L_O / 8] × [-7 * l_O / 8, -l_O / 8] ⊆ Ω`, with
wave numbers `k_j = 4 (j + 1) π / L_O → ∞`, unit `L²(Ω)` norm, `O(k_j + 1)` Helmholtz residual,
and both weak Dirichlet and weak Neumann boundary conditions on `Γ ⊆ ∂Ω`. -/
theorem exists_openCavity_quasimodeFamily (bc : BoundaryCondition) {L_O l_O : ℝ}
    (hL : 0 < L_O) (hl : 0 < l_O) {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ frontier (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (C : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ → ℝ),
      0 < C ∧
      (∀ j : ℕ, k j = 4 * ((j : ℝ) + 1) * π / L_O) ∧
      IsQuasimodeFamily bc (openCavityExteriorDomain L_O l_O) Γ
        (fun κ ↦ C * (|κ| + 1)) u k := by
  let Ω := openCavityExteriorDomain L_O l_O
  let K := cavityCompactBox L_O l_O
  have hKc : IsCompact K := isCompact_cavityCompactBox L_O l_O
  have hKΩ : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := cavityCompactBox_subset_openCavity hL hl
  let k : ℕ → ℝ := cavityWaveNumber L_O
  let w : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := cavityRawMode L_O l_O
  let nrm : ℕ → ℝ := cavityNorm L_O l_O
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ := cavityMode L_O l_O
  have hw_cd : ∀ j : ℕ, ContDiff ℝ ∞ (w j) := contDiff_cavityRawMode L_O l_O
  have hw_tsupp : ∀ j : ℕ, tsupport (w j) ⊆ K := tsupport_cavityRawMode_subset hL hl
  have hnrm_pos : ∀ j : ℕ, 0 < nrm j := cavityNorm_pos hL hl
  have hnrm_lb : ∀ j : ℕ, Real.sqrt ((L_O / 4) * (l_O / 2)) ≤ nrm j := cavityNorm_ge hL hl
  have hu_cd : ∀ j : ℕ, ContDiff ℝ ∞ (u j) := fun j ↦
    Complex.ofRealCLM.contDiff.comp ((hw_cd j).div_const (nrm j))
  have hu_tsupp : ∀ j : ℕ, tsupport (u j) ⊆ K := fun j ↦ by
    refine (tsupport_comp_subset (g := fun r : ℝ ↦ (r : ℂ)) Complex.ofReal_zero
      (fun x ↦ w j x / nrm j)).trans ?_
    have heq : Function.support (fun x ↦ w j x / nrm j) = Function.support (w j) := by
      ext x; simp [(hnrm_pos j).ne']
    rw [tsupport, heq]
    exact hw_tsupp j
  have hu_memLp : ∀ j : ℕ, MemLp (u j) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun j ↦ by
      have hcpt : HasCompactSupport (u j) :=
        HasCompactSupport.intro hKc fun x hxK ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ hxK (hu_tsupp j h)
      exact ((hu_cd j).continuous.memLp_of_hasCompactSupport hcpt).restrict
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hu_eLpNorm : ∀ j : ℕ,
      eLpNorm (u j) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) = 1 := fun j ↦ by
    rw [(hu_memLp j).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have h_one : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖u j x‖ ^ (2 : ℝ) = 1 := by
      have heq : ∀ x : EuclideanSpace ℝ (Fin 2),
          ‖u j x‖ ^ (2 : ℝ) = (1 / nrm j ^ 2) * ‖(w j x : ℂ)‖ ^ 2 := fun x ↦ by
        rw [Real.rpow_two]
        simp only [u, cavityMode, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
        ring
      simp_rw [heq]
      rw [integral_const_mul]
      have hsq : nrm j ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ‖(w j x : ℂ)‖ ^ 2 :=
        Real.sq_sqrt ((by positivity : 0 < (L_O / 4) * (l_O / 2)).trans_le
          (setIntegral_sq_cavityRawMode_ge hL hl j)).le
      rw [← hsq]
      field_simp [(hnrm_pos j).ne']
    rw [h_one, Real.one_rpow, ENNReal.ofReal_one]
  obtain ⟨M₀, hM₀, hM₀_bound⟩ := exists_bound_laplacian_cavityRawMode hL hl
  let c₀ := Real.sqrt ((L_O / 4) * (l_O / 2))
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  let M : ℝ := M₀ / c₀
  let g_res : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun j x ↦ -Δ (u j) x - ((k j : ℂ) ^ 2) * u j x
  have hg_supp : ∀ j : ℕ, ∀ x ∉ K, g_res j x = 0 := fun j x hxK ↦ by
    have hnx : x ∉ tsupport (u j) := fun h ↦ hxK (hu_tsupp j h)
    have hΔ0 : Δ (u j) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hnx (TauCeti.tsupport_laplacian_subset (u j) h)
    have hu0 : u j x = 0 := image_eq_zero_of_notMem_tsupport hnx
    simp [g_res, hΔ0, hu0]
  have hg_bound : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      ‖g_res j x‖ ≤ M * (|k j| + 1) := fun j x ↦ by
    have hΔu : Δ (u j) x = (((Δ (w j) x) / nrm j : ℝ) : ℂ) := by
      let L : ℝ →L[ℝ] ℂ := ((nrm j)⁻¹ : ℝ) • Complex.ofRealCLM
      have hu_eq : u j = L ∘ w j := funext fun y ↦ by
        simp [L, u, w, nrm, cavityMode, div_eq_inv_mul, Complex.real_smul]
      have hc := ((hw_cd j).of_le (WithTop.coe_le_coe.mpr le_top) :
          ContDiff ℝ 2 _).contDiffAt.laplacian_CLM_comp_left (l := L) (x := x)
      rw [hu_eq, hc]
      simp [L, div_eq_inv_mul, Complex.real_smul]
    have hres_eq : g_res j x =
        (-((Δ (w j) x + (k j) ^ 2 * w j x) / nrm j : ℝ) : ℂ) := by
      simp only [g_res, hΔu, u, w, nrm, cavityMode]
      push_cast; ring
    rw [hres_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (hnrm_pos j)]
    have hnum : |Δ (w j) x + (k j) ^ 2 * w j x| ≤ M * (|k j| + 1) * c₀ := by
      have hM_mul : M * (|k j| + 1) * c₀ = M₀ * (|k j| + 1) := by
        dsimp only [M]; field_simp [hc₀.ne']
      rw [hM_mul]
      exact hM₀_bound j x
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hc₀ (hnrm_lb j)).trans
      ((div_le_iff₀ hc₀).mpr hnum)
  let C : ℝ := M * (volume K).toReal ^ ((1 : ℝ) / 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, u, k, hC_pos, fun _ ↦ rfl, ?_⟩
  rw [isQuasimodeFamily_def]
  refine ⟨openCavityExteriorDomain_unbounded L_O l_O, ?_, ⟨K, hKc, hKΩ, hu_tsupp⟩, ?_, fun j ↦ ?_⟩
  · have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun j : ℕ ↦ (4 * π / L_O) * ((j : ℝ) + 1)) atTop atTop :=
      h1.const_mul_atTop (by positivity)
    convert h2 using 1
    ext j; dsimp only [k, cavityWaveNumber]; ring
  · intro j
    have hu_c1 : ContDiff ℝ 1 (u j) := (hu_cd j).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ⟨ContDiffOn.memH1Loc hu_c1.contDiffOn, hu_memLp j, hu_eLpNorm j⟩
  · have hu_c1 : ContDiff ℝ 1 (u j) := (hu_cd j).of_le (WithTop.coe_le_coe.mpr le_top)
    have hu_c2 : ContDiff ℝ 2 (u j) := (hu_cd j).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcpt : HasCompactSupport (g_res j) := HasCompactSupport.intro hKc (hg_supp j)
    have hcont : Continuous (g_res j) :=
      hu_c2.continuous_laplacian.neg.sub (continuous_const.mul (hu_cd j).continuous)
    have hg_mem : MemLp (g_res j) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (hcont.memLp_of_hasCompactSupport hcpt).restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    have hres : HasDistHelmholtzResidual Ω (k j) (u j) (g_res j) :=
      ContDiffOn.hasDistHelmholtzResidual_of_memLp hu_c2.contDiffOn hg_mem
    have hnorm_le : eLpNorm (g_res j) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        ENNReal.ofReal (C * (|k j| + 1)) :=
      eLpNorm_le_of_compact_bound hKc hcont.aestronglyMeasurable (hg_supp j) (by positivity)
        (hg_bound j) (by dsimp only [C]; nlinarith [abs_nonneg (k j)])
    refine ⟨g_res j, hres, hnorm_le, ?_⟩
    cases bc
    · exact hasWeakDirichletBC_of_tsupport_subset_compact_open hΓ hKc hKΩ (hu_tsupp j)
    · exact hasWeakNeumannBC_of_tsupport_subset_compact_open hKc hKΩ (hu_tsupp j)
        (ContDiffOn.memH1Loc hu_c1.contDiffOn) hres

/-- Corollary: `exists_openCavity_quasimodeFamily` immediately produces a closure-supported
quasimode family (`IsClosureSupportedQuasimodeFamily`) on `openCavityExteriorDomain L_O l_O`. -/
theorem exists_openCavity_closureSupportedQuasimodeFamily (bc : BoundaryCondition) {L_O l_O : ℝ}
    (hL : 0 < L_O) (hl : 0 < l_O) {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ : Γ ⊆ frontier (openCavityExteriorDomain L_O l_O : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ (C : ℝ) (u : ℕ → EuclideanSpace ℝ (Fin 2) → ℂ) (k : ℕ → ℝ),
      0 < C ∧
      (∀ j : ℕ, k j = 4 * ((j : ℝ) + 1) * π / L_O) ∧
      IsClosureSupportedQuasimodeFamily bc (openCavityExteriorDomain L_O l_O) Γ
        (fun κ ↦ C * (|κ| + 1)) u k := by
  obtain ⟨C, u, k, hC, hk, hqm⟩ := exists_openCavity_quasimodeFamily bc hL hl hΓ
  exact ⟨C, u, k, hC, hk, hqm.toClosureSupported⟩

end OpenCavityQuasimodes

/-! ### 2. Section 4 concrete numerical parameter checks (`main.tex`, lines 255–297) -/

section NumericalChecks

/-- Verification of Section 4 parameters (`main.tex`, lines 255–297):
for `L_O = 1.3`, `l_O = 0.4`, `θ = 4π / 10`:
1. `k_{0,3} = π √((1/2)² / 1.3² + 3² / 0.4²) ≈ 23.5929...`, within `2 × 10⁻³` of `k = 23.591`;
2. `k_{0,13} = π √((1/2)² / 1.3² + 13² / 0.4²) ≈ 102.1088...`, within `2 × 10⁻³` of `k = 102.11`. -/
theorem section4_cavity_resonance_parameters :
    let L_O : ℝ := 13 / 10
    let l_O : ℝ := 4 / 10
    |cavityResonanceWaveNumber L_O l_O 0 3 - (23591 / 1000 : ℝ)| < 2 / 1000 ∧
    |cavityResonanceWaveNumber L_O l_O 0 13 - (10211 / 100 : ℝ)| < 2 / 1000 := by
  intro L_O l_O
  have hpi_lo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hpi_hi : π < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  constructor
  · have hrad : (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 / L_O ^ 2 + ((3 : ℕ) : ℝ) ^ 2 / l_O ^ 2 =
        38125 / 676 := by
      push_cast; dsimp only [L_O, l_O]; norm_num
    have hsq_lo : (7509855 / 1000000 : ℝ) ^ 2 < 38125 / 676 := by norm_num
    have hsq_hi : (38125 / 676 : ℝ) < (7509856 / 1000000 : ℝ) ^ 2 := by norm_num
    have hs_lo : (7509855 / 1000000 : ℝ) < Real.sqrt (38125 / 676) :=
      Real.lt_sqrt_of_sq_lt hsq_lo
    have hs_hi : Real.sqrt (38125 / 676) < (7509856 / 1000000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr hsq_hi
    rw [cavityResonanceWaveNumber_def, hrad, abs_lt]
    constructor <;> nlinarith
  · have hrad : (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 / L_O ^ 2 + ((13 : ℕ) : ℝ) ^ 2 / l_O ^ 2 =
        714125 / 676 := by
      push_cast; dsimp only [L_O, l_O]; norm_num
    have hsq_lo : (3250227 / 100000 : ℝ) ^ 2 < 714125 / 676 := by norm_num
    have hsq_hi : (714125 / 676 : ℝ) < (3250228 / 100000 : ℝ) ^ 2 := by norm_num
    have hs_lo : (3250227 / 100000 : ℝ) < Real.sqrt (714125 / 676) :=
      Real.lt_sqrt_of_sq_lt hsq_lo
    have hs_hi : Real.sqrt (714125 / 676) < (3250228 / 100000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr hsq_hi
    rw [cavityResonanceWaveNumber_def, hrad, abs_lt]
    constructor <;> nlinarith

end NumericalChecks

end Papers.arxiv_2511_04512

end
