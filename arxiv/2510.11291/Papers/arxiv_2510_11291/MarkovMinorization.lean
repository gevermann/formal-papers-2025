module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MultistepErgodicity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_11291.MarkovKernel

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multi-Step Doeblin Minorization for the Augmented-State NOS Markov Kernel

This module formalizes coordinate-product Lebesgue minorization on $\mathbb{R}^N$, uniform affine
box minorization for both compound-Poisson exponential-jump arrivals (`compoundPoissonArrivals`)
and independent Gaussian arrivals (`gaussianArrivals`), and $(M + 2)$-step small-set Doeblin
minorization of `nosSlotKernel` on Lyapunov sublevel sets (`nosSlotKernel_pow_minorized_of_affine`,
`nosSlotKernel_pow_minorized`) for Section IV-D (`arXiv:2510.11291v2`,
`References.tex:475–496`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_11291.pi_smul_le_pi`,
  `Papers.arxiv_2510_11291.expMeasure_pi_affine_minorizes_volume_Icc`,
  `Papers.arxiv_2510_11291.boxVolume`,
  `Papers.arxiv_2510_11291.HasAffineBoxMinorization`:
  coordinate-product measure minorization, affine exponential Lebesgue minorization, and uniform
  box-minorization predicate on $\mathbb{R}^N$.
* `Papers.arxiv_2510_11291.hasAffineBoxMinorization_compoundPoissonArrivals`,
  `Papers.arxiv_2510_11291.gaussianArrivals`,
  `Papers.arxiv_2510_11291.hasAffineBoxMinorization_gaussianArrivals`:
  uniform affine box minorization for compound-Poisson and non-degenerate Gaussian arrival laws.
* `Papers.arxiv_2510_11291.nosSlotKernel_pow_minorized_of_affine`,
  `Papers.arxiv_2510_11291.nosSlotKernel_pow_minorized`:
  $(M + 2)$-step small-set Doeblin minorization of `nosSlotKernel` on sublevel sets
  `{X | nosLyapunovWeight P cξ X ≤ R}`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory.Kernel Real

namespace Papers.arxiv_2510_11291

/-! ## Section 1: Coordinate-Product and Affine Box Minorization -/

private lemma lintegral_mono_measure' {α : Type} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (hμ₁₂ : μ₁ ≤ μ₂) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ₁ ≤ ∫⁻ x, f x ∂μ₂ := by
  rw [lintegral_eq_iSup_eapprox_lintegral hf, lintegral_eq_iSup_eapprox_lintegral hf]
  refine iSup_mono fun n ↦ ?_
  simp only [SimpleFunc.lintegral]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (Measure.le_iff'.mp hμ₁₂ _) bot_le

private lemma smul_prod_le_prod {X₁ X₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {c₁ c₂ : ℝ≥0∞} {α₁ β₁ : Measure X₁} {α₂ β₂ : Measure X₂}
    [SigmaFinite α₂] [SigmaFinite β₂]
    (h₁ : c₁ • α₁ ≤ β₁) (h₂ : c₂ • α₂ ≤ β₂) :
    (c₁ * c₂) • (α₁.prod α₂) ≤ β₁.prod β₂ := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, Measure.prod_apply hE, Measure.prod_apply hE, mul_assoc]
  have hinner : c₂ * ∫⁻ x₁, α₂ (Prod.mk x₁ ⁻¹' E) ∂α₁ ≤
      ∫⁻ x₁, β₂ (Prod.mk x₁ ⁻¹' E) ∂α₁ := by
    rw [← lintegral_const_mul c₂ (measurable_measure_prodMk_left hE)]
    refine lintegral_mono fun x₁ ↦ ?_
    simpa only [_root_.smul_apply, smul_eq_mul] using Measure.le_iff'.mp h₂ (Prod.mk x₁ ⁻¹' E)
  have houter : c₁ * (c₂ * ∫⁻ x₁, α₂ (Prod.mk x₁ ⁻¹' E) ∂α₁) ≤
      ∫⁻ x₁, β₂ (Prod.mk x₁ ⁻¹' E) ∂(c₁ • α₁) := by
    rw [lintegral_smul_measure, smul_eq_mul]
    gcongr
  exact houter.trans (lintegral_mono_measure' h₁ (measurable_measure_prodMk_left hE))

/-- Coordinate-product measure minorization on `Fin n → ℝ`. -/
theorem pi_smul_le_pi {n : ℕ} (c : Fin n → ℝ≥0∞) (ν μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] [∀ i, SigmaFinite (μ i)] (h : ∀ i, c i • ν i ≤ μ i) :
    (∏ i : Fin n, c i) • Measure.pi ν ≤ Measure.pi μ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, one_smul]
    refine Measure.le_iff.2 fun s _ ↦ ?_
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hs : s = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun x ↦ by simpa [Subsingleton.elim x x₀] using hx₀
      rw [hs, Measure.pi_univ, Measure.pi_univ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, le_rfl]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hν_eq : ((ν 0).prod (Measure.pi fun j : Fin n ↦ ν j.succ)).map e.symm = Measure.pi ν :=
      (measurePreserving_piFinSuccAbove ν 0).symm.map_eq
    have hμ_eq : ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ)).map e.symm = Measure.pi μ :=
      (measurePreserving_piFinSuccAbove μ 0).symm.map_eq
    have hprod := smul_prod_le_prod (h 0) (ih (fun j ↦ c j.succ) (fun j ↦ ν j.succ)
      (fun j ↦ μ j.succ) (fun j ↦ h j.succ))
    refine Measure.le_iff.2 fun E hE ↦ ?_
    rw [← hν_eq, ← hμ_eq, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply e.symm.measurable hE, Measure.map_apply e.symm.measurable hE]
    simpa only [_root_.smul_apply, smul_eq_mul] using Measure.le_iff'.mp hprod (e.symm ⁻¹' E)

/-- Coordinate-by-coordinate affine exponential Lebesgue minorization on `Fin N → ℝ`. -/
theorem expMeasure_pi_affine_minorizes_volume_Icc {N : ℕ} {γ : Fin N → ℝ}
    (hγ : ∀ i, 0 < γ i) {s B Y_max A δ : ℝ}
    (hs : 0 < s) (hAB : 0 ≤ A - B) (hAY : A + δ ≤ -B + s * Y_max) (hδ : 0 < δ)
    {b : Fin N → ℝ} (hb : ∀ i, b i ∈ Set.Icc (-B) B)
    {E : Set (Fin N → ℝ)} (hE : MeasurableSet E) :
    (∏ i : Fin N, ENNReal.ofReal (γ i * Real.exp (-γ i * Y_max) / s)) *
        (Measure.pi fun _ : Fin N ↦ volume) (E ∩ Set.pi Set.univ fun _ ↦ Set.Icc A (A + δ)) ≤
      (Measure.pi fun i ↦ expMeasure (γ i))
        {y : Fin N → ℝ | (∀ i, 0 ≤ y i) ∧ (fun i ↦ b i + s * y i) ∈ E} := by
  set I_box : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc A (A + δ)
  have hI_box : MeasurableSet I_box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  set T : (Fin N → ℝ) → (Fin N → ℝ) := fun y i ↦ b i + s * y i
  have hT : Measurable T :=
    Measurable.of_eval fun i ↦ measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hcoord : ∀ i : Fin N,
      ENNReal.ofReal (γ i * Real.exp (-γ i * Y_max) / s) • (volume.restrict (Set.Icc A (A + δ))) ≤
        (expMeasure (γ i)).map (fun y ↦ b i + s * y) := fun i ↦ by
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
    exact expMeasure_affine_minorizes_volume_Icc (hγ i) hs hAB hAY hδ (hb i) hS
  have hsf_exp : ∀ i : Fin N, SigmaFinite (expMeasure (γ i)) := fun i ↦ by
    have : IsProbabilityMeasure (expMeasure (γ i)) := isProbabilityMeasure_expMeasure (hγ i)
    infer_instance
  have hsf_map : ∀ i : Fin N, SigmaFinite ((expMeasure (γ i)).map (fun y ↦ b i + s * y)) :=
    fun i ↦ by
      have : IsProbabilityMeasure (expMeasure (γ i)) := isProbabilityMeasure_expMeasure (hγ i)
      have hm : Measurable (fun y : ℝ ↦ b i + s * y) :=
        measurable_const.add (measurable_const.mul measurable_id)
      have : IsProbabilityMeasure ((expMeasure (γ i)).map (fun y ↦ b i + s * y)) :=
        ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      infer_instance
  have hpi := pi_smul_le_pi
    (fun i ↦ ENNReal.ofReal (γ i * Real.exp (-γ i * Y_max) / s))
    (fun _ : Fin N ↦ volume.restrict (Set.Icc A (A + δ)))
    (fun i ↦ (expMeasure (γ i)).map (fun y ↦ b i + s * y)) hcoord
  have hrest : Measure.pi (fun _ : Fin N ↦ volume.restrict (Set.Icc A (A + δ))) =
      (Measure.pi fun _ : Fin N ↦ volume).restrict I_box :=
    (Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ))
      (fun _ : Fin N ↦ Set.Icc A (A + δ))).symm
  have hmap : Measure.pi (fun i : Fin N ↦ (expMeasure (γ i)).map (fun y ↦ b i + s * y)) =
      (Measure.pi fun i ↦ expMeasure (γ i)).map T :=
    (Measure.pi_map_pi (μ := fun i ↦ expMeasure (γ i))
      (f := fun i (y : ℝ) ↦ b i + s * y)
      fun i ↦ (measurable_const.add (measurable_id.const_mul s)).aemeasurable).symm
  rw [hrest, hmap] at hpi
  have heval := Measure.le_iff'.mp hpi (E ∩ I_box)
  rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply (hE.inter hI_box),
    Set.inter_assoc, Set.inter_self, Measure.map_apply hT (hE.inter hI_box)] at heval
  have hsub : T ⁻¹' (E ∩ I_box) ⊆
      {y : Fin N → ℝ | (∀ i, 0 ≤ y i) ∧ (fun i ↦ b i + s * y i) ∈ E} := by
    intro y hy
    refine ⟨fun i ↦ ?_, hy.1⟩
    have hmem : b i + s * y i ∈ Set.Icc A (A + δ) := hy.2 i (Set.mem_univ i)
    have hsy : 0 ≤ s * y i := by linarith [hmem.1, (hb i).2]
    exact nonneg_of_mul_nonneg_right hsy hs
  exact heval.trans (measure_mono hsub)

/-- Box restriction of $N$-dimensional Lebesgue measure on $[A, A + \delta]^N$. -/
@[expose] noncomputable def boxVolume {N : ℕ} (A δ : ℝ) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N ↦ volume).restrict (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc A (A + δ))

lemma boxVolume_def {N : ℕ} (A δ : ℝ) :
    boxVolume (N := N) A δ =
      (Measure.pi fun _ : Fin N ↦ volume).restrict
        (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc A (A + δ)) := rfl

lemma isProbabilityMeasure_boxVolume_one {N : ℕ} (A : ℝ) :
    IsProbabilityMeasure (boxVolume (N := N) A 1) := by
  refine ⟨?_⟩
  rw [boxVolume, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.pi_pi]
  simp

/-- Affine box minorization predicate for an arrival distribution `arrLaw` on $\mathbb{R}^N$. -/
@[expose] def HasAffineBoxMinorization {N : ℕ} (arrLaw : Measure (Fin N → ℝ)) : Prop :=
  ∀ (B A δ s : ℝ), 0 < δ → 0 < s → B ≤ A →
    ∃ c > 0, ∀ b : Fin N → ℝ, (∀ i, b i ∈ Set.Icc (-B) B) →
      ENNReal.ofReal c • boxVolume A δ ≤ arrLaw.map (fun η i ↦ b i + s * η i)

lemma hasAffineBoxMinorization_def {N : ℕ} (arrLaw : Measure (Fin N → ℝ)) :
    HasAffineBoxMinorization arrLaw =
      (∀ (B A δ s : ℝ), 0 < δ → 0 < s → B ≤ A →
        ∃ c > 0, ∀ b : Fin N → ℝ, (∀ i, b i ∈ Set.Icc (-B) B) →
          ENNReal.ofReal c • boxVolume A δ ≤ arrLaw.map (fun η i ↦ b i + s * η i)) := rfl

theorem hasAffineBoxMinorization_compoundPoissonArrivals {N : ℕ} (r : Fin N → ℝ≥0)
    {γ : Fin N → ℝ} (hr : ∀ i, 0 < (r i : ℝ)) (hγ : ∀ i, 0 < γ i) :
    HasAffineBoxMinorization (compoundPoissonArrivals r γ) := by
  intro B A δ s hδ hs hBA
  set Y_max : ℝ := (A + δ + B) / s
  have hAY : A + δ ≤ -B + s * Y_max := by
    have hmul : s * Y_max = A + δ + B := mul_div_cancel₀ _ hs.ne'
    linarith
  have hAB : 0 ≤ A - B := sub_nonneg.mpr hBA
  set c : ℝ := ∏ i : Fin N, ((r i : ℝ) * Real.exp (-(r i : ℝ))) *
    (γ i * Real.exp (-γ i * Y_max) / s)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦
    mul_pos (mul_pos (hr i) (Real.exp_pos _)) (div_pos (mul_pos (hγ i) (Real.exp_pos _)) hs)
  refine ⟨c, hc_pos, fun b hb ↦ ?_⟩
  set T : (Fin N → ℝ) → (Fin N → ℝ) := fun η i ↦ b i + s * η i
  have hT : Measurable T :=
    Measurable.of_eval fun i ↦ measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hsf_exp : ∀ i : Fin N, SigmaFinite (expMeasure (γ i)) := fun i ↦ by
    have : IsProbabilityMeasure (expMeasure (γ i)) := isProbabilityMeasure_expMeasure (hγ i)
    infer_instance
  have hsf_cp : ∀ i : Fin N, SigmaFinite (compoundPoissonArrivalLaw (r i) (γ i)) := fun i ↦ by
    have : IsProbabilityMeasure (compoundPoissonArrivalLaw (r i) (γ i)) :=
      isProbabilityMeasure_compoundPoissonArrivalLaw (r i) (hγ i)
    infer_instance
  have hcp_le := pi_smul_le_pi
    (fun i ↦ ENNReal.ofReal ((r i : ℝ) * Real.exp (-(r i : ℝ))))
    (fun i ↦ expMeasure (γ i))
    (fun i ↦ compoundPoissonArrivalLaw (r i) (γ i))
    (fun i ↦ compoundPoissonMeasure_ge_smul_expMeasure (r i) (γ i))
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, boxVolume, Measure.restrict_apply hE,
    Measure.map_apply hT hE]
  have hexp := expMeasure_pi_affine_minorizes_volume_Icc hγ hs hAB hAY hδ hb hE
  have heval := Measure.le_iff'.mp hcp_le {y : Fin N → ℝ | (∀ i, 0 ≤ y i) ∧ T y ∈ E}
  rw [_root_.smul_apply, smul_eq_mul] at heval
  have hmono1 :
      (∏ i : Fin N, ENNReal.ofReal ((r i : ℝ) * Real.exp (-(r i : ℝ)))) *
        ((∏ i : Fin N, ENNReal.ofReal (γ i * Real.exp (-γ i * Y_max) / s)) *
          (Measure.pi fun _ : Fin N ↦ volume) (E ∩ Set.pi Set.univ fun _ ↦ Set.Icc A (A + δ))) ≤
      (∏ i : Fin N, ENNReal.ofReal ((r i : ℝ) * Real.exp (-(r i : ℝ)))) *
        (Measure.pi fun i ↦ expMeasure (γ i))
          {y : Fin N → ℝ | (∀ i, 0 ≤ y i) ∧ T y ∈ E} := by gcongr
  have hsub : {y : Fin N → ℝ | (∀ i, 0 ≤ y i) ∧ T y ∈ E} ⊆ T ⁻¹' E := fun _ hy ↦ hy.2
  have hprod_eq : ENNReal.ofReal c =
      (∏ i : Fin N, ENNReal.ofReal ((r i : ℝ) * Real.exp (-(r i : ℝ)))) *
        (∏ i : Fin N, ENNReal.ofReal (γ i * Real.exp (-γ i * Y_max) / s)) := by
    rw [← Finset.prod_mul_distrib]
    dsimp [c]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      mul_nonneg (mul_nonneg (hr i).le (Real.exp_pos _).le)
        (div_nonneg (mul_nonneg (hγ i).le (Real.exp_pos _).le) hs.le))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact ENNReal.ofReal_mul (mul_nonneg (hr i).le (Real.exp_pos _).le)
  rw [hprod_eq, mul_assoc]
  exact hmono1.trans (heval.trans (measure_mono hsub))

/-- Independent per-bearer Gaussian arrival measure on $\mathbb{R}^N$. -/
@[expose] noncomputable def gaussianArrivals {N : ℕ} (m : Fin N → ℝ) (v : Fin N → ℝ≥0) :
    Measure (Fin N → ℝ) :=
  Measure.pi fun i ↦ gaussianReal (m i) (v i)

lemma gaussianArrivals_def {N : ℕ} (m : Fin N → ℝ) (v : Fin N → ℝ≥0) :
    gaussianArrivals m v = Measure.pi fun i ↦ gaussianReal (m i) (v i) := rfl

lemma isProbabilityMeasure_gaussianArrivals {N : ℕ} (m : Fin N → ℝ) (v : Fin N → ℝ≥0) :
    IsProbabilityMeasure (gaussianArrivals m v) := by
  rw [gaussianArrivals_def]
  infer_instance

private lemma gaussianReal_affine_minorizes_volume_Icc {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {s B A δ b : ℝ} (hs : 0 < s) (hb : b ∈ Set.Icc (-B) B) {E : Set ℝ} (hE : MeasurableSet E) :
    let Y_max : ℝ := (|A| + |A + δ| + |B|) / s
    let c : ℝ := ((√(2 * π * v))⁻¹ * Real.exp (-(Y_max + |m|) ^ 2 / (2 * (v : ℝ)))) / s
    ENNReal.ofReal c * (volume.restrict (Set.Icc A (A + δ))) E ≤
      ((gaussianReal m v).map (fun y ↦ b + s * y)) E := by
  intro Y_max c
  set F : Set ℝ := E ∩ Set.Icc A (A + δ)
  have hF : MeasurableSet F := hE.inter measurableSet_Icc
  set T : ℝ → ℝ := fun y ↦ b + s * y
  have hT : Measurable T := measurable_const.add (measurable_id.const_mul s)
  set d : ℝ := (√(2 * π * v))⁻¹ * Real.exp (-(Y_max + |m|) ^ 2 / (2 * (v : ℝ)))
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hY_nn : 0 ≤ Y_max := by dsimp [Y_max]; positivity
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hc_eq : c = d / s := rfl
  have hmono : ((gaussianReal m v).map T) F ≤ ((gaussianReal m v).map T) E :=
    measure_mono Set.inter_subset_left
  rw [Measure.map_apply hT hF, gaussianReal_apply m hv (T ⁻¹' F)] at hmono
  have hpt : ∀ y ∈ T ⁻¹' F, ENNReal.ofReal d ≤ gaussianPDF m v y := by
    intro y hy
    have hmem : b + s * y ∈ Set.Icc A (A + δ) := hy.2
    have hb_abs : |b| ≤ |B| := (abs_le.mpr hb).trans (le_abs_self B)
    have hT_abs : |b + s * y| ≤ |A| + |A + δ| := by
      rw [abs_le]
      constructor
      · linarith [hmem.1, neg_abs_le A, abs_nonneg (A + δ)]
      · linarith [hmem.2, le_abs_self (A + δ), abs_nonneg A]
    have hsy_abs : s * |y| ≤ s * Y_max := by
      have hid : s * y = (b + s * y) - b := by ring
      have htri : |s * y| ≤ |b + s * y| + |b| :=
        calc |s * y| = |(b + s * y) - b| := congrArg abs hid
          _ ≤ |b + s * y| + |b| := abs_sub (b + s * y) b
      have hmul_eq : |s * y| = s * |y| := by rw [abs_mul, abs_of_pos hs]
      have hsY : s * Y_max = |A| + |A + δ| + |B| := by dsimp [Y_max]; field_simp [hs.ne']
      linarith
    have hy_abs : |y| ≤ Y_max := (mul_le_mul_iff_right₀ hs).mp hsy_abs
    have hym_abs : |y - m| ≤ Y_max + |m| := (abs_sub y m).trans (by gcongr)
    have hsq : (y - m) ^ 2 ≤ (Y_max + |m|) ^ 2 := by
      rw [← sq_abs (y - m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hym_abs 2
    have hexp_arg : -(Y_max + |m|) ^ 2 / (2 * (v : ℝ)) ≤ -(y - m) ^ 2 / (2 * (v : ℝ)) := by
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have hden_pos : 0 < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (inv_nonneg.mpr hden_pos.le)
  have hlint : ENNReal.ofReal d * volume (T ⁻¹' F) ≤ ∫⁻ y in T ⁻¹' F, gaussianPDF m v y := by
    have hc_int : ∫⁻ _ in T ⁻¹' F, ENNReal.ofReal d = ENNReal.ofReal d * volume (T ⁻¹' F) := by
      rw [setLIntegral_const]
    rw [← hc_int]
    exact setLIntegral_mono_ae' (hT hF) (ae_of_all _ hpt)
  have hvol : volume (T ⁻¹' F) = ENNReal.ofReal s⁻¹ * volume F := by
    have hpre : T ⁻¹' F = (fun y : ℝ ↦ s * y) ⁻¹' ((fun z : ℝ ↦ b + z) ⁻¹' F) := rfl
    rw [hpre, Real.volume_preimage_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs),
      measure_preimage_add]
  have hconst : ENNReal.ofReal c = ENNReal.ofReal d * ENNReal.ofReal s⁻¹ := by
    rw [hc_eq, div_eq_mul_inv, ENNReal.ofReal_mul hd_pos.le]
  rw [Measure.restrict_apply hE]
  calc ENNReal.ofReal c * volume F
      = ENNReal.ofReal d * (ENNReal.ofReal s⁻¹ * volume F) := by rw [hconst, mul_assoc]
    _ = ENNReal.ofReal d * volume (T ⁻¹' F) := by rw [← hvol]
    _ ≤ ∫⁻ y in T ⁻¹' F, gaussianPDF m v y := hlint
    _ ≤ ((gaussianReal m v).map T) E := hmono

/-- Uniform affine box minorization for independent non-degenerate Gaussian arrivals
`gaussianArrivals m v`. -/
theorem hasAffineBoxMinorization_gaussianArrivals {N : ℕ}
    (m : Fin N → ℝ) {v : Fin N → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    HasAffineBoxMinorization (gaussianArrivals m v) := by
  intro B A δ s hδ hs hBA
  set Y_max : ℝ := (|A| + |A + δ| + |B|) / s
  set c_coord : Fin N → ℝ := fun i ↦
    ((√(2 * π * v i))⁻¹ * Real.exp (-(Y_max + |m i|) ^ 2 / (2 * (v i : ℝ)))) / s
  have hc_coord_pos : ∀ i, 0 < c_coord i := fun i ↦ by
    have hv_pos : (0 : ℝ) < (v i : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv i))
    dsimp [c_coord]
    positivity
  set c : ℝ := ∏ i : Fin N, c_coord i
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ hc_coord_pos i
  refine ⟨c, hc_pos, fun b hb ↦ ?_⟩
  set I_box : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc A (A + δ)
  set T : (Fin N → ℝ) → (Fin N → ℝ) := fun η i ↦ b i + s * η i
  have hcoord : ∀ i : Fin N,
      ENNReal.ofReal (c_coord i) • (volume.restrict (Set.Icc A (A + δ))) ≤
        (gaussianReal (m i) (v i)).map (fun y ↦ b i + s * y) := fun i ↦ by
    refine Measure.le_iff.2 fun E hE ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul]
    exact gaussianReal_affine_minorizes_volume_Icc (hv i) hs (hb i) hE
  have hsf_map : ∀ i : Fin N,
      SigmaFinite ((gaussianReal (m i) (v i)).map (fun y ↦ b i + s * y)) := fun i ↦ by
    have hm : Measurable (fun y : ℝ ↦ b i + s * y) :=
      measurable_const.add (measurable_const.mul measurable_id)
    have : IsProbabilityMeasure ((gaussianReal (m i) (v i)).map (fun y ↦ b i + s * y)) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    infer_instance
  have hpi := pi_smul_le_pi
    (fun i ↦ ENNReal.ofReal (c_coord i))
    (fun _ : Fin N ↦ volume.restrict (Set.Icc A (A + δ)))
    (fun i ↦ (gaussianReal (m i) (v i)).map (fun y ↦ b i + s * y)) hcoord
  have hrest : Measure.pi (fun _ : Fin N ↦ volume.restrict (Set.Icc A (A + δ))) =
      boxVolume (N := N) A δ :=
    (Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ))
      (fun _ : Fin N ↦ Set.Icc A (A + δ))).symm
  have hmap : Measure.pi (fun i : Fin N ↦ (gaussianReal (m i) (v i)).map (fun y ↦ b i + s * y)) =
      (gaussianArrivals m v).map T :=
    (Measure.pi_map_pi (μ := fun i ↦ gaussianReal (m i) (v i))
      (f := fun i (y : ℝ) ↦ b i + s * y)
      fun i ↦ (measurable_const.add (measurable_id.const_mul s)).aemeasurable).symm
  have hprod_eq : ENNReal.ofReal c = ∏ i : Fin N, ENNReal.ofReal (c_coord i) := by
    dsimp [c]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hc_coord_pos i).le)
  rw [hrest, hmap, ← hprod_eq] at hpi
  exact hpi

/-! ## Section 2: `(M + 2)`-Step Small-Set Doeblin Minorization for `nosSlotKernel` -/

private lemma spike_and_reset_of_ge_Vtrig {vTh c d ν τRst μ rBar ε v u : ℝ}
    (hμ : 0 < μ) (hrBar : 0 ≤ rBar) (hε : 0 < ε)
    (hv : |vTh * (rBar + ε) / μ| ≤ v) :
    spikeIndicator vTh μ v rBar ε = 1 ∧
      nosResetState vTh c d ν τRst μ rBar ε v u = (softResetV c ν τRst v, softResetU d u) := by
  have hden : 0 < rBar + ε := by linarith
  have htrig : vTh ≤ spikeTriggerRatio μ v rBar ε := by
    rw [spikeTriggerRatio_apply, le_div_iff₀ hden]
    have h1 : vTh * (rBar + ε) / μ ≤ v := (le_abs_self _).trans hv
    calc vTh * (rBar + ε)
        = μ * (vTh * (rBar + ε) / μ) := by field_simp [hμ.ne']
      _ ≤ μ * v := mul_le_mul_of_nonneg_left h1 hμ.le
  simp only [spikeIndicator_def, nosResetState_def, htrig, ↓reduceIte, and_self]

private noncomputable def nosBaseV {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (X : NOSAugmentedState N M) (i : Fin N) : ℝ :=
  X.1 i + h * (fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i - P.χ * (X.1 i - P.vRef) +
    P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j)

private lemma nosSlotEulerV_eq_baseV_add {N M : ℕ} (P : NOSParameters N) (h : ℝ)
    (X : NOSAugmentedState N M) (η : Fin N → ℝ) (i : Fin N) :
    nosSlotEulerV P h X η i = nosBaseV P h X i + (h / P.ς) * η i := by
  simp only [nosSlotEulerV_def, nosExcitabilityDrift_def, nosBaseV]
  ring

private noncomputable def nosBaseVBound {N : ℕ} (P : NOSParameters N) (h Bv Bu Bξ : ℝ) : ℝ :=
  Bv + h * (P.α / P.κ + |P.β| * Bv + Bu + |P.χ| * (Bv + |P.vRef|) +
    P.g * (∑ i : Fin N, ∑ j : Fin N, |P.W i j|) * Bξ)

private lemma nosBaseVBound_nonneg {N : ℕ} {P : NOSParameters N}
    (hAs : NOSArrivalAndDriftAssumptions P) {h Bv Bu Bξ : ℝ}
    (hh : 0 < h) (hBv : 0 ≤ Bv) (hBu : 0 ≤ Bu) (hBξ : 0 ≤ Bξ) :
    0 ≤ nosBaseVBound P h Bv Bu Bξ := by
  have h1 : 0 ≤ P.α / P.κ := div_nonneg hAs.α_nonneg hAs.κ_pos.le
  have h2 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |P.W i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have h3 := hAs.g_nonneg
  rw [nosBaseVBound]
  positivity

private lemma abs_nosBaseV_le {N M : ℕ} {P : NOSParameters N}
    (hAs : NOSArrivalAndDriftAssumptions P) {h Bv Bu Bξ : ℝ} (hh : 0 < h) (hBξ : 0 ≤ Bξ)
    {X : NOSAugmentedState N M} (hv : ∀ j, |X.1 j| ≤ Bv) (hu : ∀ j, |X.2.1 j| ≤ Bu)
    (hξ : ∀ m j, |X.2.2 m j| ≤ Bξ) (i : Fin N) :
    |nosBaseV P h X i| ≤ nosBaseVBound P h Bv Bu Bξ := by
  have hsat0 : 0 ≤ fSat P.α P.κ (X.1 i) := fSat_nonneg hAs.α_nonneg hAs.κ_pos _
  have hsat1 : fSat P.α P.κ (X.1 i) ≤ P.α / P.κ := by
    rcases eq_or_lt_of_le hAs.α_nonneg with hα0 | hαpos
    · simp [← hα0, fSat_apply]
    · exact (fSat_lt_div hαpos hAs.κ_pos _).le
  have hdel_le : ∀ j, |nosDelayLineDelayed X.2.2 j| ≤ Bξ := fun j ↦ by
    rw [nosDelayLineDelayed_def]
    split_ifs
    · exact hξ _ j
    · simpa using hBξ
  have hW_sum : |∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j| ≤
      (∑ i' : Fin N, ∑ j : Fin N, |P.W i' j|) * Bξ := by
    calc |∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j|
        ≤ ∑ j : Fin N, |P.W i j * nosDelayLineDelayed X.2.2 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |P.W i j| * Bξ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdel_le j) (abs_nonneg _)
      _ = (∑ j : Fin N, |P.W i j|) * Bξ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin N, ∑ j : Fin N, |P.W i' j|) * Bξ :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (P.W i' j))
              (Finset.mem_univ i)) hBξ
  have hdrift : |fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i - P.χ * (X.1 i - P.vRef) +
      P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j| ≤
      P.α / P.κ + |P.β| * Bv + Bu + |P.χ| * (Bv + |P.vRef|) +
        P.g * (∑ i' : Fin N, ∑ j : Fin N, |P.W i' j|) * Bξ := by
    have h1 := abs_add_le
      (fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i - P.χ * (X.1 i - P.vRef))
      (P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j)
    have h2 := abs_sub
      (fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i) (P.χ * (X.1 i - P.vRef))
    have h3 := abs_sub (fSat P.α P.κ (X.1 i) + P.β * X.1 i) (X.2.1 i)
    have h4 := abs_add_le (fSat P.α P.κ (X.1 i)) (P.β * X.1 i)
    have h5 : |P.β * X.1 i| ≤ |P.β| * Bv := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    have h6 : |P.χ * (X.1 i - P.vRef)| ≤ |P.χ| * (Bv + |P.vRef|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub (X.1 i) P.vRef).trans (by gcongr; exact hv i))
        (abs_nonneg _)
    have h7 : |P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j| ≤
        P.g * (∑ i' : Fin N, ∑ j : Fin N, |P.W i' j|) * Bξ := by
      rw [abs_mul, abs_of_nonneg hAs.g_nonneg, mul_assoc]
      exact mul_le_mul_of_nonneg_left hW_sum hAs.g_nonneg
    rw [abs_of_nonneg hsat0] at h4
    have hu_i := hu i
    linarith
  rw [nosBaseV, nosBaseVBound]
  calc |X.1 i + h * (fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i - P.χ * (X.1 i - P.vRef) +
          P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j)|
      ≤ |X.1 i| + |h * (fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i - P.χ * (X.1 i - P.vRef) +
          P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j)| := abs_add_le _ _
    _ = |X.1 i| + h * |fSat P.α P.κ (X.1 i) + P.β * X.1 i - X.2.1 i - P.χ * (X.1 i - P.vRef) +
          P.g * ∑ j : Fin N, P.W i j * nosDelayLineDelayed X.2.2 j| := by
        rw [abs_mul, abs_of_pos hh]
    _ ≤ Bv + h * (P.α / P.κ + |P.β| * Bv + Bu + |P.χ| * (Bv + |P.vRef|) +
          P.g * (∑ i' : Fin N, ∑ j : Fin N, |P.W i' j|) * Bξ) :=
        add_le_add (hv i) (mul_le_mul_of_nonneg_left hdrift hh.le)

/-- General `(M + 2)`-step small-set Doeblin minorization for `nosSlotKernel` on sublevel sets
`{X | nosLyapunovWeight P cξ X ≤ R}` under `HasAffineBoxMinorization arrLaw`. -/
theorem nosSlotKernel_pow_minorized_of_affine {N M : ℕ}
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (arrLaw : Measure (Fin N → ℝ)) [IsProbabilityMeasure arrLaw]
    (hAff : HasAffineBoxMinorization arrLaw)
    (hAs : NOSArrivalAndDriftAssumptions P) (hh : 0 < h)
    {cξ : ℝ} (hcξ : 0 < cξ) (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε)
    {R : ℝ} (hR : 0 < R) :
    ∃ α > 0, ∃ ν : Measure (NOSAugmentedState N M),
      IsProbabilityMeasure ν ∧
      IsSmallSetDoeblinMinorized
        ((nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw) ^ (M + 2))
        {X | nosLyapunovWeight P cξ X ≤ R} α ν := by
  set κ := nosSlotKernel (M := M) P h μ rBar ε vTh arrLaw
  set V_trig : ℝ := 1 + ∑ i : Fin N, |vTh * (rBar i + ε) / μ i|
  have htrig_le : ∀ i : Fin N, |vTh * (rBar i + ε) / μ i| ≤ V_trig := fun i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ abs_nonneg (vTh * (rBar j + ε) / μ j))
      (Finset.mem_univ i)
    linarith
  set Bv0 : ℝ := Real.sqrt R
  set Bu0 : ℝ := Real.sqrt (P.a * P.b * R)
  set Bξ0 : ℝ := max 1 (Real.sqrt (2 ^ M * R / cξ))
  have hBξ0_ge1 : 1 ≤ Bξ0 := le_max_left 1 _
  have hBξ0_nn : 0 ≤ Bξ0 := zero_le_one.trans hBξ0_ge1
  let Bvu : ℕ → ℝ × ℝ := Nat.rec (Bv0, Bu0) fun _ p ↦
    let Yt := max 0 ((P.ς / h) * (V_trig + nosBaseVBound P h p.1 p.2 Bξ0))
    (2 * |P.c| + nosBaseVBound P h p.1 p.2 Bξ0 + (h / P.ς) * (Yt + 1),
     |1 - h * P.a| * p.2 + h * P.a * P.b * p.1 + |P.d|)
  have hBvu_nn : ∀ t : ℕ, 0 ≤ (Bvu t).1 ∧ 0 ≤ (Bvu t).2 := by
    intro t
    induction t with
    | zero => exact ⟨Real.sqrt_pos.mpr hR |>.le, Real.sqrt_nonneg _⟩
    | succ t ih =>
      have hb := nosBaseVBound_nonneg hAs hh ih.1 ih.2 hBξ0_nn
      have hYt : 0 ≤ max 0 ((P.ς / h) * (V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0)) :=
        le_max_left _ _
      have hς := hAs.ς_pos
      have ha := hAs.a_pos
      have hbp := hAs.b_pos
      have ih1 := ih.1
      have ih2 := ih.2
      change 0 ≤ 2 * |P.c| + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0 +
          (h / P.ς) * (max 0 ((P.ς / h) * (V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0)) +
            1) ∧
        0 ≤ |1 - h * P.a| * (Bvu t).2 + h * P.a * P.b * (Bvu t).1 + |P.d|
      exact ⟨by positivity, by positivity⟩
  let Reach : ℕ → Set (NOSAugmentedState N M) := fun t ↦
    {X | (∀ i, |X.1 i| ≤ (Bvu t).1) ∧ (∀ i, |X.2.1 i| ≤ (Bvu t).2) ∧
      (∀ m : Fin M, m.val < t → ∀ i, X.2.2 m i = 1) ∧ (∀ m i, |X.2.2 m i| ≤ Bξ0)}
  have hReach_meas : ∀ t : ℕ, MeasurableSet (Reach t) := fun t ↦ by
    have h1 : MeasurableSet {X : NOSAugmentedState N M | ∀ i, |X.1 i| ≤ (Bvu t).1} := by
      rw [show {X : NOSAugmentedState N M | ∀ i, |X.1 i| ≤ (Bvu t).1} =
          ⋂ i : Fin N, {X : NOSAugmentedState N M | |X.1 i| ≤ (Bvu t).1} by ext; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_stateV_apply i).norm measurable_const
    have h2 : MeasurableSet {X : NOSAugmentedState N M | ∀ i, |X.2.1 i| ≤ (Bvu t).2} := by
      rw [show {X : NOSAugmentedState N M | ∀ i, |X.2.1 i| ≤ (Bvu t).2} =
          ⋂ i : Fin N, {X : NOSAugmentedState N M | |X.2.1 i| ≤ (Bvu t).2} by ext; simp]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_stateU_apply i).norm measurable_const
    have h3 : MeasurableSet {X : NOSAugmentedState N M |
        ∀ m : Fin M, m.val < t → ∀ i, X.2.2 m i = 1} := by
      rw [show {X : NOSAugmentedState N M | ∀ m : Fin M, m.val < t → ∀ i, X.2.2 m i = 1} =
          ⋂ m : Fin M, ⋂ _ : m.val < t, ⋂ i : Fin N,
            {X : NOSAugmentedState N M | X.2.2 m i = 1} by ext; simp]
      exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
        (measurable_stateDelayLine_apply m i) (measurableSet_singleton 1)
    have h4 : MeasurableSet {X : NOSAugmentedState N M | ∀ m i, |X.2.2 m i| ≤ Bξ0} := by
      rw [show {X : NOSAugmentedState N M | ∀ m i, |X.2.2 m i| ≤ Bξ0} =
          ⋂ m : Fin M, ⋂ i : Fin N, {X : NOSAugmentedState N M | |X.2.2 m i| ≤ Bξ0} by
          ext; simp]
      exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_stateDelayLine_apply m i).norm measurable_const
    convert ((h1.inter h2).inter h3).inter h4 using 1
    ext X
    simp [Reach, Set.mem_inter_iff, and_assoc]
  have hSub_Reach0 : ∀ X₀ : NOSAugmentedState N M,
      nosLyapunovWeight P cξ X₀ ≤ R → X₀ ∈ Reach 0 := fun X₀ hX₀ ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun m hm ↦ False.elim (Nat.not_lt_zero _ hm), fun m i ↦ ?_⟩
    · rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt
        ((sq_stateV_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ.le X₀ i).trans hX₀)
    · rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      exact Real.sqrt_le_sqrt
        ((sq_stateU_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ.le X₀ i).trans
          (mul_le_mul_of_nonneg_left hX₀ (mul_pos hAs.a_pos hAs.b_pos).le))
    · refine le_trans ?_ (le_max_right 1 _)
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
      have hle := sq_stateDelayLine_le_nosLyapunovWeight hAs.a_pos hAs.b_pos hcξ X₀ m i
      exact Real.sqrt_le_sqrt (hle.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX₀ (by positivity)) hcξ.le))
  have hStep_Reach : ∀ t : ℕ, ∃ pt > 0, ∀ X ∈ Reach t,
      ENNReal.ofReal pt ≤ κ X (Reach (t + 1)) := fun t ↦ by
    set Yt : ℝ := max 0 ((P.ς / h) * (V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0))
    have hYt_nn : 0 ≤ Yt := le_max_left 0 _
    obtain ⟨pt, hpt_pos, hpt_le⟩ := hAff 0 Yt 1 1 zero_lt_one zero_lt_one hYt_nn
    refine ⟨pt, hpt_pos, fun X hX ↦ ?_⟩
    set I_box : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc Yt (Yt + 1)
    have hI_box : MeasurableSet I_box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hprob_box := Measure.le_iff'.mp
      (hpt_le (fun _ ↦ 0) (fun _ ↦ ⟨by norm_num, by norm_num⟩)) I_box
    rw [_root_.smul_apply, smul_eq_mul] at hprob_box
    have hbox1 : boxVolume (N := N) Yt 1 I_box = 1 := by
      rw [boxVolume, Measure.restrict_apply hI_box, Set.inter_self, Measure.pi_pi]
      simp
    rw [hbox1, mul_one] at hprob_box
    have hmap_id : (arrLaw.map fun η (i : Fin N) ↦ (0 : ℝ) + 1 * η i) = arrLaw := by
      have hid : (fun η (i : Fin N) ↦ (0 : ℝ) + 1 * η i) = id := by ext η i; simp
      rw [hid, Measure.map_id]
    rw [hmap_id] at hprob_box
    have hsub : I_box ⊆ (fun η ↦ nosSlotStep P h μ rBar ε vTh η X) ⁻¹' (Reach (t + 1)) := by
      intro η hη
      have hη_mem : ∀ i, Yt ≤ η i ∧ η i ≤ Yt + 1 := fun i ↦ hη i (Set.mem_univ i)
      have hv1_ge : ∀ i, V_trig ≤ nosSlotEulerV P h X η i := fun i ↦ by
        rw [nosSlotEulerV_eq_baseV_add]
        have hbase := abs_nosBaseV_le hAs hh hBξ0_nn hX.1 hX.2.1 hX.2.2.2 i
        have hbase_ge : -nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0 ≤ nosBaseV P h X i :=
          (abs_le.mp hbase).1
        have hη_lower : (P.ς / h) * (V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0) ≤ η i :=
          (le_max_right _ _).trans (hη_mem i).1
        have hmul : V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0 ≤ (h / P.ς) * η i := by
          have hp : 0 < h / P.ς := div_pos hh hAs.ς_pos
          calc V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0
              = (h / P.ς) * ((P.ς / h) * (V_trig + nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0)) := by
                  field_simp [hh.ne', hAs.ς_pos.ne']
            _ ≤ (h / P.ς) * η i := mul_le_mul_of_nonneg_left hη_lower hp.le
        linarith
      have hsr : ∀ i, spikeIndicator vTh (μ i) (nosSlotEulerV P h X η i) (rBar i) ε = 1 ∧
          nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
            (nosSlotEulerV P h X η i) (nosSlotEulerU P h X i) =
            (softResetV P.c P.ν P.τRst (nosSlotEulerV P h X η i),
             softResetU P.d (nosSlotEulerU P h X i)) :=
        fun i ↦ spike_and_reset_of_ge_Vtrig (hμ i) (hrBar i) hε
          ((htrig_le i).trans (hv1_ge i))
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun m hm i ↦ ?_, fun m i ↦ ?_⟩
      · change |(nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
            (nosSlotEulerV P h X η i) (nosSlotEulerU P h X i)).1| ≤ (Bvu (t + 1)).1
        rw [(hsr i).2, softResetV_apply]
        have hρ_le : Real.exp (-P.ν * P.τRst) ≤ 1 := hAs.softResetV_contraction_factor.le
        have hv1_abs : |nosSlotEulerV P h X η i| ≤
            nosBaseVBound P h (Bvu t).1 (Bvu t).2 Bξ0 + (h / P.ς) * (Yt + 1) := by
          rw [nosSlotEulerV_eq_baseV_add]
          have hη0 : 0 ≤ η i := hYt_nn.trans (hη_mem i).1
          have h1 := abs_add_le (nosBaseV P h X i) ((h / P.ς) * η i)
          have h2 : |(h / P.ς) * η i| ≤ (h / P.ς) * (Yt + 1) := by
            rw [abs_of_nonneg (mul_nonneg (div_nonneg hh.le hAs.ς_pos.le) hη0)]
            exact mul_le_mul_of_nonneg_left (hη_mem i).2 (div_nonneg hh.le hAs.ς_pos.le)
          linarith [abs_nosBaseV_le hAs hh hBξ0_nn hX.1 hX.2.1 hX.2.2.2 i]
        have htri : |P.c + (nosSlotEulerV P h X η i - P.c) * Real.exp (-P.ν * P.τRst)| ≤
            2 * |P.c| + |nosSlotEulerV P h X η i| := by
          have h1 := abs_add_le P.c ((nosSlotEulerV P h X η i - P.c) * Real.exp (-P.ν * P.τRst))
          have h2 : |(nosSlotEulerV P h X η i - P.c) * Real.exp (-P.ν * P.τRst)| ≤
              |nosSlotEulerV P h X η i - P.c| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_of_le_one_right (abs_nonneg _) hρ_le
          have h3 := abs_sub (nosSlotEulerV P h X η i) P.c
          linarith
        exact htri.trans (by dsimp [Bvu, Yt]; linarith)
      · change |(nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
            (nosSlotEulerV P h X η i) (nosSlotEulerU P h X i)).2| ≤ (Bvu (t + 1)).2
        rw [(hsr i).2, softResetU_apply]
        have hu1_eq : nosSlotEulerU P h X i = (1 - h * P.a) * X.2.1 i + h * P.a * P.b * X.1 i := by
          simp only [nosSlotEulerU_def, nosRecoveryDrift_def]; ring
        have hu1_abs : |nosSlotEulerU P h X i| ≤
            |1 - h * P.a| * (Bvu t).2 + h * P.a * P.b * (Bvu t).1 := by
          rw [hu1_eq]
          have h1 := abs_add_le ((1 - h * P.a) * X.2.1 i) (h * P.a * P.b * X.1 i)
          have ha := hAs.a_pos; have hbp := hAs.b_pos
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h * P.a * P.b)] at h1
          have ha1 := mul_le_mul_of_nonneg_left (hX.2.1 i) (abs_nonneg (1 - h * P.a))
          have hb1 := mul_le_mul_of_nonneg_left (hX.1 i)
            (by positivity : 0 ≤ h * P.a * P.b)
          linarith
        exact (abs_add_le (nosSlotEulerU P h X i) P.d).trans
          (by dsimp [Bvu]; linarith)
      · change nosDelayLinePush
            (fun j ↦ spikeIndicator vTh (μ j) (nosSlotEulerV P h X η j) (rBar j) ε)
            X.2.2 m i = 1
        rw [nosDelayLinePush_def]
        dsimp only
        split_ifs with hm0
        · exact (hsr i).1
        · have hm_lt :
              (⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ : Fin M).val < t := by
            dsimp only
            omega
          exact hX.2.2.1 ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ hm_lt i
      · change |nosDelayLinePush
            (fun j ↦ spikeIndicator vTh (μ j) (nosSlotEulerV P h X η j) (rBar j) ε)
            X.2.2 m i| ≤ Bξ0
        rw [nosDelayLinePush_def]
        dsimp only
        split_ifs
        · rw [(hsr i).1, abs_one]; exact hBξ0_ge1
        · exact hX.2.2.2 _ i
    rw [nosSlotKernel_apply P h μ rBar ε vTh arrLaw X, Measure.map_apply
      (measurable_nosSlotStep_apply P h μ rBar ε vTh X) (hReach_meas (t + 1))]
    exact hprob_box.trans (measure_mono hsub)
  choose p_seq hp_pos hp_le using hStep_Reach
  set p_M : ℝ := ∏ t : Fin M, p_seq t.val
  have hpM_pos : 0 < p_M := Finset.prod_pos fun t _ ↦ hp_pos t.val
  have hReachM_prob : ∀ X₀ ∈ Reach 0, ENNReal.ofReal p_M ≤ (κ ^ M) X₀ (Reach M) := by
    intro X₀ hX₀
    have hind : ∀ k : ℕ, ENNReal.ofReal (∏ t : Fin k, p_seq t.val) ≤ (κ ^ k) X₀ (Reach k) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, pow_zero]
        rw [Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' _ (hReach_meas 0),
          Set.indicator_of_mem hX₀]
        exact le_rfl
      | succ k ih =>
        rw [Fin.prod_univ_castSucc, ENNReal.ofReal_mul
          (Finset.prod_nonneg fun t _ ↦ (hp_pos t.val).le),
          Kernel.pow_succ_apply_eq_lintegral κ k X₀ (hReach_meas (k + 1))]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1 : ENNReal.ofReal (p_seq k) * (κ ^ k) X₀ (Reach k) ≤
            ∫⁻ Y in Reach k, κ Y (Reach (k + 1)) ∂((κ ^ k) X₀) := by
          rw [← setLIntegral_const (Reach k) (ENNReal.ofReal (p_seq k))]
          exact setLIntegral_mono_ae' (hReach_meas k) (ae_of_all _ fun Y hY ↦ hp_le k Y hY)
        have h2 : ENNReal.ofReal (∏ t : Fin k, p_seq t.val) * ENNReal.ofReal (p_seq k) ≤
            ENNReal.ofReal (p_seq k) * (κ ^ k) X₀ (Reach k) := by
          rw [mul_comm (ENNReal.ofReal (p_seq k))]
          gcongr
        exact h2.trans (h1.trans (setLIntegral_le_lintegral _ _))
    exact hind M
  set BvM : ℝ := (Bvu M).1
  set BuM : ℝ := (Bvu M).2
  set ρ : ℝ := Real.exp (-P.ν * P.τRst)
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le : ρ ≤ 1 := hAs.softResetV_contraction_factor.le
  set Bu1M : ℝ := |1 - h * P.a| * BuM + h * P.a * P.b * BvM
  set BuM1 : ℝ := Bu1M + |P.d|
  set s_u : ℝ := h ^ 2 * P.a * P.b * ρ / P.ς
  have hs_u : 0 < s_u := by have := hAs.a_pos; have := hAs.b_pos; have := hAs.ς_pos; positivity
  set B_u : ℝ := |1 - h * P.a| * BuM1 +
    h * P.a * P.b * (|P.c| + (nosBaseVBound P h BvM BuM 1 + |P.c|) * ρ) + |P.d|
  set habρ : ℝ := h * P.a * P.b * ρ
  have hhabρ : 0 < habρ := by have := hAs.a_pos; have := hAs.b_pos; positivity
  set A_u : ℝ := max B_u (V_trig * habρ + |1 - h * P.a| * BuM1 +
    h * P.a * P.b * |P.c| * (1 - ρ) + |P.d|)
  have hBuAu : B_u ≤ A_u := le_max_left _ _
  obtain ⟨c_u, hc_u, hmin_u⟩ := hAff B_u A_u 1 s_u zero_lt_one hs_u hBuAu
  set Bv1M : ℝ := (A_u + 1 + |1 - h * P.a| * BuM1 +
    h * P.a * P.b * |P.c| * (1 - ρ) + |P.d|) / habρ
  set BvM1 : ℝ := |P.c| + (Bv1M + |P.c|) * ρ
  set s_v : ℝ := h * ρ / P.ς
  have hs_v : 0 < s_v := by have := hAs.ς_pos; positivity
  set B_v : ℝ := |P.c| + (nosBaseVBound P h BvM1 BuM1 1 + |P.c|) * ρ
  set A_v : ℝ := max B_v (P.c + (V_trig - P.c) * ρ)
  have hBvAv : B_v ≤ A_v := le_max_left _ _
  obtain ⟨c_v, hc_v, hmin_v⟩ := hAff B_v A_v 1 s_v zero_lt_one hs_v hBvAv
  set const1 : Fin M → Fin N → ℝ := fun _ _ ↦ 1
  set ν_v : Measure (Fin N → ℝ) := boxVolume A_v 1
  set ν_u : Measure (Fin N → ℝ) := boxVolume A_u 1
  set ν_ξ : Measure (Fin M → Fin N → ℝ) := Measure.dirac const1
  have hprob_v : IsProbabilityMeasure ν_v := isProbabilityMeasure_boxVolume_one A_v
  have hprob_u : IsProbabilityMeasure ν_u := isProbabilityMeasure_boxVolume_one A_u
  set ν : Measure (NOSAugmentedState N M) := ν_v.prod (ν_u.prod ν_ξ)
  have hprob_ν : IsProbabilityMeasure ν := inferInstance
  set α : ℝ := p_M * (c_u * c_v)
  have hα : 0 < α := mul_pos hpM_pos (mul_pos hc_u hc_v)
  refine ⟨α, hα, ν, hprob_ν, isSmallSetDoeblinMinorized_iff.mpr ⟨hα.le, hprob_ν,
    fun X₀ hX₀ E hE ↦ ?_⟩⟩
  set I_u : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc A_u (A_u + 1)
  set I_v : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc A_v (A_v + 1)
  have hI_u : MeasurableSet I_u := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hI_v : MeasurableSet I_v := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have htwo : ∀ X_M ∈ Reach M, ENNReal.ofReal (c_u * c_v) * ν E ≤ (κ ^ 2) X_M E := by
    intro X_M hXM
    have hXM_ξ : X_M.2.2 = const1 := funext fun m ↦ funext fun i ↦ hXM.2.2.1 m m.isLt i
    set u1_M := nosSlotEulerU P h X_M
    have hu1_M_abs : ∀ i, |u1_M i| ≤ Bu1M := fun i ↦ by
      have heq : u1_M i = (1 - h * P.a) * X_M.2.1 i + h * P.a * P.b * X_M.1 i := by
        simp only [u1_M, nosSlotEulerU_def, nosRecoveryDrift_def]; ring
      rw [heq]
      have h1 := abs_add_le ((1 - h * P.a) * X_M.2.1 i) (h * P.a * P.b * X_M.1 i)
      have ha := hAs.a_pos; have hbp := hAs.b_pos
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h * P.a * P.b)] at h1
      have ha1 := mul_le_mul_of_nonneg_left (hXM.2.1 i) (abs_nonneg (1 - h * P.a))
      have hb1 := mul_le_mul_of_nonneg_left (hXM.1 i) (by positivity : 0 ≤ h * P.a * P.b)
      linarith
    have huM1_abs : ∀ i, |u1_M i + P.d| ≤ BuM1 := fun i ↦
      (abs_add_le (u1_M i) P.d).trans (by dsimp [BuM1]; gcongr; exact hu1_M_abs i)
    set b_u : Fin N → ℝ := fun i ↦
      (1 - h * P.a) * (u1_M i + P.d) + h * P.a * P.b * (P.c + (nosBaseV P h X_M i - P.c) * ρ) + P.d
    have hb_u_mem : ∀ i, b_u i ∈ Set.Icc (-B_u) B_u := fun i ↦ by
      have hbase := abs_nosBaseV_le hAs hh zero_le_one hXM.1 hXM.2.1
        (fun m j ↦ by rw [hXM_ξ]; simp [const1]) i
      have habs : |b_u i| ≤ B_u := by
        have h1 := abs_add_le ((1 - h * P.a) * (u1_M i + P.d) +
          h * P.a * P.b * (P.c + (nosBaseV P h X_M i - P.c) * ρ)) P.d
        have h2 := abs_add_le ((1 - h * P.a) * (u1_M i + P.d))
          (h * P.a * P.b * (P.c + (nosBaseV P h X_M i - P.c) * ρ))
        have h3 : |(1 - h * P.a) * (u1_M i + P.d)| ≤ |1 - h * P.a| * BuM1 := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huM1_abs i) (abs_nonneg _)
        have h4 : |P.c + (nosBaseV P h X_M i - P.c) * ρ| ≤
            |P.c| + (nosBaseVBound P h BvM BuM 1 + |P.c|) * ρ := by
          have ha1 := abs_add_le P.c ((nosBaseV P h X_M i - P.c) * ρ)
          have ha2 : |(nosBaseV P h X_M i - P.c) * ρ| ≤
              (nosBaseVBound P h BvM BuM 1 + |P.c|) * ρ := by
            rw [abs_mul, abs_of_pos hρ_pos]
            have hsub_le : |nosBaseV P h X_M i - P.c| ≤ nosBaseVBound P h BvM BuM 1 + |P.c| :=
              (abs_sub (nosBaseV P h X_M i) P.c).trans (by gcongr)
            exact mul_le_mul_of_nonneg_right hsub_le hρ_pos.le
          linarith
        have h5 : |h * P.a * P.b * (P.c + (nosBaseV P h X_M i - P.c) * ρ)| ≤
            h * P.a * P.b * (|P.c| + (nosBaseVBound P h BvM BuM 1 + |P.c|) * ρ) := by
          have ha := hAs.a_pos; have hbp := hAs.b_pos
          rw [abs_mul, abs_of_pos (by positivity : 0 < h * P.a * P.b)]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
        dsimp [B_u]; linarith
      exact abs_le.mp habs
    set T_u : (Fin N → ℝ) → (Fin N → ℝ) := fun η_M i ↦ b_u i + s_u * η_M i
    have hT_u : Measurable T_u :=
      Measurable.of_eval fun i ↦ measurable_const.add (measurable_const.mul (measurable_pi_apply i))
    have hmin_u' := hmin_u b_u hb_u_mem
    have hE_slice_meas : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1, p.2, const1) := by
      have hcomp : Measurable fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
          ((p.1, p.2, const1) : NOSAugmentedState N M) :=
        measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      exact (measurable_const.indicator hE).comp hcomp
    have hν_eq : ν E = ∫⁻ u', (∫⁻ v', E.indicator (fun _ ↦ 1) (v', u', const1) ∂ν_v) ∂ν_u := by
      rw [Measure.prod_apply hE]
      have hinner_eq : ∀ v', (ν_u.prod ν_ξ) (Prod.mk v' ⁻¹' E) =
          ∫⁻ u', E.indicator (fun _ ↦ 1) (v', u', const1) ∂ν_u := fun v' ↦ by
        have hmk1 : Measurable (Prod.mk v' : (Fin N → ℝ) × (Fin M → Fin N → ℝ) →
            NOSAugmentedState N M) := measurable_const.prodMk measurable_id
        rw [Measure.prod_apply (hE.preimage hmk1)]
        refine lintegral_congr_ae (ae_of_all _ fun u' ↦ ?_)
        have hmk2 : Measurable (fun z : Fin M → Fin N →
          ℝ ↦ ((v', u', z) : NOSAugmentedState N M)) :=
          measurable_const.prodMk (measurable_const.prodMk measurable_id)
        change ν_ξ (Prod.mk u' ⁻¹' (Prod.mk v' ⁻¹' E)) =
          E.indicator (fun _ ↦ 1) (v', u', const1)
        have hdir : ν_ξ (Prod.mk u' ⁻¹' (Prod.mk v' ⁻¹' E)) =
            (Prod.mk u' ⁻¹' (Prod.mk v' ⁻¹' E)).indicator (fun _ ↦ 1) const1 :=
          Measure.dirac_apply' const1 (hE.preimage hmk2)
        rw [hdir]
        rfl
      simp_rw [hinner_eq]
      exact lintegral_lintegral_swap hE_slice_meas.aemeasurable
    have hslice_u_meas : Measurable fun u' : Fin N → ℝ ↦
        ∫⁻ v', E.indicator (fun _ ↦ 1) (v', u', const1) ∂ν_v :=
      hE_slice_meas.lintegral_prod_left'
    set g_u : (Fin N → ℝ) → ℝ≥0∞ :=
      I_u.indicator fun u' ↦ ENNReal.ofReal c_v *
        ∫⁻ v', E.indicator (fun _ ↦ 1) (v', u', const1) ∂ν_v
    have hg_u_meas : Measurable g_u := (hslice_u_meas.const_mul _).indicator hI_u
    have hν_u_int : ENNReal.ofReal c_v * ν E = ∫⁻ u', g_u u' ∂ν_u := by
      rw [hν_eq, ← lintegral_const_mul (ENNReal.ofReal c_v) hslice_u_meas]
      dsimp [g_u, ν_u, boxVolume]
      rw [lintegral_indicator hI_u, Measure.restrict_restrict hI_u, Set.inter_self]
    have hstep_u : ENNReal.ofReal c_u * (ENNReal.ofReal c_v * ν E) ≤
        ∫⁻ η_M, g_u (T_u η_M) ∂arrLaw := by
      rw [hν_u_int, ← smul_eq_mul, ← lintegral_smul_measure _]
      exact (lintegral_mono_measure' hmin_u' hg_u_meas).trans (by rw [lintegral_map hg_u_meas hT_u])
    have hpt_u : ∀ η_M : Fin N → ℝ, g_u (T_u η_M) ≤ κ (nosSlotStep P h μ rBar ε vTh η_M X_M) E := by
      intro η_M
      by_cases hTu : T_u η_M ∈ I_u
      · change I_u.indicator (fun u' ↦ ENNReal.ofReal c_v *
            ∫⁻ v', E.indicator (fun _ ↦ 1) (v', u', const1) ∂ν_v) (T_u η_M) ≤ _
        rw [Set.indicator_of_mem hTu]
        have hTu_mem : ∀ i, A_u ≤ T_u η_M i ∧ T_u η_M i ≤ A_u + 1 :=
          fun i ↦ hTu i (Set.mem_univ i)
        have hv1M_ge : ∀ i, V_trig ≤ nosSlotEulerV P h X_M η_M i := fun i ↦ by
          have hid_u : nosSlotEulerV P h X_M η_M i * habρ =
              T_u η_M i - (1 - h * P.a) * (u1_M i + P.d) -
                h * P.a * P.b * P.c * (1 - ρ) - P.d := by
            rw [nosSlotEulerV_eq_baseV_add]
            dsimp [T_u, b_u, s_u, habρ]
            ring
          have hAu_lower : V_trig * habρ + |1 - h * P.a| * BuM1 +
              h * P.a * P.b * |P.c| * (1 - ρ) + |P.d| ≤ T_u η_M i :=
            (le_max_right _ _).trans (hTu_mem i).1
          have h1 : -( |1 - h * P.a| * BuM1 ) ≤ (1 - h * P.a) * (u1_M i + P.d) := by
            have ha1 : |(1 - h * P.a) * (u1_M i + P.d)| ≤ |1 - h * P.a| * BuM1 := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huM1_abs i) (abs_nonneg _)
            linarith [neg_abs_le ((1 - h * P.a) * (u1_M i + P.d))]
          have h2 : -(h * P.a * P.b * |P.c| * (1 - ρ)) ≤ h * P.a * P.b * P.c * (1 - ρ) := by
            have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
            have ha := hAs.a_pos; have hbp := hAs.b_pos
            have habρ_nn : 0 ≤ h * P.a * P.b * (1 - ρ) := by positivity
            have hmul_c := mul_le_mul_of_nonneg_left (neg_abs_le P.c) habρ_nn
            linarith
          have h3 : -|P.d| ≤ P.d := neg_abs_le P.d
          have hsum_terms : -( |1 - h * P.a| * BuM1 + h * P.a * P.b * |P.c| * (1 - ρ) + |P.d| ) ≤
              (1 - h * P.a) * (u1_M i + P.d) + h * P.a * P.b * P.c * (1 - ρ) + P.d := by
            linarith [h1, h2, h3]
          have hmul : V_trig * habρ ≤ nosSlotEulerV P h X_M η_M i * habρ := by
            rw [hid_u]
            set S₁ : ℝ := |1 - h * P.a| * BuM1 + h * P.a * P.b * |P.c| * (1 - ρ) + |P.d|
            set S₂ : ℝ := (1 - h * P.a) * (u1_M i + P.d) + h * P.a * P.b * P.c * (1 - ρ) + P.d
            have hA : V_trig * habρ + S₁ ≤ T_u η_M i := by
              dsimp [S₁]; linarith [hAu_lower]
            have hS : S₂ ≤ S₁ := by
              have ha1 : (1 - h * P.a) * (u1_M i + P.d) ≤ |1 - h * P.a| * BuM1 := by
                refine (le_abs_self _).trans ?_
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huM1_abs i) (abs_nonneg _)
              have ha2 : h * P.a * P.b * P.c * (1 - ρ) ≤ h * P.a * P.b * |P.c| * (1 - ρ) := by
                have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
                have ha := hAs.a_pos; have hbp := hAs.b_pos
                have habρ_nn : 0 ≤ h * P.a * P.b * (1 - ρ) := by positivity
                have hmul_c := mul_le_mul_of_nonneg_left (le_abs_self P.c) habρ_nn
                linarith
              have ha3 : P.d ≤ |P.d| := le_abs_self P.d
              dsimp [S₁, S₂]; linarith [ha1, ha2, ha3]
            have hsub_eq : T_u η_M i - (1 - h * P.a) * (u1_M i + P.d) -
                h * P.a * P.b * P.c * (1 - ρ) - P.d = T_u η_M i - S₂ := by
              dsimp [S₂]; ring
            rw [hsub_eq]
            have hsub1 : T_u η_M i - S₁ ≤ T_u η_M i - S₂ := sub_le_sub_left hS _
            have hsub2 : V_trig * habρ ≤ T_u η_M i - S₁ := le_sub_iff_add_le.mpr hA
            exact hsub2.trans hsub1
          exact (mul_le_mul_iff_left₀ hhabρ).mp hmul
        have hv1M_abs : ∀ i, |nosSlotEulerV P h X_M η_M i| ≤ Bv1M := fun i ↦ by
          have hid_u : habρ * nosSlotEulerV P h X_M η_M i = T_u η_M i -
              (1 - h * P.a) * (u1_M i + P.d) - h * P.a * P.b * P.c * (1 - ρ) - P.d := by
            rw [nosSlotEulerV_eq_baseV_add]; dsimp [T_u, b_u, s_u, habρ]; ring
          have hAu_upper : T_u η_M i ≤ A_u + 1 := (hTu_mem i).2
          have hBu_nn : 0 ≤ B_u := by
            have hb0 := nosBaseVBound_nonneg hAs hh (hBvu_nn M).1 (hBvu_nn M).2 zero_le_one
            have ha := hAs.a_pos; have hbp := hAs.b_pos
            have h1 : 0 ≤ |1 - h * P.a| * BuM1 := mul_nonneg (abs_nonneg _)
              (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (hBvu_nn M).2)
                (mul_nonneg (mul_nonneg (mul_nonneg hh.le ha.le) hbp.le) (hBvu_nn M).1))
                (abs_nonneg _))
            have h2 : 0 ≤ h * P.a * P.b * (|P.c| + (nosBaseVBound P h BvM BuM 1 + |P.c|) * ρ) :=
              mul_nonneg (mul_nonneg (mul_nonneg hh.le ha.le) hbp.le)
                (add_nonneg (abs_nonneg _) (mul_nonneg (add_nonneg hb0 (abs_nonneg _)) hρ_pos.le))
            have h3 : 0 ≤ |P.d| := abs_nonneg _
            dsimp [B_u]
            linarith
          have habs_num : |habρ * nosSlotEulerV P h X_M η_M i| ≤
              A_u + 1 + |1 - h * P.a| * BuM1 + h * P.a * P.b * |P.c| * (1 - ρ) + |P.d| := by
            rw [hid_u]
            have h1 := abs_sub (T_u η_M i - (1 - h * P.a) * (u1_M i + P.d) -
              h * P.a * P.b * P.c * (1 - ρ)) P.d
            have h2 := abs_sub (T_u η_M i - (1 - h * P.a) * (u1_M i + P.d))
              (h * P.a * P.b * P.c * (1 - ρ))
            have h3 := abs_sub (T_u η_M i) ((1 - h * P.a) * (u1_M i + P.d))
            have h4 : |(1 - h * P.a) * (u1_M i + P.d)| ≤ |1 - h * P.a| * BuM1 := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (huM1_abs i) (abs_nonneg _)
            have h5 : |h * P.a * P.b * P.c * (1 - ρ)| ≤ h * P.a * P.b * |P.c| * (1 - ρ) := by
              have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
              have ha := hAs.a_pos; have hbp := hAs.b_pos
              have hab : 0 ≤ h * P.a * P.b := by positivity
              rw [abs_mul, abs_mul, abs_of_nonneg hab, abs_of_nonneg h1ρ]
            have hTu_abs : |T_u η_M i| ≤ A_u + 1 := by
              have hAu_ge0 : 0 ≤ A_u := hBu_nn.trans hBuAu
              rw [abs_of_nonneg (hAu_ge0.trans (hTu_mem i).1)]
              exact hAu_upper
            linarith
          rw [abs_mul, abs_of_pos hhabρ, mul_comm] at habs_num
          exact (le_div_iff₀ hhabρ).mpr habs_num
        set X_M1 := nosSlotStep P h μ rBar ε vTh η_M X_M
        have hXM1_sr : ∀ i, spikeIndicator vTh (μ i) (nosSlotEulerV P h X_M η_M i) (rBar i) ε = 1 ∧
            nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
              (nosSlotEulerV P h X_M η_M i) (u1_M i) =
              (softResetV P.c P.ν P.τRst (nosSlotEulerV P h X_M η_M i), softResetU P.d (u1_M i)) :=
          fun i ↦ spike_and_reset_of_ge_Vtrig (hμ i) (hrBar i) hε
            ((htrig_le i).trans (hv1M_ge i))
        have hXM1_v : ∀ i, |X_M1.1 i| ≤ BvM1 := fun i ↦ by
          change |(nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
              (nosSlotEulerV P h X_M η_M i) (u1_M i)).1| ≤ BvM1
          rw [(hXM1_sr i).2, softResetV_apply]
          have h1 := abs_add_le P.c ((nosSlotEulerV P h X_M η_M i - P.c) * ρ)
          have h2 : |(nosSlotEulerV P h X_M η_M i - P.c) * ρ| ≤ (Bv1M + |P.c|) * ρ := by
            rw [abs_mul, abs_of_pos hρ_pos]
            have hsub_le : |nosSlotEulerV P h X_M η_M i - P.c| ≤ Bv1M + |P.c| :=
              (abs_sub (nosSlotEulerV P h X_M η_M i) P.c).trans (by gcongr; exact hv1M_abs i)
            exact mul_le_mul_of_nonneg_right hsub_le hρ_pos.le
          dsimp [BvM1]; linarith
        have hXM1_u : ∀ i, |X_M1.2.1 i| ≤ BuM1 := fun i ↦ by
          change |(nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
              (nosSlotEulerV P h X_M η_M i) (u1_M i)).2| ≤ BuM1
          rw [(hXM1_sr i).2, softResetU_apply]
          exact huM1_abs i
        have hXM1_ξ : X_M1.2.2 = const1 := by
          have hs_eq : (fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h X_M η_M i) (rBar i) ε) =
              fun _ ↦ 1 := funext fun i ↦ (hXM1_sr i).1
          change nosDelayLinePush
            (fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h X_M η_M i) (rBar i) ε) X_M.2.2 =
            const1
          rw [hs_eq, hXM_ξ]
          exact nosDelayLinePush_const_one
        set b_v : Fin N → ℝ := fun i ↦ P.c + (nosBaseV P h X_M1 i - P.c) * ρ
        have hb_v_mem : ∀ i, b_v i ∈ Set.Icc (-B_v) B_v := fun i ↦ by
          have hbase := abs_nosBaseV_le hAs hh zero_le_one hXM1_v hXM1_u
            (fun m j ↦ by rw [hXM1_ξ]; simp [const1]) i
          have habs : |b_v i| ≤ B_v := by
            have h1 := abs_add_le P.c ((nosBaseV P h X_M1 i - P.c) * ρ)
            have h2 : |(nosBaseV P h X_M1 i - P.c) * ρ| ≤
                (nosBaseVBound P h BvM1 BuM1 1 + |P.c|) * ρ := by
              rw [abs_mul, abs_of_pos hρ_pos]
              have hsub_le : |nosBaseV P h X_M1 i - P.c| ≤ nosBaseVBound P h BvM1 BuM1 1 + |P.c| :=
                (abs_sub (nosBaseV P h X_M1 i) P.c).trans (by gcongr)
              exact mul_le_mul_of_nonneg_right hsub_le hρ_pos.le
            dsimp [B_v]; linarith
          exact abs_le.mp habs
        set T_v : (Fin N → ℝ) → (Fin N → ℝ) := fun η_M1 i ↦ b_v i + s_v * η_M1 i
        have hT_v : Measurable T_v :=
          Measurable.of_eval fun i ↦
            measurable_const.add (measurable_const.mul (measurable_pi_apply i))
        have hmin_v' := hmin_v b_v hb_v_mem
        set f_v : (Fin N → ℝ) → ℝ≥0∞ :=
          I_v.indicator fun v' ↦ E.indicator (fun _ ↦ 1) (v', T_u η_M, const1)
        have hf_v_meas : Measurable f_v :=
          ((measurable_const.indicator hE).comp
            (measurable_id.prodMk (measurable_const.prodMk measurable_const))).indicator hI_v
        have hv_eq : ENNReal.ofReal c_v * ∫⁻ v', E.indicator (fun _ ↦ 1) (v', T_u η_M,
          const1) ∂ν_v =
            ENNReal.ofReal c_v * ∫⁻ v', f_v v' ∂ν_v := by
          congr 1
          dsimp [f_v, ν_v, boxVolume]
          rw [lintegral_indicator hI_v, Measure.restrict_restrict hI_v, Set.inter_self]
        have hstep_v : ENNReal.ofReal c_v * ∫⁻ v', f_v v' ∂ν_v ≤
            ∫⁻ η_M1, f_v (T_v η_M1) ∂arrLaw := by
          rw [← smul_eq_mul, ← lintegral_smul_measure _]
          exact (lintegral_mono_measure' hmin_v' hf_v_meas).trans
            (by rw [lintegral_map hf_v_meas hT_v])
        have hpt_v : ∀ η_M1 : Fin N → ℝ,
            f_v (T_v η_M1) ≤ E.indicator (fun _ ↦ 1) (nosSlotStep P h μ rBar ε vTh η_M1 X_M1) := by
          intro η_M1
          by_cases hTv : T_v η_M1 ∈ I_v
          · change I_v.indicator (fun v' ↦ E.indicator (fun _ ↦ 1) (v', T_u η_M, const1))
                (T_v η_M1) ≤ _
            rw [Set.indicator_of_mem hTv]
            have hTv_mem : ∀ i, A_v ≤ T_v η_M1 i ∧ T_v η_M1 i ≤ A_v + 1 :=
              fun i ↦ hTv i (Set.mem_univ i)
            have hv1M1_ge : ∀ i, V_trig ≤ nosSlotEulerV P h X_M1 η_M1 i := fun i ↦ by
              have hid_v : T_v η_M1 i = P.c + (nosSlotEulerV P h X_M1 η_M1 i - P.c) * ρ := by
                rw [nosSlotEulerV_eq_baseV_add]; dsimp [T_v, b_v, s_v]; ring
              have hAv_lower : P.c + (V_trig - P.c) * ρ ≤ T_v η_M1 i :=
                (le_max_right _ _).trans (hTv_mem i).1
              have hmul : V_trig * ρ ≤ nosSlotEulerV P h X_M1 η_M1 i * ρ := by linarith
              exact (mul_le_mul_iff_left₀ hρ_pos).mp hmul
            have hM1_sr : ∀ i,
                spikeIndicator vTh (μ i) (nosSlotEulerV P h X_M1 η_M1 i) (rBar i) ε = 1 ∧
                nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
                  (nosSlotEulerV P h X_M1 η_M1 i) (nosSlotEulerU P h X_M1 i) =
                  (softResetV P.c P.ν P.τRst (nosSlotEulerV P h X_M1 η_M1 i),
                   softResetU P.d (nosSlotEulerU P h X_M1 i)) :=
              fun i ↦ spike_and_reset_of_ge_Vtrig (hμ i) (hrBar i) hε
                ((htrig_le i).trans (hv1M1_ge i))
            have hstep_eq : nosSlotStep P h μ rBar ε vTh η_M1 X_M1 =
                (T_v η_M1, T_u η_M, const1) := by
              rw [nosSlotStep_def]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · ext i
                change (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
                  (nosSlotEulerV P h X_M1 η_M1 i) (nosSlotEulerU P h X_M1 i)).1 = T_v η_M1 i
                rw [(hM1_sr i).2, softResetV_apply, nosSlotEulerV_eq_baseV_add]
                dsimp [T_v, b_v, s_v]; ring
              · ext i
                change (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
                  (nosSlotEulerV P h X_M1 η_M1 i) (nosSlotEulerU P h X_M1 i)).2 = T_u η_M i
                rw [(hM1_sr i).2, softResetU_apply]
                have hu1M1 : nosSlotEulerU P h X_M1 i =
                    (1 - h * P.a) * (u1_M i + P.d) + h * P.a * P.b * X_M1.1 i := by
                  simp only [nosSlotEulerU_def, nosRecoveryDrift_def]
                  have hu_eq : X_M1.2.1 i = u1_M i + P.d := by
                    change (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
                      (nosSlotEulerV P h X_M η_M i) (u1_M i)).2 = u1_M i + P.d
                    rw [(hXM1_sr i).2, softResetU_apply]
                  rw [hu_eq]
                  ring
                have hv_eq : X_M1.1 i = P.c + (nosBaseV P h X_M i - P.c) * ρ +
                    (h * ρ / P.ς) * η_M i := by
                  change (nosResetState vTh P.c P.d P.ν P.τRst (μ i) (rBar i) ε
                    (nosSlotEulerV P h X_M η_M i) (u1_M i)).1 = _
                  rw [(hXM1_sr i).2, softResetV_apply, nosSlotEulerV_eq_baseV_add]
                  ring
                rw [hu1M1, hv_eq]
                dsimp [T_u, b_u, s_u]; ring
              · have hs_eq : (fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h X_M1 η_M1 i)
                    (rBar i) ε) = fun _ ↦ 1 := funext fun i ↦ (hM1_sr i).1
                change nosDelayLinePush
                  (fun i ↦ spikeIndicator vTh (μ i) (nosSlotEulerV P h X_M1 η_M1 i) (rBar i) ε)
                  X_M1.2.2 = const1
                rw [hs_eq, hXM1_ξ]
                exact nosDelayLinePush_const_one
            rw [hstep_eq]
          · change I_v.indicator (fun v' ↦ E.indicator (fun _ ↦ 1) (v', T_u η_M, const1))
                (T_v η_M1) ≤ _
            rw [Set.indicator_of_notMem hTv]
            exact bot_le
        have hκ_eq : κ X_M1 E = ∫⁻ η_M1, E.indicator (fun _ ↦ 1)
            (nosSlotStep P h μ rBar ε vTh η_M1 X_M1) ∂arrLaw := by
          rw [nosSlotKernel_apply P h μ rBar ε vTh arrLaw X_M1,
            ← lintegral_indicator_one hE]
          exact lintegral_map (measurable_const.indicator hE)
            (measurable_nosSlotStep_apply P h μ rBar ε vTh X_M1)
        rw [hv_eq, hκ_eq]
        exact hstep_v.trans (lintegral_mono hpt_v)
      · change I_u.indicator (fun u' ↦ ENNReal.ofReal c_v *
            ∫⁻ v', E.indicator (fun _ ↦ 1) (v', u', const1) ∂ν_v) (T_u η_M) ≤ _
        rw [Set.indicator_of_notMem hTu]
        exact bot_le
    have hκ2_eq : (κ ^ 2) X_M E = ∫⁻ η_M, κ (nosSlotStep P h μ rBar ε vTh η_M X_M) E ∂arrLaw := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_succ_apply_eq_lintegral κ 1 X_M hE, pow_one,
        nosSlotKernel_apply P h μ rBar ε vTh arrLaw X_M]
      exact lintegral_map (κ.measurable_coe hE) (measurable_nosSlotStep_apply P h μ rBar ε vTh X_M)
    have hcu_cv : ENNReal.ofReal (c_u * c_v) = ENNReal.ofReal c_u * ENNReal.ofReal c_v :=
      ENNReal.ofReal_mul hc_u.le
    rw [hcu_cv, mul_assoc, hκ2_eq]
    exact hstep_u.trans (lintegral_mono hpt_u)
  rw [Kernel.pow_add_apply_eq_lintegral κ M 2 X₀ hE]
  have h1 : ENNReal.ofReal (c_u * c_v) * ν E * (κ ^ M) X₀ (Reach M) ≤
      ∫⁻ X_M in Reach M, (κ ^ 2) X_M E ∂((κ ^ M) X₀) := by
    rw [← setLIntegral_const (Reach M) (ENNReal.ofReal (c_u * c_v) * ν E)]
    exact setLIntegral_mono_ae' (hReach_meas M) (ae_of_all _ htwo)
  have h2 : ENNReal.ofReal (c_u * c_v) * ν E * ENNReal.ofReal p_M ≤
      ENNReal.ofReal (c_u * c_v) * ν E * (κ ^ M) X₀ (Reach M) := by
    have hp := hReachM_prob X₀ (hSub_Reach0 X₀ hX₀)
    gcongr
  have hα_eq : ENNReal.ofReal α = ENNReal.ofReal p_M * ENNReal.ofReal (c_u * c_v) := by
    dsimp [α]; exact ENNReal.ofReal_mul hpM_pos.le
  rw [hα_eq]
  calc ENNReal.ofReal p_M * ENNReal.ofReal (c_u * c_v) * ν E
      = ENNReal.ofReal (c_u * c_v) * ν E * ENNReal.ofReal p_M := by ring
    _ ≤ ENNReal.ofReal (c_u * c_v) * ν E * (κ ^ M) X₀ (Reach M) := h2
    _ ≤ ∫⁻ X_M in Reach M, (κ ^ 2) X_M E ∂((κ ^ M) X₀) := h1
    _ ≤ ∫⁻ X_M, (κ ^ 2) X_M E ∂((κ ^ M) X₀) := setLIntegral_le_lintegral _ _

/-- Genuine `(M + 2)`-step small-set Doeblin minorization for the compound-Poisson NOS slot kernel
on sublevel sets `{X | nosLyapunovWeight P cξ X ≤ R}`. -/
theorem nosSlotKernel_pow_minorized {N M : ℕ}
    {P : NOSParameters N} {h : ℝ} (μ rBar : Fin N → ℝ) (ε vTh : ℝ)
    (r : Fin N → ℝ≥0) (γ : Fin N → ℝ)
    (hAs : NOSArrivalAndDriftAssumptions P) (hh : 0 < h)
    {cξ : ℝ} (hcξ : 0 < cξ) (hr : ∀ i, 0 < (r i : ℝ)) (hγ : ∀ i, 0 < γ i)
    (hμ : ∀ i, 0 < μ i) (hrBar : ∀ i, 0 ≤ rBar i) (hε : 0 < ε)
    {R : ℝ} (hR : 0 < R) :
    ∃ α > 0, ∃ ν : Measure (NOSAugmentedState N M),
      IsProbabilityMeasure ν ∧
      IsSmallSetDoeblinMinorized
        ((nosSlotKernel (M := M) P h μ rBar ε vTh (compoundPoissonArrivals r γ)) ^ (M + 2))
        {X | nosLyapunovWeight P cξ X ≤ R} α ν := by
  have : IsProbabilityMeasure (compoundPoissonArrivals r γ) :=
    isProbabilityMeasure_compoundPoissonArrivals r hγ
  exact nosSlotKernel_pow_minorized_of_affine μ rBar ε vTh (compoundPoissonArrivals r γ)
    (hasAffineBoxMinorization_compoundPoissonArrivals r hr hγ) hAs hh hcξ hμ hrBar hε hR

end Papers.arxiv_2510_11291
