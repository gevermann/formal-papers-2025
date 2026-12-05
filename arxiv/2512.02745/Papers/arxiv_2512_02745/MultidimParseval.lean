module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2512_02745.MultidimCosDefs

import PaperLib.Analysis.Fourier.SpectralBarron.CosineBasis
import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multidimensional Lattice-Box Tiling and Blockwise Cosine Parseval Inequalities

This module formalizes the geometric lattice-cube decomposition of
$\mathbb{R}^d \setminus [-L, L]^d$ (and its rectangular extension
$\mathbb{R}^d \setminus \prod_{i=1}^d [-L_i, L_i]$) together with the multidimensional blockwise
Fourier-cosine Parseval/Bessel inequality (`\label{eq:Parseval-d}`) from Section 4 of Wang, Shen,
and Fang (`arXiv:2512.02745v1`).

## Main declarations

* `hasSum_setIntegral_rectLatticeBox`, `hasSum_setIntegral_latticeCube`: decomposition of tail set
  integrals over $\mathbb{R}^d \setminus \prod_{i=1}^d [-L_i, L_i]$ and
  $\mathbb{R}^d \setminus [-L, L]^d$ as unconditionally convergent series over nonzero integer
  lattice shifts $m \in \mathbb{Z}^d \setminus \{0\}$.
* `tsum_cos_rectBox_sq_le`, `tsum_cos_rectLatticeBox_sq_le`, `tsum_cos_latticeCube_sq_le`:
  multidimensional blockwise Parseval/Bessel bounds with explicit $2^d$ normalization factor.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 4):
  * Proposition 2 proof, lattice cube tiling and integral decomposition (lines 317–341):
    `hasSum_setIntegral_latticeCube`.
  * Proposition 2 proof, multidimensional blockwise Parseval inequality (`\label{eq:Parseval-d}`,
    lines 382–402): `tsum_cos_rectBox_sq_le`, `tsum_cos_latticeCube_sq_le`.
  * Remark 2, rectangular box tiling and blockwise Parseval (lines 497–499):
    `hasSum_setIntegral_rectLatticeBox`, `tsum_cos_rectLatticeBox_sq_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2512_02745

section BoxGeometryAndTiling

private def rectOpenBox {d : ℕ} (a L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ioo (a i) (a i + 2 * L i)}

private def rectLatticeIco {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ico ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i)}

private lemma measurableSet_rectOpenBox {d : ℕ} (a L : Fin d → ℝ) :
    MeasurableSet (rectOpenBox a L) := by
  have heq : rectOpenBox a L = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Ioo (a i) (a i + 2 * L i) := by
    ext x; simp [rectOpenBox]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma measurableSet_rectLatticeIco {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) :
    MeasurableSet (rectLatticeIco L m) := by
  have heq : rectLatticeIco L m = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Ico ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i) := by
    ext x; simp [rectLatticeIco]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma pi_box_ae_eq {d : ℕ} (s t : Fin d → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) (ht : ∀ i, MeasurableSet (t i))
    (hsub : ∀ i, s i ⊆ t i) (hvol : ∀ i, volume (s i) = volume (t i))
    (hfin : ∀ i, volume (t i) ≠ ⊤) :
    ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ s i} : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ t i} := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ s i}
  let T : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ t i}
  have hST : S ⊆ T := fun x hx i ↦ hsub i (hx i)
  have hS_pre : S = e ⁻¹' Set.univ.pi s := by ext x; simp [S, e]
  have hT_pre : T = e ⁻¹' Set.univ.pi t := by ext x; simp [T, e]
  have hS_meas : MeasurableSet S := by
    rw [hS_pre]; exact (MeasurableSet.univ_pi hs).preimage e.measurable
  have hT_meas : MeasurableSet T := by
    rw [hT_pre]; exact (MeasurableSet.univ_pi ht).preimage e.measurable
  have hvolS : volume S = ∏ i : Fin d, volume (s i) := by
    rw [hS_pre, hmp.measure_preimage (MeasurableSet.univ_pi hs).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
  have hvolT : volume T = ∏ i : Fin d, volume (t i) := by
    rw [hT_pre, hmp.measure_preimage (MeasurableSet.univ_pi ht).nullMeasurableSet,
      MeasureTheory.volume_pi_pi]
  have hvol_eq : volume S = volume T := by
    rw [hvolS, hvolT]
    exact Finset.prod_congr rfl fun i _ ↦ hvol i
  have hvolS_ne_top : volume S ≠ ⊤ := by
    rw [hvol_eq, hvolT]
    exact ENNReal.prod_ne_top fun i _ ↦ hfin i
  have hdiff : volume (T \ S) = 0 := by
    rw [measure_sdiff hST hS_meas.nullMeasurableSet hvolS_ne_top, hvol_eq, tsub_self]
  have hdiff2 : volume (S \ T) = 0 := by
    rw [sdiff_eq_empty.mpr hST, measure_empty]
  exact ae_eq_set.mpr ⟨hdiff2, hdiff⟩

private lemma rectOpenBox_ae_eq_rectBox {d : ℕ} (a L : Fin d → ℝ) :
    rectOpenBox a L =ᵐ[volume] rectBox a L := by
  rw [rectBox_def]
  exact pi_box_ae_eq (fun i ↦ Ioo (a i) (a i + 2 * L i)) (fun i ↦ Icc (a i) (a i + 2 * L i))
    (fun _ ↦ measurableSet_Ioo) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ Ioo_subset_Icc_self)
    (fun i ↦ by rw [Real.volume_Ioo, Real.volume_Icc])
    (fun i ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma rectLatticeIco_ae_eq_rectLatticeBox {d : ℕ} (L : Fin d → ℝ) (m : Fin d → ℤ) :
    rectLatticeIco L m =ᵐ[volume] rectLatticeBox L m := by
  rw [rectLatticeBox_def]
  exact pi_box_ae_eq
    (fun i ↦ Ico ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i))
    (fun i ↦ Icc ((2 * (m i : ℝ) - 1) * L i) ((2 * (m i : ℝ) + 1) * L i))
    (fun _ ↦ measurableSet_Ico) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ Ico_subset_Icc_self)
    (fun i ↦ by rw [Real.volume_Ico, Real.volume_Icc])
    (fun i ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private lemma pairwise_disjoint_rectLatticeIco {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    Pairwise (Disjoint on fun m : Fin d → ℤ ↦ rectLatticeIco L m) := by
  intro m₁ m₂ hne
  change Disjoint (rectLatticeIco L m₁) (rectLatticeIco L m₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i : Fin d, m₁ i ≠ m₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 := hx₁ i
  have h2 := hx₂ i
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (m₁ i : ℝ) + 1 ≤ (m₂ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    have hstep : (2 * (m₁ i : ℝ) + 1) * L i ≤ (2 * (m₂ i : ℝ) - 1) * L i := by
      have : 2 * (m₁ i : ℝ) + 1 ≤ 2 * (m₂ i : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_right this (hL i).le
    linarith [h1.2, h2.1]
  · have hle : (m₂ i : ℝ) + 1 ≤ (m₁ i : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    have hstep : (2 * (m₂ i : ℝ) + 1) * L i ≤ (2 * (m₁ i : ℝ) - 1) * L i := by
      have : 2 * (m₂ i : ℝ) + 1 ≤ 2 * (m₁ i : ℝ) - 1 := by linarith
      exact mul_le_mul_of_nonneg_right this (hL i).le
    linarith [h2.2, h1.1]

private lemma iUnion_rectLatticeIco_eq_compl {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    (⋃ m : {m : Fin d → ℤ // m ≠ 0}, rectLatticeIco L m.1) = (rectLatticeIco L 0)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, hxm⟩ hx0
    exact Set.disjoint_left.mp (pairwise_disjoint_rectLatticeIco hL hm) hxm hx0
  · intro hx0
    let m : Fin d → ℤ := fun i ↦ ⌊(x i / L i + 1) / 2⌋
    have hxm : x ∈ rectLatticeIco L m := by
      intro i
      have hLi : 0 < L i := hL i
      have hfl : (m i : ℝ) ≤ (x i / L i + 1) / 2 := Int.floor_le _
      have hlt : (x i / L i + 1) / 2 < (m i : ℝ) + 1 := Int.lt_floor_add_one _
      have hlo : 2 * (m i : ℝ) - 1 ≤ x i / L i := by linarith
      have hhi : x i / L i < 2 * (m i : ℝ) + 1 := by linarith
      exact ⟨(le_div_iff₀ hLi).mp hlo, (div_lt_iff₀ hLi).mp hhi⟩
    have hm0 : m ≠ 0 := by
      intro hm
      rw [hm] at hxm
      exact hx0 hxm
    exact ⟨⟨m, hm0⟩, hxm⟩

/-- Unconditional series decomposition of any integrable tail integral over
$\mathbb{R}^d \setminus \prod_{i=1}^d [-L_i, L_i]$ across translated boxes `rectLatticeBox L m`
($m \in \mathbb{Z}^d \setminus \{0\}$). -/
theorem hasSum_setIntegral_rectLatticeBox {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g (rectSymmBox L)ᶜ volume) :
    HasSum
      (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ ∫ x in rectLatticeBox L m.1, g x)
      (∫ x in (rectSymmBox L)ᶜ, g x) := by
  have hcompl_ae : (rectLatticeIco L 0)ᶜ =ᵐ[volume] (rectSymmBox L)ᶜ := by
    have h0 : rectLatticeIco L 0 =ᵐ[volume] rectSymmBox L := by
      simpa [rectLatticeBox_zero] using rectLatticeIco_ae_eq_rectLatticeBox L 0
    exact h0.compl
  have hg_ico : IntegrableOn g (⋃ m : {m : Fin d → ℤ // m ≠ 0}, rectLatticeIco L m.1) volume := by
    rw [iUnion_rectLatticeIco_eq_compl hL]
    exact hg.congr_set_ae hcompl_ae
  have hdisj : Pairwise (Disjoint on fun m : {m : Fin d → ℤ // m ≠ 0} ↦ rectLatticeIco L m.1) :=
    fun m₁ m₂ hne ↦ pairwise_disjoint_rectLatticeIco hL fun heq ↦ hne (Subtype.ext heq)
  have hsum := hasSum_integral_iUnion
    (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ measurableSet_rectLatticeIco L m.1) hdisj hg_ico
  have hrhs : (∫ x in ⋃ m : {m : Fin d → ℤ // m ≠ 0}, rectLatticeIco L m.1, g x) =
      ∫ x in (rectSymmBox L)ᶜ, g x := by
    rw [iUnion_rectLatticeIco_eq_compl hL]
    exact setIntegral_congr_set hcompl_ae
  rw [hrhs] at hsum
  exact hsum.congr_fun fun m ↦
    (setIntegral_congr_set (rectLatticeIco_ae_eq_rectLatticeBox L m.1)).symm

/-- Unconditional series decomposition of any integrable tail integral over
$\mathbb{R}^d \setminus [-L, L]^d$ across lattice cubes $Q_m$
($m \in \mathbb{Z}^d \setminus \{0\}$). -/
theorem hasSum_setIntegral_latticeCube {d : ℕ} {L : ℝ} (hL : 0 < L)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g (symmCube d L)ᶜ volume) :
    HasSum
      (fun m : {m : Fin d → ℤ // m ≠ 0} ↦ ∫ x in latticeCube d L m.1, g x)
      (∫ x in (symmCube d L)ᶜ, g x) := by
  have h := hasSum_setIntegral_rectLatticeBox (L := fun _ : Fin d ↦ L) (fun _ ↦ hL)
    (by simpa [rectSymmBox_const] using hg)
  simpa only [rectLatticeBox_const, rectSymmBox_const] using h

end BoxGeometryAndTiling

section MultidimParseval

private def fromUnitBox {d : ℕ} (a L : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x i - a i) / (2 * L i)

private def toUnitBox {d : ℕ} (a L : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ a i + 2 * L i * u i

private lemma toUnitBox_fromUnitBox {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (x : EuclideanSpace ℝ (Fin d)) :
    toUnitBox a L (fromUnitBox a L x) = x := by
  ext i
  simp only [toUnitBox, fromUnitBox, WithLp.ofLp_toLp]
  have hLi : L i ≠ 0 := (hL i).ne'
  field_simp [hLi]
  ring

private lemma fromUnitBox_toUnitBox {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (u : EuclideanSpace ℝ (Fin d)) :
    fromUnitBox a L (toUnitBox a L u) = u := by
  ext i
  simp only [toUnitBox, fromUnitBox, WithLp.ofLp_toLp]
  have hLi : L i ≠ 0 := (hL i).ne'
  field_simp [hLi]
  ring

private lemma measurable_fromUnitBox {d : ℕ} (a L : Fin d → ℝ) :
    Measurable (fromUnitBox a L) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦
      ((PiLp.continuous_apply 2 _ i).measurable.sub measurable_const).div_const _)

private lemma measurable_toUnitBox {d : ℕ} (a L : Fin d → ℝ) :
    Measurable (toUnitBox a L) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦
      measurable_const.add (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable))

private def unitBoxMesEquiv {d : ℕ} (a L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) where
  toFun := fromUnitBox a L
  invFun := toUnitBox a L
  left_inv := toUnitBox_fromUnitBox hL
  right_inv := fromUnitBox_toUnitBox hL
  measurable_toFun := measurable_fromUnitBox a L
  measurable_invFun := measurable_toUnitBox a L

private lemma measurePreserving_affine1D (a L : ℝ) (hL : 0 < L) :
    MeasurePreserving (fun x : ℝ ↦ (x - a) / (2 * L))
      (ENNReal.ofReal (2 * L)⁻¹ • volume.restrict (Ioo a (a + 2 * L)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h2L : 0 < 2 * L := by positivity
  have hmp_sub : MeasurePreserving (fun x : ℝ ↦ x - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-a)
  have hmap_mul : Measure.map (fun y : ℝ ↦ (2 * L)⁻¹ * y) (volume : Measure ℝ) =
      ENNReal.ofReal (2 * L) • (volume : Measure ℝ) := by
    simpa [abs_of_pos h2L, inv_inv] using Real.map_volume_mul_left (inv_ne_zero h2L.ne')
  have hfun : (fun x : ℝ ↦ (x - a) / (2 * L)) =
      (fun y : ℝ ↦ (2 * L)⁻¹ * y) ∘ fun x : ℝ ↦ x - a := by
    ext x; dsimp only [Function.comp_def]; ring
  have hmap_all : Measure.map (fun x : ℝ ↦ (x - a) / (2 * L)) (volume : Measure ℝ) =
      ENNReal.ofReal (2 * L) • (volume : Measure ℝ) := by
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hmp_sub.map_eq, hmap_mul]
  have hpre : (fun x : ℝ ↦ (x - a) / (2 * L)) ⁻¹' Ioo (0 : ℝ) 1 = Ioo a (a + 2 * L) := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      rw [lt_div_iff₀ h2L, zero_mul, sub_pos] at h1
      rw [div_lt_one h2L, sub_lt_iff_lt_add'] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨div_pos (sub_pos.mpr h1) h2L, (div_lt_one h2L).mpr (by linarith)⟩
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_smul, ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ioo,
    hmap_all, Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr h2L.le),
    inv_mul_cancel₀ h2L.ne', ENNReal.ofReal_one, one_smul]
  exact (by fun_prop : Measurable fun x : ℝ ↦ (x - a) / (2 * L)).aemeasurable

private lemma measure_pi_smul_eq {d : ℕ} (c : Fin d → ℝ≥0∞) (μ : Fin d → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (hc : ∀ i, c i ≠ ⊤) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i : Fin d, c i) • Measure.pi μ := by
  have : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hc i).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq (μ := fun i ↦ c i • μ i) fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul]

private lemma measurePreserving_fromUnitBox {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    MeasurePreserving (fromUnitBox a L)
      (ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) • volume.restrict (rectOpenBox a L))
      (volume.restrict (SpectralBarron.unitOpenCube d)) := by
  let μs : Fin d → Measure ℝ := fun i ↦ volume.restrict (Ioo (a i) (a i + 2 * L i))
  let cs : Fin d → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (2 * L i)⁻¹
  have : ∀ i : Fin d, IsFiniteMeasure (μs i) := fun i ↦
    ⟨by
      simp only [μs, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
  have : ∀ i : Fin d, IsFiniteMeasure (cs i • μs i) := fun i ↦
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have h1d : ∀ i : Fin d,
      MeasurePreserving (fun x : ℝ ↦ (x - a i) / (2 * L i))
        (cs i • μs i) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    fun i ↦ measurePreserving_affine1D (a i) (L i) (hL i)
  have : ∀ i : Fin d,
      SigmaFinite (Measure.map (fun x : ℝ ↦ (x - a i) / (2 * L i)) (cs i • μs i)) := by
    intro i
    rw [(h1d i).map_eq]
    infer_instance
  have hpi_map :
      Measure.map (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i - a i) / (2 * L i))
        (Measure.pi fun i ↦ cs i • μs i) =
      Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1) :=
    (Measure.pi_map_pi fun i ↦ (h1d i).measurable.aemeasurable).trans
      (congrArg Measure.pi (funext fun i ↦ (h1d i).map_eq))
  have hpi_src :
      (Measure.pi fun i ↦ cs i • μs i) =
      ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) •
        (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun i ↦ Ioo (a i) (a i + 2 * L i)) := by
    rw [measure_pi_smul_eq cs μs (fun _ ↦ ENNReal.ofReal_ne_top),
      ← Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
        (fun i ↦ Ioo (a i) (a i + 2 * L i))]
    congr 1
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hL i])).symm
  have hpi_dst :
      (Measure.pi fun _ : Fin d ↦ volume.restrict (Ioo (0 : ℝ) 1)) =
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) :=
    (Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ : Fin d ↦ Ioo (0 : ℝ) 1)).symm
  have hmp_pi :
      MeasurePreserving (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i - a i) / (2 * L i))
        (ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) •
          (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
            (Set.univ.pi fun i ↦ Ioo (a i) (a i + 2 * L i)))
        ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1)) := by
    refine ⟨Measurable.of_eval fun i ↦
      (((measurable_pi_apply i).sub measurable_const).div_const _), ?_⟩
    rw [← hpi_src, ← hpi_dst, hpi_map]
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp_e_symm : MeasurePreserving e.symm volume (Measure.pi fun _ : Fin d ↦ volume) := by
    simpa [MeasureTheory.volume_pi] using
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmp_e : MeasurePreserving e (Measure.pi fun _ : Fin d ↦ volume) volume :=
    hmp_e_symm.symm e.symm
  have hpre_src : e.symm ⁻¹' (Set.univ.pi fun i ↦ Ioo (a i) (a i + 2 * L i)) = rectOpenBox a L := by
    ext x; simp [rectOpenBox, e]
  have hpre_dst : e ⁻¹' SpectralBarron.unitOpenCube d =
      Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1 := by
    ext x; simp [SpectralBarron.mem_unitOpenCube_iff, e]
  have hmp1 :
      MeasurePreserving e.symm
        (ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) • volume.restrict (rectOpenBox a L))
        (ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) •
          (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
            (Set.univ.pi fun i ↦ Ioo (a i) (a i + 2 * L i))) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [Measure.map_smul, ← hpre_src,
      ← Measure.restrict_map e.symm.measurable (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
      hmp_e_symm.map_eq]
    exact e.symm.measurable.aemeasurable
  have hmp2 :
      MeasurePreserving e
        ((Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1))
        (volume.restrict (SpectralBarron.unitOpenCube d)) := by
    refine ⟨e.measurable, ?_⟩
    rw [← hpre_dst,
      ← Measure.restrict_map e.measurable (SpectralBarron.isOpen_unitOpenCube d).measurableSet,
      hmp_e.map_eq]
  have hcomp : fromUnitBox a L = e ∘ (fun (x : Fin d → ℝ) (i : Fin d) ↦
      (x i - a i) / (2 * L i)) ∘ e.symm := rfl
  rw [hcomp]
  exact hmp2.comp (hmp_pi.comp hmp1)

private lemma measurePreserving_toUnitBox {d : ℕ} {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    MeasurePreserving (toUnitBox a L)
      (volume.restrict (SpectralBarron.unitOpenCube d))
      (ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) • volume.restrict (rectOpenBox a L)) :=
  (measurePreserving_fromUnitBox hL).symm (unitBoxMesEquiv a L hL)

private lemma memLp_rescaleToUnitBox {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (hf : MemLp f 2 (volume.restrict (rectBox a L))) :
    MemLp (fun u ↦ f (toUnitBox a L u)) 2 (volume.restrict (SpectralBarron.unitOpenCube d)) := by
  have hsub : rectOpenBox a L ⊆ rectBox a L :=
    fun _ hx ↦ mem_rectBox_iff.mpr fun i ↦ Ioo_subset_Icc_self (hx i)
  have hf_open : MemLp f 2 (volume.restrict (rectOpenBox a L)) :=
    hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf_smul :
      MemLp f 2 (ENNReal.ofReal (∏ i : Fin d, (2 * L i)⁻¹) • volume.restrict (rectOpenBox a L)) :=
    hf_open.smul_measure ENNReal.ofReal_ne_top
  exact hf_smul.comp_measurePreserving (measurePreserving_toUnitBox hL)

private lemma setIntegral_rescaleToUnitBox_eq {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    ∫ u in SpectralBarron.unitOpenCube d, g (toUnitBox a L u) =
      (∏ i : Fin d, (2 * L i)⁻¹) * ∫ x in rectBox a L, g x := by
  have hmp := measurePreserving_toUnitBox (a := a) hL
  have hemb : MeasurableEmbedding (toUnitBox a L) :=
    (unitBoxMesEquiv a L hL).symm.measurableEmbedding
  have hnonneg : 0 ≤ ∏ i : Fin d, (2 * L i)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (by linarith [hL i])
  rw [← hemb.integral_map, hmp.map_eq, integral_smul_measure,
    ENNReal.toReal_ofReal hnonneg, smul_eq_mul,
    setIntegral_congr_set (rectOpenBox_ae_eq_rectBox a L)]

private lemma cosineBasis_inner_rectBox_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (hf : MemLp f 2 (volume.restrict (rectBox a L))) (k : Fin d → ℕ) :
    inner ℝ (SpectralBarron.cosineHilbertBasis d k)
        ((memLp_rescaleToUnitBox hL hf).toLp (fun u ↦ f (toUnitBox a L u))) =
      SpectralBarron.cosineModeNormFactor k * (∏ i : Fin d, (2 * L i)⁻¹) *
        ∫ x in rectBox a L,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i)) := by
  rw [L2.inner_def]
  have h1 := SpectralBarron.coeFn_cosineHilbertBasis (d := d) k
  have h2 := (memLp_rescaleToUnitBox hL hf).coeFn_toLp
  have hae :
      (fun u ↦ inner ℝ (SpectralBarron.cosineHilbertBasis d k u)
        ((memLp_rescaleToUnitBox hL hf).toLp (fun u ↦ f (toUnitBox a L u)) u)) =ᵐ[
      volume.restrict (SpectralBarron.unitOpenCube d)]
      fun u ↦ SpectralBarron.cosineModeNormFactor k *
        (f (toUnitBox a L u) *
          ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (toUnitBox a L u i - a i) / (2 * L i))) := by
    filter_upwards [h1, h2] with u hu1 hu2
    rw [hu1, hu2, RCLike.inner_apply, conj_trivial, SpectralBarron.normCosineMode_apply,
      SpectralBarron.cosineMode_apply]
    have hprod :
        (∏ i : Fin d, Real.cos (Real.pi * (k i : ℝ) * u i)) =
          ∏ i : Fin d,
            Real.cos ((k i : ℝ) * Real.pi * (toUnitBox a L u i - a i) / (2 * L i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hLi : L i ≠ 0 := (hL i).ne'
      have harg : Real.pi * (k i : ℝ) * u i =
          (k i : ℝ) * Real.pi * (toUnitBox a L u i - a i) / (2 * L i) := by
        simp only [toUnitBox, WithLp.ofLp_toLp]
        field_simp [hLi]
        ring
      rw [harg]
    rw [hprod]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_rescaleToUnitBox_eq
      (fun x ↦ f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) hL,
    mul_assoc]

/-- Multidimensional blockwise Parseval/Bessel inequality on an arbitrary axis-aligned box
$\prod_{i=1}^d [a_i, a_i + 2 L_i]$. -/
theorem tsum_cos_rectBox_sq_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {a L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (hf : MemLp f 2 (volume.restrict (rectBox a L))) :
    Summable (fun k : Fin d → ℕ ↦ (∏ i : Fin d, L i)⁻¹ *
        (∫ x in rectBox a L,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) ^ 2) ∧
      (∑' k : Fin d → ℕ, (∏ i : Fin d, L i)⁻¹ *
          (∫ x in rectBox a L,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) ^ 2) ≤
        (2 : ℝ) ^ d * ∫ x in rectBox a L, f x ^ 2 := by
  let gLp := (memLp_rescaleToUnitBox hL hf).toLp (fun u ↦ f (toUnitBox a L u))
  let b := SpectralBarron.cosineHilbertBasis d
  let P : ℝ := ∏ i : Fin d, L i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hL i
  have hprod_inv : (∏ i : Fin d, (2 * L i)⁻¹) = ((2 : ℝ) ^ d * P)⁻¹ := by
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hparseval := b.hasSum_inner_mul_inner gLp gLp
  have hparseval_sq : HasSum (fun k : Fin d → ℕ ↦ ‖inner ℝ (b k) gLp‖ ^ 2) (‖gLp‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    refine hparseval.congr_fun fun k ↦ ?_
    rw [real_inner_comm gLp (b k), ← sq, Real.norm_eq_abs, sq_abs]
  have hnorm_gLp : ‖gLp‖ ^ 2 = ((2 : ℝ) ^ d * P)⁻¹ * ∫ x in rectBox a L, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun u ↦ inner ℝ (gLp u) (gLp u)) =ᵐ[
        volume.restrict (SpectralBarron.unitOpenCube d)]
        fun u ↦ (f (toUnitBox a L u)) ^ 2 := by
      filter_upwards [(memLp_rescaleToUnitBox hL hf).coeFn_toLp] with u hu
      rw [hu, RCLike.inner_apply, conj_trivial, sq]
    rw [integral_congr_ae hae, setIntegral_rescaleToUnitBox_eq (fun x ↦ f x ^ 2) hL, hprod_inv]
  have hterm_le : ∀ k : Fin d → ℕ,
      P⁻¹ * (∫ x in rectBox a L,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) ^ 2 ≤
        (((2 : ℝ) ^ d) ^ 2 * P) * ‖inner ℝ (b k) gLp‖ ^ 2 := by
    intro k
    rw [cosineBasis_inner_rectBox_eq hL hf k, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      hprod_inv]
    have hc_sq : 1 ≤ SpectralBarron.cosineModeNormFactor k ^ 2 := by
      rw [SpectralBarron.cosineModeNormFactor_sq]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
    let I : ℝ := ∫ x in rectBox a L,
      f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))
    change P⁻¹ * I ^ 2 ≤
      (((2 : ℝ) ^ d) ^ 2 * P) *
        (SpectralBarron.cosineModeNormFactor k ^ 2 * ((2 : ℝ) ^ d * P)⁻¹ ^ 2 * I ^ 2)
    calc
      P⁻¹ * I ^ 2
        = (((2 : ℝ) ^ d) ^ 2 * P) * (1 * ((2 : ℝ) ^ d * P)⁻¹ ^ 2 * I ^ 2) := by
          field_simp [hP.ne', h2d]
      _ ≤ (((2 : ℝ) ^ d) ^ 2 * P) *
            (SpectralBarron.cosineModeNormFactor k ^ 2 * ((2 : ℝ) ^ d * P)⁻¹ ^ 2 * I ^ 2) := by
          gcongr
  have hsum_lhs : Summable (fun k : Fin d → ℕ ↦ P⁻¹ *
      (∫ x in rectBox a L,
        f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (inv_nonneg.mpr hP.le) (sq_nonneg _))
      hterm_le (hparseval_sq.summable.mul_left (((2 : ℝ) ^ d) ^ 2 * P))
  refine ⟨hsum_lhs, ?_⟩
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  calc
    ∑' k : Fin d → ℕ, P⁻¹ *
        (∫ x in rectBox a L,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) ^ 2
      ≤ ∑' k : Fin d → ℕ, (((2 : ℝ) ^ d) ^ 2 * P) * ‖inner ℝ (b k) gLp‖ ^ 2 :=
        Summable.tsum_le_tsum hterm_le hsum_lhs
          (hparseval_sq.summable.mul_left (((2 : ℝ) ^ d) ^ 2 * P))
    _ = (((2 : ℝ) ^ d) ^ 2 * P) * ∑' k : Fin d → ℕ, ‖inner ℝ (b k) gLp‖ ^ 2 := tsum_mul_left
    _ = (((2 : ℝ) ^ d) ^ 2 * P) * (((2 : ℝ) ^ d * P)⁻¹ * ∫ x in rectBox a L, f x ^ 2) := by
        rw [hparseval_sq.tsum_eq, hnorm_gLp]
    _ = (2 : ℝ) ^ d * ∫ x in rectBox a L, f x ^ 2 := by
        field_simp [hP.ne', h2d]

private lemma neg_one_zpow_sq (z : ℤ) : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-- Shifted multidimensional blockwise Parseval/Bessel inequality on a lattice-shifted box
$\prod_{i=1}^d [(2m_i - 1)L_i, (2m_i + 1)L_i]$ with the COS phase $(x_i + L_i)/(2 L_i)$. -/
theorem tsum_cos_rectLatticeBox_sq_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (m : Fin d → ℤ)
    (hf : MemLp f 2 (volume.restrict (rectLatticeBox L m))) :
    Summable (fun k : Fin d → ℕ ↦ (∏ i : Fin d, L i)⁻¹ *
        (∫ x in rectLatticeBox L m,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2) ∧
      (∑' k : Fin d → ℕ, (∏ i : Fin d, L i)⁻¹ *
          (∫ x in rectLatticeBox L m,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2) ≤
        (2 : ℝ) ^ d * ∫ x in rectLatticeBox L m, f x ^ 2 := by
  let a : Fin d → ℝ := fun i ↦ (2 * (m i : ℝ) - 1) * L i
  have hbox : rectLatticeBox L m = rectBox a L := rectLatticeBox_eq_rectBox L m
  rw [hbox] at hf ⊢
  obtain ⟨hsumm, hle⟩ := tsum_cos_rectBox_sq_le hL hf
  have hcos_sq : ∀ k : Fin d → ℕ,
      (∫ x in rectBox a L,
        f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) ^ 2 =
      (∫ x in rectBox a L,
        f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i))) ^ 2 := by
    intro k
    let sgn : ℝ := ∏ i : Fin d, (-1 : ℝ) ^ ((k i : ℤ) * m i)
    have hcos_pt : ∀ x : EuclideanSpace ℝ (Fin d),
        (∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i))) =
          sgn * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i)) := by
      intro x
      dsimp only [sgn]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have harg : (k i : ℝ) * Real.pi * (x i + L i) / (2 * L i) =
          (k i : ℝ) * Real.pi * (x i - a i) / (2 * L i) +
            (((k i : ℤ) * m i : ℤ) : ℝ) * Real.pi := by
        dsimp only [a]
        push_cast
        have hLi : L i ≠ 0 := (hL i).ne'
        field_simp [hLi]
        ring
      rw [harg, Real.cos_add_int_mul_pi]
    have hint_eq :
        ∫ x in rectBox a L,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L i) / (2 * L i)) =
        sgn * ∫ x in rectBox a L,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i - a i) / (2 * L i)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_rectBox a L) fun x _ ↦ ?_
      rw [hcos_pt]; ring
    have hsgn_sq : sgn ^ 2 = 1 := by
      dsimp only [sgn]
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ ↦ neg_one_zpow_sq _
    rw [hint_eq, mul_pow, hsgn_sq, one_mul]
  simp_rw [hcos_sq]
  exact ⟨hsumm, hle⟩

/-- Shifted multidimensional blockwise Parseval/Bessel inequality on a lattice cube $Q_m$ of side
length $2L$ (`\label{eq:Parseval-d}`). -/
theorem tsum_cos_latticeCube_sq_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ)
    (hf : MemLp f 2 (volume.restrict (latticeCube d L m))) :
    Summable (fun k : Fin d → ℕ ↦ (1 / L ^ d) *
        (∫ x in latticeCube d L m,
          f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2) ∧
      (∑' k : Fin d → ℕ, (1 / L ^ d) *
          (∫ x in latticeCube d L m,
            f x * ∏ i : Fin d, Real.cos ((k i : ℝ) * Real.pi * (x i + L) / (2 * L))) ^ 2) ≤
        (2 : ℝ) ^ d * ∫ x in latticeCube d L m, f x ^ 2 := by
  have h := tsum_cos_rectLatticeBox_sq_le (L := fun _ : Fin d ↦ L) (fun _ ↦ hL) m
    (by simpa [rectLatticeBox_const] using hf)
  simpa [rectLatticeBox_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div]
    using h

end MultidimParseval

end Papers.arxiv_2512_02745
