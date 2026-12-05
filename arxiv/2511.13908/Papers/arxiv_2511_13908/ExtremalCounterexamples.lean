module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita D. Ramabulana, "Delsarte-type extremal
   problems and convolution roots on homogeneous spaces", arXiv:2511.13908 (v1),
   https://arxiv.org/abs/2511.13908, DOI: https://doi.org/10.1007/s00041-026-10251-5. Original
   paper copyright (c) 2025 Mita D. Ramabulana, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2511_13908.AmenableNegativeIntegral

import PaperLib.RepresentationTheory.PositiveDefinite.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Necessity of `IsClosed V` in Theorem 11 (`main.tex:551`)

This module formalizes an explicit counterexample on the compact abelian group
`G = (Fin 5 → ℤˣ) × Circle` with `K = ⊥` and Haar probability measure `μ = haarProb G` showing
that `IsClosed V` (which is used in `main.tex:569` in the proof of Theorem 11) cannot be omitted
from the statement of Theorem 11 (`main.tex:551`): for the closed symmetric identity neighborhood
`nonClosedCounterU = {p | hammingWt5 p.1 ≤ 2 ∧ 0 ≤ (p.2 : ℂ).re}` and the open symmetric
non-closed subset `nonClosedCounterV = {p | 0 < (p.2 : ℂ).re}`, we prove
`C_GK μ ⊥ nonClosedCounterU nonClosedCounterV = 1 / 16` and that no `φ ∈ F_GK ⊥ nonClosedCounterU
nonClosedCounterV` attains `C_GK μ ⊥ nonClosedCounterU nonClosedCounterV`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ComplexOrder ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2511_13908

/-- Borel measurable space on `Fin 5 → ℤˣ` for compact-group Haar probability witnesses. -/
local instance instMeasurableSpaceFin5UnitsInt : MeasurableSpace (Fin 5 → ℤˣ) :=
  borel (Fin 5 → ℤˣ)

/-- `BorelSpace` instance on `Fin 5 → ℤˣ`. -/
local instance instBorelSpaceFin5UnitsInt : BorelSpace (Fin 5 → ℤˣ) := ⟨rfl⟩

/-- Hamming weight `|{i : Fin 5 | x i ≠ 1}|` on the 32-element group `Fin 5 → ℤˣ`. -/
def hammingWt5 (x : Fin 5 → ℤˣ) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 1).card

@[simp]
theorem hammingWt5_one : hammingWt5 (1 : Fin 5 → ℤˣ) = 0 := by
  simp [hammingWt5]

theorem hammingWt5_inv (x : Fin 5 → ℤˣ) : hammingWt5 x⁻¹ = hammingWt5 x := by
  simp [hammingWt5]

theorem hammingWt5_le_five (x : Fin 5 → ℤˣ) : hammingWt5 x ≤ 5 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)

/-- Closed symmetric identity neighborhood `U = {p | hammingWt5 p.1 ≤ 2 ∧ 0 ≤ (p.2 : ℂ).re}` on
`(Fin 5 → ℤˣ) × Circle`. -/
def nonClosedCounterU : Set ((Fin 5 → ℤˣ) × Circle) :=
  {p | hammingWt5 p.1 ≤ 2 ∧ 0 ≤ (p.2 : ℂ).re}

/-- Open symmetric non-closed subset `V = {p | 0 < (p.2 : ℂ).re}` on `(Fin 5 → ℤˣ) × Circle`. -/
def nonClosedCounterV : Set ((Fin 5 → ℤˣ) × Circle) :=
  {p | 0 < (p.2 : ℂ).re}

private def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma coe_circleI : (circleI : ℂ) = Complex.I := rfl

private lemma coe_circleI_pow_two : ((circleI ^ 2 : Circle) : ℂ) = -1 := by
  rw [Circle.coe_pow, coe_circleI, Complex.I_sq]

private lemma coe_circleI_pow_three : ((circleI ^ 3 : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_pow, coe_circleI]
  calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private lemma circleI_pow_four : circleI ^ 4 = 1 := by
  apply Circle.ext
  rw [Circle.coe_pow, Circle.coe_one, coe_circleI]
  calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private def cayleyCircle (t : ℝ) : Circle :=
  ⟨⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    have hpos : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp; ring⟩

private lemma continuous_cayleyCircle : Continuous cayleyCircle :=
  Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_const.sub (continuous_id.pow 2)).div
        (continuous_const.add (continuous_id.pow 2)) fun t : ℝ ↦ by dsimp; positivity).prodMk
      (((continuous_const.mul continuous_id)).div
        (continuous_const.add (continuous_id.pow 2)) fun t : ℝ ↦ by dsimp; positivity))) _

private lemma tendsto_cayleyCircle_inv :
    Tendsto (fun n : ℕ ↦ cayleyCircle ((n + 2 : ℝ)⁻¹)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0 : cayleyCircle 0 = 1 := by apply Circle.ext; apply Complex.ext <;> simp [cayleyCircle]
  exact h0 ▸ (continuous_cayleyCircle.tendsto 0).comp ht

private lemma haar_image_mul_left {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsMulLeftInvariant]
    (g : H) {s : Set H} (hs : MeasurableSet s) :
    μ ((g * ·) '' s) = μ s := by
  have heq : (g * ·) '' s = (g⁻¹ * ·) ⁻¹' s := by
    ext x; simp
  rw [heq, ← Measure.map_apply (measurable_const_mul g⁻¹) hs, map_mul_left_eq_self]

private lemma circle_singleton_measure_zero (z₀ : Circle) :
    haarProb Circle ({z₀} : Set Circle) = 0 := by
  have hreal0 : (haarProb Circle ({z₀} : Set Circle)).toReal = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ENNReal.toReal_nonneg
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : (N : ℝ) = 0 := by simp [Nat.eq_zero_of_not_pos h0]
      linarith [one_div_pos.mpr hε]
    let pts : Fin N → Circle := fun k ↦ cayleyCircle ((k.1 + 1 : ℝ)⁻¹) * z₀
    have hinj : Function.Injective pts := by
      intro a b hab
      have hc : cayleyCircle ((a.1 + 1 : ℝ)⁻¹) = cayleyCircle ((b.1 + 1 : ℝ)⁻¹) :=
        mul_right_cancel hab
      have hre : (1 - ((a.1 + 1 : ℝ)⁻¹) ^ 2) / (1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2) =
          (1 - ((b.1 + 1 : ℝ)⁻¹) ^ 2) / (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2) :=
        congrArg Complex.re (congrArg Subtype.val hc)
      have him : (2 * (a.1 + 1 : ℝ)⁻¹) / (1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2) =
          (2 * (b.1 + 1 : ℝ)⁻¹) / (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2) :=
        congrArg Complex.im (congrArg Subtype.val hc)
      have hden_eq : 1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2 = 1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2 := by
        have hpa : 1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
        have hpb : 1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
        have hsum_a : (1 - ((a.1 + 1 : ℝ)⁻¹) ^ 2) / (1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2) + 1 =
            2 / (1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2) := by field_simp; ring
        have hsum_b : (1 - ((b.1 + 1 : ℝ)⁻¹) ^ 2) / (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2) + 1 =
            2 / (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2) := by field_simp; ring
        have h2eq : 2 / (1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2) = 2 / (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2) := by
          linarith
        have hmul_den := congrArg (fun x ↦ x * (1 + ((a.1 + 1 : ℝ)⁻¹) ^ 2) *
          (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2)) h2eq
        rw [div_mul_cancel₀ _ hpa, mul_right_comm, div_mul_cancel₀ _ hpb] at hmul_den
        linarith
      rw [hden_eq] at him
      have hpb : 1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
      have hinv_eq : (a.1 + 1 : ℝ)⁻¹ = (b.1 + 1 : ℝ)⁻¹ := by
        have hmul := congrArg (fun x ↦ x * (1 + ((b.1 + 1 : ℝ)⁻¹) ^ 2)) him
        rw [div_mul_cancel₀ _ hpb, div_mul_cancel₀ _ hpb] at hmul
        linarith
      have hab_real : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := inv_injective hinv_eq
      exact Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = b.1))
    have hmeas_eq : ∀ k : Fin N, haarProb Circle ({pts k} : Set Circle) =
        haarProb Circle ({z₀} : Set Circle) := fun k ↦ by
      have himg : ({pts k} : Set Circle) = (cayleyCircle ((k.1 + 1 : ℝ)⁻¹) * ·) '' {z₀} := by
        simp [pts]
      rw [himg, haar_image_mul_left (haarProb Circle) _ (measurableSet_singleton _)]
    have hdisj : Pairwise fun j k : Fin N ↦
        Disjoint ({pts j} : Set Circle) ({pts k} : Set Circle) :=
      fun j k hjk ↦ Set.disjoint_singleton.mpr fun heq ↦ hjk (hinj heq)
    have hunion_le : (∑ k : Fin N, haarProb Circle ({pts k} : Set Circle)) ≤ 1 := by
      rw [← measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk)
        (fun _ _ ↦ measurableSet_singleton _)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simp_rw [hmeas_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hunion_le
    have hreal_le : (N : ℝ) * (haarProb Circle ({z₀} : Set Circle)).toReal ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hunion_le
      simpa [ENNReal.toReal_nsmul] using h1
    have hle_inv : (haarProb Circle ({z₀} : Set Circle)).toReal ≤ (N : ℝ)⁻¹ := by
      have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      calc (haarProb Circle ({z₀} : Set Circle)).toReal
          = ((N : ℝ) * (haarProb Circle ({z₀} : Set Circle)).toReal) / N := by field_simp
        _ ≤ 1 / N := div_le_div_of_nonneg_right hreal_le (Nat.cast_nonneg N)
        _ = (N : ℝ)⁻¹ := one_div (N : ℝ)
    have hinv_lt : (N : ℝ)⁻¹ < ε := by
      rw [inv_lt_comm₀ (Nat.cast_pos.mpr hN_pos) hε]
      simpa only [one_div] using hN
    exact hle_inv.trans hinv_lt.le
  rw [← ENNReal.ofReal_toReal (measure_ne_top (haarProb Circle) {z₀}), hreal0, ENNReal.ofReal_zero]

private def openOctantArc : Set Circle :=
  {w : Circle | |(w : ℂ).im| < (w : ℂ).re}

private lemma haarProb_openOctantArc :
    haarProb Circle openOctantArc = 1 / 4 := by
  let S : Fin 4 → Set Circle := fun k ↦ (circleI ^ k.1 * ·) '' openOctantArc
  have hopen : IsOpen openOctantArc :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val))
      (Complex.continuous_re.comp continuous_subtype_val)
  have hS_meas : ∀ k : Fin 4, MeasurableSet (S k) := fun k ↦
    ((Homeomorph.mulLeft (circleI ^ k.1)).isOpenMap _ hopen).measurableSet
  have hS_eq : ∀ k : Fin 4, haarProb Circle (S k) = haarProb Circle openOctantArc := fun k ↦
    haar_image_mul_left (haarProb Circle) (circleI ^ k.1) hopen.measurableSet
  have hmem_S (k : Fin 4) (w : Circle) :
      w ∈ S k ↔ (circleI ^ (4 - k.1) * w) ∈ openOctantArc := by
    simp only [S, mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hpow : circleI ^ (4 - k.1) * (circleI ^ k.1 * u) = u := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel k.2.le, circleI_pow_four, one_mul]
      rwa [hpow]
    · intro hw
      refine ⟨circleI ^ (4 - k.1) * w, hw, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le k.2.le, circleI_pow_four, one_mul]
  have hp0 (w : Circle) : (circleI ^ 4 * w : Circle) = w := by rw [circleI_pow_four, one_mul]
  have hp1_re (w : Circle) : ((circleI ^ 3 * w : Circle) : ℂ).re = (w : ℂ).im := by
    rw [Circle.coe_mul, coe_circleI_pow_three]; simp
  have hp1_im (w : Circle) : ((circleI ^ 3 * w : Circle) : ℂ).im = -(w : ℂ).re := by
    rw [Circle.coe_mul, coe_circleI_pow_three]; simp
  have hp2_re (w : Circle) : ((circleI ^ 2 * w : Circle) : ℂ).re = -(w : ℂ).re := by
    rw [Circle.coe_mul, coe_circleI_pow_two]; simp
  have hp2_im (w : Circle) : ((circleI ^ 2 * w : Circle) : ℂ).im = -(w : ℂ).im := by
    rw [Circle.coe_mul, coe_circleI_pow_two]; simp
  have hp3_re (w : Circle) : ((circleI ^ 1 * w : Circle) : ℂ).re = -(w : ℂ).im := by
    rw [pow_one, Circle.coe_mul, coe_circleI]; simp
  have hp3_im (w : Circle) : ((circleI ^ 1 * w : Circle) : ℂ).im = (w : ℂ).re := by
    rw [pow_one, Circle.coe_mul, coe_circleI]; simp
  have hdisj : Pairwise fun j k : Fin 4 ↦ Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro w hwj hwk
    rw [hmem_S] at hwj hwk
    have := le_abs_self (w : ℂ).re
    have := neg_le_abs (w : ℂ).re
    have := le_abs_self (w : ℂ).im
    have := neg_le_abs (w : ℂ).im
    have hn_re : |-(w : ℂ).re| = |(w : ℂ).re| := abs_neg _
    have hn_im : |-(w : ℂ).im| = |(w : ℂ).im| := abs_neg _
    fin_cases j <;> fin_cases k <;> try contradiction
    all_goals
      dsimp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at hwj hwk
      change _ < _ at hwj
      change _ < _ at hwk
    · rw [hp0] at hwj; rw [hp1_re, hp1_im, hn_re] at hwk; linarith
    · rw [hp0] at hwj; rw [hp2_re, hp2_im, hn_im] at hwk; linarith
    · rw [hp0] at hwj; rw [hp3_re, hp3_im] at hwk; linarith
    · rw [hp1_re, hp1_im, hn_re] at hwj; rw [hp0] at hwk; linarith
    · rw [hp1_re, hp1_im, hn_re] at hwj; rw [hp2_re, hp2_im, hn_im] at hwk; linarith
    · rw [hp1_re, hp1_im, hn_re] at hwj; rw [hp3_re, hp3_im] at hwk; linarith
    · rw [hp2_re, hp2_im, hn_im] at hwj; rw [hp0] at hwk; linarith
    · rw [hp2_re, hp2_im, hn_im] at hwj; rw [hp1_re, hp1_im, hn_re] at hwk; linarith
    · rw [hp2_re, hp2_im, hn_im] at hwj; rw [hp3_re, hp3_im] at hwk; linarith
    · rw [hp3_re, hp3_im] at hwj; rw [hp0] at hwk; linarith
    · rw [hp3_re, hp3_im] at hwj; rw [hp1_re, hp1_im, hn_re] at hwk; linarith
    · rw [hp3_re, hp3_im] at hwj; rw [hp2_re, hp2_im, hn_im] at hwk; linarith
  have hdiag_mem (s₁ s₂ : ℝ) (h1 : s₁ ^ 2 = 1 / 2) (h2 : s₂ ^ 2 = 1 / 2) :
      (⟨s₁, s₂⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; nlinarith
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hnsq2 : (-(Real.sqrt 2 / 2)) ^ 2 = 1 / 2 := by rw [neg_sq, hsq2]
  let d₁ : Circle := ⟨⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩, hdiag_mem _ _ hsq2 hsq2⟩
  let d₂ : Circle := ⟨⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩, hdiag_mem _ _ hsq2 hnsq2⟩
  let d₃ : Circle := ⟨⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩, hdiag_mem _ _ hnsq2 hsq2⟩
  let d₄ : Circle := ⟨⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩, hdiag_mem _ _ hnsq2 hnsq2⟩
  let D : Set Circle := {d₁} ∪ ({d₂} ∪ ({d₃} ∪ {d₄}))
  have hD_null : haarProb Circle D = 0 :=
    measure_union_null (circle_singleton_measure_zero _)
      (measure_union_null (circle_singleton_measure_zero _)
        (measure_union_null (circle_singleton_measure_zero _) (circle_singleton_measure_zero _)))
  have hcover : (⋃ k : Fin 4, S k) ∪ D = Set.univ := by
    ext w
    simp only [mem_union, mem_iUnion, mem_univ, iff_true]
    by_cases heq : |(w : ℂ).re| = |(w : ℂ).im|
    · right
      have hnorm : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using Complex.normSq_eq_norm_sq (w : ℂ) |>.trans
          (by rw [Circle.norm_coe w, one_pow])
      have hsq_re : (w : ℂ).re ^ 2 = 1 / 2 := by
        have h1 : |(w : ℂ).re| ^ 2 = |(w : ℂ).im| ^ 2 := congrArg (· ^ 2) heq
        rw [sq_abs, sq_abs] at h1; linarith
      have habs_re : |(w : ℂ).re| = Real.sqrt 2 / 2 := by
        have hsqrt : Real.sqrt ((w : ℂ).re ^ 2) = Real.sqrt (1 / 2) := congrArg Real.sqrt hsq_re
        rw [Real.sqrt_sq_eq_abs, ← hsq2, Real.sqrt_sq (by positivity)] at hsqrt
        exact hsqrt
      have habs_im : |(w : ℂ).im| = Real.sqrt 2 / 2 := heq.symm.trans habs_re
      simp only [D, mem_union, mem_singleton_iff]
      rcases abs_cases (w : ℂ).re with ⟨hre, _⟩ | ⟨hre, _⟩ <;>
        rcases abs_cases (w : ℂ).im with ⟨him, _⟩ | ⟨him, _⟩
      · left; apply Circle.ext; apply Complex.ext
        · exact hre.symm.trans habs_re
        · exact him.symm.trans habs_im
      · right; left; apply Circle.ext; apply Complex.ext
        · exact hre.symm.trans habs_re
        · change (w : ℂ).im = -(Real.sqrt 2 / 2); linarith
      · right; right; left; apply Circle.ext; apply Complex.ext
        · change (w : ℂ).re = -(Real.sqrt 2 / 2); linarith
        · exact him.symm.trans habs_im
      · right; right; right; apply Circle.ext; apply Complex.ext
        · change (w : ℂ).re = -(Real.sqrt 2 / 2); linarith
        · change (w : ℂ).im = -(Real.sqrt 2 / 2); linarith
    · left
      have hn_re : |-(w : ℂ).re| = |(w : ℂ).re| := abs_neg _
      have hn_im : |-(w : ℂ).im| = |(w : ℂ).im| := abs_neg _
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · rcases le_total 0 (w : ℂ).im with him | him
        · refine ⟨1, (hmem_S 1 w).mpr ?_⟩
          change |((circleI ^ 3 * w : Circle) : ℂ).im| < ((circleI ^ 3 * w : Circle) : ℂ).re
          rw [hp1_im, hp1_re, hn_re]; linarith [abs_of_nonneg him]
        · refine ⟨3, (hmem_S 3 w).mpr ?_⟩
          change |((circleI ^ 1 * w : Circle) : ℂ).im| < ((circleI ^ 1 * w : Circle) : ℂ).re
          rw [hp3_im, hp3_re]; linarith [abs_of_nonpos him]
      · rcases le_total 0 (w : ℂ).re with hre | hre
        · refine ⟨0, (hmem_S 0 w).mpr ?_⟩
          change |((circleI ^ 4 * w : Circle) : ℂ).im| < ((circleI ^ 4 * w : Circle) : ℂ).re
          rw [hp0]; linarith [abs_of_nonneg hre]
        · refine ⟨2, (hmem_S 2 w).mpr ?_⟩
          change |((circleI ^ 2 * w : Circle) : ℂ).im| < ((circleI ^ 2 * w : Circle) : ℂ).re
          rw [hp2_im, hp2_re, hn_im]; linarith [abs_of_nonpos hre]
  have h1 : haarProb Circle (⋃ k : Fin 4, S k) = 1 := by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
    calc (1 : ℝ≥0∞)
        = haarProb Circle ((⋃ k : Fin 4, S k) ∪ D) := by rw [hcover, measure_univ]
      _ ≤ haarProb Circle (⋃ k : Fin 4, S k) + haarProb Circle D := measure_union_le _ _
      _ = haarProb Circle (⋃ k : Fin 4, S k) := by rw [hD_null, add_zero]
  rw [measure_iUnion hdisj hS_meas, tsum_fintype] at h1
  simp_rw [hS_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  have hreal : 4 * (haarProb Circle openOctantArc).toReal = 1 := by
    have ht := congrArg ENNReal.toReal h1
    simpa [ENNReal.toReal_nsmul] using ht
  have hval : (haarProb Circle openOctantArc).toReal = 1 / 4 := by linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (haarProb Circle) openOctantArc), hval,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private def char5Int (S : Finset (Fin 5)) (x : Fin 5 → ℤˣ) : ℤ :=
  ∏ i ∈ S, (x i : ℤ)

private def char5 (S : Finset (Fin 5)) (x : Fin 5 → ℤˣ) : ℂ :=
  ∏ i ∈ S, (((x i : ℤ) : ℝ) : ℂ)

private lemma char5_re_eq_intCast (S : Finset (Fin 5)) (x : Fin 5 → ℤˣ) :
    (char5 S x).re = (char5Int S x : ℝ) := by
  dsimp only [char5, char5Int]
  have hc : ∏ i ∈ S, (((x i : ℤ) : ℝ) : ℂ) = ((∏ i ∈ S, ((x i : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, Complex.ofReal_re]
  push_cast; rfl

private lemma char5_mul (S : Finset (Fin 5)) (x y : Fin 5 → ℤˣ) :
    char5 S (x * y) = char5 S x * char5 S y := by
  dsimp only [char5]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Pi.mul_apply, Units.val_mul]

private lemma char5_inv (S : Finset (Fin 5)) (x : Fin 5 → ℤˣ) :
    char5 S x⁻¹ = star (char5 S x) := by
  dsimp only [char5]
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or (x i) with hi | hi <;> simp [hi]

private lemma char5_isPositiveType (S : Finset (Fin 5)) :
    Group.IsPositiveType (char5 S) := by
  rw [Group.isPositiveType_iff]
  intro n g c
  have hfact : ∑ p : Fin n, ∑ q : Fin n, c p * star (c q) * char5 S ((g q)⁻¹ * g p) =
      (∑ p : Fin n, c p * char5 S (g p)) * star (∑ q : Fin n, c q * char5 S (g q)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [char5_mul, char5_inv, star_mul']; ring
  rw [hfact, Complex.star_def, Complex.mul_conj]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩

private def krawtchouk5Int (x : Fin 5 → ℤˣ) : ℤ :=
  2 + (∑ i : Fin 5, (x i : ℤ)) + (∏ i : Fin 5, (x i : ℤ))

private def krawtchouk5 (x : Fin 5 → ℤˣ) : ℝ :=
  (1 / 4 : ℝ) + (1 / 8 : ℝ) * (∑ i : Fin 5, ((x i : ℤ) : ℝ)) +
    (1 / 8 : ℝ) * (∏ i : Fin 5, ((x i : ℤ) : ℝ))

private lemma krawtchouk5_eq_int (x : Fin 5 → ℤˣ) :
    krawtchouk5 x = (1 / 8 : ℝ) * (krawtchouk5Int x : ℝ) := by
  dsimp only [krawtchouk5, krawtchouk5Int]
  push_cast; ring

private lemma krawtchouk5_isRealPD : IsRealPositiveDefinite krawtchouk5 := by
  rw [isRealPositiveDefinite_iff]
  have heq : (fun x : Fin 5 → ℤˣ ↦ (krawtchouk5 x : ℂ)) =
      (1 / 4 : ℝ) • char5 ∅ +
        (∑ i : Fin 5, (1 / 8 : ℝ) • char5 {i}) +
        (1 / 8 : ℝ) • char5 Finset.univ := by
    ext x; simp [krawtchouk5, char5, Complex.real_smul, Finset.mul_sum]
  rw [heq]
  refine (((char5_isPositiveType ∅).smul_of_nonneg (by positivity)).add
    (Group.IsPositiveType.sum Finset.univ fun i _ ↦
      (char5_isPositiveType {i}).smul_of_nonneg (by positivity))).add
    ((char5_isPositiveType Finset.univ).smul_of_nonneg (by positivity))

private lemma krawtchouk5_vals (x : Fin 5 → ℤˣ) :
    (krawtchouk5 1 = 1) ∧
      (hammingWt5 x ≤ 2 → 0 ≤ krawtchouk5 x) ∧
      (3 ≤ hammingWt5 x → krawtchouk5 x ≤ 0) := by
  have hle2 : ∀ y : Fin 5 → ℤˣ, hammingWt5 y ≤ 2 → 0 ≤ krawtchouk5Int y := by decide
  have hge3 : ∀ y : Fin 5 → ℤˣ, 3 ≤ hammingWt5 y → krawtchouk5Int y ≤ 0 := by decide
  refine ⟨by simp [krawtchouk5]; norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [krawtchouk5_eq_int]
    have hi : (0 : ℝ) ≤ (krawtchouk5Int x : ℝ) := by exact_mod_cast hle2 x h
    linarith
  · rw [krawtchouk5_eq_int]
    have hi : (krawtchouk5Int x : ℝ) ≤ 0 := by exact_mod_cast hge3 x h
    linarith

private lemma krawtchouk5_sum :
    (∑ x : Fin 5 → ℤˣ, krawtchouk5 x) = 8 := by
  have hsum_int : (∑ x : Fin 5 → ℤˣ, krawtchouk5Int x) = 64 := by decide
  simp_rw [krawtchouk5_eq_int, ← Finset.mul_sum, ← Int.cast_sum, hsum_int]
  norm_num

private lemma circlePD_four_rot_le {ψ : Circle → ℝ} (hψ_cont : Continuous ψ)
    (hψ_pd : IsRealPositiveDefinite ψ) (hψ_neg : ∀ w : Circle, (w : ℂ).re < 0 → ψ w = 0) :
    (∀ w : Circle,
      ψ w + ψ (circleI * w) + ψ (circleI ^ 2 * w) + ψ (circleI ^ 3 * w) ≤ ψ 1) ∧
      ∫ w : Circle, ψ w ∂haarProb Circle ≤ (1 / 4 : ℝ) * ψ 1 := by
  have hψ_i2 : ψ (circleI ^ 2) = 0 := hψ_neg (circleI ^ 2) (by rw [coe_circleI_pow_two]; norm_num)
  have hψ_i : ψ circleI = 0 := by
    let seq : ℕ → Circle := fun n ↦ circleI * cayleyCircle ((n + 2 : ℝ)⁻¹)
    have hlim : Tendsto seq atTop (𝓝 circleI) := by
      simpa [seq] using tendsto_cayleyCircle_inv.const_mul circleI
    have h0 : ∀ n : ℕ, ψ (seq n) = 0 := fun n ↦ by
      apply hψ_neg
      dsimp only [seq]
      rw [Circle.coe_mul, coe_circleI, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_lt_zero]
      change 0 < (2 * ((n : ℝ) + 2)⁻¹) / (1 + ((n : ℝ) + 2)⁻¹ ^ 2)
      positivity
    exact tendsto_nhds_unique ((hψ_cont.tendsto circleI).comp hlim)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (h0 n).symm)
  have hψ_i3 : ψ (circleI ^ 3) = 0 := by
    have hinv : circleI ^ 3 = circleI⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ, circleI_pow_four])
    rw [hinv, hψ_pd.map_inv, hψ_i]
  have hfour : ∀ w : Circle,
      ψ w + ψ (circleI * w) + ψ (circleI ^ 2 * w) + ψ (circleI ^ 3 * w) ≤ ψ 1 := fun w ↦ by
    have hpow_mod (n : ℕ) : circleI ^ n = circleI ^ (n % 4) := by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul, circleI_pow_four, one_pow, one_mul]
    have hinv_pow (k : Fin 4) : (circleI ^ k.1)⁻¹ = circleI ^ (4 - k.1) :=
      (eq_inv_of_mul_eq_one_left (by
        rw [← pow_add, Nat.sub_add_cancel k.2.le, circleI_pow_four])).symm
    have hstep (u : Circle) (j k : Fin 4) :
        (circleI ^ k.1)⁻¹ * (circleI ^ j.1 * u) = circleI ^ ((4 - k.1 + j.1) % 4) * u := by
      rw [hinv_pow, ← mul_assoc, ← pow_add, hpow_mod]
    have hcyc (u : Circle) (j : Fin 4) :
        (∑ k : Fin 4, ψ ((circleI ^ k.1)⁻¹ * (circleI ^ j.1 * u))) =
          ψ u + ψ (circleI * u) + ψ (circleI ^ 2 * u) + ψ (circleI ^ 3 * u) := by
      simp_rw [hstep]
      fin_cases j <;> simp [Fin.sum_univ_four] <;> ring
    let e := (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    let pts : Fin 4 ⊕ Fin 4 → Circle :=
      Sum.elim (fun j ↦ circleI ^ j.1) (fun j ↦ circleI ^ j.1 * w)
    let coeff : Fin 4 ⊕ Fin 4 → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    have hpd8 := (isRealPositiveDefinite_iff.mp hψ_pd 8 (pts ∘ e.symm) (coeff ∘ e.symm)).2
    have hexpand :
        (∑ p : Fin 8, ∑ q : Fin 8,
          (coeff ∘ e.symm) p * star ((coeff ∘ e.symm) q) *
            (ψ (((pts ∘ e.symm) q)⁻¹ * (pts ∘ e.symm) p) : ℂ)).re =
        8 * ψ 1 - 8 * (ψ w + ψ (circleI * w) + ψ (circleI ^ 2 * w) + ψ (circleI ^ 3 * w)) := by
      dsimp only [Function.comp_apply]
      rw [Equiv.sum_comp e.symm (fun p ↦ ∑ q : Fin 8,
        coeff p * star (coeff (e.symm q)) * (ψ ((pts (e.symm q))⁻¹ * pts p) : ℂ))]
      have hinner_eq (p : Fin 4 ⊕ Fin 4) := Equiv.sum_comp e.symm (fun q ↦
        coeff p * star (coeff q) * (ψ ((pts q)⁻¹ * pts p) : ℂ))
      simp_rw [hinner_eq, Fintype.sum_sum_type, pts, coeff, Sum.elim_inl, Sum.elim_inr]
      have hcancel_w (j k : Fin 4) :
          (circleI ^ k.1 * w)⁻¹ * (circleI ^ j.1 * w) = (circleI ^ k.1)⁻¹ * circleI ^ j.1 := by
        rw [mul_comm (circleI ^ k.1) w, mul_comm (circleI ^ j.1) w]; group
      have hflip_w (j k : Fin 4) :
          ψ ((circleI ^ k.1 * w)⁻¹ * circleI ^ j.1) =
            ψ ((circleI ^ j.1)⁻¹ * (circleI ^ k.1 * w)) := by
        rw [← hψ_pd.map_inv ((circleI ^ j.1)⁻¹ * (circleI ^ k.1 * w))]; congr 1; group
      have hrow1 (j : Fin 4) : ∑ k : Fin 4, ψ ((circleI ^ k.1)⁻¹ * circleI ^ j.1) = ψ 1 := by
        simpa [mul_one, hψ_i, hψ_i2, hψ_i3] using hcyc 1 j
      simp only [star_one, star_neg, mul_one, mul_neg, neg_mul, neg_neg, one_mul]; norm_cast
      simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp_rw [hcancel_w, hflip_w, hrow1, hcyc w]
      rw [Finset.sum_comm (f := fun j k : Fin 4 ↦ ψ ((circleI ^ j.1)⁻¹ * (circleI ^ k.1 * w)))]
      simp_rw [hcyc w, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]; push_cast; ring
    linarith
  refine ⟨hfour, ?_⟩
  have hint (g : Circle → ℝ) (hg : Continuous g) : Integrable g (haarProb Circle) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc0 : Continuous ψ := hψ_cont
  have hc1 : Continuous fun w ↦ ψ (circleI * w) := hψ_cont.comp (continuous_const_mul _)
  have hc2 : Continuous fun w ↦ ψ (circleI ^ 2 * w) := hψ_cont.comp (continuous_const_mul _)
  have hc3 : Continuous fun w ↦ ψ (circleI ^ 3 * w) := hψ_cont.comp (continuous_const_mul _)
  have hc01 : Continuous fun w ↦ ψ w + ψ (circleI * w) := hc0.add hc1
  have hc012 : Continuous fun w ↦ ψ w + ψ (circleI * w) + ψ (circleI ^ 2 * w) := hc01.add hc2
  have hc0123 : Continuous fun w ↦
      ψ w + ψ (circleI * w) + ψ (circleI ^ 2 * w) + ψ (circleI ^ 3 * w) := hc012.add hc3
  have hsum_int :
      ∫ w : Circle, (ψ w + ψ (circleI * w) + ψ (circleI ^ 2 * w) + ψ (circleI ^ 3 * w))
        ∂haarProb Circle ≤ ∫ _ : Circle, ψ 1 ∂haarProb Circle :=
    integral_mono (hint _ hc0123) (integrable_const _) hfour
  rw [integral_add (hint _ hc012) (hint _ hc3),
    integral_add (hint _ hc01) (hint _ hc2), integral_add (hint _ hc0) (hint _ hc1),
    integral_mul_left_eq_self ψ circleI, integral_mul_left_eq_self ψ (circleI ^ 2),
    integral_mul_left_eq_self ψ (circleI ^ 3), integral_const, probReal_univ, one_smul] at hsum_int
  linarith

private def code4 : Finset (Fin 5 → ℤˣ) :=
  {1,
    fun i ↦ if i.1 < 3 then -1 else 1,
    fun i ↦ if 2 ≤ i.1 then -1 else 1,
    fun i ↦ if i.1 = 2 then 1 else -1}

private lemma code4_wt_of_ne_one {x : Fin 5 → ℤˣ} (hx : x ∈ code4) (hne : x ≠ 1) :
    3 ≤ hammingWt5 x := by
  revert x; decide

private lemma code4_orthog_id (x : Fin 5 → ℤˣ) :
    ((1 / 8 : ℝ) * ∑ S : Finset (Fin 5),
      if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
      then (char5 S x).re else 0) = if x ∈ code4 then 1 else 0 := by
  have hint : ∀ y : Fin 5 → ℤˣ,
      (∑ S : Finset (Fin 5),
        if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
        then char5Int S y else 0) = if y ∈ code4 then 8 else 0 := by decide
  have hcast :
      (∑ S : Finset (Fin 5),
        if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
        then (char5 S x).re else 0) =
      ((∑ S : Finset (Fin 5),
        if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
        then char5Int S x else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs
    · exact char5_re_eq_intCast S x
    · simp
  rw [hcast, hint x]
  by_cases hx : x ∈ code4 <;> simp [hx]

private lemma exists_perm_of_hammingWt5_eq {x y : Fin 5 → ℤˣ} (hwt : hammingWt5 x = hammingWt5 y) :
    ∃ τ : Equiv.Perm (Fin 5), y = x ∘ τ := by
  classical
  let px : Fin 5 → Prop := fun i ↦ x i ≠ 1
  let py : Fin 5 → Prop := fun i ↦ y i ≠ 1
  have hcard1 : Fintype.card {i : Fin 5 // py i} = Fintype.card {i : Fin 5 // px i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hwt.symm
  have hcard2 : Fintype.card {i : Fin 5 // ¬ py i} = Fintype.card {i : Fin 5 // ¬ px i} := by
    have hx := Fintype.card_congr (Equiv.sumCompl px)
    have hy := Fintype.card_congr (Equiv.sumCompl py)
    simp only [Fintype.card_sum, Fintype.card_fin] at hx hy
    omega
  let e1 := Fintype.equivOfCardEq hcard1
  let e2 := Fintype.equivOfCardEq hcard2
  let τ : Equiv.Perm (Fin 5) :=
    (Equiv.sumCompl py).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl px))
  refine ⟨τ, funext fun i ↦ ?_⟩
  by_cases hy : py i
  · have hsym : (Equiv.sumCompl py).symm i = Sum.inl ⟨i, hy⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hxτ : px (τ i) := by
      dsimp only [τ, Equiv.trans_apply]
      rw [hsym]
      exact (e1 ⟨i, hy⟩).2
    rcases Int.units_eq_one_or (y i) with hy1 | hy1
    · exact (hy hy1).elim
    · rcases Int.units_eq_one_or (x (τ i)) with hx1 | hx1
      · exact (hxτ hx1).elim
      · exact hy1.trans hx1.symm
  · have hsym : (Equiv.sumCompl py).symm i = Sum.inr ⟨i, hy⟩ :=
      (Equiv.symm_apply_eq _).mpr rfl
    have hxτ : ¬ px (τ i) := by
      dsimp only [τ, Equiv.trans_apply]
      rw [hsym]
      exact (e2 ⟨i, hy⟩).2
    have hy1 : y i = 1 := not_not.mp hy
    have hx1 : x (τ i) = 1 := not_not.mp hxτ
    exact hy1.trans hx1.symm

private def wtRep (k : Fin 6) (i : Fin 5) : ℤˣ :=
  if i.1 < k.1 then -1 else 1

private lemma hammingWt5_wtRep (k : Fin 6) : hammingWt5 (wtRep k) = k.1 := by
  revert k; decide

private lemma char5_wt_sum_identities (v : Fin 6 → ℝ) :
    (∑ x : Fin 5 → ℤˣ,
        (char5 {0, 1} x).re * v ⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩) =
      v 0 + v 1 - 2 * v 2 - 2 * v 3 + v 4 + v 5 ∧
    (∑ x : Fin 5 → ℤˣ,
        (char5 {0, 2, 3} x).re * v ⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩) =
      v 0 - v 1 - 2 * v 2 + 2 * v 3 + v 4 - v 5 ∧
    (∑ x : Fin 5 → ℤˣ,
        (char5 {0, 1, 3, 4} x).re * v ⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩) =
      v 0 - 3 * v 1 + 2 * v 2 + 2 * v 3 - 3 * v 4 + v 5 := by
  have h1_int : ∀ k : Fin 6,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1),
        char5Int {0, 1} x) = (![1, 1, -2, -2, 1, 1] : Fin 6 → ℤ) k := by decide
  have h2_int : ∀ k : Fin 6,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1),
        char5Int {0, 2, 3} x) = (![1, -1, -2, 2, 1, -1] : Fin 6 → ℤ) k := by decide
  have h3_int : ∀ k : Fin 6,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1),
        char5Int {0, 1, 3, 4} x) = (![1, -3, 2, 2, -3, 1] : Fin 6 → ℤ) k := by decide
  have h1 : ∀ k : Fin 6,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1), (char5 {0, 1} x).re) =
        (![1, 1, -2, -2, 1, 1] : Fin 6 → ℝ) k := fun k ↦ by
    simp_rw [char5_re_eq_intCast, ← Int.cast_sum, h1_int k]
    fin_cases k <;> simp
  have h2 : ∀ k : Fin 6,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1), (char5 {0, 2, 3} x).re) =
        (![1, -1, -2, 2, 1, -1] : Fin 6 → ℝ) k := fun k ↦ by
    simp_rw [char5_re_eq_intCast, ← Int.cast_sum, h2_int k]
    fin_cases k <;> simp
  have h3 : ∀ k : Fin 6,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1),
        (char5 {0, 1, 3, 4} x).re) = (![1, -3, 2, 2, -3, 1] : Fin 6 → ℝ) k := fun k ↦ by
    simp_rw [char5_re_eq_intCast, ← Int.cast_sum, h3_int k]
    fin_cases k <;> simp
  have hpart (S : Finset (Fin 5)) :
      (∑ x : Fin 5 → ℤˣ, (char5 S x).re *
          v ⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩) =
        ∑ k : Fin 6,
          (∑ x ∈ Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1), (char5 S x).re) *
            v k := by
    have hbi : (Finset.univ : Finset (Fin 5 → ℤˣ)) =
        Finset.univ.biUnion fun k : Fin 6 ↦
          Finset.univ.filter (fun x : Fin 5 → ℤˣ ↦ hammingWt5 x = k.1) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩, rfl⟩
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hk : (⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩ : Fin 6) = k :=
        Fin.ext (Finset.mem_filter.mp hx).2
      rw [hk]
    · intro j _ k _ hjk
      exact Finset.disjoint_left.mpr fun x hxj hxk ↦
        hjk (Fin.ext ((Finset.mem_filter.mp hxj).2.symm.trans (Finset.mem_filter.mp hxk).2))
  refine ⟨?_, ?_, ?_⟩
  · rw [hpart {0, 1}]; simp_rw [h1]; simp [Fin.sum_univ_six]; ring
  · rw [hpart {0, 2, 3}]; simp_rw [h2]; simp [Fin.sum_univ_six]; ring
  · rw [hpart {0, 1, 3, 4}]; simp_rw [h3]; simp [Fin.sum_univ_six]; ring

private lemma gns_eq_one_pow {G : Type*} [Group G] {ψ : G → ℝ}
    (hψ_pd : IsRealPositiveDefinite ψ) (h1 : ψ 1 = 1) {z : G} (hz : ψ z = 1) (k : ℕ) :
    ψ (z ^ k) = 1 := by
  let φ : G → ℂ := fun g ↦ (ψ g : ℂ)
  have hφ : Group.IsPositiveType φ := isRealPositiveDefinite_iff.mp hψ_pd
  have hφ1 : φ 1 = 1 := by simp [φ, h1]
  let T := hφ.gnsTriple hφ1
  have hnorm0 : ‖T.π z T.ξ - T.ξ‖ ^ 2 = 0 := by
    have h11 : ⟪T.π z T.ξ, T.π z T.ξ⟫_ℂ = 1 := by rw [T.inner_π_ξ_π_ξ, inv_mul_cancel, hφ1]
    have h22 : ⟪T.ξ, T.ξ⟫_ℂ = 1 := by simp
    have h21 : ⟪T.ξ, T.π z T.ξ⟫_ℂ = 1 := by
      have h := T.inner_π_ξ_π_ξ 1 z
      simpa [φ, hz] using h
    have h12 : ⟪T.π z T.ξ, T.ξ⟫_ℂ = 1 := by rw [← inner_conj_symm, h21, map_one]
    have hinner0 : ⟪T.π z T.ξ - T.ξ, T.π z T.ξ - T.ξ⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h12, h21, h22]; ring
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner0, map_zero]
  have hfix : T.π z T.ξ = T.ξ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hpow : ∀ m : ℕ, T.π (z ^ m) T.ξ = T.ξ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', T.π_mul_apply, ih, hfix]
  have heval : φ (z ^ k) = 1 := by
    have h := T.inner_π_ξ_π_ξ 1 (z ^ k)
    have h1_xi : (T.π 1) T.ξ = T.ξ := by rw [map_one]; rfl
    rw [h1_xi, inv_one, one_mul, hpow k] at h
    rw [← h]
    simp
  exact Complex.ofReal_injective (by simpa [φ] using heval)

private lemma cayley_pow_exists_re_neg {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1) :
    ∃ k : ℕ, ((cayleyCircle t ^ k : Circle) : ℂ).re < 0 := by
  by_contra! hall
  set c := (1 - t ^ 2) / (1 + t ^ 2)
  set s := (2 * t) / (1 + t ^ 2)
  have hs_pos : 0 < s := by positivity
  have hc_lt : c < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hp : 1 + t ^ 2 ≠ 0 := by positivity
    dsimp only [c, s]; field_simp; ring
  have hstep : ∀ k : ℕ, 1 ≤ k →
      0 ≤ ((cayleyCircle t ^ k : Circle) : ℂ).im ∧
        ((cayleyCircle t ^ k : Circle) : ℂ).re ≤ c := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [pow_one]
      exact ⟨hs_pos.le, le_rfl⟩
    | succ k hk ih =>
      rw [pow_succ', Circle.coe_mul]
      have hre_z : (cayleyCircle t : ℂ).re = c := rfl
      have him_z : (cayleyCircle t : ℂ).im = s := rfl
      simp only [Complex.mul_re, Complex.mul_im, hre_z, him_z]
      have hc_pos : 0 < c := div_pos (by nlinarith) (by positivity)
      refine ⟨by nlinarith [ih.1, hall k], ?_⟩
      have hre_le1 : ((cayleyCircle t ^ k : Circle) : ℂ).re ≤ 1 := by
        have hsq : ((cayleyCircle t ^ k : Circle) : ℂ).re ^ 2 +
            ((cayleyCircle t ^ k : Circle) : ℂ).im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using
            Complex.normSq_eq_norm_sq ((cayleyCircle t ^ k : Circle) : ℂ) |>.trans
              (by rw [Circle.norm_coe _, one_pow])
        nlinarith [sq_nonneg ((cayleyCircle t ^ k : Circle) : ℂ).im]
      nlinarith [ih.1]
  have hdrop : ∀ k : ℕ, 1 ≤ k →
      ((cayleyCircle t ^ (k + 1) : Circle) : ℂ).re ≤
        ((cayleyCircle t ^ k : Circle) : ℂ).re - s ^ 2 := fun k hk ↦ by
    obtain ⟨him_nn, hre_c⟩ := hstep k hk
    have hnorm : ((cayleyCircle t ^ k : Circle) : ℂ).re ^ 2 +
        ((cayleyCircle t ^ k : Circle) : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using
        Complex.normSq_eq_norm_sq ((cayleyCircle t ^ k : Circle) : ℂ) |>.trans
          (by rw [Circle.norm_coe _, one_pow])
    have him_ge : s ≤ ((cayleyCircle t ^ k : Circle) : ℂ).im := by
      have hsq : s ^ 2 ≤ ((cayleyCircle t ^ k : Circle) : ℂ).im ^ 2 := by
        have hre_sq : ((cayleyCircle t ^ k : Circle) : ℂ).re ^ 2 ≤ c ^ 2 :=
          sq_le_sq' (by linarith [hall k]) hre_c
        linarith
      nlinarith
    rw [pow_succ', Circle.coe_mul, Complex.mul_re]
    change c * ((cayleyCircle t ^ k : Circle) : ℂ).re -
        s * ((cayleyCircle t ^ k : Circle) : ℂ).im ≤ _
    nlinarith [hall k, hc_lt]
  have htelescope : ∀ m : ℕ,
      ((cayleyCircle t ^ (m + 1) : Circle) : ℂ).re ≤ c - (m : ℝ) * s ^ 2 := fun m ↦ by
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact (hstep 1 le_rfl).2
    | succ m ih =>
      have hd := hdrop (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (c / s ^ 2)
  have hneg : c - (M : ℝ) * s ^ 2 < 0 := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    linarith [(div_lt_iff₀ hs2).mp hM]
  linarith [hall (M + 1), htelescope M]

/-- Joint verification of all remaining hypotheses of Theorem 11 (`main.tex:551`) on
`G = (Fin 5 → ℤˣ) × Circle`, `K = ⊥`, `μ = haarProb G`, `nonClosedCounterU`, and
`nonClosedCounterV` (with `nonClosedCounterV` open and symmetric, but not closed). -/
theorem nonvacuous_theorem11_without_isClosed_V :
    let G := (Fin 5 → ℤˣ) × Circle
    let μ := haarProb G
    IsClosed nonClosedCounterU ∧
      IsBiInvariantSet (⊥ : Subgroup G) nonClosedCounterU ∧
      nonClosedCounterU ∈ 𝓝 (1 : G) ∧
      μ nonClosedCounterU ≠ ⊤ ∧
      nonClosedCounterU⁻¹ = nonClosedCounterU ∧
      IsOpen nonClosedCounterV ∧
      IsBiInvariantSet (⊥ : Subgroup G) nonClosedCounterV ∧
      nonClosedCounterV⁻¹ = nonClosedCounterV ∧
      ¬ IsClosed nonClosedCounterV := by
  intro G μ
  have hbiU : IsBiInvariantSet (⊥ : Subgroup G) nonClosedCounterU := by
    rw [isBiInvariantSet_def]
    intro _ hg ⟨_, hk₁⟩ ⟨_, hk₂⟩
    rw [Subgroup.mem_bot] at hk₁ hk₂; simpa [hk₁, hk₂] using hg
  have hbiV : IsBiInvariantSet (⊥ : Subgroup G) nonClosedCounterV := by
    rw [isBiInvariantSet_def]
    intro _ hg ⟨_, hk₁⟩ ⟨_, hk₂⟩
    rw [Subgroup.mem_bot] at hk₁ hk₂; simpa [hk₁, hk₂] using hg
  refine ⟨?_, hbiU, ?_, measure_ne_top _ _, ?_, ?_, hbiV, ?_, ?_⟩
  · exact (isClosed_discrete {x : Fin 5 → ℤˣ | hammingWt5 x ≤ 2}).prod
      (isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val))
  · have hopen : IsOpen ({x : Fin 5 → ℤˣ | hammingWt5 x ≤ 2} ×ˢ
        {z : Circle | 0 < (z : ℂ).re}) :=
      (isOpen_discrete _).prod
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val))
    have h1_mem : ((1 : Fin 5 → ℤˣ), (1 : Circle)) ∈
        {x : Fin 5 → ℤˣ | hammingWt5 x ≤ 2} ×ˢ {z : Circle | 0 < (z : ℂ).re} :=
      ⟨by simp, by simp⟩
    exact Filter.mem_of_superset (hopen.mem_nhds h1_mem) fun p ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩
  · ext ⟨x, z⟩; simp [nonClosedCounterU, hammingWt5_inv]
  · exact isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))
  · ext ⟨x, z⟩; simp [nonClosedCounterV]
  · intro hclosed
    let seq : ℕ → (Fin 5 → ℤˣ) × Circle := fun n ↦
      (1, circleI ^ 3 * cayleyCircle ((n + 2 : ℝ)⁻¹))
    have hmem : ∀ n : ℕ, seq n ∈ nonClosedCounterV := fun n ↦ by
      change 0 < ((circleI ^ 3 * cayleyCircle ((n + 2 : ℝ)⁻¹) : Circle) : ℂ).re
      rw [Circle.coe_mul, coe_circleI_pow_three, Complex.mul_re]
      simp only [cayleyCircle, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
      positivity
    have hlim : Tendsto seq atTop (𝓝 (1, circleI ^ 3)) :=
      tendsto_const_nhds.prodMk_nhds
        (by simpa using tendsto_cayleyCircle_inv.const_mul (circleI ^ 3))
    have hin : ((1 : Fin 5 → ℤˣ), circleI ^ 3) ∈ nonClosedCounterV :=
      hclosed.mem_of_tendsto hlim (.of_forall hmem)
    change 0 < ((circleI ^ 3 : Circle) : ℂ).re at hin
    rw [coe_circleI_pow_three] at hin
    simp at hin

/-- **Counterexample to Theorem 11 without `IsClosed V` (`main.tex:551`)**: on the compact abelian
group `G = (Fin 5 → ℤˣ) × Circle` with `K = ⊥`, `μ = haarProb G`, `U = nonClosedCounterU`, and
`V = nonClosedCounterV`, we have `C_GK μ ⊥ U V = 1 / 16` and no `φ ∈ F_GK ⊥ U V` attains
`C_GK μ ⊥ U V`. -/
theorem not_exists_extremal_without_isClosed_V :
    let G := (Fin 5 → ℤˣ) × Circle
    let μ := haarProb G
    C_GK μ (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV = 1 / 16 ∧
      ¬ ∃ φ ∈ F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV,
        ∫ g, φ g ∂μ = C_GK μ (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV := by
  intro G μ
  have hμ_prod : μ = (haarProb (Fin 5 → ℤˣ)).prod (haarProb Circle) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ
      ((haarProb (Fin 5 → ℤˣ)).prod (haarProb Circle))
  have hhaar_fin5 : ∀ g : (Fin 5 → ℤˣ) → ℝ,
      ∫ x, g x ∂haarProb (Fin 5 → ℤˣ) = (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, g x := fun g ↦ by
    have hsing : ∀ x₀ : Fin 5 → ℤˣ,
        (haarProb (Fin 5 → ℤˣ)).real ({x₀} : Set (Fin 5 → ℤˣ)) = 1 / 32 := fun x₀ ↦ by
      have hsame : ∀ x : Fin 5 → ℤˣ,
          haarProb (Fin 5 → ℤˣ) ({x} : Set (Fin 5 → ℤˣ)) =
            haarProb (Fin 5 → ℤˣ) ({x₀} : Set (Fin 5 → ℤˣ)) := fun x ↦ by
        have himg : ({x} : Set (Fin 5 → ℤˣ)) = ((x * x₀⁻¹) * ·) '' {x₀} := by simp
        rw [himg, haar_image_mul_left (haarProb (Fin 5 → ℤˣ)) _ (measurableSet_singleton _)]
      have huniv : (⋃ x : Fin 5 → ℤˣ, ({x} : Set (Fin 5 → ℤˣ))) = Set.univ := by ext; simp
      have h1 : haarProb (Fin 5 → ℤˣ) (⋃ x : Fin 5 → ℤˣ, ({x} : Set (Fin 5 → ℤˣ))) = 1 := by
        rw [huniv, measure_univ]
      rw [measure_iUnion (fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ ↦ measurableSet_singleton _), tsum_fintype] at h1
      simp_rw [hsame, Finset.sum_const, Finset.card_univ] at h1
      have hcard : Fintype.card (Fin 5 → ℤˣ) = 32 := by decide
      rw [hcard] at h1
      have h1' : (32 : ℝ≥0∞) * haarProb (Fin 5 → ℤˣ) {x₀} = 1 := by simpa using h1
      have hr : (32 : ℝ) * (haarProb (Fin 5 → ℤˣ) {x₀}).toReal = 1 := by
        have h := congrArg ENNReal.toReal h1'
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h
      rw [Measure.real_def]
      linarith
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]
  have hchar_slice_pd : ∀ {f : G → ℝ}, IsRealPositiveDefinite f → ∀ S : Finset (Fin 5),
      IsRealPositiveDefinite (fun w : Circle ↦
        (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, w)) := by
    intro f hf_pd S
    rw [isRealPositiveDefinite_iff, Group.isPositiveType_iff]
    intro m z c
    let pts : (Fin 5 → ℤˣ) × Fin m → G := fun p ↦ (p.1, z p.2)
    let coeff : (Fin 5 → ℤˣ) × Fin m → ℂ := fun p ↦ c p.2 * char5 S p.1
    let e := Fintype.equivFin ((Fin 5 → ℤˣ) × Fin m)
    have hpd := isRealPositiveDefinite_iff.mp hf_pd
      (Fintype.card ((Fin 5 → ℤˣ) × Fin m)) (pts ∘ e.symm) (coeff ∘ e.symm)
    have hsum_eq :
        (∑ p : Fin (Fintype.card ((Fin 5 → ℤˣ) × Fin m)),
          ∑ q : Fin (Fintype.card ((Fin 5 → ℤˣ) × Fin m)),
            (coeff ∘ e.symm) p * star ((coeff ∘ e.symm) q) *
              (f (((pts ∘ e.symm) q)⁻¹ * (pts ∘ e.symm) p) : ℂ)) =
        (1024 : ℂ) * ∑ i : Fin m, ∑ j : Fin m,
          c i * star (c j) *
            (((1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, (z j)⁻¹ * z i) : ℝ) : ℂ) := by
      dsimp only [Function.comp_apply]
      rw [Equiv.sum_comp e.symm (fun p ↦ ∑ q,
        coeff p * star (coeff (e.symm q)) * (f ((pts (e.symm q))⁻¹ * pts p) : ℂ))]
      have hinner_eq (p : (Fin 5 → ℤˣ) × Fin m) := Equiv.sum_comp e.symm (fun q ↦
        coeff p * star (coeff q) * (f ((pts q)⁻¹ * pts p) : ℂ))
      simp_rw [hinner_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hchar_im0 (y : Fin 5 → ℤˣ) : char5 S y = ((char5 S y).re : ℂ) := by
        dsimp only [char5]
        have hreal : ∏ k ∈ S, (((y k : ℤ) : ℝ) : ℂ) = ((∏ k ∈ S, ((y k : ℤ) : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hreal, Complex.ofReal_re]
      have hshift_sum (y : Fin 5 → ℤˣ) :
          (∑ x : Fin 5 → ℤˣ,
            (c i * char5 S x) * star (c j * char5 S y) * (f (y⁻¹ * x, (z j)⁻¹ * z i) : ℂ)) =
          c i * star (c j) *
            ∑ u : Fin 5 → ℤˣ, ((char5 S u).re : ℂ) * (f (u, (z j)⁻¹ * z i) : ℂ) := by
        rw [← Equiv.sum_comp (Equiv.mulLeft y) (fun x ↦
            (c i * char5 S x) * star (c j * char5 S y) * (f (y⁻¹ * x, (z j)⁻¹ * z i) : ℂ)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        change (c i * char5 S (y * u)) * star (c j * char5 S y) *
          (f (y⁻¹ * (y * u), (z j)⁻¹ * z i) : ℂ) = _
        have hcy : char5 S (y * u) * star (char5 S y) = char5 S u := by
          rw [char5_mul, mul_right_comm, ← char5_inv, ← char5_mul, mul_inv_cancel,
            show char5 S 1 = 1 by simp [char5], one_mul]
        rw [star_mul', inv_mul_cancel_left]
        calc c i * char5 S (y * u) * (star (c j) * star (char5 S y)) * (f (u, (z j)⁻¹ * z i) : ℂ)
            = c i * star (c j) * ((char5 S (y * u) * star (char5 S y)) *
                (f (u, (z j)⁻¹ * z i) : ℂ)) := by ring
          _ = c i * star (c j) * (((char5 S u).re : ℂ) * (f (u, (z j)⁻¹ * z i) : ℂ)) := by
              rw [hcy, ← hchar_im0 u]
      rw [show (∑ x : Fin 5 → ℤˣ, ∑ y : Fin 5 → ℤˣ,
          coeff (x, i) * star (coeff (y, j)) * (f ((pts (y, j))⁻¹ * pts (x, i)) : ℂ)) =
        ∑ y : Fin 5 → ℤˣ, ∑ x : Fin 5 → ℤˣ,
          (c i * char5 S x) * star (c j * char5 S y) * (f (y⁻¹ * x, (z j)⁻¹ * z i) : ℂ) from
        Finset.sum_comm]
      simp_rw [hshift_sum]
      rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 5 → ℤˣ) = 32 by decide,
        nsmul_eq_mul]; push_cast; ring
    rw [hsum_eq] at hpd
    exact ⟨by
        have him := hpd.1
        rw [show (1024 : ℂ) = ((1024 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul] at him
        nlinarith,
      by
        have hre := hpd.2
        rw [show (1024 : ℂ) = ((1024 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at hre
        nlinarith⟩
  have hcode_decomp : ∀ {f : G → ℝ}, f ∈ F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV →
      (4 * ∑ S : Finset (Fin 5),
        if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
        then (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, 1) else 0) ≤ 1 := by
    intro f hf
    obtain ⟨hP1, hU_supp, _⟩ := mem_F_GK_iff.mp hf
    obtain ⟨_, h1⟩ := mem_P1_GK_iff.mp hP1
    have hcode_id :
        (4 * ∑ S : Finset (Fin 5),
          if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
          then (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, 1) else 0) =
        ∑ c ∈ code4, f (c, 1) := by
      have hmul4 (P : Prop) [Decidable P] (g : (Fin 5 → ℤˣ) → ℝ) :
          (4 : ℝ) * (if P then (1 / 32 : ℝ) * ∑ x, g x else 0) =
            ∑ x, if P then (4 : ℝ) * ((1 / 32 : ℝ) * g x) else 0 := by
        by_cases hP : P <;> simp [hP, Finset.mul_sum]
      rw [Finset.mul_sum]
      simp_rw [hmul4]
      rw [Finset.sum_comm]
      have hortho_x (x : Fin 5 → ℤˣ) :
          (∑ S : Finset (Fin 5),
            if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
            then (4 : ℝ) * ((1 / 32 : ℝ) * ((char5 S x).re * f (x, 1))) else 0) =
          if x ∈ code4 then f (x, 1) else 0 := by
        have hpull :
            (∑ S : Finset (Fin 5),
              if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
              then (4 : ℝ) * ((1 / 32 : ℝ) * ((char5 S x).re * f (x, 1))) else 0) =
            ((1 / 8 : ℝ) * ∑ S : Finset (Fin 5),
              if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
              then (char5 S x).re else 0) * f (x, 1) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ ↦ ?_; split_ifs <;> ring
        rw [hpull, code4_orthog_id x]; split_ifs <;> ring
      simp_rw [hortho_x]; simp [Finset.sum_ite_mem]
    rw [hcode_id]
    have hf_nonpos_code : ∀ c ∈ code4.erase 1, f (c, 1) ≤ 0 := fun c hc ↦ by
      have hwt := code4_wt_of_ne_one (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)
      have hnotU : (c, (1 : Circle)) ∉ nonClosedCounterU := fun h ↦ by
        have hle : hammingWt5 c ≤ 2 := h.1; omega
      have hp0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnotU (hU_supp hm)
      rwa [posPartFun_apply, max_eq_right_iff] at hp0
    rw [← Finset.add_sum_erase code4 (fun c ↦ f (c, 1)) (by decide : (1 : Fin 5 → ℤˣ) ∈ code4)]
    have h1_pair : f (1, 1) = 1 := h1
    linarith [h1_pair, Finset.sum_nonpos hf_nonpos_code]
  have hcont_sum {α β : Type} [TopologicalSpace α] {s : Finset β} {g : β → α → ℝ}
      (hg : ∀ b ∈ s, Continuous (g b)) : Continuous fun a ↦ ∑ b ∈ s, g b a := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert b₀ s hb₀ ih =>
      simp_rw [Finset.sum_insert hb₀]
      exact (hg b₀ (Finset.mem_insert_self _ _)).add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
  have hpd_comp {H : Type} [Group H] {g : H → ℝ} (hg : IsRealPositiveDefinite g) (φ : G →* H) :
      IsRealPositiveDefinite (fun p : G ↦ g (φ p)) := by
    rw [isRealPositiveDefinite_iff] at hg ⊢
    intro m p c
    simpa [map_mul, map_inv] using hg m (φ ∘ p) c
  have hslice0_props {f : G → ℝ}
      (hf : f ∈ F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV) :
      let A₀ : Circle → ℝ := fun w ↦ (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 ∅ x).re * f (x, w)
      Continuous A₀ ∧ IsRealPositiveDefinite A₀ ∧ (∀ w : Circle, (w : ℂ).re < 0 → A₀ w = 0) ∧
        ∫ g, f g ∂μ = ∫ w : Circle, A₀ w ∂haarProb Circle := by
    obtain ⟨hP1, hU_supp, hV_supp⟩ := mem_F_GK_iff.mp hf
    obtain ⟨hf_cont, hf_pd, _⟩ := mem_P_GK_iff.mp (mem_P1_GK_iff.mp hP1).1
    refine ⟨continuous_const.mul (hcont_sum (g := fun x w ↦ (char5 ∅ x).re * f (x, w)) fun _ _ ↦
        continuous_const.mul (hf_cont.comp (continuous_const.prodMk continuous_id))),
      hchar_slice_pd hf_pd ∅, fun w hw ↦ ?_, ?_⟩
    · have hf0 (x : Fin 5 → ℤˣ) : f (x, w) = 0 := by
        have hp0 : posPartFun f (x, w) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ not_le_of_gt hw (hU_supp hm).2
        have hn0 : negPartFun f (x, w) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ lt_asymm hw (hV_supp hm)
        linarith [posPartFun_sub_negPartFun f (x, w)]
      simp [hf0]
    · rw [hμ_prod, integral_prod_symm _
        (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [hhaar_fin5]
      have hc0 (x : Fin 5 → ℤˣ) : (char5 ∅ x).re = 1 := Complex.one_re
      simp_rw [hc0, one_mul]
  have hupper : ∀ f ∈ F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV,
      ∫ g, f g ∂μ ≤ 1 / 16 := by
    intro f hf
    obtain ⟨hA₀_cont, hA₀_pd, hA₀_neg, hint_eq⟩ := hslice0_props hf
    obtain ⟨_, hf_pd, _⟩ := mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp hf).1).1
    have hA₀1_le : ((1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 ∅ x).re * f (x, 1)) ≤ 1 / 4 := by
      have hc := hcode_decomp hf; rw [Finset.mul_sum] at hc
      have ha_nn (S : Finset (Fin 5)) :
          0 ≤ (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, 1) :=
        (hchar_slice_pd hf_pd S).nonneg_one
      have hsingle := Finset.single_le_sum
        (f := fun S : Finset (Fin 5) ↦
          4 * if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card
              then (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, 1) else 0)
        (fun S _ ↦ mul_nonneg (by norm_num) (by split_ifs; exacts [ha_nn S, le_rfl]))
        (Finset.mem_univ ∅)
      have h0_eq : Even ((∅ : Finset (Fin 5)) ∩ {0, 1, 2}).card ∧
          Even ((∅ : Finset (Fin 5)) ∩ {2, 3, 4}).card := by decide
      simp only [h0_eq, and_self, ↓reduceIte] at hsingle
      linarith
    rw [hint_eq]
    linarith [(circlePD_four_rot_le hA₀_cont hA₀_pd hA₀_neg).2]
  have hlower : 1 / 16 ≤ C_GK μ (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV := by
    let W : ℕ → Set Circle := fun n ↦
      {w : Circle | |(w : ℂ).im| + ((n : ℝ) + 2)⁻¹ ≤ (w : ℂ).re}
    have hW_closed : ∀ n : ℕ, IsClosed (W n) := fun n ↦
      isClosed_le
        ((continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val)).add
          continuous_const)
        (Complex.continuous_re.comp continuous_subtype_val)
    have hW_symm : ∀ (n : ℕ) (w : Circle), w⁻¹ ∈ W n ↔ w ∈ W n := fun n w ↦ by
      simp [W]
    have hW_mono : Monotone W := fun m n hmn w hw ↦ by
      simp only [W, mem_ofPred_eq] at hw ⊢
      have hinv : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      linarith
    have hW_iUnion : (⋃ n : ℕ, W n) = openOctantArc := by
      ext w
      simp only [mem_iUnion, W, openOctantArc, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩
        have hp : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        linarith
      · intro hlt
        obtain ⟨N, hN⟩ := exists_nat_gt (((w : ℂ).re - |(w : ℂ).im|)⁻¹)
        refine ⟨N, ?_⟩
        have hdiff : 0 < (w : ℂ).re - |(w : ℂ).im| := sub_pos.mpr hlt
        have hinv : ((N : ℝ) + 2)⁻¹ < (w : ℂ).re - |(w : ℂ).im| := by
          have hN2 : (((w : ℂ).re - |(w : ℂ).im|)⁻¹) < (N : ℝ) + 2 := by linarith
          rwa [inv_lt_comm₀ (by positivity) hdiff]
        linarith
    have hW_pos : ∀ n : ℕ, 0 < (haarProb Circle).real (W n) := fun n ↦ by
      let O₀ : Set Circle := {w : Circle | |(w : ℂ).im| + ((n : ℝ) + 2)⁻¹ < (w : ℂ).re}
      have hO₀_open : IsOpen O₀ :=
        isOpen_lt
          ((continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val)).add
            continuous_const)
          (Complex.continuous_re.comp continuous_subtype_val)
      have h1O₀ : (1 : Circle) ∈ O₀ := by
        simp only [O₀, mem_ofPred_eq, Circle.coe_one, Complex.one_im, abs_zero, zero_add,
          Complex.one_re]
        exact inv_lt_one_of_one_lt₀ (by linarith)
      have hO₀_pos : 0 < haarProb Circle O₀ := hO₀_open.measure_pos (haarProb Circle) ⟨1, h1O₀⟩
      have hW_mpos : 0 < haarProb Circle (W n) :=
        hO₀_pos.trans_le (measure_mono fun _ hw ↦ le_of_lt (by simpa [O₀] using hw))
      exact ENNReal.toReal_pos hW_mpos.ne' (measure_ne_top _ _)
    have hWW_sub : ∀ n : ℕ, W n * W n ⊆ {z : Circle | 0 < (z : ℂ).re} := by
      rintro n _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      simp only [W, mem_ofPred_eq] at hw₁ hw₂
      simp only [mem_ofPred_eq, Circle.coe_mul, Complex.mul_re]
      have hp : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
      have hx₁ : |(w₁ : ℂ).im| < (w₁ : ℂ).re := by linarith
      have hx₂ : |(w₂ : ℂ).im| < (w₂ : ℂ).re := by linarith
      have hprod_abs : |(w₁ : ℂ).im| * |(w₂ : ℂ).im| < (w₁ : ℂ).re * (w₂ : ℂ).re :=
        mul_lt_mul'' hx₁ hx₂ (abs_nonneg _) (abs_nonneg _)
      have hprod_im : (w₁ : ℂ).im * (w₂ : ℂ).im ≤ |(w₁ : ℂ).im| * |(w₂ : ℂ).im| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    have hfn_mem_and_int : ∀ n : ℕ,
        ∃ fn ∈ F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV,
          ∫ g, fn g ∂μ = (1 / 4 : ℝ) * (haarProb Circle).real (W n) := fun n ↦ by
      let u : Circle → ℝ := (W n).indicator 1
      have hu_L2 : MemLp u 2 (haarProb Circle) :=
        MemLp.of_bound ((measurable_one.indicator (hW_closed n).measurableSet).aestronglyMeasurable)
          1 (.of_forall fun w ↦ by by_cases hw : w ∈ W n <;> simp [u, hw])
      have hu_symm : (fun w : Circle ↦ u w⁻¹) = u := by
        ext w; by_cases hw : w ∈ W n
        · simp [u, hw, (hW_symm n w).mpr hw]
        · simp [u, hw, hW_symm n w]
      let ψ : Circle → ℝ := groupConvReal (haarProb Circle) u u
      have hψ_auto : Continuous ψ ∧ IsRealPositiveDefinite ψ := by
        simpa [ψ, hu_symm] using autocorrelation_real (haarProb Circle) hu_L2
      have hψ_nonneg : ∀ z : Circle, 0 ≤ ψ z := fun z ↦ by
        dsimp only [ψ]; rw [groupConvReal_apply]
        exact integral_nonneg fun y ↦ mul_nonneg
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (y⁻¹ * z))
      have hψ1 : ψ 1 = (haarProb Circle).real (W n) := by
        dsimp only [ψ]; rw [groupConvReal_apply]
        have hsq : (fun y : Circle ↦ u y * u (y⁻¹ * 1)) = u := by
          ext y
          rw [mul_one, show u y⁻¹ = u y from congr_fun hu_symm y]
          by_cases hy : y ∈ W n <;> simp [u, hy]
        rw [hsq]
        change ∫ y : Circle, (W n).indicator (fun _ ↦ (1 : ℝ)) y ∂haarProb Circle = _
        rw [integral_indicator_const _ (hW_closed n).measurableSet, smul_eq_mul, mul_one]
      have hψ_supp_WW : Function.support ψ ⊆ W n * W n := fun z hz ↦ by
        by_contra hz_not; apply hz
        dsimp only [ψ]; rw [groupConvReal_apply]
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        simp only [Pi.zero_apply]
        by_cases hy : y ∈ W n
        · have hyz : y⁻¹ * z ∉ W n := fun hm ↦ hz_not ⟨y, hy, y⁻¹ * z, hm, by group⟩
          simp [u, hyz]
        · simp [u, hy]
      have hψ_tsupp : tsupport ψ ⊆ {z : Circle | 0 < (z : ℂ).re} :=
        (closure_minimal hψ_supp_WW
          (((hW_closed n).isCompact.mul (hW_closed n).isCompact).isClosed)).trans (hWW_sub n)
      have hψ_int : ∫ z : Circle, ψ z ∂haarProb Circle = ((haarProb Circle).real (W n)) ^ 2 := by
        let F : Circle × Circle → ℝ := fun p ↦ u p.2 * u (p.2⁻¹ * p.1)
        have hF_meas : Measurable F :=
          ((measurable_one.indicator (hW_closed n).measurableSet).comp measurable_snd).mul
            ((measurable_one.indicator (hW_closed n).measurableSet).comp
              (measurable_snd.inv.mul measurable_fst))
        have hF_int : Integrable F ((haarProb Circle).prod (haarProb Circle)) :=
          (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable
            (.of_forall fun p ↦ by
              dsimp only [F]
              by_cases h1 : p.2 ∈ W n <;> by_cases h2 : p.2⁻¹ * p.1 ∈ W n <;>
                simp [u, h1, h2])
        have hlhs : (∫ z : Circle, ψ z ∂haarProb Circle) =
            ∫ z : Circle, ∫ y : Circle, F (z, y) ∂haarProb Circle ∂haarProb Circle :=
          integral_congr_ae (.of_forall fun z ↦ groupConvReal_apply (haarProb Circle) u u z)
        rw [hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]
        have hinner : ∀ y : Circle,
            (∫ z : Circle, F (z, y) ∂haarProb Circle) =
              u y * (haarProb Circle).real (W n) := fun y ↦ by
          dsimp only [F]; rw [integral_const_mul, integral_mul_left_eq_self u y⁻¹]
          change u y * ∫ z : Circle, (W n).indicator (fun _ ↦ (1 : ℝ)) z ∂haarProb Circle = _
          rw [integral_indicator_const _ (hW_closed n).measurableSet, smul_eq_mul, mul_one]
        simp_rw [hinner]; rw [integral_mul_const]
        change (∫ y : Circle, (W n).indicator (fun _ ↦ (1 : ℝ)) y ∂haarProb Circle) * _ = _
        rw [integral_indicator_const _ (hW_closed n).measurableSet, smul_eq_mul, mul_one, sq]
      let τ : Circle → ℝ := ((haarProb Circle).real (W n))⁻¹ • ψ
      have hτ_nonneg : ∀ z : Circle, 0 ≤ τ z := fun z ↦
        mul_nonneg (inv_nonneg.mpr (hW_pos n).le) (hψ_nonneg z)
      have hτ1 : τ 1 = 1 := by
        dsimp only [τ]; rw [Pi.smul_apply, smul_eq_mul, hψ1, inv_mul_cancel₀ (hW_pos n).ne']
      let fn : G → ℝ := fun p ↦ krawtchouk5 p.1 * τ p.2
      have hfn_cont : Continuous fn :=
        ((continuous_of_discreteTopology (f := krawtchouk5)).comp continuous_fst).mul
          ((continuous_const.mul hψ_auto.1).comp continuous_snd)
      have hfn_pd : IsRealPositiveDefinite fn :=
        (hpd_comp krawtchouk5_isRealPD (MonoidHom.fst _ _)).mul
          (hpd_comp (hψ_auto.2.smul_of_nonneg (inv_nonneg.mpr (hW_pos n).le)) (MonoidHom.snd _ _))
      refine ⟨fn, ?_, ?_⟩
      · rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
        refine ⟨⟨⟨hfn_cont, hfn_pd, TauCeti.isBiInvariant_bot fn⟩,
          by simp [fn, (krawtchouk5_vals 1).1, hτ1]⟩, ?_, ?_⟩
        · have hsub_closed : IsClosed ({x : Fin 5 → ℤˣ | hammingWt5 x ≤ 2} ×ˢ tsupport ψ) :=
            (isClosed_discrete _).prod (isClosed_tsupport ψ)
          refine (closure_minimal (fun p hp ↦ ?_) hsub_closed).trans fun _ ⟨h1, h2⟩ ↦
            ⟨h1, (hψ_tsupp h2).le⟩
          refine ⟨?_, ?_⟩
          · by_contra hwt; apply hp
            rw [posPartFun_apply, max_eq_right_iff]
            have hge3 : 3 ≤ hammingWt5 p.1 := by simp only [mem_ofPred_eq] at hwt; omega
            exact mul_nonpos_of_nonpos_of_nonneg
              ((krawtchouk5_vals p.1).2.2 hge3) (hτ_nonneg p.2)
          · by_contra hnot; apply hp
            have h0 : ψ p.2 = 0 := image_eq_zero_of_notMem_tsupport hnot
            simp [posPartFun_apply, fn, τ, h0]
        · have hsub_closed : IsClosed ((Set.univ : Set (Fin 5 → ℤˣ)) ×ˢ tsupport ψ) :=
            isClosed_univ.prod (isClosed_tsupport ψ)
          refine (closure_minimal (fun p hp ↦ ?_) hsub_closed).trans fun _ ⟨_, h2⟩ ↦ hψ_tsupp h2
          refine ⟨mem_univ _, ?_⟩
          by_contra hnot; apply hp
          have h0 : ψ p.2 = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [negPartFun_apply, fn, τ, h0]
      · rw [hμ_prod, integral_prod _
          (hfn_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        simp_rw [fn, integral_const_mul]
        change ∫ x : Fin 5 → ℤˣ, krawtchouk5 x *
            (∫ y : Circle, ((haarProb Circle).real (W n))⁻¹ * ψ y ∂haarProb Circle)
            ∂haarProb (Fin 5 → ℤˣ) = _
        simp_rw [integral_const_mul, hψ_int]
        rw [integral_mul_const, hhaar_fin5 krawtchouk5, krawtchouk5_sum]
        have hposW : (haarProb Circle).real (W n) ≠ 0 := (hW_pos n).ne'
        field_simp; ring
    have hbdd : BddAbove ((fun φ ↦ ∫ g, φ g ∂μ) ''
        F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV) :=
      ⟨1 / 16, by rintro _ ⟨f, hf, rfl⟩; exact hupper f hf⟩
    have hlim_W : Tendsto (fun n : ℕ ↦ (haarProb Circle).real (W n)) atTop (𝓝 (1 / 4)) := by
      have hm := MeasureTheory.tendsto_measure_iUnion_atTop (μ := haarProb Circle) hW_mono
      rw [hW_iUnion, haarProb_openOctantArc] at hm
      have htr := (ENNReal.tendsto_toReal (by norm_num : ((1 / 4 : ℝ≥0∞)) ≠ ⊤)).comp hm
      have h14 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
      rw [h14] at htr
      exact htr.congr fun n ↦ rfl
    have hlim_C : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (haarProb Circle).real (W n)) atTop
        (𝓝 (1 / 16)) := by
      have hc := hlim_W.const_mul (1 / 4 : ℝ)
      rwa [show (1 / 4 : ℝ) * (1 / 4) = 1 / 16 by norm_num] at hc
    refine le_of_tendsto' hlim_C fun n ↦ ?_
    obtain ⟨fn, hfn, hfn_int⟩ := hfn_mem_and_int n
    rw [← hfn_int, C_GK_def]
    exact le_csSup hbdd ⟨fn, hfn, rfl⟩
  have hC_eq : C_GK μ (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV = 1 / 16 := by
    refine le_antisymm ?_ hlower
    rw [C_GK_def]
    obtain ⟨_, h2, h3, _, _, _, _, _, _⟩ := nonvacuous_theorem11_without_isClosed_V
    obtain ⟨φ₀, hφ₀, _, _, _⟩ :=
      exists_nonneg_hasCompactSupport_mem_F_GK μ (⊥ : Subgroup G) h3 h2 nonClosedCounterV
    refine csSup_le ⟨∫ g, φ₀ g ∂μ, φ₀, hφ₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; exact hupper f hf
  refine ⟨hC_eq, ?_⟩
  rw [hC_eq]
  rintro ⟨f₀, hf₀_mem, hf₀_int⟩
  let f : G → ℝ := fun p ↦
    (1 / 120 : ℝ) * ∑ σ : Equiv.Perm (Fin 5), f₀ (p.1 ∘ σ, p.2)
  obtain ⟨hP1₀, hU₀, hV₀⟩ := mem_F_GK_iff.mp hf₀_mem
  obtain ⟨hP₀, h1₀⟩ := mem_P1_GK_iff.mp hP1₀
  obtain ⟨hf₀_cont, hf₀_pd, _⟩ := mem_P_GK_iff.mp hP₀
  have hwt_perm : ∀ (x : Fin 5 → ℤˣ) (σ : Equiv.Perm (Fin 5)),
      hammingWt5 (x ∘ σ) = hammingWt5 x := fun x σ ↦ by
    dsimp only [hammingWt5]
    refine Finset.card_bij (fun i _ ↦ σ i)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩
  have hf_cont : Continuous f :=
    continuous_const.mul (hcont_sum (g := fun (σ : Equiv.Perm (Fin 5)) (p : G) ↦ f₀ (p.1 ∘ σ, p.2))
      fun σ _ ↦ hf₀_cont.comp
        (((continuous_of_discreteTopology (f := fun x : Fin 5 → ℤˣ ↦ x ∘ σ)).comp
          continuous_fst).prodMk continuous_snd))
  have hf_pd : IsRealPositiveDefinite f := by
    rw [isRealPositiveDefinite_iff]
    have heq : (fun p : G ↦ (f p : ℂ)) =
        ∑ σ : Equiv.Perm (Fin 5), (1 / 120 : ℝ) • fun p : G ↦ (f₀ (p.1 ∘ σ, p.2) : ℂ) := by
      ext p; simp [f, Complex.real_smul, Finset.mul_sum]
    rw [heq]
    refine Group.IsPositiveType.sum Finset.univ fun σ _ ↦ ?_
    let homσ : G →* G :=
      { toFun := fun p ↦ (p.1 ∘ σ, p.2)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    exact (isRealPositiveDefinite_iff.mp (hpd_comp hf₀_pd homσ)).smul_of_nonneg (by positivity)
  have hcard_perm : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hf_mem : f ∈ F_GK (⊥ : Subgroup G) nonClosedCounterU nonClosedCounterV := by
    rw [mem_F_GK_iff, mem_P1_GK_iff, mem_P_GK_iff]
    refine ⟨⟨⟨hf_cont, hf_pd, TauCeti.isBiInvariant_bot f⟩, by
      dsimp only [f]
      have h1_each : ∀ σ : Equiv.Perm (Fin 5),
          f₀ ((1 : G).1 ∘ σ, (1 : G).2) = 1 := fun _ ↦ h1₀
      simp_rw [h1_each, Finset.sum_const, Finset.card_univ, hcard_perm]
      norm_num⟩, ?_, ?_⟩
    · refine closure_minimal (fun p hp ↦ ?_) nonvacuous_theorem11_without_isClosed_V.1
      by_contra hpU; apply hp
      rw [posPartFun_apply, max_eq_right_iff]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun σ _ ↦ ?_)
      have hnot : (p.1 ∘ σ, p.2) ∉ nonClosedCounterU := fun hm ↦ by
        have hwt_le : hammingWt5 p.1 ≤ 2 := by
          have h := hm.1; rwa [hwt_perm p.1 σ] at h
        exact hpU ⟨hwt_le, hm.2⟩
      have h0 : posPartFun f₀ (p.1 ∘ σ, p.2) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hU₀ hm)
      rwa [posPartFun_apply, max_eq_right_iff] at h0
    · let K_supp : Set G := ⋃ σ : Equiv.Perm (Fin 5),
        (fun p : G ↦ (p.1 ∘ σ, p.2)) ⁻¹' tsupport (negPartFun f₀)
      have hK_closed : IsClosed K_supp :=
        isClosed_iUnion_of_finite fun σ ↦ (isClosed_tsupport _).preimage
          (((continuous_of_discreteTopology (f := fun x : Fin 5 → ℤˣ ↦ x ∘ σ)).comp
            continuous_fst).prodMk continuous_snd)
      have hK_sub : K_supp ⊆ nonClosedCounterV := by
        rintro p hp; obtain ⟨σ, hσ⟩ := mem_iUnion.mp hp
        have hmemV : (p.1 ∘ σ, p.2) ∈ nonClosedCounterV := hV₀ hσ
        exact hmemV
      refine (closure_minimal (fun p hp ↦ ?_) hK_closed).trans hK_sub
      by_contra hpK; apply hp
      rw [negPartFun_apply, max_eq_right_iff, neg_nonpos]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ ?_)
      have hnot : (p.1 ∘ σ, p.2) ∉ tsupport (negPartFun f₀) := fun hm ↦
        hpK (mem_iUnion.mpr ⟨σ, hm⟩)
      have h0 := image_eq_zero_of_notMem_tsupport hnot
      rwa [negPartFun_apply, max_eq_right_iff, neg_nonpos] at h0
  have hf_wt_inv : ∀ (x y : Fin 5 → ℤˣ) (w : Circle), hammingWt5 x = hammingWt5 y →
      f (x, w) = f (y, w) := fun x y w hwt ↦ by
    obtain ⟨τ, rfl⟩ := exists_perm_of_hammingWt5_eq hwt
    dsimp only [f]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
    exact Finset.sum_congr rfl fun σ _ ↦ rfl
  have hf_int_val : ∫ g, f g ∂μ = 1 / 16 := by
    have hperm_int : ∀ σ : Equiv.Perm (Fin 5), ∫ g, f₀ (g.1 ∘ σ, g.2) ∂μ = ∫ g, f₀ g ∂μ :=
      fun σ ↦ by
        rw [hμ_prod, integral_prod_symm (fun g : G ↦ f₀ (g.1 ∘ σ, g.2))
            ((hf₀_cont.comp (((continuous_of_discreteTopology
              (f := fun x : Fin 5 → ℤˣ ↦ x ∘ σ)).comp continuous_fst).prodMk
              continuous_snd)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)),
          integral_prod_symm f₀
            (hf₀_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        rw [hhaar_fin5, hhaar_fin5]
        congr 1
        let eσ : (Fin 5 → ℤˣ) ≃ (Fin 5 → ℤˣ) :=
          { toFun := fun x ↦ x ∘ σ
            invFun := fun x ↦ x ∘ σ.symm
            left_inv := fun x ↦ by ext i; simp
            right_inv := fun x ↦ by ext i; simp }
        exact Equiv.sum_comp eσ (fun x ↦ f₀ (x, w))
    change ∫ g, (1 / 120 : ℝ) * (∑ σ : Equiv.Perm (Fin 5), f₀ (g.1 ∘ σ, g.2)) ∂μ = 1 / 16
    have hint_σ (σ : Equiv.Perm (Fin 5)) :
        Integrable (fun g : G ↦ f₀ (g.1 ∘ σ, g.2)) μ :=
      (hf₀_cont.comp (((continuous_of_discreteTopology
        (f := fun x : Fin 5 → ℤˣ ↦ x ∘ σ)).comp continuous_fst).prodMk
        continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_σ σ]
    simp_rw [hperm_int, hf₀_int, Finset.sum_const, Finset.card_univ, hcard_perm]
    norm_num
  let a_slice : Finset (Fin 5) → Circle → ℝ := fun S w ↦
    (1 / 32 : ℝ) * ∑ x : Fin 5 → ℤˣ, (char5 S x).re * f (x, w)
  have ha_pd (S : Finset (Fin 5)) : IsRealPositiveDefinite (a_slice S) := hchar_slice_pd hf_pd S
  let A₀ : Circle → ℝ := a_slice ∅
  obtain ⟨hA₀_cont, _, hA₀_neg, hint_f_A₀⟩ := hslice0_props hf_mem
  have hA₀_int : ∫ w : Circle, A₀ w ∂haarProb Circle = 1 / 16 := hint_f_A₀.symm.trans hf_int_val
  have hrot := circlePD_four_rot_le hA₀_cont (ha_pd ∅) hA₀_neg
  have hA₀1_ge : 1 / 4 ≤ A₀ 1 := by
    have hr2 := hrot.2
    change ∫ w : Circle, A₀ w ∂haarProb Circle ≤ (1 / 4 : ℝ) * A₀ 1 at hr2
    linarith
  have hc_le := hcode_decomp hf_mem
  have ha1_nn (S : Finset (Fin 5)) : 0 ≤ a_slice S 1 := (ha_pd S).nonneg_one
  have hsub4_le :
      4 * (a_slice ∅ 1 + a_slice {0, 1} 1 + a_slice {0, 2, 3} 1 + a_slice {0, 1, 3, 4} 1) ≤ 1 := by
    let T4 : Finset (Finset (Fin 5)) := {∅, {0, 1}, {0, 2, 3}, {0, 1, 3, 4}}
    have hsum_T4 := Finset.sum_le_univ_sum_of_nonneg (s := T4)
      (f := fun S : Finset (Fin 5) ↦
        if Even (S ∩ {0, 1, 2}).card ∧ Even (S ∩ {2, 3, 4}).card then a_slice S 1 else 0)
      fun S ↦ by split_ifs; exacts [ha1_nn S, le_rfl]
    have hd1 : (∅ : Finset (Fin 5)) ∉ ({({0, 1} : Finset (Fin 5)), {0, 2, 3}, {0, 1, 3, 4}} :
        Finset (Finset (Fin 5))) := by decide
    have hd2 : ({0, 1} : Finset (Fin 5)) ∉ ({({0, 2, 3} : Finset (Fin 5)), {0, 1, 3, 4}} :
        Finset (Finset (Fin 5))) := by decide
    have hd3 : ({0, 2, 3} : Finset (Fin 5)) ∉ ({({0, 1, 3, 4} : Finset (Fin 5))} :
        Finset (Finset (Fin 5))) := by decide
    have he0 : Even ((∅ : Finset (Fin 5)) ∩ {0, 1, 2}).card ∧
        Even ((∅ : Finset (Fin 5)) ∩ {2, 3, 4}).card := by decide
    have he2 : Even (({0, 1} : Finset (Fin 5)) ∩ {0, 1, 2}).card ∧
        Even (({0, 1} : Finset (Fin 5)) ∩ {2, 3, 4}).card := by decide
    have he3 : Even (({0, 2, 3} : Finset (Fin 5)) ∩ {0, 1, 2}).card ∧
        Even (({0, 2, 3} : Finset (Fin 5)) ∩ {2, 3, 4}).card := by decide
    have he4 : Even (({0, 1, 3, 4} : Finset (Fin 5)) ∩ {0, 1, 2}).card ∧
        Even (({0, 1, 3, 4} : Finset (Fin 5)) ∩ {2, 3, 4}).card := by decide
    simp only [T4, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_singleton, he0, he2, he3, he4, and_self, ↓reduceIte] at hsum_T4
    linarith
  have hA₀1_eq : A₀ 1 = 1 / 4 := by
    linarith [ha1_nn {0, 1}, ha1_nn {0, 2, 3}, ha1_nn {0, 1, 3, 4}]
  have ha2_zero : a_slice {0, 1} = 0 :=
    (ha_pd {0, 1}).eq_zero_of_apply_one_eq_zero
      (by linarith [ha1_nn {0, 1}, ha1_nn {0, 2, 3}, ha1_nn {0, 1, 3, 4}])
  have ha3_zero : a_slice {0, 2, 3} = 0 :=
    (ha_pd {0, 2, 3}).eq_zero_of_apply_one_eq_zero
      (by linarith [ha1_nn {0, 1}, ha1_nn {0, 2, 3}, ha1_nn {0, 1, 3, 4}])
  have ha4_zero : a_slice {0, 1, 3, 4} = 0 :=
    (ha_pd {0, 1, 3, 4}).eq_zero_of_apply_one_eq_zero
      (by linarith [ha1_nn {0, 1}, ha1_nn {0, 2, 3}, ha1_nn {0, 1, 3, 4}])
  let O_neg : Set Circle := ⋂ x : Fin 5 → ℤˣ,
    (fun w : Circle ↦ (x, w)) ⁻¹' (tsupport (negPartFun f))ᶜ
  have hO_open : IsOpen O_neg :=
    isOpen_iInter_of_finite fun x ↦
      (isClosed_tsupport _).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
  have hi3_O : circleI ^ 3 ∈ O_neg := by
    rw [mem_iInter]; intro x hm
    have hV_mem : 0 < ((circleI ^ 3 : Circle) : ℂ).re := (mem_F_GK_iff.mp hf_mem).2.2 hm
    rw [coe_circleI_pow_three] at hV_mem; simp at hV_mem
  have hA₀_zero_on_O : ∀ w ∈ O_neg, A₀ w = 0 := fun w hw ↦ by
    let v : Fin 6 → ℝ := fun k ↦ f (wtRep k, w)
    have hfv (x : Fin 5 → ℤˣ) :
        f (x, w) = v ⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩ :=
      hf_wt_inv x _ w (by
        simpa using (hammingWt5_wtRep ⟨hammingWt5 x, by have := hammingWt5_le_five x; omega⟩).symm)
    have hv_nonneg (k : Fin 6) : 0 ≤ v k := by
      have h0 := image_eq_zero_of_notMem_tsupport (mem_iInter.mp hw (wtRep k))
      rwa [negPartFun_apply, max_eq_right_iff, neg_nonpos] at h0
    have hv_hi (k : Fin 6) (hk : 3 ≤ k.1) : v k = 0 := by
      refine le_antisymm ?_ (hv_nonneg k)
      have hnotU : (wtRep k, w) ∉ nonClosedCounterU := fun h ↦ by
        have hle : hammingWt5 (wtRep k) ≤ 2 := h.1
        have hwtk := hammingWt5_wtRep k; omega
      have hp0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hnotU ((mem_F_GK_iff.mp hf_mem).2.1 hm)
      rwa [posPartFun_apply, max_eq_right_iff] at hp0
    have hv3 : v 3 = 0 := hv_hi 3 (by decide)
    have hv4 : v 4 = 0 := hv_hi 4 (by decide)
    obtain ⟨hid2, hid3, hid4⟩ := char5_wt_sum_identities v
    have eq2 : v 0 + v 1 - 2 * v 2 - 2 * v 3 + v 4 + v 5 = 0 := by
      have hz := congr_fun ha2_zero w; dsimp only [a_slice, Pi.zero_apply] at hz
      simp_rw [hfv] at hz; linarith
    have eq3 : v 0 - v 1 - 2 * v 2 + 2 * v 3 + v 4 - v 5 = 0 := by
      have hz := congr_fun ha3_zero w; dsimp only [a_slice, Pi.zero_apply] at hz
      simp_rw [hfv] at hz; linarith
    have eq4 : v 0 - 3 * v 1 + 2 * v 2 + 2 * v 3 - 3 * v 4 + v 5 = 0 := by
      have hz := congr_fun ha4_zero w; dsimp only [a_slice, Pi.zero_apply] at hz
      simp_rw [hfv] at hz; linarith
    have hv_all0 (k : Fin 6) : v k = 0 := by
      have h2 := hv_nonneg 2
      have h5 := hv_nonneg 5
      have hv0 : v 0 = 0 := by linarith
      have hv1 : v 1 = 0 := by linarith
      have hv2 : v 2 = 0 := by linarith
      have hv5 : v 5 = 0 := by linarith
      fin_cases k
      exacts [hv0, hv1, hv2, hv3, hv4, hv5]
    dsimp only [A₀, a_slice]; simp_rw [hfv, hv_all0]; simp
  let g_gap : Circle → ℝ := fun w ↦
    A₀ 1 - (A₀ w + A₀ (circleI * w) + A₀ (circleI ^ 2 * w) + A₀ (circleI ^ 3 * w))
  have hgap_cont : Continuous g_gap :=
    continuous_const.sub ((((hA₀_cont.add (hA₀_cont.comp (continuous_const_mul _))).add
      (hA₀_cont.comp (continuous_const_mul _))).add
      (hA₀_cont.comp (continuous_const_mul _))))
  have hgap_nonneg : ∀ w : Circle, 0 ≤ g_gap w := fun w ↦ sub_nonneg.mpr (hrot.1 w)
  have hgap_int0 : ∫ w : Circle, g_gap w ∂haarProb Circle = 0 := by
    have hint (g : Circle → ℝ) (hg : Continuous g) : Integrable g (haarProb Circle) :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc0 : Continuous A₀ := hA₀_cont
    have hc1 : Continuous fun w ↦ A₀ (circleI * w) := hA₀_cont.comp (continuous_const_mul _)
    have hc2 : Continuous fun w ↦ A₀ (circleI ^ 2 * w) := hA₀_cont.comp (continuous_const_mul _)
    have hc3 : Continuous fun w ↦ A₀ (circleI ^ 3 * w) := hA₀_cont.comp (continuous_const_mul _)
    have hc01 : Continuous fun w ↦ A₀ w + A₀ (circleI * w) := hc0.add hc1
    have hc012 : Continuous fun w ↦ A₀ w + A₀ (circleI * w) + A₀ (circleI ^ 2 * w) := hc01.add hc2
    have hc0123 : Continuous fun w ↦
        A₀ w + A₀ (circleI * w) + A₀ (circleI ^ 2 * w) + A₀ (circleI ^ 3 * w) := hc012.add hc3
    dsimp only [g_gap]
    rw [integral_sub (integrable_const _) (hint _ hc0123),
      integral_const, probReal_univ, one_smul,
      integral_add (hint _ hc012) (hint _ hc3),
      integral_add (hint _ hc01) (hint _ hc2), integral_add (hint _ hc0) (hint _ hc1),
      integral_mul_left_eq_self A₀ circleI, integral_mul_left_eq_self A₀ (circleI ^ 2),
      integral_mul_left_eq_self A₀ (circleI ^ 3), hA₀1_eq, hA₀_int]
    ring
  have hgap_zero (w₀ : Circle) : g_gap w₀ = 0 := by
    refine le_antisymm ?_ (hgap_nonneg w₀)
    by_contra hpos_not
    have hint_pos : 0 < ∫ w : Circle, g_gap w ∂haarProb Circle :=
      hgap_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (HasCompactSupport.of_compactSpace _) hgap_nonneg (lt_of_not_ge hpos_not).ne'
    linarith
  have hlim_i3 : Tendsto (fun n : ℕ ↦ circleI ^ 3 * cayleyCircle ((n + 2 : ℝ)⁻¹)) atTop
      (𝓝 (circleI ^ 3)) := by simpa using tendsto_cayleyCircle_inv.const_mul (circleI ^ 3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_i3.eventually (hO_open.mem_nhds hi3_O))
  let tN : ℝ := ((N : ℝ) + 2)⁻¹
  have htN_pos : 0 < tN := by positivity
  have htN_lt : tN < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let wN : Circle := cayleyCircle tN
  have hwN_re : 0 < (wN : ℂ).re := by
    change 0 < (1 - tN ^ 2) / (1 + tN ^ 2)
    have hsq : tN ^ 2 < 1 := by
      simpa [sq] using mul_lt_mul'' htN_lt htN_lt htN_pos.le htN_pos.le
    exact div_pos (sub_pos.mpr hsq) (by positivity)
  have hwN_im : 0 < (wN : ℂ).im := by
    change 0 < 2 * tN / (1 + tN ^ 2)
    positivity
  have hi1_wN : A₀ (circleI * wN) = 0 :=
    hA₀_neg _ (by rw [Circle.coe_mul, coe_circleI, Complex.mul_re]; simp [hwN_im])
  have hi2_wN : A₀ (circleI ^ 2 * wN) = 0 :=
    hA₀_neg _ (by rw [Circle.coe_mul, coe_circleI_pow_two, Complex.mul_re]; simp [hwN_re])
  have hi3_wN : A₀ (circleI ^ 3 * wN) = 0 := hA₀_zero_on_O _ (hN N le_rfl)
  have hA₀_wN : A₀ wN = 1 / 4 := by
    have hg0 := hgap_zero wN
    dsimp only [g_gap] at hg0
    rw [hA₀1_eq, hi1_wN, hi2_wN, hi3_wN, add_zero, add_zero, add_zero] at hg0
    exact (sub_eq_zero.mp hg0).symm
  let ψ_norm : Circle → ℝ := (4 : ℝ) • A₀
  have hψ_norm_pd : IsRealPositiveDefinite ψ_norm := (ha_pd ∅).smul_of_nonneg (by positivity)
  obtain ⟨k, hk_neg⟩ := cayley_pow_exists_re_neg htN_pos htN_lt
  have hψ1 : ψ_norm 1 = 1 := by change 4 * A₀ 1 = 1; rw [hA₀1_eq]; norm_num
  have hψw : ψ_norm wN = 1 := by change 4 * A₀ wN = 1; rw [hA₀_wN]; norm_num
  have hpow1 : ψ_norm (wN ^ k) = 1 := gns_eq_one_pow hψ_norm_pd hψ1 hψw k
  have hpow0 : A₀ (wN ^ k) = 0 := hA₀_neg (wN ^ k) hk_neg
  change 4 * A₀ (wN ^ k) = 1 at hpow1
  rw [hpow0] at hpow1
  norm_num at hpow1

end Papers.arxiv_2511_13908
