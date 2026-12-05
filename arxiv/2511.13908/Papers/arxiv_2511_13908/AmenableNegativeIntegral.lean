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

public import Papers.arxiv_2511_13908.ExtremalExistence
public import TauCeti.GroupTheory.Amenable.Abelian
public import TauCeti.GroupTheory.Amenable.Discrete
public import TauCeti.GroupTheory.Amenable.Extension

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Non-Unimodular Amenable Negative-Integral Witness (`main.tex:499, 554`)

This module formalizes the dyadic affine group `DyadicAffReal` (`ℤ ⋉ ℝ` with multiplication
`(n, b) * (m, c) = (n + m, b + 2^n * c)`), a second-countable `σ`-compact locally compact
Hausdorff amenable topological group, and constructs a continuous compactly supported (hence `L¹`)
normalized positive definite function `f ∈ P1_GK DyadicAffReal ⊥` whose left Haar integral is
strictly negative (`∫ x, f x ∂μ < 0`).

This documents that Pier's Theorem 8.9(ii'), cited in `main.tex:499` and `main.tex:554`, requires
unimodularity when stated for raw left Haar measure (whereas `Ksigmacompactcase` in
`ExtremalSigmaCompact.lean` avoids Pier's inequality altogether via `0 < C_GK`).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped CompactlySupported Pointwise

namespace Papers.arxiv_2511_13908

/-- The dyadic affine group `ℤ ⋉ ℝ` with multiplication `(n, b) * (m, c) = (n + m, b + 2^n * c)`,
a second-countable `σ`-compact locally compact Hausdorff amenable non-unimodular group. -/
@[ext]
structure DyadicAffReal where
  /-- Dyadic scaling exponent `n ∈ ℤ`. -/
  exp : ℤ
  /-- Translation component `b ∈ ℝ`. -/
  shift : ℝ

/-- Underlying product equivalence `DyadicAffReal ≃ ℤ × ℝ`. -/
def dyadicAffEquiv : DyadicAffReal ≃ ℤ × ℝ where
  toFun x := (x.exp, x.shift)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance instGroupDyadicAffReal : Group DyadicAffReal where
  one := ⟨0, 0⟩
  mul x y := ⟨x.exp + y.exp, x.shift + (2 : ℝ) ^ x.exp * y.shift⟩
  inv x := ⟨-x.exp, -((2 : ℝ) ^ (-x.exp) * x.shift)⟩
  mul_assoc x y z := by
    ext
    · exact add_assoc x.exp y.exp z.exp
    · change x.shift + (2 : ℝ) ^ x.exp * y.shift + (2 : ℝ) ^ (x.exp + y.exp) * z.shift =
        x.shift + (2 : ℝ) ^ x.exp * (y.shift + (2 : ℝ) ^ y.exp * z.shift)
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  one_mul x := by
    ext
    · exact zero_add x.exp
    · change (0 : ℝ) + (2 : ℝ) ^ (0 : ℤ) * x.shift = x.shift
      ring
  mul_one x := by
    ext
    · exact add_zero x.exp
    · change x.shift + (2 : ℝ) ^ x.exp * 0 = x.shift
      ring
  inv_mul_cancel x := by
    ext
    · exact neg_add_cancel x.exp
    · change -((2 : ℝ) ^ (-x.exp) * x.shift) + (2 : ℝ) ^ (-x.exp) * x.shift = 0
      ring

@[simp]
theorem dyadicAffReal_one_exp : (1 : DyadicAffReal).exp = 0 := rfl

@[simp]
theorem dyadicAffReal_one_shift : (1 : DyadicAffReal).shift = 0 := rfl

@[simp]
theorem dyadicAffReal_mul_exp (x y : DyadicAffReal) : (x * y).exp = x.exp + y.exp := rfl

@[simp]
theorem dyadicAffReal_mul_shift (x y : DyadicAffReal) :
    (x * y).shift = x.shift + (2 : ℝ) ^ x.exp * y.shift := rfl

@[simp]
theorem dyadicAffReal_inv_exp (x : DyadicAffReal) : x⁻¹.exp = -x.exp := rfl

@[simp]
theorem dyadicAffReal_inv_shift (x : DyadicAffReal) :
    x⁻¹.shift = -((2 : ℝ) ^ (-x.exp) * x.shift) := rfl

instance instTopologicalSpaceDyadicAffReal : TopologicalSpace DyadicAffReal :=
  TopologicalSpace.induced dyadicAffEquiv inferInstance

/-- Canonical homeomorphism `DyadicAffReal ≃ₜ ℤ × ℝ`. -/
def dyadicAffHomeomorph : DyadicAffReal ≃ₜ ℤ × ℝ where
  toEquiv := dyadicAffEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instT2SpaceDyadicAffReal : T2Space DyadicAffReal :=
  dyadicAffHomeomorph.isEmbedding.t2Space

instance instLocallyCompactSpaceDyadicAffReal : LocallyCompactSpace DyadicAffReal :=
  dyadicAffHomeomorph.isClosedEmbedding.locallyCompactSpace

instance instSigmaCompactSpaceDyadicAffReal : SigmaCompactSpace DyadicAffReal := by
  obtain ⟨K, hKc, hKu⟩ := SigmaCompactSpace.exists_compact_covering (X := ℤ × ℝ)
  refine ⟨⟨fun n ↦ dyadicAffHomeomorph.symm '' K n,
    fun n ↦ (hKc n).image dyadicAffHomeomorph.symm.continuous, ?_⟩⟩
  rw [← image_iUnion, hKu, image_univ]
  exact dyadicAffHomeomorph.symm.surjective.range_eq

instance instSecondCountableTopologyDyadicAffReal : SecondCountableTopology DyadicAffReal :=
  TopologicalSpace.secondCountableTopology_induced DyadicAffReal (ℤ × ℝ) dyadicAffEquiv

instance instIsTopologicalGroupDyadicAffReal : IsTopologicalGroup DyadicAffReal where
  continuous_mul := by
    refine continuous_induced_rng.mpr ?_
    have hcont_exp : Continuous fun p : DyadicAffReal × DyadicAffReal ↦ p.1.exp :=
      continuous_fst.comp (dyadicAffHomeomorph.continuous.comp continuous_fst)
    have hcont_yexp : Continuous fun p : DyadicAffReal × DyadicAffReal ↦ p.2.exp :=
      continuous_fst.comp (dyadicAffHomeomorph.continuous.comp continuous_snd)
    have hcont_xsh : Continuous fun p : DyadicAffReal × DyadicAffReal ↦ p.1.shift :=
      continuous_snd.comp (dyadicAffHomeomorph.continuous.comp continuous_fst)
    have hcont_ysh : Continuous fun p : DyadicAffReal × DyadicAffReal ↦ p.2.shift :=
      continuous_snd.comp (dyadicAffHomeomorph.continuous.comp continuous_snd)
    have hzpow : Continuous fun n : ℤ ↦ (2 : ℝ) ^ n := continuous_of_discreteTopology
    exact (hcont_exp.add hcont_yexp).prodMk (hcont_xsh.add ((hzpow.comp hcont_exp).mul hcont_ysh))
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    have hcont_exp : Continuous fun x : DyadicAffReal ↦ x.exp :=
      continuous_fst.comp dyadicAffHomeomorph.continuous
    have hcont_sh : Continuous fun x : DyadicAffReal ↦ x.shift :=
      continuous_snd.comp dyadicAffHomeomorph.continuous
    have hzpow : Continuous fun n : ℤ ↦ (2 : ℝ) ^ (-n) := continuous_of_discreteTopology
    exact hcont_exp.neg.prodMk (((hzpow.comp hcont_exp).mul hcont_sh).neg)

instance instMeasurableSpaceDyadicAffReal : MeasurableSpace DyadicAffReal :=
  borel DyadicAffReal

instance instBorelSpaceDyadicAffReal : BorelSpace DyadicAffReal := ⟨rfl⟩

private def DiscReal : Type := Multiplicative ℝ

private instance : CommGroup DiscReal := inferInstanceAs (CommGroup (Multiplicative ℝ))

private instance : TopologicalSpace DiscReal := ⊥

private instance : DiscreteTopology DiscReal := ⟨rfl⟩

private instance : IsTopologicalGroup DiscReal where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private def DiscInt : Type := Multiplicative ℤ

private instance : CommGroup DiscInt := inferInstanceAs (CommGroup (Multiplicative ℤ))

private instance : TopologicalSpace DiscInt := ⊥

private instance : DiscreteTopology DiscInt := ⟨rfl⟩

private instance : IsTopologicalGroup DiscInt where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private def DiscDyadicAff : Type := DyadicAffReal

private instance : Group DiscDyadicAff := instGroupDyadicAffReal

private instance : TopologicalSpace DiscDyadicAff := ⊥

private instance : DiscreteTopology DiscDyadicAff := ⟨rfl⟩

private instance : IsTopologicalGroup DiscDyadicAff where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private theorem amenable_discDyadicAff : TauCeti.Amenable DiscDyadicAff := by
  let ψ : DiscReal →* DiscDyadicAff :=
    { toFun := fun b ↦ (⟨0, Multiplicative.toAdd (b : Multiplicative ℝ)⟩ : DyadicAffReal)
      map_one' := by
        change (⟨0, (0 : ℝ)⟩ : DyadicAffReal) = ⟨0, 0⟩
        rfl
      map_mul' := fun b c ↦ by
        change (⟨0, Multiplicative.toAdd (b : Multiplicative ℝ) +
            Multiplicative.toAdd (c : Multiplicative ℝ)⟩ : DyadicAffReal) =
          (⟨0, Multiplicative.toAdd (b : Multiplicative ℝ)⟩ : DyadicAffReal) *
            (⟨0, Multiplicative.toAdd (c : Multiplicative ℝ)⟩ : DyadicAffReal)
        ext
        · exact (zero_add 0).symm
        · change _ = Multiplicative.toAdd (b : Multiplicative ℝ) +
            (2 : ℝ) ^ (0 : ℤ) * Multiplicative.toAdd (c : Multiplicative ℝ)
          ring }
  let φ : DiscDyadicAff →* DiscInt :=
    { toFun := fun x ↦ (Multiplicative.ofAdd (x : DyadicAffReal).exp : Multiplicative ℤ)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  refine TauCeti.Amenable.of_ker_le_range ψ φ ?_
  intro x hx
  have hexp : (x : DyadicAffReal).exp = 0 := Multiplicative.ofAdd.injective hx
  refine ⟨(Multiplicative.ofAdd (x : DyadicAffReal).shift : Multiplicative ℝ), ?_⟩
  change (⟨0, (x : DyadicAffReal).shift⟩ : DyadicAffReal) = (x : DyadicAffReal)
  ext
  · exact hexp.symm
  · rfl

instance instAmenableDyadicAffReal : TauCeti.Amenable DyadicAffReal :=
  TauCeti.Amenable.of_discrete amenable_discDyadicAff

private def dyadicHat (t : ℝ) : ℝ := max (1 - |t|) 0

private lemma dyadicHat_continuous : Continuous dyadicHat :=
  (continuous_const.sub continuous_abs).max continuous_const

private lemma dyadicHat_nonneg (t : ℝ) : 0 ≤ dyadicHat t := le_max_right _ _

private lemma dyadicHat_neg (t : ℝ) : dyadicHat (-t) = dyadicHat t := by
  simp [dyadicHat]

private lemma dyadicHat_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : dyadicHat t = 0 :=
  max_eq_right (by linarith)

private lemma dyadicHat_refinement (t : ℝ) :
    dyadicHat t =
      (1 / 2 : ℝ) * dyadicHat (2 * t + 1) + dyadicHat (2 * t) +
        (1 / 2 : ℝ) * dyadicHat (2 * t - 1) := by
  dsimp only [dyadicHat]
  rcases le_total t (-1) with h1 | h1
  · have ha : |t| = -t := abs_of_nonpos (by linarith)
    have hb : |2 * t + 1| = -(2 * t + 1) := abs_of_nonpos (by linarith)
    have hc : |2 * t| = -(2 * t) := abs_of_nonpos (by linarith)
    have hd : |2 * t - 1| = -(2 * t - 1) := abs_of_nonpos (by linarith)
    rw [ha, hb, hc, hd, max_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_total t (-1 / 2) with h2 | h2
    · have ha : |t| = -t := abs_of_nonpos (by linarith)
      have hb : |2 * t + 1| = -(2 * t + 1) := abs_of_nonpos (by linarith)
      have hc : |2 * t| = -(2 * t) := abs_of_nonpos (by linarith)
      have hd : |2 * t - 1| = -(2 * t - 1) := abs_of_nonpos (by linarith)
      rw [ha, hb, hc, hd, max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_total t 0 with h3 | h3
      · have ha : |t| = -t := abs_of_nonpos h3
        have hb : |2 * t + 1| = 2 * t + 1 := abs_of_nonneg (by linarith)
        have hc : |2 * t| = -(2 * t) := abs_of_nonpos (by linarith)
        have hd : |2 * t - 1| = -(2 * t - 1) := abs_of_nonpos (by linarith)
        rw [ha, hb, hc, hd, max_eq_left (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_total t (1 / 2) with h4 | h4
        · have ha : |t| = t := abs_of_nonneg h3
          have hb : |2 * t + 1| = 2 * t + 1 := abs_of_nonneg (by linarith)
          have hc : |2 * t| = 2 * t := abs_of_nonneg (by linarith)
          have hd : |2 * t - 1| = -(2 * t - 1) := abs_of_nonpos (by linarith)
          rw [ha, hb, hc, hd, max_eq_left (by linarith), max_eq_right (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        · rcases le_total t 1 with h5 | h5
          · have ha : |t| = t := abs_of_nonneg (by linarith)
            have hb : |2 * t + 1| = 2 * t + 1 := abs_of_nonneg (by linarith)
            have hc : |2 * t| = 2 * t := abs_of_nonneg (by linarith)
            have hd : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
            rw [ha, hb, hc, hd, max_eq_left (by linarith), max_eq_right (by linarith),
              max_eq_right (by linarith), max_eq_left (by linarith)]
            ring
          · have ha : |t| = t := abs_of_nonneg (by linarith)
            have hb : |2 * t + 1| = 2 * t + 1 := abs_of_nonneg (by linarith)
            have hc : |2 * t| = 2 * t := abs_of_nonneg (by linarith)
            have hd : |2 * t - 1| = 2 * t - 1 := abs_of_nonneg (by linarith)
            rw [ha, hb, hc, hd, max_eq_right (by linarith), max_eq_right (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith)]
            ring

private def dyadicSlice0 (x : DyadicAffReal) : ℝ :=
  if x.exp = 0 then dyadicHat x.shift else 0

private lemma dyadicSlice0_continuous : Continuous dyadicSlice0 := by
  have hind : Continuous fun n : ℤ ↦ (if n = 0 then (1 : ℝ) else 0) :=
    continuous_of_discreteTopology
  have heq : dyadicSlice0 = fun x : DyadicAffReal ↦
      (if x.exp = 0 then (1 : ℝ) else 0) * dyadicHat x.shift := by
    ext x
    by_cases hx : x.exp = 0 <;> simp [dyadicSlice0, hx]
  rw [heq]
  exact (hind.comp (continuous_fst.comp dyadicAffHomeomorph.continuous)).mul
    (dyadicHat_continuous.comp (continuous_snd.comp dyadicAffHomeomorph.continuous))

private lemma dyadicSlice0_hasCompactSupport : HasCompactSupport dyadicSlice0 := by
  let K₀ : Set DyadicAffReal := dyadicAffHomeomorph.symm '' (({0} : Set ℤ) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK₀ : IsCompact K₀ :=
    (isCompact_singleton.prod isCompact_Icc).image dyadicAffHomeomorph.symm.continuous
  refine HasCompactSupport.of_support_subset_isCompact hK₀ fun x hx ↦ ?_
  by_cases hexp : x.exp = 0
  · have hlt : |x.shift| < 1 := by
      by_contra hge
      exact hx (by simp [dyadicSlice0, hexp, dyadicHat_eq_zero_of_one_le (not_lt.mp hge)])
    exact ⟨(0, x.shift), ⟨rfl, (abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩,
      by ext <;> simp [dyadicAffHomeomorph, dyadicAffEquiv, hexp]⟩
  · exact (hx (by simp [dyadicSlice0, hexp])).elim

private lemma dyadicSlice0_inv (x : DyadicAffReal) : dyadicSlice0 x⁻¹ = dyadicSlice0 x := by
  by_cases hx : x.exp = 0
  · simp [dyadicSlice0, hx, dyadicHat_neg]
  · have hx' : -x.exp ≠ 0 := neg_ne_zero.mpr hx
    simp [dyadicSlice0, hx, hx']

private lemma dyadicSlice0_of_exp_eq_zero {x : DyadicAffReal} (hx : x.exp = 0) :
    dyadicSlice0 x = dyadicHat x.shift := by
  simp [dyadicSlice0, hx]

private lemma dyadicSlice0_of_exp_ne_zero {x : DyadicAffReal} (hx : x.exp ≠ 0) :
    dyadicSlice0 x = 0 := by
  simp [dyadicSlice0, hx]

private lemma dyadicSlice0_shift_inv (z : DyadicAffReal) :
    dyadicSlice0 ((⟨1, 0⟩ : DyadicAffReal)⁻¹ * z⁻¹) =
      (1 / 2 : ℝ) * dyadicSlice0 (((⟨0, 1⟩ : DyadicAffReal) * ⟨1, 0⟩) * z) +
        dyadicSlice0 ((⟨1, 0⟩ : DyadicAffReal) * z) +
        (1 / 2 : ℝ) * dyadicSlice0 (((⟨0, -1⟩ : DyadicAffReal) * ⟨1, 0⟩) * z) := by
  have hlhs_exp : ((⟨1, 0⟩ : DyadicAffReal)⁻¹ * z⁻¹).exp = -(z.exp + 1) := by
    simp [add_comm]
  have hrhs_exp1 : (((⟨0, 1⟩ : DyadicAffReal) * ⟨1, 0⟩) * z).exp = z.exp + 1 := by
    simp [add_comm]
  have hrhs_exp2 : ((⟨1, 0⟩ : DyadicAffReal) * z).exp = z.exp + 1 := by
    simp [add_comm]
  have hrhs_exp3 : (((⟨0, -1⟩ : DyadicAffReal) * ⟨1, 0⟩) * z).exp = z.exp + 1 := by
    simp [add_comm]
  by_cases hz : z.exp = -1
  · have h0 : z.exp + 1 = 0 := by omega
    have h0' : -(z.exp + 1) = 0 := by omega
    have hlhs_sh : ((⟨1, 0⟩ : DyadicAffReal)⁻¹ * z⁻¹).shift = -z.shift := by
      simp [hz]
    have hsh1 : (((⟨0, 1⟩ : DyadicAffReal) * ⟨1, 0⟩) * z).shift = 2 * z.shift + 1 := by
      simp [mul_assoc]; ring
    have hsh2 : ((⟨1, 0⟩ : DyadicAffReal) * z).shift = 2 * z.shift := by
      simp
    have hsh3 : (((⟨0, -1⟩ : DyadicAffReal) * ⟨1, 0⟩) * z).shift = 2 * z.shift - 1 := by
      simp [mul_assoc]; ring
    rw [dyadicSlice0_of_exp_eq_zero (hlhs_exp.trans h0'),
      dyadicSlice0_of_exp_eq_zero (hrhs_exp1.trans h0),
      dyadicSlice0_of_exp_eq_zero (hrhs_exp2.trans h0),
      dyadicSlice0_of_exp_eq_zero (hrhs_exp3.trans h0),
      hlhs_sh, hsh1, hsh2, hsh3, dyadicHat_neg]
    exact dyadicHat_refinement z.shift
  · have hne : z.exp + 1 ≠ 0 := by omega
    have hne' : -(z.exp + 1) ≠ 0 := neg_ne_zero.mpr hne
    rw [dyadicSlice0_of_exp_ne_zero (hlhs_exp ▸ hne'),
      dyadicSlice0_of_exp_ne_zero (hrhs_exp1 ▸ hne),
      dyadicSlice0_of_exp_ne_zero (hrhs_exp2 ▸ hne),
      dyadicSlice0_of_exp_ne_zero (hrhs_exp3 ▸ hne)]
    ring

/-- Joint non-vacuity of the hypotheses of Pier's Theorem 8.9(ii') (`main.tex:499, 554`) on
`DyadicAffReal` with canonical Haar measure `Measure.haar`. -/
theorem nonvacuous_pier_8_9_hypotheses :
    TauCeti.Amenable DyadicAffReal ∧
      (Measure.haar : Measure DyadicAffReal).IsHaarMeasure ∧
      (Measure.haar : Measure DyadicAffReal).Regular ∧
      ∃ f ∈ P1_GK DyadicAffReal ⊥, Integrable f (Measure.haar : Measure DyadicAffReal) := by
  have hbi : IsBiInvariantSet (⊥ : Subgroup DyadicAffReal) Set.univ := by
    rw [isBiInvariantSet_def]
    exact fun _ _ _ _ ↦ trivial
  obtain ⟨f, hf, _, hf_supp, _⟩ :=
    exists_nonneg_hasCompactSupport_mem_F_GK (Measure.haar : Measure DyadicAffReal) ⊥
      Filter.univ_mem hbi Set.univ
  exact ⟨inferInstance, inferInstance, inferInstance, f, (mem_F_GK_iff.mp hf).1,
    (mem_P_GK_iff.mp (mem_P1_GK_iff.mp (mem_F_GK_iff.mp hf).1).1).1.integrable_of_hasCompactSupport
      hf_supp⟩

/-- **Counterexample to Pier Theorem 8.9(ii') without unimodularity (`main.tex:499, 554`)**: on the
`σ`-compact locally compact Hausdorff amenable group `DyadicAffReal`, for every left Haar measure
`μ`, there exists a continuous compactly supported (hence integrable) normalized positive definite
function `f ∈ P1_GK DyadicAffReal ⊥` with `∫ x, f x ∂μ < 0`. -/
theorem exists_integrable_P1_GK_integral_neg_amenable (μ : Measure DyadicAffReal)
    [μ.IsHaarMeasure] :
    ∃ f ∈ P1_GK DyadicAffReal ⊥, HasCompactSupport f ∧ Integrable f μ ∧ ∫ x, f x ∂μ < 0 := by
  let a : DyadicAffReal := ⟨1, 0⟩
  let h : DyadicAffReal → ℝ := fun x ↦ 3 * dyadicSlice0 x - 2 * dyadicSlice0 (a⁻¹ * x)
  have hh_cont : Continuous h :=
    (continuous_const.mul dyadicSlice0_continuous).sub
      (continuous_const.mul (dyadicSlice0_continuous.comp (continuous_const_mul a⁻¹)))
  have hh_supp : HasCompactSupport h := by
    have hshift_supp : HasCompactSupport (fun x : DyadicAffReal ↦ dyadicSlice0 (a⁻¹ * x)) :=
      dyadicSlice0_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a⁻¹)
    refine HasCompactSupport.of_support_subset_isCompact
      (dyadicSlice0_hasCompactSupport.union hshift_supp) fun x hx ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    exact hx (by
      change 3 * dyadicSlice0 x - 2 * dyadicSlice0 (a⁻¹ * x) = 0
      rw [image_eq_zero_of_notMem_tsupport hnot.1, image_eq_zero_of_notMem_tsupport hnot.2]
      ring)
  have hh_L2 : MemLp h 2 μ :=
    (memLp_two_iff_integrable_sq (hh_cont.aestronglyMeasurable (μ := μ))).mpr
      ((hh_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hh_supp fun _ hx ↦
          subset_tsupport h fun h0 ↦ hx (by simp [h0])))
  have he₀_int : Integrable dyadicSlice0 μ :=
    dyadicSlice0_continuous.integrable_of_hasCompactSupport dyadicSlice0_hasCompactSupport
  have hI₀_pos : 0 < ∫ x, dyadicSlice0 x ∂μ :=
    dyadicSlice0_continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      dyadicSlice0_hasCompactSupport
      (fun x ↦ by by_cases hx : x.exp = 0 <;> simp [dyadicSlice0, hx, dyadicHat_nonneg])
      (x := 1) (by simp [dyadicSlice0, dyadicHat])
  set I₀ := ∫ x, dyadicSlice0 x ∂μ
  have hint_h : ∫ x, h x ∂μ = I₀ := by
    have hshift_int : Integrable (fun x ↦ dyadicSlice0 (a⁻¹ * x)) μ :=
      (dyadicSlice0_continuous.comp (continuous_const_mul a⁻¹)).integrable_of_hasCompactSupport
        (dyadicSlice0_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a⁻¹))
    change ∫ x, (3 * dyadicSlice0 x - 2 * dyadicSlice0 (a⁻¹ * x)) ∂μ = I₀
    rw [integral_sub (he₀_int.const_mul 3) (hshift_int.const_mul 2), integral_const_mul,
      integral_const_mul, integral_mul_left_eq_self dyadicSlice0 a⁻¹]
    ring
  have hint_hinv : ∫ z, h z⁻¹ ∂μ = -I₀ := by
    have he₀_inv_int : Integrable (fun z ↦ dyadicSlice0 z⁻¹) μ := by
      simpa only [dyadicSlice0_inv] using he₀_int
    have hshift_inv_eq : (fun z ↦ dyadicSlice0 (a⁻¹ * z⁻¹)) =
        fun z ↦ (1 / 2 : ℝ) * dyadicSlice0 (((⟨0, 1⟩ : DyadicAffReal) * a) * z) +
          dyadicSlice0 (a * z) +
          (1 / 2 : ℝ) * dyadicSlice0 (((⟨0, -1⟩ : DyadicAffReal) * a) * z) :=
      funext dyadicSlice0_shift_inv
    have hterm1 : Integrable (fun z ↦ dyadicSlice0 (((⟨0, 1⟩ : DyadicAffReal) * a) * z)) μ :=
      (dyadicSlice0_continuous.comp (continuous_const_mul _)).integrable_of_hasCompactSupport
        (dyadicSlice0_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _))
    have hterm2 : Integrable (fun z ↦ dyadicSlice0 (a * z)) μ :=
      (dyadicSlice0_continuous.comp (continuous_const_mul _)).integrable_of_hasCompactSupport
        (dyadicSlice0_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _))
    have hterm3 : Integrable (fun z ↦ dyadicSlice0 (((⟨0, -1⟩ : DyadicAffReal) * a) * z)) μ :=
      (dyadicSlice0_continuous.comp (continuous_const_mul _)).integrable_of_hasCompactSupport
        (dyadicSlice0_hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft _))
    have hterm12 : Integrable (fun z ↦
        (1 / 2 : ℝ) * dyadicSlice0 (((⟨0, 1⟩ : DyadicAffReal) * a) * z) +
          dyadicSlice0 (a * z)) μ :=
      (hterm1.const_mul (1 / 2)).add hterm2
    have hshift_inv_int : Integrable (fun z ↦ dyadicSlice0 (a⁻¹ * z⁻¹)) μ := by
      rw [hshift_inv_eq]
      exact hterm12.add (hterm3.const_mul (1 / 2))
    have hshift_inv_val : ∫ z, dyadicSlice0 (a⁻¹ * z⁻¹) ∂μ = 2 * I₀ := by
      rw [hshift_inv_eq,
        integral_add hterm12 (hterm3.const_mul (1 / 2)),
        integral_add (hterm1.const_mul (1 / 2)) hterm2,
        integral_const_mul, integral_const_mul,
        integral_mul_left_eq_self dyadicSlice0 ((⟨0, 1⟩ : DyadicAffReal) * a),
        integral_mul_left_eq_self dyadicSlice0 a,
        integral_mul_left_eq_self dyadicSlice0 ((⟨0, -1⟩ : DyadicAffReal) * a)]
      ring
    change ∫ z, (3 * dyadicSlice0 z⁻¹ - 2 * dyadicSlice0 (a⁻¹ * z⁻¹)) ∂μ = -I₀
    rw [integral_sub (he₀_inv_int.const_mul 3) (hshift_inv_int.const_mul 2),
      integral_const_mul, integral_const_mul,
      show (∫ z, dyadicSlice0 z⁻¹ ∂μ) = I₀ by simp_rw [dyadicSlice0_inv]; rfl,
      hshift_inv_val]
    ring
  let f₀ : DyadicAffReal → ℝ := groupConvReal μ h (fun z ↦ h z⁻¹)
  obtain ⟨hf₀_cont, hf₀_pd⟩ := autocorrelation_real μ hh_L2
  have hf₀_supp : HasCompactSupport f₀ := by
    refine HasCompactSupport.of_support_subset_isCompact (hh_supp.mul hh_supp.inv) fun x hx ↦ ?_
    by_contra hx_not
    apply hx
    dsimp only [f₀]
    rw [groupConvReal_apply]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    simp only [Pi.zero_apply]
    by_cases hy : y ∈ tsupport h
    · have hyx : (y⁻¹ * x)⁻¹ ∉ tsupport h := fun hm ↦
        hx_not ⟨y, hy, y⁻¹ * x, by simpa using hm, mul_inv_cancel_left y x⟩
      rw [image_eq_zero_of_notMem_tsupport hyx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hf₀_int : Integrable f₀ μ := hf₀_cont.integrable_of_hasCompactSupport hf₀_supp
  have hf₀_val : ∫ x, f₀ x ∂μ = -(I₀ ^ 2) := by
    let F : DyadicAffReal → DyadicAffReal → ℝ := fun x y ↦ h y * h (y⁻¹ * x)⁻¹
    have hF_cont : Continuous F.uncurry :=
      (hh_cont.comp continuous_snd).mul
        (hh_cont.comp ((continuous_snd.inv.mul continuous_fst).inv))
    have hF_supp : HasCompactSupport F.uncurry :=
      HasCompactSupport.of_support_subset_isCompact ((hh_supp.mul hh_supp.inv).prod hh_supp)
        fun ⟨x, y⟩ hne ↦ by
          have hy : y ∈ tsupport h := subset_tsupport h (left_ne_zero_of_mul hne)
          have hz : (y⁻¹ * x)⁻¹ ∈ tsupport h := subset_tsupport h (right_ne_zero_of_mul hne)
          exact ⟨⟨y, hy, y⁻¹ * x, by simpa using hz, mul_inv_cancel_left y x⟩, hy⟩
    have hswap := integral_integral_swap_of_hasCompactSupport (f := F) (μ := μ) (ν := μ)
      hF_cont hF_supp
    have hlhs : (∫ x, f₀ x ∂μ) = ∫ x, (∫ y, F x y ∂μ) ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ groupConvReal_apply μ h (fun z ↦ h z⁻¹) x)
    rw [hlhs, hswap]
    have hinner : ∀ y : DyadicAffReal, (∫ x, F x y ∂μ) = h y * (-I₀) := fun y ↦ by
      dsimp only [F]
      rw [integral_const_mul]
      congr 1
      exact (integral_mul_left_eq_self (μ := μ) (fun w : DyadicAffReal ↦ h w⁻¹) y⁻¹).trans hint_hinv
    simp_rw [hinner]
    rw [integral_mul_const, hint_h]
    ring
  have hf₀_int_neg : ∫ x, f₀ x ∂μ < 0 := by
    rw [hf₀_val]
    linarith [sq_pos_of_pos hI₀_pos]
  have hf₀1_ne : f₀ 1 ≠ 0 := fun h0 ↦ by
    have hz : f₀ = 0 := hf₀_pd.eq_zero_of_apply_one_eq_zero h0
    simp [hz] at hf₀_int_neg
  have hf₀1_pos : 0 < f₀ 1 := lt_of_le_of_ne hf₀_pd.nonneg_one (Ne.symm hf₀1_ne)
  let f : DyadicAffReal → ℝ := (f₀ 1)⁻¹ • f₀
  refine ⟨f, ?_, hf₀_supp.smul_left, hf₀_int.smul (f₀ 1)⁻¹, ?_⟩
  · rw [mem_P1_GK_iff, mem_P_GK_iff]
    exact ⟨⟨continuous_const.mul hf₀_cont, hf₀_pd.smul_of_nonneg (inv_nonneg.mpr hf₀1_pos.le),
      TauCeti.isBiInvariant_bot f⟩, inv_mul_cancel₀ hf₀1_ne⟩
  · change ∫ x, (f₀ 1)⁻¹ * f₀ x ∂μ < 0
    rw [integral_const_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hf₀1_pos) hf₀_int_neg

end Papers.arxiv_2511_13908
