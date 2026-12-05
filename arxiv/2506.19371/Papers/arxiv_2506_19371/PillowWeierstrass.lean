module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Marin, "$SL(2, \mathbb{Z})$, les
   tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$", arXiv:2506.19371 (v1),
   https://arxiv.org/abs/2506.19371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2506_19371.PillowOrbifold

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Weierstrass `℘` Uniformization of the Pillow Sphere and Half-Twist Actions

This module formalizes Appendix A (*Description de `𝕋 / {±I}` et vérification de
`π₀(A) = a, π₀(B) = b`*, `dA.tex`, lines 677–790) of Alexis Marin,
*"$SL(2, \mathbb{Z})$, les tresses à trois brins, le tore modulaire et $Aut^{+}(F_{2})$"*
(`arXiv:2506.19371v1`), under standard Lean axioms.

Building on `PillowOrbifold`, we study the Weierstrass `℘`-function associated to the Gaussian
lattice `𝔊 = ℤ + iℤ`, prove that `pillowWeierstrassP : PillowSphere → OnePoint ℂ` is a bijection
identifying `𝕊 = 𝕋 / {±1}` with `ℂ ∪ {∞}`, establish the exact half-axis images of the coordinate
and diagonal circles, and transport the `matA` and `matB` actions to positive half-twists on the
four half-axes in `ℂ ∪ {∞}`.

## Main declarations

* `gaussianWeierstrassP`, `extendedWeierstrassP`, `torusWeierstrassP`, `pillowWeierstrassP`:
  the Weierstrass `℘`-function on `𝔊` and its quotients on `IntegerTorus` and `PillowSphere`.
* `gaussianWeierstrassP_mul_I`, `gaussianWeierstrassP_conj`, `gaussianWeierstrassP_half_one_add_I`,
  `gaussianWeierstrassP_half_I_eq_neg`, `gaussianWeierstrassP_half_im_eq_zero`,
  `gaussianWeierstrassP_half_re_pos`, `pillowWeierstrassP_ptInfty`, `pillowWeierstrassP_ptM`,
  `pillowWeierstrassP_ptP`, `pillowWeierstrassP_ptN`: symmetries and 2-torsion values.
* `gaussianWeierstrassP_eq_zero_iff`, `pillowWeierstrassP_eq_zero_iff`,
  `gaussianWeierstrassP_real_pos_of_mem_Ioc`: zero locus `℘⁻¹(0) = m + 𝔊` and positivity
  `℘((0, 1/2]) ⊆ (0, +∞)`.
* `gaussianWeierstrassP_eq_iff`, `pillowWeierstrassP_injective`, `pillowWeierstrassP_surjective`,
  `pillowWeierstrassP_bijective`, `pillowWeierstrassPEquiv`: bijectivity `𝕊 ≃ ℂ ∪ {∞}`.
* `halfAxisRight`, `halfAxisLeft`, `halfAxisDown`, `halfAxisUp`,
  `image_pillowWeierstrassP_pillowCircleT`, `image_pillowWeierstrassP_pillowCircleU`,
  `image_pillowWeierstrassP_pillowDiagPlus`, `image_pillowWeierstrassP_pillowDiagMinus`,
  `sl2ActOnePoint`, `sl2ActOnePoint_matA_halfAxisRight`, `sl2ActOnePoint_matA_halfAxisLeft`,
  `sl2ActOnePoint_matA_halfAxisDown`, `sl2ActOnePoint_matB_halfAxisLeft`,
  `sl2ActOnePoint_matB_halfAxisRight`, `sl2ActOnePoint_matB_halfAxisUp`: exact half-axis images
  and transported `matA`/`matB` half-twist permutations.

## Source correspondence

* `Artin-Cerf-Nielsen_pour_92_de_Po-latex.tex`
  (`arXiv:2506.19371v1`):
  * Appendix A (`dA.tex`, lines 685–728): `gaussianWeierstrassP`, `pillowWeierstrassP`,
    `pillowWeierstrassPEquiv`, `pillowWeierstrassP_ptInfty`, `gaussianWeierstrassP_mul_I`,
    `gaussianWeierstrassP_conj`, `gaussianWeierstrassP_half_one_add_I`,
    `gaussianWeierstrassP_half_I_eq_neg`, `gaussianWeierstrassP_half_im_eq_zero`,
    `gaussianWeierstrassP_half_re_pos`, `gaussianWeierstrassP_eq_zero_iff`,
    `gaussianWeierstrassP_real_pos_of_mem_Ioc`, `pillowWeierstrassP_ptM`,
    `pillowWeierstrassP_ptP`, `pillowWeierstrassP_ptN`.
  * Appendix A (`dA.tex`, lines 730–789): `halfAxisRight`, `halfAxisLeft`, `halfAxisDown`,
    `halfAxisUp`, `mapsTo_pillowWeierstrassP_circleT`, `mapsTo_pillowWeierstrassP_circleU`,
    `mapsTo_pillowWeierstrassP_diagPlus`, `mapsTo_pillowWeierstrassP_diagMinus`,
    `image_pillowWeierstrassP_pillowCircleT`, `image_pillowWeierstrassP_pillowCircleU`,
    `image_pillowWeierstrassP_pillowDiagPlus`, `image_pillowWeierstrassP_pillowDiagMinus`,
    `sl2ActOnePoint`, `sl2ActOnePoint_matA_halfAxisRight`, `sl2ActOnePoint_matA_halfAxisLeft`,
    `sl2ActOnePoint_matA_halfAxisDown`, `sl2ActOnePoint_matB_halfAxisLeft`,
    `sl2ActOnePoint_matB_halfAxisRight`, `sl2ActOnePoint_matB_halfAxisUp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19371

open Filter Module Topology
open scoped MatrixGroups OnePoint

noncomputable section

/-! ### 1. Weierstrass `℘`-Function on `𝔊`, Symmetries, and Special Values at `{∞, m, p, n}` -/

/-- The Weierstrass `℘`-function associated to the Gaussian lattice `𝔊 = ℤ + iℤ`. -/
abbrev gaussianWeierstrassP : ℂ → ℂ := gaussianPeriodPair.weierstrassP

/-- Extended Weierstrass map `ℂ → OnePoint ℂ`, sending `𝔊` to `∞` and `z ∉ 𝔊` to `℘(z)`. -/
def extendedWeierstrassP (z : ℂ) : OnePoint ℂ := by
  classical exact if z ∈ GaussianLattice then ∞ else (gaussianWeierstrassP z : OnePoint ℂ)

/-- Lattice points map to `∞` under `extendedWeierstrassP`. -/
@[simp] theorem extendedWeierstrassP_of_mem {z : ℂ} (hz : z ∈ GaussianLattice) :
    extendedWeierstrassP z = ∞ := by classical simp [extendedWeierstrassP, hz]

/-- Non-lattice points `z ∉ 𝔊` map to `(℘(z) : OnePoint ℂ)` under `extendedWeierstrassP`. -/
theorem extendedWeierstrassP_of_notMem {z : ℂ} (hz : z ∉ GaussianLattice) :
    extendedWeierstrassP z = (gaussianWeierstrassP z : OnePoint ℂ) := by
  classical simp [extendedWeierstrassP, hz]

/-- `extendedWeierstrassP` is `GaussianLattice`-periodic. -/
@[simp] theorem extendedWeierstrassP_add_coe (z : ℂ) (l : GaussianLattice) :
    extendedWeierstrassP (z + l) = extendedWeierstrassP z := by
  classical
  simp only [extendedWeierstrassP, add_coe_mem_gaussianLattice_iff]
  split_ifs
  · rfl
  · exact congr_arg OnePoint.some (gaussianPeriodPair.weierstrassP_add_coe z l)

/-- `extendedWeierstrassP` is even. -/
@[simp] theorem extendedWeierstrassP_neg (z : ℂ) :
    extendedWeierstrassP (-z) = extendedWeierstrassP z := by
  classical
  have hm : -z ∈ GaussianLattice ↔ z ∈ GaussianLattice := GaussianLattice.toAddSubgroup.neg_mem_iff
  simp only [extendedWeierstrassP, hm]
  split_ifs
  · rfl
  · exact congr_arg OnePoint.some (gaussianPeriodPair.weierstrassP_neg z)

/-- Descended Weierstrass map `IntegerTorus → OnePoint ℂ`. -/
def torusWeierstrassP : IntegerTorus → OnePoint ℂ :=
  Quotient.lift extendedWeierstrassP fun z w h ↦ by
    have hsub : z - w ∈ GaussianLattice := by
      have h' : -(-z + w) ∈ GaussianLattice := neg_mem (QuotientAddGroup.leftRel_apply.mp h)
      rwa [show -(-z + w) = z - w by ring] at h'
    calc extendedWeierstrassP z = extendedWeierstrassP (w + (z - w)) := by ring_nf
      _ = extendedWeierstrassP w := extendedWeierstrassP_add_coe w ⟨z - w, hsub⟩

/-- Evaluation of `torusWeierstrassP` on `toTorus z`. -/
@[simp] theorem torusWeierstrassP_toTorus (z : ℂ) :
    torusWeierstrassP (toTorus z) = extendedWeierstrassP z := by rfl

/-- `torusWeierstrassP` is invariant under negation on `IntegerTorus`. -/
@[simp] theorem torusWeierstrassP_neg (x : IntegerTorus) :
    torusWeierstrassP (-x) = torusWeierstrassP x := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    change torusWeierstrassP (-toTorus z) = torusWeierstrassP (toTorus z)
    rw [← map_neg, torusWeierstrassP_toTorus, torusWeierstrassP_toTorus, extendedWeierstrassP_neg]

/-- Descended Weierstrass map `PillowSphere → OnePoint ℂ` identifying `𝕋 / {±1}` with `ℂ ∪ {∞}`. -/
def pillowWeierstrassP : PillowSphere → OnePoint ℂ :=
  Quot.lift (r := fun x y : IntegerTorus ↦ x = y ∨ x = -y) torusWeierstrassP (by
    rintro x y (rfl | rfl) <;> [rfl; exact torusWeierstrassP_neg y])

/-- Evaluation of `pillowWeierstrassP` on `toPillow x`. -/
@[simp] theorem pillowWeierstrassP_toPillow (x : IntegerTorus) :
    pillowWeierstrassP (toPillow x) = torusWeierstrassP x := by rfl

/-- `pillowWeierstrassP` sends `ptInfty` to `∞`. -/
@[simp] theorem pillowWeierstrassP_ptInfty : pillowWeierstrassP ptInfty = ∞ := by
  rw [ptInfty_def, ptInftyTorus_def, pillowWeierstrassP_toPillow, ← map_zero toTorus,
    torusWeierstrassP_toTorus, extendedWeierstrassP_of_mem (zero_mem _)]

/-- Evaluation of `pillowWeierstrassP` at the image of `z ∉ 𝔊`. -/
theorem pillowWeierstrassP_toPillow_toTorus_of_notMem {z : ℂ} (hz : z ∉ GaussianLattice) :
    pillowWeierstrassP (toPillow (toTorus z)) = (gaussianWeierstrassP z : OnePoint ℂ) := by
  rw [pillowWeierstrassP_toPillow, torusWeierstrassP_toTorus, extendedWeierstrassP_of_notMem hz]

private def gaussianMulIEquiv : GaussianLattice ≃ GaussianLattice where
  toFun l := ⟨Complex.I * l.1, mul_I_mem_gaussianLattice l.2⟩
  invFun l := ⟨-Complex.I * l.1, by simpa [neg_mul] using neg_mem (mul_I_mem_gaussianLattice l.2)⟩
  left_inv l := by ext; simp [← mul_assoc]
  right_inv l := by ext; simp [← mul_assoc]

/-- Homogeneity under quarter-turn rotation: `℘(i z) = -℘(z)`. -/
theorem gaussianWeierstrassP_mul_I (z : ℂ) :
    gaussianWeierstrassP (Complex.I * z) = -gaussianWeierstrassP z := by
  simp only [gaussianWeierstrassP, PeriodPair.weierstrassP]
  rw [← gaussianMulIEquiv.tsum_eq, ← tsum_neg]; congr with l
  have h1 : Complex.I * z - (gaussianMulIEquiv l : ℂ) = Complex.I * (z - l) := by
    simp [gaussianMulIEquiv, mul_sub]
  have h2 : ((gaussianMulIEquiv l : ℂ)) ^ 2 = -(l : ℂ) ^ 2 := by simp [gaussianMulIEquiv, mul_pow]
  rw [h1, mul_pow, Complex.I_sq, neg_one_mul, h2, div_neg, div_neg]; ring

private def gaussianConjEquiv : GaussianLattice ≃ GaussianLattice where
  toFun l := ⟨starRingEnd ℂ l.1, conj_mem_gaussianLattice l.2⟩
  invFun l := ⟨starRingEnd ℂ l.1, conj_mem_gaussianLattice l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

/-- Schwarz reflection symmetry: `℘(z̄) = \overline{℘(z)}`. -/
theorem gaussianWeierstrassP_conj (z : ℂ) :
    gaussianWeierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (gaussianWeierstrassP z) := by
  simp only [gaussianWeierstrassP, PeriodPair.weierstrassP]
  rw [Complex.conj_tsum, ← gaussianConjEquiv.tsum_eq]; congr with l; simp [gaussianConjEquiv]

/-- At `m = (1 + i)/2`, `℘(m) = 0`. -/
theorem gaussianWeierstrassP_half_one_add_I : gaussianWeierstrassP ((1 + Complex.I) / 2) = 0 := by
  let oneLat : GaussianLattice := ⟨1, one_mem_gaussianLattice⟩
  have hshift : Complex.I * ((1 + Complex.I) / 2) = (1 + Complex.I) / 2 - oneLat :=
    Complex.ext (by simp [oneLat]; norm_num) (by simp [oneLat])
  have heq : gaussianWeierstrassP ((1 + Complex.I) / 2) =
      -gaussianWeierstrassP ((1 + Complex.I) / 2) :=
    calc gaussianWeierstrassP ((1 + Complex.I) / 2)
        = gaussianWeierstrassP ((1 + Complex.I) / 2 - oneLat) :=
          (gaussianPeriodPair.weierstrassP_sub_coe _ _).symm
      _ = -gaussianWeierstrassP ((1 + Complex.I) / 2) := by
          rw [← hshift, gaussianWeierstrassP_mul_I]
  exact CharZero.eq_neg_self_iff.mp heq

/-- At `n = i/2` and `p = 1/2`, `℘(i/2) = -℘(1/2)`. -/
theorem gaussianWeierstrassP_half_I_eq_neg :
    gaussianWeierstrassP (Complex.I / 2) = -gaussianWeierstrassP (1 / 2) := by
  rw [show Complex.I / 2 = Complex.I * (1 / 2 : ℂ) by ring, gaussianWeierstrassP_mul_I]

/-- `℘(1/2)` is real: `(℘(1/2)).im = 0`. -/
theorem gaussianWeierstrassP_half_im_eq_zero : (gaussianWeierstrassP (1 / 2)).im = 0 := by
  have h := gaussianWeierstrassP_conj (1 / 2)
  rw [show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]] at h
  exact Complex.conj_eq_iff_im.mp h.symm

private def halfTerm (p : ℤ × ℤ) : ℂ :=
  1 / ((1 / 2 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) ^ 2 -
    1 / ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2

private lemma halfTerm_norm_le {p : ℤ × ℤ} (hk : 3 ≤ max p.1.natAbs p.2.natAbs) :
    ‖halfTerm p‖ ≤ (39 / 25 : ℝ) / (max p.1.natAbs p.2.natAbs : ℝ) ^ 3 := by
  set k : ℝ := (max p.1.natAbs p.2.natAbs : ℝ)
  have hk3 : 3 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  set l : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hkl : k ≤ ‖l‖ := by
    have hnsq : k ^ 2 ≤ ‖l‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (p.1.natAbs : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 := by simp
      have h2 : (p.2.natAbs : ℝ) ^ 2 = (p.2 : ℝ) ^ 2 := by simp
      simp only [l, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rcases le_total p.1.natAbs p.2.natAbs with h | h
      · rw [show k = (p.2.natAbs : ℝ) by dsimp [k]; exact_mod_cast max_eq_right h, h2]
        nlinarith [sq_nonneg (p.1 : ℝ)]
      · rw [show k = (p.1.natAbs : ℝ) by dsimp [k]; exact_mod_cast max_eq_left h, h1]
        nlinarith [sq_nonneg (p.2 : ℝ)]
    nlinarith [norm_nonneg l]
  have hl3 : 3 ≤ ‖l‖ := hk3.trans hkl
  have hl0 : l ≠ 0 := fun h0 ↦ by simp [h0] at hl3; norm_num at hl3
  set s : ℂ := 1 / 2
  have hsl_low : (5 / 6 : ℝ) * ‖l‖ ≤ ‖s - l‖ := by
    have htri : ‖l‖ - ‖s‖ ≤ ‖s - l‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le l s
    have hs_norm : ‖s‖ = 1 / 2 := by simp [s]
    linarith
  have hsl0 : s - l ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsl_low; linarith
  have heq : halfTerm p = (s * (2 * l - s)) / ((s - l) ^ 2 * l ^ 2) := by
    change 1 / (s - l) ^ 2 - 1 / l ^ 2 = _
    rw [div_sub_div _ _ (pow_ne_zero 2 hsl0) (pow_ne_zero 2 hl0)]; congr 1; ring
  rw [heq, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, show ‖s‖ = 1 / 2 by simp [s]]
  have hnum : (1 / 2 : ℝ) * ‖2 * l - s‖ ≤ (13 / 12 : ℝ) * ‖l‖ := by
    have htri := norm_sub_le (2 * l) s; have h2l : ‖2 * l‖ = 2 * ‖l‖ := by simp
    have hs_norm : ‖s‖ = 1 / 2 := by simp [s]
    linarith
  have hden_sq : (25 / 36 : ℝ) * ‖l‖ ^ 2 ≤ ‖s - l‖ ^ 2 := by
    nlinarith [norm_nonneg l, norm_nonneg (s - l)]
  have hden : (25 / 36 : ℝ) * ‖l‖ ^ 4 ≤ ‖s - l‖ ^ 2 * ‖l‖ ^ 2 := by nlinarith [sq_nonneg ‖l‖]
  calc (1 / 2 : ℝ) * ‖2 * l - s‖ / (‖s - l‖ ^ 2 * ‖l‖ ^ 2)
      ≤ ((13 / 12 : ℝ) * ‖l‖) / ((25 / 36 : ℝ) * ‖l‖ ^ 4) := by gcongr
    _ = (39 / 25 : ℝ) / ‖l‖ ^ 3 := by field_simp; ring
    _ ≤ (39 / 25 : ℝ) / k ^ 3 := by gcongr

private lemma sum_box_two_halfTerm_re :
    (34 / 5 : ℝ) ≤ ∑ p ∈ Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2, (halfTerm p).re := by
  rw [show Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} by decide, Finset.sum_product]
  norm_num [halfTerm, Complex.div_re, Complex.normSq, sq]

/-- `℘(1/2)` is strictly positive: `0 < (℘(1/2)).re`. -/
theorem gaussianWeierstrassP_half_re_pos : 0 < (gaussianWeierstrassP (1 / 2)).re := by
  have hhasSum : HasSum halfTerm (gaussianWeierstrassP (1 / 2)) := by
    convert gaussianPeriodPair.latticeEquivProd.symm.hasSum_iff.mpr
      (gaussianPeriodPair.hasSum_weierstrassP (1 / 2)) using 1
    ext p; dsimp [Function.comp_apply]; rw [PeriodPair.latticeEquiv_symm_apply]; simp [halfTerm]
  let B : Finset (ℤ × ℤ) := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2
  have hsumm : Summable fun p : ℤ × ℤ ↦ (halfTerm p).re := (Complex.reCLM.hasSum hhasSum).summable
  have hre_tsum : ∑' p : ℤ × ℤ, (halfTerm p).re = (gaussianWeierstrassP (1 / 2)).re :=
    (Complex.reCLM.hasSum hhasSum).tsum_eq
  rw [← hre_tsum, ← hsumm.sum_add_tsum_compl (s := B)]
  suffices htail : |∑' p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ}, (halfTerm p.1).re| ≤ 156 / 25 by
    linarith [sum_box_two_halfTerm_re, (abs_le.mp htail).1]
  have hnotB : ∀ p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ}, 3 ≤ max p.1.1.natAbs p.1.2.natAbs :=
    fun ⟨⟨m, n⟩, hp⟩ ↦ by
      simp only [B, Finset.mem_coe, Set.mem_compl_iff, Finset.mem_product, Finset.mem_Icc,
        not_and_or, not_le] at hp; dsimp only; rcases hp with (h1 | h2) | (h3 | h4) <;> omega
  have hcomp_summ : Summable fun p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ} ↦ ‖halfTerm p.1‖ :=
    hhasSum.summable.norm.subtype _
  have hcomp_le : ∑' p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ}, ‖halfTerm p.1‖ ≤ 156 / 25 := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun F ↦ ?_
    let fmax : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ} → ℕ := fun p ↦ max p.1.1.natAbs p.1.2.natAbs
    let K : ℕ := F.sup fmax + 3
    rw [← Finset.sum_fiberwise_of_maps_to (g := fmax) (t := Finset.Icc 3 K) fun p hp ↦
      Finset.mem_Icc.mpr ⟨hnotB p, (Finset.le_sup (f := fmax) hp).trans (Nat.le_add_right _ 3)⟩]
    calc ∑ k ∈ Finset.Icc 3 K, ∑ p ∈ F with fmax p = k, ‖halfTerm p.1‖
        ≤ ∑ k ∈ Finset.Icc 3 K,
            ((78 / 5 : ℝ) / ((k : ℝ) - 1 / 2) - (78 / 5 : ℝ) / ((k : ℝ) + 1 / 2)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
            let F_k := F.filter (fun p ↦ fmax p = k)
            have hcard : F_k.card ≤ 10 * k := by
              rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
              refine (Finset.card_le_card
                (t := (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
                  (fun p ↦ max p.1.natAbs p.2.natAbs = k)) ?_).trans (shell_card_le k hk3)
              rintro ⟨m, n⟩ hp
              simp only [F_k, fmax, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk,
                Subtype.exists, Finset.mem_product, Finset.mem_Icc] at hp ⊢
              rcases hp with ⟨_, _, ⟨_, hmax⟩, rfl⟩
              exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hmax⟩
            have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
            have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
            have hk_sub : (0 : ℝ) < (k : ℝ) - 1 / 2 := by linarith
            have hk_add : (0 : ℝ) < (k : ℝ) + 1 / 2 := by linarith
            have hsq_pos : 0 < (k : ℝ) ^ 2 - 1 / 4 := by nlinarith
            have hsq_le : (k : ℝ) ^ 2 - 1 / 4 ≤ (k : ℝ) ^ 2 := by linarith
            calc ∑ p ∈ F_k, ‖halfTerm p.1‖
                ≤ ∑ _p ∈ F_k, ((39 / 25 : ℝ) / (k : ℝ) ^ 3) := Finset.sum_le_sum fun p hp ↦ by
                  have hp_max : fmax p = k := (Finset.mem_filter.mp hp).2
                  rw [← hp_max]; dsimp only [fmax]; push_cast
                  exact halfTerm_norm_le (by dsimp [fmax] at hp_max; omega)
              _ = (F_k.card : ℝ) * ((39 / 25 : ℝ) / (k : ℝ) ^ 3) := by simp
              _ ≤ (10 * (k : ℝ)) * ((39 / 25 : ℝ) / (k : ℝ) ^ 3) := by gcongr; exact_mod_cast hcard
              _ = (78 / 5 : ℝ) / (k : ℝ) ^ 2 := by field_simp; ring
              _ ≤ (78 / 5 : ℝ) / ((k : ℝ) ^ 2 - 1 / 4) := by gcongr
              _ = (78 / 5 : ℝ) / ((k : ℝ) - 1 / 2) - (78 / 5 : ℝ) / ((k : ℝ) + 1 / 2) := by
                  rw [div_sub_div _ _ hk_sub.ne' hk_add.ne']; congr 1 <;> ring
      _ ≤ 156 / 25 := by
          have hIcc_eq : Finset.Icc 3 K = (Finset.range (K - 2)).image (· + 3) := by
            ext m
            change m ∈ Finset.Icc 3 (F.sup fmax + 3) ↔
              m ∈ (Finset.range (F.sup fmax + 1)).image (· + 3)
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 3, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ ⟨by omega, by omega⟩⟩
          rw [hIcc_eq, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
          have htele : ∀ M : ℕ, ∑ i ∈ Finset.range M,
              ((78 / 5 : ℝ) / (((i + 3 : ℕ) : ℝ) - 1 / 2) -
                (78 / 5 : ℝ) / (((i + 3 : ℕ) : ℝ) + 1 / 2)) =
              156 / 25 - (78 / 5 : ℝ) / ((M : ℝ) + 5 / 2) := fun M ↦ by
            induction M with
            | zero => norm_num | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          rw [htele]; dsimp only [K]
          have : 0 ≤ (78 / 5 : ℝ) / (((F.sup fmax + 3 - 2 : ℕ) : ℝ) + 5 / 2) := by positivity
          linarith
  calc |∑' p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ}, (halfTerm p.1).re|
      ≤ ∑' p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ}, ‖(halfTerm p.1).re‖ :=
        norm_tsum_le_tsum_norm (hsumm.subtype _).norm
    _ ≤ ∑' p : {p : ℤ × ℤ // p ∈ (B : Set (ℤ × ℤ))ᶜ}, ‖halfTerm p.1‖ :=
        (hsumm.subtype _).norm.tsum_le_tsum (fun _ ↦ Complex.abs_re_le_norm _) hcomp_summ
    _ ≤ 156 / 25 := hcomp_le

/-- Value of `pillowWeierstrassP` at `m`: `℘(m) = 0`. -/
@[simp] theorem pillowWeierstrassP_ptM :
    pillowWeierstrassP ptM = ((0 : ℂ) : OnePoint ℂ) := by
  rw [ptM_def, ptMTorus_def, pillowWeierstrassP_toPillow_toTorus_of_notMem
    (notMem_gaussianLattice_of_re_half (Or.inl (by simp))), gaussianWeierstrassP_half_one_add_I]

/-- Value of `pillowWeierstrassP` at `p`: `℘(p) = Re(℘(1/2)) > 0`. -/
@[simp] theorem pillowWeierstrassP_ptP :
    pillowWeierstrassP ptP = (((gaussianWeierstrassP (1 / 2)).re : ℂ) : OnePoint ℂ) := by
  rw [ptP_def, ptPTorus_def, pillowWeierstrassP_toPillow_toTorus_of_notMem
    (notMem_gaussianLattice_of_re_half (Or.inl (by simp)))]
  exact congr_arg OnePoint.some
    (Complex.ext (by simp) (by simpa using gaussianWeierstrassP_half_im_eq_zero))

/-- Value of `pillowWeierstrassP` at `n`: `℘(n) = -Re(℘(1/2)) < 0`. -/
@[simp] theorem pillowWeierstrassP_ptN :
    pillowWeierstrassP ptN = (((-(gaussianWeierstrassP (1 / 2)).re : ℝ) : ℂ) : OnePoint ℂ) := by
  rw [ptN_def, ptNTorus_def, pillowWeierstrassP_toPillow_toTorus_of_notMem
    (notMem_gaussianLattice_of_im_half (Or.inl (by simp))), gaussianWeierstrassP_half_I_eq_neg]
  exact congr_arg OnePoint.some
    (Complex.ext (by simp) (by simpa using gaussianWeierstrassP_half_im_eq_zero))

/-! ### 2. Differential Equation, Zero Locus, and Bijectivity of `pillowWeierstrassP` -/

private lemma gaussianWeierstrassP_add_coe (z : ℂ) (l : GaussianLattice) :
    gaussianWeierstrassP (z + l) = gaussianWeierstrassP z :=
  gaussianPeriodPair.weierstrassP_add_coe z l

private lemma gaussianWeierstrassP_neg (z : ℂ) :
    gaussianWeierstrassP (-z) = gaussianWeierstrassP z := gaussianPeriodPair.weierstrassP_neg z

private lemma weierstrassP_eq_of_sub_mem {z w : ℂ} (h : z - w ∈ GaussianLattice) :
    gaussianWeierstrassP z = gaussianWeierstrassP w := by
  calc gaussianWeierstrassP z
      = gaussianWeierstrassP (w + (⟨z - w, h⟩ : GaussianLattice)) := by congr 1; simp
    _ = gaussianWeierstrassP w := gaussianWeierstrassP_add_coe _ _

private lemma apply_eq_of_gaussianLattice_periodic {F : ℂ → ℂ}
    (hper : ∀ (w : ℂ) (l : GaussianLattice), F (w + l) = F w)
    (hdiff : Differentiable ℂ F) (a b : ℂ) : F a = F b :=
  Differentiable.apply_eq_apply_of_bounded hdiff
    (IsZLattice.isCompact_range_of_periodic gaussianPeriodPair.lattice F
      hdiff.continuous fun u l hl ↦ hper u ⟨l, hl⟩).isBounded a b

private lemma differentiableAt_of_periodic_shift {F : ℂ → ℂ}
    (hper : ∀ (w : ℂ) (l : GaussianLattice), F (w + l) = F w)
    {w z : ℂ} (hl : w - z ∈ GaussianLattice) (han : AnalyticAt ℂ F z) :
    DifferentiableAt ℂ F w := by
  refine ((han.comp_of_eq (analyticAt_id.sub analyticAt_const)
    (show w - (w - z) = z by ring)).congr ?_).differentiableAt
  filter_upwards with u; simpa [sub_add_cancel] using (hper (u - (w - z)) ⟨w - z, hl⟩).symm

private lemma weierstrassP_pole_cancel {v c : ℂ} (hv : v ≠ 0) :
    v ^ 2 * (gaussianWeierstrassP v - c) =
      1 + v ^ 2 * (gaussianPeriodPair.weierstrassPExcept 0 v - c) := by
  have hadd : gaussianPeriodPair.weierstrassPExcept 0 v + (v ^ 2)⁻¹ = gaussianWeierstrassP v := by
    simpa using gaussianPeriodPair.weierstrassPExcept_add 0 v
  conv_lhs => rw [← hadd]
  linear_combination (mul_inv_cancel₀ (pow_ne_zero 2 hv) : v ^ 2 * (v ^ 2)⁻¹ = 1)

private lemma deriv_sub_pow_mul {a : ℂ} (k : ℕ) {g : ℂ → ℂ} {u : ℂ} (hu : AnalyticAt ℂ g u) :
    deriv (fun x : ℂ ↦ (x - a) ^ (k + 1) * g x) u =
      ((k + 1 : ℕ) : ℂ) * (u - a) ^ k * g u + (u - a) ^ (k + 1) * deriv g u := by
  have hd : HasDerivAt (fun x : ℂ ↦ (x - a) ^ (k + 1) * g x)
      (((k + 1 : ℕ) : ℂ) * (u - a) ^ k * g u + (u - a) ^ (k + 1) * deriv g u) u := by
    simpa using HasDerivAt.fun_mul (HasDerivAt.fun_pow ((hasDerivAt_id u).sub_const a) (k + 1))
      hu.differentiableAt.hasDerivAt
  exact hd.deriv

private lemma gaussianWeierstrassP_g3_eq_zero : gaussianPeriodPair.g₃ = 0 := by
  rw [PeriodPair.g₃, PeriodPair.G, mul_eq_zero]; right
  rw [← CharZero.eq_neg_self_iff, ← tsum_neg, ← gaussianMulIEquiv.tsum_eq]; congr with l
  have h6 : (Complex.I : ℂ) ^ 6 = -1 := by
    rw [show (Complex.I : ℂ) ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]; norm_num
  simp [gaussianMulIEquiv, mul_pow, h6]

private lemma derivWeierstrassP_eq_zero_of_two_mul_mem {z₀ : ℂ} (h2z₀ : z₀ + z₀ ∈ GaussianLattice) :
    gaussianPeriodPair.derivWeierstrassP z₀ = 0 := by
  refine CharZero.eq_neg_self_iff.mp ?_
  calc gaussianPeriodPair.derivWeierstrassP z₀
      = gaussianPeriodPair.derivWeierstrassP (z₀ - (⟨z₀ + z₀, h2z₀⟩ : GaussianLattice)) :=
        (gaussianPeriodPair.derivWeierstrassP_sub_coe _ _).symm
    _ = -gaussianPeriodPair.derivWeierstrassP z₀ := by
        rw [show z₀ - (⟨z₀ + z₀, h2z₀⟩ : GaussianLattice) = -z₀ by simp,
          gaussianPeriodPair.derivWeierstrassP_neg]

private lemma gaussianWeierstrassP_g2_eq :
    gaussianPeriodPair.g₂ = 4 * gaussianWeierstrassP (1 / 2) ^ 2 := by
  have hode := gaussianPeriodPair.derivWeierstrassP_sq (1 / 2)
    (notMem_gaussianLattice_of_re_half (Or.inl (by simp)))
  rw [derivWeierstrassP_eq_zero_of_two_mul_mem
    (by convert one_mem_gaussianLattice using 1; norm_num), gaussianWeierstrassP_g3_eq_zero] at hode
  have hp_ne : gaussianWeierstrassP (1 / 2) ≠ 0 := fun h0 ↦ by
    have := gaussianWeierstrassP_half_re_pos; rw [h0] at this; simp at this
  have hfac : gaussianWeierstrassP (1 / 2) *
      (4 * gaussianWeierstrassP (1 / 2) ^ 2 - gaussianPeriodPair.g₂) = 0 := by
    change 0 ^ 2 = 4 * gaussianWeierstrassP (1 / 2) ^ 3 -
      gaussianPeriodPair.g₂ * gaussianWeierstrassP (1 / 2) - 0 at hode
    linear_combination -hode
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp_ne)).symm

private lemma deriv_gaussianWeierstrassP_half_eq_zero {z₀ : ℂ}
    (hz₀ : z₀ = 1 / 2 ∨ z₀ = (1 + Complex.I) / 2) :
    deriv gaussianWeierstrassP z₀ = 0 := by
  rw [gaussianWeierstrassP, PeriodPair.deriv_weierstrassP]
  refine derivWeierstrassP_eq_zero_of_two_mul_mem ?_
  rcases hz₀ with rfl | rfl
  · convert one_mem_gaussianLattice using 1; norm_num
  · convert add_mem one_mem_gaussianLattice I_mem_gaussianLattice using 1; ring

private lemma two_mul_deriv_deriv_gaussianWeierstrassP {z₀ : ℂ}
    (hz₀_notMem : z₀ ∉ GaussianLattice) :
    2 * deriv (deriv gaussianWeierstrassP) z₀ =
      12 * gaussianWeierstrassP z₀ ^ 2 - gaussianPeriodPair.g₂ := by
  have hU_open := gaussianPeriodPair.isClosed_lattice.isOpen_compl
  have hU_conn : IsConnected (GaussianLattice : Set ℂ)ᶜ :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
      (countable_of_Lindelof_of_discrete (X := GaussianLattice))
  have hp_an := gaussianPeriodPair.analyticOnNhd_weierstrassP
  have hdp_an := gaussianPeriodPair.analyticOnNhd_derivWeierstrassP
  have hdp_not_ident_zero : ¬ ∀ z ∈ (GaussianLattice : Set ℂ)ᶜ,
      gaussianPeriodPair.derivWeierstrassP z = 0 := fun hall ↦ by
    have hconst : Set.EqOn gaussianWeierstrassP (fun _ ↦ gaussianWeierstrassP (1 / 2))
        (GaussianLattice : Set ℂ)ᶜ :=
      hU_open.eqOn_of_deriv_eq hU_conn.2 hp_an.differentiableOn (differentiableOn_const _)
        (fun z hz ↦ by
          rw [gaussianWeierstrassP, PeriodPair.deriv_weierstrassP, hall z hz, deriv_const])
        (notMem_gaussianLattice_of_re_half (z := 1 / 2) (Or.inl (by simp))) rfl
    have hm_eq :=
      hconst (notMem_gaussianLattice_of_re_half (z := (1 + Complex.I) / 2) (Or.inl (by simp)))
    dsimp only at hm_eq; rw [gaussianWeierstrassP_half_one_add_I] at hm_eq
    have := gaussianWeierstrassP_half_re_pos; rw [← hm_eq] at this; simp at this
  have hode_diff : ∀ z ∈ (GaussianLattice : Set ℂ)ᶜ,
      2 * gaussianPeriodPair.derivWeierstrassP z * deriv gaussianPeriodPair.derivWeierstrassP z =
      (12 * gaussianWeierstrassP z ^ 2 - gaussianPeriodPair.g₂) *
        gaussianPeriodPair.derivWeierstrassP z := fun z hz ↦ by
    have h1 := (hdp_an z hz).differentiableAt; have h2 := (hp_an z hz).differentiableAt
    have hderiv_eq : deriv (fun w ↦ gaussianPeriodPair.derivWeierstrassP w ^ 2) z =
        deriv (fun w ↦ 4 * gaussianWeierstrassP w ^ 3 -
          gaussianPeriodPair.g₂ * gaussianWeierstrassP w) z := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hU_open.mem_nhds hz] with w hw
      rw [gaussianPeriodPair.derivWeierstrassP_sq w hw, gaussianWeierstrassP_g3_eq_zero]
      simp [gaussianWeierstrassP]
    rw [deriv_fun_pow h1 2, deriv_fun_sub ((h2.fun_pow 3).const_mul 4) (h2.const_mul _),
      deriv_const_mul _ (h2.fun_pow 3), deriv_const_mul _ h2, deriv_fun_pow h2 3] at hderiv_eq
    simp only [Nat.cast_ofNat, Nat.reduceSub, gaussianWeierstrassP,
      PeriodPair.deriv_weierstrassP] at hderiv_eq ⊢; linear_combination hderiv_eq
  have hev_ne : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, gaussianPeriodPair.derivWeierstrassP z ≠ 0 :=
    ((hdp_an z₀ hz₀_notMem).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun hzero ↦
      hdp_not_ident_zero (hdp_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
        hU_conn.isPreconnected hz₀_notMem (hzero.filter_mono nhdsWithin_le_nhds).frequently)
  have hev_lin : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ,
      2 * deriv gaussianPeriodPair.derivWeierstrassP z =
        12 * gaussianWeierstrassP z ^ 2 - gaussianPeriodPair.g₂ := by
    filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz₀_notMem), hev_ne] with z hz hne
    exact mul_right_cancel₀ hne (by linear_combination hode_diff z hz)
  have hlim_eq : 2 * deriv gaussianPeriodPair.derivWeierstrassP z₀ =
      12 * gaussianWeierstrassP z₀ ^ 2 - gaussianPeriodPair.g₂ := tendsto_nhds_unique
    ((continuousAt_const.mul
      (hdp_an z₀ hz₀_notMem).deriv.continuousAt).continuousWithinAt.tendsto.congr' hev_lin)
    ((continuousAt_const.mul ((hp_an z₀ hz₀_notMem).continuousAt.pow 2)).sub
      continuousAt_const).continuousWithinAt.tendsto
  rwa [← show deriv (deriv gaussianWeierstrassP) z₀ =
    deriv gaussianPeriodPair.derivWeierstrassP z₀ by
    rw [gaussianWeierstrassP, PeriodPair.deriv_weierstrassP]] at hlim_eq

private lemma two_mul_deriv_three_gaussianWeierstrassP {z₀ : ℂ}
    (hz₀_notMem : z₀ ∉ GaussianLattice) :
    2 * deriv (deriv (deriv gaussianWeierstrassP)) z₀ =
      24 * gaussianWeierstrassP z₀ * deriv gaussianWeierstrassP z₀ := by
  have hp_diff := (gaussianPeriodPair.analyticOnNhd_weierstrassP z₀ hz₀_notMem).differentiableAt
  have hd2_diff : DifferentiableAt ℂ (deriv (deriv gaussianWeierstrassP)) z₀ := by
    rw [gaussianWeierstrassP, PeriodPair.deriv_weierstrassP]
    exact (gaussianPeriodPair.analyticOnNhd_derivWeierstrassP z₀ hz₀_notMem).deriv.differentiableAt
  have hev : (fun w ↦ 2 * deriv (deriv gaussianWeierstrassP) w) =ᶠ[nhds z₀]
      fun w ↦ 12 * gaussianWeierstrassP w ^ 2 - gaussianPeriodPair.g₂ := by
    filter_upwards [gaussianPeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hz₀_notMem] with w hw
    exact two_mul_deriv_deriv_gaussianWeierstrassP hw
  have heq := hev.deriv_eq
  rw [deriv_const_mul 2 hd2_diff, deriv_sub_const, deriv_const_mul 12 (hp_diff.fun_pow 2),
    deriv_fun_pow hp_diff 2] at heq
  simp only [Nat.cast_ofNat, Nat.reduceSub] at heq; linear_combination heq

private lemma deriv_deriv_weierstrassP_half_ne_zero {z₀ : ℂ}
    (hz₀ : z₀ = 1 / 2 ∨ z₀ = (1 + Complex.I) / 2) :
    deriv (deriv gaussianWeierstrassP) z₀ ≠ 0 := by
  have hz₀_notMem : z₀ ∉ GaussianLattice := by
    rcases hz₀ with rfl | rfl <;> exact notMem_gaussianLattice_of_re_half (Or.inl (by simp))
  have hlim_eq := two_mul_deriv_deriv_gaussianWeierstrassP hz₀_notMem
  rw [gaussianWeierstrassP_g2_eq] at hlim_eq
  have hp_ne : gaussianWeierstrassP (1 / 2) ≠ 0 := fun h0 ↦ by
    have := gaussianWeierstrassP_half_re_pos; rw [h0] at this; simp at this
  intro h0; rw [h0, mul_zero] at hlim_eq
  rcases hz₀ with rfl | rfl
  · exact mul_ne_zero (by norm_num : (8 : ℂ) ≠ 0) (pow_ne_zero 2 hp_ne)
      (by linear_combination -hlim_eq)
  · rw [gaussianWeierstrassP_half_one_add_I] at hlim_eq
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hp_ne)
      (by linear_combination hlim_eq)

private lemma deriv_deriv_eq_two_mul_dslope {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (h1 : deriv f a = 0) :
    deriv (deriv f) a = 2 * dslope (dslope f a) a a := by
  let g₁ := dslope f a; let g₂ := dslope g₁ a
  have hg₂ : AnalyticAt ℂ g₂ a := (hf.dslope a).dslope a
  have hg₁a : g₁ a = 0 := by change dslope f a a = 0; rw [dslope_same, h1]
  have hfun : f = fun u ↦ (u - a) ^ 2 * g₂ u + f a := funext fun u ↦ by
    have e1 : (u - a) * g₁ u = f u - f a := by simpa [smul_eq_mul] using sub_smul_dslope f a u
    have e2 : (u - a) * g₂ u = g₁ u := by simpa [smul_eq_mul, hg₁a] using sub_smul_dslope g₁ a u
    linear_combination -e1 - (u - a) * e2
  have h1_eq : deriv f =ᶠ[nhds a] fun u ↦ 2 * (u - a) * g₂ u + (u - a) ^ 2 * deriv g₂ u := by
    filter_upwards [hg₂.eventually_analyticAt] with u hu
    rw [hfun, deriv_add_const, deriv_sub_pow_mul 1 hu]; ring
  have hd1 : HasDerivAt (fun u ↦ 2 * (u - a) * g₂ u) (2 * g₂ a) a := by
    simpa using HasDerivAt.fun_mul
      (by simpa using ((hasDerivAt_id a).sub_const a).const_mul (2 : ℂ) :
        HasDerivAt (fun u ↦ 2 * (u - a)) 2 a) hg₂.differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (fun u ↦ (u - a) ^ 2 * deriv g₂ u) 0 a := by
    simpa using HasDerivAt.fun_mul
      (by simpa using HasDerivAt.fun_pow ((hasDerivAt_id a).sub_const a) 2 :
        HasDerivAt (fun u ↦ (u - a) ^ 2) 0 a) hg₂.deriv.differentiableAt.hasDerivAt
  rw [h1_eq.deriv_eq, (by simpa using HasDerivAt.fun_add hd1 hd2 : HasDerivAt
    (fun u ↦ 2 * (u - a) * g₂ u + (u - a) ^ 2 * deriv g₂ u) (2 * g₂ a) a).deriv]

private lemma eq_half_period_of_weierstrassP_eq {z₀ : ℂ}
    (hz₀ : z₀ = 1 / 2 ∨ z₀ = (1 + Complex.I) / 2) {z : ℂ}
    (hz : z ∉ GaussianLattice) (heq : gaussianWeierstrassP z = gaussianWeierstrassP z₀) :
    z - z₀ ∈ GaussianLattice := by
  by_contra hnotSub
  have hz₀_notMem : z₀ ∉ GaussianLattice := by
    rcases hz₀ with rfl | rfl <;> exact notMem_gaussianLattice_of_re_half (Or.inl (by simp))
  have h2z₀ : z₀ + z₀ ∈ GaussianLattice := by
    rcases hz₀ with rfl | rfl
    · convert one_mem_gaussianLattice using 1; norm_num
    · convert add_mem one_mem_gaussianLattice I_mem_gaussianLattice using 1; ring
  have hp_an := gaussianPeriodPair.analyticOnNhd_weierstrassP
  let g₁ : ℂ → ℂ := dslope gaussianWeierstrassP z₀; let g₂ : ℂ → ℂ := dslope g₁ z₀
  have hg₂_an : AnalyticAt ℂ g₂ z₀ := ((hp_an z₀ hz₀_notMem).dslope z₀).dslope z₀
  have hg₁_zero : g₁ z₀ = 0 := by
    change dslope gaussianWeierstrassP z₀ z₀ = 0
    rw [dslope_same, deriv_gaussianWeierstrassP_half_eq_zero hz₀]
  have hquad : ∀ u : ℂ, (u - z₀) ^ 2 * g₂ u = gaussianWeierstrassP u - gaussianWeierstrassP z₀ :=
    fun u ↦ by
      have h1 : (u - z₀) * g₁ u = gaussianWeierstrassP u - gaussianWeierstrassP z₀ := by
        simpa [smul_eq_mul] using sub_smul_dslope gaussianWeierstrassP z₀ u
      have h2 : (u - z₀) * g₂ u = g₁ u := by
        simpa [smul_eq_mul, hg₁_zero] using sub_smul_dslope g₁ z₀ u
      linear_combination h1 + (u - z₀) * h2
  let c : ℂ := g₂ z₀
  have hc_ne : c ≠ 0 := fun hc0 ↦ deriv_deriv_weierstrassP_half_ne_zero hz₀ (by
    rw [deriv_deriv_eq_two_mul_dslope (hp_an z₀ hz₀_notMem)
      (deriv_gaussianWeierstrassP_half_eq_zero hz₀)]; change 2 * c = 0; simp [hc0])
  classical
  let K : ℂ → ℂ := fun w ↦
    if w ∈ GaussianLattice ∨ w - z₀ ∈ GaussianLattice then c
    else (gaussianWeierstrassP w - gaussianWeierstrassP z₀) *
      (gaussianWeierstrassP (w - z₀) - gaussianWeierstrassP z₀)
  have hK_per : ∀ (w : ℂ) (l : GaussianLattice), K (w + l) = K w := fun w l ↦ by
    simp only [K, add_coe_mem_gaussianLattice_iff, add_coe_sub_mem_gaussianLattice_iff]
    split_ifs <;> [rfl; rw [gaussianWeierstrassP_add_coe w l,
      show w + (l : ℂ) - z₀ = (w - z₀) + l by ring, gaussianWeierstrassP_add_coe (w - z₀) l]]
  have hK_half : ∀ w : ℂ, K (w + z₀) = K w := fun w ↦ by
    have h1 : w + z₀ ∈ GaussianLattice ↔ w - z₀ ∈ GaussianLattice := by
      rw [show w + z₀ = (w - z₀) + (⟨z₀ + z₀, h2z₀⟩ : GaussianLattice) by simp]
      exact add_coe_mem_gaussianLattice_iff (w - z₀) ⟨z₀ + z₀, h2z₀⟩
    simp only [K, show (w + z₀ ∈ GaussianLattice ∨ w + z₀ - z₀ ∈ GaussianLattice) ↔
      (w ∈ GaussianLattice ∨ w - z₀ ∈ GaussianLattice) by rw [h1, add_sub_cancel_right, or_comm]]
    split_ifs <;> [rfl; rw [weierstrassP_eq_of_sub_mem (w := w - z₀)
      (by convert h2z₀ using 1; ring), add_sub_cancel_right, mul_comm]]
  have ho2 : IsOpen ((fun w : ℂ ↦ w - z₀) ⁻¹' (GaussianLattice : Set ℂ))ᶜ :=
    (gaussianPeriodPair.isClosed_lattice.preimage (by fun_prop)).isOpen_compl
  have hK_an0 : AnalyticAt ℂ K 0 := by
    let F : ℂ → ℂ := fun w ↦
      (1 + w ^ 2 * (gaussianPeriodPair.weierstrassPExcept 0 w - gaussianWeierstrassP z₀)) *
        g₂ (z₀ - w)
    have hF_an : AnalyticAt ℂ F 0 := by
      have h_exc := gaussianPeriodPair.analyticAt_weierstrassPExcept (0 : ℂ)
      have hpoly : AnalyticAt ℂ (fun w ↦ 1 + w ^ 2 *
          (gaussianPeriodPair.weierstrassPExcept 0 w - gaussianWeierstrassP z₀)) 0 := by fun_prop
      exact hpoly.mul (hg₂_an.comp_of_eq (analyticAt_const.sub analyticAt_id) (sub_zero z₀))
    refine hF_an.congr ?_
    have ho0 : IsOpen ((GaussianLattice : Set ℂ) \ {0})ᶜ :=
      gaussianPeriodPair.isOpen_compl_lattice_sdiff
    filter_upwards [ho0.mem_nhds (by simp), ho2.mem_nhds (by simp [hz₀_notMem])] with w hw1 hw2
    by_cases hw0 : w = 0
    · simp [hw0, F, K, c]
    · have hw_notMem : w ∉ GaussianLattice := fun hm ↦ hw1 ⟨hm, hw0⟩
      have hw_sub_notMem : w - z₀ ∉ GaussianLattice := by simpa using hw2
      have h1 := weierstrassP_pole_cancel (c := gaussianWeierstrassP z₀) hw0
      have h2 : gaussianWeierstrassP (w - z₀) - gaussianWeierstrassP z₀ = w ^ 2 * g₂ (z₀ - w) := by
        rw [← neg_sub z₀ w, gaussianWeierstrassP_neg, ← hquad (z₀ - w)]; ring
      dsimp [F]; rw [show K w = (gaussianWeierstrassP w - gaussianWeierstrassP z₀) *
        (gaussianWeierstrassP (w - z₀) - gaussianWeierstrassP z₀) by
          simp [K, hw_notMem, hw_sub_notMem], h2, ← h1]; ring
  have hK_diff : Differentiable ℂ K := fun w ↦ by
    by_cases hw1 : w ∈ GaussianLattice
    · exact differentiableAt_of_periodic_shift hK_per (by simpa using hw1) hK_an0
    · by_cases hw2 : w - z₀ ∈ GaussianLattice
      · have han_z₀ : AnalyticAt ℂ K z₀ :=
          (hK_an0.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self z₀)).congr
            (Filter.Eventually.of_forall fun u ↦ by simpa using (hK_half (u - z₀)).symm)
        exact differentiableAt_of_periodic_shift hK_per hw2 han_z₀
      · have han_prod : AnalyticAt ℂ (fun u ↦ (gaussianWeierstrassP u -
            gaussianWeierstrassP z₀) *
              (gaussianWeierstrassP (u - z₀) - gaussianWeierstrassP z₀)) w :=
          ((hp_an w hw1).sub analyticAt_const).mul
            (((hp_an (w - z₀) hw2).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl).sub
              analyticAt_const)
        refine (han_prod.congr ?_).differentiableAt
        filter_upwards [gaussianPeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hw1,
          ho2.mem_nhds hw2] with u hu1 hu2
        have hu1' : u ∉ GaussianLattice := hu1
        have hu2' : u - z₀ ∉ GaussianLattice := by simpa using hu2
        simp [K, hu1', hu2']
  have hK_const := apply_eq_of_gaussianLattice_periodic hK_per hK_diff z 0
  rw [show K z = (gaussianWeierstrassP z - gaussianWeierstrassP z₀) *
      (gaussianWeierstrassP (z - z₀) - gaussianWeierstrassP z₀) by simp [K, hz, hnotSub],
    show K 0 = c by simp [K], heq, sub_self, zero_mul] at hK_const
  exact hc_ne hK_const.symm

/-- Outside the period lattice `𝔊`, the zeros of `℘` are precisely the coset
`(1 + i)/2 + 𝔊`. -/
theorem gaussianWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ GaussianLattice) :
    gaussianWeierstrassP z = 0 ↔ z - (1 + Complex.I) / 2 ∈ GaussianLattice :=
  ⟨fun h0 ↦ eq_half_period_of_weierstrassP_eq (Or.inr rfl) hz
    (h0.trans gaussianWeierstrassP_half_one_add_I.symm),
   fun hl ↦ (weierstrassP_eq_of_sub_mem hl).trans gaussianWeierstrassP_half_one_add_I⟩

private lemma sub_mem_of_weierstrassP_eq_of_add_self_mem {z z₀ : ℂ}
    (hz : z ∉ GaussianLattice) (hz₀ : z₀ ∉ GaussianLattice)
    (h2z₀ : z₀ + z₀ ∈ GaussianLattice)
    (heq : gaussianWeierstrassP z = gaussianWeierstrassP z₀) :
    z - z₀ ∈ GaussianLattice := by
  rcases (add_self_mem_gaussianLattice_iff z₀).mp h2z₀ with h0 | hp | hn | hm
  · exact absurd h0 hz₀
  · convert sub_mem (eq_half_period_of_weierstrassP_eq (Or.inl rfl) hz
      (heq.trans (weierstrassP_eq_of_sub_mem hp))) hp using 1; ring
  · have hIz_eq : gaussianWeierstrassP (Complex.I * z) = gaussianWeierstrassP (1 / 2) := by
      rw [gaussianWeierstrassP_mul_I, heq, weierstrassP_eq_of_sub_mem hn,
        gaussianWeierstrassP_half_I_eq_neg, neg_neg]
    have hIz_half := eq_half_period_of_weierstrassP_eq (Or.inl rfl)
      (mt (mul_I_mem_gaussianLattice_iff z).mp hz) hIz_eq
    have hz_add_I : z + Complex.I / 2 ∈ GaussianLattice := by
      have h1 := neg_mem (mul_I_mem_gaussianLattice hIz_half)
      rwa [show -(Complex.I * (Complex.I * z - 1 / 2)) = z + Complex.I / 2 by
        rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring] at h1
    convert sub_mem (sub_mem hz_add_I I_mem_gaussianLattice) hn using 1; ring
  · convert sub_mem (eq_half_period_of_weierstrassP_eq (Or.inr rfl) hz
      (heq.trans (weierstrassP_eq_of_sub_mem hm))) hm using 1; ring

private lemma derivWeierstrassP_ne_zero_of_add_self_notMem {z₀ : ℂ}
    (hz₀ : z₀ ∉ GaussianLattice) (h2z₀ : z₀ + z₀ ∉ GaussianLattice) :
    gaussianPeriodPair.derivWeierstrassP z₀ ≠ 0 := by
  intro h0
  have hode := gaussianPeriodPair.derivWeierstrassP_sq z₀ hz₀
  rw [h0, gaussianWeierstrassP_g3_eq_zero, gaussianWeierstrassP_g2_eq] at hode
  have hfac : gaussianWeierstrassP z₀ *
      (gaussianWeierstrassP z₀ - gaussianWeierstrassP (1 / 2)) *
      (gaussianWeierstrassP z₀ + gaussianWeierstrassP (1 / 2)) = 0 := by
    have h4 : 4 * (gaussianWeierstrassP z₀ *
        (gaussianWeierstrassP z₀ - gaussianWeierstrassP (1 / 2)) *
        (gaussianWeierstrassP z₀ + gaussianWeierstrassP (1 / 2))) = 0 := by
      change 0 ^ 2 = 4 * gaussianWeierstrassP z₀ ^ 3 -
        4 * gaussianWeierstrassP (1 / 2) ^ 2 * gaussianWeierstrassP z₀ - 0 at hode
      linear_combination -hode
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hfac with hfac1 | hplus
  · rcases mul_eq_zero.mp hfac1 with hzero | hminus
    · exact h2z₀ ((add_self_mem_gaussianLattice_iff z₀).mpr
        (Or.inr (Or.inr (Or.inr ((gaussianWeierstrassP_eq_zero_iff hz₀).mp hzero)))))
    · exact h2z₀ ((add_self_mem_gaussianLattice_iff z₀).mpr
        (Or.inr (Or.inl (eq_half_period_of_weierstrassP_eq (Or.inl rfl) hz₀
          (sub_eq_zero.mp hminus)))))
  · have hn_eq : gaussianWeierstrassP z₀ = gaussianWeierstrassP (Complex.I / 2) := by
      rw [gaussianWeierstrassP_half_I_eq_neg]; exact eq_neg_of_add_eq_zero_left hplus
    have hn := sub_mem_of_weierstrassP_eq_of_add_self_mem hz₀
      (notMem_gaussianLattice_of_im_half (Or.inl (by simp)))
      (by convert I_mem_gaussianLattice using 1; ring) hn_eq
    exact h2z₀ ((add_self_mem_gaussianLattice_iff z₀).mpr (Or.inr (Or.inr (Or.inl hn))))

private lemma exists_pow_four_mul_of_analyticAt_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0)
    (h0 : h 0 = 0) (h1 : deriv h 0 = 0) (h2 : deriv (deriv h) 0 = 0)
    (h3 : deriv (deriv (deriv h)) 0 = 0) :
    ∃ h₄ : ℂ → ℂ, AnalyticAt ℂ h₄ 0 ∧ ∀ w : ℂ, h w = w ^ 4 * h₄ w := by
  let h₁ : ℂ → ℂ := dslope h 0; let h₂ : ℂ → ℂ := dslope h₁ 0
  let h₃ : ℂ → ℂ := dslope h₂ 0; let h₄ : ℂ → ℂ := dslope h₃ 0
  have hh₃ : AnalyticAt ℂ h₃ 0 := ((hh.dslope 0).dslope 0).dslope 0
  have hh₄ : AnalyticAt ℂ h₄ 0 := hh₃.dslope 0
  have hh₁0 : h₁ 0 = 0 := by change dslope h 0 0 = 0; rw [dslope_same, h1]
  have hh₂0 : h₂ 0 = 0 := by
    have hd2 := deriv_deriv_eq_two_mul_dslope hh h1
    change deriv (deriv h) 0 = 2 * h₂ 0 at hd2
    exact (mul_eq_zero.mp (hd2.symm.trans h2)).resolve_left (by norm_num)
  have hcub : ∀ u : ℂ, h u = u ^ 3 * h₃ u := fun u ↦ by
    have e1 : u * h₁ u = h u := by simpa [smul_eq_mul, h0] using sub_smul_dslope h 0 u
    have e2 : u * h₂ u = h₁ u := by simpa [smul_eq_mul, hh₁0] using sub_smul_dslope h₁ 0 u
    have e3 : u * h₃ u = h₂ u := by simpa [smul_eq_mul, hh₂0] using sub_smul_dslope h₂ 0 u
    linear_combination -e1 - u * e2 - u ^ 2 * e3
  have hh₃0 : h₃ 0 = 0 := by
    let r : ℂ → ℂ := fun u ↦ 6 * deriv h₃ u + u * deriv (deriv h₃) u
    have hr_an : AnalyticAt ℂ r 0 :=
      (analyticAt_const.mul hh₃.deriv).add (analyticAt_id.mul hh₃.deriv.deriv)
    have h1_eq : deriv h =ᶠ[nhds 0] fun u ↦ 3 * u ^ 2 * h₃ u + u ^ 3 * deriv h₃ u := by
      filter_upwards [hh₃.eventually_analyticAt] with u hu
      have hd := deriv_sub_pow_mul (a := 0) 2 hu
      simp only [sub_zero] at hd; push_cast at hd; rw [funext hcub, hd]
    have h2_eq : deriv (deriv h) =ᶠ[nhds 0] fun u ↦ 6 * u * h₃ u + u ^ 2 * r u := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr h1_eq, hh₃.eventually_analyticAt,
        hh₃.deriv.eventually_analyticAt] with u hu hu3 hud3
      rw [hu.deriv_eq]
      have da : HasDerivAt (fun v : ℂ ↦ 3 * (v - 0) ^ 2 * h₃ v)
          (3 * (2 * u * h₃ u + u ^ 2 * deriv h₃ u)) u := by
        have h0' : HasDerivAt (fun v : ℂ ↦ (v - 0) ^ 2 * h₃ v)
            (2 * u * h₃ u + u ^ 2 * deriv h₃ u) u := by
          simpa [sub_zero] using HasDerivAt.fun_mul
            (HasDerivAt.fun_pow ((hasDerivAt_id u).sub_const 0) 2) hu3.differentiableAt.hasDerivAt
        simpa [mul_assoc] using h0'.const_mul (3 : ℂ)
      have db : HasDerivAt (fun v : ℂ ↦ (v - 0) ^ 3 * deriv h₃ v)
          (3 * u ^ 2 * deriv h₃ u + u ^ 3 * deriv (deriv h₃) u) u := by
        simpa [sub_zero] using HasDerivAt.fun_mul
          (HasDerivAt.fun_pow ((hasDerivAt_id u).sub_const 0) 3) hud3.differentiableAt.hasDerivAt
      have dsum : HasDerivAt (fun v : ℂ ↦ 3 * v ^ 2 * h₃ v + v ^ 3 * deriv h₃ v)
          (6 * u * h₃ u + u ^ 2 * r u) u := by
        convert HasDerivAt.fun_add da db using 1
        · ext v; ring
        · simp [r]; ring
      exact dsum.deriv
    have hd1 : HasDerivAt (fun u ↦ 6 * u * h₃ u) (6 * h₃ 0) 0 := by
      simpa using HasDerivAt.fun_mul ((hasDerivAt_id (0 : ℂ)).const_mul (6 : ℂ))
        hh₃.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun u ↦ u ^ 2 * r u) 0 0 := by
      simpa using HasDerivAt.fun_mul (HasDerivAt.fun_pow (hasDerivAt_id (0 : ℂ)) 2)
        hr_an.differentiableAt.hasDerivAt
    have hd3_val : deriv (deriv (deriv h)) 0 = 6 * h₃ 0 := by
      rw [h2_eq.deriv_eq, (by simpa using HasDerivAt.fun_add hd1 hd2 : HasDerivAt
        (fun u ↦ 6 * u * h₃ u + u ^ 2 * r u) (6 * h₃ 0) 0).deriv]
    exact (mul_eq_zero.mp (hd3_val.symm.trans h3)).resolve_left (by norm_num)
  refine ⟨h₄, hh₄, fun u ↦ ?_⟩
  have e4 : u * h₄ u = h₃ u := by simpa [smul_eq_mul, hh₃0] using sub_smul_dslope h₃ 0 u
  calc h u = u ^ 3 * (u * h₄ u) := by rw [e4, hcub u]
    _ = u ^ 4 * h₄ u := by ring

private lemma analyticAt_sq_sub_mul_pole {a b : ℂ} (ha : a ∉ GaussianLattice)
    (hab : a - b ∉ GaussianLattice) :
    AnalyticAt ℂ (fun w ↦
      if w = a then gaussianPeriodPair.derivWeierstrassP a ^ 2
      else (gaussianWeierstrassP w - gaussianWeierstrassP a) ^ 2 *
        (gaussianWeierstrassP (w - a) - gaussianWeierstrassP (w - b))) a := by
  have hp_an := gaussianPeriodPair.analyticOnNhd_weierstrassP
  let q : ℂ → ℂ := dslope gaussianWeierstrassP a
  have hq_an : AnalyticAt ℂ q a := (hp_an a ha).dslope a
  have hq_val : q a = gaussianPeriodPair.derivWeierstrassP a := by
    change dslope gaussianWeierstrassP a a = _
    rw [dslope_same, gaussianWeierstrassP, PeriodPair.deriv_weierstrassP]
  let F : ℂ → ℂ := fun w ↦ q w ^ 2 *
    (1 + (w - a) ^ 2 * (gaussianPeriodPair.weierstrassPExcept 0 (w - a) -
      gaussianWeierstrassP (w - b)))
  have hF_an : AnalyticAt ℂ F a := by
    have hexc : AnalyticAt ℂ (fun w ↦ gaussianPeriodPair.weierstrassPExcept 0 (w - a)) a :=
      (gaussianPeriodPair.analyticAt_weierstrassPExcept 0).comp_of_eq
        (analyticAt_id.sub analyticAt_const) (sub_self a)
    have hp_shift : AnalyticAt ℂ (fun w ↦ gaussianWeierstrassP (w - b)) a :=
      (hp_an (a - b) hab).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
    exact (hq_an.pow 2).mul (analyticAt_const.add
      (((analyticAt_id.sub analyticAt_const).pow 2).mul (hexc.sub hp_shift)))
  refine hF_an.congr ?_; filter_upwards with w
  by_cases hweq : w = a
  · simp [hweq, F, hq_val]
  · have hlin : (w - a) * q w = gaussianWeierstrassP w - gaussianWeierstrassP a := by
      simpa [smul_eq_mul] using sub_smul_dslope gaussianWeierstrassP a w
    have hpole := weierstrassP_pole_cancel (v := w - a) (c := gaussianWeierstrassP (w - b))
      (sub_ne_zero.mpr hweq)
    simp only [F, hweq, ↓reduceIte, ← hlin, ← hpole]; ring

/-- Two non-lattice points have equal `℘`-values if and only if their difference or sum lies in
`GaussianLattice`. -/
theorem gaussianWeierstrassP_eq_iff {z z₀ : ℂ}
    (hz : z ∉ GaussianLattice) (hz₀ : z₀ ∉ GaussianLattice) :
    gaussianWeierstrassP z = gaussianWeierstrassP z₀ ↔
      z - z₀ ∈ GaussianLattice ∨ z + z₀ ∈ GaussianLattice := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases h2z₀ : z₀ + z₀ ∈ GaussianLattice
    · exact Or.inl (sub_mem_of_weierstrassP_eq_of_add_self_mem hz hz₀ h2z₀ heq)
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hz_sub, hz_add⟩
    have hdp_ne := derivWeierstrassP_ne_zero_of_add_self_notMem hz₀ h2z₀
    have hdp_sq : gaussianPeriodPair.derivWeierstrassP z ^ 2 =
        gaussianPeriodPair.derivWeierstrassP z₀ ^ 2 := by
      rw [gaussianPeriodPair.derivWeierstrassP_sq z hz,
        gaussianPeriodPair.derivWeierstrassP_sq z₀ hz₀]
      simp only [gaussianWeierstrassP] at heq; rw [heq]
    have hex_z₁ : ∃ z₁ : ℂ, z₁ ∉ GaussianLattice ∧ z₁ - z₀ ∉ GaussianLattice ∧
        gaussianWeierstrassP z₁ = gaussianWeierstrassP z₀ ∧
        gaussianPeriodPair.derivWeierstrassP z₁ = gaussianPeriodPair.derivWeierstrassP z₀ := by
      have hfac : (gaussianPeriodPair.derivWeierstrassP z -
          gaussianPeriodPair.derivWeierstrassP z₀) *
          (gaussianPeriodPair.derivWeierstrassP z +
            gaussianPeriodPair.derivWeierstrassP z₀) = 0 := by linear_combination hdp_sq
      rcases mul_eq_zero.mp hfac with hminus | hplus
      · exact ⟨z, hz, hz_sub, heq, sub_eq_zero.mp hminus⟩
      · refine ⟨-z, fun hm ↦ hz (by simpa using neg_mem hm),
          fun hm ↦ hz_add (by convert neg_mem hm using 1; ring),
          (gaussianWeierstrassP_neg z).trans heq, ?_⟩
        rw [gaussianPeriodPair.derivWeierstrassP_neg]
        exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hplus)
    obtain ⟨z₁, hz₁, hz₁_sub, hp_z₁, hdp_z₁⟩ := hex_z₁
    have hnz₁ : -z₁ ∉ GaussianLattice := fun hm ↦ hz₁ (by simpa using neg_mem hm)
    have hnz₀ : -z₀ ∉ GaussianLattice := fun hm ↦ hz₀ (by simpa using neg_mem hm)
    have hz₀_sub_z₁ : z₀ - z₁ ∉ GaussianLattice :=
      fun hm ↦ hz₁_sub (by convert neg_mem hm using 1; ring)
    have hp_an := gaussianPeriodPair.analyticOnNhd_weierstrassP
    let f₁ : ℂ → ℂ := fun w ↦ gaussianWeierstrassP (w - z₁)
    let f₀ : ℂ → ℂ := fun w ↦ gaussianWeierstrassP (w - z₀)
    let h : ℂ → ℂ := fun w ↦ f₁ w - f₀ w
    have hf₁_an : AnalyticAt ℂ f₁ 0 :=
      (hp_an (-z₁) hnz₁).comp_of_eq (analyticAt_id.sub analyticAt_const) (zero_sub z₁)
    have hf₀_an : AnalyticAt ℂ f₀ 0 :=
      (hp_an (-z₀) hnz₀).comp_of_eq (analyticAt_id.sub analyticAt_const) (zero_sub z₀)
    have df1 (a : ℂ) : deriv (fun w ↦ gaussianWeierstrassP (w - a)) =
        fun w ↦ deriv gaussianWeierstrassP (w - a) := funext (deriv_comp_sub_const _ a)
    have df2 (a : ℂ) : deriv (deriv (fun w ↦ gaussianWeierstrassP (w - a))) =
        fun w ↦ deriv (deriv gaussianWeierstrassP) (w - a) := by
      rw [df1 a]; exact funext (deriv_comp_sub_const _ a)
    have df3 (a : ℂ) : deriv (deriv (deriv (fun w ↦ gaussianWeierstrassP (w - a)))) =
        fun w ↦ deriv (deriv (deriv gaussianWeierstrassP)) (w - a) := by
      rw [df2 a]; exact funext (deriv_comp_sub_const _ a)
    have hp_neg_eq : gaussianWeierstrassP (-z₁) = gaussianWeierstrassP (-z₀) := by
      rw [gaussianWeierstrassP_neg, gaussianWeierstrassP_neg, hp_z₁]
    have hdp_neg_eq : deriv gaussianWeierstrassP (-z₁) = deriv gaussianWeierstrassP (-z₀) := by
      simp only [gaussianWeierstrassP, PeriodPair.deriv_weierstrassP,
        gaussianPeriodPair.derivWeierstrassP_neg, hdp_z₁]
    have hd2_neg_eq : deriv (deriv gaussianWeierstrassP) (-z₁) =
        deriv (deriv gaussianWeierstrassP) (-z₀) := by
      have e1 := two_mul_deriv_deriv_gaussianWeierstrassP hnz₁; rw [hp_neg_eq] at e1
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        (e1.trans (two_mul_deriv_deriv_gaussianWeierstrassP hnz₀).symm)
    have hd3_neg_eq : deriv (deriv (deriv gaussianWeierstrassP)) (-z₁) =
        deriv (deriv (deriv gaussianWeierstrassP)) (-z₀) := by
      have e1 := two_mul_deriv_three_gaussianWeierstrassP hnz₁; rw [hp_neg_eq, hdp_neg_eq] at e1
      exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        (e1.trans (two_mul_deriv_three_gaussianWeierstrassP hnz₀).symm)
    have hev1 : deriv h =ᶠ[nhds 0] deriv f₁ - deriv f₀ := by
      filter_upwards [hf₁_an.eventually_analyticAt, hf₀_an.eventually_analyticAt] with u hu1 hu0
      exact deriv_sub hu1.differentiableAt hu0.differentiableAt
    have hev2 : deriv (deriv h) =ᶠ[nhds 0] deriv (deriv f₁) - deriv (deriv f₀) := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr hev1, hf₁_an.deriv.eventually_analyticAt,
        hf₀_an.deriv.eventually_analyticAt] with u hu hu1 hu0
      rw [hu.deriv_eq]; exact deriv_sub hu1.differentiableAt hu0.differentiableAt
    have hh0 : h 0 = 0 := by simp [h, f₁, f₀, hp_neg_eq]
    have hh1 : deriv h 0 = 0 := by
      rw [hev1.self_of_nhds, Pi.sub_apply]; dsimp only [f₁, f₀]
      rw [df1 z₁, df1 z₀]; dsimp only; rw [zero_sub, zero_sub, hdp_neg_eq, sub_self]
    have hh2 : deriv (deriv h) 0 = 0 := by
      rw [hev2.self_of_nhds, Pi.sub_apply]; dsimp only [f₁, f₀]
      rw [df2 z₁, df2 z₀]; dsimp only; rw [zero_sub, zero_sub, hd2_neg_eq, sub_self]
    have hh3 : deriv (deriv (deriv h)) 0 = 0 := by
      rw [hev2.deriv_eq, deriv_sub hf₁_an.deriv.deriv.differentiableAt
        hf₀_an.deriv.deriv.differentiableAt]
      dsimp only [f₁, f₀]; rw [df3 z₁, df3 z₀]; dsimp only
      rw [zero_sub, zero_sub, hd3_neg_eq, sub_self]
    obtain ⟨h₄, hh₄_an, hh₄_eq⟩ :=
      exists_pow_four_mul_of_analyticAt_zero (hf₁_an.sub hf₀_an) hh0 hh1 hh2 hh3
    classical
    let d : ℂ := gaussianPeriodPair.derivWeierstrassP z₀ ^ 2
    let C : ℂ → ℂ := fun w ↦
      if w ∈ GaussianLattice then h₄ 0 else if w - z₁ ∈ GaussianLattice then d
      else if w - z₀ ∈ GaussianLattice then -d
      else (gaussianWeierstrassP w - gaussianWeierstrassP z₀) ^ 2 *
        (gaussianWeierstrassP (w - z₁) - gaussianWeierstrassP (w - z₀))
    have hC_per : ∀ (w : ℂ) (l : GaussianLattice), C (w + l) = C w := fun w l ↦ by
      simp only [C, add_coe_mem_gaussianLattice_iff, add_coe_sub_mem_gaussianLattice_iff]
      split_ifs <;> try rfl
      rw [gaussianWeierstrassP_add_coe w l, show w + (l : ℂ) - z₁ = (w - z₁) + l by ring,
        gaussianWeierstrassP_add_coe (w - z₁) l, show w + (l : ℂ) - z₀ = (w - z₀) + l by ring,
        gaussianWeierstrassP_add_coe (w - z₀) l]
    have ho_lat := gaussianPeriodPair.isClosed_lattice.isOpen_compl
    have ho0 : IsOpen ((GaussianLattice : Set ℂ) \ {0})ᶜ :=
      gaussianPeriodPair.isOpen_compl_lattice_sdiff
    have ho_shift (a : ℂ) : IsOpen ((fun w : ℂ ↦ w - a) ⁻¹' (GaussianLattice : Set ℂ))ᶜ :=
      (gaussianPeriodPair.isClosed_lattice.preimage (by fun_prop)).isOpen_compl
    have ho_shift_sdiff (a : ℂ) :
        IsOpen ((fun w : ℂ ↦ w - a) ⁻¹' ((GaussianLattice : Set ℂ) \ {0}))ᶜ :=
      gaussianPeriodPair.isOpen_compl_lattice_sdiff.preimage (by fun_prop)
    have hC_an0 : AnalyticAt ℂ C 0 := by
      let F : ℂ → ℂ := fun w ↦
        (1 + w ^ 2 * (gaussianPeriodPair.weierstrassPExcept 0 w - gaussianWeierstrassP z₀)) ^ 2 *
          h₄ w
      have hF_an : AnalyticAt ℂ F 0 := by
        have h_exc := gaussianPeriodPair.analyticAt_weierstrassPExcept (0 : ℂ)
        have hpoly : AnalyticAt ℂ (fun w ↦ 1 + w ^ 2 *
            (gaussianPeriodPair.weierstrassPExcept 0 w - gaussianWeierstrassP z₀)) 0 := by fun_prop
        exact (hpoly.pow 2).mul hh₄_an
      refine hF_an.congr ?_
      filter_upwards [ho0.mem_nhds (by simp), (ho_shift z₁).mem_nhds (by simp [hnz₁]),
        (ho_shift z₀).mem_nhds (by simp [hnz₀])] with w hw0 hw1 hw2
      by_cases hweq : w = 0
      · simp [hweq, F, C]
      · have hw_lat : w ∉ GaussianLattice := fun hm ↦ hw0 ⟨hm, hweq⟩
        have hw_z₁ : w - z₁ ∉ GaussianLattice := by simpa using hw1
        have hw_z₀ : w - z₀ ∉ GaussianLattice := by simpa using hw2
        have h1 := weierstrassP_pole_cancel (c := gaussianWeierstrassP z₀) hweq
        have hhw : gaussianWeierstrassP (w - z₁) - gaussianWeierstrassP (w - z₀) =
            w ^ 4 * h₄ w := hh₄_eq w
        dsimp [F]; rw [show C w = (gaussianWeierstrassP w - gaussianWeierstrassP z₀) ^ 2 *
          (gaussianWeierstrassP (w - z₁) - gaussianWeierstrassP (w - z₀)) by
            simp [C, hw_lat, hw_z₁, hw_z₀], hhw, ← h1]; ring
    have hC_anz₁ : AnalyticAt ℂ C z₁ := by
      refine (analyticAt_sq_sub_mul_pole hz₁ hz₁_sub).congr ?_
      filter_upwards [ho_lat.mem_nhds hz₁, (ho_shift_sdiff z₁).mem_nhds (by simp),
        (ho_shift z₀).mem_nhds (by simp [hz₁_sub])] with w hw0 hw1 hw2
      by_cases hweq : w = z₁
      · simp [hweq, C, hz₁, hdp_z₁, d]
      · have hw_lat : w ∉ GaussianLattice := hw0
        have hw_z₁ : w - z₁ ∉ GaussianLattice := fun hm ↦ hw1 ⟨hm, sub_ne_zero.mpr hweq⟩
        have hw_z₀ : w - z₀ ∉ GaussianLattice := by simpa using hw2
        simp [hweq, C, hw_lat, hw_z₁, hw_z₀, hp_z₁]
    have hC_anz₀ : AnalyticAt ℂ C z₀ := by
      refine (analyticAt_sq_sub_mul_pole hz₀ hz₀_sub_z₁).neg.congr ?_
      filter_upwards [ho_lat.mem_nhds hz₀, (ho_shift z₁).mem_nhds (by simp [hz₀_sub_z₁]),
        (ho_shift_sdiff z₀).mem_nhds (by simp)] with w hw0 hw1 hw2
      by_cases hweq : w = z₀
      · simp [hweq, C, hz₀, hz₀_sub_z₁, d]
      · have hw_lat : w ∉ GaussianLattice := hw0
        have hw_z₁ : w - z₁ ∉ GaussianLattice := by simpa using hw1
        have hw_z₀ : w - z₀ ∉ GaussianLattice := fun hm ↦ hw2 ⟨hm, sub_ne_zero.mpr hweq⟩
        simp only [Pi.neg_apply, hweq, ↓reduceIte, C, hw_lat, hw_z₁, hw_z₀]; ring
    have hC_diff : Differentiable ℂ C := fun w ↦ by
      by_cases hw0 : w ∈ GaussianLattice
      · exact differentiableAt_of_periodic_shift hC_per (by simpa using hw0) hC_an0
      · by_cases hw1 : w - z₁ ∈ GaussianLattice
        · exact differentiableAt_of_periodic_shift hC_per hw1 hC_anz₁
        · by_cases hw2 : w - z₀ ∈ GaussianLattice
          · exact differentiableAt_of_periodic_shift hC_per hw2 hC_anz₀
          · have han_gen : AnalyticAt ℂ (fun u ↦ (gaussianWeierstrassP u -
                gaussianWeierstrassP z₀) ^ 2 *
                  (gaussianWeierstrassP (u - z₁) - gaussianWeierstrassP (u - z₀))) w :=
              (((hp_an w hw0).sub analyticAt_const).pow 2).mul
                (((hp_an (w - z₁) hw1).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl).sub
                  ((hp_an (w - z₀) hw2).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl))
            refine (han_gen.congr ?_).differentiableAt
            filter_upwards [ho_lat.mem_nhds hw0, (ho_shift z₁).mem_nhds hw1,
              (ho_shift z₀).mem_nhds hw2] with u hu0 hu1 hu2
            have hu0' : u ∉ GaussianLattice := hu0
            have hu1' : u - z₁ ∉ GaussianLattice := by simpa using hu1
            have hu2' : u - z₀ ∉ GaussianLattice := by simpa using hu2
            simp [C, hu0', hu1', hu2']
    have hC_eq := apply_eq_of_gaussianLattice_periodic hC_per hC_diff z₁ z₀
    rw [show C z₁ = d by simp [C, hz₁], show C z₀ = -d by simp [C, hz₀, hz₀_sub_z₁]] at hC_eq
    exact pow_ne_zero 2 hdp_ne (CharZero.eq_neg_self_iff.mp hC_eq)
  · rintro (hsub | hadd)
    · exact weierstrassP_eq_of_sub_mem hsub
    · exact (weierstrassP_eq_of_sub_mem (w := -z₀) (by convert hadd using 1; ring)).trans
        (gaussianWeierstrassP_neg z₀)

/-- `pillowWeierstrassP : PillowSphere → OnePoint ℂ` is injective. -/
theorem pillowWeierstrassP_injective : Function.Injective pillowWeierstrassP := by
  intro x y
  refine pillowSphere_ind (P := fun x ↦ pillowWeierstrassP x = pillowWeierstrassP y → x = y)
    (fun z ↦ pillowSphere_ind (P := fun y ↦
      pillowWeierstrassP (toPillow (toTorus z)) = pillowWeierstrassP y →
        toPillow (toTorus z) = y) (fun z₀ hxy ↦ ?_) y) x
  rw [pillowWeierstrassP_toPillow, pillowWeierstrassP_toPillow,
    torusWeierstrassP_toTorus, torusWeierstrassP_toTorus] at hxy
  rw [toPillow_eq_iff, ← map_neg, toTorus_eq_iff, toTorus_eq_iff, sub_neg_eq_add]
  by_cases hz : z ∈ GaussianLattice <;> by_cases hz₀ : z₀ ∈ GaussianLattice
  · exact Or.inl (sub_mem hz hz₀)
  · rw [extendedWeierstrassP_of_mem hz, extendedWeierstrassP_of_notMem hz₀] at hxy
    exact absurd hxy (OnePoint.infty_ne_coe _)
  · rw [extendedWeierstrassP_of_notMem hz, extendedWeierstrassP_of_mem hz₀] at hxy
    exact absurd hxy (OnePoint.coe_ne_infty _)
  · rw [extendedWeierstrassP_of_notMem hz, extendedWeierstrassP_of_notMem hz₀] at hxy
    exact (gaussianWeierstrassP_eq_iff hz hz₀).mp (OnePoint.coe_injective hxy)

/-- `ptM` is the unique zero of `pillowWeierstrassP` on `PillowSphere`. -/
theorem pillowWeierstrassP_eq_zero_iff (x : PillowSphere) :
    pillowWeierstrassP x = ((0 : ℂ) : OnePoint ℂ) ↔ x = ptM :=
  ⟨fun h ↦ pillowWeierstrassP_injective (h.trans pillowWeierstrassP_ptM.symm),
    fun h ↦ h ▸ pillowWeierstrassP_ptM⟩

/-- `pillowWeierstrassP : PillowSphere → OnePoint ℂ` is surjective. -/
theorem pillowWeierstrassP_surjective : Function.Surjective pillowWeierstrassP := by
  intro y
  cases y using OnePoint.rec with
  | infty => exact ⟨ptInfty, pillowWeierstrassP_ptInfty⟩
  | coe c =>
    suffices hex : ∃ z ∉ GaussianLattice, gaussianWeierstrassP z = c by
      obtain ⟨z, hz, rfl⟩ := hex
      exact ⟨toPillow (toTorus z), pillowWeierstrassP_toPillow_toTorus_of_notMem hz⟩
    by_contra hno; push Not at hno
    classical
    let Q : ℂ → ℂ := fun w ↦
      if w ∈ GaussianLattice then 0 else (gaussianWeierstrassP w - c)⁻¹
    have hQ_per : ∀ (w : ℂ) (l : GaussianLattice), Q (w + l) = Q w := fun w l ↦ by
      simp only [Q, add_coe_mem_gaussianLattice_iff]
      split_ifs <;> [rfl; rw [gaussianWeierstrassP_add_coe]]
    have hQ_an0 : AnalyticAt ℂ Q 0 := by
      let G : ℂ → ℂ := fun w ↦
        w ^ 2 * (1 + w ^ 2 * (gaussianPeriodPair.weierstrassPExcept 0 w - c))⁻¹
      have hG_an : AnalyticAt ℂ G 0 := by
        have hden : AnalyticAt ℂ
            (fun w ↦ 1 + w ^ 2 * (gaussianPeriodPair.weierstrassPExcept 0 w - c)) 0 :=
          analyticAt_const.add (((analyticAt_id.pow 2)).mul
            ((gaussianPeriodPair.analyticAt_weierstrassPExcept 0).sub analyticAt_const))
        exact (analyticAt_id.pow 2).mul (hden.inv (by simp))
      refine hG_an.congr ?_
      have ho0 : IsOpen ((GaussianLattice : Set ℂ) \ {0})ᶜ :=
        gaussianPeriodPair.isOpen_compl_lattice_sdiff
      filter_upwards [ho0.mem_nhds (by simp)] with w hw
      by_cases hw0 : w = 0
      · simp [hw0, G, Q]
      · have hw_notMem : w ∉ GaussianLattice := fun hm ↦ hw ⟨hm, hw0⟩
        dsimp [G]
        rw [← weierstrassP_pole_cancel (c := c) hw0, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hw0), one_mul]
        simp [Q, hw_notMem]
    have hp_an := gaussianPeriodPair.analyticOnNhd_weierstrassP
    have hQ_diff : Differentiable ℂ Q := fun w ↦ by
      by_cases hw : w ∈ GaussianLattice
      · exact differentiableAt_of_periodic_shift hQ_per (by simpa using hw) hQ_an0
      · have han : AnalyticAt ℂ (fun u ↦ (gaussianWeierstrassP u - c)⁻¹) w :=
          ((hp_an w hw).sub analyticAt_const).inv (sub_ne_zero.mpr (hno w hw))
        refine (han.congr ?_).differentiableAt
        filter_upwards [gaussianPeriodPair.isClosed_lattice.isOpen_compl.mem_nhds hw] with u hu
        have hu' : u ∉ GaussianLattice := hu
        simp [Q, hu']
    have hQ_eq := apply_eq_of_gaussianLattice_periodic hQ_per hQ_diff (1 / 2) 0
    have hhalf_notMem : (1 / 2 : ℂ) ∉ GaussianLattice :=
      notMem_gaussianLattice_of_re_half (Or.inl (by simp))
    simp only [Q, hhalf_notMem, ↓reduceIte, zero_mem, inv_eq_zero, sub_eq_zero] at hQ_eq
    exact hno (1 / 2) hhalf_notMem hQ_eq

/-- `pillowWeierstrassP : PillowSphere → OnePoint ℂ` is bijective. -/
theorem pillowWeierstrassP_bijective : Function.Bijective pillowWeierstrassP :=
  ⟨pillowWeierstrassP_injective, pillowWeierstrassP_surjective⟩

/-- Equivalence `PillowSphere ≃ OnePoint ℂ` induced by the Weierstrass `℘`-function,
identifying `𝕊 = 𝕋 / {±1}` with `ℂ ∪ {∞}`. -/
def pillowWeierstrassPEquiv : PillowSphere ≃ OnePoint ℂ :=
  Equiv.ofBijective pillowWeierstrassP pillowWeierstrassP_bijective

/-- Application of `pillowWeierstrassPEquiv` coincides with `pillowWeierstrassP`. -/
@[simp] theorem pillowWeierstrassPEquiv_apply (x : PillowSphere) :
    pillowWeierstrassPEquiv x = pillowWeierstrassP x := by rfl

/-! ### 3. Positivity on `(0, 1/2]`, Exact Half-Axis Images, and Half-Twist Actions -/

/-- The positive real half-axis `H⁺_{℘(p)} := [℘(p), +∞) ∪ {∞}` in `OnePoint ℂ`. -/
def halfAxisRight : Set (OnePoint ℂ) :=
  insert ∞ ((fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ)) '' Set.Ici (gaussianWeierstrassP (1 / 2)).re)

/-- The negative real half-axis `H^{℘(n)}_- := (-∞, ℘(n)] ∪ {∞}` in `OnePoint ℂ`. -/
def halfAxisLeft : Set (OnePoint ℂ) :=
  insert ∞
    ((fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ)) '' Set.Iic (gaussianWeierstrassP (Complex.I / 2)).re)

/-- The negative imaginary half-axis `V_- := (-∞, 0] i ∪ {∞}` in `OnePoint ℂ`. -/
def halfAxisDown : Set (OnePoint ℂ) :=
  insert ∞ ((fun t : ℝ ↦ (((t : ℂ) * Complex.I : ℂ) : OnePoint ℂ)) '' Set.Iic 0)

/-- The positive imaginary half-axis `V⁺ := [0, +∞) i ∪ {∞}` in `OnePoint ℂ`. -/
def halfAxisUp : Set (OnePoint ℂ) :=
  insert ∞ ((fun t : ℝ ↦ (((t : ℂ) * Complex.I : ℂ) : OnePoint ℂ)) '' Set.Ici 0)

/-- Definitional unfolding of `halfAxisRight`. -/
theorem halfAxisRight_def : halfAxisRight = insert ∞
    ((fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ)) '' Set.Ici (gaussianWeierstrassP (1 / 2)).re) := by rfl

/-- Definitional unfolding of `halfAxisLeft`. -/
theorem halfAxisLeft_def : halfAxisLeft = insert ∞ ((fun t : ℝ ↦ ((t : ℂ) : OnePoint ℂ)) ''
    Set.Iic (gaussianWeierstrassP (Complex.I / 2)).re) := by rfl

/-- Definitional unfolding of `halfAxisDown`. -/
theorem halfAxisDown_def : halfAxisDown =
    insert ∞ ((fun t : ℝ ↦ (((t : ℂ) * Complex.I : ℂ) : OnePoint ℂ)) '' Set.Iic 0) := by rfl

/-- Definitional unfolding of `halfAxisUp`. -/
theorem halfAxisUp_def : halfAxisUp =
    insert ∞ ((fun t : ℝ ↦ (((t : ℂ) * Complex.I : ℂ) : OnePoint ℂ)) '' Set.Ici 0) := by rfl

private lemma exists_small_lt_of_continuousAt_zero {f : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hf0 : f 0 = 0) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < s ∧ δ ≤ b ∧ |f δ| < 1 := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.continuousAt_iff.mp hf 1 zero_lt_one
  refine ⟨min (s / 2) (min (r₁ / 2) b), by positivity, (min_le_left _ _).trans_lt (by linarith),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  have hpos : 0 < min (s / 2) (min (r₁ / 2) b) := by positivity
  have hlt : min (s / 2) (min (r₁ / 2) b) < r₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  simpa [hf0, Real.dist_eq, abs_of_pos hpos] using
    hball (x := min (s / 2) (min (r₁ / 2) b)) (by simp [abs_of_pos hpos, hlt])

private lemma exists_small_real_weierstrassP_gt {s M : ℝ} (hs : 0 < s) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ δ < s ∧ M < (gaussianWeierstrassP δ).re := by
  have h1 : ContinuousAt (gaussianPeriodPair.weierstrassPExcept 0) (Complex.ofReal 0) := by
    simpa using (gaussianPeriodPair.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt
  have hcont : ContinuousAt (fun u : ℝ ↦ (gaussianPeriodPair.weierstrassPExcept 0 (u : ℂ)).re) 0 :=
    Complex.continuous_re.continuousAt.comp (h1.comp Complex.continuous_ofReal.continuousAt)
  obtain ⟨δ, hδ_pos, hδ_lt_s, hδ_small, hδ_exc⟩ := exists_small_lt_of_continuousAt_zero
    hcont (by simp) hs (b := 1 / (Real.sqrt (M + 2) + 1)) (by positivity)
  refine ⟨δ, hδ_pos, hδ_lt_s, ?_⟩
  have hadd : gaussianPeriodPair.weierstrassPExcept 0 (δ : ℂ) + 1 / (δ : ℂ) ^ 2 =
      gaussianWeierstrassP (δ : ℂ) := by simpa using gaussianPeriodPair.weierstrassPExcept_add 0 δ
  have hre_add : (gaussianWeierstrassP δ).re =
      (gaussianPeriodPair.weierstrassPExcept 0 δ).re + 1 / δ ^ 2 := by rw [← hadd]; simp [sq]
  have hsq_pos : 0 < M + 2 := by linarith
  have h1 : δ * (Real.sqrt (M + 2) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ_small
  have h3 : δ ^ 2 * (M + 2) < 1 := by
    calc δ ^ 2 * (M + 2) = (δ * Real.sqrt (M + 2)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hsq_pos.le]
      _ < 1 ^ 2 := by nlinarith [mul_pos hδ_pos (Real.sqrt_pos.mpr hsq_pos)]
      _ = 1 := one_pow 2
  linarith [(abs_lt.mp hδ_exc).1,
    (lt_div_iff₀ (sq_pos_of_pos hδ_pos)).mpr (by linarith : (M + 2) * δ ^ 2 < 1)]

private lemma exists_small_diagPlus_weierstrassP_im_lt {s M : ℝ} (hs : 0 < s) (hM : M ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < s ∧ (gaussianWeierstrassP ((δ : ℂ) * (1 + Complex.I))).im < M := by
  have hcont : ContinuousAt
      (fun u : ℝ ↦ (gaussianPeriodPair.weierstrassPExcept 0 ((u : ℂ) * (1 + Complex.I))).im) 0 :=
    Complex.continuous_im.continuousAt.comp
      (((gaussianPeriodPair.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt.comp_of_eq
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const) (by simp)))
  obtain ⟨δ, hδ_pos, hδ_lt_s, hδ_small, hδ_exc⟩ := exists_small_lt_of_continuousAt_zero
    hcont (by simp) hs (b := 1 / (Real.sqrt (2 * (-M + 2)) + 1)) (by positivity)
  refine ⟨δ, hδ_pos, hδ_lt_s, ?_⟩
  have hadd : gaussianPeriodPair.weierstrassPExcept 0 ((δ : ℂ) * (1 + Complex.I)) +
      1 / ((δ : ℂ) * (1 + Complex.I)) ^ 2 = gaussianWeierstrassP ((δ : ℂ) * (1 + Complex.I)) := by
    simpa using gaussianPeriodPair.weierstrassPExcept_add 0 ((δ : ℂ) * (1 + Complex.I))
  have him_pole : (1 / ((δ : ℂ) * (1 + Complex.I)) ^ 2).im = -(1 / (2 * δ ^ 2)) := by
    have hsq : ((δ : ℂ) * (1 + Complex.I)) ^ 2 = ((2 * δ ^ 2 : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp [sq]) (by simp [sq]; ring)
    rw [hsq, one_div, mul_inv, Complex.inv_I]; simp [sq]
  have hpos : 0 < 2 * (-M + 2) := by linarith
  have h1 : δ * (Real.sqrt (2 * (-M + 2)) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ_small
  have h3 : 2 * δ ^ 2 * (-M + 2) < 1 := by
    calc 2 * δ ^ 2 * (-M + 2) = (δ * Real.sqrt (2 * (-M + 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpos.le]; ring
      _ < 1 ^ 2 := by nlinarith [mul_pos hδ_pos (Real.sqrt_pos.mpr hpos)]
      _ = 1 := one_pow 2
  have him_add : (gaussianWeierstrassP ((δ : ℂ) * (1 + Complex.I))).im =
      (gaussianPeriodPair.weierstrassPExcept 0 ((δ : ℂ) * (1 + Complex.I))).im +
        (1 / ((δ : ℂ) * (1 + Complex.I)) ^ 2).im := by rw [← hadd, Complex.add_im]
  linarith [(abs_lt.mp hδ_exc).2,
    (lt_div_iff₀ (by positivity : 0 < 2 * δ ^ 2)).mpr (by linarith : (-M + 2) * (2 * δ ^ 2) < 1)]

private lemma continuousOn_weierstrassP_real_re {δ s : ℝ} (hδ : 0 < δ) (hs : s < 1) :
    ContinuousOn (fun u : ℝ ↦ (gaussianWeierstrassP u).re) (Set.Icc δ s) :=
  Complex.continuous_re.comp_continuousOn
    (gaussianPeriodPair.analyticOnNhd_weierstrassP.differentiableOn.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun u hu ↦
        notMem_gaussianLattice_of_re_unit (by simpa using hδ.trans_le hu.1)
          (by simpa using hu.2.trans_lt hs))

private lemma continuousOn_weierstrassP_diagPlus_im {δ s : ℝ} (hδ : 0 < δ) (hs : s < 1) :
    ContinuousOn (fun u : ℝ ↦ (gaussianWeierstrassP ((u : ℂ) * (1 + Complex.I))).im)
      (Set.Icc δ s) :=
  Complex.continuous_im.comp_continuousOn
    (gaussianPeriodPair.analyticOnNhd_weierstrassP.differentiableOn.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) fun u hu ↦
        notMem_gaussianLattice_of_re_unit (by simpa using hδ.trans_le hu.1)
          (by simpa using hu.2.trans_lt hs))

private lemma diagPlus_re_eq_zero {w : ℂ} (hw : w.re = w.im) :
    (gaussianWeierstrassP w).re = 0 := by
  have hfix : Complex.I * starRingEnd ℂ w = w := Complex.ext (by simp [hw]) (by simp [hw])
  have hmul := gaussianWeierstrassP_mul_I (starRingEnd ℂ w)
  rw [hfix, gaussianWeierstrassP_conj] at hmul
  have := congr_arg Complex.re hmul; simp at this; linarith

private lemma weierstrassP_real_ge_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (gaussianWeierstrassP (1 / 2)).re ≤ (gaussianWeierstrassP t).re := by
  suffices hhalf : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      (gaussianWeierstrassP (1 / 2)).re ≤ (gaussianWeierstrassP s).re by
    by_cases hle : t ≤ 1 / 2
    · exact hhalf t ht0 hle
    · rw [weierstrassP_eq_of_sub_mem (z := (t : ℂ)) (w := -((1 - t : ℝ) : ℂ))
        (by convert one_mem_gaussianLattice using 1; push_cast; ring), gaussianWeierstrassP_neg]
      exact hhalf (1 - t) (by linarith) (by linarith)
  intro s hs0 hs1; rcases eq_or_lt_of_le hs1 with rfl | hslt
  · norm_num
  obtain ⟨δ, hδ_pos, hδ_lt_s, hδ_gt⟩ :=
    exists_small_real_weierstrassP_gt hs0 gaussianWeierstrassP_half_re_pos
  by_contra hlt; push Not at hlt
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hδ_lt_s.le
    (continuousOn_weierstrassP_real_re hδ_pos (hslt.trans (by norm_num))) ⟨hlt.le, hδ_gt.le⟩
  have hu0 := hδ_pos.trans_le hu_mem.1; have hu1 := hu_mem.2.trans_lt hslt
  have hc := gaussianWeierstrassP_conj u; simp only [Complex.conj_ofReal] at hc
  have hu_eq_c : gaussianWeierstrassP (u : ℂ) = gaussianWeierstrassP (1 / 2) :=
    Complex.ext (by simpa using hu_eq)
      ((Complex.conj_eq_iff_im.mp hc.symm).trans gaussianWeierstrassP_half_im_eq_zero.symm)
  exact notMem_gaussianLattice_of_re_sub_half_unit (by simpa using hu0) (by simpa using hu1)
    (eq_half_period_of_weierstrassP_eq (Or.inl rfl)
      (notMem_gaussianLattice_of_re_unit (by simpa using hu0)
        (by simpa using hu1.trans (by norm_num))) hu_eq_c)

/-- On the half-open real segment `(0, 1/2]`, `℘` takes strictly positive real values. -/
theorem gaussianWeierstrassP_real_pos_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (gaussianWeierstrassP t).im = 0 ∧ 0 < (gaussianWeierstrassP t).re := by
  have hc := gaussianWeierstrassP_conj t; simp only [Complex.conj_ofReal] at hc
  exact ⟨Complex.conj_eq_iff_im.mp hc.symm, gaussianWeierstrassP_half_re_pos.trans_le
    (weierstrassP_real_ge_half ht.1 (ht.2.trans_lt (by norm_num)))⟩

private lemma weierstrassP_diagPlus_im_le_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (gaussianWeierstrassP ((t : ℂ) * (1 + Complex.I))).im ≤ 0 := by
  suffices hhalf : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      (gaussianWeierstrassP ((s : ℂ) * (1 + Complex.I))).im ≤ 0 by
    by_cases hle : t ≤ 1 / 2
    · exact hhalf t ht0 hle
    · rw [weierstrassP_eq_of_sub_mem (z := (t : ℂ) * (1 + Complex.I))
        (w := -(((1 - t : ℝ) : ℂ) * (1 + Complex.I)))
        (by convert add_mem one_mem_gaussianLattice I_mem_gaussianLattice using 1; push_cast; ring),
        gaussianWeierstrassP_neg]
      exact hhalf (1 - t) (by linarith) (by linarith)
  intro s hs0 hs1; rcases eq_or_lt_of_le hs1 with rfl | hslt
  · rw [show ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) = (1 + Complex.I) / 2 by norm_num; ring,
      gaussianWeierstrassP_half_one_add_I]; simp
  obtain ⟨δ, hδ_pos, hδ_lt_s, hδ_neg⟩ := exists_small_diagPlus_weierstrassP_im_lt hs0 le_rfl
  by_contra hgt; push Not at hgt
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hδ_lt_s.le
    (continuousOn_weierstrassP_diagPlus_im hδ_pos (hslt.trans (by norm_num))) ⟨hδ_neg.le, hgt.le⟩
  have hu0 := hδ_pos.trans_le hu_mem.1; have hu1 := hu_mem.2.trans_lt hslt
  have hdiff := (gaussianWeierstrassP_eq_zero_iff
    (notMem_gaussianLattice_of_re_unit (by simpa using hu0)
      (by simpa using hu1.trans (by norm_num)))).mp
    (Complex.ext (diagPlus_re_eq_zero (by simp)) hu_eq)
  have hsub_eq : ((u : ℂ) * (1 + Complex.I) - (1 + Complex.I) / 2).re =
      ((u : ℂ) - 1 / 2).re := by simp
  exact notMem_gaussianLattice_of_re_sub_half_unit (z := (u : ℂ)) (by simpa using hu0)
    (by simpa using hu1) ((mem_gaussianLattice_iff ((u : ℂ) - 1 / 2)).mpr
      ⟨by rw [← hsub_eq]; exact ((mem_gaussianLattice_iff _).mp hdiff).1, ⟨0, by simp⟩⟩)

/-- `pillowWeierstrassP` maps `circleT` into `halfAxisRight = [℘(p), +∞) ∪ {∞}`. -/
theorem mapsTo_pillowWeierstrassP_circleT :
    Set.MapsTo (pillowWeierstrassP ∘ toPillow) circleT halfAxisRight := by
  rw [circleT_def, halfAxisRight_def]
  rintro x ⟨w, hw, rfl⟩; change w.im = 0 at hw
  simp only [Function.comp_apply, pillowWeierstrassP_toPillow, torusWeierstrassP_toTorus]
  by_cases hlat : w ∈ GaussianLattice
  · rw [extendedWeierstrassP_of_mem hlat]; exact Set.mem_insert _ _
  · rw [extendedWeierstrassP_of_notMem hlat]; apply Set.mem_insert_of_mem
    have hconj := gaussianWeierstrassP_conj w; rw [Complex.conj_eq_iff_im.mpr hw] at hconj
    obtain ⟨k, t, ht0, ht1, htk⟩ := exists_fract_shift fun k h ↦
      hlat ((mem_gaussianLattice_iff w).mpr ⟨⟨k, h⟩, ⟨0, by simpa using hw⟩⟩)
    refine ⟨(gaussianWeierstrassP w).re, ?_,
      congr_arg OnePoint.some (Complex.ext (by simp)
        (by simp [Complex.conj_eq_iff_im.mp hconj.symm]))⟩
    rw [weierstrassP_eq_of_sub_mem (z := w) (w := (t : ℂ))
      ((mem_gaussianLattice_iff _).mpr ⟨⟨k, by simp [htk]⟩, ⟨0, by simp [hw]⟩⟩)]
    exact weierstrassP_real_ge_half ht0 ht1

/-- `pillowWeierstrassP` maps `diagPlus` into `halfAxisDown = (-∞, 0] i ∪ {∞}`. -/
theorem mapsTo_pillowWeierstrassP_diagPlus :
    Set.MapsTo (pillowWeierstrassP ∘ toPillow) diagPlus halfAxisDown := by
  rw [diagPlus_def, halfAxisDown_def]
  rintro x ⟨w, hw, rfl⟩; change w.re = w.im at hw
  simp only [Function.comp_apply, pillowWeierstrassP_toPillow, torusWeierstrassP_toTorus]
  by_cases hlat : w ∈ GaussianLattice
  · rw [extendedWeierstrassP_of_mem hlat]; exact Set.mem_insert _ _
  · rw [extendedWeierstrassP_of_notMem hlat]; apply Set.mem_insert_of_mem
    obtain ⟨k, t, ht0, ht1, htk⟩ := exists_fract_shift fun k h ↦
      hlat ((mem_gaussianLattice_iff w).mpr ⟨⟨k, h⟩, ⟨k, by linarith⟩⟩)
    refine ⟨(gaussianWeierstrassP w).im, ?_,
      congr_arg OnePoint.some (Complex.ext (by simp [diagPlus_re_eq_zero hw]) (by simp))⟩
    rw [Set.mem_Iic, weierstrassP_eq_of_sub_mem (z := w) (w := (t : ℂ) * (1 + Complex.I))
      ((mem_gaussianLattice_iff _).mpr ⟨⟨k, by simp [htk]⟩, ⟨k, by simp; linarith⟩⟩)]
    exact weierstrassP_diagPlus_im_le_zero ht0 ht1

/-- Exact image of `pillowCircleT` under `pillowWeierstrassP`:
`℘(𝐭) = H⁺_{℘(p)} = [℘(p), +∞) ∪ {∞}`. -/
theorem image_pillowWeierstrassP_pillowCircleT :
    pillowWeierstrassP '' pillowCircleT = halfAxisRight := by
  apply Set.Subset.antisymm
  · rw [pillowCircleT_def, ← Set.image_comp]; exact mapsTo_pillowWeierstrassP_circleT.image_subset
  · rw [halfAxisRight_def, pillowCircleT_def, circleT_def]
    rintro z (rfl | ⟨y, hy, rfl⟩)
    · refine ⟨ptInfty, ⟨0, ⟨0, by simp, map_zero toTorus⟩, ?_⟩, pillowWeierstrassP_ptInfty⟩
      rw [ptInfty_def, ptInftyTorus_def]
    · obtain ⟨δ, hδ_pos, hδ_lt, hδ_gt⟩ := exists_small_real_weierstrassP_gt
        (by norm_num : (0 : ℝ) < 1 / 2) (gaussianWeierstrassP_half_re_pos.trans_le hy)
      have h12 : (gaussianWeierstrassP ((1 / 2 : ℝ) : ℂ)).re ≤ y := by
        rwa [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
      obtain ⟨u, hu_mem, hu_re⟩ := intermediate_value_Icc' hδ_lt.le
        (continuousOn_weierstrassP_real_re hδ_pos (by norm_num)) ⟨h12, hδ_gt.le⟩
      have hu_Ioc : u ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hδ_pos.trans_le hu_mem.1, hu_mem.2⟩
      have hu_notMem : (u : ℂ) ∉ GaussianLattice :=
        notMem_gaussianLattice_of_re_unit (by simpa using hu_Ioc.1)
          (by simpa using hu_Ioc.2.trans_lt (by norm_num))
      refine ⟨toPillow (toTorus u), ⟨toTorus u, ⟨u, by simp, rfl⟩, rfl⟩, ?_⟩
      rw [pillowWeierstrassP_toPillow_toTorus_of_notMem hu_notMem]
      exact congr_arg OnePoint.some (Complex.ext (by simpa using hu_re)
        (by simpa using (gaussianWeierstrassP_real_pos_of_mem_Ioc hu_Ioc).1))

/-- Exact image of `pillowDiagPlus` under `pillowWeierstrassP`:
`℘(Δ₊) = V_- = (-∞, 0] i ∪ {∞}`. -/
theorem image_pillowWeierstrassP_pillowDiagPlus :
    pillowWeierstrassP '' pillowDiagPlus = halfAxisDown := by
  apply Set.Subset.antisymm
  · rw [pillowDiagPlus_def, ← Set.image_comp]; exact mapsTo_pillowWeierstrassP_diagPlus.image_subset
  · rw [halfAxisDown_def, pillowDiagPlus_def, diagPlus_def]
    rintro z (rfl | ⟨y, hy, rfl⟩)
    · refine ⟨ptInfty, ⟨0, ⟨0, by simp, map_zero toTorus⟩, ?_⟩, pillowWeierstrassP_ptInfty⟩
      rw [ptInfty_def, ptInftyTorus_def]
    · obtain ⟨δ, hδ_pos, hδ_lt, hδ_neg⟩ :=
        exists_small_diagPlus_weierstrassP_im_lt (by norm_num : (0 : ℝ) < 1 / 2) hy
      have hy_half : y ≤ (gaussianWeierstrassP (((1 / 2 : ℝ) : ℂ) * (1 + Complex.I))).im := by
        rw [show ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) = (1 + Complex.I) / 2 by norm_num; ring,
          gaussianWeierstrassP_half_one_add_I, Complex.zero_im]; exact hy
      obtain ⟨u, hu_mem, hu_im⟩ := intermediate_value_Icc hδ_lt.le
        (continuousOn_weierstrassP_diagPlus_im hδ_pos (by norm_num)) ⟨hδ_neg.le, hy_half⟩
      let w : ℂ := (u : ℂ) * (1 + Complex.I)
      have hw_notMem : w ∉ GaussianLattice :=
        notMem_gaussianLattice_of_re_unit (by simpa [w] using hδ_pos.trans_le hu_mem.1)
          (by simpa [w] using hu_mem.2.trans_lt (by norm_num))
      refine ⟨toPillow (toTorus w), ⟨toTorus w, ⟨w, by simp [w], rfl⟩, rfl⟩, ?_⟩
      rw [pillowWeierstrassP_toPillow_toTorus_of_notMem hw_notMem]
      exact congr_arg OnePoint.some
        (Complex.ext (by simp [diagPlus_re_eq_zero (w := w) (by simp [w])]) (by simp [w, hu_im]))

private def negOnePoint : OnePoint ℂ → OnePoint ℂ
  | ∞ => ∞ | (z : ℂ) => ((-z : ℂ) : OnePoint ℂ)

private lemma pillowWeierstrassP_matS_smul (x : PillowSphere) :
    pillowWeierstrassP (matS • x) = negOnePoint (pillowWeierstrassP x) := by
  refine pillowSphere_ind (P := fun x ↦
    pillowWeierstrassP (matS • x) = negOnePoint (pillowWeierstrassP x)) (fun z ↦ ?_) x
  rw [sl2_smul_toPillow, sl2_smul_toTorus, sl2ActComplex_matS, pillowWeierstrassP_toPillow,
    pillowWeierstrassP_toPillow, torusWeierstrassP_toTorus, torusWeierstrassP_toTorus]
  by_cases hz : z ∈ GaussianLattice
  · rw [extendedWeierstrassP_of_mem ((mul_I_mem_gaussianLattice_iff z).mpr hz),
      extendedWeierstrassP_of_mem hz]; rfl
  · rw [extendedWeierstrassP_of_notMem (mt (mul_I_mem_gaussianLattice_iff z).mp hz),
      extendedWeierstrassP_of_notMem hz, gaussianWeierstrassP_mul_I]; rfl

/-- Exact image of `pillowCircleU` under `pillowWeierstrassP`:
`℘(𝐮) = H^{℘(n)}_- = (-∞, ℘(n)] ∪ {∞}`. -/
theorem image_pillowWeierstrassP_pillowCircleU :
    pillowWeierstrassP '' pillowCircleU = halfAxisLeft := by
  rw [← matS_image_pillowCircleT, ← Set.image_comp,
    show pillowWeierstrassP ∘ (matS • ·) = negOnePoint ∘ pillowWeierstrassP from
      funext pillowWeierstrassP_matS_smul,
    Set.image_comp, image_pillowWeierstrassP_pillowCircleT, halfAxisRight_def, halfAxisLeft_def,
    Set.image_insert_eq, Set.image_image]
  congr 1; ext z; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic,
    gaussianWeierstrassP_half_I_eq_neg, Complex.neg_re, negOnePoint]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨-t, by linarith, by simpa using h⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨-t, by linarith, by simpa using h⟩⟩

/-- Exact image of `pillowDiagMinus` under `pillowWeierstrassP`:
`℘(Δ₋) = V⁺ = [0, +∞) i ∪ {∞}`. -/
theorem image_pillowWeierstrassP_pillowDiagMinus :
    pillowWeierstrassP '' pillowDiagMinus = halfAxisUp := by
  rw [← matS_image_pillowDiagPlus, ← Set.image_comp,
    show pillowWeierstrassP ∘ (matS • ·) = negOnePoint ∘ pillowWeierstrassP from
      funext pillowWeierstrassP_matS_smul,
    Set.image_comp, image_pillowWeierstrassP_pillowDiagPlus, halfAxisDown_def, halfAxisUp_def,
    Set.image_insert_eq, Set.image_image]
  congr 1; ext z; simp only [Set.mem_image, Set.mem_Iic, Set.mem_Ici, negOnePoint]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨-t, by linarith, by rw [← h]; push_cast; congr 1; ring⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨-t, by linarith, by rw [← h]; push_cast; congr 1; ring⟩⟩

/-- `pillowWeierstrassP` maps `circleU` into `halfAxisLeft = (-∞, ℘(n)] ∪ {∞}`. -/
theorem mapsTo_pillowWeierstrassP_circleU :
    Set.MapsTo (pillowWeierstrassP ∘ toPillow) circleU halfAxisLeft := by
  rw [Set.mapsTo_iff_image_subset, Set.image_comp, ← pillowCircleU_def,
    image_pillowWeierstrassP_pillowCircleU]

/-- `pillowWeierstrassP` maps `diagMinus` into `halfAxisUp = [0, +∞) i ∪ {∞}`. -/
theorem mapsTo_pillowWeierstrassP_diagMinus :
    Set.MapsTo (pillowWeierstrassP ∘ toPillow) diagMinus halfAxisUp := by
  rw [Set.mapsTo_iff_image_subset, Set.image_comp, ← pillowDiagMinus_def,
    image_pillowWeierstrassP_pillowDiagMinus]

/-- Action of `SL(2, ℤ)` on `OnePoint ℂ = ℂ ∪ {∞}` transported from `PillowSphere` along
`pillowWeierstrassPEquiv`. -/
def sl2ActOnePoint (M : SL(2, ℤ)) (z : OnePoint ℂ) : OnePoint ℂ :=
  pillowWeierstrassPEquiv (M • pillowWeierstrassPEquiv.symm z)

/-- `sl2ActOnePoint` intertwines `pillowWeierstrassP` with `SL(2, ℤ)` on `PillowSphere`. -/
@[simp] theorem sl2ActOnePoint_pillowWeierstrassP (M : SL(2, ℤ)) (x : PillowSphere) :
    sl2ActOnePoint M (pillowWeierstrassP x) = pillowWeierstrassP (M • x) := by
  simp [sl2ActOnePoint, ← pillowWeierstrassPEquiv_apply]

/-- `sl2ActOnePoint M` fixes `∞`. -/
@[simp] theorem sl2ActOnePoint_infty (M : SL(2, ℤ)) : sl2ActOnePoint M ∞ = ∞ := by
  rw [← pillowWeierstrassP_ptInfty, sl2ActOnePoint_pillowWeierstrassP, sl2_smul_ptInfty]

/-- `1 ∈ SL(2, ℤ)` acts trivially via `sl2ActOnePoint`. -/
@[simp] theorem sl2ActOnePoint_one (z : OnePoint ℂ) : sl2ActOnePoint 1 z = z := by
  obtain ⟨x, rfl⟩ := pillowWeierstrassP_surjective z; simp

/-- `sl2ActOnePoint` respects multiplication in `SL(2, ℤ)`. -/
theorem sl2ActOnePoint_mul (M N : SL(2, ℤ)) (z : OnePoint ℂ) :
    sl2ActOnePoint (M * N) z = sl2ActOnePoint M (sl2ActOnePoint N z) := by
  obtain ⟨x, rfl⟩ := pillowWeierstrassP_surjective z; simp [mul_smul]

private lemma image_sl2ActOnePoint_image_pwp (M : SL(2, ℤ)) (S : Set PillowSphere) :
    sl2ActOnePoint M '' (pillowWeierstrassP '' S) = pillowWeierstrassP '' ((M • ·) '' S) := by
  simp [Set.image_image]

/-- Under `sl2ActOnePoint`, `matA` fixes `H⁺_{℘(p)}`. -/
theorem sl2ActOnePoint_matA_halfAxisRight : sl2ActOnePoint matA '' halfAxisRight = halfAxisRight :=
  by rw [← image_pillowWeierstrassP_pillowCircleT, image_sl2ActOnePoint_image_pwp,
    matA_image_pillowCircleT]

/-- Under `sl2ActOnePoint`, `matA` maps `H^{℘(n)}_-` onto `V⁺`. -/
theorem sl2ActOnePoint_matA_halfAxisLeft : sl2ActOnePoint matA '' halfAxisLeft = halfAxisUp := by
  rw [← image_pillowWeierstrassP_pillowCircleU, image_sl2ActOnePoint_image_pwp,
    matA_image_pillowCircleU, image_pillowWeierstrassP_pillowDiagMinus]

/-- Under `sl2ActOnePoint`, `matA` maps `V_-` onto `H^{℘(n)}_-`. -/
theorem sl2ActOnePoint_matA_halfAxisDown : sl2ActOnePoint matA '' halfAxisDown = halfAxisLeft := by
  rw [← image_pillowWeierstrassP_pillowDiagPlus, image_sl2ActOnePoint_image_pwp,
    matA_image_pillowDiagPlus, image_pillowWeierstrassP_pillowCircleU]

/-- Under `sl2ActOnePoint`, `matB` fixes `H^{℘(n)}_-`. -/
theorem sl2ActOnePoint_matB_halfAxisLeft : sl2ActOnePoint matB '' halfAxisLeft = halfAxisLeft := by
  rw [← image_pillowWeierstrassP_pillowCircleU, image_sl2ActOnePoint_image_pwp,
    matB_image_pillowCircleU]

/-- Under `sl2ActOnePoint`, `matB` maps `H⁺_{℘(p)}` onto `V_-`. -/
theorem sl2ActOnePoint_matB_halfAxisRight : sl2ActOnePoint matB '' halfAxisRight = halfAxisDown :=
  by rw [← image_pillowWeierstrassP_pillowCircleT, image_sl2ActOnePoint_image_pwp,
    matB_image_pillowCircleT, image_pillowWeierstrassP_pillowDiagPlus]

/-- Under `sl2ActOnePoint`, `matB` maps `V⁺` onto `H⁺_{℘(p)}`. -/
theorem sl2ActOnePoint_matB_halfAxisUp : sl2ActOnePoint matB '' halfAxisUp = halfAxisRight := by
  rw [← image_pillowWeierstrassP_pillowDiagMinus, image_sl2ActOnePoint_image_pwp,
    matB_image_pillowDiagMinus, image_pillowWeierstrassP_pillowCircleT]

end

end Papers.arxiv_2506_19371
