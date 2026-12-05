module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Geometry.Complex.LempertManifold
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Kosiński–Zwonek Domains, Tridisc C-Sets, Tautness, and Möbius Transport

Formalizes the tridisc C-set `M_α ⊆ 𝔻³`, domain `D_{a,b} ⊆ 𝔻²`, biholomorphism
`D_{a,b} ≃ M_{(a,b,1)}`, tautness of `D_{a,b}` under `FormsTriangleSides ![a, b, 1]`, Möbius
transport on `M_α`, `D_{1/2, 1/2} = 𝔻²`, and counterexamples to the `F₃` denominator typo, proved
in Lean with standard Lean axioms.

## Source correspondence (`main.tex`, Section 1.2)

- `main.tex` L135: `cSetPoly`, `tridiscCSet`.
- `main.tex` L136: `kzFirstMap`, `kzSecondMap`, `kzThirdMap`,
  `isBiholomorphicOn_kzLift_tridiscCSet`.
- `main.tex` L151: `kzDomainSet`, `kzDomainOpens`, `formsTriangleSides`, `FormsTriangleSides`.
- `main.tex` L156: `kzDomainSet_half_half_eq_ball`.

## Formalization Notes

- `main.tex` L136 swaps `z₁, z₂` in the denominator of `F₃` (`conj b · z₂ + conj a · z₁ - 1` vs
  `conj b · z₁ + conj a · z₂ - 1` at `main.tex` L151 and `M_{(a,b,1)}` at `main.tex` L135). For
  `kzThirdMapTypo`, the denominator vanishes at `(1/2, 0)` when `(a, b) = (2, -3/2)`
  (`exists_kzThirdMapTypo_denom_zero`), and `‖F₃‖ > 1` at `(7/10, -7/10)` when `(a, b) = (1, 1/2)`
  (`exists_kzThirdMapTypo_norm_gt_one`).
-/

public section

namespace Papers.arxiv_2509_05480

open Complex Metric Set TopologicalSpace
open scoped ComplexConjugate Topology

/-! ### Triangle inequalities and the Heron quartic -/

/-- Strict triangle inequalities on three real numbers: each is less than the sum of the others. -/
def formsTriangleSides (x y z : ℝ) : Prop := x < y + z ∧ y < x + z ∧ z < x + y

/-- Definitional unfolding of `formsTriangleSides`. -/
theorem formsTriangleSides_def (x y z : ℝ) :
    formsTriangleSides x y z = (x < y + z ∧ y < x + z ∧ z < x + y) := by rfl

/-- Equivalence characterization of `formsTriangleSides`. -/
@[simp, grind =] theorem formsTriangleSides_iff {x y z : ℝ} :
    formsTriangleSides x y z ↔ x < y + z ∧ y < x + z ∧ z < x + y := by rfl

/-- Strict triangle condition on the norms of `α : Fin 3 → ℂ`. -/
def FormsTriangleSides (α : Fin 3 → ℂ) : Prop := formsTriangleSides ‖α 0‖ ‖α 1‖ ‖α 2‖

/-- Definitional unfolding of `FormsTriangleSides`. -/
theorem formsTriangleSides_finThree_def (α : Fin 3 → ℂ) :
    FormsTriangleSides α = formsTriangleSides ‖α 0‖ ‖α 1‖ ‖α 2‖ := by rfl

/-- Equivalence characterization of `FormsTriangleSides`. -/
@[simp, grind =] theorem formsTriangleSides_finThree_iff {α : Fin 3 → ℂ} :
    FormsTriangleSides α ↔ formsTriangleSides ‖α 0‖ ‖α 1‖ ‖α 2‖ := by rfl

/-- The Heron quartic `2(x²y² + y²z² + z²x²) - (x⁴ + y⁴ + z⁴)`. -/
def heronQuartic (x y z : ℝ) : ℝ :=
  2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - (x ^ 4 + y ^ 4 + z ^ 4)

/-- Definitional unfolding of `heronQuartic`. -/
theorem heronQuartic_def (x y z : ℝ) : heronQuartic x y z =
    2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - (x ^ 4 + y ^ 4 + z ^ 4) := by rfl

/-- Factorization of the Heron quartic into four linear triangle-inequality factors. -/
theorem heronQuartic_eq_prod (x y z : ℝ) :
    heronQuartic x y z = (x + y + z) * (y + z - x) * (x + z - y) * (x + y - z) := by
  rw [heronQuartic_def]; ring

/-- Nonnegative reals satisfy `formsTriangleSides` iff their Heron quartic is strictly positive. -/
theorem formsTriangleSides_iff_heronQuartic_pos {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) : formsTriangleSides x y z ↔ 0 < heronQuartic x y z := by
  rw [formsTriangleSides_iff, heronQuartic_eq_prod]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr h1))
    (sub_pos.mpr h2)) (sub_pos.mpr h3), fun hpos ↦ ?_⟩
  have hsum : 0 < x + y + z := (by linarith : 0 ≤ x + y + z).lt_of_ne' fun h0 ↦ by
    rw [h0, zero_mul, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hprod : 0 < (y + z - x) * (x + z - y) * (x + y - z) :=
    (mul_pos_iff_of_pos_left hsum).mp (by linarith [hpos])
  by_contra hnot; simp only [not_and_or, not_lt] at hnot
  rcases hnot with h | h | h
  · nlinarith [mul_nonneg (show 0 ≤ x + z - y by linarith) (show 0 ≤ x + y - z by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ y + z - x by linarith) (show 0 ≤ x + y - z by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ y + z - x by linarith) (show 0 ≤ x + z - y by linarith)]

/-- Every entry of a triple satisfying `FormsTriangleSides` has strictly positive norm. -/
theorem norm_pos_of_formsTriangleSides {α : Fin 3 → ℂ} (hα : FormsTriangleSides α) :
    ∀ i : Fin 3, 0 < ‖α i‖ := by
  obtain ⟨h0, h1, h2⟩ := formsTriangleSides_finThree_iff.mp hα
  intro i; fin_cases i <;> dsimp <;> linarith

/-- `FormsTriangleSides` is invariant under coordinate permutations of `Fin 3`. -/
theorem formsTriangleSides_comp_perm {α : Fin 3 → ℂ} (σ : Equiv.Perm (Fin 3)) :
    FormsTriangleSides (α ∘ σ) ↔ FormsTriangleSides α := by
  simp only [formsTriangleSides_finThree_iff]
  rw [formsTriangleSides_iff_heronQuartic_pos (norm_nonneg _) (norm_nonneg _) (norm_nonneg _),
    formsTriangleSides_iff_heronQuartic_pos (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)]
  have hsq : ∀ β : Fin 3 → ℂ, heronQuartic ‖β 0‖ ‖β 1‖ ‖β 2‖ =
      (∑ i : Fin 3, ‖β i‖ ^ 2) ^ 2 - 2 * ∑ i : Fin 3, ‖β i‖ ^ 4 := fun β ↦ by
    rw [heronQuartic_def, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  rw [hsq (α ∘ σ), hsq α]
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ ‖α i‖ ^ 2),
    Equiv.sum_comp σ (fun i ↦ ‖α i‖ ^ 4)]

/-! ### The tridisc C-set `M_α`, domain `D_{a,b}`, maps `F₁, F₂, F₃`, and denominator erratum -/

/-- Defining polynomial of the Kosiński–Zwonek tridisc C-set `M_α`. -/
def cSetPoly (α z : Fin 3 → ℂ) : ℂ :=
  α 0 * z 0 + α 1 * z 1 + α 2 * z 2 - (starRingEnd ℂ (α 0) * z 1 * z 2 +
    starRingEnd ℂ (α 1) * z 0 * z 2 + starRingEnd ℂ (α 2) * z 0 * z 1)

/-- Definitional unfolding of `cSetPoly`. -/
theorem cSetPoly_def (α z : Fin 3 → ℂ) : cSetPoly α z =
    α 0 * z 0 + α 1 * z 1 + α 2 * z 2 - (starRingEnd ℂ (α 0) * z 1 * z 2 +
      starRingEnd ℂ (α 1) * z 0 * z 2 + starRingEnd ℂ (α 2) * z 0 * z 1) := by rfl

/-- `cSetPoly` vanishes at the origin. -/
@[simp] theorem cSetPoly_zero (α : Fin 3 → ℂ) : cSetPoly α 0 = 0 := by rw [cSetPoly_def]; simp

/-- The tridisc C-set `M_α = {z ∈ 𝔻³ | cSetPoly α z = 0}`. -/
def tridiscCSet (α : Fin 3 → ℂ) : Set (Fin 3 → ℂ) :=
  {z ∈ Metric.ball (0 : Fin 3 → ℂ) 1 | cSetPoly α z = 0}

/-- Definitional unfolding of `tridiscCSet`. -/
theorem tridiscCSet_def (α : Fin 3 → ℂ) :
    tridiscCSet α = {z ∈ Metric.ball (0 : Fin 3 → ℂ) 1 | cSetPoly α z = 0} := by rfl

/-- Membership characterization for `tridiscCSet`. -/
@[simp, grind =] theorem mem_tridiscCSet_iff {α z : Fin 3 → ℂ} :
    z ∈ tridiscCSet α ↔ z ∈ Metric.ball (0 : Fin 3 → ℂ) 1 ∧ cSetPoly α z = 0 := by rfl

/-- The origin belongs to `tridiscCSet α` for every `α : Fin 3 → ℂ`. -/
theorem zero_mem_tridiscCSet (α : Fin 3 → ℂ) : (0 : Fin 3 → ℂ) ∈ tridiscCSet α :=
  ⟨mem_ball_self zero_lt_one, cSetPoly_zero α⟩

/-- Numerator `a z₀ + b z₁ - z₀ z₁` in the defining inequality and third map of `D_{a,b}`. -/
def kzNum (a b : ℂ) (z : Fin 2 → ℂ) : ℂ := a * z 0 + b * z 1 - z 0 * z 1

/-- Definitional unfolding of `kzNum`. -/
theorem kzNum_def (a b : ℂ) (z : Fin 2 → ℂ) : kzNum a b z = a * z 0 + b * z 1 - z 0 * z 1 := by rfl

/-- Denominator `conj b · z₀ + conj a · z₁ - 1` of `D_{a,b}`. -/
def kzDenom (a b : ℂ) (z : Fin 2 → ℂ) : ℂ :=
  starRingEnd ℂ b * z 0 + starRingEnd ℂ a * z 1 - 1

/-- Definitional unfolding of `kzDenom`. -/
theorem kzDenom_def (a b : ℂ) (z : Fin 2 → ℂ) :
    kzDenom a b z = starRingEnd ℂ b * z 0 + starRingEnd ℂ a * z 1 - 1 := by rfl

/-- First coordinate map `F₁(z) = z₀` on `D_{a,b}`. -/
def kzFirstMap (z : Fin 2 → ℂ) : ℂ := z 0

/-- Definitional unfolding of `kzFirstMap`. -/
theorem kzFirstMap_def (z : Fin 2 → ℂ) : kzFirstMap z = z 0 := by rfl

/-- Second coordinate map `F₂(z) = z₁` on `D_{a,b}`. -/
def kzSecondMap (z : Fin 2 → ℂ) : ℂ := z 1

/-- Definitional unfolding of `kzSecondMap`. -/
theorem kzSecondMap_def (z : Fin 2 → ℂ) : kzSecondMap z = z 1 := by rfl

/-- Third universal map `F₃(z) = kzNum a b z / kzDenom a b z` on `D_{a,b}`. -/
noncomputable def kzThirdMap (a b : ℂ) (z : Fin 2 → ℂ) : ℂ := kzNum a b z / kzDenom a b z

/-- Definitional unfolding of `kzThirdMap`. -/
theorem kzThirdMap_def (a b : ℂ) (z : Fin 2 → ℂ) :
    kzThirdMap a b z = kzNum a b z / kzDenom a b z := by rfl

/-- The Kosiński–Zwonek domain `D_{a,b} = {z ∈ 𝔻² | ‖kzNum a b z‖ < ‖kzDenom a b z‖}`. -/
def kzDomainSet (a b : ℂ) : Set (Fin 2 → ℂ) :=
  {z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 | ‖kzNum a b z‖ < ‖kzDenom a b z‖}

/-- Definitional unfolding of `kzDomainSet`. -/
theorem kzDomainSet_def (a b : ℂ) : kzDomainSet a b =
    {z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 | ‖kzNum a b z‖ < ‖kzDenom a b z‖} := by rfl

/-- Membership characterization for `kzDomainSet`. -/
@[simp, grind =] theorem mem_kzDomainSet_iff {a b : ℂ} {z : Fin 2 → ℂ} : z ∈ kzDomainSet a b ↔
    z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 ∧ ‖kzNum a b z‖ < ‖kzDenom a b z‖ := by rfl

private lemma differentiable_kzNum (a b : ℂ) : Differentiable ℂ (kzNum a b) := by
  rw [show kzNum a b = fun z ↦ a * z 0 + b * z 1 - z 0 * z 1 from funext (kzNum_def a b)]
  fun_prop

private lemma differentiable_kzDenom (a b : ℂ) : Differentiable ℂ (kzDenom a b) := by
  rw [show kzDenom a b = fun z ↦ starRingEnd ℂ b * z 0 + starRingEnd ℂ a * z 1 - 1 from
    funext (kzDenom_def a b)]
  fun_prop

/-- `kzDomainSet a b` is open in `Fin 2 → ℂ`. -/
theorem isOpen_kzDomainSet (a b : ℂ) : IsOpen (kzDomainSet a b) :=
  Metric.isOpen_ball.inter (isOpen_lt (differentiable_kzNum a b).continuous.norm
    (differentiable_kzDenom a b).continuous.norm)

/-- The Kosiński–Zwonek domain `D_{a,b}` bundled as an open subset of `Fin 2 → ℂ`. -/
def kzDomainOpens (a b : ℂ) : Opens (Fin 2 → ℂ) := ⟨kzDomainSet a b, isOpen_kzDomainSet a b⟩

/-- Underlying set of `kzDomainOpens`. -/
@[simp] theorem coe_kzDomainOpens (a b : ℂ) :
    (kzDomainOpens a b : Set (Fin 2 → ℂ)) = kzDomainSet a b := by rfl

/-- Membership characterization for `kzDomainOpens`. -/
@[simp, grind =] theorem mem_kzDomainOpens_iff {a b : ℂ} {z : Fin 2 → ℂ} :
    z ∈ kzDomainOpens a b ↔ z ∈ kzDomainSet a b := by rfl

/-- `kzDomainSet a b` is bounded in `Fin 2 → ℂ`. -/
theorem isBounded_kzDomainSet (a b : ℂ) : Bornology.IsBounded (kzDomainSet a b) :=
  Metric.isBounded_ball.subset fun _ hz ↦ (mem_kzDomainSet_iff.mp hz).1

/-- The origin belongs to `kzDomainSet a b` for all `a b : ℂ`. -/
theorem zero_mem_kzDomainSet (a b : ℂ) : (0 : Fin 2 → ℂ) ∈ kzDomainSet a b := by
  refine mem_kzDomainSet_iff.mpr ⟨mem_ball_self zero_lt_one, ?_⟩; rw [kzNum_def, kzDenom_def]; simp

/-- The denominator `kzDenom a b z` never vanishes on `kzDomainSet a b`. -/
theorem kzDenom_ne_zero_of_mem_kzDomainSet {a b : ℂ} {z : Fin 2 → ℂ}
    (hz : z ∈ kzDomainSet a b) : kzDenom a b z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg (kzNum a b z)).trans_lt (mem_kzDomainSet_iff.mp hz).2)

/-- `kzThirdMap a b` is complex differentiable on `kzDomainSet a b`. -/
theorem differentiableOn_kzThirdMap (a b : ℂ) :
    DifferentiableOn ℂ (kzThirdMap a b) (kzDomainSet a b) := by
  rw [show kzThirdMap a b = fun z ↦ kzNum a b z * (kzDenom a b z)⁻¹ from
    funext fun z ↦ by rw [kzThirdMap_def, div_eq_mul_inv]]
  exact fun z hz ↦ (differentiable_kzNum a b z).differentiableWithinAt.mul
    ((differentiable_kzDenom a b z).differentiableWithinAt.inv
      (kzDenom_ne_zero_of_mem_kzDomainSet hz))

/-- `kzThirdMap a b` maps `kzDomainSet a b` into the open unit disc `ball (0 : ℂ) 1`. -/
theorem mapsTo_kzThirdMap_unitDisc (a b : ℂ) :
    Set.MapsTo (kzThirdMap a b) (kzDomainSet a b) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, kzThirdMap_def, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (kzDenom_ne_zero_of_mem_kzDomainSet hz))).mpr
    (mem_kzDomainSet_iff.mp hz).2

/-- The denominator-swapped formula for `F₃`:
`(a z₀ + b z₁ - z₀ z₁) / (conj b · z₁ + conj a · z₀ - 1)`. -/
noncomputable def kzThirdMapTypo (a b : ℂ) (z : Fin 2 → ℂ) : ℂ :=
  (a * z 0 + b * z 1 - z 0 * z 1) / (starRingEnd ℂ b * z 1 + starRingEnd ℂ a * z 0 - 1)

/-- Definitional unfolding of `kzThirdMapTypo`. -/
theorem kzThirdMapTypo_def (a b : ℂ) (z : Fin 2 → ℂ) : kzThirdMapTypo a b z =
    (a * z 0 + b * z 1 - z 0 * z 1) /
      (starRingEnd ℂ b * z 1 + starRingEnd ℂ a * z 0 - 1) := by rfl

/-- Counterexample showing that the swapped denominator of `kzThirdMapTypo` can vanish at an
interior point of `kzDomainSet a b` even when `FormsTriangleSides ![a, b, 1]`. -/
theorem exists_kzThirdMapTypo_denom_zero :
    ∃ a b : ℂ, ∃ z ∈ kzDomainSet a b, FormsTriangleSides ![a, b, 1] ∧
      starRingEnd ℂ b * z 1 + starRingEnd ℂ a * z 0 - 1 = 0 := by
  refine ⟨((2 : ℝ) : ℂ), ((-3 / 2 : ℝ) : ℂ), ![((1 / 2 : ℝ) : ℂ), 0],
    mem_kzDomainSet_iff.mpr ⟨?_, ?_⟩, formsTriangleSides_finThree_iff.mpr ?_, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i; fin_cases i <;> simp; norm_num
  · rw [kzNum_def, kzDenom_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.conj_ofReal, ← Complex.ofReal_zero, ← Complex.ofReal_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real]; norm_num
  · change formsTriangleSides ‖((2 : ℝ) : ℂ)‖ ‖((-3 / 2 : ℝ) : ℂ)‖ ‖(1 : ℂ)‖
    simp only [Complex.norm_real, norm_one, formsTriangleSides_iff]; norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.conj_ofReal]; norm_num

/-- Counterexample showing that `kzThirdMapTypo` can take modulus strictly greater than `1` on
`kzDomainSet a b` even when `FormsTriangleSides ![a, b, 1]`. -/
theorem exists_kzThirdMapTypo_norm_gt_one :
    ∃ a b : ℂ, ∃ z ∈ kzDomainSet a b, FormsTriangleSides ![a, b, 1] ∧
      1 < ‖kzThirdMapTypo a b z‖ := by
  refine ⟨((1 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ![((7 / 10 : ℝ) : ℂ), ((-7 / 10 : ℝ) : ℂ)],
    mem_kzDomainSet_iff.mpr ⟨?_, ?_⟩, formsTriangleSides_finThree_iff.mpr ?_, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i; fin_cases i <;> simp <;> norm_num
  · rw [kzNum_def, kzDenom_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.conj_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real]; norm_num
  · change formsTriangleSides ‖((1 : ℝ) : ℂ)‖ ‖((1 / 2 : ℝ) : ℂ)‖ ‖(1 : ℂ)‖
    simp only [Complex.norm_real, norm_one, formsTriangleSides_iff]; norm_num
  · rw [kzThirdMapTypo_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.conj_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.norm_real]; norm_num

/-! ### Global denominator nonvanishing, `D_{a,b} ≃ M_{(a,b,1)}`, and tautness -/

private lemma cSetPoly_lift_eq (a b : ℂ) (z : Fin 2 → ℂ) (u : ℂ) :
    cSetPoly ![a, b, 1] ![z 0, z 1, u] = kzNum a b z - kzDenom a b z * u := by
  change a * z 0 + b * z 1 + 1 * u - (starRingEnd ℂ a * z 1 * u + starRingEnd ℂ b * z 0 * u +
    starRingEnd ℂ 1 * z 0 * z 1) = (a * z 0 + b * z 1 - z 0 * z 1) -
    (starRingEnd ℂ b * z 0 + starRingEnd ℂ a * z 1 - 1) * u
  simp only [map_one, one_mul]; ring

private lemma not_kzDenom_zero_and_kzNum_zero {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1])
    {z : Fin 2 → ℂ} (hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1)
    (hden : kzDenom a b z = 0) (hnum : kzNum a b z = 0) : False := by
  let w : ℂ := starRingEnd ℂ a * z 1; let c : ℝ := ‖a‖ ^ 2 - ‖b‖ ^ 2 + 1
  have hw_lt : ‖w‖ < ‖a‖ := by
    dsimp only [w]; rw [norm_mul, Complex.norm_conj]
    exact mul_lt_of_lt_one_right (norm_pos_of_formsTriangleSides hα 0)
      ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz) 1)
  have hquad : w ^ 2 - (c : ℂ) * w + ((‖a‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [kzDenom_def] at hden; rw [kzNum_def] at hnum; dsimp only [w, c]; push_cast
    rw [← Complex.mul_conj' a, ← Complex.mul_conj' b]
    linear_combination -(a * starRingEnd ℂ a - starRingEnd ℂ a * z 1) * hden +
      starRingEnd ℂ a * starRingEnd ℂ b * hnum
  have hre := congrArg Complex.re hquad; have him := congrArg Complex.im hquad
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    zero_mul, sub_zero, add_zero] at hre him
  have him_ne : w.im ≠ 0 := fun h0 ↦ by
    have hheron : 0 < heronQuartic ‖a‖ ‖b‖ 1 :=
      (formsTriangleSides_iff_heronQuartic_pos (norm_nonneg a) (norm_nonneg b) zero_le_one).mp (by
        have hα' := formsTriangleSides_finThree_iff.mp hα
        change formsTriangleSides ‖a‖ ‖b‖ ‖(1 : ℂ)‖ at hα'; rwa [norm_one] at hα')
    have hdisc : c ^ 2 - 4 * ‖a‖ ^ 2 = -heronQuartic ‖a‖ ‖b‖ 1 := by
      dsimp only [c]; rw [heronQuartic_def]; ring
    rw [h0] at hre; nlinarith [sq_nonneg (2 * w.re - c), hdisc]
  have h2re : 2 * w.re - c = 0 :=
    (mul_eq_zero.mp (by linear_combination him : (2 * w.re - c) * w.im = 0)).resolve_right him_ne
  have hw_sq : ‖w‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linear_combination -hre + w.re * h2re
  linarith [pow_lt_pow_left₀ hw_lt (norm_nonneg w) two_ne_zero]

/-- Under `FormsTriangleSides ![a, b, 1]`, the denominator `kzDenom a b z` never vanishes at any
point `z ∈ 𝔻²` solving `cSetPoly ![a, b, 1] ![z 0, z 1, u] = 0`. -/
theorem kzDenom_ne_zero_of_mem_ball_of_cSetPoly_eq_zero {a b : ℂ}
    (hα : FormsTriangleSides ![a, b, 1]) {z : Fin 2 → ℂ}
    (hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1) {u : ℂ}
    (hc : cSetPoly ![a, b, 1] ![z 0, z 1, u] = 0) : kzDenom a b z ≠ 0 := fun hden ↦ by
  have h' := cSetPoly_lift_eq a b z u; rw [hc, hden, zero_mul, sub_zero] at h'
  exact not_kzDenom_zero_and_kzNum_zero hα hz hden h'.symm

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzDenom a b z` never vanishes at `z ∈ 𝔻²` when
`‖kzNum a b z‖ ≤ ‖kzDenom a b z‖`. -/
theorem kzDenom_ne_zero_of_mem_ball_of_norm_le {a b : ℂ}
    (hα : FormsTriangleSides ![a, b, 1]) {z : Fin 2 → ℂ}
    (hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1)
    (hle : ‖kzNum a b z‖ ≤ ‖kzDenom a b z‖) : kzDenom a b z ≠ 0 := fun hden ↦ by
  rw [hden, norm_zero] at hle
  exact not_kzDenom_zero_and_kzNum_zero hα hz hden
    (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Embedding `z ↦ (z 0, z 1, F₃(z))` from `D_{a,b}` to `M_{(a,b,1)} ⊆ ℂ³`. -/
noncomputable def kzLift (a b : ℂ) (z : Fin 2 → ℂ) : Fin 3 → ℂ := ![z 0, z 1, kzThirdMap a b z]

/-- Definitional unfolding of `kzLift`. -/
theorem kzLift_def (a b : ℂ) (z : Fin 2 → ℂ) :
    kzLift a b z = ![z 0, z 1, kzThirdMap a b z] := by rfl

/-- First coordinate of `kzLift`. -/
@[simp] theorem kzLift_apply_zero (a b : ℂ) (z : Fin 2 → ℂ) : kzLift a b z 0 = z 0 := by rfl

/-- Second coordinate of `kzLift`. -/
@[simp] theorem kzLift_apply_one (a b : ℂ) (z : Fin 2 → ℂ) : kzLift a b z 1 = z 1 := by rfl

/-- Third coordinate of `kzLift`. -/
@[simp] theorem kzLift_apply_two (a b : ℂ) (z : Fin 2 → ℂ) :
    kzLift a b z 2 = kzThirdMap a b z := by rfl

/-- Coordinate projection `(w₀, w₁, w₂) ↦ (w₀, w₁)` from `ℂ³` to `ℂ²`. -/
def kzProj (w : Fin 3 → ℂ) : Fin 2 → ℂ := ![w 0, w 1]

/-- Definitional unfolding of `kzProj`. -/
theorem kzProj_def (w : Fin 3 → ℂ) : kzProj w = ![w 0, w 1] := by rfl

/-- First coordinate of `kzProj`. -/
@[simp] theorem kzProj_apply_zero (w : Fin 3 → ℂ) : kzProj w 0 = w 0 := by rfl

/-- Second coordinate of `kzProj`. -/
@[simp] theorem kzProj_apply_one (w : Fin 3 → ℂ) : kzProj w 1 = w 1 := by rfl

private lemma kzProj_lift_self (w : Fin 3 → ℂ) : ![kzProj w 0, kzProj w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

private lemma kzLift_mapsTo_tridiscCSet (a b : ℂ) :
    Set.MapsTo (kzLift a b) (kzDomainSet a b) (tridiscCSet ![a, b, 1]) := fun z hz ↦ by
  have hzb := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (mem_kzDomainSet_iff.mp hz).1)
  refine mem_tridiscCSet_iff.mpr ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr
    fun i ↦ ?_), ?_⟩
  · fin_cases i <;> [exact hzb 0; exact hzb 1; skip]
    change ‖kzLift a b z 2‖ < 1
    simpa only [kzLift_apply_two, mem_ball_zero_iff] using mapsTo_kzThirdMap_unitDisc a b hz
  · rw [kzLift_def, cSetPoly_lift_eq, kzThirdMap_def,
      mul_div_cancel₀ _ (kzDenom_ne_zero_of_mem_kzDomainSet hz), sub_self]

private lemma kzProj_mapsTo_kzDomainSet {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    Set.MapsTo kzProj (tridiscCSet ![a, b, 1]) (kzDomainSet a b) := fun w hw ↦ by
  have hw_b :=
    (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (mem_tridiscCSet_iff.mp hw).1)
  have hp_ball : kzProj w ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := mem_ball_zero_iff.mpr
    ((pi_norm_lt_iff zero_lt_one).mpr fun i ↦ by fin_cases i <;> [exact hw_b 0; exact hw_b 1])
  have hc : cSetPoly ![a, b, 1] ![kzProj w 0, kzProj w 1, w 2] = 0 := by
    rw [kzProj_lift_self]; exact (mem_tridiscCSet_iff.mp hw).2
  have hce := cSetPoly_lift_eq a b (kzProj w) (w 2); rw [hc] at hce
  refine mem_kzDomainSet_iff.mpr ⟨hp_ball, ?_⟩
  rw [show kzNum a b (kzProj w) = kzDenom a b (kzProj w) * w 2 from sub_eq_zero.mp hce.symm,
    norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr
    (kzDenom_ne_zero_of_mem_ball_of_cSetPoly_eq_zero hα hp_ball hc)) (hw_b 2)

private lemma kzLift_kzProj_eq_self {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) {w : Fin 3 → ℂ}
    (hw : w ∈ tridiscCSet ![a, b, 1]) : kzLift a b (kzProj w) = w := by
  have hc : cSetPoly ![a, b, 1] ![kzProj w 0, kzProj w 1, w 2] = 0 := by
    rw [kzProj_lift_self]; exact (mem_tridiscCSet_iff.mp hw).2
  have hce := cSetPoly_lift_eq a b (kzProj w) (w 2); rw [hc] at hce
  ext i; fin_cases i <;> try rfl
  change kzLift a b (kzProj w) 2 = w 2
  rw [kzLift_apply_two, kzThirdMap_def, div_eq_iff (kzDenom_ne_zero_of_mem_ball_of_cSetPoly_eq_zero
    hα (mem_kzDomainSet_iff.mp (kzProj_mapsTo_kzDomainSet hα hw)).1 hc)]
  linear_combination -hce

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzLift a b` maps `kzDomainSet a b` onto
`tridiscCSet ![a, b, 1]`. -/
theorem kzLift_image_kzDomainSet_eq_tridiscCSet {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    kzLift a b '' kzDomainSet a b = tridiscCSet ![a, b, 1] :=
  Set.Subset.antisymm (kzLift_mapsTo_tridiscCSet a b).image_subset fun w hw ↦
    ⟨kzProj w, kzProj_mapsTo_kzDomainSet hα hw, kzLift_kzProj_eq_self hα hw⟩

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzLift a b` is a biholomorphism from
`kzDomainSet a b` onto `tridiscCSet ![a, b, 1]`. -/
theorem isBiholomorphicOn_kzLift_tridiscCSet {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    Complex.IsBiholomorphicOn (kzLift a b) (kzDomainSet a b) (tridiscCSet ![a, b, 1]) := by
  refine Complex.IsBiholomorphicOn.of_inv ?_ ?_ (kzLift_mapsTo_tridiscCSet a b)
    (kzProj_mapsTo_kzDomainSet hα) (fun _ _ ↦ by ext i; fin_cases i <;> rfl)
    (fun _ hw ↦ kzLift_kzProj_eq_self hα hw)
  · rw [differentiableOn_pi]; intro i; fin_cases i <;> first
      | exact differentiableOn_kzThirdMap a b | exact (differentiable_apply _).differentiableOn
  · rw [differentiableOn_pi]; intro i
    fin_cases i <;> exact (differentiable_apply _).differentiableOn

/-- Under `FormsTriangleSides ![a, b, 1]`, `kzDomainOpens a b` is a taut complex manifold. -/
theorem isTautManifold_kzDomainOpens {a b : ℂ} (hα : FormsTriangleSides ![a, b, 1]) :
    Complex.IsTautManifold (Fin 2 → ℂ) (kzDomainOpens a b) := by
  refine Complex.isTautManifold_of_bounded_opens (kzDomainOpens a b)
    (by rw [coe_kzDomainOpens]; exact isBounded_kzDomainSet a b)
    (by rw [mem_kzDomainOpens_iff]; exact zero_mem_kzDomainSet a b) fun g hg hg_cl ↦ ?_
  rw [coe_kzDomainOpens] at hg_cl ⊢
  have hle : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      (∀ i : Fin 2, ‖g ζ i‖ ≤ 1) ∧ ‖kzNum a b (g ζ)‖ ≤ ‖kzDenom a b (g ζ)‖ := fun ζ hζ ↦
    ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp
      (((closure_mono fun _ hz ↦ (mem_kzDomainSet_iff.mp hz).1).trans
        Metric.closure_ball_subset_closedBall) (hg_cl ζ hζ))),
      ((isClosed_le (differentiable_kzNum a b).continuous.norm
        (differentiable_kzDenom a b).continuous.norm).closure_subset_iff.mpr
        fun _ hz ↦ (mem_kzDomainSet_iff.mp hz).2.le) (hg_cl ζ hζ)⟩
  have hmax : ∀ {f : ℂ → ℂ} {ζ₀ ζ : ℂ}, DifferentiableOn ℂ f (Metric.ball 0 1) →
      ζ₀ ∈ Metric.ball (0 : ℂ) 1 → ζ ∈ Metric.ball (0 : ℂ) 1 →
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1) → ‖f ζ₀‖ < 1 → ‖f ζ‖ < 1 :=
    fun {f} {ζ₀} {ζ} hf hζ₀ hζ hfw hlt ↦ (hfw ζ hζ).lt_of_ne fun h1 ↦ hlt.ne <|
      (_root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hf hζ (fun w hw ↦ (hfw w hw).trans_eq h1.symm) hζ₀) ▸ h1
  by_cases hex : ∃ ζ₀ ∈ Metric.ball (0 : ℂ) 1, g ζ₀ ∈ kzDomainSet a b
  · left; obtain ⟨ζ₀, hζ₀, hmem₀⟩ := hex
    have hg_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, g ζ ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := fun ζ hζ ↦
      mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr fun i ↦ hmax
        (differentiableOn_pi.mp hg i) hζ₀ hζ (fun w hw ↦ (hle w hw).1 i)
        ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (mem_kzDomainSet_iff.mp hmem₀).1) i))
    have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, kzDenom a b (g ζ) ≠ 0 := fun ζ hζ ↦
      kzDenom_ne_zero_of_mem_ball_of_norm_le hα (hg_ball ζ hζ) (hle ζ hζ).2
    have h3_diff : DifferentiableOn ℂ (fun ζ ↦ kzThirdMap a b (g ζ)) (Metric.ball 0 1) := by
      rw [show (fun ζ ↦ kzThirdMap a b (g ζ)) = fun ζ ↦ kzNum a b (g ζ) / kzDenom a b (g ζ) from
        funext fun ζ ↦ kzThirdMap_def a b (g ζ)]
      exact ((differentiable_kzNum a b).comp_differentiableOn hg).div
        ((differentiable_kzDenom a b).comp_differentiableOn hg) hden_ne
    intro ζ hζ; refine mem_kzDomainSet_iff.mpr ⟨hg_ball ζ hζ, ?_⟩
    have h3_lt := hmax h3_diff hζ₀ hζ (fun w hw ↦ by
      rw [kzThirdMap_def, norm_div]
      exact (div_le_one (norm_pos_iff.mpr (hden_ne w hw))).mpr (hle w hw).2)
      (mem_ball_zero_iff.mp (mapsTo_kzThirdMap_unitDisc a b hmem₀))
    rw [kzThirdMap_def, norm_div] at h3_lt
    exact (div_lt_one (norm_pos_iff.mpr (hden_ne ζ hζ))).mp h3_lt
  · right; push Not at hex; exact hex

/-! ### Möbius transport on `M_α` and degenerate `(1/2, 1/2)` sharpness -/

private def cSetMobiusStep (a₀ a₁ a₂ z₀ z₁ z₂ : ℂ) : ℂ :=
  a₀ + a₁ * z₁ * starRingEnd ℂ z₀ + a₂ * z₂ * starRingEnd ℂ z₀ -
    starRingEnd ℂ a₀ * z₁ * z₂ * starRingEnd ℂ z₀ -
    starRingEnd ℂ a₁ * z₂ - starRingEnd ℂ a₂ * z₁

/-- Transformed C-set parameter vector `cSetMobiusCoeff α z` under the polydisc Möbius
automorphism sending `0` to `z`. -/
def cSetMobiusCoeff (α z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![cSetMobiusStep (α 0) (α 1) (α 2) (z 0) (z 1) (z 2),
    cSetMobiusStep (α 1) (α 2) (α 0) (z 1) (z 2) (z 0),
    cSetMobiusStep (α 2) (α 0) (α 1) (z 2) (z 0) (z 1)]

/-- Definitional unfolding of `cSetMobiusCoeff` at coordinate `0`. -/
@[simp] theorem cSetMobiusCoeff_zero (α z : Fin 3 → ℂ) : cSetMobiusCoeff α z 0 =
    α 0 + α 1 * z 1 * starRingEnd ℂ (z 0) + α 2 * z 2 * starRingEnd ℂ (z 0) -
      starRingEnd ℂ (α 0) * z 1 * z 2 * starRingEnd ℂ (z 0) -
      starRingEnd ℂ (α 1) * z 2 - starRingEnd ℂ (α 2) * z 1 := by rfl

/-- Definitional unfolding of `cSetMobiusCoeff` at coordinate `1`. -/
@[simp] theorem cSetMobiusCoeff_one (α z : Fin 3 → ℂ) : cSetMobiusCoeff α z 1 =
    α 1 + α 2 * z 2 * starRingEnd ℂ (z 1) + α 0 * z 0 * starRingEnd ℂ (z 1) -
      starRingEnd ℂ (α 1) * z 2 * z 0 * starRingEnd ℂ (z 1) -
      starRingEnd ℂ (α 2) * z 0 - starRingEnd ℂ (α 0) * z 2 := by rfl

/-- Definitional unfolding of `cSetMobiusCoeff` at coordinate `2`. -/
@[simp] theorem cSetMobiusCoeff_two (α z : Fin 3 → ℂ) : cSetMobiusCoeff α z 2 =
    α 2 + α 0 * z 0 * starRingEnd ℂ (z 2) + α 1 * z 1 * starRingEnd ℂ (z 2) -
      starRingEnd ℂ (α 2) * z 0 * z 1 * starRingEnd ℂ (z 2) -
      starRingEnd ℂ (α 0) * z 1 - starRingEnd ℂ (α 1) * z 0 := by rfl

private lemma one_add_conj_mul_ne_zero_of_ball {z u : Fin 3 → ℂ}
    (hz : z ∈ Metric.ball (0 : Fin 3 → ℂ) 1) (hu : u ∈ Metric.ball (0 : Fin 3 → ℂ) 1)
    (j : Fin 3) : 1 + starRingEnd ℂ (z j) * u j ≠ 0 := by
  have hzj : ‖-z j‖ < 1 := by
    rw [norm_neg]; exact (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz) j
  have huj : ‖u j‖ ≤ 1 := ((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hu) j).le
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one huj hzj

private lemma cSetPoly_polydiscMoebius_aux
    {a₀ a₁ a₂ b₀ b₁ b₂ z₀ z₁ z₂ w₀ w₁ w₂ u₀ u₁ u₂ q₀ q₁ q₂ : ℂ}
    (hq0 : q₀ * (1 + w₀ * u₀) = u₀ + z₀) (hq1 : q₁ * (1 + w₁ * u₁) = u₁ + z₁)
    (hq2 : q₂ * (1 + w₂ * u₂) = u₂ + z₂)
    (hC : a₀ * z₀ + a₁ * z₁ + a₂ * z₂ - (b₀ * z₁ * z₂ + b₁ * z₀ * z₂ + b₂ * z₀ * z₁) = 0)
    (hcC : b₀ * w₀ + b₁ * w₁ + b₂ * w₂ - (a₀ * w₁ * w₂ + a₁ * w₀ * w₂ + a₂ * w₀ * w₁) = 0) :
    (a₀ * q₀ + a₁ * q₁ + a₂ * q₂ - (b₀ * q₁ * q₂ + b₁ * q₀ * q₂ + b₂ * q₀ * q₁)) *
      ((1 + w₀ * u₀) * (1 + w₁ * u₁) * (1 + w₂ * u₂)) =
      (a₀ + a₁ * z₁ * w₀ + a₂ * z₂ * w₀ - b₀ * z₁ * z₂ * w₀ - b₁ * z₂ - b₂ * z₁) * u₀ +
      (a₁ + a₂ * z₂ * w₁ + a₀ * z₀ * w₁ - b₁ * z₂ * z₀ * w₁ - b₂ * z₀ - b₀ * z₂) * u₁ +
      (a₂ + a₀ * z₀ * w₂ + a₁ * z₁ * w₂ - b₂ * z₀ * z₁ * w₂ - b₀ * z₁ - b₁ * z₀) * u₂ -
      ((b₀ + b₁ * w₁ * z₀ + b₂ * w₂ * z₀ - a₀ * w₁ * w₂ * z₀ - a₁ * w₂ - a₂ * w₁) * u₁ * u₂ +
       (b₁ + b₂ * w₂ * z₁ + b₀ * w₀ * z₁ - a₁ * w₂ * w₀ * z₁ - a₂ * w₀ - a₀ * w₂) * u₀ * u₂ +
       (b₂ + b₀ * w₀ * z₂ + b₁ * w₁ * z₂ - a₂ * w₀ * w₁ * z₂ - a₀ * w₁ - a₁ * w₀) * u₀ * u₁) := by
  linear_combination (a₀ * (1 + w₁ * u₁) * (1 + w₂ * u₂) -
      b₁ * (1 + w₁ * u₁) * (q₂ * (1 + w₂ * u₂)) -
      b₂ * (1 + w₂ * u₂) * (q₁ * (1 + w₁ * u₁))) * hq0 +
    (a₁ * (1 + w₀ * u₀) * (1 + w₂ * u₂) - b₀ * (1 + w₀ * u₀) * (q₂ * (1 + w₂ * u₂)) -
      b₂ * (1 + w₂ * u₂) * (u₀ + z₀)) * hq1 +
    (a₂ * (1 + w₀ * u₀) * (1 + w₁ * u₁) - b₀ * (1 + w₀ * u₀) * (u₁ + z₁) -
      b₁ * (1 + w₁ * u₁) * (u₀ + z₀)) * hq2 + hC - (u₀ * u₁ * u₂) * hcC

/-- Möbius transport identity for `cSetPoly`: when `z ∈ 𝔻³` solves `cSetPoly α z = 0` and
`u ∈ 𝔻³`, evaluating `cSetPoly α` at `polydiscMoebius (-z) u` gives
`cSetPoly (cSetMobiusCoeff α z) u / ∏ j, (1 + conj (z j) * u j)`. -/
theorem cSetPoly_polydiscMoebius_symm {α z u : Fin 3 → ℂ}
    (hz : z ∈ Metric.ball (0 : Fin 3 → ℂ) 1) (hu : u ∈ Metric.ball (0 : Fin 3 → ℂ) 1)
    (hcz : cSetPoly α z = 0) :
    cSetPoly α (Complex.polydiscMoebius (-z) u) =
      cSetPoly (cSetMobiusCoeff α z) u / ∏ j : Fin 3, (1 + starRingEnd ℂ (z j) * u j) := by
  have hd0 := one_add_conj_mul_ne_zero_of_ball hz hu 0
  have hd1 := one_add_conj_mul_ne_zero_of_ball hz hu 1
  have hd2 := one_add_conj_mul_ne_zero_of_ball hz hu 2
  rw [Fin.prod_univ_three, eq_div_iff (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)]
  have hcC := congrArg (starRingEnd ℂ) hcz; rw [cSetPoly_def] at hcz hcC
  simp only [map_sub, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    map_zero] at hcC
  rw [cSetPoly_def, cSetPoly_def, cSetMobiusCoeff_zero, cSetMobiusCoeff_one, cSetMobiusCoeff_two]
  simp only [Complex.polydiscMoebius_apply, Pi.neg_apply, sub_neg_eq_add, map_neg, neg_mul,
    map_sub, map_add, map_mul, Complex.conj_conj]
  exact cSetPoly_polydiscMoebius_aux (div_mul_cancel₀ _ hd0) (div_mul_cancel₀ _ hd1)
    (div_mul_cancel₀ _ hd2) hcz hcC

/-- Membership in `tridiscCSet α` is transported to `tridiscCSet (cSetMobiusCoeff α z)` under
`polydiscMoebius (-z)`. -/
theorem polydiscMoebius_neg_mem_tridiscCSet_iff {α z u : Fin 3 → ℂ} (hz : z ∈ tridiscCSet α)
    (hu : u ∈ Metric.ball (0 : Fin 3 → ℂ) 1) :
    Complex.polydiscMoebius (-z) u ∈ tridiscCSet α ↔ u ∈ tridiscCSet (cSetMobiusCoeff α z) := by
  have hz' := mem_tridiscCSet_iff.mp hz
  have hm_ball : Complex.polydiscMoebius (-z) u ∈ Metric.ball (0 : Fin 3 → ℂ) 1 :=
    Complex.mapsTo_polydiscMoebius_ball
      (by simpa only [mem_ball_zero_iff, norm_neg] using hz'.1) hu
  have hprod_ne : (∏ j : Fin 3, (1 + starRingEnd ℂ (z j) * u j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_add_conj_mul_ne_zero_of_ball hz'.1 hu j
  rw [mem_tridiscCSet_iff, mem_tridiscCSet_iff, cSetPoly_polydiscMoebius_symm hz'.1 hu hz'.2,
    div_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hu, h.resolve_right hprod_ne⟩, fun ⟨_, h⟩ ↦ ⟨hm_ball, Or.inl h⟩⟩

private lemma heron_step_ids (A₀ A₁ A₂ B₀ B₁ B₂ Z₀ Z₁ W₀ W₁ : ℂ) :
    let P₂ := (A₂ - B₀ * Z₁ - B₁ * Z₀) * (B₂ - A₀ * W₁ - A₁ * W₀) -
      (B₂ * Z₀ * Z₁ - A₀ * Z₀ - A₁ * Z₁) * (A₂ * W₀ * W₁ - B₀ * W₀ - B₁ * W₁)
    let Q₀ := (A₀ - B₂ * Z₁) * (A₂ - B₀ * Z₁) + A₁ * B₁ * Z₁
    let cQ₀ := (B₀ - A₂ * W₁) * (B₂ - A₀ * W₁) + B₁ * A₁ * W₁
    let Q₁ := (A₁ - B₂ * Z₀) * (A₂ - B₁ * Z₀) + A₀ * B₀ * Z₀
    let cQ₁ := (B₁ - A₂ * W₀) * (B₂ - A₁ * W₀) + B₀ * A₀ * W₀
    let R := A₀ * A₂ * W₀ * W₁ * Z₀ - A₀ * A₂ * W₁ - A₀ * B₀ * W₀ * W₁ * Z₀ * Z₁ +
      A₀ * B₀ - A₁ * A₂ * W₀ * W₁ * Z₁ + A₁ * A₂ * W₀ + A₁ * B₁ * W₀ * W₁ * Z₀ * Z₁ -
      A₁ * B₁ - A₂ * B₂ * W₀ * Z₀ + A₂ * B₂ * W₁ * Z₁ + B₀ * B₂ * W₀ * Z₀ * Z₁ -
      B₀ * B₂ * Z₁ - B₁ * B₂ * W₁ * Z₀ * Z₁ + B₁ * B₂ * Z₀
    (1 - Z₀ * W₀) ^ 2 * Q₀ * cQ₀ - (1 - Z₁ * W₁) ^ 2 * Q₁ * cQ₁ = P₂ * R ∧
      2 * ((1 - Z₀ * W₀) ^ 2 * Q₀ * cQ₀ + (1 - Z₁ * W₁) ^ 2 * Q₁ * cQ₁) - P₂ ^ 2 - R ^ 2 =
        (1 - Z₀ * W₀) ^ 2 * (1 - Z₁ * W₁) ^ 2 *
          (2 * (A₀ * B₀ * (A₁ * B₁) + A₁ * B₁ * (A₂ * B₂) + A₂ * B₂ * (A₀ * B₀)) -
            ((A₀ * B₀) ^ 2 + (A₁ * B₁) ^ 2 + (A₂ * B₂) ^ 2)) := by
  dsimp only; constructor <;> ring

private lemma step_mul_conj_Q {t z b be₂ Q : ℂ} (ht : t = (1 - z * starRingEnd ℂ z) * b)
    (hQ : b * be₂ = Q) : t * starRingEnd ℂ t * (be₂ * starRingEnd ℂ be₂) =
      (1 - z * starRingEnd ℂ z) ^ 2 * Q * starRingEnd ℂ Q := by
  subst hQ; rw [ht, map_mul, map_mul, show starRingEnd ℂ (1 - z * starRingEnd ℂ z) =
    1 - z * starRingEnd ℂ z by simp [mul_comm]]; ring

private lemma heron_complex_eq (x y w : ℂ) : ((heronQuartic ‖x‖ ‖y‖ ‖w‖ : ℝ) : ℂ) =
    2 * ((x * starRingEnd ℂ x) * (y * starRingEnd ℂ y) + (y * starRingEnd ℂ y) *
      (w * starRingEnd ℂ w) + (w * starRingEnd ℂ w) * (x * starRingEnd ℂ x)) -
      ((x * starRingEnd ℂ x) ^ 2 + (y * starRingEnd ℂ y) ^ 2 + (w * starRingEnd ℂ w) ^ 2) := by
  have h2 : ∀ u : ℂ, (‖u‖ : ℂ) ^ 2 = u * starRingEnd ℂ u := fun u ↦ (Complex.mul_conj' u).symm
  rw [heronQuartic_def]; push_cast
  simp only [show ∀ u : ℂ, (‖u‖ : ℂ) ^ 4 = (u * starRingEnd ℂ u) ^ 2 from fun u ↦ by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2 u], h2]

private lemma heron_combine_id {U₀ U₁ U₂ B X Y P₂ f₀ f₁ f₂ H R : ℂ}
    (hX : U₀ * B = X) (hY : U₁ * B = Y) (hP : U₂ * B = P₂ ^ 2) (hp : f₂ * B = P₂)
    (h1 : X - Y = P₂ * R) (h2 : 2 * (X + Y) - P₂ ^ 2 - R ^ 2 = f₀ ^ 2 * f₁ ^ 2 * H) :
    (2 * (U₀ * U₁ + U₁ * U₂ + U₂ * U₀) - (U₀ ^ 2 + U₁ ^ 2 + U₂ ^ 2)) * B ^ 2 =
      (f₀ * f₁ * f₂) ^ 2 * H * B ^ 2 := by
  rw [show (2 * (U₀ * U₁ + U₁ * U₂ + U₂ * U₀) - (U₀ ^ 2 + U₁ ^ 2 + U₂ ^ 2)) * B ^ 2 =
      2 * (U₂ * B) * (U₀ * B + U₁ * B) - (U₂ * B) ^ 2 - (U₀ * B - U₁ * B) ^ 2 by ring,
    hX, hY, hP, h1, show (f₀ * f₁ * f₂) ^ 2 * H * B ^ 2 = (f₂ * B) ^ 2 * (f₀ ^ 2 * f₁ ^ 2 * H) by
      ring, hp, ← h2]; ring

private lemma heronQuartic_cSetMobiusStep_aux {a₀ a₁ a₂ z₀ z₁ z₂ : ℂ}
    (hC : a₀ * z₀ + a₁ * z₁ + a₂ * z₂ - starRingEnd ℂ a₀ * z₁ * z₂ -
      starRingEnd ℂ a₁ * z₀ * z₂ - starRingEnd ℂ a₂ * z₀ * z₁ = 0)
    (hbe2 : a₂ - starRingEnd ℂ a₀ * z₁ - starRingEnd ℂ a₁ * z₀ ≠ 0) :
    heronQuartic ‖cSetMobiusStep a₀ a₁ a₂ z₀ z₁ z₂‖ ‖cSetMobiusStep a₁ a₂ a₀ z₁ z₂ z₀‖
      ‖cSetMobiusStep a₂ a₀ a₁ z₂ z₀ z₁‖ = ((1 - ‖z₀‖ ^ 2) * (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2)) ^ 2
        * heronQuartic ‖a₀‖ ‖a₁‖ ‖a₂‖ := by
  let be₀ := a₀ - starRingEnd ℂ a₁ * z₂ - starRingEnd ℂ a₂ * z₁
  let be₁ := a₁ - starRingEnd ℂ a₂ * z₀ - starRingEnd ℂ a₀ * z₂
  let be₂ := a₂ - starRingEnd ℂ a₀ * z₁ - starRingEnd ℂ a₁ * z₀
  let ga₂ := starRingEnd ℂ a₂ * z₀ * z₁ - a₀ * z₀ - a₁ * z₁
  have hz2 : z₂ * be₂ = ga₂ := by dsimp only [be₂, ga₂]; linear_combination hC
  let Q₀ := (a₀ - starRingEnd ℂ a₂ * z₁) * (a₂ - starRingEnd ℂ a₀ * z₁) + a₁ * starRingEnd ℂ a₁ * z₁
  let Q₁ := (a₁ - starRingEnd ℂ a₂ * z₀) * (a₂ - starRingEnd ℂ a₁ * z₀) + a₀ * starRingEnd ℂ a₀ * z₀
  have hp2 : (1 - z₂ * starRingEnd ℂ z₂) * (be₂ * starRingEnd ℂ be₂) =
      be₂ * starRingEnd ℂ be₂ - ga₂ * starRingEnd ℂ ga₂ := by
    rw [show (1 - z₂ * starRingEnd ℂ z₂) * (be₂ * starRingEnd ℂ be₂) =
        be₂ * starRingEnd ℂ be₂ - (z₂ * be₂) * (starRingEnd ℂ z₂ * starRingEnd ℂ be₂) by ring,
      hz2, ← map_mul, hz2]
  apply Complex.ofReal_injective; rw [← mul_left_inj' (pow_ne_zero 2 (mul_ne_zero hbe2
    fun (h : starRingEnd ℂ be₂ = 0) ↦ hbe2 (by simpa using congrArg (starRingEnd ℂ) h)))]
  let t₀ := cSetMobiusStep a₀ a₁ a₂ z₀ z₁ z₂; let t₁ := cSetMobiusStep a₁ a₂ a₀ z₁ z₂ z₀
  let t₂ := cSetMobiusStep a₂ a₀ a₁ z₂ z₀ z₁
  have ht0 := step_mul_conj_Q (t := t₀) (z := z₀) (b := be₀) (be₂ := be₂) (Q := Q₀)
    (by dsimp only [t₀, cSetMobiusStep, be₀]; linear_combination starRingEnd ℂ z₀ * hC)
    (by dsimp only [be₀, be₂, Q₀]; linear_combination -(starRingEnd ℂ a₁) * hz2)
  have ht1 := step_mul_conj_Q (t := t₁) (z := z₁) (b := be₁) (be₂ := be₂) (Q := Q₁)
    (by dsimp only [t₁, cSetMobiusStep, be₁]; linear_combination starRingEnd ℂ z₁ * hC)
    (by dsimp only [be₁, be₂, Q₁]; linear_combination -(starRingEnd ℂ a₀) * hz2)
  have ht2 : t₂ * starRingEnd ℂ t₂ * (be₂ * starRingEnd ℂ be₂) =
      (be₂ * starRingEnd ℂ be₂ - ga₂ * starRingEnd ℂ ga₂) ^ 2 := by
    rw [show t₂ = (1 - z₂ * starRingEnd ℂ z₂) * be₂ by
        dsimp only [t₂, cSetMobiusStep, be₂]; linear_combination starRingEnd ℂ z₂ * hC, map_mul,
      show starRingEnd ℂ (1 - z₂ * starRingEnd ℂ z₂) = 1 - z₂ * starRingEnd ℂ z₂ by simp [mul_comm],
      show (1 - z₂ * starRingEnd ℂ z₂) * be₂ * ((1 - z₂ * starRingEnd ℂ z₂) * starRingEnd ℂ be₂) *
        (be₂ * starRingEnd ℂ be₂) = ((1 - z₂ * starRingEnd ℂ z₂) * (be₂ * starRingEnd ℂ be₂)) ^ 2
        by ring, hp2]
  obtain ⟨h1, h2⟩ := heron_step_ids a₀ a₁ a₂ (starRingEnd ℂ a₀) (starRingEnd ℂ a₁)
    (starRingEnd ℂ a₂) z₀ z₁ (starRingEnd ℂ z₀) (starRingEnd ℂ z₁)
  rw [show starRingEnd ℂ a₂ - a₀ * starRingEnd ℂ z₁ - a₁ * starRingEnd ℂ z₀ =
      starRingEnd ℂ be₂ by dsimp only [be₂]; simp,
    show a₂ * starRingEnd ℂ z₀ * starRingEnd ℂ z₁ - starRingEnd ℂ a₀ * starRingEnd ℂ z₀ -
      starRingEnd ℂ a₁ * starRingEnd ℂ z₁ = starRingEnd ℂ ga₂ by dsimp only [ga₂]; simp,
    show (starRingEnd ℂ a₀ - a₂ * starRingEnd ℂ z₁) * (starRingEnd ℂ a₂ - a₀ * starRingEnd ℂ z₁)
      + starRingEnd ℂ a₁ * a₁ * starRingEnd ℂ z₁ = starRingEnd ℂ Q₀ by dsimp only [Q₀]; simp,
    show (starRingEnd ℂ a₁ - a₂ * starRingEnd ℂ z₀) * (starRingEnd ℂ a₂ - a₁ * starRingEnd ℂ z₀)
      + starRingEnd ℂ a₀ * a₀ * starRingEnd ℂ z₀ = starRingEnd ℂ Q₁ by dsimp only [Q₁]; simp]
    at h1 h2
  rw [Complex.ofReal_mul, Complex.ofReal_pow, heron_complex_eq t₀ t₁ t₂, heron_complex_eq a₀ a₁ a₂,
    show (((1 - ‖z₀‖ ^ 2) * (1 - ‖z₁‖ ^ 2) * (1 - ‖z₂‖ ^ 2) : ℝ) : ℂ) = (1 - z₀ * starRingEnd ℂ z₀)
      * (1 - z₁ * starRingEnd ℂ z₁) * (1 - z₂ * starRingEnd ℂ z₂) by
      push_cast; simp only [Complex.mul_conj']]
  exact heron_combine_id ht0 ht1 ht2 hp2 h1 h2

private lemma two_step_zero_of_eq {x y z : ℂ} (hz : ‖z‖ < 1)
    (h1 : x = starRingEnd ℂ y * z) (h2 : y = starRingEnd ℂ x * z) : x = 0 := by
  rw [h2, map_mul, Complex.conj_conj] at h1
  exact (mul_eq_zero.mp (show x * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = 0 by
      push_cast; rw [← Complex.mul_conj' z]; linear_combination h1)).resolve_right
    (Complex.ofReal_ne_zero.mpr (sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz two_ne_zero)).ne')

private lemma all_beta_zero_implies_alpha_zero {a₀ a₁ a₂ z₀ z₁ z₂ : ℂ}
    (hz0 : ‖z₀‖ < 1) (hz1 : ‖z₁‖ < 1) (hz2 : ‖z₂‖ < 1)
    (hC : a₀ * z₀ + a₁ * z₁ + a₂ * z₂ - starRingEnd ℂ a₀ * z₁ * z₂ -
      starRingEnd ℂ a₁ * z₀ * z₂ - starRingEnd ℂ a₂ * z₀ * z₁ = 0)
    (hb0 : a₀ - starRingEnd ℂ a₁ * z₂ - starRingEnd ℂ a₂ * z₁ = 0)
    (hb1 : a₁ - starRingEnd ℂ a₂ * z₀ - starRingEnd ℂ a₀ * z₂ = 0)
    (hb2 : a₂ - starRingEnd ℂ a₀ * z₁ - starRingEnd ℂ a₁ * z₀ = 0) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have ha0 : a₀ = starRingEnd ℂ a₁ * z₂ + starRingEnd ℂ a₂ * z₁ := by linear_combination hb0
  have ha1 : a₁ = starRingEnd ℂ a₂ * z₀ + starRingEnd ℂ a₀ * z₂ := by linear_combination hb1
  have ha2 : a₂ = starRingEnd ℂ a₀ * z₁ + starRingEnd ℂ a₁ * z₀ := by linear_combination hb2
  have hn : ∀ a x y w : ℂ, a * x + starRingEnd ℂ a * y * w = 0 → a ≠ 0 → ‖x‖ = ‖y‖ * ‖w‖ :=
    fun a x y w h ha ↦ mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) (by
      simpa [norm_mul, Complex.norm_conj, mul_assoc] using
        congrArg norm (eq_neg_of_add_eq_zero_left h))
  have ha0_zero : a₀ = 0 := by
    by_contra ha0_ne
    by_cases ha1_0 : a₁ = 0
    · simp only [ha1_0, map_zero, zero_mul, zero_add, add_zero] at ha0 ha2
      exact ha0_ne (two_step_zero_of_eq hz1 ha0 ha2)
    · have hnz0 := hn a₀ z₀ z₁ z₂ (by linear_combination hC - z₁ * hb1 - z₂ * hb2) ha0_ne
      have hnz1 := hn a₁ z₁ z₀ z₂ (by linear_combination hC - z₀ * hb0 - z₂ * hb2) ha1_0
      have hz0_0 : z₀ = 0 := norm_eq_zero.mp ((mul_eq_zero.mp (by nlinarith :
        ‖z₀‖ * (1 - ‖z₂‖ ^ 2) = 0)).resolve_right
        (sub_pos.mpr (pow_lt_one₀ (norm_nonneg z₂) hz2 two_ne_zero)).ne')
      have hz1_0 : z₁ = 0 := norm_eq_zero.mp (by rw [hnz1, hz0_0, norm_zero, zero_mul])
      rw [hz1_0, mul_zero, add_zero] at ha0; rw [hz0_0, mul_zero, zero_add] at ha1
      exact ha0_ne (two_step_zero_of_eq hz2 ha0 ha1)
  simp only [ha0_zero, map_zero, zero_mul, add_zero, zero_add] at ha1 ha2
  have ha1_zero := two_step_zero_of_eq hz0 ha1 ha2
  exact ⟨ha0_zero, ha1_zero, by simp [ha2, ha1_zero]⟩

private lemma heronQuartic_cyc (x y z : ℝ) : heronQuartic x y z = heronQuartic y z x := by
  rw [heronQuartic_def, heronQuartic_def]; ring

/-- Under Möbius transport centered at `z ∈ M_α`, the Heron quartic of the transformed parameters
scales by `((1 - ‖z 0‖²)(1 - ‖z 1‖²)(1 - ‖z 2‖²))²`. -/
theorem heronQuartic_cSetMobiusCoeff {α z : Fin 3 → ℂ} (hz : z ∈ tridiscCSet α) :
    heronQuartic ‖cSetMobiusCoeff α z 0‖ ‖cSetMobiusCoeff α z 1‖ ‖cSetMobiusCoeff α z 2‖ =
      ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) * (1 - ‖z 2‖ ^ 2)) ^ 2 *
        heronQuartic ‖α 0‖ ‖α 1‖ ‖α 2‖ := by
  obtain ⟨hz_b, hz_c⟩ := mem_tridiscCSet_iff.mp hz
  have hz_ball := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz_b)
  have hC : α 0 * z 0 + α 1 * z 1 + α 2 * z 2 - starRingEnd ℂ (α 0) * z 1 * z 2 -
      starRingEnd ℂ (α 1) * z 0 * z 2 - starRingEnd ℂ (α 2) * z 0 * z 1 = 0 := by
    rw [cSetPoly_def] at hz_c; linear_combination hz_c
  rw [cSetMobiusCoeff_zero, cSetMobiusCoeff_one, cSetMobiusCoeff_two]
  change heronQuartic ‖cSetMobiusStep (α 0) (α 1) (α 2) (z 0) (z 1) (z 2)‖
    ‖cSetMobiusStep (α 1) (α 2) (α 0) (z 1) (z 2) (z 0)‖
    ‖cSetMobiusStep (α 2) (α 0) (α 1) (z 2) (z 0) (z 1)‖ = _
  by_cases h2 : α 2 - starRingEnd ℂ (α 0) * z 1 - starRingEnd ℂ (α 1) * z 0 ≠ 0
  · exact heronQuartic_cSetMobiusStep_aux hC h2
  by_cases h0 : α 0 - starRingEnd ℂ (α 1) * z 2 - starRingEnd ℂ (α 2) * z 1 ≠ 0
  · have h := heronQuartic_cSetMobiusStep_aux (a₀ := α 1) (a₁ := α 2) (a₂ := α 0)
      (z₀ := z 1) (z₁ := z 2) (z₂ := z 0) (by linear_combination hC) h0
    rw [heronQuartic_cyc, heronQuartic_cyc (‖α 0‖) ‖α 1‖ ‖α 2‖]
    rwa [show (1 - ‖z 1‖ ^ 2) * (1 - ‖z 2‖ ^ 2) * (1 - ‖z 0‖ ^ 2) =
      (1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) * (1 - ‖z 2‖ ^ 2) by ring] at h
  by_cases h1 : α 1 - starRingEnd ℂ (α 2) * z 0 - starRingEnd ℂ (α 0) * z 2 ≠ 0
  · have h := heronQuartic_cSetMobiusStep_aux (a₀ := α 2) (a₁ := α 0) (a₂ := α 1)
      (z₀ := z 2) (z₁ := z 0) (z₂ := z 1) (by linear_combination hC) h1
    rw [← heronQuartic_cyc, ← heronQuartic_cyc ‖α 2‖ ‖α 0‖ ‖α 1‖]
    rwa [show (1 - ‖z 2‖ ^ 2) * (1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) =
      (1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2) * (1 - ‖z 2‖ ^ 2) by ring] at h
  push Not at h0 h1 h2
  obtain ⟨ha0, ha1, ha2⟩ :=
    all_beta_zero_implies_alpha_zero (hz_ball 0) (hz_ball 1) (hz_ball 2) hC h0 h1 h2
  simp [cSetMobiusStep, ha0, ha1, ha2, heronQuartic_def]

/-- Möbius transport preserves `FormsTriangleSides` at every point `z ∈ tridiscCSet α`. -/
theorem formsTriangleSides_cSetMobiusCoeff {α z : Fin 3 → ℂ} (hα : FormsTriangleSides α)
    (hz : z ∈ tridiscCSet α) : FormsTriangleSides (cSetMobiusCoeff α z) := by
  rw [formsTriangleSides_finThree_iff,
    formsTriangleSides_iff_heronQuartic_pos (norm_nonneg _) (norm_nonneg _) (norm_nonneg _),
    heronQuartic_cSetMobiusCoeff hz]
  have hz_b := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp (mem_tridiscCSet_iff.mp hz).1)
  have hsq : ∀ j : Fin 3, 0 < 1 - ‖z j‖ ^ 2 := fun j ↦
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hz_b j) two_ne_zero)
  exact mul_pos (pow_pos (mul_pos (mul_pos (hsq 0) (hsq 1)) (hsq 2)) 2)
    ((formsTriangleSides_iff_heronQuartic_pos (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _)).mp (formsTriangleSides_finThree_iff.mp hα))

/-- In the degenerate case `a = b = 1 / 2`, `kzDomainSet (1 / 2) (1 / 2)` coincides with the
open unit bidisc `Metric.ball (0 : Fin 2 → ℂ) 1`. -/
theorem kzDomainSet_half_half_eq_ball :
    kzDomainSet (1 / 2 : ℂ) (1 / 2 : ℂ) = Metric.ball (0 : Fin 2 → ℂ) 1 := by
  ext z; refine ⟨fun hz ↦ (mem_kzDomainSet_iff.mp hz).1, fun hz ↦ mem_kzDomainSet_iff.mpr ⟨hz, ?_⟩⟩
  have hz_ball := (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hz)
  have hs : ∀ j : Fin 2, 0 < 1 - ‖z j‖ ^ 2 := fun j ↦
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hz_ball j) two_ne_zero)
  have hn : ∀ j : Fin 2, 0 < ‖1 - z j‖ ^ 2 := fun j ↦ sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr fun h ↦ by have := hz_ball j; rw [← h] at this; norm_num at this))
  have hid : ((2 * (1 - ‖z 0‖ ^ 2) * ‖1 - z 1‖ ^ 2 + 2 * (1 - ‖z 1‖ ^ 2) * ‖1 - z 0‖ ^ 2 : ℝ)
      : ℂ) = ((4 * (‖kzDenom (1 / 2 : ℂ) (1 / 2 : ℂ) z‖ ^ 2 -
        ‖kzNum (1 / 2 : ℂ) (1 / 2 : ℂ) z‖ ^ 2) : ℝ) : ℂ) := by
    have hns : ∀ x : ℂ, (‖x‖ : ℂ) ^ 2 = x * starRingEnd ℂ x := fun x ↦ (Complex.mul_conj' x).symm
    push_cast; rw [hns (z 0), hns (z 1), hns (1 - z 0), hns (1 - z 1),
      hns (kzDenom (1 / 2 : ℂ) (1 / 2 : ℂ) z), hns (kzNum (1 / 2 : ℂ) (1 / 2 : ℂ) z),
      kzDenom_def, kzNum_def]
    simp only [map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat]; ring
  nlinarith [Complex.ofReal_injective hid, mul_pos (mul_pos zero_lt_two (hs 0)) (hn 1),
    mul_pos (mul_pos zero_lt_two (hs 1)) (hn 0), norm_nonneg (kzNum (1 / 2 : ℂ) (1 / 2 : ℂ) z),
    norm_nonneg (kzDenom (1 / 2 : ℂ) (1 / 2 : ℂ) z)]

end Papers.arxiv_2509_05480
