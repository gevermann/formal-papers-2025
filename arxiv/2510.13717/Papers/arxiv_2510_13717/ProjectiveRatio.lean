module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen-Yu Chi, Ming Hsuan Kang, Yu Hsuan
   Hsieh, "Algebraic Constructions of Universal Cycles on Grassmannians G_q(2,n)",
   arXiv:2510.13717v1, https://arxiv.org/abs/2510.13717v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Papers.arxiv_2510_13717.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card

/-!
# Projective Ratio Projection, Fiber Theorem, and Odd/Even Parity Analysis

This module develops the projective-ratio map $\Phi : \mathrm{Gr}_F(2, E) \to \mathcal{C}$ of
Section 2 (`sec:algebraic-decomposition`) of `arXiv:2510.13717` under standard Lean axioms and
proves:
- Basis invariance of the projective ratio $\mathrm{pr}(v, w) = v / w \pmod{\mathrm{PGL}_2(F)}$,
  yielding the canonical projection `ratioProj`.
- Exact identification of $\Phi$-fibers with $\Gamma$-orbits (`ratioProj_eq_iff_exists_scale`).
- For odd $n = [E : F]$, absence of quadratic elements in $E \setminus F$, freeness of the
  $\mathrm{PGL}_2(F)$ action on $E^\times \setminus F^\times$ and of $\Gamma$ on
  $\mathrm{Gr}_F(2, E)$, exact count $|\mathcal{C}| = (q^{n-1} - 1)/(q^2 - 1)$, and uniform
  $\Phi$-fiber size $|\Gamma| = (q^n - 1)/(q - 1)$.
- For even $n$, the subfield-plane obstruction from $\mathbb{F}_{q^2} \subset \mathbb{F}_{q^n}$:
  its $\Gamma$-stabilizer has cardinality $q + 1$, so its $\Phi$-fiber has size
  $|\Gamma|/(q + 1)$.

## Main declarations

* `Papers.«arxiv-2510.13717».spanPairGrassmannian`,
  `Papers.«arxiv-2510.13717».pairRatioOrbit`, `Papers.«arxiv-2510.13717».ratioProj`: two-vector
  Grassmannian constructor and projective-ratio map $\Phi : \mathrm{Gr}_F(2, E) \to \mathcal{C}$.
* `Papers.«arxiv-2510.13717».ratioProj_eq_iff_exists_scale`: $\Phi$-fibers equal
  $\Gamma$-orbits.
* `Papers.«arxiv-2510.13717».eq_zero_of_quadratic_eval_eq_zero`,
  `Papers.«arxiv-2510.13717».pglMobius_eq_self_iff`,
  `Papers.«arxiv-2510.13717».gammaScaleGrassmannian_eq_self_iff`: odd-$n$ freeness theorems.
* `Papers.«arxiv-2510.13717».card_ratioOrbit_of_odd_finrank`,
  `Papers.«arxiv-2510.13717».card_ratioProj_fiber_of_odd_finrank`: exact orbit and fiber counts.
* `Papers.«arxiv-2510.13717».subfieldPlane_stabilizer_card_of_even`: even-$n$ subfield-plane
  obstruction.

## Source correspondence

* Section 2.1–2.2 (`sec:algebraic-decomposition`) and Remark (Even $n$) in `arXiv:2510.13717`.
-/

public section

namespace Papers.arxiv_2510_13717

open scoped MatrixGroups Polynomial

section ProjectiveRatioProjection

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

private lemma algebraMap_ne_zero' {a : F} (ha : a ≠ 0) : algebraMap F E a ≠ 0 := by
  simpa using (algebraMap F E).injective.ne ha

/-- If $(v, w)$ is $F$-linearly independent in $E$, then $v / w \notin F$. -/
lemma div_notMem_range_of_linearIndependent {v w : E}
    (hli : LinearIndependent F ![v, w]) :
    v / w ∉ Set.range (algebraMap F E) := by
  have hw : w ≠ 0 := fun hw0 ↦ hli.ne_zero 1 (by simpa using hw0)
  rintro ⟨c, hc⟩
  rw [eq_comm, div_eq_iff hw] at hc
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ i : Fin 2, (![-1, c] i) • ![v, w] i = 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, map_neg, map_one, neg_mul, one_mul]
    linear_combination -hc
  have h0 := hli ![-1, c] hsum 0
  simp at h0

/-- Conversely, if $w \ne 0$ and $v / w \notin F$, then $(v, w)$ is $F$-linearly independent. -/
lemma linearIndependent_pair_of_div_notMem {v w : E} (hw : w ≠ 0)
    (hdiv : v / w ∉ Set.range (algebraMap F E)) :
    LinearIndependent F ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro f hsum i
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.smul_def] at hsum
  have hf0 : f 0 = 0 := by
    by_contra h0
    refine hdiv ⟨-(f 1) / f 0, ?_⟩
    rw [eq_comm, div_eq_iff hw, map_div₀, map_neg, div_mul_eq_mul_div,
      eq_div_iff (algebraMap_ne_zero' F E h0)]
    linear_combination hsum
  have hf1 : f 1 = 0 := by
    rw [hf0, map_zero, zero_mul, zero_add] at hsum
    have : algebraMap F E (f 1) = 0 := (mul_eq_zero.mp hsum).resolve_right hw
    exact (algebraMap F E).injective (by simpa using this)
  fin_cases i <;> assumption

/-- Dimension of the $F$-span of an $F$-linearly independent pair in $E$. -/
theorem finrank_span_pair {v w : E} (hli : LinearIndependent F ![v, w]) :
    Module.finrank F (Submodule.span F {v, w}) = 2 := by
  have hrange : Set.range ![v, w] = {v, w} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Point of `Grassmannian F 2 E` spanned by an $F$-linearly independent pair $(v, w)$. -/
def spanPairGrassmannian {v w : E} (hli : LinearIndependent F ![v, w]) :
    Grassmannian F 2 E :=
  have : FiniteDimensional F (Submodule.span F {v, w}) :=
    .of_finrank_eq_succ (finrank_span_pair F E hli)
  mkGrassmannian F E (Submodule.span F {v, w}) (finrank_span_pair F E hli)

/-- Underlying submodule of `spanPairGrassmannian`. -/
@[simp]
theorem submodule_spanPairGrassmannian {v w : E} (hli : LinearIndependent F ![v, w]) :
    (spanPairGrassmannian F E hli).submodule = Submodule.span F {v, w} := by
  have : FiniteDimensional F (Submodule.span F {v, w}) :=
    .of_finrank_eq_succ (finrank_span_pair F E hli)
  exact submodule_mkGrassmannian F E (Submodule.span F {v, w}) (finrank_span_pair F E hli)

private lemma linearIndependent_pair_of_basis {W : Submodule F E}
    (b : Module.Basis (Fin 2) F W) :
    LinearIndependent F ![(b 0 : E), (b 1 : E)] := by
  have hcomp : ![(b 0 : E), (b 1 : E)] = W.subtype ∘ b := by
    ext i
    fin_cases i <;> rfl
  rw [hcomp]
  exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)

private lemma span_pair_of_basis {W : Submodule F E}
    (b : Module.Basis (Fin 2) F W) :
    Submodule.span F {(b 0 : E), (b 1 : E)} = W := by
  have hmap := congr_arg (Submodule.map W.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
  have himg : (W.subtype '' Set.range b) = {(b 0 : E), (b 1 : E)} := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, (⟨rfl⟩ | ⟨rfl⟩), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨b 0, Or.inl rfl, rfl⟩
      · exact ⟨b 1, Or.inr rfl, rfl⟩
  rw [himg] at hmap
  exact hmap

/-- The projective ratio class $\mathrm{pr}(v, w) \in \mathcal{C}$ of a linearly independent pair
$(v, w)$. -/
def pairRatioOrbit {v w : E} (hli : LinearIndependent F ![v, w]) : RatioOrbit F E :=
  ratioOrbitMk F E ⟨v / w, div_notMem_range_of_linearIndependent F E hli⟩

/-- Unfolding characterization of `pairRatioOrbit`. -/
theorem pairRatioOrbit_def {v w : E} (hli : LinearIndependent F ![v, w]) :
    pairRatioOrbit F E hli =
      ratioOrbitMk F E ⟨v / w, div_notMem_range_of_linearIndependent F E hli⟩ := by rfl

/-- Two $F$-linearly independent pairs spanning the same $2$-subspace define the same projective
ratio class in $\mathcal{C}$. -/
theorem pairRatioOrbit_eq_of_span_eq {v₁ w₁ v₂ w₂ : E}
    (h₁ : LinearIndependent F ![v₁, w₁]) (h₂ : LinearIndependent F ![v₂, w₂])
    (hspan : Submodule.span F {v₁, w₁} = Submodule.span F {v₂, w₂}) :
    pairRatioOrbit F E h₁ = pairRatioOrbit F E h₂ := by
  have hmem₂ : ∀ x ∈ Submodule.span F {v₁, w₁}, ∃ a b : F, x = a • v₂ + b • w₂ := by
    intro x hx
    rw [hspan, Submodule.mem_span_pair] at hx
    obtain ⟨a, b, hab⟩ := hx
    exact ⟨a, b, hab.symm⟩
  have hmem₁ : ∀ x ∈ Submodule.span F {v₂, w₂}, ∃ a b : F, x = a • v₁ + b • w₁ := by
    intro x hx
    rw [← hspan, Submodule.mem_span_pair] at hx
    obtain ⟨a, b, hab⟩ := hx
    exact ⟨a, b, hab.symm⟩
  obtain ⟨a, b, hv₁⟩ := hmem₂ v₁ (Submodule.subset_span (Set.mem_insert v₁ {w₁}))
  obtain ⟨c, d, hw₁⟩ := hmem₂ w₁ (Submodule.subset_span (Set.mem_insert_of_mem v₁ rfl))
  obtain ⟨a', b', hv₂⟩ := hmem₁ v₂ (Submodule.subset_span (Set.mem_insert v₂ {w₂}))
  obtain ⟨c', d', hw₂⟩ := hmem₁ w₂ (Submodule.subset_span (Set.mem_insert_of_mem v₂ rfl))
  let M : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![a, b], ![c, d]]
  let N : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![a', b'], ![c', d']]
  have hMN : M * N = 1 := by
    have hv₁' : v₁ = (a * a' + b * c') • v₁ + (a * b' + b * d') • w₁ := by
      calc v₁ = a • v₂ + b • w₂ := hv₁
        _ = a • (a' • v₁ + b' • w₁) + b • (c' • v₁ + d' • w₁) := by rw [hv₂, hw₂]
        _ = (a * a' + b * c') • v₁ + (a * b' + b * d') • w₁ := by
          simp only [smul_add, smul_smul, add_smul]; abel
    have hw₁' : w₁ = (c * a' + d * c') • v₁ + (c * b' + d * d') • w₁ := by
      calc w₁ = c • v₂ + d • w₂ := hw₁
        _ = c • (a' • v₁ + b' • w₁) + d • (c' • v₁ + d' • w₁) := by rw [hv₂, hw₂]
        _ = (c * a' + d * c') • v₁ + (c * b' + d * d') • w₁ := by
          simp only [smul_add, smul_smul, add_smul]; abel
    have h1' := Fintype.linearIndependent_iff.mp h₁
    have hv_rel : ∑ i : Fin 2, ![a * a' + b * c' - 1, a * b' + b * d'] i • ![v₁, w₁] i = 0 := by
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_smul, one_smul]
      linear_combination -hv₁'
    have hw_rel : ∑ i : Fin 2, ![c * a' + d * c', c * b' + d * d' - 1] i • ![v₁, w₁] i = 0 := by
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_smul, one_smul]
      linear_combination -hw₁'
    have hfv := h1' _ hv_rel
    have hfw := h1' _ hw_rel
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [M, N, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_zero] using hfv 0
    · simpa [M, N, Matrix.mul_apply, Fin.sum_univ_two] using hfv 1
    · simpa [M, N, Matrix.mul_apply, Fin.sum_univ_two] using hfw 0
    · simpa [M, N, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_zero] using hfw 1
  have hdet : M.det ≠ 0 := by
    intro h0
    have := congr_arg Matrix.det hMN
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let A : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet
  have hw₂0 : w₂ ≠ 0 := h₂.ne_zero 1
  have hw₁0 : w₁ ≠ 0 := h₁.ne_zero 1
  have hden := mobiusDenom_ne_zero F E A (div_notMem_range_of_linearIndependent F E h₂)
  rw [pairRatioOrbit_def, pairRatioOrbit_def, eq_comm, ratioOrbitMk_eq_iff]
  refine ⟨Matrix.ProjGenLinGroup.mk A, ?_⟩
  ext
  simp only [pglMobius_mk, coe_glMobius, mobiusEval_def]
  have hv₁E : v₁ = algebraMap F E a * v₂ + algebraMap F E b * w₂ := by
    simpa [Algebra.smul_def] using hv₁
  have hw₁E : w₁ = algebraMap F E c * v₂ + algebraMap F E d * w₂ := by
    simpa [Algebra.smul_def] using hw₁
  have hA00 : A 0 0 = a := rfl
  have hA01 : A 0 1 = b := rfl
  have hA10 : A 1 0 = c := rfl
  have hA11 : A 1 1 = d := rfl
  rw [hA00, hA01, hA10, hA11]
  have hden' : algebraMap F E c * (v₂ / w₂) + algebraMap F E d ≠ 0 := by
    simpa [hA10, hA11] using hden
  rw [div_eq_iff hden', div_mul_eq_mul_div, eq_div_iff hw₁0]
  field_simp [hw₂0]
  rw [hv₁E, hw₁E]
  ring

/-- Projective ratio projection $\Phi : \mathrm{Gr}_F(2, E) \to \mathcal{C}$. -/
noncomputable def ratioProj (W : Grassmannian F 2 E) : RatioOrbit F E :=
  let b := (Module.finBasis F W.submodule).reindex (finCongr W.finrank_submodule)
  pairRatioOrbit F E (linearIndependent_pair_of_basis F E b)

/-- Evaluation of `ratioProj` on a $2$-subspace spanned by an $F$-linearly independent pair. -/
@[simp]
theorem ratioProj_spanPairGrassmannian {v w : E} (hli : LinearIndependent F ![v, w]) :
    ratioProj F E (spanPairGrassmannian F E hli) = pairRatioOrbit F E hli := by
  let W := spanPairGrassmannian F E hli
  let b := (Module.finBasis F W.submodule).reindex (finCongr W.finrank_submodule)
  exact pairRatioOrbit_eq_of_span_eq F E
    (linearIndependent_pair_of_basis F E b) hli
    ((span_pair_of_basis F E b).trans (submodule_spanPairGrassmannian F E hli))

/-- Scaling by $u \in E^\times$ preserves the projective ratio class. -/
@[simp]
theorem ratioProj_scaleGrassmannian (u : Eˣ) (W : Grassmannian F 2 E) :
    ratioProj F E (scaleGrassmannian F E u W) = ratioProj F E W := by
  let b := (Module.finBasis F W.submodule).reindex (finCongr W.finrank_submodule)
  let v₀ : E := (b 0 : E)
  let w₀ : E := (b 1 : E)
  have hli : LinearIndependent F ![v₀, w₀] := linearIndependent_pair_of_basis F E b
  have hspan : Submodule.span F {v₀, w₀} = W.submodule := span_pair_of_basis F E b
  have hW : W = spanPairGrassmannian F E hli :=
    Grassmannian.ext (hspan.symm.trans (submodule_spanPairGrassmannian F E hli).symm)
  have hli_u : LinearIndependent F ![(u : E) * v₀, (u : E) * w₀] := by
    have hw : (u : E) * w₀ ≠ 0 := mul_ne_zero u.ne_zero (hli.ne_zero 1)
    refine linearIndependent_pair_of_div_notMem F E hw ?_
    rw [mul_div_mul_left _ _ u.ne_zero]
    exact div_notMem_range_of_linearIndependent F E hli
  have huW : scaleGrassmannian F E u W = spanPairGrassmannian F E hli_u := by
    apply Grassmannian.ext
    rw [submodule_scaleGrassmannian, submodule_spanPairGrassmannian, ← hspan,
      scaleSubspace_span_pair]
  rw [huW, ratioProj_spanPairGrassmannian F E hli_u]
  conv_rhs => rw [hW, ratioProj_spanPairGrassmannian F E hli]
  simp only [pairRatioOrbit_def, mul_div_mul_left _ _ u.ne_zero]

/-- Scaling by $g \in \Gamma$ preserves the projective ratio class. -/
@[simp]
theorem ratioProj_gammaScaleGrassmannian (g : GammaGroup F E) (W : Grassmannian F 2 E) :
    ratioProj F E (gammaScaleGrassmannian F E g W) = ratioProj F E W := by
  induction g using gammaGroup_induction_on with | h u =>
  rw [gammaScaleGrassmannian_mk]
  exact ratioProj_scaleGrassmannian F E u W

/-- Two $2$-subspaces lie in the same $\Phi$-fiber if and only if they lie in the same
$\Gamma$-orbit. -/
theorem ratioProj_eq_iff_exists_scale (W W' : Grassmannian F 2 E) :
    ratioProj F E W = ratioProj F E W' ↔
      ∃ g : GammaGroup F E, gammaScaleGrassmannian F E g W = W' := by
  constructor
  · intro h
    let b := (Module.finBasis F W.submodule).reindex (finCongr W.finrank_submodule)
    let b' := (Module.finBasis F W'.submodule).reindex (finCongr W'.finrank_submodule)
    let v₀ : E := (b 0 : E)
    let w₀ : E := (b 1 : E)
    let v₀' : E := (b' 0 : E)
    let w₀' : E := (b' 1 : E)
    have hli : LinearIndependent F ![v₀, w₀] := linearIndependent_pair_of_basis F E b
    have hli' : LinearIndependent F ![v₀', w₀'] := linearIndependent_pair_of_basis F E b'
    have hspan : Submodule.span F {v₀, w₀} = W.submodule := span_pair_of_basis F E b
    have hspan' : Submodule.span F {v₀', w₀'} = W'.submodule := span_pair_of_basis F E b'
    have hratio : pairRatioOrbit F E hli = pairRatioOrbit F E hli' := h
    rw [pairRatioOrbit_def, pairRatioOrbit_def, ratioOrbitMk_eq_iff] at hratio
    obtain ⟨γ, hγ⟩ := hratio
    induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    have hγval : mobiusEval F E A (v₀ / w₀) = v₀' / w₀' := by
      simpa using congr_arg Subtype.val hγ
    let v : E := algebraMap F E (A 0 0) * v₀ + algebraMap F E (A 0 1) * w₀
    let w : E := algebraMap F E (A 1 0) * v₀ + algebraMap F E (A 1 1) * w₀
    have hw1 : w₀ ≠ 0 := hli.ne_zero 1
    have hw1' : w₀' ≠ 0 := hli'.ne_zero 1
    have hden := mobiusDenom_ne_zero F E A (div_notMem_range_of_linearIndependent F E hli)
    have hw_div : w = (algebraMap F E (A 1 0) * (v₀ / w₀) + algebraMap F E (A 1 1)) * w₀ := by
      simp only [w, add_mul, mul_assoc, div_mul_cancel₀ _ hw1]
    have hv_div : v = (algebraMap F E (A 0 0) * (v₀ / w₀) + algebraMap F E (A 0 1)) * w₀ := by
      simp only [v, add_mul, mul_assoc, div_mul_cancel₀ _ hw1]
    have hw0 : w ≠ 0 := by
      rw [hw_div]
      exact mul_ne_zero hden hw1
    have hvw_ratio : v / w = v₀' / w₀' := by
      rw [hv_div, hw_div, mul_div_mul_right _ _ hw1, ← mobiusEval_def, hγval]
    have hspan_vw : Submodule.span F {v, w} = W.submodule := by
      rw [← hspan]
      let S₀ : Submodule F E := Submodule.span F {v₀, w₀}
      have hv₀S : v₀ ∈ S₀ := Submodule.subset_span (Set.mem_insert v₀ {w₀})
      have hw₀S : w₀ ∈ S₀ := Submodule.subset_span (Set.mem_insert_of_mem v₀ rfl)
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · intro x hx
        rcases hx with rfl | rfl
        · simpa [Algebra.smul_def, v] using add_mem (S₀.smul_mem (A 0 0) hv₀S)
            (S₀.smul_mem (A 0 1) hw₀S)
        · simpa [Algebra.smul_def, w] using add_mem (S₀.smul_mem (A 1 0) hv₀S)
            (S₀.smul_mem (A 1 1) hw₀S)
      · have hAinv := A.inv_mul
        let B : Matrix (Fin 2) (Fin 2) F := (A⁻¹ : GL (Fin 2) F)
        have hB00 : B 0 0 * A 0 0 + B 0 1 * A 1 0 = 1 := by
          simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hAinv 0) 0
        have hB01 : B 0 0 * A 0 1 + B 0 1 * A 1 1 = 0 := by
          simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hAinv 0) 1
        have hB10 : B 1 0 * A 0 0 + B 1 1 * A 1 0 = 0 := by
          simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hAinv 1) 0
        have hB11 : B 1 0 * A 0 1 + B 1 1 * A 1 1 = 1 := by
          simpa [B, Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hAinv 1) 1
        have hb0 : v₀ = B 0 0 • v + B 0 1 • w := by
          simp only [Algebra.smul_def, v, w]
          have e0 : algebraMap F E (B 0 0) * algebraMap F E (A 0 0) +
              algebraMap F E (B 0 1) * algebraMap F E (A 1 0) = 1 := by
            rw [← map_mul, ← map_mul, ← map_add, hB00, map_one]
          have e1 : algebraMap F E (B 0 0) * algebraMap F E (A 0 1) +
              algebraMap F E (B 0 1) * algebraMap F E (A 1 1) = 0 := by
            rw [← map_mul, ← map_mul, ← map_add, hB01, map_zero]
          linear_combination -v₀ * e0 - w₀ * e1
        have hb1 : w₀ = B 1 0 • v + B 1 1 • w := by
          simp only [Algebra.smul_def, v, w]
          have e0 : algebraMap F E (B 1 0) * algebraMap F E (A 0 0) +
              algebraMap F E (B 1 1) * algebraMap F E (A 1 0) = 0 := by
            rw [← map_mul, ← map_mul, ← map_add, hB10, map_zero]
          have e1 : algebraMap F E (B 1 0) * algebraMap F E (A 0 1) +
              algebraMap F E (B 1 1) * algebraMap F E (A 1 1) = 1 := by
            rw [← map_mul, ← map_mul, ← map_add, hB11, map_one]
          linear_combination -v₀ * e0 - w₀ * e1
        refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · rw [hb0]
          exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v {w})))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem v rfl)))
        · rw [hb1]
          exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v {w})))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem v rfl)))
    let u : Eˣ := Units.mk0 (w₀' / w) (div_ne_zero hw1' hw0)
    refine ⟨gammaMk F E u, Grassmannian.ext ?_⟩
    have huv : (u : E) * v = v₀' := by
      have : (w₀' / w) * v = w₀' * (v / w) := by ring
      rw [show (u : E) = w₀' / w from rfl, this, hvw_ratio, mul_div_cancel₀ _ hw1']
    have huw : (u : E) * w = w₀' := by
      rw [show (u : E) = w₀' / w from rfl, div_mul_cancel₀ _ hw0]
    rw [gammaScaleGrassmannian_mk, submodule_scaleGrassmannian, ← hspan_vw,
      scaleSubspace_span_pair, huv, huw, hspan']
  · rintro ⟨g, rfl⟩
    exact (ratioProj_gammaScaleGrassmannian F E g W).symm

/-- Surjectivity of $\Phi : \mathrm{Gr}_F(2, E) \to \mathcal{C}$. -/
theorem ratioProj_surjective : Function.Surjective (ratioProj F E) := by
  intro c
  induction c using ratioOrbit_induction_on with | h z =>
  have hli : LinearIndependent F ![z.1, (1 : E)] :=
    linearIndependent_pair_of_div_notMem F E one_ne_zero (by simpa using z.2)
  refine ⟨spanPairGrassmannian F E hli, ?_⟩
  rw [ratioProj_spanPairGrassmannian F E hli]
  simp [pairRatioOrbit_def]

end ProjectiveRatioProjection

section OddDimensionFreeness

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

/-- When $[E : F]$ is odd, no element outside $F$ satisfies a nontrivial quadratic equation
over $F$. -/
theorem eq_zero_of_quadratic_eval_eq_zero [FiniteDimensional F E]
    (hodd : Odd (Module.finrank F E)) {z : E} (hz : z ∉ Set.range (algebraMap F E))
    {a b c : F} (heq : algebraMap F E a * z ^ 2 + algebraMap F E b * z + algebraMap F E c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : a = 0 := by
    by_contra ha0
    let p : F[X] := Polynomial.X ^ 2 + Polynomial.C (b / a) * Polynomial.X + Polynomial.C (c / a)
    have hp0 : Polynomial.aeval z p = 0 := by
      simp only [p, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [map_div₀, map_div₀]
      have haE : algebraMap F E a ≠ 0 := algebraMap_ne_zero' F E ha0
      field_simp [haE]
      linear_combination heq
    have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
    have hdvd : minpoly F z ∣ p := minpoly.dvd F z hp0
    have hpne : p ≠ 0 := by
      intro hpz
      have hcoeff : p.coeff 2 = 0 := by rw [hpz, Polynomial.coeff_zero]
      simp [p] at hcoeff
    have hdeg_le : (minpoly F z).natDegree ≤ 2 := by
      have := Polynomial.natDegree_le_of_dvd hdvd hpne
      have hpdeg : p.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      omega
    have hdeg_ge : 2 ≤ (minpoly F z).natDegree := by
      by_contra hlt
      have hpos := minpoly.natDegree_pos hint
      have h1 : (minpoly F z).natDegree = 1 := by omega
      have hmon : (minpoly F z).Monic := minpoly.monic hint
      have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      have hc1 : (minpoly F z).coeff 1 = 1 := by
        rw [← h1, Polynomial.coeff_natDegree]
        exact hmon.leadingCoeff
      have hroot : Polynomial.aeval z (minpoly F z) = 0 := minpoly.aeval F z
      conv_lhs at hroot => rw [hlin, hc1]
      simp only [map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_one, one_mul] at hroot
      refine hz ⟨-(minpoly F z).coeff 0, ?_⟩
      rw [map_neg]
      linear_combination -hroot
    have hdeg2 : (minpoly F z).natDegree = 2 := by omega
    have hfinK : Module.finrank F (IntermediateField.adjoin F ({z} : Set E)) = 2 := by
      rw [IntermediateField.adjoin.finrank hint, hdeg2]
    have hdvd_n : 2 ∣ Module.finrank F E := by
      rw [← hfinK]
      exact ⟨Module.finrank (IntermediateField.adjoin F ({z} : Set E)) E,
        (Module.finrank_mul_finrank F (IntermediateField.adjoin F ({z} : Set E)) E).symm⟩
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd_n)) hodd
  have hb : b = 0 := by
    by_contra hb0
    rw [ha, map_zero, zero_mul, zero_add] at heq
    refine hz ⟨-c / b, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff (algebraMap_ne_zero' F E hb0)]
    linear_combination -heq
  have hc : c = 0 := by
    rw [ha, hb, map_zero, zero_mul, zero_mul, zero_add, zero_add] at heq
    exact (algebraMap F E).injective (by simpa using heq)
  exact ⟨ha, hb, hc⟩

/-- When $[E : F]$ is odd, $\mathrm{PGL}_2(F)$ acts freely on $E^\times \setminus F^\times$. -/
theorem pglMobius_eq_self_iff [FiniteDimensional F E]
    (hodd : Odd (Module.finrank F E)) {γ : PGL(2, F)} {z : NonBaseField F E} :
    pglMobius F E γ z = z ↔ γ = 1 := by
  constructor
  · intro h
    induction γ using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    have hden := mobiusDenom_ne_zero F E A z.2
    have heq : mobiusEval F E A z.1 = z.1 := by
      simpa using congr_arg Subtype.val h
    rw [mobiusEval_def, div_eq_iff hden] at heq
    have hquad : algebraMap F E (A 1 0) * z.1 ^ 2 +
        algebraMap F E (A 1 1 - A 0 0) * z.1 + algebraMap F E (-(A 0 1)) = 0 := by
      simp only [map_sub, map_neg]
      linear_combination -heq
    obtain ⟨h10, h1100, h01⟩ := eq_zero_of_quadratic_eval_eq_zero F E hodd z.2 hquad
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_entries]
    exact ⟨neg_eq_zero.mp h01, h10, (sub_eq_zero.mp h1100).symm⟩
  · rintro rfl
    exact pglMobius_one F E z

/-- When $[E : F]$ is odd, the stabilizer of any $2$-subspace $W \in \mathrm{Gr}_F(2, E)$ under
$E^\times$ is precisely $F^\times$. -/
theorem scaleSubspace_two_eq_self_iff [FiniteDimensional F E]
    (hodd : Odd (Module.finrank F E)) {W : Grassmannian F 2 E} {u : Eˣ} :
    scaleSubspace F E u W.submodule = W.submodule ↔ (u : E) ∈ Set.range (algebraMap F E) := by
  constructor
  · intro h
    let b := (Module.finBasis F W.submodule).reindex (finCongr W.finrank_submodule)
    let v₀ : E := (b 0 : E)
    let w₀ : E := (b 1 : E)
    have hli : LinearIndependent F ![v₀, w₀] := linearIndependent_pair_of_basis F E b
    have hspan : Submodule.span F {v₀, w₀} = W.submodule := span_pair_of_basis F E b
    have hv₀_mem : v₀ ∈ W.submodule := (b 0).2
    have hw₀_mem : w₀ ∈ W.submodule := (b 1).2
    have huv_mem : (u : E) * v₀ ∈ Submodule.span F {v₀, w₀} := by
      rw [hspan, ← h, mem_scaleSubspace_iff]
      simpa using hv₀_mem
    have huw_mem : (u : E) * w₀ ∈ Submodule.span F {v₀, w₀} := by
      rw [hspan, ← h, mem_scaleSubspace_iff]
      simpa using hw₀_mem
    rw [Submodule.mem_span_pair] at huv_mem huw_mem
    obtain ⟨c, d, hcd⟩ := huv_mem
    obtain ⟨a, b₀, hab⟩ := huw_mem
    have h1ne : w₀ ≠ 0 := hli.ne_zero 1
    let z : E := v₀ / w₀
    have hz : z ∉ Set.range (algebraMap F E) := div_notMem_range_of_linearIndependent F E hli
    have hu_eq : (u : E) = algebraMap F E a * z + algebraMap F E b₀ := by
      have habE : algebraMap F E a * v₀ + algebraMap F E b₀ * w₀ = (u : E) * w₀ := by
        simpa [Algebra.smul_def] using hab
      have hmul : (u : E) * w₀ =
          (algebraMap F E a * z + algebraMap F E b₀) * w₀ := by
        simp only [z, add_mul, mul_assoc, div_mul_cancel₀ _ h1ne]
        exact habE.symm
      exact mul_right_cancel₀ h1ne hmul
    have huz_eq : (u : E) * z = algebraMap F E c * z + algebraMap F E d := by
      have hcdE : algebraMap F E c * v₀ + algebraMap F E d * w₀ = (u : E) * v₀ := by
        simpa [Algebra.smul_def] using hcd
      have hmul : ((u : E) * z) * w₀ =
          (algebraMap F E c * z + algebraMap F E d) * w₀ := by
        simp only [z, mul_assoc, div_mul_cancel₀ _ h1ne, add_mul]
        exact hcdE.symm
      exact mul_right_cancel₀ h1ne hmul
    have hquad : algebraMap F E a * z ^ 2 + algebraMap F E (b₀ - c) * z +
        algebraMap F E (-d) = 0 := by
      simp only [map_sub, map_neg]
      linear_combination huz_eq - z * hu_eq
    obtain ⟨ha0, _, _⟩ := eq_zero_of_quadratic_eval_eq_zero F E hodd hz hquad
    refine ⟨b₀, ?_⟩
    rw [hu_eq, ha0, map_zero, zero_mul, zero_add]
  · rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact u.ne_zero ha.symm
    have hu : u = baseUnitsHom F E (Units.mk0 a ha0) := Units.ext (by simpa using ha.symm)
    rw [hu, scaleSubspace_baseUnits]

/-- When $[E : F]$ is odd, $\Gamma = E^\times / F^\times$ acts freely on $\mathrm{Gr}_F(2, E)$. -/
theorem gammaScaleGrassmannian_eq_self_iff [FiniteDimensional F E]
    (hodd : Odd (Module.finrank F E)) {W : Grassmannian F 2 E} {g : GammaGroup F E} :
    gammaScaleGrassmannian F E g W = W ↔ g = 1 := by
  induction g using gammaGroup_induction_on with | h u =>
  rw [gammaScaleGrassmannian_mk, ← Grassmannian.submodule_inj, submodule_scaleGrassmannian,
    scaleSubspace_two_eq_self_iff F E hodd, gammaMk_eq_one_iff]

end OddDimensionFreeness

section OddCardinalities

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

/-- Cardinality of $\mathcal{C} = (E^\times \setminus F^\times)/\mathrm{PGL}_2(F)$ when
$n = [E : F]$ is odd: $|\mathcal{C}| = (q^n - q)/(q(q^2 - 1)) = (q^{n-1} - 1)/(q^2 - 1)$. -/
theorem card_ratioOrbit_of_odd_finrank (hodd : Odd (Module.finrank F E)) :
    Nat.card (RatioOrbit F E) =
      (Nat.card F ^ (Module.finrank F E - 1) - 1) / (Nat.card F ^ 2 - 1) := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have : Module.Finite F E := .of_finite
  have : Finite (RatioOrbit F E) := Finite.of_surjective _ (ratioOrbitMk_surjective F E)
  have := Fintype.ofFinite (RatioOrbit F E)
  have hPGL : Nat.card PGL(2, F) = Nat.card F ^ 3 - Nat.card F := by
    simpa [Nat.card_eq_fintype_card] using TauCeti.natCard_PGL_fin_two F
  have hPGL_pos : 0 < Nat.card PGL(2, F) := by
    rw [hPGL]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    have hq3 : Nat.card F < Nat.card F ^ 3 := lt_self_pow₀ (by omega) (by omega)
    omega
  have hNonBase : Nat.card (NonBaseField F E) = Nat.card F ^ Module.finrank F E - Nat.card F := by
    have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
    have hcomp : Fintype.card (NonBaseField F E) =
        Fintype.card E - Fintype.card {x : E // x ∈ Set.range (algebraMap F E)} :=
      Fintype.card_subtype_compl (fun x : E ↦ x ∈ Set.range (algebraMap F E))
    have hrange : Fintype.card {x : E // x ∈ Set.range (algebraMap F E)} = Nat.card F := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.ofInjective (algebraMap F E) hinj)]
    rw [Nat.card_eq_fintype_card, hcomp, hrange, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F)]
  have hfib : ∀ c : RatioOrbit F E,
      Nat.card {z : NonBaseField F E // ratioOrbitMk F E z = c} = Nat.card PGL(2, F) := by
    intro c
    induction c using ratioOrbit_induction_on with | h z₀ =>
    refine (Nat.card_congr ?_).symm
    refine Equiv.ofBijective
      (fun γ : PGL(2, F) ↦
        ⟨pglMobius F E γ z₀, ratioOrbitMk_pglMobius F E γ z₀⟩) ⟨?_, ?_⟩
    · intro γ₁ γ₂ hγ
      have h12 : pglMobius F E (γ₂⁻¹ * γ₁) z₀ = z₀ := by
        rw [pglMobius_mul]
        have hval : pglMobius F E γ₁ z₀ = pglMobius F E γ₂ z₀ := congr_arg Subtype.val hγ
        rw [hval, ← pglMobius_mul, inv_mul_cancel, pglMobius_one]
      have hunit := (pglMobius_eq_self_iff F E hodd).mp h12
      exact (inv_mul_eq_one.mp hunit).symm
    · rintro ⟨z, hz⟩
      obtain ⟨γ, hγ⟩ := (ratioOrbitMk_eq_iff F E).mp hz.symm
      exact ⟨γ, Subtype.ext hγ⟩
  have htot : Nat.card (NonBaseField F E) =
      Nat.card (RatioOrbit F E) * Nat.card PGL(2, F) := by
    have heq : NonBaseField F E ≃ Σ c : RatioOrbit F E,
        {z : NonBaseField F E // ratioOrbitMk F E z = c} :=
      (Equiv.sigmaFiberEquiv (ratioOrbitMk F E)).symm
    rw [Nat.card_congr heq, Nat.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hdiv : Nat.card (RatioOrbit F E) =
      (Nat.card F ^ Module.finrank F E - Nat.card F) / (Nat.card F ^ 3 - Nat.card F) := by
    rw [← hNonBase, ← hPGL]
    exact Nat.eq_div_of_mul_eq_left hPGL_pos.ne' htot.symm
  rw [hdiv]
  have hn : 1 ≤ Module.finrank F E := Module.finrank_pos
  have hnum : Nat.card F ^ Module.finrank F E - Nat.card F =
      Nat.card F * (Nat.card F ^ (Module.finrank F E - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel hn]
  have hden : Nat.card F ^ 3 - Nat.card F = Nat.card F * (Nat.card F ^ 2 - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  rw [hnum, hden, Nat.mul_div_mul_left _ _ Finite.card_pos]

omit [Finite F] in
/-- Uniformity of $\Phi$-fibers for odd $n$: every fiber $\Phi^{-1}([c])$ is in bijection with
$\Gamma = E^\times / F^\times$ and has cardinality $|\Gamma| = (q^n - 1) / (q - 1)$. -/
theorem card_ratioProj_fiber_of_odd_finrank (hodd : Odd (Module.finrank F E))
    (c : RatioOrbit F E) :
    Nat.card {W : Grassmannian F 2 E // ratioProj F E W = c} = Nat.card (GammaGroup F E) := by
  have : Module.Finite F E := .of_finite
  obtain ⟨W₀, hW₀⟩ := ratioProj_surjective F E c
  refine Nat.card_congr (Equiv.symm ?_)
  refine Equiv.ofBijective
    (fun g : GammaGroup F E ↦
      ⟨gammaScaleGrassmannian F E g W₀, by rw [ratioProj_gammaScaleGrassmannian, hW₀]⟩) ⟨?_, ?_⟩
  · intro g₁ g₂ hg
    have h12 : gammaScaleGrassmannian F E (g₂⁻¹ * g₁) W₀ = W₀ := by
      rw [gammaScaleGrassmannian_mul]
      have hval : gammaScaleGrassmannian F E g₁ W₀ = gammaScaleGrassmannian F E g₂ W₀ :=
        congr_arg Subtype.val hg
      rw [hval, ← gammaScaleGrassmannian_mul, inv_mul_cancel, gammaScaleGrassmannian_one]
    exact (inv_mul_eq_one.mp ((gammaScaleGrassmannian_eq_self_iff F E hodd).mp h12)).symm
  · rintro ⟨W, hW⟩
    obtain ⟨g, hg⟩ := (ratioProj_eq_iff_exists_scale F E W₀ W).mp (hW₀.trans hW.symm)
    exact ⟨g, Subtype.ext hg⟩

/-- Uniformity of $\Phi$-fibers written explicitly as $(q^n - 1)/(q - 1)$. -/
theorem card_ratioProj_fiber_eq_div_of_odd_finrank (hodd : Odd (Module.finrank F E))
    (c : RatioOrbit F E) :
    Nat.card {W : Grassmannian F 2 E // ratioProj F E W = c} =
      (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F - 1) := by
  rw [card_ratioProj_fiber_of_odd_finrank F E hodd c, card_gammaGroup]

end OddCardinalities

section EvenSubfieldObstruction

variable (F E : Type*) [Field F] [Finite F] [Field E] [Algebra F E] [Finite E]

/-- When $n = [E : F]$ is even, the quadratic subfield $\mathbb{F}_{q^2} \subset \mathbb{F}_{q^n}$
forms a $2$-dimensional $F$-subspace in $\mathrm{Gr}_F(2, E)$ whose $\Gamma$-stabilizer has
cardinality $q + 1$, so its $\Phi$-fiber has size $|\Gamma| / (q + 1)$ and cycling through all
$|\Gamma|$ elements of $\Gamma$ visits each subfield plane $q + 1$ times. -/
theorem subfieldPlane_stabilizer_card_of_even (heven : Even (Module.finrank F E)) :
    ∃ W₂ : Grassmannian F 2 E,
      Nat.card {g : GammaGroup F E // gammaScaleGrassmannian F E g W₂ = W₂} =
        Nat.card F + 1 ∧
      Nat.card {W : Grassmannian F 2 E // ratioProj F E W = ratioProj F E W₂} *
        (Nat.card F + 1) = Nat.card (GammaGroup F E) := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have : FiniteDimensional F E := Module.Finite.of_finite
  have hdvd : 2 ∣ Module.finrank F E := even_iff_two_dvd.mp heven
  let K₂ : IntermediateField F E := IntermediateField.frobeniusPow F E 2
  have hfin₂ : Module.finrank F K₂ = 2 := IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  let W₂ : Grassmannian F 2 E := mkGrassmannian F E K₂.toSubmodule hfin₂
  have hW₂_sub : W₂.submodule = K₂.toSubmodule :=
    submodule_mkGrassmannian F E K₂.toSubmodule hfin₂
  have hcardK₂ : Nat.card K₂ = Nat.card F ^ 2 :=
    IntermediateField.natCard_frobeniusPow_of_dvd hdvd
  have hstab_unit : ∀ u : Eˣ, scaleSubspace F E u W₂.submodule = W₂.submodule ↔ (u : E) ∈ K₂ := by
    intro u
    constructor
    · intro h
      have h1 : (u : E) * 1 ∈ scaleSubspace F E u W₂.submodule := by
        rw [mem_scaleSubspace_iff, hW₂_sub]
        simp
      rw [h, mul_one, hW₂_sub] at h1
      exact h1
    · intro hu
      ext x
      rw [mem_scaleSubspace_iff, hW₂_sub]
      have huinv : (u⁻¹ : Eˣ).1 ∈ K₂ := by
        simp [K₂.inv_mem hu]
      constructor
      · intro hx
        have hmul : (u : E) * ((u⁻¹ : Eˣ).1 * x) ∈ K₂ := K₂.mul_mem hu hx
        have hxK : x ∈ K₂ := by simpa [← mul_assoc] using hmul
        exact hxK
      · intro hx
        exact K₂.mul_mem huinv hx
  let H : Subgroup (GammaGroup F E) :=
    { carrier := {g | gammaScaleGrassmannian F E g W₂ = W₂}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, gammaScaleGrassmannian_mul] at ha hb ⊢
        rw [hb, ha]
      one_mem' := gammaScaleGrassmannian_one F E W₂
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc gammaScaleGrassmannian F E a⁻¹ W₂
            = gammaScaleGrassmannian F E a⁻¹ (gammaScaleGrassmannian F E a W₂) := by rw [ha]
          _ = W₂ := by
              rw [← gammaScaleGrassmannian_mul, inv_mul_cancel, gammaScaleGrassmannian_one] }
  have hK₂_stab : Nat.card H = Nat.card F + 1 := by
    let phi : K₂ˣ →* H :=
      { toFun := fun u ↦ ⟨gammaMk F E (Units.map K₂.val.toMonoidHom u), by
          change gammaScaleGrassmannian F E (gammaMk F E _) W₂ = W₂
          rw [gammaScaleGrassmannian_mk, ← Grassmannian.submodule_inj,
            submodule_scaleGrassmannian, hstab_unit]
          exact u.1.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by simp) }
    have hphi_apply : ∀ u : K₂ˣ,
        (phi u : GammaGroup F E) = gammaMk F E (Units.map K₂.val.toMonoidHom u) :=
      fun _ ↦ rfl
    have hphi_surj : Function.Surjective phi := by
      rintro ⟨g, hg⟩
      induction g using gammaGroup_induction_on with | h u =>
      have hg' : gammaScaleGrassmannian F E (gammaMk F E u) W₂ = W₂ := hg
      rw [gammaScaleGrassmannian_mk, ← Grassmannian.submodule_inj,
        submodule_scaleGrassmannian, hstab_unit] at hg'
      have hu0 : (⟨(u : E), hg'⟩ : K₂) ≠ 0 := by
        intro h0
        exact u.ne_zero (congr_arg Subtype.val h0)
      refine ⟨Units.mk0 ⟨(u : E), hg'⟩ hu0, Subtype.ext ?_⟩
      rw [hphi_apply]
      congr 1
      ext
      rfl
    have hphi_ker : phi.ker = (Units.map (algebraMap F K₂ : F →* K₂)).range := by
      ext u
      rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, hphi_apply,
        gammaMk_eq_one_iff, MonoidHom.mem_range]
      constructor
      · rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := by
          rintro rfl
          rw [map_zero] at ha
          exact u.ne_zero (Subtype.ext (by simpa using ha.symm))
        refine ⟨Units.mk0 a ha0, Units.ext (Subtype.ext ?_)⟩
        simpa [Algebra.algebraMap_eq_smul_one] using ha
      · rintro ⟨a, rfl⟩
        exact ⟨a.1, by simp [Algebra.algebraMap_eq_smul_one]⟩
    have hlag := Subgroup.card_mul_index phi.ker
    have hrange_eq : Nat.card phi.range = Nat.card H := by
      rw [MonoidHom.range_eq_top.mpr hphi_surj]
      simp
    have hquot : Nat.card (K₂ˣ ⧸ phi.ker) = Nat.card H := by
      rw [← hrange_eq]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange phi).toEquiv
    have hker_card : Nat.card phi.ker = Nat.card F - 1 := by
      rw [hphi_ker]
      have hinj : Function.Injective (Units.map (algebraMap F K₂ : F →* K₂)) := by
        intro a b hab
        ext
        exact (algebraMap F K₂).injective
          (by simpa using congr_arg (fun x : K₂ˣ ↦ (x : K₂)) hab)
      have heqv : Fˣ ≃ (Units.map (algebraMap F K₂ : F →* K₂)).range :=
        Equiv.ofInjective _ hinj
      rw [← Nat.card_congr heqv, Nat.card_units]
    have hK₂u : Nat.card K₂ˣ = Nat.card F ^ 2 - 1 := by
      rw [Nat.card_units, hcardK₂]
    have hq_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    have hmul : (Nat.card F - 1) * Nat.card H = (Nat.card F - 1) * (Nat.card F + 1) := by
      calc (Nat.card F - 1) * Nat.card H
          = Nat.card phi.ker * phi.ker.index := by
              rw [hker_card, Subgroup.index_eq_card, hquot]
        _ = Nat.card K₂ˣ := hlag
        _ = Nat.card F ^ 2 - 1 := hK₂u
        _ = (Nat.card F - 1) * (Nat.card F + 1) := by
              have hq1 : 1 ≤ Nat.card F := Nat.one_le_of_lt Finite.one_lt_card
              zify [hq1, Nat.one_le_pow 2 (Nat.card F) (by omega)]
              ring
    exact mul_left_cancel₀ hq_pos.ne' hmul
  have hfib_size : ∀ W : Grassmannian F 2 E, ratioProj F E W = ratioProj F E W₂ →
      Nat.card {g : GammaGroup F E // gammaScaleGrassmannian F E g W₂ = W} = Nat.card F + 1 := by
    intro W hW
    obtain ⟨g₀, rfl⟩ := (ratioProj_eq_iff_exists_scale F E W₂ W).mp hW.symm
    have heqv : {g : GammaGroup F E //
        gammaScaleGrassmannian F E g W₂ = gammaScaleGrassmannian F E g₀ W₂} ≃ H :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g, by
          change gammaScaleGrassmannian F E (g₀⁻¹ * g) W₂ = W₂
          rw [gammaScaleGrassmannian_mul, hg, ← gammaScaleGrassmannian_mul, inv_mul_cancel,
            gammaScaleGrassmannian_one]⟩
        invFun := fun ⟨h, hh⟩ ↦ ⟨g₀ * h, by
          have hh' : gammaScaleGrassmannian F E h W₂ = W₂ := hh
          rw [gammaScaleGrassmannian_mul, hh']⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by group) }
    rw [Nat.card_congr heqv, hK₂_stab]
  have htot : Nat.card (GammaGroup F E) =
      Nat.card {W : Grassmannian F 2 E // ratioProj F E W = ratioProj F E W₂} *
        (Nat.card F + 1) := by
    let f : GammaGroup F E → {W : Grassmannian F 2 E // ratioProj F E W = ratioProj F E W₂} :=
      fun g ↦ ⟨gammaScaleGrassmannian F E g W₂, ratioProj_gammaScaleGrassmannian F E g W₂⟩
    have heq : GammaGroup F E ≃
        Σ W : {W : Grassmannian F 2 E // ratioProj F E W = ratioProj F E W₂},
          {g : GammaGroup F E // f g = W} :=
      (Equiv.sigmaFiberEquiv f).symm
    rw [Nat.card_congr heq, Nat.card_sigma]
    have hconst : ∀ W : {W : Grassmannian F 2 E // ratioProj F E W = ratioProj F E W₂},
        Nat.card {g : GammaGroup F E // f g = W} = Nat.card F + 1 := by
      rintro ⟨W, hW⟩
      have heqv : {g : GammaGroup F E // f g = ⟨W, hW⟩} ≃
          {g : GammaGroup F E // gammaScaleGrassmannian F E g W₂ = W} :=
        { toFun := fun ⟨g, hg⟩ ↦ ⟨g, congr_arg Subtype.val hg⟩
          invFun := fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heqv, hfib_size W hW]
    have : Finite (Grassmannian F 2 E) :=
      Finite.of_equiv _ (grassmannianEquivSubtypeFinrank F E 2).symm
    have := Fintype.ofFinite {W : Grassmannian F 2 E // ratioProj F E W = ratioProj F E W₂}
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact ⟨W₂, hK₂_stab, htot.symm⟩

end EvenSubfieldObstruction

end Papers.arxiv_2510_13717
