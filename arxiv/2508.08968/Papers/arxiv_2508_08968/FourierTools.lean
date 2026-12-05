module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Niepel, "Parseval-type identities
   for Gowers uniformity norms in finite abelian groups", arXiv:2508.08968,
   https://arxiv.org/abs/2508.08968. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Expectation-Normalized Fourier Analysis and Subgroup Averages

This module provides finite-group subgroup/coset expectations and sums, the
expectation-normalized Fourier transform, inversion, Parseval's identity, and standard subgroup
Poisson summation for Martin Niepel's paper *Parseval-type identities for Gowers uniformity norms
in finite abelian groups* (`arXiv:2508.08968v1`).

## Main declarations

* `subgroupExpect`, `subgroupSum`, `cosetExpect`: expectation and summation over finite
  subgroups and cosets without requiring decidability typeclasses in public signatures.
* `fourierCoeff`, `fourierTransformLM`, `fourierTransformLinearEquiv`: expectation-normalized
  Fourier transform and its inverse.
* `sum_fourierCoeff_mul_char`, `expect_mul_conj_eq_sum_fourierCoeff`,
  `expect_subgroup_eq_sum_orthogonalAnnihilator`: Fourier inversion, classical Parseval identity,
  and standard subgroup Poisson summation.

## Source correspondence

* Section 1 & Section 2 (`main.tex` lines 84–87, 318–320): expectation-normalized Fourier
  transform `fourierCoeff`, Parseval identity, and subgroup Poisson summation.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2508_08968

/-! ### Subgroup and Coset Averages -/

section SubgroupAverages

variable {α : Type*} [AddCommGroup α] [Finite α]

/-- Expectation of a complex-valued function `φ` over a finite additive subgroup `H ≤ α`. -/
noncomputable def subgroupExpect (H : AddSubgroup α) (φ : α → ℂ) : ℂ :=
  𝔼 x ∈ (Set.toFinite (H : Set α)).toFinset, φ x

/-- Definitional formula for `subgroupExpect`. -/
theorem subgroupExpect_def (H : AddSubgroup α) (φ : α → ℂ) :
    subgroupExpect H φ = 𝔼 x ∈ (Set.toFinite (H : Set α)).toFinset, φ x := by rfl

/-- Evaluation formula for `subgroupExpect`. -/
@[simp, grind =] theorem subgroupExpect_apply (H : AddSubgroup α) (φ : α → ℂ) :
    subgroupExpect H φ = 𝔼 x ∈ (Set.toFinite (H : Set α)).toFinset, φ x := by rfl

/-- Sum of a complex-valued function `φ` over a finite additive subgroup `H ≤ α`. -/
noncomputable def subgroupSum (H : AddSubgroup α) (φ : α → ℂ) : ℂ :=
  ∑ x ∈ (Set.toFinite (H : Set α)).toFinset, φ x

/-- Definitional formula for `subgroupSum`. -/
theorem subgroupSum_def (H : AddSubgroup α) (φ : α → ℂ) :
    subgroupSum H φ = ∑ x ∈ (Set.toFinite (H : Set α)).toFinset, φ x := by rfl

/-- Evaluation formula for `subgroupSum`. -/
@[simp, grind =] theorem subgroupSum_apply (H : AddSubgroup α) (φ : α → ℂ) :
    subgroupSum H φ = ∑ x ∈ (Set.toFinite (H : Set α)).toFinset, φ x := by rfl

/-- Expectation of a complex-valued function `φ` over a coset `H + t` in `α`. -/
noncomputable def cosetExpect (H : AddSubgroup α) (t : α) (φ : α → ℂ) : ℂ :=
  𝔼 x ∈ (Set.toFinite ((fun y : α ↦ y + t) '' (H : Set α))).toFinset, φ x

/-- Definitional formula for `cosetExpect`. -/
theorem cosetExpect_def (H : AddSubgroup α) (t : α) (φ : α → ℂ) :
    cosetExpect H t φ =
      𝔼 x ∈ (Set.toFinite ((fun y : α ↦ y + t) '' (H : Set α))).toFinset, φ x := by rfl

/-- Evaluation formula for `cosetExpect`. -/
@[simp, grind =] theorem cosetExpect_apply (H : AddSubgroup α) (t : α) (φ : α → ℂ) :
    cosetExpect H t φ =
      𝔼 x ∈ (Set.toFinite ((fun y : α ↦ y + t) '' (H : Set α))).toFinset, φ x := by rfl

/-- When `[Fintype H]` is available, `subgroupExpect H φ` agrees with `𝔼 x : H, φ x.1`. -/
theorem subgroupExpect_eq_fintype_expect (H : AddSubgroup α) [Fintype H]
    (φ : α → ℂ) :
    subgroupExpect H φ = 𝔼 x : H, φ x.1 := by
  rw [subgroupExpect_apply]
  refine Finset.expect_bij (fun x hx ↦ ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2, rfl⟩)

/-- When `[Fintype H]` is available, `subgroupSum H φ` agrees with `∑ x : H, φ x.1`. -/
theorem subgroupSum_eq_fintype_sum (H : AddSubgroup α) [Fintype H]
    (φ : α → ℂ) :
    subgroupSum H φ = ∑ x : H, φ x.1 := by
  rw [subgroupSum_apply]
  refine Finset.sum_bij (fun x hx ↦ ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun x _ ↦ ⟨x.1, (Set.Finite.mem_toFinset _).mpr x.2, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Shifting a coset expectation `cosetExpect H t φ` back to `subgroupExpect H`. -/
theorem cosetExpect_eq_subgroupExpect (H : AddSubgroup α) (t : α) (φ : α → ℂ) :
    cosetExpect H t φ = subgroupExpect H (fun y ↦ φ (y + t)) := by
  classical
  rw [cosetExpect_apply, subgroupExpect_apply]
  refine Finset.expect_bij' (fun x _ ↦ x - t) (fun y _ ↦ y + t) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    exact ⟨y, hy, rfl⟩
  · intro x _; simp
  · intro y _; simp
  · intro x _; simp

/-- Relation between `subgroupExpect H φ` and `subgroupSum H φ`. -/
theorem subgroupExpect_eq_inv_card_mul_subgroupSum (H : AddSubgroup α) (φ : α → ℂ) :
    subgroupExpect H φ = (Nat.card H : ℂ)⁻¹ * subgroupSum H φ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [subgroupExpect_eq_fintype_expect, subgroupSum_eq_fintype_sum,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Nat.card_eq_fintype_card]

/-- Congruence for `subgroupSum` on elements of `H`. -/
theorem subgroupSum_congr (H : AddSubgroup α) {φ ψ : α → ℂ} (h : ∀ x ∈ H, φ x = ψ x) :
    subgroupSum H φ = subgroupSum H ψ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [subgroupSum_eq_fintype_sum, subgroupSum_eq_fintype_sum]
  exact Finset.sum_congr rfl fun x _ ↦ h x.1 x.2

/-- Congruence for `subgroupExpect` on elements of `H`. -/
theorem subgroupExpect_congr (H : AddSubgroup α) {φ ψ : α → ℂ} (h : ∀ x ∈ H, φ x = ψ x) :
    subgroupExpect H φ = subgroupExpect H ψ := by
  rw [subgroupExpect_eq_inv_card_mul_subgroupSum, subgroupExpect_eq_inv_card_mul_subgroupSum,
    subgroupSum_congr H h]

/-- Changing variables along an additive group equivalence in `subgroupExpect`. -/
theorem subgroupExpect_map_addEquiv {β : Type*} [AddCommGroup β] [Finite β]
    (e : α ≃+ β) (H : AddSubgroup α) (φ : β → ℂ) :
    subgroupExpect (H.map e.toAddMonoidHom) φ = subgroupExpect H (fun x ↦ φ (e x)) := by
  classical
  rw [subgroupExpect_apply, subgroupExpect_apply]
  refine Finset.expect_bij' (fun y _ ↦ e.symm y) (fun x _ ↦ e x) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩
    simpa using hx
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨x, hx, rfl⟩
  · intro y _; simp
  · intro x _; simp
  · intro y _; simp

/-- Changing variables along an additive group equivalence in `subgroupSum`. -/
theorem subgroupSum_map_addEquiv {β : Type*} [AddCommGroup β] [Finite β]
    (e : α ≃+ β) (H : AddSubgroup α) (φ : β → ℂ) :
    subgroupSum (H.map e.toAddMonoidHom) φ = subgroupSum H (fun x ↦ φ (e x)) := by
  classical
  rw [subgroupSum_apply, subgroupSum_apply]
  refine Finset.sum_bij' (fun y _ ↦ e.symm y) (fun x _ ↦ e x) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩
    simpa using hx
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨x, hx, rfl⟩
  · intro y _; simp
  · intro x _; simp
  · intro y _; simp

end SubgroupAverages

/-! ### Expectation-Normalized Fourier Transform and Standard Poisson Summation -/

section NormalizedFourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Expectation-normalized Fourier coefficient $\widehat{f}(\chi) = \mathbb{E}_{x \in G}
f(x)\,\overline{\chi(x)}$ of a function $f : G \to \mathbb{C}$ at $\chi \in \widehat{G}$. -/
noncomputable def fourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, f x * starRingEnd ℂ (χ x)

/-- Function-level definitional formula for `fourierCoeff`. -/
theorem fourierCoeff_def (f : G → ℂ) :
    fourierCoeff f = fun χ : AddChar G ℂ ↦ 𝔼 x : G, f x * starRingEnd ℂ (χ x) := by rfl

/-- Pointwise evaluation formula for `fourierCoeff`. -/
@[simp, grind =] theorem fourierCoeff_apply (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = 𝔼 x : G, f x * starRingEnd ℂ (χ x) := by rfl

/-- Relation between `fourierCoeff` and `AddChar.dft`:
$\widehat{f}(\chi) = |G|^{-1} (\mathcal{F}_G f)(\chi)$. -/
theorem fourierCoeff_eq_inv_card_mul_dft (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (Fintype.card G : ℂ)⁻¹ * AddChar.dft f χ := by
  rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, AddChar.dft_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

/-- Fourier transform of the zero function is zero. -/
@[simp] theorem fourierCoeff_zero : fourierCoeff (0 : G → ℂ) = 0 := by
  ext χ; simp [fourierCoeff_apply]

/-- Additivity of `fourierCoeff`. -/
theorem fourierCoeff_add (f g : G → ℂ) :
    fourierCoeff (f + g) = fourierCoeff f + fourierCoeff g := by
  ext χ
  rw [Pi.add_apply, fourierCoeff_eq_inv_card_mul_dft, fourierCoeff_eq_inv_card_mul_dft,
    fourierCoeff_eq_inv_card_mul_dft, AddChar.dft_add, Pi.add_apply, mul_add]

/-- Scalar homogeneity of `fourierCoeff`. -/
theorem fourierCoeff_smul (c : ℂ) (f : G → ℂ) :
    fourierCoeff (c • f) = c • fourierCoeff f := by
  ext χ
  simp only [fourierCoeff_eq_inv_card_mul_dft, AddChar.dft_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation equivariance of `fourierCoeff`. -/
@[simp] theorem fourierCoeff_neg (f : G → ℂ) :
    fourierCoeff (-f) = -fourierCoeff f := by
  ext χ
  rw [Pi.neg_apply, fourierCoeff_eq_inv_card_mul_dft, fourierCoeff_eq_inv_card_mul_dft,
    AddChar.dft_neg, Pi.neg_apply, mul_neg]

/-- Subtractivity of `fourierCoeff`. -/
theorem fourierCoeff_sub (f g : G → ℂ) :
    fourierCoeff (f - g) = fourierCoeff f - fourierCoeff g := by
  ext χ
  rw [Pi.sub_apply, fourierCoeff_eq_inv_card_mul_dft, fourierCoeff_eq_inv_card_mul_dft,
    fourierCoeff_eq_inv_card_mul_dft, AddChar.dft_sub, Pi.sub_apply, mul_sub]

/-- Evaluation of `fourierCoeff f` at the trivial character `0` is $\mathbb{E}_{x \in G} f(x)$. -/
theorem fourierCoeff_zero_char (f : G → ℂ) :
    fourierCoeff f 0 = 𝔼 x : G, f x := by
  simp [fourierCoeff_apply]

/-- Fourier inversion for `fourierCoeff`: $\sum_{\chi \in \widehat{G}} \widehat{f}(\chi)\,\chi(x)
= f(x)$. -/
theorem sum_fourierCoeff_mul_char (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ * χ x = f x := by
  have h := AddChar.dftInv_dft_apply f x
  rw [AddChar.dftInv_apply, smul_eq_mul, Finset.mul_sum] at h
  calc ∑ χ : AddChar G ℂ, fourierCoeff f χ * χ x
      = ∑ χ : AddChar G ℂ, (Fintype.card G : ℂ)⁻¹ * (χ x * AddChar.dft f χ) := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [fourierCoeff_eq_inv_card_mul_dft]
        ring
    _ = f x := by simpa [smul_eq_mul] using h

/-- Evaluating Fourier inversion at `0 : G`: $\sum_{\chi \in \widehat{G}} \widehat{f}(\chi) =
f(0)$. -/
theorem sum_fourierCoeff_eq_apply_zero (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ = f 0 := by
  simpa using sum_fourierCoeff_mul_char f 0

/-- Translation property of `fourierCoeff`: for $(T^t f)(x) = f(x + t)$,
$\widehat{T^t f}(\chi) = \widehat{f}(\chi)\,\chi(t)$. -/
theorem fourierCoeff_translate (f : G → ℂ) (t : G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x ↦ f (x + t)) χ = fourierCoeff f χ * χ t := by
  have hfn : (fun x : G ↦ f (x + t)) = (fun x : G ↦ f (x - (-t))) := by
    ext x; rw [sub_neg_eq_add]
  rw [fourierCoeff_eq_inv_card_mul_dft, hfn, AddChar.dft_translate, neg_neg, smul_eq_mul,
    fourierCoeff_eq_inv_card_mul_dft]
  ring

/-- Conjugation property of `fourierCoeff`:
$\widehat{\overline{f}}(\chi) = \overline{\widehat{f}(-\chi)}$. -/
theorem fourierCoeff_conj (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x ↦ starRingEnd ℂ (f x)) χ = starRingEnd ℂ (fourierCoeff f (-χ)) := by
  rw [fourierCoeff_apply, fourierCoeff_apply, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, AddChar.neg_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

variable (G) in
/-- The expectation-normalized Fourier transform as a $\mathbb{C}$-linear map. -/
noncomputable def fourierTransformLM : (G → ℂ) →ₗ[ℂ] (AddChar G ℂ → ℂ) where
  toFun := fourierCoeff
  map_add' := fourierCoeff_add
  map_smul' := fourierCoeff_smul

/-- Definitional constructor formula for `fourierTransformLM`. -/
theorem fourierTransformLM_def :
    fourierTransformLM G = ⟨⟨fourierCoeff, fourierCoeff_add⟩, fourierCoeff_smul⟩ := by rfl

/-- Evaluation of `fourierTransformLM` agrees with `fourierCoeff`. -/
@[simp, grind =] theorem fourierTransformLM_apply (f : G → ℂ) :
    fourierTransformLM G f = fourierCoeff f := by rfl

variable (G) in
/-- The expectation-normalized Fourier transform as a $\mathbb{C}$-linear isomorphism
$(G \to \mathbb{C}) \simeq_{\mathbb{C}} (\widehat{G} \to \mathbb{C})$ with explicit inverse
$\varphi \mapsto (x \mapsto \sum_{\chi} \varphi(\chi)\,\chi(x))$. -/
noncomputable def fourierTransformLinearEquiv : (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ) where
  toLinearMap := fourierTransformLM G
  invFun φ x := ∑ χ : AddChar G ℂ, φ χ * χ x
  left_inv f := funext (sum_fourierCoeff_mul_char f)
  right_inv φ := by
    ext ψ
    have h := congrFun (AddChar.dft_dftInv ((Fintype.card G : ℂ) • φ)) ψ
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [AddChar.dft_apply, AddChar.dftInv_apply, smul_eq_mul] at h
    have hin :
        (fun x : G ↦ (Fintype.card G : ℂ)⁻¹ *
          ∑ χ : AddChar G ℂ, χ x * ((Fintype.card G : ℂ) * φ χ)) =
        (fun x : G ↦ ∑ χ : AddChar G ℂ, φ χ * χ x) := by
      ext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      calc (Fintype.card G : ℂ)⁻¹ * (χ x * ((Fintype.card G : ℂ) * φ χ))
          = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) * (φ χ * χ x) := by ring
        _ = φ χ * χ x := by rw [inv_mul_cancel₀ hcard, one_mul]
    have h' :
        ∑ x : G, ψ (-x) * ∑ χ : AddChar G ℂ, φ χ * χ x = (Fintype.card G : ℂ) * φ ψ := by
      have h'0 := h
      simp only [smul_eq_mul, Pi.smul_apply] at h'0
      have hin' : ∀ x : G,
          (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, χ x * ((Fintype.card G : ℂ) * φ χ) =
            ∑ χ : AddChar G ℂ, φ χ * χ x := fun x ↦ congrFun hin x
      simpa only [hin'] using h'0
    change fourierCoeff (fun x : G ↦ ∑ χ : AddChar G ℂ, φ χ * χ x) ψ = φ ψ
    rw [fourierCoeff_eq_inv_card_mul_dft, AddChar.dft_apply]
    simp only [smul_eq_mul]
    rw [h', ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Forward evaluation of `fourierTransformLinearEquiv` agrees with `fourierCoeff`. -/
@[simp, grind =] theorem fourierTransformLinearEquiv_apply (f : G → ℂ) :
    fourierTransformLinearEquiv G f = fourierCoeff f := by rfl

/-- Inverse evaluation of `fourierTransformLinearEquiv`. -/
@[simp, grind =] theorem fourierTransformLinearEquiv_symm_apply (φ : AddChar G ℂ → ℂ) (x : G) :
    (fourierTransformLinearEquiv G).symm φ x = ∑ χ : AddChar G ℂ, φ χ * χ x := by rfl

/-- Classical Parseval identity in expectation-normalized form:
$\mathbb{E}_{x \in G} f(x)\,\overline{g(x)} =
\sum_{\chi \in \widehat{G}} \widehat{f}(\chi)\,\overline{\widehat{g}(\chi)}$. -/
theorem expect_mul_conj_eq_sum_fourierCoeff (f g : G → ℂ) :
    𝔼 x : G, f x * starRingEnd ℂ (g x) =
      ∑ χ : AddChar G ℂ, fourierCoeff f χ * starRingEnd ℂ (fourierCoeff g χ) := by
  have h := AddChar.sum_inner_dft_eq g f
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv :
      (Fintype.card G : ℂ)⁻¹ *
        ((Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, inner ℂ (AddChar.dft g χ) (AddChar.dft f χ)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, inner ℂ (g x) (f x) := by
    rw [h, ← mul_assoc]
    calc ((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
          ((Fintype.card G : ℂ) * ∑ x : G, inner ℂ (g x) (f x))
        = (Fintype.card G : ℂ)⁻¹ *
            (((Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)) * ∑ x : G, inner ℂ (g x) (f x)) := by
          ring
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, inner ℂ (g x) (f x) := by
          rw [inv_mul_cancel₀ hcard, one_mul]
  have hlhs :
      (Fintype.card G : ℂ)⁻¹ * ∑ x : G, inner ℂ (g x) (f x) =
        𝔼 x : G, f x * starRingEnd ℂ (g x) := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    congr 1
  have hrhs :
      (Fintype.card G : ℂ)⁻¹ *
        ((Fintype.card G : ℂ)⁻¹ *
          ∑ χ : AddChar G ℂ, inner ℂ (AddChar.dft g χ) (AddChar.dft f χ)) =
      ∑ χ : AddChar G ℂ, fourierCoeff f χ * starRingEnd ℂ (fourierCoeff g χ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [fourierCoeff_eq_inv_card_mul_dft, fourierCoeff_eq_inv_card_mul_dft, map_mul,
      map_inv₀, map_natCast, RCLike.inner_apply]
    ring
  exact hlhs.symm.trans (hdiv.symm.trans hrhs)

/-- Standard subgroup Poisson summation formula:
$\mathbb{E}_{x \in H} F(x) = \sum_{\psi \in H^\perp} \widehat{F}(\psi)$. -/
theorem expect_subgroup_eq_sum_orthogonalAnnihilator (H : AddSubgroup G) (F : G → ℂ) :
    subgroupExpect H F = subgroupSum H.orthogonalAnnihilator (fourierCoeff F) := by
  classical
  let indH : G → ℂ := (H : Set G).indicator 1
  have hpar := expect_mul_conj_eq_sum_fourierCoeff F indH
  have hlhs : 𝔼 x : G, F x * starRingEnd ℂ (indH x) =
      (Fintype.card G : ℂ)⁻¹ * (Nat.card H : ℂ) * subgroupExpect H F := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      subgroupExpect_eq_inv_card_mul_subgroupSum, subgroupSum_eq_fintype_sum]
    have hcard : (Nat.card H : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
    have hsplit : ∑ x : G, F x * starRingEnd ℂ (indH x) = ∑ x : H, F x.1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (by simp), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ H
      · have hmem : x ∈ (H : Set G) := hx
        simp [indH, hx, hmem]
      · have hmem : x ∉ (H : Set G) := hx
        simp [indH, hx, hmem]
    rw [hsplit, mul_assoc, ← mul_assoc (Nat.card H : ℂ), mul_inv_cancel₀ hcard, one_mul]
  have hrhs :
      ∑ χ : AddChar G ℂ, fourierCoeff F χ * starRingEnd ℂ (fourierCoeff indH χ) =
        (Fintype.card G : ℂ)⁻¹ * (Nat.card H : ℂ) *
          subgroupSum H.orthogonalAnnihilator (fourierCoeff F) := by
    have hfc (χ : AddChar G ℂ) :
        fourierCoeff indH χ = (Fintype.card G : ℂ)⁻¹ * (Nat.card H : ℂ) *
          (H.orthogonalAnnihilator : Set (AddChar G ℂ)).indicator 1 χ := by
      rw [fourierCoeff_eq_inv_card_mul_dft, AddChar.dft_indicator_subgroup_apply H χ, mul_assoc]
    simp_rw [hfc, map_mul, map_inv₀, map_natCast]
    rw [subgroupSum_eq_fintype_sum, ← Finset.sum_subtype
      (Finset.univ.filter (· ∈ H.orthogonalAnnihilator)) (by simp)]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    by_cases hχ : χ ∈ H.orthogonalAnnihilator
    · have hmem : χ ∈ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
      simp [hχ, hmem]; ring
    · have hmem : χ ∉ (H.orthogonalAnnihilator : Set (AddChar G ℂ)) := hχ
      simp [hχ, hmem]
  rw [hlhs, hrhs] at hpar
  have hG : (Fintype.card G : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hH : (Nat.card H : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero
  exact mul_left_cancel₀ (mul_ne_zero hG hH) hpar

end NormalizedFourier

end Papers.arxiv_2508_08968
