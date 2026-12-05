/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10895.CourantFischer
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.RepresentationTheory.Character.GroupFourier

/-!
# Spectrum of Abelian Circulant Matrices and Translation-Invariant Metrics (`arXiv:2503.10895`)

Formalizes Lemma 2.4 (`\label{Cayley spectrum}`, `latex.tex:209-213`) and Equation (3)
(`\label{Cayley eigs}`, `latex.tex:433-435`) of John Byrne, Jacob Johnston, Carl Schildkraut, and
Michael Tait, *Expansion in Distance Matrices* (`arXiv:2503.10895`), under standard Lean axioms.

## Main declarations

- `cayley_spectrum_literal_sign_counterexample`: counterexample showing that for non-even
  `f : ZMod 3 → ℂ`, the character vector `(χ(v))_v` does not have eigenvalue `∑ v, f v * χ v`
  (the true eigenvalue is `∑ v, f v * χ (-v)`).
- `abelianCirculantMatrix_mulVec_addChar`, `abelianCirculantMatrix_mulVec_addChar_neg`,
  `abelianCirculantMatrix_mulVec_addChar_of_even`: repaired sharp eigenvector identities.
- `abelianCirculantMatrix_eigenbasis`, `addChar_orthogonality`: full orthogonal eigenbasis of `M_f`
  in `Γ → ℂ` via `AddChar.complexBasis Γ`.
- `hasEigenvalue_abelianCirculantMatrix_iff`, `exists_addChar_of_real_eigenvalue_abelianCirculant`:
  complete spectral characterization of abelian circulant matrices.
- `metricTransmission_eq_zero_of_translation_invariant`,
  `metricNormDistLap_eigenvalueSet_translation_invariant`,
  `metricNormDistLap_eigenvalue_translation_invariant`: Eq. (3) for translation-invariant metrics
  on finite abelian groups.
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace

namespace Papers.arxiv_2503_10895

section AbelianCirculant

/-- Counterexample showing that for a non-even function `f : ZMod 3 → ℂ`, the character vector
`(χ(v))_v` is not an eigenvector of `abelianCirculantMatrix f` with eigenvalue `∑ v, f v * χ v`
(the true eigenvalue is `∑ v, f v * χ (-v)`). -/
theorem cayley_spectrum_literal_sign_counterexample :
    let f : ZMod 3 → ℂ := fun x ↦ if x = 1 then 1 else 0
    let χ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
    abelianCirculantMatrix f *ᵥ (fun v ↦ χ v) ≠
      (∑ v : ZMod 3, f v * χ v) • (fun v ↦ χ v) := by
  intro f χ heq
  have h0 := congrFun heq (0 : ZMod 3)
  simp only [Matrix.mulVec, dotProduct, abelianCirculantMatrix_apply, Pi.smul_apply,
    smul_eq_mul, f] at h0
  have hlhs : ∑ v : ZMod 3, (if (0 : ZMod 3) - v = 1 then (1 : ℂ) else 0) * χ v = χ 2 := by
    rw [Finset.sum_eq_single (2 : ZMod 3)]
    · have h02 : (0 : ZMod 3) - 2 = 1 := by decide
      simp [h02]
    · intro v _ hv
      have hne : (0 : ZMod 3) - v ≠ 1 := by revert v hv; decide
      simp only [hne, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (∑ v : ZMod 3, (if v = 1 then (1 : ℂ) else 0) * χ v) * χ 0 = χ 1 := by
    have hsum : ∑ v : ZMod 3, (if v = 1 then (1 : ℂ) else 0) * χ v = χ 1 := by
      simp [Finset.sum_ite_eq']
    rw [hsum, AddChar.map_zero_eq_one, mul_one]
  rw [hlhs, hrhs] at h0
  have hne : (2 : ZMod 3) ≠ (1 : ZMod 3) := by decide
  exact hne (ZMod.injective_stdAddChar h0)

/-- Action of an abelian circulant matrix on an additive character vector `(χ(v))_v`:
`M_f *ᵥ χ = (∑ v, f v * χ (-v)) • χ`. -/
theorem abelianCirculantMatrix_mulVec_addChar {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (f : Γ → ℂ) (χ : AddChar Γ ℂ) :
    abelianCirculantMatrix f *ᵥ (fun v ↦ χ v) =
      (∑ v : Γ, f v * χ (-v)) • (fun v ↦ χ v) := by
  funext u
  simp only [Matrix.mulVec, dotProduct, abelianCirculantMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft u) _ _ fun v ↦ ?_
  simp only [Equiv.subLeft_apply]
  rw [mul_assoc, ← AddChar.map_add_eq_mul, show -(u - v) + u = v by abel]

/-- Action of an abelian circulant matrix on the negated character vector `(χ(-v))_v`:
`M_f *ᵥ (χ ∘ neg) = (∑ v, f v * χ v) • (χ ∘ neg)`. -/
theorem abelianCirculantMatrix_mulVec_addChar_neg {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (f : Γ → ℂ) (χ : AddChar Γ ℂ) :
    abelianCirculantMatrix f *ᵥ (fun v ↦ χ (-v)) =
      (∑ v : Γ, f v * χ v) • (fun v ↦ χ (-v)) := by
  funext u
  simp only [Matrix.mulVec, dotProduct, abelianCirculantMatrix_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft u) _ _ fun v ↦ ?_
  simp only [Equiv.subLeft_apply]
  rw [mul_assoc, ← AddChar.map_add_eq_mul, show (u - v) + -u = -v by abel]

/-- For an even function `f` on a finite abelian group (`∀ v, f (-v) = f v`), the character vector
`(χ(v))_v` is an eigenvector of `abelianCirculantMatrix f` with eigenvalue `∑ v, f v * χ v`. -/
theorem abelianCirculantMatrix_mulVec_addChar_of_even {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    {f : Γ → ℂ} (heven : ∀ v : Γ, f (-v) = f v) (χ : AddChar Γ ℂ) :
    abelianCirculantMatrix f *ᵥ (fun v ↦ χ v) =
      (∑ v : Γ, f v * χ v) • (fun v ↦ χ v) := by
  rw [abelianCirculantMatrix_mulVec_addChar]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg Γ) _ _ fun v ↦ ?_
  simp [heven v]

/-- Full eigenbasis characterization for an abelian circulant matrix (repaired Lemma 2.4,
`latex.tex:209-213`): the additive characters form a `ℂ`-basis
`AddChar.complexBasis Γ` of `Γ → ℂ` consisting of eigenvectors of `abelianCirculantMatrix f`,
where `χ` has eigenvalue `∑ v, f v * χ (-v)` (equal to `∑ v, f v * χ v` whenever `f` is even). -/
theorem abelianCirculantMatrix_eigenbasis {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] (f : Γ → ℂ) :
    ∃ b : Module.Basis (AddChar Γ ℂ) ℂ (Γ → ℂ),
      (∀ χ : AddChar Γ ℂ, b χ = fun v ↦ χ v) ∧
      (∀ χ : AddChar Γ ℂ,
        abelianCirculantMatrix f *ᵥ b χ = (∑ v : Γ, f v * χ (-v)) • b χ) ∧
      ((∀ v : Γ, f (-v) = f v) → ∀ χ : AddChar Γ ℂ,
        abelianCirculantMatrix f *ᵥ b χ = (∑ v : Γ, f v * χ v) • b χ) := by
  refine ⟨AddChar.complexBasis Γ, fun χ ↦ AddChar.complexBasis_apply χ, fun χ ↦ ?_,
    fun heven χ ↦ ?_⟩
  · rw [AddChar.complexBasis_apply]
    exact abelianCirculantMatrix_mulVec_addChar f χ
  · rw [AddChar.complexBasis_apply]
    exact abelianCirculantMatrix_mulVec_addChar_of_even heven χ

/-- Orthogonality of the additive character eigenbasis in `ℂ^Γ`:
`∑ v, star (χ₁ v) * χ₂ v = if χ₁ = χ₂ then (Fintype.card Γ : ℂ) else 0` (`latex.tex:213`). -/
theorem addChar_orthogonality {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq (AddChar Γ ℂ)]
    (χ₁ χ₂ : AddChar Γ ℂ) :
    ∑ v : Γ, star (χ₁ v) * χ₂ v = if χ₁ = χ₂ then (Fintype.card Γ : ℂ) else 0 := by
  classical
  have hstar : ∀ v : Γ, star (χ₁ v) = χ₁ (-v) := fun v ↦ by
    have hcard : Fintype.card (Multiplicative Γ) = Fintype.card Γ :=
      Fintype.card_congr Multiplicative.toAdd
    have hpow : (χ₁ v) ^ Fintype.card Γ = 1 := by
      have hp : (Multiplicative.ofAdd v) ^ Fintype.card (Multiplicative Γ) = 1 := pow_card_eq_one
      have hmap := congrArg χ₁.toMonoidHom hp
      rw [map_pow, map_one, AddChar.toMonoidHom_apply, toAdd_ofAdd, hcard] at hmap
      exact hmap
    have hnorm : ‖χ₁ v‖ = 1 := by
      have hp := congrArg norm hpow
      rw [norm_pow, norm_one] at hp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hp
    have hne : χ₁ v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hmul : χ₁ v * χ₁ (-v) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hconj : χ₁ v * star (χ₁ v) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', hnorm]; simp
    exact mul_left_cancel₀ hne (hconj.trans hmul.symm)
  let ψ : AddChar Γ ℂ :=
    { toFun := fun v ↦ χ₁ (-v) * χ₂ v
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        rw [neg_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring }
  have hsum : ∑ v : Γ, star (χ₁ v) * χ₂ v = ∑ v : Γ, ψ v :=
    Finset.sum_congr rfl fun v _ ↦ by simp [ψ, hstar v]
  have hiff : ψ = 0 ↔ χ₁ = χ₂ := by
    rw [AddChar.eq_zero_iff]
    constructor
    · intro h
      ext v
      have hv : χ₁ (-v) * χ₂ v = 1 := h v
      have hmul : χ₁ v * χ₁ (-v) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      calc χ₁ v = χ₁ v * (χ₁ (-v) * χ₂ v) := by rw [hv, mul_one]
        _ = (χ₁ v * χ₁ (-v)) * χ₂ v := by ring
        _ = χ₂ v := by rw [hmul, one_mul]
    · rintro rfl v
      change χ₁ (-v) * χ₁ v = 1
      rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  rw [hsum, AddChar.sum_eq_ite ψ]
  by_cases h : χ₁ = χ₂
  · simp [h, hiff.mpr h]
  · have hne : ψ ≠ 0 := fun h0 ↦ h (hiff.mp h0)
    simp [h, hne]

/-- Complete spectral characterization of an abelian circulant matrix: `μ : ℂ` is an eigenvalue
of `(abelianCirculantMatrix f).toLin'` if and only if `μ = ∑ v, f v * χ v` for some additive
character `χ : AddChar Γ ℂ`. -/
theorem hasEigenvalue_abelianCirculantMatrix_iff {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    [DecidableEq Γ] (f : Γ → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (abelianCirculantMatrix f)) μ ↔
      ∃ χ : AddChar Γ ℂ, μ = ∑ v : Γ, f v * χ v := by
  constructor
  · intro hμ
    let ν : Multiplicative Γ → ℂ := fun s ↦ f (-(Multiplicative.toAdd s))
    have hwalk : Module.End.HasEigenvalue (Matrix.toLin' (TauCeti.rightWalkMatrix ν)) μ := by
      obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
      let w : Multiplicative Γ → ℂ := fun s ↦ u (Multiplicative.toAdd s)
      have hw_ne : w ≠ 0 := fun h0 ↦ hu.2 <| funext fun v ↦ by
        simpa [w] using congrFun h0 (Multiplicative.ofAdd v)
      have hweig : Matrix.toLin' (TauCeti.rightWalkMatrix ν) w = μ • w := by
        funext s
        rw [Matrix.toLin'_apply, TauCeti.rightWalkMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
        have hu_s := congrFun hu.apply_eq_smul (Multiplicative.toAdd s)
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, abelianCirculantMatrix_apply,
          Pi.smul_apply, smul_eq_mul] at hu_s
        rw [← hu_s]
        refine Fintype.sum_equiv
          (Equiv.trans Multiplicative.toAdd (Equiv.addRight (Multiplicative.toAdd s)))
          _ _ fun r ↦ ?_
        simp only [Equiv.trans_apply, Equiv.coe_addRight, ν, w, toAdd_mul]
        congr 1
        congr 1
        abel
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hweig, hw_ne⟩
    obtain ⟨ψ, hψ⟩ := (TauCeti.hasEigenvalue_rightWalkMatrix_iff_abelian ν μ).mp hwalk
    let χ : AddChar Γ ℂ := AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp ψ)
    refine ⟨-χ, ?_⟩
    rw [hψ]
    refine Fintype.sum_equiv (Equiv.trans Multiplicative.toAdd (Equiv.neg Γ)) _ _ fun s ↦ ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, ν]
    congr 1
    have hneg_val : (-χ) (-(Multiplicative.toAdd s)) = (ψ s : ℂ) := by
      rw [AddChar.neg_apply, neg_neg]
      simp only [χ, AddChar.toMonoidHomEquiv_symm_apply, MonoidHom.comp_apply,
        Units.coeHom_apply, ofAdd_toAdd]
    exact hneg_val.symm
  · rintro ⟨χ, rfl⟩
    let w : Γ → ℂ := fun v ↦ χ (-v)
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h := congrFun h0 0
      simp [w] at h
    have heig : Matrix.toLin' (abelianCirculantMatrix f) w = (∑ v : Γ, f v * χ v) • w := by
      rw [Matrix.toLin'_apply]
      exact abelianCirculantMatrix_mulVec_addChar_neg f χ
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr heig, hw_ne⟩

/-- Every real eigenvalue of a real abelian circulant matrix `Matrix.of fun u v ↦ f (u - v)` is
given by `∑ v, (f v : ℂ) * χ v` for some additive character `χ : AddChar Γ ℂ`. -/
theorem exists_addChar_of_real_eigenvalue_abelianCirculant {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
    (f : Γ → ℝ) {μ : ℝ} {x : Γ → ℝ} (hx : x ≠ 0)
    (heig : (Matrix.of fun u v : Γ ↦ f (u - v)) *ᵥ x = μ • x) :
    ∃ χ : AddChar Γ ℂ, (μ : ℂ) = ∑ v : Γ, (f v : ℂ) * χ v := by
  classical
  have hhas : Module.End.HasEigenvalue
      (Matrix.toLin' (abelianCirculantMatrix fun v ↦ (f v : ℂ))) (μ : ℂ) := by
    let xC : Γ → ℂ := fun v ↦ (x v : ℂ)
    have hxC_ne : xC ≠ 0 := fun h0 ↦ hx <| funext fun v ↦ by
      have hv := congrFun h0 v
      simpa [xC] using hv
    have hxC_eig : Matrix.toLin' (abelianCirculantMatrix fun v ↦ (f v : ℂ)) xC =
        (μ : ℂ) • xC := by
      funext u
      have hu := congrFun heig u
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, abelianCirculantMatrix_apply,
        Pi.smul_apply, smul_eq_mul, xC]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hu
      exact_mod_cast hu
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hxC_eig, hxC_ne⟩
  exact (hasEigenvalue_abelianCirculantMatrix_iff (fun v ↦ (f v : ℂ)) (μ : ℂ)).mp hhas

private lemma hasEigenvalue_map_ofReal_iff_eigenvaluesInc {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ ↔
      ∃ i : Fin (Fintype.card α), (hA.eigenvaluesInc i : ℂ) = μ := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  constructor
  · intro hμ
    obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
    have hzeig : (A.map Complex.ofReal) *ᵥ z = μ • z := by
      simpa only [Matrix.toLin'_apply] using hz.apply_eq_smul
    have hsymm : A.IsSymm := by
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
    have hμ_im : μ.im = 0 := by
      have h1 : (star z) ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z) = μ * ((star z) ⬝ᵥ z) := by
        rw [hzeig, dotProduct_smul, smul_eq_mul]
      have h2 : (star ((A.map Complex.ofReal) *ᵥ z)) ⬝ᵥ z = (star μ) * ((star z) ⬝ᵥ z) := by
        rw [hzeig, star_smul, smul_dotProduct, smul_eq_mul]
      have h3 : (star ((A.map Complex.ofReal) *ᵥ z)) ⬝ᵥ z =
          (star z) ⬝ᵥ ((A.map Complex.ofReal) *ᵥ z) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        have hAuv : A v u = A u v := by simpa using congrFun (congrFun hsymm u) v
        rw [hAuv]; ring
      have hnz : (star z) ⬝ᵥ z ≠ 0 := by
        intro h0
        apply hz.2
        funext u
        have hre : ((star z) ⬝ᵥ z).re = 0 := by rw [h0, Complex.zero_re]
        have hsum_re : ((star z) ⬝ᵥ z).re = ∑ v : α, ‖z v‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hsum_re] at hre
        have hu0 : ‖z u‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hre u (Finset.mem_univ u)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu0)
      have hconj : star μ = μ := mul_right_cancel₀ hnz (h2.symm.trans (h3.trans h1))
      simpa [RCLike.star_def, Complex.conj_eq_iff_im] using hconj
    have hμ_eq : (μ.re : ℂ) = μ := Complex.ext rfl (by simp [hμ_im])
    have hex_real : ∃ x : α → ℝ, x ≠ 0 ∧ A *ᵥ x = μ.re • x := by
      by_cases hre : (fun u ↦ (z u).re) ≠ 0
      · refine ⟨fun u ↦ (z u).re, hre, funext fun u ↦ ?_⟩
        have hu := congrArg Complex.re (congrFun hzeig u)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, hμ_im] at hu
        exact hu
      · push Not at hre
        have him : (fun u ↦ (z u).im) ≠ 0 := fun him0 ↦ hz.2 <| funext fun u ↦
          Complex.ext (congrFun hre u) (congrFun him0 u)
        refine ⟨fun u ↦ (z u).im, him, funext fun u ↦ ?_⟩
        have hu := congrArg Complex.im (congrFun hzeig u)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
          Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          add_zero, hμ_im] at hu
        exact hu
    obtain ⟨x, hx_ne, hxeig⟩ := hex_real
    let xe : EuclideanSpace ℝ α := WithLp.toLp 2 x
    have hex_k : ∃ k : Fin (Fintype.card α), b.repr xe k ≠ 0 := by
      by_contra! hall
      apply hx_ne
      have h0 : b.repr xe = 0 := WithLp.ofLp_injective 2 (funext hall)
      have hxe0 : xe = 0 := b.repr.injective (by simpa using h0)
      exact congrArg WithLp.ofLp hxe0
    obtain ⟨k, hk_ne⟩ := hex_k
    have heq_real : hA.eigenvalues₀ k = μ.re := by
      have h1 : inner ℝ (A.toEuclideanLin (b k)) xe = hA.eigenvalues₀ k * inner ℝ (b k) xe := by
        have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace k
        change A.toEuclideanLin (b k) = hA.eigenvalues₀ k • b k at ha
        rw [ha, real_inner_smul_left]
      have h2 : inner ℝ (A.toEuclideanLin (b k)) xe = μ.re * inner ℝ (b k) xe := by
        rw [hT (b k) xe]
        have hAx : A.toEuclideanLin xe = μ.re • xe := WithLp.ofLp_injective 2 (by
          simpa [xe, Matrix.toLpLin_apply] using hxeig)
        rw [hAx, real_inner_smul_right]
      have hinner_ne : inner ℝ (b k) xe ≠ 0 := by
        simpa [OrthonormalBasis.repr_apply_apply] using hk_ne
      exact mul_right_cancel₀ hinner_ne (h1.symm.trans h2)
    refine ⟨k.rev, ?_⟩
    rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, heq_real, hμ_eq]
  · rintro ⟨i, rfl⟩
    let k : Fin (Fintype.card α) := i.rev
    let x : α → ℝ := (b k).ofLp
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have hb0 : b k = 0 := WithLp.ofLp_injective 2 (by simpa [x] using h0)
      have hnorm := b.orthonormal.1 k; rw [hb0, norm_zero] at hnorm; norm_num at hnorm
    have hxeig : A *ᵥ x = hA.eigenvaluesInc i • x := by
      have ha := hT.apply_eigenvectorBasis finrank_euclideanSpace k
      change A.toEuclideanLin (b k) = hA.eigenvalues₀ k • b k at ha
      rw [← Matrix.IsHermitian.eigenvaluesInc_def] at ha
      simpa only [x, Matrix.toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp ha
    let xC : α → ℂ := fun u ↦ (x u : ℂ)
    have hxC_ne : xC ≠ 0 := fun h0 ↦ hx_ne <| funext fun u ↦ by
      simpa [xC] using congrFun h0 u
    have hxC_eig : Matrix.toLin' (A.map Complex.ofReal) xC =
        (hA.eigenvaluesInc i : ℂ) • xC := by
      funext u
      have hu := congrFun hxeig u
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, xC]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu
      exact_mod_cast hu
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hxC_eig, hxC_ne⟩

/-- A translation-invariant metric on a finite abelian group has constant transmission
`t(u) = t(0)`. -/
theorem metricTransmission_eq_zero_of_translation_invariant
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [MetricSpace Γ]
    (hinv : ∀ u v w : Γ, dist (u + w) (v + w) = dist u v) (u : Γ) :
    metricTransmission Γ u = metricTransmission Γ 0 := by
  rw [metricTransmission_def, metricTransmission_def]
  refine Fintype.sum_equiv (Equiv.addRight (-u)) _ _ fun v ↦ ?_
  simp only [Equiv.coe_addRight]
  have h := hinv u v (-u)
  simpa only [add_neg_cancel] using h.symm

/-- Complete eigenvalue set characterization for the normalized distance Laplacian of a finite
abelian group with a translation-invariant metric (Eq. (3), `latex.tex:433-435`). -/
theorem metricNormDistLap_eigenvalueSet_translation_invariant
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [Nontrivial Γ] [MetricSpace Γ]
    (hinv : ∀ u v w : Γ, dist (u + w) (v + w) = dist u v) :
    {μ : ℂ | ∃ i : Fin (Fintype.card Γ), (metricNormDistLapEigenvalue Γ i : ℂ) = μ} =
      {μ : ℂ | ∃ χ : AddChar Γ ℂ,
        1 - (metricTransmission Γ 0 : ℂ)⁻¹ * ∑ v : Γ, (dist 0 v : ℂ) * χ v = μ} := by
  classical
  have ht₀_pos : 0 < metricTransmission Γ 0 := metricTransmission_pos 0
  let f : Γ → ℂ := fun v ↦
    (if v = 0 then (1 : ℂ) else 0) - (metricTransmission Γ 0 : ℂ)⁻¹ * (dist 0 v : ℂ)
  have hmat : (metricNormDistLapMatrix Γ).map Complex.ofReal = abelianCirculantMatrix f := by
    ext u v
    simp only [Matrix.map_apply, abelianCirculantMatrix_apply, f]
    rw [metricNormDistLapMatrix_apply u v,
      metricTransmission_eq_zero_of_translation_invariant hinv u,
      metricTransmission_eq_zero_of_translation_invariant hinv v]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, sub_self, dist_self, Complex.ofReal_zero, mul_zero, sub_zero,
        Complex.ofReal_one]
    · have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
      have hdist : dist 0 (u - v) = dist u v := by
        have h := hinv 0 (u - v) v
        simp only [zero_add, sub_add_cancel] at h
        rw [← h, dist_comm]
      rw [Real.sqrt_mul_self ht₀_pos.le]
      simp only [huv, hne, ↓reduceIte, zero_sub, hdist]
      push_cast
      ring
  have hsum_f : ∀ χ : AddChar Γ ℂ,
      ∑ v : Γ, f v * χ v = 1 - (metricTransmission Γ 0 : ℂ)⁻¹ * ∑ v : Γ, (dist 0 v : ℂ) * χ v :=
    fun χ ↦ by
      simp only [f, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      have h1 : ∑ v : Γ, (if v = 0 then (1 : ℂ) else 0) * χ v = 1 := by
        simp [Finset.sum_ite_eq']
      rw [h1]
  ext μ
  simp only [Set.mem_ofPred_eq]
  have h1 : (∃ i : Fin (Fintype.card Γ), (metricNormDistLapEigenvalue Γ i : ℂ) = μ) ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' ((metricNormDistLapMatrix Γ).map Complex.ofReal)) μ := by
    rw [hasEigenvalue_map_ofReal_iff_eigenvaluesInc (isHermitian_metricNormDistLapMatrix (X := Γ))]
    simp only [metricNormDistLapEigenvalue_def]
  rw [h1, hmat, hasEigenvalue_abelianCirculantMatrix_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨χ, (hsum_f χ).symm⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨χ, (hsum_f χ).symm⟩

/-- On a nontrivial finite abelian group equipped with a translation-invariant metric, the spectral
gap of the normalized distance Laplacian is attained by a nontrivial additive character `χ ≠ 0`. -/
theorem metricNormDistLap_eigenvalue_translation_invariant
    {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [Nontrivial Γ] [MetricSpace Γ]
    (hinv : ∀ u v w : Γ, dist (u + w) (v + w) = dist u v) :
    ∃ χ : AddChar Γ ℂ, χ ≠ 0 ∧
      (metricSpectralGap Γ : ℂ) =
        1 - (metricTransmission Γ 0 : ℂ)⁻¹ * ∑ v : Γ, (dist 0 v : ℂ) * χ v := by
  have hmem : (metricSpectralGap Γ : ℂ) ∈
      {μ : ℂ | ∃ i : Fin (Fintype.card Γ), (metricNormDistLapEigenvalue Γ i : ℂ) = μ} :=
    ⟨⟨1, Fintype.one_lt_card⟩, by rw [metricSpectralGap_def]⟩
  rw [metricNormDistLap_eigenvalueSet_translation_invariant hinv] at hmem
  obtain ⟨χ, hχ⟩ := hmem
  refine ⟨χ, ?_, hχ.symm⟩
  intro hχ0
  subst hχ0
  have hsum : ∑ v : Γ, (dist 0 v : ℂ) * (0 : AddChar Γ ℂ) v = (metricTransmission Γ 0 : ℂ) := by
    rw [metricTransmission_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp
  rw [hsum, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (metricTransmission_pos (0 : Γ)).ne'),
    sub_self] at hχ
  have hgap0 : metricSpectralGap Γ = 0 := Complex.ofReal_eq_zero.mp hχ.symm
  exact (metricSpectralGap_pos (X := Γ)).ne' hgap0

end AbelianCirculant

end Papers.arxiv_2503_10895
