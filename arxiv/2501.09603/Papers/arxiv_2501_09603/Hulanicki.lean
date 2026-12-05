module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer and Peter Balazs,
   "On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay",
   arXiv:2501.09603 (v1), https://arxiv.org/abs/2501.09603 (2025-01-16). Original paper copyright
   (c) 2025 Lukas Köhldorfer and Peter Balazs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StarAlgebra.SymmetricBanach

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Hulanicki's Lemma and Brandenburg's Trick for Symmetric Banach `⋆`-Algebras

This module formalizes inverse-closedness for unital `⋆`-algebra homomorphisms and
`⋆`-subalgebras, the exact bridge between `StarAlgebra.IsSymmetricStarAlgebra` and nonnegativity
of spectra of elements of the form `star b * b`, Hulanicki's spectral-radius criterion for
inverse-closedness in symmetric unital Banach `⋆`-algebras, and Brandenburg's submultiplicative
square-norm trick together with Gelfand's spectral-radius formula for equivalent norms.

All declarations live in `namespace Papers.arxiv_2501_09603`.

## Main declarations

* **Paper-definition bridge for symmetric `⋆`-algebras**:
  - `isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg`: a unital complex `⋆`-algebra `B`
    is symmetric if and only if every spectral value of `star b * b` is real and nonnegative.
  - `isSymmetricStarAlgebra_iff_spectrum_star_mul_self_subset_Ici`: equivalence with
    `spectrum ℂ (star b * b) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ)` for all `b : B`.
* **Inverse-closedness predicates and spectral invariance**:
  - `IsInverseClosedHom`, `isInverseClosedHom_def`, `isInverseClosedHom_iff`,
    `isInverseClosedHom_iff_isUnit_iff`, `IsInverseClosedHom.spectrum_eq`,
    `isInverseClosedHom_iff_spectrum_eq`, `IsInverseClosedHom.spectralRadius_eq`.
  - `IsInverseClosedSubalgebra`, `isInverseClosedSubalgebra_def`,
    `isInverseClosedSubalgebra_iff`, `isInverseClosedSubalgebra_iff_mem_inv`,
    `IsInverseClosedSubalgebra.spectrum_eq`, `isInverseClosedSubalgebra_iff_spectrum_eq`,
    `IsInverseClosedSubalgebra.spectralRadius_eq`.
* **Hulanicki's Lemma**:
  - `hulanicki_tfae`, `isInverseClosedHom_iff_spectralRadius_eq`,
    `isInverseClosedHom_iff_spectralRadius_le`: equivalence of `IsInverseClosedHom φ` for
    `φ : A →⋆ₐ[ℂ] B` with `spectralRadius ℂ a = spectralRadius ℂ (φ a)` and with
    `spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)` on self-adjoint elements `a : A` when `B` is
    symmetric.
  - `isSymmetricStarAlgebra_of_isInverseClosedHom`,
    `spectrum_star_mul_self_subset_Ici_of_isInverseClosedHom`,
    `isSymmetricStarAlgebra_of_spectralRadius_le`,
    `spectrum_star_mul_self_subset_Ici_of_spectralRadius_le`: permanence of symmetry under
    inverse-closedness or self-adjoint spectral-radius domination.
  - `subalgebra_hulanicki_tfae`, `isInverseClosedSubalgebra_iff_spectralRadius_eq`,
    `isInverseClosedSubalgebra_iff_spectralRadius_le`,
    `isSymmetricStarAlgebra_of_isInverseClosedSubalgebra`,
    `isSymmetricStarAlgebra_of_subalgebra_spectralRadius_le`: verbatim `⋆`-subalgebra
    specializations for unital `⋆`-subalgebras `S : StarSubalgebra ℂ B`.
* **Equivalent-norm Gelfand formula and Brandenburg's trick**:
  - `tendsto_equiv_norm_pow_one_div_nhds_spectralRadius`,
    `tendsto_ofReal_equiv_norm_pow_one_div_nhds_spectralRadius`: Gelfand's `n`-th root limit for
    any function `ν : A → ℝ` equivalent to the Banach algebra norm.
  - `spectralRadius_le_of_equiv_norm_sq_le`, `spectralRadius_eq_of_equiv_norm_sq_le`:
    Brandenburg's trick deducing `spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)` (and equality) for
    all `a : A` from an interpolation bound `ν (x ^ 2) ≤ C * (ν x) ^ (2 - γ) * ‖φ x‖ ^ γ` with
    `0 < γ < 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`):
- Section 2.2 (`lines 245–253`): definition of symmetry via
  $\sigma_{\mathcal{B}}(B^* B) \subseteq [0, \infty)$
  (`isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg`,
  `isSymmetricStarAlgebra_iff_spectrum_star_mul_self_subset_Ici`), Hulanicki's Lemma
  (`hulanicki_tfae`, `isInverseClosedHom_iff_spectralRadius_eq`,
  `isInverseClosedHom_iff_spectralRadius_le`, `subalgebra_hulanicki_tfae`,
  `isInverseClosedSubalgebra_iff_spectralRadius_eq`,
  `isInverseClosedSubalgebra_iff_spectralRadius_le`), and symmetry transfer
  (`isSymmetricStarAlgebra_of_isInverseClosedHom`, `isSymmetricStarAlgebra_of_spectralRadius_le`,
  `isSymmetricStarAlgebra_of_isInverseClosedSubalgebra`,
  `isSymmetricStarAlgebra_of_subalgebra_spectralRadius_le`).
- Section 2.2 (`lines 394–406`, `\label{Jaffardinverseclosed}` proof): equivalent-norm Gelfand
  formula (`tendsto_equiv_norm_pow_one_div_nhds_spectralRadius`,
  `tendsto_ofReal_equiv_norm_pow_one_div_nhds_spectralRadius`) and Brandenburg's trick
  (`spectralRadius_le_of_equiv_norm_sq_le`, `spectralRadius_eq_of_equiv_norm_sq_le`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_09603

public section

open Filter StarAlgebra
open scoped ENNReal NNReal Topology

/-! ### Exact paper-definition bridge for symmetric unital `⋆`-algebras -/

section SymmetricBridge

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- A unital complex `⋆`-algebra `B` is symmetric (in Raikov's sense
`-1 ∉ spectrum ℂ (star b * b)`) if and only if for every `b : B`, every
`z ∈ spectrum ℂ (star b * b)` has zero imaginary part and nonnegative real part. -/
theorem isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg :
    IsSymmetricStarAlgebra B ↔
      ∀ b : B, ∀ z ∈ spectrum ℂ (star b * b), z.im = 0 ∧ 0 ≤ z.re := by
  refine ⟨fun h b z hz ↦
      @im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self B _ _ _ _ h b z hz,
    fun h ↦ ⟨fun b hmem ↦ ?_⟩⟩
  have hneg := (h b (-1) hmem).2
  norm_num at hneg

/-- A unital complex `⋆`-algebra `B` is symmetric if and only if for every `b : B`, the complex
spectrum `spectrum ℂ (star b * b)` is contained in `algebraMap ℝ ℂ '' Set.Ici (0 : ℝ)`. -/
theorem isSymmetricStarAlgebra_iff_spectrum_star_mul_self_subset_Ici :
    IsSymmetricStarAlgebra B ↔
      ∀ b : B, spectrum ℂ (star b * b) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ) := by
  rw [isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg]
  refine forall_congr' fun b ↦ ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨him, hre⟩ := h z hz
    refine ⟨z.re, hre, ?_⟩
    exact Complex.ext rfl (by simpa using him.symm)
  · obtain ⟨r, hr, rfl⟩ := h hz
    exact ⟨Complex.ofReal_im r, by simpa using hr⟩

end SymmetricBridge

/-! ### Inverse-closedness for unital `⋆`-algebra homomorphisms and `⋆`-subalgebras -/

section HomSemiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Star A] [Algebra R A]
  [Semiring B] [Star B] [Algebra R B]

/-- A unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[R] B` is *inverse-closed* (or reflects units) if
every element `a : A` whose image `φ a` is a two-sided unit in `B` is already a two-sided unit in
`A`. -/
def IsInverseClosedHom (φ : A →⋆ₐ[R] B) : Prop :=
  ∀ a : A, IsUnit (φ a) → IsUnit a

/-- Definitional unfolding of `IsInverseClosedHom`. -/
theorem isInverseClosedHom_def (φ : A →⋆ₐ[R] B) :
    IsInverseClosedHom φ = ∀ a : A, IsUnit (φ a) → IsUnit a :=
  by rfl

/-- Unfolding equivalence for `IsInverseClosedHom`. -/
@[simp, grind =]
theorem isInverseClosedHom_iff {φ : A →⋆ₐ[R] B} :
    IsInverseClosedHom φ ↔ ∀ a : A, IsUnit (φ a) → IsUnit a :=
  Iff.rfl

/-- Inverse-closedness of `φ : A →⋆ₐ[R] B` is equivalent to `IsUnit (φ a) ↔ IsUnit a` for every
`a : A`. -/
theorem isInverseClosedHom_iff_isUnit_iff {φ : A →⋆ₐ[R] B} :
    IsInverseClosedHom φ ↔ ∀ a : A, IsUnit (φ a) ↔ IsUnit a :=
  forall_congr' fun _ ↦ ⟨fun h ↦ ⟨h, IsUnit.map φ⟩, fun h ↦ h.mp⟩

end HomSemiring

section HomCommSemiring

variable {R A B : Type*} [CommSemiring R] [Ring A] [StarRing A] [Algebra R A]
  [Ring B] [StarRing B] [Algebra R B]

/-- An inverse-closed unital `⋆`-algebra homomorphism preserves spectra over any scalar
`CommSemiring`. -/
theorem IsInverseClosedHom.spectrum_eq {φ : A →⋆ₐ[R] B} (hφ : IsInverseClosedHom φ) (a : A) :
    spectrum R (φ a) = spectrum R a := by
  refine Set.Subset.antisymm (AlgHom.spectrum_apply_subset φ.toAlgHom a) fun r hr ↦ ?_
  rw [spectrum.mem_iff] at hr ⊢
  refine fun hu ↦ hr (hφ (algebraMap R A r - a) ?_)
  simpa only [map_sub, AlgHomClass.commutes] using hu

end HomCommSemiring

section HomField

variable {R A B : Type*} [Field R] [Ring A] [StarRing A] [Algebra R A]
  [Ring B] [StarRing B] [Algebra R B]

/-- Over a scalar field `R`, a unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[R] B` is inverse-closed
if and only if it preserves the spectrum of every element (`spectrum R (φ a) = spectrum R a`). -/
theorem isInverseClosedHom_iff_spectrum_eq {φ : A →⋆ₐ[R] B} :
    IsInverseClosedHom φ ↔ ∀ a : A, spectrum R (φ a) = spectrum R a := by
  refine ⟨fun hφ ↦ hφ.spectrum_eq, fun hspec a hu ↦ ?_⟩
  rw [← spectrum.zero_notMem_iff R, ← hspec a, spectrum.zero_notMem_iff R]
  exact hu

end HomField

section HomComplex

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]

/-- An inverse-closed unital complex `⋆`-algebra homomorphism preserves complex spectral radii. -/
theorem IsInverseClosedHom.spectralRadius_eq {φ : A →⋆ₐ[ℂ] B} (hφ : IsInverseClosedHom φ)
    (a : A) : spectralRadius ℂ a = spectralRadius ℂ (φ a) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hφ.spectrum_eq a]

end HomComplex

section SubalgebraSemiring

variable {R B : Type*} [CommSemiring R] [StarRing R] [Semiring B] [StarRing B] [Algebra R B]
  [StarModule R B]

/-- A unital `⋆`-subalgebra `S : StarSubalgebra R B` is *inverse-closed* in `B` if its canonical
inclusion `S.subtype : S →⋆ₐ[R] B` satisfies `IsInverseClosedHom`, i.e. every element of `S`
invertible in `B` is already invertible in `S`. -/
def IsInverseClosedSubalgebra (S : StarSubalgebra R B) : Prop :=
  IsInverseClosedHom S.subtype

/-- Definitional unfolding of `IsInverseClosedSubalgebra`. -/
theorem isInverseClosedSubalgebra_def (S : StarSubalgebra R B) :
    IsInverseClosedSubalgebra S = IsInverseClosedHom S.subtype :=
  by rfl

/-- Unfolding equivalence for `IsInverseClosedSubalgebra`. -/
@[simp, grind =]
theorem isInverseClosedSubalgebra_iff {S : StarSubalgebra R B} :
    IsInverseClosedSubalgebra S ↔ ∀ a : S, IsUnit (a : B) → IsUnit a :=
  Iff.rfl

/-- Wiener-pair membership characterization: a unital `⋆`-subalgebra `S` of `B` is inverse-closed
in `B` if and only if for every unit `u : Bˣ` with `(u : B) ∈ S`, its inverse `(u⁻¹ : Bˣ)` also
belongs to `S`. -/
theorem isInverseClosedSubalgebra_iff_mem_inv {S : StarSubalgebra R B} :
    IsInverseClosedSubalgebra S ↔ ∀ u : Bˣ, (u : B) ∈ S → ((u⁻¹ : Bˣ) : B) ∈ S := by
  rw [isInverseClosedSubalgebra_iff]
  refine ⟨fun h u hu ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h ⟨(u : B), hu⟩ u.isUnit
    have hmul : (u : B) * ((v⁻¹ : Sˣ) : B) = 1 := by
      have hv1 : ((v : S) : B) * ((v⁻¹ : Sˣ) : B) = 1 := congrArg (Subtype.val : S → B) v.mul_inv
      have hv2 : ((v : S) : B) = (u : B) := congrArg Subtype.val hv
      rwa [hv2] at hv1
    have hinv_eq : ((u⁻¹ : Bˣ) : B) = ((v⁻¹ : Sˣ) : B) :=
      Units.inv_eq_of_mul_eq_one_right hmul
    exact hinv_eq ▸ ((v⁻¹ : Sˣ) : S).2
  · obtain ⟨u, hu⟩ := ha
    have hu_mem : (u : B) ∈ S := hu ▸ a.2
    have hinv_mem : ((u⁻¹ : Bˣ) : B) ∈ S := h u hu_mem
    refine ⟨⟨a, ⟨((u⁻¹ : Bˣ) : B), hinv_mem⟩, ?_, ?_⟩, rfl⟩
    · ext
      simp [hu]
    · ext
      simp [hu]

end SubalgebraSemiring

section SubalgebraCommRing

variable {R B : Type*} [CommRing R] [StarRing R] [Ring B] [StarRing B] [Algebra R B]
  [StarModule R B]

/-- Spectral invariance for an inverse-closed unital `⋆`-subalgebra. -/
theorem IsInverseClosedSubalgebra.spectrum_eq {S : StarSubalgebra R B}
    (hS : IsInverseClosedSubalgebra S) (a : S) :
    spectrum R (a : B) = spectrum R a :=
  IsInverseClosedHom.spectrum_eq hS a

end SubalgebraCommRing

section SubalgebraField

variable {R B : Type*} [Field R] [StarRing R] [Ring B] [StarRing B] [Algebra R B] [StarModule R B]

/-- Over a scalar field `R`, a unital `⋆`-subalgebra `S` is inverse-closed in `B` if and only if
`spectrum R (a : B) = spectrum R a` for every `a : S`. -/
theorem isInverseClosedSubalgebra_iff_spectrum_eq {S : StarSubalgebra R B} :
    IsInverseClosedSubalgebra S ↔ ∀ a : S, spectrum R (a : B) = spectrum R a :=
  isInverseClosedHom_iff_spectrum_eq (φ := S.subtype)

end SubalgebraField

section SubalgebraComplex

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- An inverse-closed unital complex `⋆`-subalgebra preserves complex spectral radii. -/
theorem IsInverseClosedSubalgebra.spectralRadius_eq {S : StarSubalgebra ℂ B}
    (hS : IsInverseClosedSubalgebra S) (a : S) :
    spectralRadius ℂ a = spectralRadius ℂ (a : B) :=
  IsInverseClosedHom.spectralRadius_eq (φ := S.subtype) hS a

end SubalgebraComplex

/-! ### Hulanicki's Lemma -/

section SymmetryTransferAlgebraic

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [IsSymmetricStarAlgebra B]

/-- **Symmetry transfer under inverse-closedness**: if `φ : A →⋆ₐ[ℂ] B` is an inverse-closed
unital `⋆`-algebra homomorphism into a symmetric unital complex `⋆`-algebra `B`, then `A` is
symmetric as well. -/
theorem isSymmetricStarAlgebra_of_isInverseClosedHom {φ : A →⋆ₐ[ℂ] B}
    (hφ : IsInverseClosedHom φ) : IsSymmetricStarAlgebra A := by
  rw [isSymmetricStarAlgebra_iff_forall_isUnit_one_add_star_mul_self]
  intro a
  refine hφ (1 + star a * a) ?_
  rw [map_add, map_one, map_mul, map_star]
  exact isUnit_one_add_star_mul_self (φ a)

/-- If `φ : A →⋆ₐ[ℂ] B` is inverse-closed and `B` is symmetric (with `StarModule ℂ A`), then
`spectrum ℂ (star a * a) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ)` for every `a : A`. -/
theorem spectrum_star_mul_self_subset_Ici_of_isInverseClosedHom [StarModule ℂ A]
    {φ : A →⋆ₐ[ℂ] B} (hφ : IsInverseClosedHom φ) (a : A) :
    spectrum ℂ (star a * a) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ) := by
  have hsym : IsSymmetricStarAlgebra A := isSymmetricStarAlgebra_of_isInverseClosedHom hφ
  exact isSymmetricStarAlgebra_iff_spectrum_star_mul_self_subset_Ici.mp hsym a

end SymmetryTransferAlgebraic

section Hulanicki

variable {A B : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [StarModule ℂ B]
  [IsSymmetricStarAlgebra B]

/-- Core implication `(iii) → (i)` of Hulanicki's Lemma: if `B` is symmetric and every
self-adjoint element `h : A` satisfies `spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)`, then a
self-adjoint element `x : A` whose image `φ x` is invertible in `B` is already invertible in
`A`. -/
private lemma isUnit_of_isSelfAdjoint_of_spectralRadius_le {φ : A →⋆ₐ[ℂ] B}
    (hle : ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (φ a))
    {x : A} (hx : IsSelfAdjoint x) (hu : IsUnit (φ x)) : IsUnit x := by
  by_cases hntA : Nontrivial A
  · by_cases hntB : Nontrivial B
    · have hx2_sa : IsSelfAdjoint (x ^ 2) := hx.pow 2
      have hφx2_eq : φ (x ^ 2) = star (φ x) * φ x := by
        rw [sq, map_mul, ← map_star, hx.star_eq]
      have hspec_pos : ∀ z ∈ spectrum ℂ (φ (x ^ 2)), z.im = 0 ∧ 0 < z.re := by
        intro z hz
        rw [hφx2_eq] at hz
        obtain ⟨him, hre⟩ := im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self (φ x) hz
        refine ⟨him, lt_of_le_of_ne hre fun h0 ↦ ?_⟩
        have hz0 : z = 0 := Complex.ext (by simpa using h0.symm) (by simpa using him)
        rw [hz0, spectrum.zero_mem_iff] at hz
        exact hz ((IsUnit.star hu).mul hu)
      obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
        (spectrum.isCompact (𝕜 := ℂ) (φ (x ^ 2))).exists_isMinOn (spectrum.nonempty (φ (x ^ 2)))
          Complex.continuous_re.continuousOn
      obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        (spectrum.isCompact (𝕜 := ℂ) (φ (x ^ 2))).exists_isMaxOn (spectrum.nonempty (φ (x ^ 2)))
          Complex.continuous_re.continuousOn
      set m : ℝ := z_min.re
      set M : ℝ := z_max.re
      have hm_pos : 0 < m := (hspec_pos z_min hz_min_mem).2
      have hM_ge_m : m ≤ M := isMinOn_iff.mp hz_min z_max hz_max_mem
      set C : ℝ := M + 1
      have hC_pos : 0 < C := by linarith
      set y : A := 1 - C⁻¹ • x ^ 2
      have hy_sa : IsSelfAdjoint y := by
        rw [IsSelfAdjoint, star_sub, star_one, star_smul, star_trivial, hx2_sa.star_eq]
      have hφy_spec : ∀ μ ∈ spectrum ℂ (φ y), ‖μ‖₊ ≤ (1 - C⁻¹ * m).toNNReal := by
        intro μ hμ
        have hp : φ y =
            Polynomial.aeval (φ (x ^ 2)) (1 - Polynomial.C ((C : ℂ)⁻¹) * Polynomial.X) := by
          have hc : φ (C⁻¹ • x ^ 2) = ((C : ℂ)⁻¹) • φ (x ^ 2) := by
            rw [← Complex.coe_smul, map_smul, Complex.ofReal_inv]
          rw [map_sub, map_one, hc, map_sub, map_one, map_mul, Polynomial.aeval_C,
            Polynomial.aeval_X, ← Algebra.smul_def]
        rw [hp, spectrum.map_polynomial_aeval] at hμ
        obtain ⟨z, hz, rfl⟩ := hμ
        dsimp only
        rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        obtain ⟨hz_im, hz_re_pos⟩ := hspec_pos z hz
        have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
        have hz_ge_m : m ≤ z.re := isMinOn_iff.mp hz_min z hz
        have hz_le_M : z.re ≤ M := isMaxOn_iff.mp hz_max z hz
        have heval : (1 : ℂ) - (C : ℂ)⁻¹ * z = ((1 - C⁻¹ * z.re : ℝ) : ℂ) := by
          nth_rw 1 [hz_eq]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one,
            ← Complex.ofReal_sub]
        have hsub_nonneg : 0 ≤ 1 - C⁻¹ * z.re := by
          have hlt1 : C⁻¹ * z.re < 1 := (inv_mul_lt_one₀ hC_pos).mpr (by linarith)
          linarith
        have hsub_le : 1 - C⁻¹ * z.re ≤ 1 - C⁻¹ * m := by
          have hmul_le : C⁻¹ * m ≤ C⁻¹ * z.re :=
            mul_le_mul_of_nonneg_left hz_ge_m (inv_nonneg.mpr hC_pos.le)
          linarith
        rw [← NNReal.coe_le_coe, coe_nnNorm, heval, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hsub_nonneg, Real.coe_toNNReal _ (hsub_nonneg.trans hsub_le)]
        exact hsub_le
      have hr_φy_le : spectralRadius ℂ (φ y) ≤ ((1 - C⁻¹ * m).toNNReal : ℝ≥0∞) := by
        rw [spectralRadius_eq_of_unital]
        exact iSup₂_le fun μ hμ ↦ ENNReal.coe_le_coe.mpr (hφy_spec μ hμ)
      have hr_lt_one : ((1 - C⁻¹ * m).toNNReal : ℝ≥0∞) < 1 := by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_one]
        have hpos : 0 < C⁻¹ * m := mul_pos (inv_pos.mpr hC_pos) hm_pos
        rw [Real.coe_toNNReal]
        · linarith
        · have hm_lt_C : m < C := by linarith
          have hlt1 : C⁻¹ * m < 1 := (inv_mul_lt_one₀ hC_pos).mpr hm_lt_C
          linarith
      have hr_y_lt : spectralRadius ℂ y < 1 :=
        (hle y hy_sa).trans_lt (hr_φy_le.trans_lt hr_lt_one)
      have hu_one_sub_y : IsUnit (1 - y) := by
        simpa using
          spectrum.isUnit_one_sub_smul_of_lt_inv_radius (𝕜 := ℂ) (a := y) (z := 1) (by simpa)
      have h_eq : 1 - y = ((C⁻¹ : ℝ) : ℂ) • x ^ 2 := by
        rw [Complex.coe_smul]
        simp [y]
      rw [h_eq] at hu_one_sub_y
      have hu_x2 : IsUnit (x ^ 2) := by
        have hc_ne : ((C : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
        have hsmul := hu_one_sub_y.smul (Units.mk0 ((C : ℝ) : ℂ) hc_ne)
        have h1 : (((C : ℝ) : ℂ) * ((C⁻¹ : ℝ) : ℂ)) • x ^ 2 = x ^ 2 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hC_pos.ne', Complex.ofReal_one, one_smul]
        rwa [Units.smul_def, Units.val_mk0, smul_smul, h1] at hsmul
      rw [sq] at hu_x2
      exact ((Commute.refl x).isUnit_mul_iff.mp hu_x2).1
    · rw [not_nontrivial_iff_subsingleton] at hntB
      have hr_one : spectralRadius ℂ (1 : A) ≤ 0 := by
        simpa [spectrum.SpectralRadius.of_subsingleton (φ 1)] using hle 1 (.one A)
      simp at hr_one
  · rw [not_nontrivial_iff_subsingleton] at hntA
    rw [Subsingleton.elim x 1]
    exact isUnit_one

/-- **Hulanicki's Lemma (`TFAE`)**: let `A` be a unital normed complex `⋆`-algebra (in particular,
any unital complex Banach `⋆`-algebra), `B` a symmetric unital complex Banach `⋆`-algebra, and
`φ : A →⋆ₐ[ℂ] B` a unital `⋆`-algebra homomorphism (with no continuity assumption on `φ` or on the
involutions). Then the following three conditions are equivalent:
1. `IsInverseClosedHom φ` (`∀ a : A, IsUnit (φ a) → IsUnit a`);
2. `∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (φ a)`;
3. `∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)`. -/
theorem hulanicki_tfae (φ : A →⋆ₐ[ℂ] B) :
    List.TFAE [
      IsInverseClosedHom φ,
      ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (φ a),
      ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)] := by
  tfae_have 1 → 2 := fun hφ a _ ↦ hφ.spectralRadius_eq a
  tfae_have 2 → 3 := fun heq a ha ↦ (heq a ha).le
  tfae_have 3 → 1 := by
    intro hle a hu
    have hu1 : IsUnit (φ (star a * a)) := by
      rw [map_mul, map_star]
      exact hu.star.mul hu
    have hu2 : IsUnit (φ (a * star a)) := by
      rw [map_mul, map_star]
      exact hu.mul hu.star
    obtain ⟨u1, hu1_eq⟩ :=
      isUnit_of_isSelfAdjoint_of_spectralRadius_le hle (.star_mul_self a) hu1
    obtain ⟨u2, hu2_eq⟩ :=
      isUnit_of_isSelfAdjoint_of_spectralRadius_le hle (.mul_star_self a) hu2
    have hleft : ((↑u1⁻¹ : A) * star a) * a = 1 := by
      rw [mul_assoc, ← hu1_eq, u1.inv_mul]
    have hright : a * (star a * (↑u2⁻¹ : A)) = 1 := by
      rw [← mul_assoc, ← hu2_eq, u2.mul_inv]
    exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, hright⟩, ⟨_, hleft⟩⟩
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of Hulanicki's Lemma: `φ : A →⋆ₐ[ℂ] B` into a symmetric unital Banach
`⋆`-algebra `B` is inverse-closed if and only if `spectralRadius ℂ a = spectralRadius ℂ (φ a)` for
every self-adjoint `a : A`. -/
theorem isInverseClosedHom_iff_spectralRadius_eq {φ : A →⋆ₐ[ℂ] B} :
    IsInverseClosedHom φ ↔
      ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (φ a) :=
  (hulanicki_tfae φ).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Hulanicki's Lemma: `φ : A →⋆ₐ[ℂ] B` into a symmetric unital
Banach `⋆`-algebra `B` is inverse-closed if and only if
`spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)` for every self-adjoint `a : A`. -/
theorem isInverseClosedHom_iff_spectralRadius_le {φ : A →⋆ₐ[ℂ] B} :
    IsInverseClosedHom φ ↔
      ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (φ a) :=
  (hulanicki_tfae φ).out 1 3

/-- **Symmetry transfer via Hulanicki's Lemma**: if `B` is symmetric and every self-adjoint
element `a : A` satisfies `spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)`, then `A` is
symmetric. -/
theorem isSymmetricStarAlgebra_of_spectralRadius_le {φ : A →⋆ₐ[ℂ] B}
    (hle : ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)) :
    IsSymmetricStarAlgebra A :=
  isSymmetricStarAlgebra_of_isInverseClosedHom (isInverseClosedHom_iff_spectralRadius_le.mpr hle)

/-- Under the self-adjoint spectral-radius bound `spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)`
into a symmetric Banach `⋆`-algebra `B`, every `a : A` satisfies
`spectrum ℂ (star a * a) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ)`. -/
theorem spectrum_star_mul_self_subset_Ici_of_spectralRadius_le {φ : A →⋆ₐ[ℂ] B}
    (hle : ∀ a : A, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)) (a : A) :
    spectrum ℂ (star a * a) ⊆ algebraMap ℝ ℂ '' Set.Ici (0 : ℝ) :=
  spectrum_star_mul_self_subset_Ici_of_isInverseClosedHom
    (isInverseClosedHom_iff_spectralRadius_le.mpr hle) a

end Hulanicki

section SubalgebraSymmetryTransfer

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [IsSymmetricStarAlgebra B]

/-- **Symmetry transfer for inverse-closed `⋆`-subalgebras**: any inverse-closed unital
`⋆`-subalgebra `S` of a symmetric unital complex `⋆`-algebra `B` is symmetric. -/
theorem isSymmetricStarAlgebra_of_isInverseClosedSubalgebra {S : StarSubalgebra ℂ B}
    (hS : IsInverseClosedSubalgebra S) : IsSymmetricStarAlgebra S :=
  isSymmetricStarAlgebra_of_isInverseClosedHom (φ := S.subtype) hS

end SubalgebraSymmetryTransfer

section SubalgebraHulanicki

variable {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [StarModule ℂ B] [IsSymmetricStarAlgebra B]

/-- **Hulanicki's Lemma for `⋆`-subalgebras (`TFAE`)**: for any unital `⋆`-subalgebra `S` of a
symmetric unital complex Banach `⋆`-algebra `B` (in particular, any closed unital Banach
`⋆`-subalgebra), the following are equivalent:
1. `IsInverseClosedSubalgebra S` (`S` is inverse-closed in `B`);
2. `∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (a : B)`;
3. `∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (a : B)`. -/
theorem subalgebra_hulanicki_tfae (S : StarSubalgebra ℂ B) :
    List.TFAE [
      IsInverseClosedSubalgebra S,
      ∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (a : B),
      ∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (a : B)] := by
  simpa only [isInverseClosedSubalgebra_def, StarSubalgebra.subtype_apply] using
    hulanicki_tfae S.subtype

/-- Equivalence `(i) ↔ (ii)` of Hulanicki's Lemma for a unital `⋆`-subalgebra `S` of a symmetric
Banach `⋆`-algebra `B`. -/
theorem isInverseClosedSubalgebra_iff_spectralRadius_eq (S : StarSubalgebra ℂ B) :
    IsInverseClosedSubalgebra S ↔
      ∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a = spectralRadius ℂ (a : B) :=
  (subalgebra_hulanicki_tfae S).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Hulanicki's Lemma for a unital `⋆`-subalgebra `S` of a symmetric
Banach `⋆`-algebra `B`. -/
theorem isInverseClosedSubalgebra_iff_spectralRadius_le (S : StarSubalgebra ℂ B) :
    IsInverseClosedSubalgebra S ↔
      ∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (a : B) :=
  (subalgebra_hulanicki_tfae S).out 1 3

/-- Symmetry of a unital `⋆`-subalgebra `S` of a symmetric Banach `⋆`-algebra `B` from
self-adjoint spectral-radius domination. -/
theorem isSymmetricStarAlgebra_of_subalgebra_spectralRadius_le {S : StarSubalgebra ℂ B}
    (hle : ∀ a : S, IsSelfAdjoint a → spectralRadius ℂ a ≤ spectralRadius ℂ (a : B)) :
    IsSymmetricStarAlgebra S :=
  isSymmetricStarAlgebra_of_isInverseClosedSubalgebra
    ((isInverseClosedSubalgebra_iff_spectralRadius_le S).mpr hle)

end SubalgebraHulanicki

/-! ### Equivalent-norm Gelfand formula and Brandenburg's trick -/

section Brandenburg

private lemma tendsto_pos_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_nhds_zero_nat
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp h1

private lemma toReal_spectralRadius_eq_gelfandRadius {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    (spectralRadius ℂ a).toReal = gelfandRadius a := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg a)]

/-- **Equivalent-Norm Gelfand Formula (`ℝ`-valued)**: in a unital complex Banach algebra `A`, if a
real-valued functional `ν : A → ℝ` is equivalent to the algebra norm (`K₁ * ‖x‖ ≤ ν x ≤ K₂ * ‖x‖`
for constants `0 < K₁`, `0 < K₂`), then `(ν (a ^ n)) ^ (1 / n)` converges to
`(spectralRadius ℂ a).toReal` as `n → ∞` for every `a : A` (without requiring
`[NormOneClass A]` or `[Nontrivial A]`). -/
theorem tendsto_equiv_norm_pow_one_div_nhds_spectralRadius {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {ν : A → ℝ} {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hν : ∀ x : A, K₁ * ‖x‖ ≤ ν x ∧ ν x ≤ K₂ * ‖x‖) (a : A) :
    Tendsto (fun n : ℕ ↦ (ν (a ^ n)) ^ (1 / (n : ℝ))) atTop (𝓝 (spectralRadius ℂ a).toReal) := by
  rw [toReal_spectralRadius_eq_gelfandRadius]
  have hgelf : Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (gelfandRadius a)) := by
    simpa only [one_div] using tendsto_gelfandRadius a
  have hlow_lim :
      Tendsto (fun n : ℕ ↦ K₁ ^ (1 / (n : ℝ)) * ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop
        (𝓝 (gelfandRadius a)) := by
    simpa only [one_mul] using (tendsto_pos_const_rpow_one_div hK₁).mul hgelf
  have hhigh_lim :
      Tendsto (fun n : ℕ ↦ K₂ ^ (1 / (n : ℝ)) * ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop
        (𝓝 (gelfandRadius a)) := by
    simpa only [one_mul] using (tendsto_pos_const_rpow_one_div hK₂).mul hgelf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hexp : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hmul_nonneg : 0 ≤ K₁ * ‖a ^ n‖ := mul_nonneg hK₁.le (norm_nonneg _)
    calc K₁ ^ (1 / (n : ℝ)) * ‖a ^ n‖ ^ (1 / (n : ℝ))
        = (K₁ * ‖a ^ n‖) ^ (1 / (n : ℝ)) :=
          (Real.mul_rpow hK₁.le (norm_nonneg _)).symm
      _ ≤ (ν (a ^ n)) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hmul_nonneg (hν (a ^ n)).1 hexp
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hexp : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
    have hν_nonneg : 0 ≤ ν (a ^ n) :=
      (mul_nonneg hK₁.le (norm_nonneg _)).trans (hν (a ^ n)).1
    calc (ν (a ^ n)) ^ (1 / (n : ℝ))
        ≤ (K₂ * ‖a ^ n‖) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hν_nonneg (hν (a ^ n)).2 hexp
      _ = K₂ ^ (1 / (n : ℝ)) * ‖a ^ n‖ ^ (1 / (n : ℝ)) :=
          Real.mul_rpow hK₂.le (norm_nonneg _)

/-- **Equivalent-Norm Gelfand Formula (`ℝ≥0∞`-valued)**: for any norm-equivalent functional
`ν : A → ℝ` on a unital complex Banach algebra `A`, `ENNReal.ofReal ((ν (a ^ n)) ^ (1 / n))`
converges to `spectralRadius ℂ a` as `n → ∞`. -/
theorem tendsto_ofReal_equiv_norm_pow_one_div_nhds_spectralRadius {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {ν : A → ℝ} {K₁ K₂ : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hν : ∀ x : A, K₁ * ‖x‖ ≤ ν x ∧ ν x ≤ K₂ * ‖x‖) (a : A) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ν (a ^ n)) ^ (1 / (n : ℝ)))) atTop
      (𝓝 (spectralRadius ℂ a)) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_equiv_norm_pow_one_div_nhds_spectralRadius hK₁ hK₂ hν a)
  rwa [toReal_spectralRadius_eq_gelfandRadius, ← spectrum.spectralRadius_eq_gelfandRadius] at h

/-- **Brandenburg's Trick (inequality form)**: let `A` and `B` be unital complex Banach algebras,
`φ : A →ₐ[ℂ] B` a unital algebra homomorphism, and `ν : A → ℝ` a functional equivalent to the norm
of `A` (`K₁ * ‖x‖ ≤ ν x ≤ K₂ * ‖x‖` with `0 < K₁`, `0 < K₂`). If there exist constants `0 < γ < 2`
and `0 < C` such that `ν (x ^ 2) ≤ C * (ν x) ^ (2 - γ) * ‖φ x‖ ^ γ` for all `x : A`, then
`spectralRadius ℂ a ≤ spectralRadius ℂ (φ a)` for every `a : A`. -/
theorem spectralRadius_le_of_equiv_norm_sq_le {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₐ[ℂ] B)
    {ν : A → ℝ} {K₁ K₂ γ C : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hν : ∀ x : A, K₁ * ‖x‖ ≤ ν x ∧ ν x ≤ K₂ * ‖x‖) (hγ_pos : 0 < γ) (hγ_lt : γ < 2)
    (hC : 0 < C) (hsq : ∀ x : A, ν (x ^ 2) ≤ C * (ν x) ^ (2 - γ) * ‖φ x‖ ^ γ) (a : A) :
    spectralRadius ℂ a ≤ spectralRadius ℂ (φ a) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius a, spectrum.spectralRadius_eq_gelfandRadius (φ a)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hν_nonneg : ∀ x : A, 0 ≤ ν x := fun x ↦
    (mul_nonneg hK₁.le (norm_nonneg x)).trans (hν x).1
  have h2γ_pos : 0 < 2 - γ := sub_pos.mpr hγ_lt
  have hlim_ν :
      Tendsto (fun n : ℕ ↦ (ν (a ^ n)) ^ (1 / (n : ℝ))) atTop (𝓝 (gelfandRadius a)) := by
    rw [← toReal_spectralRadius_eq_gelfandRadius]
    exact tendsto_equiv_norm_pow_one_div_nhds_spectralRadius hK₁ hK₂ hν a
  have hlim_2n :
      Tendsto (fun n : ℕ ↦ (ν (a ^ (2 * n))) ^ (1 / ((2 * n : ℕ) : ℝ))) atTop
        (𝓝 (gelfandRadius a)) := by
    simpa only [Function.comp_def] using
      hlim_ν.comp (strictMono_mul_left_of_pos zero_lt_two).tendsto_atTop
  have hlim_φ :
      Tendsto (fun n : ℕ ↦ ‖(φ a) ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (gelfandRadius (φ a))) := by
    simpa only [one_div] using tendsto_gelfandRadius (φ a)
  have hlim_C : Tendsto (fun n : ℕ ↦ C ^ (1 / (2 * (n : ℝ)))) atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 ((2⁻¹ : ℝ) * 0)) :=
        tendsto_inv_atTop_nhds_zero_nat.const_mul (2⁻¹ : ℝ)
      simpa only [mul_zero, one_div, mul_inv] using hmul
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC.ne').tendsto.comp hexp0
  have hlim_rhs :
      Tendsto
        (fun n : ℕ ↦
          C ^ (1 / (2 * (n : ℝ))) *
            ((ν (a ^ n)) ^ (1 / (n : ℝ))) ^ ((2 - γ) / 2) *
            (‖(φ a) ^ n‖ ^ (1 / (n : ℝ))) ^ (γ / 2))
        atTop
        (𝓝 (1 * (gelfandRadius a) ^ ((2 - γ) / 2) * (gelfandRadius (φ a)) ^ (γ / 2))) :=
    (hlim_C.mul (hlim_ν.rpow_const (Or.inr (div_pos h2γ_pos zero_lt_two).le))).mul
      (hlim_φ.rpow_const (Or.inr (div_pos hγ_pos zero_lt_two).le))
  have hstep :
      ∀ᶠ n : ℕ in atTop,
        (ν (a ^ (2 * n))) ^ (1 / ((2 * n : ℕ) : ℝ)) ≤
          C ^ (1 / (2 * (n : ℝ))) *
            ((ν (a ^ n)) ^ (1 / (n : ℝ))) ^ ((2 - γ) / 2) *
            (‖(φ a) ^ n‖ ^ (1 / (n : ℝ))) ^ (γ / 2) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos zero_lt_two hn_pos
    have hexp_nonneg : 0 ≤ 1 / (2 * (n : ℝ)) := one_div_nonneg.mpr h2n_pos.le
    have hpow2 : a ^ (2 * n) = (a ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    have hmap_pow : φ (a ^ n) = (φ a) ^ n := map_pow φ a n
    have h1 : ν (a ^ (2 * n)) ≤ C * (ν (a ^ n)) ^ (2 - γ) * ‖(φ a) ^ n‖ ^ γ := by
      rw [hpow2, ← hmap_pow]
      exact hsq (a ^ n)
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
    rw [hcast]
    have hr1 : 0 ≤ C * (ν (a ^ n)) ^ (2 - γ) :=
      mul_nonneg hC.le (Real.rpow_nonneg (hν_nonneg _) _)
    have hr2 : 0 ≤ ‖(φ a) ^ n‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
    calc (ν (a ^ (2 * n))) ^ (1 / (2 * (n : ℝ)))
        ≤ (C * (ν (a ^ n)) ^ (2 - γ) * ‖(φ a) ^ n‖ ^ γ) ^ (1 / (2 * (n : ℝ))) :=
          Real.rpow_le_rpow (hν_nonneg _) h1 hexp_nonneg
      _ = (C * (ν (a ^ n)) ^ (2 - γ)) ^ (1 / (2 * (n : ℝ))) *
            (‖(φ a) ^ n‖ ^ γ) ^ (1 / (2 * (n : ℝ))) :=
          Real.mul_rpow hr1 hr2
      _ = C ^ (1 / (2 * (n : ℝ))) *
            ((ν (a ^ n)) ^ (2 - γ)) ^ (1 / (2 * (n : ℝ))) *
            (‖(φ a) ^ n‖ ^ γ) ^ (1 / (2 * (n : ℝ))) := by
          rw [Real.mul_rpow hC.le (Real.rpow_nonneg (hν_nonneg _) _)]
      _ = C ^ (1 / (2 * (n : ℝ))) *
            ((ν (a ^ n)) ^ (1 / (n : ℝ))) ^ ((2 - γ) / 2) *
            (‖(φ a) ^ n‖ ^ (1 / (n : ℝ))) ^ (γ / 2) := by
          rw [← Real.rpow_mul (hν_nonneg _), ← Real.rpow_mul (hν_nonneg _),
            ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
          have he1 : (2 - γ) * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) * ((2 - γ) / 2) := by ring
          have he2 : γ * (1 / (2 * (n : ℝ))) = 1 / (n : ℝ) * (γ / 2) := by ring
          rw [he1, he2]
  have hineq := le_of_tendsto_of_tendsto hlim_2n hlim_rhs hstep
  rw [one_mul] at hineq
  rcases eq_or_lt_of_le (gelfandRadius_nonneg a) with ha0 | ha_pos
  · rw [← ha0]
    exact gelfandRadius_nonneg (φ a)
  · have hrpow_pos : 0 < (gelfandRadius a) ^ ((2 - γ) / 2) := Real.rpow_pos_of_pos ha_pos _
    have hsplit : gelfandRadius a =
        (gelfandRadius a) ^ ((2 - γ) / 2) * (gelfandRadius a) ^ (γ / 2) := by
      rw [← Real.rpow_add ha_pos]
      have hsum : (2 - γ) / 2 + γ / 2 = 1 := by ring
      rw [hsum, Real.rpow_one]
    have hcancel : (gelfandRadius a) ^ (γ / 2) ≤ (gelfandRadius (φ a)) ^ (γ / 2) := by
      refine le_of_mul_le_mul_left ?_ hrpow_pos
      exact hsplit ▸ hineq
    have hγ2_pos : 0 < γ / 2 := div_pos hγ_pos zero_lt_two
    have hinv_nonneg : 0 ≤ (γ / 2)⁻¹ := inv_nonneg.mpr hγ2_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha_pos.le _) hcancel hinv_nonneg
    rwa [← Real.rpow_mul ha_pos.le, ← Real.rpow_mul (gelfandRadius_nonneg (φ a)),
      mul_inv_cancel₀ hγ2_pos.ne', Real.rpow_one, Real.rpow_one] at hpow

/-- **Brandenburg's Trick (equality form)**: under the same hypotheses as
`spectralRadius_le_of_equiv_norm_sq_le`, `spectralRadius ℂ a = spectralRadius ℂ (φ a)` for every
`a : A`. -/
theorem spectralRadius_eq_of_equiv_norm_sq_le {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₐ[ℂ] B)
    {ν : A → ℝ} {K₁ K₂ γ C : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hν : ∀ x : A, K₁ * ‖x‖ ≤ ν x ∧ ν x ≤ K₂ * ‖x‖) (hγ_pos : 0 < γ) (hγ_lt : γ < 2)
    (hC : 0 < C) (hsq : ∀ x : A, ν (x ^ 2) ≤ C * (ν x) ^ (2 - γ) * ‖φ x‖ ^ γ) (a : A) :
    spectralRadius ℂ a = spectralRadius ℂ (φ a) :=
  le_antisymm (spectralRadius_le_of_equiv_norm_sq_le φ hK₁ hK₂ hν hγ_pos hγ_lt hC hsq a)
    (NonUnitalAlgHom.spectralRadius_apply_le φ.toNonUnitalAlgHom a)

end Brandenburg

end

end Papers.arxiv_2501_09603
