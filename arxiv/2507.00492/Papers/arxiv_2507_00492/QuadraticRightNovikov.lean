module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Li, Yanyong Hong, "Infinite-dimensional
   pre-Lie bialgebras via affinization of pre-Novikov bialgebras", arXiv:2507.00492,
   https://arxiv.org/abs/2507.00492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2507_00492.AlgebraAffinization
public import Papers.arxiv_2507_00492.CompletedCoalgebra
public import Papers.arxiv_2507_00492.PreNovikovBialgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quadratic `ℤ`-Graded Right Novikov Algebras and Dual Completed Coproducts

First part of Section 3.2 of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via
affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved under standard Lean
axioms:

- **Main declarations**:
  - `IsGradedBilinFormOfShift`, `IsGradedBilinForm`, `IsQuadraticGradedRightNovikov`,
    `gradedPieceEquivDual`, `completedPair2`, `completedPair3`, `eq_of_completedPair2_eq`,
    `eq_of_completedPair3_eq`.
  - `laurentBilinForm`, `laurentRightNovikovBilinForm`,
    `isQuadraticGradedRightNovikov_laurentRightNovikov`.
  - `TwoDimQuadRightNovikov`, `twoDimQuadBilinForm`, `isQuadraticRightNovikov_twoDimQuadBilinForm`.
  - `dualCompletedCoproduct`, `isCompletedRightNovikovCoalgebra_dualCompletedCoproduct`,
    `dualCompletedCoproduct_laurentRightNovikov`, `dualCompletedCoproduct_twoDimQuad`, plus the
    quadratic helper tensors
    `quadHelperG`, `quadHelperK` and equations `\label{bialg-eq1}`–`\label{bialg-eq8}`.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open Module (Dual)
open scoped TensorProduct DirectSum LaurentPolynomial

/-! ### 1. Quadratic `ℤ`-Graded Right Novikov Algebras and Multilinear Pairings -/

section GradedBilinForms
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

/-- A bilinear form `form` on `B` is *graded of shift `m`* relative to `ℬ` if `form x y = 0`
whenever `x ∈ ℬ i`, `y ∈ ℬ j`, and `i + j + m ≠ 0`. -/
def IsGradedBilinFormOfShift (m : ℤ) (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B) :
    Prop := ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → i + j + m ≠ 0 → form x y = 0

theorem isGradedBilinFormOfShift_def (m : ℤ) (ℬ : ℤ → Submodule R B)
    (form : LinearMap.BilinForm R B) : IsGradedBilinFormOfShift m ℬ form ↔
      ∀ (i j : ℤ) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → i + j + m ≠ 0 → form x y = 0 := Iff.rfl

/-- A bilinear form `form` on `B` is *graded* if it is graded of some shift `m : ℤ`. -/
def IsGradedBilinForm (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B) : Prop :=
  ∃ m : ℤ, IsGradedBilinFormOfShift m ℬ form

@[simp, grind =] theorem isGradedBilinForm_iff (ℬ : ℤ → Submodule R B)
    (form : LinearMap.BilinForm R B) :
    IsGradedBilinForm ℬ form ↔ ∃ m : ℤ, IsGradedBilinFormOfShift m ℬ form := Iff.rfl
alias isGradedBilinForm_def := isGradedBilinForm_iff

/-- Under `trivialGrading R B`, every bilinear form is graded of shift `0`. -/
theorem isGradedBilinFormOfShift_trivialGrading (form : LinearMap.BilinForm R B) :
    IsGradedBilinFormOfShift 0 (trivialGrading R B) form := fun i j _ _ hx hy _ ↦ by
  by_cases hi : i = 0
  · rw [trivialGrading_of_ne R B (by omega : j ≠ 0), Submodule.mem_bot] at hy; rw [hy, map_zero]
  · rw [trivialGrading_of_ne R B hi, Submodule.mem_bot] at hx; rw [hx, map_zero]; rfl

/-- Homogeneous left nondegeneracy: if `form` is nondegenerate and graded of shift `m`, any
`x ∈ ℬ i` orthogonal to `ℬ (-i - m)` on the right vanishes. -/
theorem eq_zero_of_graded_bilin_eq_zero {m : ℤ} {ℬ : ℤ → Submodule R B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm R B}
    (hm : IsGradedBilinFormOfShift m ℬ form) (hnd : form.Nondegenerate)
    {i : ℤ} {x : B} (hx : x ∈ ℬ i) (horth : ∀ y ∈ ℬ (-i - m), form x y = 0) : x = 0 := by
  refine hnd.1 x fun z ↦ ?_
  induction z using DirectSum.Decomposition.inductionOn ℬ with
  | zero => exact map_zero _
  | @homogeneous j u =>
    exact if hj : j = -i - m then horth u.val (hj ▸ u.2) else hm i j hx u.2 (by omega)
  | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]

private theorem form_gradedProj_left_of_mem {m : ℤ} {ℬ : ℤ → Submodule R B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm R B}
    (hm : IsGradedBilinFormOfShift m ℬ form) {i : ℤ} (w : B) {y : B} (hy : y ∈ ℬ i) :
    form (gradedProj ℬ (-i - m) w).val y = form w y := by
  induction w using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous r u =>
    by_cases hr : r = -i - m
    · subst hr; rw [gradedProj_coe]
    · rw [gradedProj_coe_of_ne ℬ u hr, Submodule.coe_zero, map_zero, LinearMap.zero_apply,
        hm r i u.2 hy (by omega)]
  | add _ _ ih₁ ih₂ =>
    rw [map_add, Submodule.coe_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      ih₁, ih₂]
end GradedBilinForms

section QuadraticGradedRightNovikov
variable {R B : Type*} [CommRing R] [RightNovikovRing B] [RightNovikovAlgebra R B]

/-- A *quadratic `ℤ`-graded right Novikov `R`-algebra*. -/
def IsQuadraticGradedRightNovikov (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B) :
    Prop := IsQuadraticRightNovikov form ∧ IsGradedBilinForm ℬ form

@[simp, grind =] theorem isQuadraticGradedRightNovikov_iff (ℬ : ℤ → Submodule R B)
    (form : LinearMap.BilinForm R B) : IsQuadraticGradedRightNovikov ℬ form ↔
      IsQuadraticRightNovikov form ∧ IsGradedBilinForm ℬ form := Iff.rfl
alias isQuadraticGradedRightNovikov_def := isQuadraticGradedRightNovikov_iff

/-- Self-adjointness `form (x * y) z = form y (x * z)` in any quadratic right Novikov algebra. -/
theorem IsQuadraticRightNovikov.form_mul_left_eq {form : LinearMap.BilinForm R B}
    (hq : IsQuadraticRightNovikov form) (x y z : B) : form (x * y) z = form y (x * z) := by
  rw [hq.2.2 x y z, add_comm (y * z) (z * y), ← hq.2.2 x z y, hq.1.eq]

/-- When `B = B_0` (`trivialGrading R B`), `IsQuadraticGradedRightNovikov` reduces to
`IsQuadraticRightNovikov`. -/
@[grind =] theorem isQuadraticGradedRightNovikov_trivialGrading_iff
    (form : LinearMap.BilinForm R B) :
    IsQuadraticGradedRightNovikov (trivialGrading R B) form ↔ IsQuadraticRightNovikov form :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, 0, isGradedBilinFormOfShift_trivialGrading form⟩⟩
end QuadraticGradedRightNovikov

section PieceDuality
variable {k B : Type*} [Field k] [AddCommGroup B] [Module k B]

/-- Canonical `k`-linear equivalence `ℬ i ≃ₗ[k] Dual k (ℬ (-i - m))` for a nondegenerate bilinear
form `form` graded of shift `m` on piece-finite `ℬ`. -/
noncomputable def gradedPieceEquivDual {m : ℤ} {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    [∀ j, FiniteDimensional k (ℬ j)] {form : LinearMap.BilinForm k B}
    (hm : IsGradedBilinFormOfShift m ℬ form) (hnd : form.Nondegenerate) (i : ℤ) :
    ℬ i ≃ₗ[k] Dual k (ℬ (-i - m)) := by
  let f := LinearMap.compl₂ (form ∘ₗ (ℬ i).subtype) (ℬ (-i - m)).subtype
  let g := LinearMap.compl₂ (form.flip ∘ₗ (ℬ (-i - m)).subtype) (ℬ i).subtype
  have hm_flip : IsGradedBilinFormOfShift m ℬ form.flip :=
    fun p q {_ _} hx hy hpq ↦ hm q p hy hx (by omega)
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun x hx ↦ Subtype.ext <|
    eq_zero_of_graded_bilin_eq_zero hm hnd x.2 fun y hy ↦ DFunLike.congr_fun hx ⟨y, hy⟩
  have hg_inj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun y hy ↦ Subtype.ext <|
    eq_zero_of_graded_bilin_eq_zero hm_flip hnd.flip y.2 fun x hx ↦
      have hi : -(-i - m) - m = i := by omega
      DFunLike.congr_fun hy ⟨x, hi ▸ hx⟩
  have hle1 := (LinearMap.finrank_le_finrank_of_injective hf_inj).trans_eq Subspace.dual_finrank_eq
  have hle2 := (LinearMap.finrank_le_finrank_of_injective hg_inj).trans_eq Subspace.dual_finrank_eq
  exact f.linearEquivOfInjective hf_inj
    ((le_antisymm hle1 hle2).trans Subspace.dual_finrank_eq.symm)

@[simp, grind =] theorem gradedPieceEquivDual_apply {m : ℤ} {ℬ : ℤ → Submodule k B}
    [DirectSum.Decomposition ℬ] [∀ j, FiniteDimensional k (ℬ j)] {form : LinearMap.BilinForm k B}
    (hm : IsGradedBilinFormOfShift m ℬ form) (hnd : form.Nondegenerate) (i : ℤ)
    (x : ℬ i) (y : ℬ (-i - m)) : gradedPieceEquivDual hm hnd i x y = form x.val y.val := rfl

@[simp, grind =] theorem apply_gradedPieceEquivDual_symm {m : ℤ} {ℬ : ℤ → Submodule k B}
    [DirectSum.Decomposition ℬ] [∀ j, FiniteDimensional k (ℬ j)] {form : LinearMap.BilinForm k B}
    (hm : IsGradedBilinFormOfShift m ℬ form) (hnd : form.Nondegenerate) (i : ℤ)
    (φ : Dual k (ℬ (-i - m))) (y : ℬ (-i - m)) :
    form ((gradedPieceEquivDual hm hnd i).symm φ).val y.val = φ y :=
  DFunLike.congr_fun ((gradedPieceEquivDual hm hnd i).apply_symm_apply φ) y
end PieceDuality

section CompletedPairings
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

/-- Homogeneous bidegree-`(i, j)` pairing component `(ℬ i ⊗[R] ℬ j) →ₗ[R] Dual R (B ⊗[R] B)`. -/
def pair2Entry (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B) (i j : ℤ) :
    (ℬ i ⊗[R] ℬ j) →ₗ[R] Dual R (B ⊗[R] B) :=
  TensorProduct.lift <| (LinearMap.mk₂ R dualPairForm
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ mul_left_comm _ _ _)).compl₁₂
      (form ∘ₗ (ℬ i).subtype) (form ∘ₗ (ℬ j).subtype)

@[simp] theorem pair2Entry_tmul (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B)
    (i j : ℤ) (u : ℬ i) (v : ℬ j) (b₁ b₂ : B) :
    pair2Entry ℬ form i j (u ⊗ₜ[R] v) (b₁ ⊗ₜ[R] b₂) = form u.val b₁ * form v.val b₂ := rfl

/-- Homogeneous tridegree-`(i, j, l)` pairing component on `ℬ i ⊗[R] (ℬ j ⊗[R] ℬ l)`. -/
def pair3Entry (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B) (i j l : ℤ) :
    (ℬ i ⊗[R] (ℬ j ⊗[R] ℬ l)) →ₗ[R] Dual R (B ⊗[R] (B ⊗[R] B)) :=
  TensorProduct.lift <| (LinearMap.mk₂ R
    (fun (f : Dual R B) (φ : Dual R (B ⊗[R] B)) ↦
      TensorProduct.lift ((LinearMap.mul R R).compl₁₂ f φ))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ mul_add _ _ _)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ mul_left_comm _ _ _)).compl₁₂
      (form ∘ₗ (ℬ i).subtype) (pair2Entry ℬ form j l)

@[simp] theorem pair3Entry_tmul (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B)
    (i j l : ℤ) (u : ℬ i) (v : ℬ j) (w : ℬ l) (b₁ b₂ b₃ : B) :
    pair3Entry ℬ form i j l (u ⊗ₜ[R] (v ⊗ₜ[R] w)) (b₁ ⊗ₜ[R] (b₂ ⊗ₜ[R] b₃)) =
      form u.val b₁ * (form v.val b₂ * form w.val b₃) := rfl

/-- Binary completed pairing `(·, ·)_2 : CompletedTensor R ℬ ℬ → (B ⊗[R] B) → R`. -/
noncomputable def completedPair2 (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B)
    (t : CompletedTensor R ℬ ℬ) (w : B ⊗[R] B) : R :=
  ∑ᶠ p : ℤ × ℤ, pair2Entry ℬ form p.1 p.2 (t p.1 p.2) w

/-- Ternary completed pairing `(·, ·)_3 : CompletedTripleTensor R ℬ → (B ⊗[R] (B ⊗[R] B)) → R`. -/
noncomputable def completedPair3 (ℬ : ℤ → Submodule R B) (form : LinearMap.BilinForm R B)
    (s : CompletedTripleTensor R ℬ) (w : B ⊗[R] (B ⊗[R] B)) : R :=
  ∑ᶠ p : ℤ × ℤ × ℤ, pair3Entry ℬ form p.1 p.2.1 p.2.2 (s p.1 p.2.1 p.2.2) w

private theorem pair2Entry_eq_zero_of_ne {m : ℤ} {ℬ : ℤ → Submodule R B}
    {form : LinearMap.BilinForm R B} (hm : IsGradedBilinFormOfShift m ℬ form)
    {i j p q : ℤ} {b₁ b₂ : B} (hb₁ : b₁ ∈ ℬ i) (hb₂ : b₂ ∈ ℬ j)
    (hne : (p, q) ≠ (-i - m, -j - m)) (u : ℬ p ⊗[R] ℬ q) :
    pair2Entry ℬ form p q u (b₁ ⊗ₜ[R] b₂) = 0 := by
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    rw [pair2Entry_tmul]; by_cases hp : p = -i - m
    · rw [hm q j y.2 hb₂ (by have : q ≠ -j - m := fun hq ↦ hne (Prod.ext hp hq); omega), mul_zero]
    · rw [hm p i x.2 hb₁ (by omega), zero_mul]
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]

private theorem pair3Entry_eq_zero_of_ne {m : ℤ} {ℬ : ℤ → Submodule R B}
    {form : LinearMap.BilinForm R B} (hm : IsGradedBilinFormOfShift m ℬ form)
    {i j l p q r : ℤ} {b₁ b₂ b₃ : B} (hb₁ : b₁ ∈ ℬ i) (hb₂ : b₂ ∈ ℬ j) (hb₃ : b₃ ∈ ℬ l)
    (hne : (p, q, r) ≠ (-i - m, -j - m, -l - m)) (u : ℬ p ⊗[R] (ℬ q ⊗[R] ℬ r)) :
    pair3Entry ℬ form p q r u (b₁ ⊗ₜ[R] (b₂ ⊗ₜ[R] b₃)) = 0 := by
  induction u using tripleTensor_inductionOn with
  | tmul x y z =>
    rw [pair3Entry_tmul]; by_cases hp : p = -i - m
    · by_cases hq : q = -j - m
      · have hr : r ≠ -l - m := fun hr ↦ hne (by simp [hp, hq, hr])
        rw [hm r l z.2 hb₃ (by omega), mul_zero, mul_zero]
      · rw [hm q j y.2 hb₂ (by omega), zero_mul, mul_zero]
    · rw [hm p i x.2 hb₁ (by omega), zero_mul]
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]

theorem completedPair2_tmul_of_mem {m : ℤ} {ℬ : ℤ → Submodule R B}
    {form : LinearMap.BilinForm R B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (t : CompletedTensor R ℬ ℬ) {i j : ℤ} {b₁ b₂ : B} (hb₁ : b₁ ∈ ℬ i) (hb₂ : b₂ ∈ ℬ j) :
    completedPair2 ℬ form t (b₁ ⊗ₜ[R] b₂) =
      pair2Entry ℬ form (-i - m) (-j - m) (t (-i - m) (-j - m)) (b₁ ⊗ₜ[R] b₂) :=
  finsum_eq_single _ (-i - m, -j - m) fun p hp ↦
    pair2Entry_eq_zero_of_ne hm hb₁ hb₂ hp (t p.1 p.2)

theorem completedPair3_tmul_of_mem {m : ℤ} {ℬ : ℤ → Submodule R B}
    {form : LinearMap.BilinForm R B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (s : CompletedTripleTensor R ℬ) {i j l : ℤ} {b₁ b₂ b₃ : B}
    (hb₁ : b₁ ∈ ℬ i) (hb₂ : b₂ ∈ ℬ j) (hb₃ : b₃ ∈ ℬ l) :
    completedPair3 ℬ form s (b₁ ⊗ₜ[R] (b₂ ⊗ₜ[R] b₃)) =
      pair3Entry ℬ form (-i - m) (-j - m) (-l - m) (s (-i - m) (-j - m) (-l - m))
        (b₁ ⊗ₜ[R] (b₂ ⊗ₜ[R] b₃)) :=
  finsum_eq_single _ (-i - m, -j - m, -l - m) fun p hp ↦
    pair3Entry_eq_zero_of_ne hm hb₁ hb₂ hb₃ hp (s p.1 p.2.1 p.2.2)

section BundledPairings
variable {ℬ : ℤ → Submodule R B} [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm R B}

private theorem exists_finite_single {m : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form) (b : B) :
    ∃ S : Set ℤ, S.Finite ∧ ∀ p ∉ S, ∀ u : ℬ p, form u.val b = 0 := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => exact ⟨∅, Set.finite_empty, fun _ _ _ ↦ map_zero _⟩
  | @homogeneous i x =>
    exact ⟨{-i - m}, Set.finite_singleton _, fun p hp u ↦ hm p i u.2 x.2 (by simp at hp; omega)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, H₁⟩ := ih₁; obtain ⟨S₂, hS₂, H₂⟩ := ih₂
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun p hp u ↦ by
      rw [Set.mem_union, not_or] at hp; rw [map_add, H₁ p hp.1 u, H₂ p hp.2 u, add_zero]⟩

theorem exists_finite_support_pair2 (hgrad : IsGradedBilinForm ℬ form) (w : B ⊗[R] B) :
    ∃ S : Set (ℤ × ℤ), S.Finite ∧
      ∀ p ∉ S, ∀ u : ℬ p.1 ⊗[R] ℬ p.2, pair2Entry ℬ form p.1 p.2 u w = 0 := by
  obtain ⟨m, hm⟩ := hgrad
  induction w using TensorProduct.inductionOn with
  | tmul b₁ b₂ =>
    obtain ⟨S₁, hS₁, H₁⟩ := exists_finite_single hm b₁
    obtain ⟨S₂, hS₂, H₂⟩ := exists_finite_single hm b₂
    refine ⟨S₁ ×ˢ S₂, hS₁.prod hS₂, fun p hp u ↦ ?_⟩
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      rw [pair2Entry_tmul]; by_cases hx : p.1 ∈ S₁
      · rw [H₂ p.2 (fun hy ↦ hp ⟨hx, hy⟩) y, mul_zero]
      · rw [H₁ p.1 hx x, zero_mul]
    | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, H₁⟩ := ih₁; obtain ⟨S₂, hS₂, H₂⟩ := ih₂
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun p hp u ↦ by
      rw [Set.mem_union, not_or] at hp; rw [map_add, H₁ p hp.1 u, H₂ p hp.2 u, add_zero]⟩

theorem exists_finite_support_pair3 (hgrad : IsGradedBilinForm ℬ form)
    (w : B ⊗[R] (B ⊗[R] B)) : ∃ S : Set (ℤ × ℤ × ℤ), S.Finite ∧
      ∀ p ∉ S, ∀ u : ℬ p.1 ⊗[R] (ℬ p.2.1 ⊗[R] ℬ p.2.2),
        pair3Entry ℬ form p.1 p.2.1 p.2.2 u w = 0 := by
  obtain ⟨m, hm⟩ := hgrad
  induction w using tripleTensor_inductionOn with
  | tmul b₁ b₂ b₃ =>
    obtain ⟨S₁, hS₁, H₁⟩ := exists_finite_single hm b₁
    obtain ⟨S₂, hS₂, H₂⟩ := exists_finite_single hm b₂
    obtain ⟨S₃, hS₃, H₃⟩ := exists_finite_single hm b₃
    refine ⟨S₁ ×ˢ (S₂ ×ˢ S₃), hS₁.prod (hS₂.prod hS₃), fun p hp u ↦ ?_⟩
    induction u using tripleTensor_inductionOn with
    | tmul x y z =>
      rw [pair3Entry_tmul]; by_cases hx : p.1 ∈ S₁
      · by_cases hy : p.2.1 ∈ S₂
        · rw [H₃ _ (fun hz ↦ hp ⟨hx, hy, hz⟩) z, mul_zero, mul_zero]
        · rw [H₂ _ hy y, zero_mul, mul_zero]
      · rw [H₁ _ hx x, zero_mul]
    | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, H₁⟩ := ih₁; obtain ⟨S₂, hS₂, H₂⟩ := ih₂
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun p hp u ↦ by
      rw [Set.mem_union, not_or] at hp; rw [map_add, H₁ p hp.1 u, H₂ p hp.2 u, add_zero]⟩

/-- Bilinear `finsum` pairing built from a pointwise finite-support family of bilinear maps. -/
noncomputable def finsumBilinOfSupport {ι : Type*} {M : ι → Type*} {N : Type*}
    [∀ p, AddCommMonoid (M p)] [∀ p, Module R (M p)] [AddCommMonoid N] [Module R N]
    (e : ∀ p : ι, M p →ₗ[R] N →ₗ[R] R)
    (hsupp : ∀ y : N, ∃ S : Set ι, S.Finite ∧ ∀ p ∉ S, ∀ x : M p, e p x y = 0) :
    (∀ p : ι, M p) →ₗ[R] N →ₗ[R] R where
  toFun t :=
    { toFun := fun y ↦ ∑ᶠ p, e p (t p) y
      map_add' := fun y₁ y₂ ↦ by
        obtain ⟨S₁, hS₁, H₁⟩ := hsupp y₁; obtain ⟨S₂, hS₂, H₂⟩ := hsupp y₂
        exact (finsum_congr fun _ ↦ map_add _ _ _).trans <| finsum_add_distrib
          (hS₁.subset fun p hp ↦ by by_contra h; exact hp (H₁ p h _))
          (hS₂.subset fun p hp ↦ by by_contra h; exact hp (H₂ p h _))
      map_smul' := fun r y ↦ by
        obtain ⟨S, hS, H⟩ := hsupp y
        exact (finsum_congr fun _ ↦ map_smul _ r y).trans
          (smul_finsum' r (hS.subset fun p hp ↦ by by_contra h; exact hp (H p h _))).symm }
  map_add' _ _ := LinearMap.ext fun y ↦ by
    obtain ⟨S, hS, H⟩ := hsupp y
    exact (finsum_congr fun _ ↦ by simp only [Pi.add_apply, map_add, LinearMap.add_apply]).trans <|
      finsum_add_distrib (hS.subset fun p hp ↦ by by_contra h; exact hp (H p h _))
        (hS.subset fun p hp ↦ by by_contra h; exact hp (H p h _))
  map_smul' r _ := LinearMap.ext fun y ↦ by
    obtain ⟨S, hS, H⟩ := hsupp y
    exact (finsum_congr fun _ ↦ by simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply]).trans
      (smul_finsum' r (hS.subset fun p hp ↦ by by_contra h; exact hp (H p h _))).symm

/-- Bundled `R`-bilinear version of `completedPair2` when `form` is graded. -/
noncomputable def completedPair2Linear (hgrad : IsGradedBilinForm ℬ form) :
    CompletedTensor R ℬ ℬ →ₗ[R] (B ⊗[R] B) →ₗ[R] R :=
  let F := finsumBilinOfSupport (ι := ℤ × ℤ) (fun p ↦ pair2Entry ℬ form p.1 p.2)
    (exists_finite_support_pair2 hgrad)
  { toFun := fun t ↦ F (fun p ↦ t p.1 p.2)
    map_add' := fun _ _ ↦ F.map_add _ _, map_smul' := fun r _ ↦ F.map_smul r _ }

@[simp, grind =] theorem completedPair2Linear_apply (hgrad : IsGradedBilinForm ℬ form)
    (t : CompletedTensor R ℬ ℬ) (w : B ⊗[R] B) :
    completedPair2Linear hgrad t w = completedPair2 ℬ form t w := rfl

/-- Bundled `R`-bilinear version of `completedPair3` when `form` is graded. -/
noncomputable def completedPair3Linear (hgrad : IsGradedBilinForm ℬ form) :
    CompletedTripleTensor R ℬ →ₗ[R] (B ⊗[R] (B ⊗[R] B)) →ₗ[R] R :=
  let F := finsumBilinOfSupport (ι := ℤ × ℤ × ℤ) (fun p ↦ pair3Entry ℬ form p.1 p.2.1 p.2.2)
    (exists_finite_support_pair3 hgrad)
  { toFun := fun s ↦ F (fun p ↦ s p.1 p.2.1 p.2.2)
    map_add' := fun _ _ ↦ F.map_add _ _, map_smul' := fun r _ ↦ F.map_smul r _ }

@[simp, grind =] theorem completedPair3Linear_apply (hgrad : IsGradedBilinForm ℬ form)
    (s : CompletedTripleTensor R ℬ) (w : B ⊗[R] (B ⊗[R] B)) :
    completedPair3Linear hgrad s w = completedPair3 ℬ form s w := rfl
end BundledPairings
end CompletedPairings

section LeftNondegeneracy
variable {k B : Type*} [Field k] [AddCommGroup B] [Module k B]

private theorem tensor_eq_zero_of_separating {U V Y Z : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {Φ : Y → Dual k U} {Ψ : Z → Dual k V}
    (hΦ : ∀ u : U, (∀ y : Y, Φ y u = 0) → u = 0) (hΨ : ∀ v : V, (∀ z : Z, Ψ z v = 0) → v = 0)
    {w : U ⊗[k] V}
    (hw : ∀ (y : Y) (z : Z), TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Φ y) (Ψ z)) w = 0) :
    w = 0 := by
  let evL (f : Dual k U) : U ⊗[k] V →ₗ[k] V := (TensorProduct.lid k V).toLinearMap ∘ₗ f.rTensor V
  let evR (g : Dual k V) : U ⊗[k] V →ₗ[k] U := (TensorProduct.rid k U).toLinearMap ∘ₗ g.lTensor U
  have hR (f : Dual k U) (g : Dual k V) (t : U ⊗[k] V) :
      f (evR g t) = TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f g) t := by
    induction t using TensorProduct.inductionOn <;> simp_all [evR, mul_comm]
  have hL (f : Dual k U) (g : Dual k V) (t : U ⊗[k] V) :
      g (evL f t) = TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f g) t := by
    induction t using TensorProduct.inductionOn <;> simp_all [evL]
  have hevL (f : Dual k U) : evL f w = 0 :=
    hΨ (evL f w) fun z ↦ by
      rw [hL, ← hR, hΦ (evR (Ψ z) w) (fun y ↦ by rw [hR, hw]), map_zero]
  let bU := Module.Free.chooseBasis k U; let bV := Module.Free.chooseBasis k V
  apply (bU.tensorProduct bV).repr.injective; rw [map_zero]; ext ⟨α, β⟩
  have hcoord (t : U ⊗[k] V) : ((bU.tensorProduct bV).repr t) (α, β) =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (bU.coord α) (bV.coord β)) t := by
    induction t using TensorProduct.inductionOn <;>
      simp_all [Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.coord_apply, mul_comm]
  rw [Finsupp.zero_apply, hcoord, ← hL, hevL, map_zero]

private theorem entry_eq_zero_of_pair2_zero {m p q : ℤ} {ℬ : ℤ → Submodule k B}
    [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm k B}
    (hm : IsGradedBilinFormOfShift m ℬ form) (hnd : form.Nondegenerate)
    {t : CompletedTensor k ℬ ℬ}
    (h0 : ∀ (y₁ : ℬ (-p - m)) (y₂ : ℬ (-q - m)),
      completedPair2 ℬ form t (y₁.val ⊗ₜ[k] y₂.val) = 0) : t p q = 0 := by
  let Φ (r : ℤ) (y : ℬ (-r - m)) : Dual k (ℬ r) := form.flip y.val ∘ₗ (ℬ r).subtype
  refine tensor_eq_zero_of_separating (Φ := Φ p) (Ψ := Φ q)
    (fun (u : ℬ p) hu ↦
      Subtype.ext <| eq_zero_of_graded_bilin_eq_zero hm hnd u.2 fun y hy ↦ hu ⟨y, hy⟩)
    (fun (v : ℬ q) hv ↦
      Subtype.ext <| eq_zero_of_graded_bilin_eq_zero hm hnd v.2 fun y hy ↦ hv ⟨y, hy⟩)
    fun y₁ y₂ ↦ ?_
  have hy := h0 y₁ y₂; rw [completedPair2_tmul_of_mem hm _ y₁.2 y₂.2] at hy
  revert hy; rw [show -(-p - m) - m = p by omega, show -(-q - m) - m = q by omega]; intro hy
  have heq (w : ℬ p ⊗[k] ℬ q) :
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Φ p y₁) (Φ q y₂)) w =
        pair2Entry ℬ form p q w (y₁.val ⊗ₜ[k] y₂.val) := by
    induction w using TensorProduct.inductionOn <;> simp_all [Φ]
  rw [heq, hy]

/-- Left nondegeneracy of `completedPair2` on homogeneous pure tensors. -/
theorem eq_of_completedPair2_eq {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm k B} (hnd : form.Nondegenerate) (hgrad : IsGradedBilinForm ℬ form)
    {t₁ t₂ : CompletedTensor k ℬ ℬ}
    (h : ∀ (i j : ℤ) {b₁ b₂ : B}, b₁ ∈ ℬ i → b₂ ∈ ℬ j →
      completedPair2 ℬ form t₁ (b₁ ⊗ₜ[k] b₂) = completedPair2 ℬ form t₂ (b₁ ⊗ₜ[k] b₂)) :
    t₁ = t₂ := by
  obtain ⟨m, hm⟩ := hgrad
  have hg : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  funext p q; rw [← sub_eq_zero]
  exact entry_eq_zero_of_pair2_zero hm hnd (t := t₁ - t₂) fun y₁ y₂ ↦ by
    rw [← completedPair2Linear_apply hg, map_sub, LinearMap.sub_apply,
      completedPair2Linear_apply, completedPair2Linear_apply, h _ _ y₁.2 y₂.2, sub_self]

/-- Left nondegeneracy of `completedPair3` on homogeneous pure tensors. -/
theorem eq_of_completedPair3_eq {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    {form : LinearMap.BilinForm k B} (hnd : form.Nondegenerate) (hgrad : IsGradedBilinForm ℬ form)
    {s₁ s₂ : CompletedTripleTensor k ℬ}
    (h : ∀ (i j l : ℤ) {b₁ b₂ b₃ : B}, b₁ ∈ ℬ i → b₂ ∈ ℬ j → b₃ ∈ ℬ l →
      completedPair3 ℬ form s₁ (b₁ ⊗ₜ[k] (b₂ ⊗ₜ[k] b₃)) =
        completedPair3 ℬ form s₂ (b₁ ⊗ₜ[k] (b₂ ⊗ₜ[k] b₃))) :
    s₁ = s₂ := by
  obtain ⟨m, hm⟩ := hgrad; funext p q r; rw [← sub_eq_zero]
  let Φ (d : ℤ) (y : ℬ (-d - m)) : Dual k (ℬ d) := form.flip y.val ∘ₗ (ℬ d).subtype
  have hsep (d : ℤ) (u : ℬ d) (hu : ∀ y : ℬ (-d - m), Φ d y u = 0) : u = 0 := Subtype.ext <|
    eq_zero_of_graded_bilin_eq_zero hm hnd u.2 fun y hy ↦ hu ⟨y, hy⟩
  let Ψ : ℬ (-q - m) × ℬ (-r - m) → Dual k (ℬ q ⊗[k] ℬ r) :=
    fun ⟨y₂, y₃⟩ ↦ TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Φ q y₂) (Φ r y₃))
  refine tensor_eq_zero_of_separating (Φ := Φ p) (Ψ := Ψ) (hsep p)
    (fun v hv ↦ tensor_eq_zero_of_separating (Φ := Φ q) (Ψ := Φ r) (hsep q) (hsep r)
      fun y₂ y₃ ↦ hv (y₂, y₃))
    fun y₁ ⟨y₂, y₃⟩ ↦ ?_
  have h0 := sub_eq_zero.mpr (h (-p - m) (-q - m) (-r - m) y₁.2 y₂.2 y₃.2)
  rw [completedPair3_tmul_of_mem hm _ y₁.2 y₂.2 y₃.2,
    completedPair3_tmul_of_mem hm _ y₁.2 y₂.2 y₃.2] at h0
  revert h0; rw [show -(-p - m) - m = p by omega, show -(-q - m) - m = q by omega,
    show -(-r - m) - m = r by omega]; intro h0
  have heq (w : ℬ p ⊗[k] (ℬ q ⊗[k] ℬ r)) :
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (Φ p y₁) (Ψ (y₂, y₃))) w =
        pair3Entry ℬ form p q r w (y₁.val ⊗ₜ[k] (y₂.val ⊗ₜ[k] y₃.val)) := by
    induction w using tripleTensor_inductionOn <;> simp_all [Φ, Ψ]
  rw [heq, map_sub, LinearMap.sub_apply, h0]
end LeftNondegeneracy

/-! ### 2. Concrete Quadratic Right Novikov Algebras -/

section LaurentQuadraticRightNovikov
section LaurentDefs
variable (R : Type*) [CommRing R]

/-- Symmetric nondegenerate bilinear form `(p, q) ↦ (p * q).coeff (-1)` on `R[T;T⁻¹]`. -/
noncomputable def laurentBilinForm : LinearMap.BilinForm R R[T;T⁻¹] :=
  LinearMap.compr₂ (LinearMap.mul R R[T;T⁻¹]) (laurentCoeffLinear R (-1))

/-- Transport of `laurentBilinForm R` to `LaurentRightNovikov R`. -/
noncomputable def laurentRightNovikovBilinForm : LinearMap.BilinForm R (LaurentRightNovikov R) :=
  (laurentBilinForm R).compl₁₂ (toLaurentRightNovikov R).toLinearMap
    (toLaurentRightNovikov R).toLinearMap
end LaurentDefs

section LaurentProps
variable (R : Type*) [CommRing R]

@[grind =] theorem laurentBilinForm_apply (p q : R[T;T⁻¹]) :
    laurentBilinForm R p q = (p * q).coeff (-1) := rfl

@[simp, grind =] theorem laurentBilinForm_T (i j : ℤ) :
    laurentBilinForm R (LaurentPolynomial.T i) (LaurentPolynomial.T j) =
      if i + j + 1 = 0 then 1 else 0 := by
  rw [laurentBilinForm_apply, ← LaurentPolynomial.T_add, LaurentPolynomial.T_apply]
  have heq : (i + j = -1) ↔ (i + j + 1 = 0) := by omega
  simp only [heq]

@[grind =] theorem laurentRightNovikovBilinForm_apply (x y : LaurentRightNovikov R) :
    laurentRightNovikovBilinForm R x y = laurentBilinForm R x.val y.val := rfl

@[simp, grind =] theorem laurentRightNovikovBilinForm_T (i j : ℤ) :
    laurentRightNovikovBilinForm R (LaurentRightNovikov.T R i) (LaurentRightNovikov.T R j) =
      if i + j + 1 = 0 then 1 else 0 := laurentBilinForm_T R i j

/-- `laurentRightNovikovBilinForm R` is graded of shift `3` on `laurentRightNovikovGrading R`. -/
theorem isGradedBilinFormOfShift_laurentRightNovikov :
    IsGradedBilinFormOfShift 3 (laurentRightNovikovGrading R)
      (laurentRightNovikovBilinForm R) := by
  rintro i j _ _ ⟨r, rfl⟩ ⟨s, rfl⟩ hij
  change laurentRightNovikovBilinForm R (r • LaurentRightNovikov.T R (i + 1))
    (s • LaurentRightNovikov.T R (j + 1)) = 0
  rw [LinearMap.map_smul₂, map_smul, laurentRightNovikovBilinForm_T]
  simp [show (i + 1) + (j + 1) + 1 ≠ 0 by omega]

/-- `laurentRightNovikovBilinForm R` is symmetric over any commutative ring `R`. -/
theorem isSymm_laurentRightNovikovBilinForm :
    (laurentRightNovikovBilinForm R).IsSymm :=
  ⟨fun x y ↦ by simp [laurentRightNovikovBilinForm_apply, laurentBilinForm_apply,
    mul_comm x.val y.val]⟩

/-- `laurentRightNovikovBilinForm R` is nondegenerate over any commutative ring `R`. -/
theorem nondegenerate_laurentRightNovikovBilinForm :
    (laurentRightNovikovBilinForm R).Nondegenerate := by
  have hleft : (laurentBilinForm R).SeparatingLeft := fun p hp ↦ by
    ext i; have hi := hp (LaurentPolynomial.T (-1 - i))
    have hcoeff (q : R[T;T⁻¹]) : (q * LaurentPolynomial.T (-1 - i)).coeff (-1) = q.coeff i := by
      induction q using DirectSum.Decomposition.inductionOn (laurentGrading R) with
      | zero => simp
      | @homogeneous d u =>
        obtain ⟨r, rfl⟩ := (laurentGradingEquiv R d).surjective u
        rw [val_laurentGradingEquiv, smul_mul_assoc, ← LaurentPolynomial.T_add,
          ← laurentCoeffLinear_apply R, ← laurentCoeffLinear_apply R, map_smul, map_smul,
          laurentCoeffLinear_apply, laurentCoeffLinear_apply, LaurentPolynomial.T_apply,
          LaurentPolynomial.T_apply]
        simp [show (d + 1 + (-1 - i) = -1) ↔ (d + 1 = i) by omega]
      | add _ _ ih₁ ih₂ =>
        rw [add_mul, ← laurentCoeffLinear_apply R, ← laurentCoeffLinear_apply R, map_add, map_add,
          laurentCoeffLinear_apply, laurentCoeffLinear_apply, laurentCoeffLinear_apply,
          laurentCoeffLinear_apply, ih₁, ih₂]
    simpa [laurentBilinForm_apply, hcoeff p] using hi
  have hcongr : laurentRightNovikovBilinForm R =
      LinearMap.BilinForm.congr (ofLaurentRightNovikov R) (laurentBilinForm R) := by ext; rfl
  rw [hcongr]
  exact LinearMap.BilinForm.Nondegenerate.congr (ofLaurentRightNovikov R)
    ⟨hleft, fun q hq ↦ hleft q fun p ↦ by rw [laurentBilinForm_apply, mul_comm, ← hq p]; rfl⟩

/-- `(LaurentRightNovikov R, laurentRightNovikovGrading R, laurentRightNovikovBilinForm R)` is a
quadratic `ℤ`-graded right Novikov `R`-algebra. -/
theorem isQuadraticGradedRightNovikov_laurentRightNovikov :
    IsQuadraticGradedRightNovikov (laurentRightNovikovGrading R)
      (laurentRightNovikovBilinForm R) := by
  refine ⟨⟨isSymm_laurentRightNovikovBilinForm R, nondegenerate_laurentRightNovikovBilinForm R, ?_⟩,
    3, isGradedBilinFormOfShift_laurentRightNovikov R⟩
  have hinv_T (i j l : ℤ) :
      laurentRightNovikovBilinForm R (LaurentRightNovikov.T R i * LaurentRightNovikov.T R j)
        (LaurentRightNovikov.T R l) =
      -laurentRightNovikovBilinForm R (LaurentRightNovikov.T R i)
        (LaurentRightNovikov.T R j * LaurentRightNovikov.T R l +
          LaurentRightNovikov.T R l * LaurentRightNovikov.T R j) := by
    rw [LaurentRightNovikov.T_mul_T, LaurentRightNovikov.T_mul_T, LaurentRightNovikov.T_mul_T,
      ← Int.cast_smul_eq_zsmul R i, ← Int.cast_smul_eq_zsmul R j, ← Int.cast_smul_eq_zsmul R l,
      LinearMap.map_smul₂, map_add, map_smul, map_smul, laurentRightNovikovBilinForm_T,
      laurentRightNovikovBilinForm_T, laurentRightNovikovBilinForm_T]
    by_cases hsum : i + j + l = 0
    · simp only [show i + j - 1 + l + 1 = 0 by omega, show i + (j + l - 1) + 1 = 0 by omega,
        show i + (l + j - 1) + 1 = 0 by omega, ↓reduceIte, smul_eq_mul, mul_one]
      obtain rfl : l = -i - j := by omega
      push_cast; ring
    · simp [show i + j - 1 + l + 1 ≠ 0 by omega, show i + (j + l - 1) + 1 ≠ 0 by omega,
        show i + (l + j - 1) + 1 ≠ 0 by omega]
  intro x y z; let e := ofLaurentRightNovikov R
  obtain ⟨px, rfl⟩ := e.surjective x; obtain ⟨py, rfl⟩ := e.surjective y
  obtain ⟨pz, rfl⟩ := e.surjective z
  let L : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R :=
    { toFun := fun p ↦
        { toFun := fun q ↦
            { toFun := fun r ↦ laurentRightNovikovBilinForm R (e p * e q) (e r) +
                laurentRightNovikovBilinForm R (e p) (e q * e r + e r * e q)
              map_add' := fun _ _ ↦ by simp [mul_add, add_mul]; abel
              map_smul' := fun _ _ ↦ by simp [mul_smul_comm, smul_mul_assoc, mul_add] }
          map_add' := fun _ _ ↦ by ext; simp [mul_add, add_mul]; abel
          map_smul' := fun _ _ ↦ by ext; simp [mul_smul_comm, smul_mul_assoc, mul_add] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]; abel
      map_smul' := fun _ _ ↦ by ext; simp [smul_mul_assoc, mul_add] }
  have hL : L = 0 := laurent_lhom_ext fun i ↦ laurent_lhom_ext fun j ↦ laurent_lhom_ext fun l ↦
    add_eq_zero_iff_eq_neg.mpr (hinv_T i j l)
  exact eq_neg_of_add_eq_zero_left
    (DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hL px) py) pz)
end LaurentProps
end LaurentQuadraticRightNovikov

/-- Two-dimensional quadratic right Novikov carrier `R · x ⊕ R · y`. -/
@[ext] structure TwoDimQuadRightNovikov (R : Type*) where
  /-- Coordinate along `x`. -/
  xCoord : R
  /-- Coordinate along `y`. -/
  yCoord : R

namespace TwoDimQuadRightNovikov
section BasicOps
variable {R S : Type*}
instance [Zero R] : Zero (TwoDimQuadRightNovikov R) := ⟨⟨0, 0⟩⟩
instance [Add R] : Add (TwoDimQuadRightNovikov R) :=
  ⟨fun u v ↦ ⟨u.xCoord + v.xCoord, u.yCoord + v.yCoord⟩⟩
instance [Neg R] : Neg (TwoDimQuadRightNovikov R) := ⟨fun u ↦ ⟨-u.xCoord, -u.yCoord⟩⟩
instance [Sub R] : Sub (TwoDimQuadRightNovikov R) :=
  ⟨fun u v ↦ ⟨u.xCoord - v.xCoord, u.yCoord - v.yCoord⟩⟩
instance [SMul S R] : SMul S (TwoDimQuadRightNovikov R) := ⟨fun s u ↦ ⟨s • u.xCoord, s • u.yCoord⟩⟩
@[simp] theorem zero_xCoord [Zero R] : (0 : TwoDimQuadRightNovikov R).xCoord = 0 := rfl
@[simp] theorem zero_yCoord [Zero R] : (0 : TwoDimQuadRightNovikov R).yCoord = 0 := rfl
@[simp] theorem add_xCoord [Add R] (u v : TwoDimQuadRightNovikov R) :
    (u + v).xCoord = u.xCoord + v.xCoord := rfl
@[simp] theorem add_yCoord [Add R] (u v : TwoDimQuadRightNovikov R) :
    (u + v).yCoord = u.yCoord + v.yCoord := rfl
@[simp] theorem neg_xCoord [Neg R] (u : TwoDimQuadRightNovikov R) : (-u).xCoord = -u.xCoord := rfl
@[simp] theorem neg_yCoord [Neg R] (u : TwoDimQuadRightNovikov R) : (-u).yCoord = -u.yCoord := rfl
@[simp] theorem sub_xCoord [Sub R] (u v : TwoDimQuadRightNovikov R) :
    (u - v).xCoord = u.xCoord - v.xCoord := rfl
@[simp] theorem sub_yCoord [Sub R] (u v : TwoDimQuadRightNovikov R) :
    (u - v).yCoord = u.yCoord - v.yCoord := rfl
@[simp] theorem smul_xCoord [SMul S R] (s : S) (u : TwoDimQuadRightNovikov R) :
    (s • u).xCoord = s • u.xCoord := rfl
@[simp] theorem smul_yCoord [SMul S R] (s : S) (u : TwoDimQuadRightNovikov R) :
    (s • u).yCoord = s • u.yCoord := rfl
end BasicOps

section RingAndAlgebra
variable {R : Type*} [CommRing R]
instance : AddCommGroup (TwoDimQuadRightNovikov R) :=
  Function.Injective.addCommGroup (fun u : TwoDimQuadRightNovikov R ↦ (u.xCoord, u.yCoord))
    (fun _ _ h ↦ TwoDimQuadRightNovikov.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module R (TwoDimQuadRightNovikov R) :=
  Function.Injective.module R
    ⟨⟨fun u : TwoDimQuadRightNovikov R ↦ (u.xCoord, u.yCoord), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TwoDimQuadRightNovikov.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun _ _ ↦ rfl)
instance : Mul (TwoDimQuadRightNovikov R) :=
  ⟨fun u v ↦ ⟨-2 * u.xCoord * v.yCoord + u.yCoord * v.xCoord, u.yCoord * v.yCoord⟩⟩
@[simp] theorem mul_xCoord (u v : TwoDimQuadRightNovikov R) :
    (u * v).xCoord = -2 * u.xCoord * v.yCoord + u.yCoord * v.xCoord := rfl
@[simp] theorem mul_yCoord (u v : TwoDimQuadRightNovikov R) :
    (u * v).yCoord = u.yCoord * v.yCoord := rfl
instance : NonUnitalNonAssocRing (TwoDimQuadRightNovikov R) where
  __ := (inferInstance : AddCommGroup (TwoDimQuadRightNovikov R))
  left_distrib _ _ _ := TwoDimQuadRightNovikov.ext (by simp; ring) (by simp; ring)
  right_distrib _ _ _ := TwoDimQuadRightNovikov.ext (by simp; ring) (by simp; ring)
  zero_mul _ := TwoDimQuadRightNovikov.ext (by simp) (by simp)
  mul_zero _ := TwoDimQuadRightNovikov.ext (by simp) (by simp)
instance : RightPreLieRing (TwoDimQuadRightNovikov R) where
  assoc_symm' _ _ _ :=
    TwoDimQuadRightNovikov.ext (by simp [associator_apply]; ring) (by simp [associator_apply]; ring)
/-- `TwoDimQuadRightNovikov R` is a `RightNovikovRing`. -/
instance : RightNovikovRing (TwoDimQuadRightNovikov R) where
  mul_left_comm' _ _ _ := TwoDimQuadRightNovikov.ext (by simp; ring) (by simp; ring)
instance : IsScalarTower R (TwoDimQuadRightNovikov R) (TwoDimQuadRightNovikov R) :=
  ⟨fun _ _ _ ↦ TwoDimQuadRightNovikov.ext (by simp; ring) (by simp; ring)⟩
instance : SMulCommClass R (TwoDimQuadRightNovikov R) (TwoDimQuadRightNovikov R) :=
  ⟨fun _ _ _ ↦ TwoDimQuadRightNovikov.ext (by simp; ring) (by simp; ring)⟩
instance : RightPreLieAlgebra R (TwoDimQuadRightNovikov R) where
instance : RightNovikovAlgebra R (TwoDimQuadRightNovikov R) where

section ExplicitR
variable (R)
/-- First basis element `x = (1, 0)` of `TwoDimQuadRightNovikov R`. -/
def xBasis : TwoDimQuadRightNovikov R := ⟨1, 0⟩
/-- Second basis element `y = (0, 1)` of `TwoDimQuadRightNovikov R`. -/
def yBasis : TwoDimQuadRightNovikov R := ⟨0, 1⟩
/-- Standard two-element `R`-basis `{x, y}` of `TwoDimQuadRightNovikov R`. -/
noncomputable def basis : Module.Basis (Fin 2) R (TwoDimQuadRightNovikov R) :=
  (Pi.basisFun R (Fin 2)).map
    { toFun := fun f ↦ ⟨f 0, f 1⟩, invFun := fun u ↦ ![u.xCoord, u.yCoord]
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end ExplicitR

@[simp] theorem xBasis_xCoord : (xBasis R).xCoord = 1 := rfl
@[simp] theorem xBasis_yCoord : (xBasis R).yCoord = 0 := rfl
@[simp] theorem yBasis_xCoord : (yBasis R).xCoord = 0 := rfl
@[simp] theorem yBasis_yCoord : (yBasis R).yCoord = 1 := rfl
@[simp] theorem xBasis_mul_xBasis : xBasis R * xBasis R = 0 := by ext <;> simp
@[simp] theorem xBasis_mul_yBasis : xBasis R * yBasis R = (-2 : R) • xBasis R := by ext <;> simp
@[simp] theorem yBasis_mul_xBasis : yBasis R * xBasis R = xBasis R := by ext <;> simp
@[simp] theorem yBasis_mul_yBasis : yBasis R * yBasis R = yBasis R := by ext <;> simp
instance : Module.Free R (TwoDimQuadRightNovikov R) := Module.Free.of_basis (basis R)
instance : Module.Finite R (TwoDimQuadRightNovikov R) := Module.Finite.of_basis (basis R)
theorem finrank_eq_two [StrongRankCondition R] :
    Module.finrank R (TwoDimQuadRightNovikov R) = 2 := by
  rw [Module.finrank_eq_card_basis (basis R), Fintype.card_fin]
end RingAndAlgebra
end TwoDimQuadRightNovikov

section TwoDimQuadForm
variable (R : Type*) [CommRing R]

/-- Hyperbolic symmetric bilinear form `(u, v) = u_x v_y + u_y v_x` on `TwoDimQuadRightNovikov
R`. -/
def twoDimQuadBilinForm : LinearMap.BilinForm R (TwoDimQuadRightNovikov R) :=
  LinearMap.mk₂ R (fun u v ↦ u.xCoord * v.yCoord + u.yCoord * v.xCoord)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem twoDimQuadBilinForm_apply (u v : TwoDimQuadRightNovikov R) :
    twoDimQuadBilinForm R u v = u.xCoord * v.yCoord + u.yCoord * v.xCoord := rfl

/-- `(TwoDimQuadRightNovikov R, twoDimQuadBilinForm R)` is a quadratic right Novikov `R`-algebra
over every commutative ring `R`. -/
theorem isQuadraticRightNovikov_twoDimQuadBilinForm :
    IsQuadraticRightNovikov (twoDimQuadBilinForm R) := by
  have hsymm : (twoDimQuadBilinForm R).IsSymm := ⟨fun u v ↦ by simp; ring⟩
  have hleft : (twoDimQuadBilinForm R).SeparatingLeft := fun u hu ↦ by
    have hx := hu (TwoDimQuadRightNovikov.yBasis R); have hy := hu (TwoDimQuadRightNovikov.xBasis R)
    exact TwoDimQuadRightNovikov.ext (by simpa using hx) (by simpa using hy)
  exact ⟨hsymm, ⟨hleft, fun v hv ↦ hleft v fun u ↦ (hsymm.eq v u).trans (hv u)⟩,
    fun _ _ _ ↦ by simp; ring⟩
end TwoDimQuadForm

/-! ### 3. Dual Completed Right Novikov Coproduct -/

section DualCompletedCoproduct
section GeneralDualCoproduct
variable {k B : Type*} [Field k] [RightNovikovRing B] [RightNovikovAlgebra k B]

/-- Lift a `B`-indexed family of bilinear forms `(x, y, z) ↦ φ x y z` to a linear map
`B →ₗ[k] CompletedTensor k ℬ ℬ` characterized by `(F x, y ⊗ₜ z)_2 = φ x y z`. -/
noncomputable def liftByCompletedPair2 (ℬ : ℤ → Submodule k B) [DirectSum.Decomposition ℬ]
    [∀ i, FiniteDimensional k (ℬ i)] (form : LinearMap.BilinForm k B)
    (hnd : form.Nondegenerate) (hgrad : IsGradedBilinForm ℬ form)
    (φ : B →ₗ[k] B →ₗ[k] B →ₗ[k] k) : B →ₗ[k] CompletedTensor k ℬ ℬ :=
  let m := hgrad.choose; let hm := hgrad.choose_spec
  LinearMap.pi fun p ↦ LinearMap.pi fun q ↦
    let e2 := TensorProduct.congr (gradedPieceEquivDual hm hnd p)
      (gradedPieceEquivDual hm hnd q) ≪≫ₗ
      TensorProduct.dualDistribEquiv k (ℬ (-p - m)) (ℬ (-q - m))
    let rhs : B →ₗ[k] Dual k (ℬ (-p - m) ⊗[k] ℬ (-q - m)) :=
      { toFun := fun x ↦ TensorProduct.lift
          ((φ x).compl₁₂ (ℬ (-p - m)).subtype (ℬ (-q - m)).subtype)
        map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp }
    e2.symm.toLinearMap ∘ₗ rhs

theorem completedPair2_liftByCompletedPair2 {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]
    [∀ i, FiniteDimensional k (ℬ i)] {form : LinearMap.BilinForm k B}
    (hnd : form.Nondegenerate) (hgrad : IsGradedBilinForm ℬ form)
    (φ : B →ₗ[k] B →ₗ[k] B →ₗ[k] k) (x y z : B) :
    completedPair2 ℬ form (liftByCompletedPair2 ℬ form hnd hgrad φ x) (y ⊗ₜ[k] z) = φ x y z := by
  let m := hgrad.choose
  have hm : IsGradedBilinFormOfShift m ℬ form := hgrad.choose_spec
  have hhom : ∀ (i j : ℤ) {b₁ b₂ : B}, b₁ ∈ ℬ i → b₂ ∈ ℬ j →
      completedPair2 ℬ form (liftByCompletedPair2 ℬ form hnd hgrad φ x) (b₁ ⊗ₜ[k] b₂) =
        φ x b₁ b₂ := fun i j {b₁ b₂} hb₁ hb₂ ↦ by
    rw [completedPair2_tmul_of_mem hm _ hb₁ hb₂]
    set p := -i - m; set q := -j - m
    have hi : i = -p - m := by omega
    have hj : j = -q - m := by omega
    let y₁ : ℬ (-p - m) := ⟨b₁, hi ▸ hb₁⟩; let y₂ : ℬ (-q - m) := ⟨b₂, hj ▸ hb₂⟩
    let e2 := TensorProduct.congr (gradedPieceEquivDual hm hnd p)
      (gradedPieceEquivDual hm hnd q) ≪≫ₗ
      TensorProduct.dualDistribEquiv k (ℬ (-p - m)) (ℬ (-q - m))
    have he2 (w : ℬ p ⊗[k] ℬ q) : pair2Entry ℬ form p q w (b₁ ⊗ₜ[k] b₂) = e2 w (y₁ ⊗ₜ[k] y₂) := by
      induction w using TensorProduct.inductionOn <;>
        simp_all [e2, TensorProduct.congr_tmul, mul_comm, y₁, y₂]
    rw [he2]; exact DFunLike.congr_fun (e2.apply_symm_apply _) (y₁ ⊗ₜ[k] y₂)
  rw [← completedPair2Linear_apply hgrad]
  change completedPair2Linear hgrad (liftByCompletedPair2 ℬ form hnd hgrad φ x) (y ⊗ₜ[k] z) =
    TensorProduct.lift (φ x) (y ⊗ₜ[k] z)
  induction y using DirectSum.Decomposition.inductionOn ℬ with
  | zero => rw [zero_tmul, map_zero, map_zero]
  | @homogeneous i u =>
    induction z using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [tmul_zero, map_zero, map_zero]
    | @homogeneous j v => simpa only [completedPair2Linear_apply, lift.tmul] using hhom i j u.2 v.2
    | add _ _ ih₁ ih₂ => rw [tmul_add, map_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => rw [add_tmul, map_add, map_add, ih₁, ih₂]

/-- Completed coproduct `Δ : B →ₗ[k] CompletedTensor k ℬ ℬ` dual to right Novikov multiplication
under `completedPair2 ℬ form`. -/
noncomputable def dualCompletedCoproduct (ℬ : ℤ → Submodule k B) [DirectSum.Decomposition ℬ]
    [∀ i, FiniteDimensional k (ℬ i)] (form : LinearMap.BilinForm k B)
    (hB : IsQuadraticGradedRightNovikov ℬ form) : B →ₗ[k] CompletedTensor k ℬ ℬ :=
  liftByCompletedPair2 ℬ form hB.1.2.1 hB.2
    { toFun := fun x ↦ LinearMap.compr₂ (LinearMap.mul k B) (form x)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

section SwapPair3
private theorem completedPair3_swap12_of_mem {m : ℤ} {ℬ : ℤ → Submodule k B}
    {form : LinearMap.BilinForm k B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (s : CompletedTripleTensor k ℬ) {i j l : ℤ} {a b c : B}
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form (completedSwap12 k ℬ s) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      completedPair3 ℬ form s (b ⊗ₜ[k] (a ⊗ₜ[k] c)) := by
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedPair3_tmul_of_mem hm _ hb ha hc,
    completedSwap12_apply]
  induction s (-j - m) (-i - m) (-l - m) using tripleTensor_inductionOn <;> simp_all [mul_left_comm]

private theorem completedPair3_swap23_of_mem {m : ℤ} {ℬ : ℤ → Submodule k B}
    {form : LinearMap.BilinForm k B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (s : CompletedTripleTensor k ℬ) {i j l : ℤ} {a b c : B}
    (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    completedPair3 ℬ form (completedSwap23 k ℬ s) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      completedPair3 ℬ form s (a ⊗ₜ[k] (c ⊗ₜ[k] b)) := by
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedPair3_tmul_of_mem hm _ ha hc hb,
    completedSwap23_apply]
  induction s (-i - m) (-l - m) (-j - m) using tripleTensor_inductionOn <;> simp_all [mul_comm]
end SwapPair3

section DualCoproductProps
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable {form : LinearMap.BilinForm k B} (hB : IsQuadraticGradedRightNovikov ℬ form)

/-- Defining pairing identity `(\Delta(x), y ⊗ z)_2 = (x, y ◇ z)`. -/
@[simp, grind =] theorem completedPair2_dualCompletedCoproduct (x y z : B) :
    completedPair2 ℬ form (dualCompletedCoproduct ℬ form hB x) (y ⊗ₜ[k] z) = form x (y * z) :=
  completedPair2_liftByCompletedPair2 hB.1.2.1 hB.2 _ x y z

/-- Uniqueness of `dualCompletedCoproduct` from its homogeneous pairing values. -/
theorem eq_dualCompletedCoproduct_of_completedPair2 {Δ' : B →ₗ[k] CompletedTensor k ℬ ℬ}
    (h : ∀ (x : B) (i j : ℤ) {y z : B}, y ∈ ℬ i → z ∈ ℬ j →
      completedPair2 ℬ form (Δ' x) (y ⊗ₜ[k] z) = form x (y * z)) :
    Δ' = dualCompletedCoproduct ℬ form hB :=
  LinearMap.ext fun x ↦ eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {_ _} hy hz ↦
    (h x i j hy hz).trans (completedPair2_dualCompletedCoproduct hB x _ _).symm

section GradedMulProps
variable [SetLike.GradedMul ℬ]

theorem dualCompletedCoproduct_eq_zero_of_mem {m d p q : ℤ}
    (hm : IsGradedBilinFormOfShift m ℬ form) {x : B} (hx : x ∈ ℬ d) (hpq : p + q ≠ d - m) :
    dualCompletedCoproduct ℬ form hB x p q = 0 :=
  entry_eq_zero_of_pair2_zero hm hB.1.2.1 fun y₁ y₂ ↦ by
    rw [completedPair2_dualCompletedCoproduct]
    exact hm d _ hx (SetLike.GradedMul.mul_mem y₁.2 y₂.2) (by omega)

/-- `dualCompletedCoproduct ℬ form hB` is row-and-column finite (`IsCompletedCoproduct`). -/
theorem isCompletedCoproduct_dualCompletedCoproduct :
    IsCompletedCoproduct ℬ (dualCompletedCoproduct ℬ form hB) := by
  obtain ⟨m, hm⟩ := hB.2; intro x
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero => rw [map_zero]; exact IsRowColFinite.zero
  | @homogeneous d u =>
    exact ⟨fun q ↦ (Set.finite_singleton (d - m - q)).subset fun p hp ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne
        exact hp (dualCompletedCoproduct_eq_zero_of_mem hB hm u.2 (by omega)),
      fun p ↦ (Set.finite_singleton (d - m - p)).subset fun q hq ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne
        exact hq (dualCompletedCoproduct_eq_zero_of_mem hB hm u.2 (by omega))⟩
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂

private theorem completedPair3_coassocLeft_dual {m : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (x : B) {i j l : ℤ} {a b c : B} (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    let Δ := dualCompletedCoproduct ℬ form hB
    completedPair3 ℬ form (completedCoassocLeft Δ Δ x) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      form x ((a * b) * c) := by
  intro Δ; have hfin := isCompletedCoproduct_dualCompletedCoproduct hB x
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedCoassocLeft_apply]
  set p := -i - m; set q := -j - m; set r := -l - m
  let ev := LinearMap.applyₗ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) ∘ₗ pair3Entry ℬ form p q r
  change ev (∑ᶠ idx : ℤ, _) = _
  rw [map_finsum ev ((hfin.1 r).subset fun idx hidx h0 ↦ hidx (by
    change Δ x idx r = 0 at h0; rw [h0, map_zero, map_zero]))]
  have hterm (idx : ℤ) :
      ev (TensorProduct.assoc k (ℬ p) (ℬ q) (ℬ r)
        (((completedEntry p q ∘ₗ Δ ∘ₗ (ℬ idx).subtype).rTensor (ℬ r)) (Δ x idx r))) =
      pair2Entry ℬ form idx r (Δ x idx r) ((a * b) ⊗ₜ[k] c) := by
    induction Δ x idx r using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [ev, LinearMap.rTensor_tmul, LinearMap.comp_apply, completedEntry_apply,
        Submodule.coe_subtype, LinearMap.applyₗ_apply_apply, pair2Entry_tmul]
      have hval (w : ℬ p ⊗[k] ℬ q) :
          pair3Entry ℬ form p q r (TensorProduct.assoc k (ℬ p) (ℬ q) (ℬ r) (w ⊗ₜ[k] v))
            (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = pair2Entry ℬ form p q w (a ⊗ₜ[k] b) * form v.val c := by
        induction w using TensorProduct.inductionOn <;> simp_all [add_tmul, add_mul, mul_assoc]
      rw [hval, ← completedPair2_tmul_of_mem hm (Δ u.val) ha hb,
        completedPair2_dualCompletedCoproduct]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  simp_rw [hterm]
  rw [finsum_eq_single _ (-(i + j) - m) fun idx hidx ↦
      pair2Entry_eq_zero_of_ne hm (SetLike.GradedMul.mul_mem ha hb) hc
        (fun h ↦ hidx (Prod.ext_iff.mp h).1) _,
    ← completedPair2_tmul_of_mem hm (Δ x) (SetLike.GradedMul.mul_mem ha hb) hc,
    completedPair2_dualCompletedCoproduct]

private theorem completedPair3_coassocRight_dual {m : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (x : B) {i j l : ℤ} {a b c : B} (ha : a ∈ ℬ i) (hb : b ∈ ℬ j) (hc : c ∈ ℬ l) :
    let Δ := dualCompletedCoproduct ℬ form hB
    completedPair3 ℬ form (completedCoassocRight Δ Δ x) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
      form x (a * (b * c)) := by
  intro Δ; have hfin := isCompletedCoproduct_dualCompletedCoproduct hB x
  rw [completedPair3_tmul_of_mem hm _ ha hb hc, completedCoassocRight_apply]
  set p := -i - m; set q := -j - m; set r := -l - m
  let ev := LinearMap.applyₗ (a ⊗ₜ[k] (b ⊗ₜ[k] c)) ∘ₗ pair3Entry ℬ form p q r
  change ev (∑ᶠ idx : ℤ, _) = _
  rw [map_finsum ev ((hfin.2 p).subset fun idx hidx h0 ↦ hidx (by
    change Δ x p idx = 0 at h0; rw [h0, map_zero]))]
  have hterm (idx : ℤ) :
      ev (((completedEntry q r ∘ₗ Δ ∘ₗ (ℬ idx).subtype).lTensor (ℬ p)) (Δ x p idx)) =
      pair2Entry ℬ form p idx (Δ x p idx) (a ⊗ₜ[k] (b * c)) := by
    induction Δ x p idx using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [ev, LinearMap.lTensor_tmul, LinearMap.comp_apply, completedEntry_apply,
        Submodule.coe_subtype, LinearMap.applyₗ_apply_apply, pair2Entry_tmul]
      have hval (w : ℬ q ⊗[k] ℬ r) :
          pair3Entry ℬ form p q r (u ⊗ₜ[k] w) (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
            form u.val a * pair2Entry ℬ form q r w (b ⊗ₜ[k] c) := by
        induction w using TensorProduct.inductionOn <;> simp_all [tmul_add, mul_add]
      rw [hval, ← completedPair2_tmul_of_mem hm (Δ v.val) hb hc,
        completedPair2_dualCompletedCoproduct]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  simp_rw [hterm]
  rw [finsum_eq_single _ (-(j + l) - m) fun idx hidx ↦
      pair2Entry_eq_zero_of_ne hm ha (SetLike.GradedMul.mul_mem hb hc)
        (fun h ↦ hidx (Prod.ext_iff.mp h).2) _,
    ← completedPair2_tmul_of_mem hm (Δ x) ha (SetLike.GradedMul.mul_mem hb hc),
    completedPair2_dualCompletedCoproduct]

/-- For any piece-finite quadratic `ℤ`-graded right Novikov `k`-algebra `(B, ℬ, form)`,
`dualCompletedCoproduct ℬ form hB` makes `(B, Δ)` a completed right Novikov coalgebra. -/
theorem isCompletedRightNovikovCoalgebra_dualCompletedCoproduct :
    IsCompletedRightNovikovCoalgebra ℬ (dualCompletedCoproduct ℬ form hB) := by
  obtain ⟨m, hm⟩ := hB.2
  refine ⟨isCompletedCoproduct_dualCompletedCoproduct hB, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine eq_of_completedPair3_eq hB.1.2.1 hB.2 fun i j l {a b c} ha hb hc ↦ ?_
    rw [← completedPair3Linear_apply hB.2, ← completedPair3Linear_apply hB.2, map_sub, map_sub]
    simp only [LinearMap.sub_apply, completedPair3Linear_apply]
    rw [completedPair3_coassocLeft_dual hB hm x ha hb hc,
      completedPair3_swap23_of_mem hm _ ha hb hc,
      completedPair3_coassocLeft_dual hB hm x ha hc hb,
      completedPair3_coassocRight_dual hB hm x ha hb hc,
      completedPair3_swap23_of_mem hm _ ha hb hc,
      completedPair3_coassocRight_dual hB hm x ha hc hb, ← map_sub, ← map_sub]
    have hassoc := RightPreLieRing.assoc_symm a b c; simp only [associator_apply] at hassoc
    exact congrArg (form x) (sub_eq_zero.mp (by rw [← sub_eq_zero] at hassoc; rw [← hassoc]; abel))
  · refine eq_of_completedPair3_eq hB.1.2.1 hB.2 fun i j l {a b c} ha hb hc ↦ ?_
    rw [completedPair3_coassocRight_dual hB hm x ha hb hc,
      completedPair3_swap12_of_mem hm _ ha hb hc,
      completedPair3_coassocRight_dual hB hm x hb ha hc, RightNovikovRing.mul_left_comm]
end GradedMulProps
end DualCoproductProps
end GeneralDualCoproduct

/-- On `LaurentRightNovikov k`, `dualCompletedCoproduct` coincides with
`laurentRightNovikovCompletedCoproduct k`. -/
theorem dualCompletedCoproduct_laurentRightNovikov (k : Type*) [Field k] :
    dualCompletedCoproduct (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
      (isQuadraticGradedRightNovikov_laurentRightNovikov k) =
      laurentRightNovikovCompletedCoproduct k := by
  symm; refine eq_dualCompletedCoproduct_of_completedPair2 _ fun x i j {_ _} hy hz ↦ ?_
  obtain ⟨r, rfl⟩ := hy; obtain ⟨s, rfl⟩ := hz
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
  have hm := isGradedBilinFormOfShift_laurentRightNovikov k
  have hgrad : IsGradedBilinForm (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k) :=
    ⟨3, hm⟩
  obtain ⟨px, rfl⟩ := (ofLaurentRightNovikov k).surjective x
  let w₀ := (r • LaurentRightNovikov.T k (i + 1)) ⊗ₜ[k] (s • LaurentRightNovikov.T k (j + 1))
  let m₀ := (r • LaurentRightNovikov.T k (i + 1)) * (s • LaurentRightNovikov.T k (j + 1))
  let L : k[T;T⁻¹] →ₗ[k] k :=
    (completedPair2Linear hgrad ∘ₗ laurentRightNovikovCompletedCoproduct k ∘ₗ
      (ofLaurentRightNovikov k).toLinearMap).flip w₀
  let Rmap : k[T;T⁻¹] →ₗ[k] k :=
    (laurentRightNovikovBilinForm k).flip m₀ ∘ₗ (ofLaurentRightNovikov k).toLinearMap
  have hLR : L = Rmap := laurent_lhom_ext fun d ↦ by
    simp only [L, Rmap, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      completedPair2Linear_apply]
    change completedPair2 (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
        (laurentRightNovikovCompletedCoproduct k (LaurentRightNovikov.T k d)) w₀ =
      laurentRightNovikovBilinForm k (LaurentRightNovikov.T k d) m₀
    dsimp only [w₀, m₀]
    rw [completedPair2_tmul_of_mem hm _ (smul_T_succ_mem_laurentRightNovikovGrading r i)
      (smul_T_succ_mem_laurentRightNovikovGrading s j)]
    change pair2Entry _ _ (-i - 3) (-j - 3)
        (TensorProduct.congr (laurentGradingEquivRightNovikov k (-i - 3))
          (laurentGradingEquivRightNovikov k (-j - 3))
          (laurentCompletedCoproduct k (LaurentPolynomial.T d) (-i - 3) (-j - 3))) _ = _
    rw [laurentCompletedCoproduct_T]
    have hpq : (-i - 3 + (-j - 3) = d - 4) ↔ (d + (i + j + 1) + 1 = 0) := by omega
    have hpi : -i - 3 + 1 + (i + 1) + 1 = 0 := by omega
    have hqj : -j - 3 + 1 + (j + 1) + 1 = 0 := by omega
    have hexp : i + 1 + (j + 1) - 1 = i + j + 1 := by omega
    rw [smul_mul_assoc, mul_smul_comm, LaurentRightNovikov.T_mul_T, hexp, map_smul, map_smul,
      map_zsmul, laurentRightNovikovBilinForm_T]
    simp only [hpq]
    split_ifs with h1
    · rw [map_smul, LinearMap.map_smul, LinearMap.smul_apply, TensorProduct.congr_tmul,
        pair2Entry_tmul, val_laurentGradingEquivRightNovikov, val_laurentGradingEquiv, one_smul,
        val_laurentGradingEquivRightNovikov, val_laurentGradingEquiv, one_smul,
        LinearMap.map_smul, LinearMap.map_smul]
      change (-((-i - 3 : ℤ) + 2) : k) •
          ((r * laurentRightNovikovBilinForm k (LaurentRightNovikov.T k (-i - 3 + 1))
              (LaurentRightNovikov.T k (i + 1))) *
            (s * laurentRightNovikovBilinForm k (LaurentRightNovikov.T k (-j - 3 + 1))
              (LaurentRightNovikov.T k (j + 1)))) = r • s • (i + 1 : ℤ) • (1 : k)
      simp only [laurentRightNovikovBilinForm_T, hpi, hqj, ↓reduceIte, smul_eq_mul,
        zsmul_eq_mul]; push_cast; ring
    · rw [map_zero, map_zero, LinearMap.zero_apply, smul_zero, smul_zero, smul_zero]
  exact DFunLike.congr_fun hLR px

/-- Explicit dual coproduct on `TwoDimQuadRightNovikov R`: `x ↦ x ⊗ x`, `y ↦ x ⊗ y - 2(y ⊗ x)`. -/
def twoDimQuadCoproduct (R : Type*) [CommRing R] :
    TwoDimQuadRightNovikov R →ₗ[R] TwoDimQuadRightNovikov R ⊗[R] TwoDimQuadRightNovikov R :=
  let xb := TwoDimQuadRightNovikov.xBasis R; let yb := TwoDimQuadRightNovikov.yBasis R
  { toFun := fun u ↦ u.xCoord • (xb ⊗ₜ[R] xb) +
      u.yCoord • (xb ⊗ₜ[R] yb - (2 : R) • (yb ⊗ₜ[R] xb))
    map_add' := fun _ _ ↦ by simp [add_smul]; abel
    map_smul' := fun _ _ ↦ by simp [smul_add, mul_smul] }

@[simp] theorem twoDimQuadCoproduct_xBasis (R : Type*) [CommRing R] :
    twoDimQuadCoproduct R (TwoDimQuadRightNovikov.xBasis R) =
      TwoDimQuadRightNovikov.xBasis R ⊗ₜ[R] TwoDimQuadRightNovikov.xBasis R := by
  simp [twoDimQuadCoproduct]

@[simp] theorem twoDimQuadCoproduct_yBasis (R : Type*) [CommRing R] :
    twoDimQuadCoproduct R (TwoDimQuadRightNovikov.yBasis R) =
      TwoDimQuadRightNovikov.xBasis R ⊗ₜ[R] TwoDimQuadRightNovikov.yBasis R -
        (2 : R) • (TwoDimQuadRightNovikov.yBasis R ⊗ₜ[R] TwoDimQuadRightNovikov.xBasis R) := by
  simp [twoDimQuadCoproduct]

/-- Under `trivialGrading`, `dualCompletedCoproduct` on `TwoDimQuadRightNovikov k` equals
`trivialCompletedCoproduct (twoDimQuadCoproduct k)`. -/
theorem dualCompletedCoproduct_twoDimQuad (k : Type*) [Field k] :
    dualCompletedCoproduct (trivialGrading k (TwoDimQuadRightNovikov k)) (twoDimQuadBilinForm k)
      ((isQuadraticGradedRightNovikov_trivialGrading_iff _).mpr
        (isQuadraticRightNovikov_twoDimQuadBilinForm k)) =
      trivialCompletedCoproduct (twoDimQuadCoproduct k) := by
  symm; refine eq_dualCompletedCoproduct_of_completedPair2 _ fun u i j {y z} hy hz ↦ ?_
  have hm := isGradedBilinFormOfShift_trivialGrading (twoDimQuadBilinForm k)
  have hgrad : IsGradedBilinForm (trivialGrading k (TwoDimQuadRightNovikov k))
      (twoDimQuadBilinForm k) := ⟨0, hm⟩
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst hi hj; rw [completedPair2_tmul_of_mem hm _ hy hz]
      have h0 : (-0 - 0 : ℤ) = 0 := rfl; rw [h0]
      change pair2Entry _ _ 0 0 (TensorProduct.congr (trivialGradingPieceZeroEquiv k _)
        (trivialGradingPieceZeroEquiv k _) (twoDimQuadCoproduct k u)) (y ⊗ₜ[k] z) = _
      simp only [twoDimQuadCoproduct, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, map_smul,
        TensorProduct.congr_tmul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        pair2Entry_tmul, val_trivialGradingPieceZeroEquiv, twoDimQuadBilinForm_apply,
        TwoDimQuadRightNovikov.xBasis_xCoord, TwoDimQuadRightNovikov.xBasis_yCoord,
        TwoDimQuadRightNovikov.yBasis_xCoord, TwoDimQuadRightNovikov.yBasis_yCoord,
        TwoDimQuadRightNovikov.mul_xCoord, TwoDimQuadRightNovikov.mul_yCoord, smul_eq_mul]
      ring
    · rw [trivialGrading_of_ne k _ hj, Submodule.mem_bot] at hz
      subst hz; rw [tmul_zero, mul_zero, map_zero, ← completedPair2Linear_apply hgrad, map_zero]
  · rw [trivialGrading_of_ne k _ hi, Submodule.mem_bot] at hy
    subst hy; rw [zero_tmul, zero_mul, map_zero, ← completedPair2Linear_apply hgrad, map_zero]
end DualCompletedCoproduct

/-! ### 4. Quadratic Helper Tensors (`\label{bialg-eq1}`–`\label{bialg-eq8}`) -/

section QuadraticHelperTensors
variable {k B : Type*} [Field k] [RightNovikovRing B] [RightNovikovAlgebra k B]

private theorem completedPair2_completedFlip_of_mem {m : ℤ} {ℬ : ℤ → Submodule k B}
    {form : LinearMap.BilinForm k B} (hm : IsGradedBilinFormOfShift m ℬ form)
    (t : CompletedTensor k ℬ ℬ) {i j : ℤ} {e f : B} (he : e ∈ ℬ i) (hf : f ∈ ℬ j) :
    completedPair2 ℬ form (completedFlip k ℬ ℬ t) (e ⊗ₜ[k] f) =
      completedPair2 ℬ form t (f ⊗ₜ[k] e) := by
  rw [completedPair2_tmul_of_mem hm _ he hf, completedPair2_tmul_of_mem hm _ hf he,
    completedFlip_apply]
  induction t (-j - m) (-i - m) using TensorProduct.inductionOn <;> simp_all [mul_comm]

section AdjointPair2
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] {form : LinearMap.BilinForm k B}

private theorem completedPair2_completedMapLeft_adjoint {m : ℤ}
    (hm : IsGradedBilinFormOfShift m ℬ form) {f fStar : B →ₗ[k] B}
    (hadj : ∀ u e : B, form (f u) e = form u (fStar e)) {t : CompletedTensor k ℬ ℬ}
    (ht : IsRowColFinite t) {i j : ℤ} {e d : B} (he : e ∈ ℬ i) (hd : d ∈ ℬ j) :
    completedPair2 ℬ form (completedMapLeft ℬ ℬ ℬ f t) (e ⊗ₜ[k] d) =
      completedPair2 ℬ form t (fStar e ⊗ₜ[k] d) := by
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  rw [completedPair2_tmul_of_mem hm _ he hd, completedMapLeft_apply]
  set p := -i - m; set q := -j - m
  let ev := LinearMap.applyₗ (e ⊗ₜ[k] d) ∘ₗ pair2Entry ℬ form p q
  change ev (∑ᶠ r : ℤ, _) = _
  rw [map_finsum ev ((ht.1 q).subset fun r hr h0 ↦ hr (by rw [h0, map_zero]))]
  have hterm (r : ℤ) : ev (((gradedProj ℬ p ∘ₗ f ∘ₗ (ℬ r).subtype).rTensor (ℬ q)) (t r q)) =
      pair2Entry ℬ form r q (t r q) (fStar e ⊗ₜ[k] d) := by
    induction t r q using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [ev, LinearMap.rTensor_tmul, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.applyₗ_apply_apply, pair2Entry_tmul]
      rw [form_gradedProj_left_of_mem hm (f u.val) he, hadj]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  simp_rw [hterm]
  have hvan {z : B} {S : Set ℤ} (HZ : ∀ r ∉ S, ∀ u : ℬ r, form u.val z = 0)
      {r : ℤ} (hr : r ∉ S) : pair2Entry ℬ form r q (t r q) (z ⊗ₜ[k] d) = 0 := by
    induction t r q using TensorProduct.inductionOn with
    | tmul u _ => rw [pair2Entry_tmul, HZ r hr u, zero_mul]
    | add _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  have hfull (z : B) : (∑ᶠ r : ℤ, pair2Entry ℬ form r q (t r q) (z ⊗ₜ[k] d)) =
      completedPair2 ℬ form t (z ⊗ₜ[k] d) := by
    induction z using DirectSum.Decomposition.inductionOn ℬ with
    | zero =>
      rw [zero_tmul, ← completedPair2Linear_apply hgrad, map_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun _ ↦ map_zero _
    | @homogeneous s w =>
      rw [completedPair2_tmul_of_mem hm _ w.2 hd]
      exact finsum_eq_single _ (-s - m) fun r hr ↦
        pair2Entry_eq_zero_of_ne hm w.2 hd (fun h ↦ hr (Prod.ext_iff.mp h).1) _
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨S₁, hS₁, H₁⟩ := exists_finite_single hm z₁
      obtain ⟨S₂, hS₂, H₂⟩ := exists_finite_single hm z₂
      have hf₁ : Function.HasFiniteSupport
          (fun r : ℤ ↦ pair2Entry ℬ form r q (t r q) (z₁ ⊗ₜ[k] d)) :=
        hS₁.subset fun r hr ↦ by by_contra h0; exact hr (hvan H₁ h0)
      have hf₂ : Function.HasFiniteSupport
          (fun r : ℤ ↦ pair2Entry ℬ form r q (t r q) (z₂ ⊗ₜ[k] d)) :=
        hS₂.subset fun r hr ↦ by by_contra h0; exact hr (hvan H₂ h0)
      simp_rw [add_tmul, map_add]
      rw [finsum_add_distrib hf₁ hf₂, ih₁, ih₂, ← completedPair2Linear_apply hgrad,
        ← completedPair2Linear_apply hgrad, ← completedPair2Linear_apply hgrad, ← map_add]
  exact hfull (fStar e)

private theorem completedPair2_completedFlip {m : ℤ} (hm : IsGradedBilinFormOfShift m ℬ form)
    (t : CompletedTensor k ℬ ℬ) (w : B ⊗[k] B) :
    completedPair2 ℬ form (completedFlip k ℬ ℬ t) w =
      completedPair2 ℬ form t (TensorProduct.comm k B B w) := by
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  rw [← completedPair2Linear_apply hgrad, ← completedPair2Linear_apply hgrad]
  change completedPair2Linear hgrad (completedFlip k ℬ ℬ t) w =
    (completedPair2Linear hgrad t ∘ₗ (TensorProduct.comm k B B).toLinearMap) w
  induction w using TensorProduct.inductionOn with
  | tmul e d =>
    induction e using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [zero_tmul, map_zero, map_zero]
    | @homogeneous i u =>
      induction d using DirectSum.Decomposition.inductionOn ℬ with
      | zero => rw [tmul_zero, map_zero, map_zero]
      | @homogeneous j v =>
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, completedPair2Linear_apply,
          TensorProduct.comm_tmul] using completedPair2_completedFlip_of_mem hm t u.2 v.2
      | add _ _ ih₁ ih₂ => rw [tmul_add, map_add, map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => rw [add_tmul, map_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

private theorem completedPair2_completedMapRight_adjoint {m : ℤ}
    (hm : IsGradedBilinFormOfShift m ℬ form) {f fStar : B →ₗ[k] B}
    (hadj : ∀ u e : B, form (f u) e = form u (fStar e)) {t : CompletedTensor k ℬ ℬ}
    (ht : IsRowColFinite t) {i j : ℤ} {e d : B} (he : e ∈ ℬ i) (hd : d ∈ ℬ j) :
    completedPair2 ℬ form (completedMapRight ℬ ℬ ℬ f t) (e ⊗ₜ[k] d) =
      completedPair2 ℬ form t (e ⊗ₜ[k] fStar d) := by
  have hcomm : e ⊗ₜ[k] d = TensorProduct.comm k B B (d ⊗ₜ[k] e) := rfl
  rw [hcomm, ← completedPair2_completedFlip hm, completedFlip_completedMapRight,
    completedPair2_completedMapLeft_adjoint hm hadj ht.completedFlip hd he,
    completedPair2_completedFlip hm, TensorProduct.comm_tmul]
end AdjointPair2

section HelperDefs
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable {form : LinearMap.BilinForm k B} (hB : IsQuadraticGradedRightNovikov ℬ form)

/-- First quadratic helper tensor `G(x, y) ∈ CompletedTensor k ℬ ℬ` characterized by
`(G(x, y), e ⊗ₜ f)_2 = form y ((x * f) * e + x * (e * f)) = -form f (x * (y * e))`. -/
noncomputable def quadHelperG (x : B) : B →ₗ[k] CompletedTensor k ℬ ℬ :=
  liftByCompletedPair2 ℬ form hB.1.2.1 hB.2
    { toFun := fun y ↦
        { toFun := fun e ↦ -(form.flip (x * (y * e)))
          map_add' := fun _ _ ↦ by ext; simp [mul_add]; abel
          map_smul' := fun _ _ ↦ by ext; simp [mul_smul_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul, mul_add]; abel
      map_smul' := fun _ _ ↦ by ext; simp [smul_mul_assoc, mul_smul_comm] }

/-- Second quadratic helper tensor `K(x, y) ∈ CompletedTensor k ℬ ℬ` characterized by
`(K(x, y), e ⊗ₜ f)_2 = form y (e * (f * x))`. -/
noncomputable def quadHelperK (x : B) : B →ₗ[k] CompletedTensor k ℬ ℬ :=
  liftByCompletedPair2 ℬ form hB.1.2.1 hB.2
    { toFun := fun y ↦
        { toFun := fun e ↦ form y ∘ₗ LinearMap.mulLeft k e ∘ₗ LinearMap.mulRight k x
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp [smul_mul_assoc] }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }

theorem completedPair2_quadHelperG_neg (x y e f : B) :
    completedPair2 ℬ form (quadHelperG hB x y) (e ⊗ₜ[k] f) = -form f (x * (y * e)) :=
  completedPair2_liftByCompletedPair2 hB.1.2.1 hB.2 _ y e f

theorem completedPair2_quadHelperG (x y e f : B) :
    completedPair2 ℬ form (quadHelperG hB x y) (e ⊗ₜ[k] f) =
      form y ((x * f) * e + x * (e * f)) := by
  rw [completedPair2_quadHelperG_neg, map_add, hB.1.1.eq y ((x * f) * e), hB.1.2.2 (x * f) e y,
    map_add, hB.1.form_mul_left_eq, hB.1.form_mul_left_eq, RightNovikovRing.mul_left_comm x e y,
    ← hB.1.form_mul_left_eq e f (x * y), hB.1.1.eq (e * f) (x * y),
    hB.1.form_mul_left_eq x y (e * f)]
  abel

theorem completedPair2_quadHelperK (x y e f : B) :
    completedPair2 ℬ form (quadHelperK hB x y) (e ⊗ₜ[k] f) = form y (e * (f * x)) :=
  completedPair2_liftByCompletedPair2 hB.1.2.1 hB.2 _ y e f

theorem quadHelperG_comm (x y : B) : quadHelperG hB x y = quadHelperG hB y x :=
  eq_of_completedPair2_eq hB.1.2.1 hB.2 fun _ _ {_ _} _ _ ↦ by
    rw [completedPair2_quadHelperG_neg, completedPair2_quadHelperG_neg,
      RightNovikovRing.mul_left_comm]

theorem quadHelperK_comm (x y : B) : quadHelperK hB x y = quadHelperK hB y x :=
  eq_of_completedPair2_eq hB.1.2.1 hB.2 fun _ _ {e f} _ _ ↦ by
    rw [completedPair2_quadHelperK, completedPair2_quadHelperK, ← hB.1.form_mul_left_eq e y,
      ← hB.1.form_mul_left_eq f (e * y), hB.1.1.eq, RightNovikovRing.mul_left_comm]

theorem completedFlip_quadHelperG (x y : B) :
    completedFlip k ℬ ℬ (quadHelperG hB x y) = quadHelperG hB x y := by
  obtain ⟨m, hm⟩ := hB.2
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {e f} he hf ↦ ?_
  rw [completedPair2_completedFlip_of_mem hm _ he hf, completedPair2_quadHelperG,
    completedPair2_quadHelperG]
  have hassoc := RightPreLieRing.assoc_symm x f e; simp only [associator_apply] at hassoc
  exact congrArg (form y) (sub_eq_zero.mp (by rw [← sub_eq_zero] at hassoc; grind))

theorem completedFlip_quadHelperK (x y : B) :
    completedFlip k ℬ ℬ (quadHelperK hB x y) = quadHelperK hB x y := by
  obtain ⟨m, hm⟩ := hB.2
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {e f} he hf ↦ ?_
  rw [completedPair2_completedFlip_of_mem hm _ he hf, completedPair2_quadHelperK,
    completedPair2_quadHelperK, RightNovikovRing.mul_left_comm]

section GradedHelperProps
variable [SetLike.GradedMul ℬ]

theorem isRowColFinite_quadHelperG (x y : B) : IsRowColFinite (quadHelperG hB x y) := by
  obtain ⟨m, hm⟩ := hB.2
  have hhom {r s : ℤ} {u v : B} (hu : u ∈ ℬ r) (hv : v ∈ ℬ s) :
      IsRowColFinite (quadHelperG hB u v) :=
    have h0 {p q : ℤ} (hpq : p + q ≠ r + s - m) : quadHelperG hB u v p q = 0 :=
      entry_eq_zero_of_pair2_zero hm hB.1.2.1 fun y₁ y₂ ↦ by
        rw [completedPair2_quadHelperG_neg, neg_eq_zero]
        exact hm _ _ y₂.2 (SetLike.GradedMul.mul_mem hu (SetLike.GradedMul.mul_mem hv y₁.2))
          (by omega)
    ⟨fun q ↦ (Set.finite_singleton (r + s - m - q)).subset fun p hp ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hp (h0 (by omega)),
      fun p ↦ (Set.finite_singleton (r + s - m - p)).subset fun q hq ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hq (h0 (by omega))⟩
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero =>
    have h0 : quadHelperG hB 0 y = 0 := eq_of_completedPair2_eq hB.1.2.1 hB.2 fun _ _ {_ _} _ _ ↦ by
      rw [completedPair2_quadHelperG_neg, zero_mul, map_zero, neg_zero,
        ← completedPair2Linear_apply hB.2, map_zero]; rfl
    rw [h0]; exact IsRowColFinite.zero
  | @homogeneous r u =>
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [map_zero]; exact IsRowColFinite.zero
    | @homogeneous s v => exact hhom u.2 v.2
    | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | add x₁ x₂ ih₁ ih₂ =>
    rw [quadHelperG_comm, map_add, quadHelperG_comm hB y x₁, quadHelperG_comm hB y x₂]
    exact ih₁.add ih₂

theorem isRowColFinite_quadHelperK (x y : B) : IsRowColFinite (quadHelperK hB x y) := by
  obtain ⟨m, hm⟩ := hB.2
  have hhom {r s : ℤ} {u v : B} (hu : u ∈ ℬ r) (hv : v ∈ ℬ s) :
      IsRowColFinite (quadHelperK hB u v) :=
    have h0 {p q : ℤ} (hpq : p + q ≠ r + s - m) : quadHelperK hB u v p q = 0 :=
      entry_eq_zero_of_pair2_zero hm hB.1.2.1 fun y₁ y₂ ↦ by
        rw [completedPair2_quadHelperK]
        exact hm _ _ hv (SetLike.GradedMul.mul_mem y₁.2 (SetLike.GradedMul.mul_mem y₂.2 hu))
          (by omega)
    ⟨fun q ↦ (Set.finite_singleton (r + s - m - q)).subset fun p hp ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hp (h0 (by omega)),
      fun p ↦ (Set.finite_singleton (r + s - m - p)).subset fun q hq ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hq (h0 (by omega))⟩
  induction x using DirectSum.Decomposition.inductionOn ℬ with
  | zero =>
    have h0 : quadHelperK hB 0 y = 0 := eq_of_completedPair2_eq hB.1.2.1 hB.2 fun _ _ {_ _} _ _ ↦ by
      rw [completedPair2_quadHelperK, mul_zero, mul_zero, map_zero,
        ← completedPair2Linear_apply hB.2, map_zero]; rfl
    rw [h0]; exact IsRowColFinite.zero
  | @homogeneous r u =>
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => rw [map_zero]; exact IsRowColFinite.zero
    | @homogeneous s v => exact hhom u.2 v.2
    | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | add x₁ x₂ ih₁ ih₂ =>
    rw [quadHelperK_comm, map_add, quadHelperK_comm hB y x₁, quadHelperK_comm hB y x₂]
    exact ih₁.add ih₂

/-- Equation `\label{bialg-eq1}`: `(L_x \hat⊗ id) Δ(y) = -\hatτ Δ(x * y) + G(x, y)`. -/
theorem completedMapLeft_mulLeft_dualCompletedCoproduct (x y : B) :
    completedMapLeft ℬ ℬ ℬ (LinearMap.mulLeft k x) (dualCompletedCoproduct ℬ form hB y) =
      -completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB (x * y)) + quadHelperG hB x y := by
  obtain ⟨m, hm⟩ := hB.2
  have hadj : ∀ u e : B,
      form (LinearMap.mulLeft k x u) e = form u (LinearMap.mulLeft k x e) :=
    hB.1.form_mul_left_eq x
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {e f} he hf ↦ ?_
  rw [completedPair2_completedMapLeft_adjoint hm hadj
      (isCompletedCoproduct_dualCompletedCoproduct hB y) he hf,
    completedPair2_dualCompletedCoproduct, ← completedPair2Linear_apply hB.2, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply, completedPair2Linear_apply,
    completedPair2Linear_apply, completedPair2_completedFlip_of_mem hm _ he hf,
    completedPair2_dualCompletedCoproduct, completedPair2_quadHelperG, LinearMap.mulLeft_apply,
    hB.1.form_mul_left_eq x y (f * e), ← map_neg, ← map_add]
  have hassoc := RightPreLieRing.assoc_symm x e f; simp only [associator_apply] at hassoc
  exact congrArg (form y) (sub_eq_zero.mp (by rw [← sub_eq_zero] at hassoc; grind))

/-- Equation `\label{bialg-eq2}` (first part): `(id \hat⊗ L_x) Δ(y) = Δ(x * y)`. -/
theorem completedMapRight_mulLeft_dualCompletedCoproduct (x y : B) :
    completedMapRight ℬ ℬ ℬ (LinearMap.mulLeft k x) (dualCompletedCoproduct ℬ form hB y) =
      dualCompletedCoproduct ℬ form hB (x * y) := by
  obtain ⟨m, hm⟩ := hB.2
  have hadj : ∀ u e : B,
      form (LinearMap.mulLeft k x u) e = form u (LinearMap.mulLeft k x e) :=
    hB.1.form_mul_left_eq x
  refine eq_of_completedPair2_eq hB.1.2.1 hB.2 fun i j {e f} he hf ↦ ?_
  rw [completedPair2_completedMapRight_adjoint hm hadj
      (isCompletedCoproduct_dualCompletedCoproduct hB y) he hf,
    completedPair2_dualCompletedCoproduct, completedPair2_dualCompletedCoproduct,
    LinearMap.mulLeft_apply, hB.1.form_mul_left_eq, RightNovikovRing.mul_left_comm]

/-- Equation `\label{bialg-eq2}` (second part): `(id \hat⊗ R_x) Δ(y) = -Δ(x * y) - K(x, y)`. -/
theorem completedMapRight_mulRight_dualCompletedCoproduct (x y : B) :
    completedMapRight ℬ ℬ ℬ (LinearMap.mulRight k x) (dualCompletedCoproduct ℬ form hB y) =
      -dualCompletedCoproduct ℬ form hB (x * y) - quadHelperK hB x y := by
  obtain ⟨m, hm⟩ := hB.2
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  have hadj : ∀ u d : B, form (LinearMap.mulRight k x u) d =
      form u ((-(LinearMap.mulLeft k x + LinearMap.mulRight k x)) d) := fun u d ↦ by
    simpa only [LinearMap.mulRight_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, map_neg] using hB.1.2.2 u x d
  refine eq_of_completedPair2_eq hB.1.2.1 hgrad fun i j {e f} he hf ↦ ?_
  rw [completedPair2_completedMapRight_adjoint hm hadj
      (isCompletedCoproduct_dualCompletedCoproduct hB y) he hf,
    completedPair2_dualCompletedCoproduct, ← completedPair2Linear_apply hgrad, map_sub, map_neg,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.neg_apply, completedPair2Linear_apply,
    completedPair2Linear_apply, completedPair2_dualCompletedCoproduct, completedPair2_quadHelperK,
    hB.1.form_mul_left_eq x y, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_neg, mul_add, map_neg, map_add,
    RightNovikovRing.mul_left_comm e x f]; abel

/-- Equation `\label{bialg-eq3}`: `(R_x \hat⊗ id) Δ(y) = \hatτ Δ(x * y) - G(x, y) + Δ(y * x) + K`.
-/
theorem completedMapLeft_mulRight_dualCompletedCoproduct (x y : B) :
    completedMapLeft ℬ ℬ ℬ (LinearMap.mulRight k x) (dualCompletedCoproduct ℬ form hB y) =
      completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB (x * y)) - quadHelperG hB x y +
        dualCompletedCoproduct ℬ form hB (y * x) + quadHelperK hB x y := by
  obtain ⟨m, hm⟩ := hB.2
  have hgrad : IsGradedBilinForm ℬ form := ⟨m, hm⟩
  have hadj : ∀ u e : B, form (LinearMap.mulRight k x u) e =
      form u ((-(LinearMap.mulLeft k x + LinearMap.mulRight k x)) e) := fun u e ↦ by
    simpa only [LinearMap.mulRight_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, map_neg] using hB.1.2.2 u x e
  refine eq_of_completedPair2_eq hB.1.2.1 hgrad fun i j {e f} he hf ↦ ?_
  rw [completedPair2_completedMapLeft_adjoint hm hadj
      (isCompletedCoproduct_dualCompletedCoproduct hB y) he hf,
    completedPair2_dualCompletedCoproduct, ← completedPair2Linear_apply hgrad, map_add, map_add,
    map_sub, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sub_apply,
    completedPair2Linear_apply, completedPair2Linear_apply, completedPair2Linear_apply,
    completedPair2Linear_apply, completedPair2_completedFlip_of_mem hm _ he hf,
    completedPair2_dualCompletedCoproduct, completedPair2_quadHelperG,
    completedPair2_dualCompletedCoproduct, completedPair2_quadHelperK,
    LinearMap.neg_apply, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    neg_mul, add_mul, map_neg, map_add, map_add, hB.1.form_mul_left_eq x y (f * e),
    hB.1.2.2 y x (e * f), map_add, RightNovikovRing.mul_left_comm x e f]
  have hassoc1 := RightPreLieRing.assoc_symm x e f
  have hassoc2 := RightPreLieRing.assoc_symm e x f
  simp only [associator_apply] at hassoc1 hassoc2
  have heq : -((x * e) * f + (e * x) * f) =
      x * (f * e) - ((x * f) * e + x * (e * f)) - (e * (x * f) + (e * f) * x) + e * (f * x) :=
    sub_eq_zero.mp (by rw [← sub_eq_zero] at hassoc1 hassoc2; grind)
  have hlin := congrArg (form y) heq
  simp only [map_neg, map_add, map_sub, RightNovikovRing.mul_left_comm x e f] at hlin
  rw [hlin]; abel

theorem completedMapLeft_mulLeft_flip_dualCompletedCoproduct (x y : B) :
    completedMapLeft ℬ ℬ ℬ (LinearMap.mulLeft k x)
      (completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB y)) =
      completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB (x * y)) := by
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapLeft, completedFlip_completedFlip,
    completedMapRight_mulLeft_dualCompletedCoproduct, completedFlip_completedFlip]

theorem completedMapLeft_mulRight_flip_dualCompletedCoproduct (x y : B) :
    completedMapLeft ℬ ℬ ℬ (LinearMap.mulRight k x)
      (completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB y)) =
      -completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB (x * y)) - quadHelperK hB x y := by
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapLeft, completedFlip_completedFlip,
    completedMapRight_mulRight_dualCompletedCoproduct, map_sub, map_neg,
    completedFlip_quadHelperK, completedFlip_completedFlip]

theorem completedMapRight_mulLeft_flip_dualCompletedCoproduct (x y : B) :
    completedMapRight ℬ ℬ ℬ (LinearMap.mulLeft k x)
      (completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB y)) =
      -dualCompletedCoproduct ℬ form hB (x * y) + quadHelperG hB x y := by
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapRight, completedFlip_completedFlip,
    completedMapLeft_mulLeft_dualCompletedCoproduct,
    map_add, map_neg, completedFlip_quadHelperG]

theorem completedMapRight_mulRight_flip_dualCompletedCoproduct (x y : B) :
    completedMapRight ℬ ℬ ℬ (LinearMap.mulRight k x)
      (completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB y)) =
      dualCompletedCoproduct ℬ form hB (x * y) - quadHelperG hB x y +
        completedFlip k ℬ ℬ (dualCompletedCoproduct ℬ form hB (y * x)) + quadHelperK hB x y := by
  apply (completedFlip k ℬ ℬ).injective
  rw [completedFlip_completedMapRight, completedFlip_completedFlip,
    completedMapLeft_mulRight_dualCompletedCoproduct,
    map_add, map_add, map_sub, completedFlip_completedFlip, completedFlip_quadHelperG,
    completedFlip_quadHelperK]
end GradedHelperProps
end HelperDefs
end QuadraticHelperTensors

end Papers.arxiv_2507_00492
