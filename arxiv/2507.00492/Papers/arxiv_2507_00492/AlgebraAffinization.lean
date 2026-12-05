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

public import PaperLib.Geometry.Lie.ComplexProduct
public import Papers.arxiv_2507_00492.Defs

/-!
# Lie Affinization of Novikov Algebras and Pre-Lie Affinization of Pre-Novikov Algebras

Algebraic affinization constructions and characterizations for `arXiv:2507.00492v1` (*Infinite-
dimensional pre-Lie bialgebras via affinization of pre-Novikov bialgebras* by Yue Li and Yanyong
Hong), proved under standard Lean axioms:

1. **Balinsky–Novikov Lie affinization**: `IsLeftNovikovMul`, `novikovAffineBracket`,
   `NovikovAffineLie`, `tensorLaurentCoeff`, and `isLieBracket_novikovAffineBracket_iff` (stated
   on `LinearMap.IsLieBracket`).
2. **Induced pre-Lie algebras on tensor products**: `inducedPreLieMulOfMaps`, `inducedPreLieMul`,
   `inducedPreLieMulRightNovikov`, `isLeftSymmetric_inducedPreLieMulOfMaps`, `InducedPreLie`,
   `InducedPreLieRightNovikov`, and `inducedPreLieGrading`.
3. **Pre-Novikov affinization characterization**: `inducedPreLieMul_laurent_mem_tensorGrading`,
   `isLeftSymmetric_inducedPreLieMul_laurent_iff`, `isGradedPreLie_inducedPreLieMul_laurent_iff`,
   and `isGradedPreLie_inducedPreLieMul_laurentRightNovikov_iff`.

## Main declarations

- `Papers.arxiv_2507_00492.IsLeftNovikovMul`, `Papers.arxiv_2507_00492.novikovAffineBracket`,
  `Papers.arxiv_2507_00492.NovikovAffineLie`, `Papers.arxiv_2507_00492.tensorLaurentCoeff`,
  `Papers.arxiv_2507_00492.isLieBracket_novikovAffineBracket_iff`,
  `Papers.arxiv_2507_00492.isLieBracket_novikovAffineBracket_mul_iff`
- `Papers.arxiv_2507_00492.inducedPreLieMulOfMaps`, `Papers.arxiv_2507_00492.inducedPreLieMul`,
  `Papers.arxiv_2507_00492.inducedPreLieMulRightNovikov`,
  `Papers.arxiv_2507_00492.isLeftSymmetric_inducedPreLieMulOfMaps`,
  `Papers.arxiv_2507_00492.InducedPreLie`, `Papers.arxiv_2507_00492.InducedPreLieRightNovikov`,
  `Papers.arxiv_2507_00492.inducedPreLieGrading`
- `Papers.arxiv_2507_00492.inducedPreLieMul_laurent_mem_tensorGrading`,
  `Papers.arxiv_2507_00492.isLeftSymmetric_inducedPreLieMul_laurent_iff`,
  `Papers.arxiv_2507_00492.isGradedPreLie_inducedPreLieMul_laurent_iff`,
  `Papers.arxiv_2507_00492.isGradedPreLie_inducedPreLieMul_laurentRightNovikov_iff`

## Source correspondence & errata

- `Aff-pre-Nov-bialgebra-Li-Hong-7-1.tex` (`arXiv:2507.00492v1`):
  `\label{constr-Lie}`, `\label{t5}`.
- Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing RightNovikovDialgebraRing
open scoped TensorProduct DirectSum LaurentPolynomial

section PrivateHelpers
private theorem eq_of_sub_eq_sub {G : Type*} [AddCommGroup G] {p q x y : G} (hxy : x = y)
    (hab : (p - q) - (x - y) = 0) : p = q := by
  rw [hxy, sub_self, sub_zero] at hab; exact sub_eq_zero.mp hab

private theorem eq_of_sub_add_sub {G : Type*} [AddCommGroup G] {p q x y : G} (hxy : x = y)
    (hab : (p - q) + (x - y) = 0) : p = q := by
  rw [hxy, sub_self, add_zero] at hab; exact sub_eq_zero.mp hab

private theorem linearMap_zsmul_apply {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℤ) (f : M →ₗ[R] N) (x : M) : (n • f) x = n • f x := rfl
private theorem tmul_zsmul {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (a : A) (n : ℤ) (b : B) : a ⊗ₜ[R] (n • b) = n • (a ⊗ₜ[R] b) := by
  rw [← Int.cast_smul_eq_zsmul R n b, tmul_smul, Int.cast_smul_eq_zsmul R]
private theorem zsmul_tmul {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (n : ℤ) (a : A) (b : B) : (n • a) ⊗ₜ[R] b = n • (a ⊗ₜ[R] b) := by
  rw [← Int.cast_smul_eq_zsmul R n a, smul_tmul', Int.cast_smul_eq_zsmul R]

private def jacobiatorLinear {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (brk : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L →ₗ[R] L where
  toFun x := { toFun := fun y ↦ brk x ∘ₗ brk y + brk y ∘ₗ brk.flip x + brk.flip (brk x y)
               map_add' := fun _ _ ↦ by ext; simp; abel
               map_smul' := fun _ _ ↦ by ext; simp [smul_add] }
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [smul_add]
private theorem jacobiatorLinear_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (brk : L →ₗ[R] L →ₗ[R] L) (x y z : L) :
    jacobiatorLinear brk x y z = brk x (brk y z) + brk y (brk z x) + brk z (brk x y) := rfl

private def leftSymmLinear {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) : L →ₗ[R] L →ₗ[R] L →ₗ[R] L where
  toFun x := { toFun := fun y ↦ (mul (mul x y) - mul x ∘ₗ mul y) - (mul (mul y x) - mul y ∘ₗ mul x)
               map_add' := fun _ _ ↦ by ext; simp; abel
               map_smul' := fun _ _ ↦ by ext; simp [smul_sub] }
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [smul_sub]
private theorem leftSymmLinear_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (x y z : L) : leftSymmLinear mul x y z =
      (mul (mul x y) z - mul x (mul y z)) - (mul (mul y x) z - mul y (mul x z)) := rfl

private theorem tensor_trilinear_eq_zero {R A B W : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup W] [Module R W]
    (F : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] W)
    (h : ∀ (a b c : A) (x y z : B), F (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) (c ⊗ₜ[R] z) = 0) :
    ∀ u v w : A ⊗[R] B, F u v w = 0 := by
  have hF : F = 0 := TensorProduct.ext' fun a x ↦ TensorProduct.ext' fun b y ↦
    TensorProduct.ext' fun c z ↦ h a b c x y z
  intro u v w; simp [hF]

private theorem tensor_laurent_trilinear_eq_zero {R A W : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
    (F : (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] W)
    (h : ∀ (a b c : A) (i j m : ℤ), F (a ⊗ₜ[R] LaurentPolynomial.T i)
      (b ⊗ₜ[R] LaurentPolynomial.T j) (c ⊗ₜ[R] LaurentPolynomial.T m) = 0) :
    ∀ u v w : A ⊗[R] R[T;T⁻¹], F u v w = 0 := by
  refine tensor_trilinear_eq_zero F fun a b c x y z ↦ ?_
  let G : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] W :=
    { toFun := fun p ↦ { toFun := fun q ↦ F (a ⊗ₜ[R] p) (b ⊗ₜ[R] q) ∘ₗ TensorProduct.mk R A _ c
                         map_add' := fun _ _ ↦ by ext; simp [tmul_add]
                         map_smul' := fun _ _ ↦ by ext; simp [tmul_smul] }
      map_add' := fun _ _ ↦ by ext; simp [tmul_add]
      map_smul' := fun _ _ ↦ by ext; simp [tmul_smul] }
  have hG : G = 0 :=
    laurent_lhom_ext fun i ↦ laurent_lhom_ext fun j ↦ laurent_lhom_ext fun m ↦ h a b c i j m
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hG x) y) z

private theorem eq_zero_of_two_zsmul_eq_zero (k : Type*) {A : Type*} [Field k] [CharZero k]
    [AddCommGroup A] [Module k A] {a : A} (h : (2 : ℤ) • a = 0) : a = 0 := by
  rw [← Int.cast_smul_eq_zsmul k (2 : ℤ) a, smul_eq_zero] at h
  exact h.resolve_left (by norm_num)

private theorem bilinear_mem_of_tmul_mem_tensorGrading {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (M : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B)) (ℬ : ℤ → Submodule R B) {i j m : ℤ}
    (h : ∀ (a b : A) {x y : B}, x ∈ ℬ i → y ∈ ℬ j → M (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) ∈ tensorGrading A ℬ m)
    {u v : A ⊗[R] B} (hu : u ∈ tensorGrading A ℬ i) (hv : v ∈ tensorGrading A ℬ j) :
    M u v ∈ tensorGrading A ℬ m := by
  obtain ⟨t₁, rfl⟩ := hu; obtain ⟨t₂, rfl⟩ := hv
  induction t₁ using TensorProduct.inductionOn with
  | tmul a x =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul b y => exact h a b x.2 y.2
    | add _ _ ih₁ ih₂ => rw [map_add, map_add]; exact (tensorGrading A ℬ m).add_mem ih₁ ih₂
  | add _ _ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply]; exact (tensorGrading A ℬ m).add_mem ih₁ ih₂
end PrivateHelpers

/-! ### 1. Balinsky–Novikov Lie Affinization (Balinsky–Novikov theorem) -/

section NovikovPredicates
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate asserting that an `R`-bilinear multiplication `mul : A →ₗ[R] A →ₗ[R] A` is a left
Novikov multiplication (left-symmetric and right-commutative). -/
def IsLeftNovikovMul (mul : A →ₗ[R] A →ₗ[R] A) : Prop :=
  LinearMap.IsLeftSymmetric mul ∧ ∀ a b c : A, mul (mul a b) c = mul (mul a c) b
theorem isLeftNovikovMul_def (mul : A →ₗ[R] A →ₗ[R] A) : IsLeftNovikovMul mul ↔
    LinearMap.IsLeftSymmetric mul ∧ ∀ a b c : A, mul (mul a b) c = mul (mul a c) b := Iff.rfl
@[simp, grind =] theorem isLeftNovikovMul_iff (mul : A →ₗ[R] A →ₗ[R] A) : IsLeftNovikovMul mul ↔
    LinearMap.IsLeftSymmetric mul ∧ ∀ a b c : A, mul (mul a b) c = mul (mul a c) b := Iff.rfl

/-- `LeftNovikovRing` structure on `LinearMap.BilinAlg mul` induced by `IsLeftNovikovMul mul`. -/
@[instance_reducible] def BilinAlg.leftNovikovRing {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovMul mul) : LeftNovikovRing (LinearMap.BilinAlg mul) where
  __ := LinearMap.BilinAlg.leftPreLieRing h.1
  mul_right_comm' x y z := LinearMap.BilinAlg.ext <| h.2 x.val y.val z.val

/-- `LeftNovikovAlgebra R` structure on `LinearMap.BilinAlg mul` induced by
`IsLeftNovikovMul mul`. -/
@[instance_reducible] def BilinAlg.leftNovikovAlgebra {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovMul mul) :
    @LeftNovikovAlgebra R (LinearMap.BilinAlg mul) _ (BilinAlg.leftNovikovRing h) :=
  @LeftNovikovAlgebra.mk R (LinearMap.BilinAlg mul) _ (BilinAlg.leftNovikovRing h)
    (LinearMap.BilinAlg.leftPreLieAlgebra h.1)

/-- `LeftNovikovRing` structure on a `NonUnitalNonAssocRing M` whose `R`-bilinear multiplication
satisfies `IsLeftNovikovMul`. -/
@[instance_reducible] def leftNovikovRingOfMul {M : Type*} [NonUnitalNonAssocRing M] [Module R M]
    [IsScalarTower R M M] [SMulCommClass R M M] (h : IsLeftNovikovMul (LinearMap.mul R M)) :
    LeftNovikovRing M where
  __ := (inferInstance : NonUnitalNonAssocRing M)
  assoc_symm' x y z := h.1 x y z
  mul_right_comm' x y z := h.2 x y z

/-- `LeftNovikovAlgebra R` structure on a `NonUnitalNonAssocRing M` whose `R`-bilinear
multiplication satisfies `IsLeftNovikovMul`. -/
@[instance_reducible] def leftNovikovAlgebraOfMul {M : Type*} [NonUnitalNonAssocRing M]
    [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]
    (h : IsLeftNovikovMul (LinearMap.mul R M)) :
    @LeftNovikovAlgebra R M _ (leftNovikovRingOfMul h) :=
  @LeftNovikovAlgebra.mk R M _ (leftNovikovRingOfMul h)
    (@LeftPreLieAlgebra.mk R _ M (leftNovikovRingOfMul h).toLeftPreLieRing _ _ _)
end NovikovPredicates

/-- Every `LeftNovikovAlgebra R M` has a multiplication satisfying `IsLeftNovikovMul`. -/
theorem LeftNovikovAlgebra.isLeftNovikovMul (R M : Type*) [CommRing R] [LeftNovikovRing M]
    [LeftNovikovAlgebra R M] : IsLeftNovikovMul (LinearMap.mul R M) :=
  ⟨LeftPreLieAlgebra.isLeftSymmetric_mul, LeftNovikovRing.mul_right_comm⟩

noncomputable section NovikovAffinization

/-- `R`-linear functional extracting the degree-`s` Laurent polynomial coefficient `p.coeff s`. -/
def laurentCoeffLinear (R : Type*) [CommRing R] (s : ℤ) : R[T;T⁻¹] →ₗ[R] R where
  toFun p := p.coeff s
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
theorem laurentCoeffLinear_def (R : Type*) [CommRing R] (s : ℤ) (p : R[T;T⁻¹]) :
    laurentCoeffLinear R s p = p.coeff s := rfl
@[simp, grind =] theorem laurentCoeffLinear_apply (R : Type*) [CommRing R] (s : ℤ) (p : R[T;T⁻¹]) :
    laurentCoeffLinear R s p = p.coeff s := rfl

section BracketAndCoeff
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Balinsky–Novikov affinization bracket on `A ⊗[R] R[T;T⁻¹]` associated to an `R`-bilinear
operation `mul` on `A`, sending `(a ⊗ₜ p, b ⊗ₜ q)` to
`mul a b ⊗ₜ laurentRightNovikovMul R p q - mul b a ⊗ₜ laurentRightNovikovMul R q p`. -/
def novikovAffineBracket (mul : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) :=
  LinearMap.commBracket (TensorProduct.map₂ mul (laurentRightNovikovMul R))
theorem novikovAffineBracket_def (mul : A →ₗ[R] A →ₗ[R] A) : novikovAffineBracket mul =
    LinearMap.commBracket (TensorProduct.map₂ mul (laurentRightNovikovMul R)) := rfl
@[simp, grind =] theorem novikovAffineBracket_self (mul : A →ₗ[R] A →ₗ[R] A)
    (u : A ⊗[R] R[T;T⁻¹]) : novikovAffineBracket mul u u = 0 := LinearMap.commBracket_self _ u
theorem novikovAffineBracket_tmul (mul : A →ₗ[R] A →ₗ[R] A) (a b : A) (p q : R[T;T⁻¹]) :
    novikovAffineBracket mul (a ⊗ₜ[R] p) (b ⊗ₜ[R] q) =
      mul a b ⊗ₜ[R] laurentRightNovikovMul R p q - mul b a ⊗ₜ[R] laurentRightNovikovMul R q p := rfl

@[simp, grind =] theorem novikovAffineBracket_tmul_T (mul : A →ₗ[R] A →ₗ[R] A) (a b : A) (i j : ℤ) :
    novikovAffineBracket mul (a ⊗ₜ[R] LaurentPolynomial.T i) (b ⊗ₜ[R] LaurentPolynomial.T j) =
      i • (mul a b ⊗ₜ[R] LaurentPolynomial.T (i + j - 1)) -
        j • (mul b a ⊗ₜ[R] LaurentPolynomial.T (i + j - 1)) := by
  rw [novikovAffineBracket_tmul, laurentRightNovikovMul_T, laurentRightNovikovMul_T,
    tmul_zsmul, tmul_zsmul]
  rw [show j + i - 1 = i + j - 1 by omega]

/-- Over any commutative ring `R`, if `mul` is a left Novikov multiplication on `A`, then
`novikovAffineBracket mul` is a Lie bracket on `A ⊗[R] R[T;T⁻¹]`. -/
theorem isLieBracket_novikovAffineBracket_of_isLeftNovikovMul {mul : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovMul mul) : LinearMap.IsLieBracket (novikovAffineBracket mul) := by
  refine ⟨novikovAffineBracket_self mul,
    tensor_laurent_trilinear_eq_zero (jacobiatorLinear (novikovAffineBracket mul)) ?_⟩
  intro a b c i j m
  have e_jm : i + (j + m - 1) - 1 = i + j + m - 2 := by omega
  have e_mi : j + (m + i - 1) - 1 = i + j + m - 2 := by omega
  have e_ij : m + (i + j - 1) - 1 = i + j + m - 2 := by omega
  simp only [jacobiatorLinear_apply, novikovAffineBracket_tmul_T, map_sub, map_zsmul, e_jm, e_mi,
    e_ij, LinearMap.sub_apply, linearMap_zsmul_apply, smul_sub, smul_smul, ← zsmul_tmul,
    ← sub_tmul, ← add_tmul]
  suffices hA :
      (i * j) • mul a (mul b c) - (i * m) • mul a (mul c b) -
          (((j + m - 1) * j) • mul (mul b c) a - ((j + m - 1) * m) • mul (mul c b) a) +
        ((j * m) • mul b (mul c a) - (j * i) • mul b (mul a c) -
          (((m + i - 1) * m) • mul (mul c a) b - ((m + i - 1) * i) • mul (mul a c) b)) +
        ((m * i) • mul c (mul a b) - (m * j) • mul c (mul b a) -
          (((i + j - 1) * i) • mul (mul a b) c - ((i + j - 1) * j) • mul (mul b a) c)) = 0 by
    rw [hA, zero_tmul]
  have hrc_a := h.2 a c b; have hrc_b := h.2 b a c; have hrc_c := h.2 c b a
  have hls_a : mul a (mul b c) = mul (mul a b) c - mul (mul b c) a + mul b (mul a c) := by
    have ha := h.1 a b c; simp only [LinearMap.mulAssociator_apply, hrc_b] at ha
    exact eq_of_sub_add_sub ha (by abel)
  have hls_b : mul b (mul c a) = mul (mul b c) a - mul (mul c a) b + mul c (mul b a) := by
    have hb := h.1 b c a; simp only [LinearMap.mulAssociator_apply, hrc_c] at hb
    exact eq_of_sub_add_sub hb (by abel)
  have hls_c : mul c (mul a b) = mul (mul c a) b - mul (mul a b) c + mul a (mul c b) := by
    have hc := h.1 c a b; simp only [LinearMap.mulAssociator_apply, hrc_a] at hc
    exact eq_of_sub_add_sub hc (by abel)
  have ci1 : (m + i - 1) * i = i * (i - 1) + i * m := by ring
  have ci2 : (i + j - 1) * i = i * (i - 1) + i * j := by ring
  have cj1 : (i + j - 1) * j = j * (j - 1) + i * j := by ring
  have cj2 : (j + m - 1) * j = j * (j - 1) + j * m := by ring
  have cm1 : (j + m - 1) * m = m * (m - 1) + j * m := by ring
  have cm2 : (m + i - 1) * m = m * (m - 1) + i * m := by ring
  rw [hrc_a, hrc_b, hrc_c, hls_a, hls_b, hls_c, ci1, ci2, cj1, cj2, cm1, cm2,
    mul_comm j i, mul_comm m j, mul_comm m i]
  simp only [add_zsmul, smul_add, smul_sub]; abel

/-- `R`-linear coefficient extraction `A ⊗[R] R[T;T⁻¹] →ₗ[R] A` sending `a ⊗ₜ p` to
`p.coeff s • a`. -/
def tensorLaurentCoeff (s : ℤ) : A ⊗[R] R[T;T⁻¹] →ₗ[R] A :=
  TensorProduct.lift
    { toFun := fun a ↦ LinearMap.toSpanSingleton R A a ∘ₗ laurentCoeffLinear R s
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp [smul_comm] }
theorem tensorLaurentCoeff_def (s : ℤ) :
    (tensorLaurentCoeff s : A ⊗[R] R[T;T⁻¹] →ₗ[R] A) = TensorProduct.lift
      { toFun := fun a ↦ LinearMap.toSpanSingleton R A a ∘ₗ laurentCoeffLinear R s
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp [smul_comm] } := rfl
theorem tensorLaurentCoeff_tmul (s : ℤ) (a : A) (p : R[T;T⁻¹]) :
    tensorLaurentCoeff s (a ⊗ₜ[R] p) = p.coeff s • a := rfl
@[simp, grind =] theorem tensorLaurentCoeff_tmul_T_same (a : A) (s : ℤ) :
    tensorLaurentCoeff s (a ⊗ₜ[R] LaurentPolynomial.T s) = a := by
  rw [tensorLaurentCoeff_tmul, show (LaurentPolynomial.T (R := R) s).coeff s = 1 by simp, one_smul]
end BracketAndCoeff

section NovikovAffineLieInstances
variable (R A : Type*) [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- Lie algebra wrapper equipping `A ⊗[R] R[T;T⁻¹]` with the Balinsky–Novikov affinization
bracket of a left Novikov `R`-algebra `A`. -/
abbrev NovikovAffineLie := LinearMap.BilinLie (novikovAffineBracket (LinearMap.mul R A))

/-- `NovikovAffineLie R A` is a `LieRing` over any commutative ring `R`. -/
instance instLieRingNovikovAffineLie : LieRing (NovikovAffineLie R A) :=
  have h := isLieBracket_novikovAffineBracket_of_isLeftNovikovMul
    (LeftNovikovAlgebra.isLeftNovikovMul R A)
  LinearMap.BilinLie.lieRing h.1 h.2

/-- `NovikovAffineLie R A` is a `LieAlgebra R` over any commutative ring `R`. -/
instance instLieAlgebraNovikovAffineLie : LieAlgebra R (NovikovAffineLie R A) :=
  have h := isLieBracket_novikovAffineBracket_of_isLeftNovikovMul
    (LeftNovikovAlgebra.isLeftNovikovMul R A)
  LinearMap.BilinLie.lieAlgebra h.1 h.2
end NovikovAffineLieInstances
end NovikovAffinization

section NovikovAffinizationConverse

/-- Over a characteristic-zero field `k`, the Balinsky–Novikov affinization bracket on
`A ⊗[k] k[T;T⁻¹]` is a Lie bracket if and only if `mul` is a left Novikov multiplication on `A`. -/
theorem isLieBracket_novikovAffineBracket_iff {k A : Type*} [Field k] [CharZero k]
    [AddCommGroup A] [Module k A] (mul : A →ₗ[k] A →ₗ[k] A) :
    LinearMap.IsLieBracket (novikovAffineBracket mul) ↔ IsLeftNovikovMul mul := by
  refine ⟨fun hLie ↦ ?_, isLieBracket_novikovAffineBracket_of_isLeftNovikovMul⟩
  obtain ⟨_, hjac⟩ := LinearMap.isLieBracket_iff.mp hLie
  refine ⟨?_, ?_⟩
  · intro a b c
    have h := congrArg (tensorLaurentCoeff (R := k) (A := A) 0)
      (hjac (a ⊗ₜ[k] LaurentPolynomial.T 1) (b ⊗ₜ[k] LaurentPolynomial.T 1)
        (c ⊗ₜ[k] LaurentPolynomial.T 0))
    have e11 : (1 : ℤ) + 1 - 1 = 1 := rfl
    simp only [novikovAffineBracket_tmul_T, e11, zero_add, add_zero, sub_self, one_smul, zero_smul,
      sub_zero, zero_sub, map_sub, map_neg, map_add, tensorLaurentCoeff_tmul_T_same,
      map_zero] at h
    rw [LinearMap.mulAssociator_apply, LinearMap.mulAssociator_apply]
    exact eq_of_sub_add_sub h (by abel)
  · intro a b c
    have h := congrArg (tensorLaurentCoeff (R := k) (A := A) 0)
      (hjac (a ⊗ₜ[k] LaurentPolynomial.T 2) (b ⊗ₜ[k] LaurentPolynomial.T 0)
        (c ⊗ₜ[k] LaurentPolynomial.T 0))
    have e20 : (2 : ℤ) + 0 - 1 = 1 := rfl; have e02 : (0 : ℤ) + 2 - 1 = 1 := rfl
    have e01 : (0 : ℤ) + 1 - 1 = 0 := rfl
    simp only [novikovAffineBracket_tmul_T, e20, e02, sub_self, zero_smul, sub_zero, zero_sub,
      map_zero, map_neg, map_zsmul, e01, one_smul, map_add, tensorLaurentCoeff_tmul_T_same] at h
    have h2 : (2 : ℤ) • (mul (mul a b) c - mul (mul a c) b) = 0 := by
      rw [smul_sub (2 : ℤ)]; exact eq_of_sub_add_sub h (by abel)
    exact sub_eq_zero.mp (eq_zero_of_two_zsmul_eq_zero k h2)

/-- Typeclass form of the Balinsky–Novikov Lie affinization theorem over a characteristic-zero
field `k`: for any non-unital nonassociative `k`-algebra `A`, `novikovAffineBracket` on
`A ⊗[k] k[T;T⁻¹]` is a Lie bracket if and only if `A` satisfies the left pre-Lie and
right-commutativity axioms of a left Novikov `k`-algebra. -/
theorem isLieBracket_novikovAffineBracket_mul_iff {k A : Type*} [Field k] [CharZero k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] :
    LinearMap.IsLieBracket (novikovAffineBracket (LinearMap.mul k A)) ↔
      (∀ a b c : A, associator a b c = associator b a c) ∧
        ∀ a b c : A, (a * b) * c = (a * c) * b := by
  rw [isLieBracket_novikovAffineBracket_iff, isLeftNovikovMul_iff, LinearMap.isLeftSymmetric_def]
  simp only [LinearMap.mulAssociator_mul_apply, LinearMap.mul_apply']
end NovikovAffinizationConverse

/-! ### 2. Induced Pre-Lie Algebra on `A ⊗ B` (Theorem `\label{di-pre-L}`) -/

section InducedPreLieMaps
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Induced `R`-bilinear multiplication on `A ⊗[R] B` associated to bilinear pairs
`(precMap, succMap)` on `A` and `(barLeftMap, barRightMap)` on `B`, sending `(a ⊗ₜ x, b ⊗ₜ y)`
to `succMap a b ⊗ₜ barRightMap x y - precMap b a ⊗ₜ barLeftMap y x`. -/
def inducedPreLieMulOfMaps (precMap succMap : A →ₗ[R] A →ₗ[R] A)
    (barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B) : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.map₂ succMap barRightMap - TensorProduct.map₂ precMap.flip barLeftMap.flip
theorem inducedPreLieMulOfMaps_def (precMap succMap : A →ₗ[R] A →ₗ[R] A)
    (barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B) :
    inducedPreLieMulOfMaps precMap succMap barLeftMap barRightMap =
      TensorProduct.map₂ succMap barRightMap - TensorProduct.map₂ precMap.flip barLeftMap.flip :=
  rfl
@[simp, grind =] theorem inducedPreLieMulOfMaps_tmul (precMap succMap : A →ₗ[R] A →ₗ[R] A)
    (barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B) (a b : A) (x y : B) :
    inducedPreLieMulOfMaps precMap succMap barLeftMap barRightMap (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      succMap a b ⊗ₜ[R] barRightMap x y - precMap b a ⊗ₜ[R] barLeftMap y x := rfl

/-- Over any commutative ring `R`, if `(precMap, succMap)` is a pre-Novikov pair on `A` and
`(barLeftMap, barRightMap)` is a right Novikov dialgebra pair on `B`, then
`inducedPreLieMulOfMaps precMap succMap barLeftMap barRightMap` is left-symmetric on `A ⊗[R] B`. -/
theorem isLeftSymmetric_inducedPreLieMulOfMaps {precMap succMap : A →ₗ[R] A →ₗ[R] A}
    {barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B} (hA : IsPreNovikovPair precMap succMap)
    (hB : IsRightNovikovDialgebraPair barLeftMap barRightMap) :
    LinearMap.IsLeftSymmetric
      (inducedPreLieMulOfMaps precMap succMap barLeftMap barRightMap) := by
  let M := inducedPreLieMulOfMaps precMap succMap barLeftMap barRightMap
  suffices h0 : ∀ u v w : A ⊗[R] B, leftSymmLinear M u v w = 0 from
    fun u v w ↦ sub_eq_zero.mp (h0 u v w)
  refine tensor_trilinear_eq_zero (leftSymmLinear M) fun a b c x y z ↦ ?_
  rcases hA with ⟨hA1, hA2, hA3, hA4⟩; rcases hB with ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩
  have hb3_yx : barRightMap (barLeftMap y x) z = barRightMap (barRightMap y x) z := by
    have h := hB3 y x z; rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h; exact h.symm
  have hb3_xy : barRightMap (barLeftMap x y) z = barRightMap (barRightMap x y) z := by
    have h := hB3 x y z; rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h; exact h.symm
  have hb4_zy : barLeftMap z (barLeftMap y x) = barLeftMap z (barRightMap y x) := by
    have h := hB4 z y x; rw [map_sub, sub_eq_zero] at h; exact h.symm
  have hb4_zx : barLeftMap z (barLeftMap x y) = barLeftMap z (barRightMap x y) := by
    have h := hB4 z x y; rw [map_sub, sub_eq_zero] at h; exact h.symm
  have hb2_xz := (hB2 x z y).trans hb4_zx; have hb2_yz := (hB2 y z x).trans hb4_zy
  have hb1_yx := (hB1 x y z).symm
  have hb5_yx : barLeftMap (barRightMap y z) x = barRightMap (barRightMap y x) z -
      barRightMap x (barRightMap y z) + barLeftMap z (barRightMap y x) := by
    have h := hB5 y x z; rw [map_sub, hb1_yx, hb2_yz] at h; exact eq_of_sub_eq_sub h (by abel)
  have hb5_xy : barLeftMap (barRightMap x z) y = barRightMap (barRightMap x y) z -
      barRightMap x (barRightMap y z) + barLeftMap z (barRightMap x y) := by
    have h := hB5 x y z; rw [map_sub, hb2_xz] at h; exact eq_of_sub_eq_sub h (by abel)
  have hb6_zx : barLeftMap (barLeftMap z x) y = barLeftMap (barLeftMap z y) x +
      barLeftMap z (barRightMap x y) - barLeftMap z (barRightMap y x) := by
    have h := hB6 z x y; rw [map_sub, hb4_zy] at h; exact eq_of_sub_add_sub h (by abel)
  have ha_comm := hA4 c a b
  have ha3_ab : succMap (succMap a b) c = precMap (succMap a c) b - succMap (precMap a b) c := by
    have h := hA3 a b c; rw [map_add, LinearMap.add_apply] at h; exact eq_of_sub_eq_sub h (by abel)
  have ha3_ba : succMap (succMap b a) c = precMap (succMap b c) a - succMap (precMap b a) c := by
    have h := hA3 b a c; rw [map_add, LinearMap.add_apply] at h; exact eq_of_sub_eq_sub h (by abel)
  have ha1 : succMap a (succMap b c) =
      precMap (succMap a c) b + succMap b (succMap a c) - precMap (succMap b c) a := by
    rw [hA1 a b c, hA3 a b c, hA3 b a c]
  have ha2_ac : succMap a (precMap c b) = precMap (succMap a c) b +
      (precMap c (precMap a b) + precMap c (succMap a b)) - precMap (precMap c b) a := by
    rw [hA2 a c b, map_add, ha_comm]
  have ha2_bc : succMap b (precMap c a) = precMap (succMap b c) a +
      (precMap c (precMap b a) + precMap c (succMap b a)) - precMap (precMap c b) a := by
    rw [hA2 b c a, map_add]
  simp only [leftSymmLinear_apply, M, inducedPreLieMulOfMaps_tmul, map_sub, LinearMap.sub_apply]
  rw [hb3_yx, hb4_zy, hb5_yx, hb2_xz, hb3_xy, hb4_zx, hb1_yx, hb5_xy, hb2_yz, ha_comm, hb6_zx,
    ha3_ab, ha3_ba, ha1, ha2_ac, ha2_bc]
  simp only [tmul_add, tmul_sub, add_tmul, sub_tmul]; abel
end InducedPreLieMaps

section InducedPreLieDialgebra
variable {R A B : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
variable [RightNovikovDialgebraRing B] [RightNovikovDialgebra R B]

variable (R A B) in
/-- Induced `R`-bilinear multiplication on `A ⊗[R] B` for a `PreNovikovAlgebra R A` and a
`RightNovikovDialgebra R B`. -/
def inducedPreLieMul : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  inducedPreLieMulOfMaps (precBilin R A) (succBilin R A) (barLeftBilin R B) (barRightBilin R B)
variable (R A B) in
theorem inducedPreLieMul_def : inducedPreLieMul R A B = inducedPreLieMulOfMaps (precBilin R A)
    (succBilin R A) (barLeftBilin R B) (barRightBilin R B) := rfl
@[simp, grind =] theorem inducedPreLieMul_tmul (a b : A) (x y : B) :
    inducedPreLieMul R A B (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      succ a b ⊗ₜ[R] barRight x y - prec b a ⊗ₜ[R] barLeft y x := rfl
variable (R A B) in
/-- `inducedPreLieMul R A B` is left-symmetric for any `PreNovikovAlgebra R A` and
`RightNovikovDialgebra R B`. -/
theorem isLeftSymmetric_inducedPreLieMul : LinearMap.IsLeftSymmetric (inducedPreLieMul R A B) :=
  isLeftSymmetric_inducedPreLieMulOfMaps (PreNovikovAlgebra.isPreNovikovPair R A)
    (RightNovikovDialgebra.isRightNovikovDialgebraPair R B)
variable (R A B) in
/-- Induced left pre-Lie algebra wrapper on `A ⊗[R] B` for a `PreNovikovAlgebra R A` and a
`RightNovikovDialgebra R B`. -/
abbrev InducedPreLie := LinearMap.BilinAlg (inducedPreLieMul R A B)
variable (R A B) in
/-- `InducedPreLie R A B` is a `LeftPreLieRing`. -/
instance instLeftPreLieRingInducedPreLie : LeftPreLieRing (InducedPreLie R A B) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_inducedPreLieMul R A B)
variable (R A B) in
/-- `InducedPreLie R A B` is a `LeftPreLieAlgebra R`. -/
instance instLeftPreLieAlgebraInducedPreLie : LeftPreLieAlgebra R (InducedPreLie R A B) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_inducedPreLieMul R A B)
end InducedPreLieDialgebra

section InducedPreLieRightNovikov
variable {R A B : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
variable [RightNovikovRing B] [RightNovikovAlgebra R B]

variable (R A B) in
/-- Induced `R`-bilinear multiplication on `A ⊗[R] B` for a `PreNovikovAlgebra R A` and a
`RightNovikovAlgebra R B` (viewing `B` as a right Novikov dialgebra with `barLeft = barRight`). -/
def inducedPreLieMulRightNovikov : (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  inducedPreLieMulOfMaps (precBilin R A) (succBilin R A) (LinearMap.mul R B) (LinearMap.mul R B)
variable (R A B) in
theorem inducedPreLieMulRightNovikov_def : inducedPreLieMulRightNovikov R A B =
    inducedPreLieMulOfMaps (precBilin R A) (succBilin R A) (LinearMap.mul R B)
      (LinearMap.mul R B) := rfl
@[simp, grind =] theorem inducedPreLieMulRightNovikov_tmul (a b : A) (x y : B) :
    inducedPreLieMulRightNovikov R A B (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) =
      succ a b ⊗ₜ[R] (x * y) - prec b a ⊗ₜ[R] (y * x) := rfl
variable (R A B) in
/-- `inducedPreLieMulRightNovikov R A B` is left-symmetric for any `PreNovikovAlgebra R A` and
`RightNovikovAlgebra R B`. -/
theorem isLeftSymmetric_inducedPreLieMulRightNovikov :
    LinearMap.IsLeftSymmetric (inducedPreLieMulRightNovikov R A B) :=
  isLeftSymmetric_inducedPreLieMulOfMaps (PreNovikovAlgebra.isPreNovikovPair R A)
    (isRightNovikovDialgebraPair_mul R B)
variable (R A B) in
/-- Induced left pre-Lie algebra wrapper on `A ⊗[R] B` for a `PreNovikovAlgebra R A` and a
`RightNovikovAlgebra R B`. -/
abbrev InducedPreLieRightNovikov := LinearMap.BilinAlg (inducedPreLieMulRightNovikov R A B)
variable (R A B) in
/-- `InducedPreLieRightNovikov R A B` is a `LeftPreLieRing`. -/
instance instLeftPreLieRingInducedPreLieRightNovikov :
    LeftPreLieRing (InducedPreLieRightNovikov R A B) :=
  LinearMap.BilinAlg.leftPreLieRing (isLeftSymmetric_inducedPreLieMulRightNovikov R A B)
variable (R A B) in
/-- `InducedPreLieRightNovikov R A B` is a `LeftPreLieAlgebra R`. -/
instance instLeftPreLieAlgebraInducedPreLieRightNovikov :
    LeftPreLieAlgebra R (InducedPreLieRightNovikov R A B) :=
  LinearMap.BilinAlg.leftPreLieAlgebra (isLeftSymmetric_inducedPreLieMulRightNovikov R A B)
end InducedPreLieRightNovikov

section InducedPreLieGrading
/-- For any `R`-bilinear maps `precMap, succMap` on `A` and any `ℤ`-graded multiplication on `B`
(`SetLike.GradedMul ℬ`), the induced tensor multiplication maps `tensorGrading A ℬ i` and
`tensorGrading A ℬ j` into `tensorGrading A ℬ (i + j)`. -/
theorem inducedPreLieMulOfMaps_mem_tensorGrading {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B]
    (precMap succMap : A →ₗ[R] A →ₗ[R] A) (ℬ : ℤ → Submodule R B) [SetLike.GradedMul ℬ]
    {i j : ℤ} {u v : A ⊗[R] B} (hu : u ∈ tensorGrading A ℬ i) (hv : v ∈ tensorGrading A ℬ j) :
    inducedPreLieMulOfMaps precMap succMap (LinearMap.mul R B) (LinearMap.mul R B) u v ∈
      tensorGrading A ℬ (i + j) := by
  refine bilinear_mem_of_tmul_mem_tensorGrading _ ℬ (fun a b {x y} hx hy ↦ ?_) hu hv
  rw [inducedPreLieMulOfMaps_tmul]
  exact (tensorGrading A ℬ (i + j)).sub_mem
    (tmul_mem_tensorGrading A ℬ (succMap a b) (SetLike.GradedMul.mul_mem hx hy))
    (tmul_mem_tensorGrading A ℬ (precMap b a) (add_comm j i ▸ SetLike.GradedMul.mul_mem hy hx))

section RightNovikovGrading
variable {R A B : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
variable [RightNovikovRing B] [RightNovikovAlgebra R B]

/-- `inducedPreLieMulRightNovikov R A B` preserves `tensorGrading A ℬ` whenever `ℬ` is a
multiplicatively `ℤ`-graded family of submodules of `B`. -/
theorem inducedPreLieMulRightNovikov_mem_tensorGrading (ℬ : ℤ → Submodule R B)
    [SetLike.GradedMul ℬ] {i j : ℤ} {u v : A ⊗[R] B}
    (hu : u ∈ tensorGrading A ℬ i) (hv : v ∈ tensorGrading A ℬ j) :
    inducedPreLieMulRightNovikov R A B u v ∈ tensorGrading A ℬ (i + j) :=
  inducedPreLieMulOfMaps_mem_tensorGrading (precBilin R A) (succBilin R A) ℬ hu hv

variable (R A) in
/-- Degree-`i` homogeneous submodule of `InducedPreLieRightNovikov R A B` lifted from
`tensorGrading A ℬ i` along `LinearMap.toBilinAlg`. -/
def inducedPreLieGrading (ℬ : ℤ → Submodule R B) (i : ℤ) :
    Submodule R (InducedPreLieRightNovikov R A B) :=
  (tensorGrading A ℬ i).map (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov R A B)).toLinearMap
variable (R A) in
theorem inducedPreLieGrading_def (ℬ : ℤ → Submodule R B) (i : ℤ) :
    inducedPreLieGrading R A ℬ i = (tensorGrading A ℬ i).map
      (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov R A B)).toLinearMap := rfl
@[simp, grind =] theorem mem_inducedPreLieGrading_iff (ℬ : ℤ → Submodule R B) (i : ℤ)
    (w : InducedPreLieRightNovikov R A B) :
    w ∈ inducedPreLieGrading R A ℬ i ↔ w.val ∈ tensorGrading A ℬ i :=
  ⟨fun ⟨_, hu, hwu⟩ ↦ hwu ▸ hu, fun hw ↦ ⟨w.val, hw, rfl⟩⟩

/-- `InducedPreLieRightNovikov R A B` is multiplicatively `ℤ`-graded under
`inducedPreLieGrading R A ℬ` whenever `B` is `ℤ`-graded under `ℬ`. -/
instance instGradedMulInducedPreLieGrading (ℬ : ℤ → Submodule R B) [SetLike.GradedMul ℬ] :
    SetLike.GradedMul (inducedPreLieGrading R A ℬ) where
  mul_mem {i j gi gj} hi hj := by
    rw [mem_inducedPreLieGrading_iff] at hi hj ⊢
    exact inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hi hj

/-- Internal `ℤ`-graded direct-sum decomposition of `InducedPreLieRightNovikov R A B` induced by
a `ℤ`-grading `DirectSum.Decomposition ℬ` of `B`. -/
instance instDecompositionInducedPreLieGrading (ℬ : ℤ → Submodule R B)
    [DirectSum.Decomposition ℬ] : DirectSum.Decomposition (inducedPreLieGrading R A ℬ) := by
  let e := LinearMap.toBilinAlg (inducedPreLieMulRightNovikov R A B)
  let f : ∀ i : ℤ, tensorGrading A ℬ i ≃ₗ[R] inducedPreLieGrading R A ℬ i :=
    fun i ↦ e.submoduleMap (tensorGrading A ℬ i)
  refine DirectSum.Decomposition.ofLinearMap (inducedPreLieGrading R A ℬ)
    (DirectSum.lmap (fun i ↦ (f i).toLinearMap) ∘ₗ
      (DirectSum.decomposeLinearEquiv (tensorGrading A ℬ)).toLinearMap ∘ₗ e.symm.toLinearMap)
    (LinearMap.ext fun w ↦ ?_) (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ ?_)
  · have hw : w = e (e.symm w) := rfl
    rw [hw]; generalize e.symm w = t
    induction t using DirectSum.Decomposition.inductionOn (tensorGrading A ℬ) with
    | zero => simp
    | homogeneous u => simp [f]; rfl
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, LinearMap.id_apply] at ih₁ ih₂ ⊢; exact congrArg₂ (· + ·) ih₁ ih₂
  · obtain ⟨u, rfl⟩ := (f i).surjective y
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
    have hval : e.symm.toLinearMap ((f i) u).val = (u : A ⊗[R] B) := rfl
    rw [hval, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.lmap_lof]
    rfl
end RightNovikovGrading
end InducedPreLieGrading

/-! ### 3. Pre-Novikov Affinization Characterization -/

section PreNovikovAffinization
/-- `(laurentRightNovikovMul R, laurentRightNovikovMul R)` satisfies
`IsRightNovikovDialgebraPair` over any commutative ring `R`. -/
theorem isRightNovikovDialgebraPair_laurentRightNovikovMul (R : Type*) [CommRing R] :
    IsRightNovikovDialgebraPair (laurentRightNovikovMul R) (laurentRightNovikovMul R) := by
  have hsub : ∀ x y z : R[T;T⁻¹],
      laurentRightNovikovMul R x (laurentRightNovikovMul R y z - laurentRightNovikovMul R z y) =
        laurentRightNovikovMul R (laurentRightNovikovMul R x y) z -
          laurentRightNovikovMul R (laurentRightNovikovMul R x z) y := fun x y z ↦ by
    rw [map_sub]; exact eq_of_sub_add_sub (laurentRightNovikovMul_assoc_symm x y z) (by abel)
  exact ⟨laurentRightNovikovMul_left_comm, laurentRightNovikovMul_left_comm,
    fun _ _ _ ↦ by simp [sub_self], fun _ _ _ ↦ by simp [sub_self], hsub, hsub⟩

section CommRingLaurentAffinization
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[grind =] theorem inducedPreLieMulOfMaps_laurent_tmul_T
    (precMap succMap : A →ₗ[R] A →ₗ[R] A) (a b : A) (i j : ℤ) :
    inducedPreLieMulOfMaps precMap succMap (laurentRightNovikovMul R) (laurentRightNovikovMul R)
        (a ⊗ₜ[R] LaurentPolynomial.T i) (b ⊗ₜ[R] LaurentPolynomial.T j) =
      i • (succMap a b ⊗ₜ[R] LaurentPolynomial.T (i + j - 1)) -
        j • (precMap b a ⊗ₜ[R] LaurentPolynomial.T (i + j - 1)) := by
  rw [inducedPreLieMulOfMaps_tmul, laurentRightNovikovMul_T, laurentRightNovikovMul_T,
    tmul_zsmul, tmul_zsmul, show j + i - 1 = i + j - 1 by omega]

/-- Over any commutative ring `R`, if `IsPreNovikovPair precMap succMap` holds on `A`, then the
Laurent-induced product on `A ⊗[R] R[T;T⁻¹]` is left-symmetric. -/
theorem isLeftSymmetric_inducedPreLieMul_laurent_of_isPreNovikovPair
    {precMap succMap : A →ₗ[R] A →ₗ[R] A} (h : IsPreNovikovPair precMap succMap) :
    LinearMap.IsLeftSymmetric (inducedPreLieMulOfMaps precMap succMap
      (laurentRightNovikovMul R) (laurentRightNovikovMul R)) :=
  isLeftSymmetric_inducedPreLieMulOfMaps h (isRightNovikovDialgebraPair_laurentRightNovikovMul R)

/-- For arbitrary `R`-bilinear maps `precMap, succMap` on `A` (without any pre-Novikov assumption),
the Laurent-induced product maps `tensorGrading A (laurentGrading R) i` and
`tensorGrading A (laurentGrading R) j` into `tensorGrading A (laurentGrading R) (i + j)`. -/
theorem inducedPreLieMul_laurent_mem_tensorGrading (precMap succMap : A →ₗ[R] A →ₗ[R] A)
    {i j : ℤ} {u v : A ⊗[R] R[T;T⁻¹]} (hu : u ∈ tensorGrading A (laurentGrading R) i)
    (hv : v ∈ tensorGrading A (laurentGrading R) j) :
    inducedPreLieMulOfMaps precMap succMap (laurentRightNovikovMul R) (laurentRightNovikovMul R) u v
      ∈ tensorGrading A (laurentGrading R) (i + j) := by
  refine bilinear_mem_of_tmul_mem_tensorGrading _ (laurentGrading R)
    (fun a b {x y} hx hy ↦ ?_) hu hv
  obtain ⟨r, rfl⟩ := hx; obtain ⟨s, rfl⟩ := hy
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, tmul_smul, tmul_smul,
    map_smul, map_smul, LinearMap.smul_apply, inducedPreLieMulOfMaps_laurent_tmul_T]
  refine Submodule.smul_mem _ s (Submodule.smul_mem _ r ?_)
  rw [show i + 1 + (j + 1) - 1 = i + j + 1 by omega, ← zsmul_tmul, ← zsmul_tmul]
  exact (tensorGrading A (laurentGrading R) (i + j)).sub_mem
    (tmul_mem_tensorGrading A (laurentGrading R) _ (T_succ_mem_laurentGrading (i + j)))
    (tmul_mem_tensorGrading A (laurentGrading R) _ (T_succ_mem_laurentGrading (i + j)))
end CommRingLaurentAffinization

section FieldLaurentAffinization
variable {k A : Type*} [Field k] [CharZero k] [AddCommGroup A] [Module k A]

/-- Over a characteristic-zero field `k`, the Laurent-induced multiplication on `A ⊗[k] k[T;T⁻¹]`
is left-symmetric if and only if `(precMap, succMap)` is a pre-Novikov algebra pair on `A`. -/
theorem isLeftSymmetric_inducedPreLieMul_laurent_iff (precMap succMap : A →ₗ[k] A →ₗ[k] A) :
    LinearMap.IsLeftSymmetric (inducedPreLieMulOfMaps precMap succMap
      (laurentRightNovikovMul k) (laurentRightNovikovMul k)) ↔ IsPreNovikovPair precMap succMap :=
  by refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, isLeftSymmetric_inducedPreLieMul_laurent_of_isPreNovikovPair⟩
     · intro a b c
       have h1 := congrArg (tensorLaurentCoeff (R := k) (A := A) 0)
         (h (a ⊗ₜ[k] LaurentPolynomial.T 1) (b ⊗ₜ[k] LaurentPolynomial.T 1)
           (c ⊗ₜ[k] LaurentPolynomial.T 0))
       have e11 : (1 : ℤ) + 1 - 1 = 1 := rfl
       simp only [LinearMap.mulAssociator_apply, inducedPreLieMulOfMaps_laurent_tmul_T, e11,
         add_zero, sub_self, one_smul, zero_smul, sub_zero, map_sub, LinearMap.sub_apply,
         tensorLaurentCoeff_tmul_T_same] at h1
       simp only [map_add, LinearMap.add_apply]; exact eq_of_sub_add_sub h1 (by abel)
     · intro a b c
       have h2 := congrArg (tensorLaurentCoeff (R := k) (A := A) 0)
         (h (c ⊗ₜ[k] LaurentPolynomial.T 0) (a ⊗ₜ[k] LaurentPolynomial.T 1)
           (b ⊗ₜ[k] LaurentPolynomial.T 1))
       have e11 : (1 : ℤ) + 1 - 1 = 1 := rfl
       simp only [LinearMap.mulAssociator_apply, inducedPreLieMulOfMaps_laurent_tmul_T, zero_add,
         add_zero, e11, sub_self, one_smul, zero_smul, sub_zero, zero_sub, map_sub, map_neg,
         LinearMap.neg_apply, tensorLaurentCoeff_tmul_T_same] at h2
       rw [map_add]; exact eq_of_sub_add_sub h2 (by abel)
     · intro a b c
       have h3 := congrArg (tensorLaurentCoeff (R := k) (A := A) 0)
         (h (a ⊗ₜ[k] LaurentPolynomial.T 2) (b ⊗ₜ[k] LaurentPolynomial.T 0)
           (c ⊗ₜ[k] LaurentPolynomial.T 0))
       have e20 : (2 : ℤ) + 0 - 1 = 1 := rfl; have e02 : (0 : ℤ) + 2 - 1 = 1 := rfl
       have e10 : (1 : ℤ) + 0 - 1 = 0 := rfl; have e01 : (0 : ℤ) + 1 - 1 = 0 := rfl
       simp only [LinearMap.mulAssociator_apply, inducedPreLieMulOfMaps_laurent_tmul_T, e20, e02,
         sub_self, zero_smul, sub_zero, zero_sub, map_zero, map_neg, map_zsmul, LinearMap.neg_apply,
         linearMap_zsmul_apply, e10, e01, one_smul, map_sub, tensorLaurentCoeff_tmul_T_same] at h3
       have h3' : (2 : ℤ) • (succMap (precMap a b + succMap a b) c - precMap (succMap a c) b) = 0 :=
         by rw [map_add, LinearMap.add_apply, smul_sub (2 : ℤ), smul_add (2 : ℤ)]
            exact eq_of_sub_eq_sub h3 (by abel)
       exact sub_eq_zero.mp (eq_zero_of_two_zsmul_eq_zero k h3')
     · intro a b c
       have h4 := congrArg (tensorLaurentCoeff (R := k) (A := A) 0)
         (h (b ⊗ₜ[k] LaurentPolynomial.T 0) (c ⊗ₜ[k] LaurentPolynomial.T 0)
           (a ⊗ₜ[k] LaurentPolynomial.T 2))
       have e02 : (0 : ℤ) + 2 - 1 = 1 := rfl; have e01 : (0 : ℤ) + 1 - 1 = 0 := rfl
       simp only [LinearMap.mulAssociator_apply, inducedPreLieMulOfMaps_laurent_tmul_T, sub_self,
         e02, zero_smul, zero_sub, map_zero, LinearMap.zero_apply, map_neg, map_zsmul, e01,
         one_smul, tensorLaurentCoeff_tmul_T_same] at h4
       have h4' : (2 : ℤ) • (precMap (precMap a b) c - precMap (precMap a c) b) = 0 := by
         rw [smul_sub (2 : ℤ)]; exact eq_of_sub_eq_sub h4 (by abel)
       exact sub_eq_zero.mp (eq_zero_of_two_zsmul_eq_zero k h4')

/-- `ℤ`-graded pre-Lie affinization characterization on `A ⊗[k] k[T;T⁻¹]`: the Laurent-induced
product forms a `ℤ`-graded left pre-Lie algebra on `A ⊗[k] k[T;T⁻¹]` if and only if
`(precMap, succMap)` is a pre-Novikov algebra pair on `A`. -/
theorem isGradedPreLie_inducedPreLieMul_laurent_iff (precMap succMap : A →ₗ[k] A →ₗ[k] A) :
    (LinearMap.IsLeftSymmetric (inducedPreLieMulOfMaps precMap succMap
        (laurentRightNovikovMul k) (laurentRightNovikovMul k)) ∧
      ∀ (i j : ℤ) {u v : A ⊗[k] k[T;T⁻¹]},
        u ∈ tensorGrading A (laurentGrading k) i → v ∈ tensorGrading A (laurentGrading k) j →
        inducedPreLieMulOfMaps precMap succMap
          (laurentRightNovikovMul k) (laurentRightNovikovMul k) u v ∈
          tensorGrading A (laurentGrading k) (i + j)) ↔ IsPreNovikovPair precMap succMap :=
  ⟨fun h ↦ (isLeftSymmetric_inducedPreLieMul_laurent_iff precMap succMap).mp h.1,
    fun h ↦ ⟨isLeftSymmetric_inducedPreLieMul_laurent_of_isPreNovikovPair h,
      fun _ _ _ _ hu hv ↦ inducedPreLieMul_laurent_mem_tensorGrading precMap succMap hu hv⟩⟩

/-- `ℤ`-graded pre-Lie affinization characterization on `A ⊗[k] LaurentRightNovikov k`: the
induced product from `(precMap, succMap)` and `LaurentRightNovikov k` forms a `ℤ`-graded left
pre-Lie algebra under `tensorGrading A (laurentRightNovikovGrading k)` if and only if
`(precMap, succMap)` is a pre-Novikov algebra pair on `A`. -/
theorem isGradedPreLie_inducedPreLieMul_laurentRightNovikov_iff
    (precMap succMap : A →ₗ[k] A →ₗ[k] A) :
    (LinearMap.IsLeftSymmetric (inducedPreLieMulOfMaps precMap succMap
        (LinearMap.mul k (LaurentRightNovikov k)) (LinearMap.mul k (LaurentRightNovikov k))) ∧
      ∀ (i j : ℤ) {u v : A ⊗[k] LaurentRightNovikov k},
        u ∈ tensorGrading A (laurentRightNovikovGrading k) i →
        v ∈ tensorGrading A (laurentRightNovikovGrading k) j →
        inducedPreLieMulOfMaps precMap succMap
          (LinearMap.mul k (LaurentRightNovikov k)) (LinearMap.mul k (LaurentRightNovikov k)) u v ∈
          tensorGrading A (laurentRightNovikovGrading k) (i + j)) ↔
      IsPreNovikovPair precMap succMap := by
  let e := (ofLaurentRightNovikov k).lTensor A
  let M₀ := inducedPreLieMulOfMaps precMap succMap
    (laurentRightNovikovMul k) (laurentRightNovikovMul k)
  let M₁ := inducedPreLieMulOfMaps precMap succMap
    (LinearMap.mul k (LaurentRightNovikov k)) (LinearMap.mul k (LaurentRightNovikov k))
  have hinter : ∀ u v : A ⊗[k] k[T;T⁻¹], e (M₀ u v) = M₁ (e u) (e v) := fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul a p =>
      induction v using TensorProduct.inductionOn with
      | tmul b q => simp [e, M₀, M₁, map_sub]
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  have hls : LinearMap.IsLeftSymmetric M₁ ↔ LinearMap.IsLeftSymmetric M₀ := by
    refine ⟨fun h u v w ↦ e.injective ?_, fun h u v w ↦ ?_⟩
    · simpa only [LinearMap.mulAssociator_apply, map_sub, hinter] using h (e u) (e v) (e w)
    · obtain ⟨u, rfl⟩ := e.surjective u; obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨w, rfl⟩ := e.surjective w
      simpa only [LinearMap.mulAssociator_apply, map_sub, hinter] using congrArg e (h u v w)
  rw [hls, ← isLeftSymmetric_inducedPreLieMul_laurent_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ _ hu hv ↦
    inducedPreLieMulOfMaps_mem_tensorGrading precMap succMap (laurentRightNovikovGrading k) hu hv⟩⟩
end FieldLaurentAffinization
end PreNovikovAffinization

end Papers.arxiv_2507_00492
