module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ben Abdallah, Marwa Ennaceur,
   "Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$", arXiv:2512.12093 (v1),
   https://arxiv.org/abs/2512.12093. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.KupershmidtOperator.SemidirectProduct
public import PaperLib.Algebra.NonAssociative.RotaBaxter.Basic
public import Papers.arxiv_2512_12093.Defs

/-!
# Homogeneous Operators and Rota--Baxter Functional Equations on $B(q)$

Homogeneous linear endomorphisms of integral degree $(k, k') \in \mathbb{Z}^2$ on `BlockWitt R q`,
vertical-line specializations, exact shifted vs. literal source functional equations, and
standing-hypothesis non-vacuity of homogeneous weight-zero Lie Rota--Baxter operators.

## Main declarations

- `Papers.arxiv_2512_12093.BlockWitt.isLieRotaBaxterOp_zero_iff_L`: basis reduction of
  weight-zero Lie Rota--Baxter operators on `BlockWitt R q`.
- `Papers.arxiv_2512_12093.BlockWitt.IsHomogeneousOfDegree`,
  `Papers.arxiv_2512_12093.BlockWitt.homOp`,
  `Papers.arxiv_2512_12093.BlockWitt.vertLineOp`,
  `Papers.arxiv_2512_12093.BlockWitt.lineOp`: homogeneous operators of degree `(k, k')` and
  single-vertical-line specializations.
- `Papers.arxiv_2512_12093.BlockWitt.IsShiftedRBEq`,
  `Papers.arxiv_2512_12093.BlockWitt.IsLineRBEq`,
  `Papers.arxiv_2512_12093.BlockWitt.IsPaperRBEq`,
  `Papers.arxiv_2512_12093.BlockWitt.IsPaperNonresEq`,
  `Papers.arxiv_2512_12093.BlockWitt.isLieRotaBaxterOp_zero_homOp_iff`,
  `Papers.arxiv_2512_12093.BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff`,
  `Papers.arxiv_2512_12093.BlockWitt.isCYBE_homOp_iff`,
  `Papers.arxiv_2512_12093.BlockWitt.isKupershmidtOOperator_homOp_iff`: exact shifted
  characterization alongside literal source functional equations and CYBE/Kupershmidt links.
- `Papers.arxiv_2512_12093.exists_nontrivial_homogeneous_rb_of_degree`: standing-hypothesis
  non-vacuity of nonzero homogeneous weight-zero Lie Rota--Baxter operators of every degree.

## Source correspondence

- `main.tex` (`arXiv:2512.12093v1`):
  - Section 3: `BlockWitt.IsHomogeneousOfDegree`,
    `BlockWitt.homOp`, `BlockWitt.IsShiftedRBEq`, `BlockWitt.IsPaperRBEq`,
    `BlockWitt.isLieRotaBaxterOp_zero_homOp_iff`.
  - Section 1 & Section 4.1:
    `BlockWitt.vertLineProfile`, `BlockWitt.lineProfile`, `BlockWitt.vertLineOp`,
    `BlockWitt.lineOp`, `BlockWitt.IsLineRBEq`, `BlockWitt.IsPaperNonresEq`.
  - Section 2.2 & Appendix A.4 (`main.tex:193, 522`): `BlockWitt.isCYBE_homOp_iff`,
    `BlockWitt.isKupershmidtOOperator_homOp_iff`.

## Formalization Notes

None (disproofs comparing `IsPaperRBEq` and `IsPaperNonresEq` against `RotaBaxter.IsLieRotaBaxterOp`
are formalized in `AbstractFramework.lean` and `NonResonant.lean`).
-/

namespace Papers.arxiv_2512_12093

@[expose] public section

namespace BlockWitt

section HomogeneousOperators

private lemma isLieRotaBaxterOp_zero_iff_isCYBE {R : Type*} [CommRing R] {q : R}
    (P : BlockWitt R q →ₗ[R] BlockWitt R q) :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) P ↔
      LinearMap.IsCYBE (LieAlgebra.lieBracket R (BlockWitt R q)) P := by
  rw [RotaBaxter.isLieRotaBaxterOp_iff, LinearMap.isCYBE_iff]
  exact forall₂_congr fun _ _ ↦ by
    simp only [zero_smul, add_zero, LieAlgebra.lieBracket_apply, map_add, eq_comm]

/-- Basis reduction of `RotaBaxter.IsLieRotaBaxterOp (0 : R)` on `BlockWitt R q` to generator
pairs. -/
theorem isLieRotaBaxterOp_zero_iff_L {R : Type*} [CommRing R] {q : R}
    {P : BlockWitt R q →ₗ[R] BlockWitt R q} :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) P ↔
      ∀ m i n j : ℤ, ⁅P (L R q m i), P (L R q n j)⁆ =
        P (⁅P (L R q m i), L R q n j⁆ + ⁅L R q m i, P (L R q n j)⁆) := by
  rw [RotaBaxter.isLieRotaBaxterOp_iff]
  refine ⟨fun h m i n j ↦ by simpa using h (L R q m i) (L R q n j), fun h ↦ ?_⟩
  let lhs : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
    LinearMap.mk₂ R (fun x y ↦ ⁅P x, P y⁆)
      (fun _ _ _ ↦ by simp only [map_add, add_lie]) (fun _ _ _ ↦ by simp only [map_smul, smul_lie])
      (fun _ _ _ ↦ by simp only [map_add, lie_add]) (fun _ _ _ ↦ by simp only [map_smul, lie_smul])
  let rhs : BlockWitt R q →ₗ[R] BlockWitt R q →ₗ[R] BlockWitt R q :=
    LinearMap.mk₂ R (fun x y ↦ P (⁅P x, y⁆ + ⁅x, P y⁆))
      (fun _ _ _ ↦ by simp only [map_add, add_lie, add_add_add_comm])
      (fun _ _ _ ↦ by simp only [map_smul, smul_lie, ← smul_add])
      (fun _ _ _ ↦ by simp only [map_add, lie_add, add_add_add_comm])
      (fun _ _ _ ↦ by simp only [map_smul, lie_smul, ← smul_add])
  have heq : lhs = rhs := bilinearMap_ext_L h
  intro x y; simpa [lhs, rhs] using DFunLike.congr_fun (DFunLike.congr_fun heq x) y

/-- An `R`-linear endomorphism `P` of `BlockWitt R q` is *homogeneous of degree* `(k, k')` if it
maps each homogeneous component `grading R q d` into `grading R q (d + (k, k'))`. -/
def IsHomogeneousOfDegree {R : Type*} [Semiring R] {q : R} (k k' : ℤ)
    (P : BlockWitt R q →ₗ[R] BlockWitt R q) : Prop :=
  ∀ d : ℤ × ℤ, ∀ x ∈ grading R q d, P x ∈ grading R q (d + (k, k'))

/-- Definitional unfolding of `IsHomogeneousOfDegree`. -/
theorem isHomogeneousOfDegree_def {R : Type*} [Semiring R] {q : R} (k k' : ℤ)
    (P : BlockWitt R q →ₗ[R] BlockWitt R q) :
    IsHomogeneousOfDegree k k' P =
      ∀ d : ℤ × ℤ, ∀ x ∈ grading R q d, P x ∈ grading R q (d + (k, k')) := rfl

@[simp, grind =] theorem isHomogeneousOfDegree_iff {R : Type*} [Semiring R] {q : R} {k k' : ℤ}
    {P : BlockWitt R q →ₗ[R] BlockWitt R q} :
    IsHomogeneousOfDegree k k' P ↔
      ∀ d : ℤ × ℤ, ∀ x ∈ grading R q d, P x ∈ grading R q (d + (k, k')) := Iff.rfl

/-- Homogeneous `R`-linear endomorphism of `BlockWitt R q` of degree `(k, k')` with scalar profile
`f : ℤ × ℤ → R`, sending `L(m, i)` to `f(m, i) • L(m + k, i + k')`. -/
noncomputable def homOp {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (f : ℤ × ℤ → R) :
    BlockWitt R q →ₗ[R] BlockWitt R q :=
  liftL fun m i ↦ f (m, i) • L R q (m + k) (i + k')

/-- Definitional unfolding of `homOp`. -/
theorem homOp_def {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (f : ℤ × ℤ → R) :
    homOp (R := R) (q := q) k k' f = liftL fun m i ↦ f (m, i) • L R q (m + k) (i + k') := rfl

@[simp, grind =] theorem homOp_L {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (f : ℤ × ℤ → R)
    (m i : ℤ) : homOp (R := R) (q := q) k k' f (L R q m i) = f (m, i) • L R q (m + k) (i + k') := by
  simp [homOp_def]

@[simp, grind =] theorem homOp_zero {R : Type*} [Semiring R] {q : R} (k k' : ℤ) :
    homOp (R := R) (q := q) k k' 0 = 0 := linearMap_ext_L fun _ _ ↦ by simp

/-- The profile-to-operator assignment `f ↦ homOp k k' f` is injective. -/
theorem homOp_injective {R : Type*} [Semiring R] {q : R} (k k' : ℤ) :
    Function.Injective (homOp (R := R) (q := q) k k') := by
  intro f₁ f₂ h; ext ⟨m, i⟩; simpa using DFunLike.congr_fun h (L R q m i)

/-- Every operator `homOp k k' f` is homogeneous of degree `(k, k')`. -/
theorem isHomogeneousOfDegree_homOp {R : Type*} [Semiring R] {q : R} (k k' : ℤ)
    (f : ℤ × ℤ → R) : IsHomogeneousOfDegree k k' (homOp (R := R) (q := q) k k' f) := by
  rintro ⟨m, i⟩ x hx; obtain ⟨c, rfl⟩ := eq_smul_L_of_mem_grading.mp hx; rw [map_smul, homOp_L]
  exact Submodule.smul_mem _ c (Submodule.smul_mem _ (f (m, i)) (L_mem_grading (m + k) (i + k')))

/-- `P` is homogeneous of degree `(k, k')` iff `P = homOp k k' f` for a unique profile `f`. -/
theorem isHomogeneousOfDegree_iff_existsUnique_homOp {R : Type*} [Semiring R] {q : R}
    {k k' : ℤ} {P : BlockWitt R q →ₗ[R] BlockWitt R q} :
    IsHomogeneousOfDegree k k' P ↔ ∃! f : ℤ × ℤ → R, P = homOp (R := R) (q := q) k k' f := by
  refine ⟨fun hP ↦ ?_, fun ⟨f, hf, _⟩ ↦ hf ▸ isHomogeneousOfDegree_homOp k k' f⟩
  have hrep : P = homOp k k' (fun p ↦ (P (L R q p.1 p.2)).coeff (p.1 + k, p.2 + k')) :=
    linearMap_ext_L fun m i ↦ by
      rw [homOp_L]; exact eq_coeff_smul_L_of_mem_grading (hP (m, i) (L R q m i) (L_mem_grading m i))
  exact ⟨_, hrep, fun _ hf' ↦ homOp_injective k k' (hf'.symm.trans hrep)⟩

/-- Scalar profile supported on the vertical line `m = a` with 1D profile `g : ℤ → R`. -/
def vertLineProfile {R : Type*} [Zero R] (a : ℤ) (g : ℤ → R) : ℤ × ℤ → R :=
  fun p ↦ if p.1 = a then g p.2 else 0

/-- Definitional unfolding of `vertLineProfile`. -/
theorem vertLineProfile_def {R : Type*} [Zero R] (a : ℤ) (g : ℤ → R) :
    vertLineProfile a g = fun p ↦ if p.1 = a then g p.2 else 0 := rfl

@[simp, grind =] theorem vertLineProfile_apply {R : Type*} [Zero R] (a : ℤ) (g : ℤ → R)
    (p : ℤ × ℤ) : vertLineProfile a g p = if p.1 = a then g p.2 else 0 := rfl

/-- Scalar profile supported on the critical line `m = -k` with 1D profile `g : ℤ → R`. -/
def lineProfile {R : Type*} [Zero R] (k : ℤ) (g : ℤ → R) : ℤ × ℤ → R := vertLineProfile (-k) g

/-- Definitional unfolding of `lineProfile`. -/
theorem lineProfile_def {R : Type*} [Zero R] (k : ℤ) (g : ℤ → R) :
    lineProfile k g = vertLineProfile (-k) g := rfl

@[simp, grind =] theorem lineProfile_apply {R : Type*} [Zero R] (k : ℤ) (g : ℤ → R) (p : ℤ × ℤ) :
    lineProfile k g p = if p.1 = -k then g p.2 else 0 := rfl

/-- Homogeneous operator of degree `(k, k')` supported on the vertical line `m = a`. -/
noncomputable def vertLineOp {R : Type*} [Semiring R] {q : R} (k k' a : ℤ) (g : ℤ → R) :
    BlockWitt R q →ₗ[R] BlockWitt R q := homOp k k' (vertLineProfile a g)

/-- Definitional unfolding of `vertLineOp`. -/
theorem vertLineOp_def {R : Type*} [Semiring R] {q : R} (k k' a : ℤ) (g : ℤ → R) :
    vertLineOp (R := R) (q := q) k k' a g = homOp k k' (vertLineProfile a g) := rfl

@[simp, grind =] theorem vertLineOp_L {R : Type*} [Semiring R] {q : R} (k k' a : ℤ) (g : ℤ → R)
    (m i : ℤ) : vertLineOp (R := R) (q := q) k k' a g (L R q m i) =
      if m = a then g i • L R q (a + k) (i + k') else 0 := by
  rw [vertLineOp_def, homOp_L, vertLineProfile_apply]; split_ifs with hm
  · subst hm; rfl
  · simp

/-- Homogeneous operator of degree `(k, k')` supported on the critical line `m = -k`. -/
noncomputable def lineOp {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (g : ℤ → R) :
    BlockWitt R q →ₗ[R] BlockWitt R q := homOp k k' (lineProfile k g)

/-- Definitional unfolding of `lineOp`. -/
theorem lineOp_def {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (g : ℤ → R) :
    lineOp (R := R) (q := q) k k' g = homOp k k' (lineProfile k g) := rfl

/-- `BlockWitt.lineOp` coincides with `BlockWitt.vertLineOp` at `a = -k`. -/
theorem lineOp_eq_vertLineOp {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (g : ℤ → R) :
    lineOp (R := R) (q := q) k k' g = vertLineOp k k' (-k) g := rfl

@[simp, grind =] theorem lineOp_L {R : Type*} [Semiring R] {q : R} (k k' : ℤ) (g : ℤ → R)
    (m i : ℤ) : lineOp (R := R) (q := q) k k' g (L R q m i) =
      if m = -k then g i • L R q 0 (i + k') else 0 := by
  rw [lineOp_eq_vertLineOp, vertLineOp_L, neg_add_cancel]

end HomogeneousOperators

section FunctionalEquations

/-- Exact shifted functional equation characterizing when `homOp k k' f` is a weight-zero
Lie Rota--Baxter operator on `BlockWitt R q`. -/
def IsShiftedRBEq {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (f : ℤ × ℤ → R) : Prop :=
  ∀ m i n j : ℤ,
    f (m, i) * f (n, j) * (((n + k : ℤ) : R) * (((i + k' : ℤ) : R) + q) -
        ((m + k : ℤ) : R) * (((j + k' : ℤ) : R) + q)) =
      f (m + n + k, i + j + k') *
        (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) +
          f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q)))

/-- Definitional unfolding of `IsShiftedRBEq`. -/
theorem isShiftedRBEq_def {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (f : ℤ × ℤ → R) :
    IsShiftedRBEq q k k' f = ∀ m i n j : ℤ,
      f (m, i) * f (n, j) * (((n + k : ℤ) : R) * (((i + k' : ℤ) : R) + q) -
          ((m + k : ℤ) : R) * (((j + k' : ℤ) : R) + q)) =
        f (m + n + k, i + j + k') *
          (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) +
            f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q))) :=
  rfl

@[simp, grind =] theorem isShiftedRBEq_iff {R : Type*} [CommRing R] {q : R} {k k' : ℤ}
    {f : ℤ × ℤ → R} : IsShiftedRBEq q k k' f ↔ ∀ m i n j : ℤ,
      f (m, i) * f (n, j) * (((n + k : ℤ) : R) * (((i + k' : ℤ) : R) + q) -
          ((m + k : ℤ) : R) * (((j + k' : ℤ) : R) + q)) =
        f (m + n + k, i + j + k') *
          (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) +
            f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q))) :=
  Iff.rfl

/-- Exact 1D functional equation along the critical line `m = -k` for weight-zero Lie
Rota--Baxter operators when `k ≠ 0`. -/
def IsLineRBEq {R : Type*} [CommRing R] (q : R) (k' : ℤ) (g : ℤ → R) : Prop :=
  ∀ i j : ℤ,
    g (i + j + k') * ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j) = 0

/-- Definitional unfolding of `IsLineRBEq`. -/
theorem isLineRBEq_def {R : Type*} [CommRing R] (q : R) (k' : ℤ) (g : ℤ → R) :
    IsLineRBEq q k' g = ∀ i j : ℤ,
      g (i + j + k') * ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j) = 0 :=
  rfl

@[simp, grind =] theorem isLineRBEq_iff {R : Type*} [CommRing R] {q : R} {k' : ℤ} {g : ℤ → R} :
    IsLineRBEq q k' g ↔ ∀ i j : ℤ,
      g (i + j + k') * ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j) = 0 :=
  Iff.rfl

/-- Literal 2D functional equation written in `main.tex:214-224`, with unshifted
left-hand bracket indices `n(i + q) - m(j + q)` and `-` before `f(n, j)` on the right. -/
def IsPaperRBEq {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (f : ℤ × ℤ → R) : Prop :=
  ∀ m i n j : ℤ,
    f (m, i) * f (n, j) * ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) =
      f (m + n + k, i + j + k') *
        (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) -
          f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q)))

/-- Definitional unfolding of `IsPaperRBEq`. -/
theorem isPaperRBEq_def {R : Type*} [CommRing R] (q : R) (k k' : ℤ) (f : ℤ × ℤ → R) :
    IsPaperRBEq q k k' f = ∀ m i n j : ℤ,
      f (m, i) * f (n, j) * ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) =
        f (m + n + k, i + j + k') *
          (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) -
            f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q))) :=
  rfl

@[simp, grind =] theorem isPaperRBEq_iff {R : Type*} [CommRing R] {q : R} {k k' : ℤ}
    {f : ℤ × ℤ → R} : IsPaperRBEq q k k' f ↔ ∀ m i n j : ℤ,
      f (m, i) * f (n, j) * ((n : R) * ((i : R) + q) - (m : R) * ((j : R) + q)) =
        f (m + n + k, i + j + k') *
          (f (m, i) * ((n : R) * (((i + k' : ℤ) : R) + q) - ((m + k : ℤ) : R) * ((j : R) + q)) -
            f (n, j) * (((n + k : ℤ) : R) * ((i : R) + q) - (m : R) * (((j + k' : ℤ) : R) + q))) :=
  Iff.rfl

/-- Literal 1D non-resonant functional equation written in `main.tex:71`
and `main.tex:149`. -/
def IsPaperNonresEq {R : Type*} [CommRing R] (q : R) (k' : ℤ) (g : ℤ → R) : Prop :=
  ∀ i j : ℤ, ((i : R) - (j : R)) * g i * g j =
    g (i + j + k') * ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j)

/-- Definitional unfolding of `IsPaperNonresEq`. -/
theorem isPaperNonresEq_def {R : Type*} [CommRing R] (q : R) (k' : ℤ) (g : ℤ → R) :
    IsPaperNonresEq q k' g = ∀ i j : ℤ, ((i : R) - (j : R)) * g i * g j =
      g (i + j + k') * ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j) := rfl

@[simp, grind =] theorem isPaperNonresEq_iff {R : Type*} [CommRing R] {q : R} {k' : ℤ}
    {g : ℤ → R} : IsPaperNonresEq q k' g ↔ ∀ i j : ℤ, ((i : R) - (j : R)) * g i * g j =
      g (i + j + k') * ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j) :=
  Iff.rfl

/-- Over any commutative ring `R`, `homOp k k' f` is a weight-zero Lie Rota--Baxter operator on
`BlockWitt R q` iff `f` satisfies `IsShiftedRBEq q k k' f`. -/
theorem isLieRotaBaxterOp_zero_homOp_iff {R : Type*} [CommRing R] {q : R} {k k' : ℤ}
    {f : ℤ × ℤ → R} :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (homOp (R := R) (q := q) k k' f) ↔
      IsShiftedRBEq q k k' f := by
  rw [isLieRotaBaxterOp_zero_iff_L, isShiftedRBEq_iff]
  refine forall₄_congr fun m i n j ↦ ?_
  simp only [homOp_L, smul_lie, lie_smul, lie_L_L, map_smul, smul_smul,
    show m + k + (n + k) = m + n + 2 * k by omega,
    show i + k' + (j + k') = i + j + 2 * k' by omega,
    show m + k + n = m + n + k by omega, show i + k' + j = i + j + k' by omega,
    show m + (n + k) = m + n + k by omega, show i + (j + k') = i + j + k' by omega,
    show m + n + k + k = m + n + 2 * k by omega, show i + j + k' + k' = i + j + 2 * k' by omega,
    ← add_smul, smul_L_eq_smul_L_iff]
  constructor <;> intro h <;> linear_combination h

/-- Over any integral domain `R`, `lineOp k k' g` with `k ≠ 0` is a weight-zero Lie Rota--Baxter
operator iff `g` satisfies `IsLineRBEq q k' g`. -/
theorem isLieRotaBaxterOp_zero_lineOp_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {q : R} {k k' : ℤ} (hk : k ≠ 0) {g : ℤ → R} :
    RotaBaxter.IsLieRotaBaxterOp (0 : R) (lineOp (R := R) (q := q) k k' g) ↔
      IsLineRBEq q k' g := by
  rw [lineOp_def, isLieRotaBaxterOp_zero_homOp_iff, isShiftedRBEq_iff, isLineRBEq_iff]
  constructor
  · intro hS i j
    have h := hS (-k) i (-k) j
    simp only [lineProfile_apply, reduceIte, show -k + -k + k = -k by omega,
      show (-k + k : ℤ) = 0 by omega, Int.cast_zero, zero_mul, sub_zero, sub_self, mul_zero,
      Int.cast_neg, neg_mul, sub_neg_eq_add] at h
    have h' : (k : R) * (g (i + j + k') *
        ((((i + k' : ℤ) : R) + q) * g i - (((j + k' : ℤ) : R) + q) * g j)) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (Int.cast_ne_zero.mpr hk)
  · intro hL m i n j
    by_cases hm : m = -k <;> by_cases hn : n = -k
    · subst hm hn
      have hij := hL i j; have hji := hL j i
      rw [add_comm j i] at hji
      simp only [lineProfile_apply, reduceIte, show -k + -k + k = -k by omega,
        show (-k + k : ℤ) = 0 by omega, Int.cast_zero, zero_mul, sub_zero, sub_self, mul_zero,
        Int.cast_neg, neg_mul, sub_neg_eq_add]
      linear_combination (k : R) * hij
    · subst hm; simp [lineProfile_apply, hn]
    · subst hn; simp [lineProfile_apply, hm]
    · simp [lineProfile_apply, hm, hn]

/-- Over any commutative ring `R`, a homogeneous operator `homOp k k' f` on `BlockWitt R q` solves
the classical Yang--Baxter equation on `BlockWitt R q` iff `f` satisfies `IsShiftedRBEq`. -/
theorem isCYBE_homOp_iff {R : Type*} [CommRing R] {q : R} {k k' : ℤ} {f : ℤ × ℤ → R} :
    LinearMap.IsCYBE (LieAlgebra.lieBracket R (BlockWitt R q))
        (homOp (R := R) (q := q) k k' f) ↔
      IsShiftedRBEq q k k' f :=
  (isLieRotaBaxterOp_zero_iff_isCYBE _).symm.trans isLieRotaBaxterOp_zero_homOp_iff

/-- Over any commutative ring `R`, a homogeneous operator `homOp k k' f` on `BlockWitt R q` is an
adjoint Kupershmidt `O`-operator iff `f` satisfies `IsShiftedRBEq q k k' f`. -/
theorem isKupershmidtOOperator_homOp_iff {R : Type*} [CommRing R] {q : R} {k k' : ℤ}
    {f : ℤ × ℤ → R} :
    PaperLib.LieModule.IsKupershmidtOOperator (R := R) (L := BlockWitt R q) (V := BlockWitt R q)
        (homOp (R := R) (q := q) k k' f) ↔
      IsShiftedRBEq q k k' f :=
  (PaperLib.LieModule.isKupershmidtOOperator_adjoint_iff_isCYBE _).trans isCYBE_homOp_iff

end FunctionalEquations

end BlockWitt

/-- For every parameter `q : ℂ` and every integral degree `(k, k') : ℤ × ℤ`, there exists a
nonzero homogeneous weight-zero Lie Rota--Baxter operator `P` of degree `(k, k')` on
`BlockWitt ℂ q` (`P (L(-k, -k')) = L(0, 0)` and `0` on other basis elements). -/
theorem exists_nontrivial_homogeneous_rb_of_degree (q : ℂ) (k k' : ℤ) :
    ∃ P : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q,
      P ≠ 0 ∧ BlockWitt.IsHomogeneousOfDegree k k' P ∧ RotaBaxter.IsLieRotaBaxterOp (0 : ℂ) P := by
  let f : ℤ × ℤ → ℂ := fun p ↦ if p = (-k, -k') then 1 else 0
  refine ⟨BlockWitt.homOp k k' f, ?_, BlockWitt.isHomogeneousOfDegree_homOp k k' f, ?_⟩
  · intro h0
    have hval :=
      congrArg (fun φ : BlockWitt ℂ q →ₗ[ℂ] BlockWitt ℂ q ↦ φ (BlockWitt.L ℂ q (-k) (-k'))) h0
    simp only [BlockWitt.homOp_L, f, reduceIte, one_smul, LinearMap.zero_apply] at hval
    exact BlockWitt.L_ne_zero (-k + k) (-k' + k') hval
  · rw [BlockWitt.isLieRotaBaxterOp_zero_homOp_iff, BlockWitt.isShiftedRBEq_iff]
    intro m i n j
    by_cases hm : (m, i) = (-k, -k') <;> by_cases hn : (n, j) = (-k, -k')
    · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hn with ⟨rfl, rfl⟩
      simp [f]
    · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      simp [f, hn]
    · rcases Prod.mk.inj hn with ⟨rfl, rfl⟩
      simp [f, hm]
    · simp [f, hm, hn]

end

end Papers.arxiv_2512_12093
