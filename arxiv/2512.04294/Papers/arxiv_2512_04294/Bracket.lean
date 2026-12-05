module

/- Source paper attribution (adapted work): Mohsen Ben Abdallah and Marwa Ennaceur,
   "Classification of Homogeneous Odd Rota--Baxter Operators on a Modified Witt-Type Lie
   Superalgebra", arXiv:2512.04294 (https://arxiv.org/abs/2512.04294), DOI:
   10.1016/j.geomphys.2026.105833, Copyright © 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Adapted/modified into Lean 4 formalization; no endorsement implied. -/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.RotaBaxter.Basic
public import Papers.arxiv_2512_04294.Defs

/-!
# Modified Witt-Type Lie Superalgebra: Superbracket, Operators, and Induced Varieties

Lie superbracket, `LieRing`/`LieAlgebra`/`LieSuperalgebra` instances, weight-zero Rota--Baxter
operators (as an abbreviation for `RotaBaxter.IsLieRotaBaxterOp 0`), homogeneous odd operators
$R_k$, the functional equation predicates `(LL)`, `(GG)`, `(LG)`, Witt derivations (with canonical
bridge to Mathlib's `LieDerivation`), invariant bilinear forms, and graded left pre-Lie and super
dendriform predicates for the modified Witt-type Lie superalgebra
$W = W_{\bar{0}} \oplus W_{\bar{1}}$.

## Main declarations

- `Papers.arxiv_2512_04294.ModifiedWitt.bracketMap`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lie_L_L`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lie_L_G`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lie_G_L`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lie_G_G`,
  `Papers.arxiv_2512_04294.ModifiedWitt.lieSuperalgebra_bracket_eq`: bilinear superbracket and
  `LieRing`, `LieAlgebra`, and `LieSuperalgebra` instances.
- `Papers.arxiv_2512_04294.ModifiedWitt.IsWeightZeroRotaBaxter`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWeightZeroRotaBaxter_iff_LG`,
  `Papers.arxiv_2512_04294.ModifiedWitt.oddOp`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isHomogeneous_oddOp`,
  `Papers.arxiv_2512_04294.ModifiedWitt.IsLL`,
  `Papers.arxiv_2512_04294.ModifiedWitt.IsGG`,
  `Papers.arxiv_2512_04294.ModifiedWitt.IsLG`: weight-zero Rota--Baxter operators, odd
  homogeneous operators $R_k$, and functional equation predicates.
- `Papers.arxiv_2512_04294.ModifiedWitt.IsWittDerivation`,
  `Papers.arxiv_2512_04294.ModifiedWitt.IsWittDerivation.toLieDerivation`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWittDerivation_iff_exists_lieDerivation`,
  `Papers.arxiv_2512_04294.ModifiedWitt.isWittDerivation_iff_LG`,
  `Papers.arxiv_2512_04294.ModifiedWitt.IsInvariantBilinForm`: derivations, bridge to
  `LieDerivation`, and invariant bilinear forms.
- `Papers.arxiv_2512_04294.IsLeftPreLieSuper`,
  `Papers.arxiv_2512_04294.IsSuperDendriform`: graded left pre-Lie and super dendriform
  algebra predicates.

## Source correspondence

- `main.tex`:
  - Section 1: defining Lie superbrackets $[L_m, L_n] = (m - n) L_{m+n}$,
    $[L_m, G_n] = (m - n - 1) G_{m+n}$, $[G_m, L_n] = (m - n + 1) G_{m+n}$, and $[G_m, G_n] = 0$.
  - Section 2.2 (Equation (1), (LL), (GG), (LG)): homogeneous odd
    operators $R_k$, weight-zero Rota--Baxter identity, and functional equations (LL), (GG), (LG).
  - Section 3 (Remark 3.3) and Section 4 (Proposition 4.1): invariant bilinear
    forms and derivations of $W$.
  - Section 5 (Proposition 5.1) and Section 6: super pre-Lie and super dendriform
    algebra definitions.
-/

@[expose] public section

namespace Papers.arxiv_2512_04294

namespace ModifiedWitt

section BracketAndLie

/-- Bilinear superbracket on `ModifiedWitt R` defined by `[L_m, L_n] = (m - n) L_{m+n}`,
`[L_m, G_n] = (m - n - 1) G_{m+n}`, `[G_m, L_n] = (m - n + 1) G_{m+n}`, and `[G_m, G_n] = 0`. -/
noncomputable def bracketMap {R : Type*} [CommRing R] :
    ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  liftLG
    (fun m ↦ liftLG (fun n ↦ ((m - n : ℤ) : R) • L R (m + n))
      (fun n ↦ ((m - n - 1 : ℤ) : R) • G R (m + n)))
    (fun m ↦ liftLG (fun n ↦ ((m - n + 1 : ℤ) : R) • G R (m + n))
      (fun _ ↦ 0))

/-- Definitional unfolding of `bracketMap`. -/
theorem bracketMap_def {R : Type*} [CommRing R] :
    bracketMap (R := R) =
      liftLG
        (fun m ↦ liftLG (fun n ↦ ((m - n : ℤ) : R) • L R (m + n))
          (fun n ↦ ((m - n - 1 : ℤ) : R) • G R (m + n)))
        (fun m ↦ liftLG (fun n ↦ ((m - n + 1 : ℤ) : R) • G R (m + n))
          (fun _ ↦ 0)) := rfl

private theorem bracketMap_L_L {R : Type*} [CommRing R] (m n : ℤ) :
    bracketMap (L R m) (L R n) = ((m - n : ℤ) : R) • L R (m + n) := by
  simp [bracketMap_def]

private theorem bracketMap_L_G {R : Type*} [CommRing R] (m n : ℤ) :
    bracketMap (L R m) (G R n) = ((m - n - 1 : ℤ) : R) • G R (m + n) := by
  simp [bracketMap_def]

private theorem bracketMap_G_L {R : Type*} [CommRing R] (m n : ℤ) :
    bracketMap (G R m) (L R n) = ((m - n + 1 : ℤ) : R) • G R (m + n) := by
  simp [bracketMap_def]

private theorem bracketMap_G_G {R : Type*} [CommRing R] (m n : ℤ) :
    bracketMap (G R m) (G R n) = 0 := by
  simp [bracketMap_def]

private lemma bracketMap_skew {R : Type*} [CommRing R] (x y : ModifiedWitt R) :
    bracketMap x y = -bracketMap y x := by
  have h : (bracketMap (R := R)) = -(bracketMap (R := R)).flip := by
    refine bilinearMap_ext_LG ?_ ?_ ?_ ?_
    · intro m n
      simp only [LinearMap.neg_apply, LinearMap.flip_apply, bracketMap_L_L, ← neg_smul]
      rw [add_comm n m]
      congr 1
      push_cast
      ring
    · intro m n
      simp only [LinearMap.neg_apply, LinearMap.flip_apply, bracketMap_L_G, bracketMap_G_L,
        ← neg_smul]
      rw [add_comm n m]
      congr 1
      push_cast
      ring
    · intro m n
      simp only [LinearMap.neg_apply, LinearMap.flip_apply, bracketMap_G_L, bracketMap_L_G,
        ← neg_smul]
      rw [add_comm n m]
      congr 1
      push_cast
      ring
    · intro m n
      simp [bracketMap_G_G]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

private lemma finset_sum_skew_self {M : Type*} [AddCommGroup M] (s : Finset ℤ)
    (f : ℤ → ℤ → M) (hdiag : ∀ m : ℤ, f m m = 0)
    (hskew : ∀ m n : ℤ, f m n + f n m = 0) :
    (∑ m ∈ s, ∑ n ∈ s, f m n) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib, hdiag a, zero_add, ih, add_zero]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun n _ ↦ hskew a n

private lemma bracketMap_eq_zero_of_odd {R : Type*} [CommRing R] {x y : ModifiedWitt R}
    (hx : x.evenPart = 0) (hy : y.evenPart = 0) : bracketMap x y = 0 := by
  rw [eq_sum x, eq_sum y, hx, hy]
  simp only [Finsupp.sum_zero_index, zero_add]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    bracketMap_G_G, smul_zero, Finset.sum_const_zero]

private def evenPartAddHom (R : Type*) [AddCommMonoid R] : ModifiedWitt R →+ (ℤ →₀ R) where
  toFun := evenPart
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma bracketMap_self {R : Type*} [CommRing R] (x : ModifiedWitt R) :
    bracketMap x x = 0 := by
  let x₀ : ModifiedWitt R := x.evenPart.sum fun m c ↦ c • L R m
  let x₁ : ModifiedWitt R := x.oddPart.sum fun n c ↦ c • G R n
  have hx : x = x₀ + x₁ := eq_sum x
  have hx₀ : bracketMap x₀ x₀ = 0 := by
    simp only [x₀, Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.smul_sum]
    refine finset_sum_skew_self x.evenPart.support
      (fun m n ↦ x.evenPart m • x.evenPart n • bracketMap (L R n) (L R m)) ?_ ?_
    · intro m
      rw [bracketMap_L_L, sub_self, Int.cast_zero, zero_smul, smul_zero, smul_zero]
    · intro m n
      rw [smul_smul, smul_smul, mul_comm (x.evenPart n), bracketMap_skew (L R m) (L R n),
        smul_neg, add_neg_cancel]
  have hx₁ : bracketMap x₁ x₁ = 0 := by
    refine bracketMap_eq_zero_of_odd ?_ ?_ <;>
    · change (evenPartAddHom R) (x.oddPart.sum fun n c ↦ c • G R n) = 0
      rw [Finsupp.sum, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        change x.oddPart i • (G R i).evenPart = 0
        simp
  have hcross : bracketMap x₀ x₁ + bracketMap x₁ x₀ = 0 := by
    rw [bracketMap_skew x₁ x₀, add_neg_cancel]
  have hsplit : bracketMap (x₀ + x₁) (x₀ + x₁) =
      bracketMap x₀ x₀ + (bracketMap x₀ x₁ + bracketMap x₁ x₀) + bracketMap x₁ x₁ := by
    simp only [map_add, LinearMap.add_apply]; abel
  rw [hx, hsplit, hx₀, hx₁, hcross, zero_add, add_zero]

private lemma trilinearMap_eq_zero_LG {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] M)
    (hLLL : ∀ m n p : ℤ, F (L R m) (L R n) (L R p) = 0)
    (hLLG : ∀ m n p : ℤ, F (L R m) (L R n) (G R p) = 0)
    (hLGL : ∀ m n p : ℤ, F (L R m) (G R n) (L R p) = 0)
    (hLGG : ∀ m n p : ℤ, F (L R m) (G R n) (G R p) = 0)
    (hGLL : ∀ m n p : ℤ, F (G R m) (L R n) (L R p) = 0)
    (hGLG : ∀ m n p : ℤ, F (G R m) (L R n) (G R p) = 0)
    (hGGL : ∀ m n p : ℤ, F (G R m) (G R n) (L R p) = 0)
    (hGGG : ∀ m n p : ℤ, F (G R m) (G R n) (G R p) = 0) : F = 0 :=
  linearMap_ext_LG (fun m ↦ bilinearMap_ext_LG (hLLL m) (hLLG m) (hLGL m) (hLGG m))
    (fun m ↦ bilinearMap_ext_LG (hGLL m) (hGLG m) (hGGL m) (hGGG m))

private noncomputable def jacobiatorMap (R : Type*) [CommRing R] :
    ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            bracketMap x (bracketMap y z) - bracketMap (bracketMap x y) z -
              bracketMap y (bracketMap x z)
          map_add' := fun z₁ z₂ ↦ by simp only [map_add]; abel
          map_smul' := fun r z ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
      RingHom.id_apply, smul_sub]

private lemma bracketMap_leibniz {R : Type*} [CommRing R] (x y z : ModifiedWitt R) :
    bracketMap x (bracketMap y z) =
      bracketMap (bracketMap x y) z + bracketMap y (bracketMap x z) := by
  have hj : jacobiatorMap R = 0 := by
    refine trilinearMap_eq_zero_LG (jacobiatorMap R) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro m n p
      simp only [jacobiatorMap, LinearMap.coe_mk, AddHom.coe_mk, bracketMap_L_L, map_smul,
        LinearMap.smul_apply, smul_smul,
        show m + (n + p) = m + n + p by abel, show n + (m + p) = m + n + p by abel,
        ← sub_smul]
      rw [show (((n - p : ℤ) : R) * ((m - (n + p) : ℤ) : R) -
          ((m - n : ℤ) : R) * ((m + n - p : ℤ) : R) -
          ((m - p : ℤ) : R) * ((n - (m + p) : ℤ) : R)) = 0 by push_cast; ring, zero_smul]
    · intro m n p
      simp only [jacobiatorMap, LinearMap.coe_mk, AddHom.coe_mk, bracketMap_L_G, bracketMap_L_L,
        map_smul, LinearMap.smul_apply, smul_smul,
        show m + (n + p) = m + n + p by abel, show n + (m + p) = m + n + p by abel,
        ← sub_smul]
      rw [show (((n - p - 1 : ℤ) : R) * ((m - (n + p) - 1 : ℤ) : R) -
          ((m - n : ℤ) : R) * ((m + n - p - 1 : ℤ) : R) -
          ((m - p - 1 : ℤ) : R) * ((n - (m + p) - 1 : ℤ) : R)) = 0 by push_cast; ring, zero_smul]
    · intro m n p
      simp only [jacobiatorMap, LinearMap.coe_mk, AddHom.coe_mk, bracketMap_G_L, bracketMap_L_G,
        bracketMap_L_L, map_smul, LinearMap.smul_apply, smul_smul,
        show m + (n + p) = m + n + p by abel, show n + (m + p) = m + n + p by abel,
        ← sub_smul]
      rw [show (((n - p + 1 : ℤ) : R) * ((m - (n + p) - 1 : ℤ) : R) -
          ((m - n - 1 : ℤ) : R) * ((m + n - p + 1 : ℤ) : R) -
          ((m - p : ℤ) : R) * ((n - (m + p) + 1 : ℤ) : R)) = 0 by push_cast; ring, zero_smul]
    · intro m n p
      simp [jacobiatorMap, bracketMap_G_G, bracketMap_L_G]
    · intro m n p
      simp only [jacobiatorMap, LinearMap.coe_mk, AddHom.coe_mk, bracketMap_L_L, bracketMap_G_L,
        bracketMap_L_G, map_smul, LinearMap.smul_apply, smul_smul,
        show m + (n + p) = m + n + p by abel, show n + (m + p) = m + n + p by abel,
        ← sub_smul]
      rw [show (((n - p : ℤ) : R) * ((m - (n + p) + 1 : ℤ) : R) -
          ((m - n + 1 : ℤ) : R) * ((m + n - p + 1 : ℤ) : R) -
          ((m - p + 1 : ℤ) : R) * ((n - (m + p) - 1 : ℤ) : R)) = 0 by push_cast; ring, zero_smul]
    · intro m n p
      simp [jacobiatorMap, bracketMap_L_G, bracketMap_G_L, bracketMap_G_G]
    · intro m n p
      simp [jacobiatorMap, bracketMap_G_L, bracketMap_G_G]
    · intro m n p
      simp [jacobiatorMap, bracketMap_G_G]
  have hval := LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hj x) y) z
  simp only [jacobiatorMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
  exact eq_of_sub_eq_zero (by rw [← hval]; abel)

/-- Bracket instance on `ModifiedWitt R` given by `bracketMap`. -/
noncomputable instance instBracket {R : Type*} [CommRing R] :
    Bracket (ModifiedWitt R) (ModifiedWitt R) :=
  ⟨fun x y ↦ bracketMap x y⟩

/-- Evaluating `bracketMap x y` yields the bracket `⁅x, y⁆`. -/
@[simp, grind =] theorem bracketMap_apply {R : Type*} [CommRing R] (x y : ModifiedWitt R) :
    bracketMap x y = ⁅x, y⁆ := rfl

/-- Superbracket of two even generators: `[L_m, L_n] = (m - n) • L_{m + n}`. -/
@[simp, grind =] theorem lie_L_L {R : Type*} [CommRing R] (m n : ℤ) :
    ⁅L R m, L R n⁆ = ((m - n : ℤ) : R) • L R (m + n) :=
  bracketMap_L_L m n

/-- Superbracket of an even generator and an odd generator:
`[L_m, G_n] = (m - n - 1) • G_{m + n}`. -/
@[simp, grind =] theorem lie_L_G {R : Type*} [CommRing R] (m n : ℤ) :
    ⁅L R m, G R n⁆ = ((m - n - 1 : ℤ) : R) • G R (m + n) :=
  bracketMap_L_G m n

/-- Superbracket of an odd generator and an even generator:
`[G_m, L_n] = (m - n + 1) • G_{m + n}`. -/
@[simp, grind =] theorem lie_G_L {R : Type*} [CommRing R] (m n : ℤ) :
    ⁅G R m, L R n⁆ = ((m - n + 1 : ℤ) : R) • G R (m + n) :=
  bracketMap_G_L m n

/-- Superbracket of two odd generators vanishes: `[G_m, G_n] = 0`. -/
@[simp, grind =] theorem lie_G_G {R : Type*} [CommRing R] (m n : ℤ) :
    ⁅G R m, G R n⁆ = 0 :=
  bracketMap_G_G m n

/-- Lie ring structure on `ModifiedWitt R` (satisfied because `[W₁, W₁] = 0`). -/
noncomputable instance instLieRing {R : Type*} [CommRing R] : LieRing (ModifiedWitt R) where
  add_lie x y z := by simp only [← bracketMap_apply, map_add, LinearMap.add_apply]
  lie_add x y z := by simp only [← bracketMap_apply, map_add]
  lie_self x := by exact bracketMap_self x
  leibniz_lie x y z := by exact bracketMap_leibniz x y z

/-- Lie `R`-algebra structure on `ModifiedWitt R`. -/
noncomputable instance instLieAlgebra {R : Type*} [CommRing R] :
    LieAlgebra R (ModifiedWitt R) where
  lie_smul r x y := by simp only [← bracketMap_apply, map_smul]

private lemma bracketMap_mem_one_of_mem_one_left {R : Type*} [CommRing R] {x : ModifiedWitt R}
    (hx : x ∈ grading R 1) (y : ModifiedWitt R) : bracketMap x y ∈ grading R 1 := by
  have hx0 : x.evenPart = 0 := mem_grading_one_iff.mp hx
  rw [eq_sum x, eq_sum y, hx0, Finsupp.sum_zero_index, zero_add, Finsupp.sum, map_sum,
    LinearMap.sum_apply]
  refine sum_mem fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, map_add, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Submodule.smul_mem _ _ (add_mem (sum_mem fun j _ ↦ ?_) (sum_mem fun j _ ↦ ?_))
  · rw [map_smul, bracketMap_G_L]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (G_mem_one _))
  · rw [map_smul, bracketMap_G_G, smul_zero]
    exact zero_mem _

private lemma bracketMap_mem_zero_of_mem_zero {R : Type*} [CommRing R] {x y : ModifiedWitt R}
    (hx : x ∈ grading R 0) (hy : y ∈ grading R 0) : bracketMap x y ∈ grading R 0 := by
  have hx1 : x.oddPart = 0 := mem_grading_zero_iff.mp hx
  have hy1 : y.oddPart = 0 := mem_grading_zero_iff.mp hy
  rw [eq_sum x, eq_sum y, hx1, hy1]
  simp only [Finsupp.sum_zero_index, add_zero]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    bracketMap_L_L]
  refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ (sum_mem fun j _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (L_mem_zero _))

/-- Lie superalgebra structure on `(ModifiedWitt R, grading R)`. -/
noncomputable instance instLieSuperalgebra {R : Type*} [CommRing R] :
    LieSuperalgebra R (grading R) where
  bracket := bracketMap
  bracket_mem_grading := fun {i j x y} hx hy ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simpa only [add_zero] using bracketMap_mem_zero_of_mem_zero hx hy
    · rw [zero_add, mem_grading_one_iff]
      rw [← mem_grading_one_iff, bracketMap_skew x y]
      exact neg_mem (bracketMap_mem_one_of_mem_one_left hy x)
    · rw [add_zero]
      exact bracketMap_mem_one_of_mem_one_left hx y
    · have h0 : bracketMap x y = 0 :=
        bracketMap_eq_zero_of_odd (mem_grading_one_iff.mp hx) (mem_grading_one_iff.mp hy)
      rw [h0]
      exact zero_mem _
  bracket_skew := fun {i j x y} hx hy ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simp only [Superalgebra.koszulSign_zero_left, one_smul]; exact bracketMap_skew x y
    · simp only [Superalgebra.koszulSign_zero_left, one_smul]; exact bracketMap_skew x y
    · simp only [Superalgebra.koszulSign_zero_right, one_smul]; exact bracketMap_skew x y
    · have hxy : bracketMap x y = 0 :=
        bracketMap_eq_zero_of_odd (mem_grading_one_iff.mp hx) (mem_grading_one_iff.mp hy)
      have hyx : bracketMap y x = 0 :=
        bracketMap_eq_zero_of_odd (mem_grading_one_iff.mp hy) (mem_grading_one_iff.mp hx)
      rw [hxy, hyx, smul_zero, neg_zero]
  bracket_jacobi := fun {i j x y} z hx hy ↦ by
    rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
      rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
    · simp only [Superalgebra.koszulSign_zero_left, one_smul]
      exact bracketMap_leibniz x y z
    · simp only [Superalgebra.koszulSign_zero_left, one_smul]
      exact bracketMap_leibniz x y z
    · simp only [Superalgebra.koszulSign_zero_right, one_smul]
      exact bracketMap_leibniz x y z
    · have hxy : bracketMap x y = 0 :=
        bracketMap_eq_zero_of_odd (mem_grading_one_iff.mp hx) (mem_grading_one_iff.mp hy)
      have hyz : bracketMap y z ∈ grading R 1 := bracketMap_mem_one_of_mem_one_left hy z
      have hxz : bracketMap x z ∈ grading R 1 := bracketMap_mem_one_of_mem_one_left hx z
      have h1 : bracketMap x (bracketMap y z) = 0 :=
        bracketMap_eq_zero_of_odd (mem_grading_one_iff.mp hx) (mem_grading_one_iff.mp hyz)
      have h2 : bracketMap y (bracketMap x z) = 0 :=
        bracketMap_eq_zero_of_odd (mem_grading_one_iff.mp hy) (mem_grading_one_iff.mp hxz)
      rw [h1, hxy, h2, map_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- The `LieSuperalgebra` superbracket on `ModifiedWitt R` agrees with `⁅x, y⁆`. -/
@[simp, grind =] theorem lieSuperalgebra_bracket_eq {R : Type*} [CommRing R]
    (x y : ModifiedWitt R) : LieSuperalgebra.bracket (grading R) x y = ⁅x, y⁆ := rfl

end BracketAndLie

section OperatorsAndPredicates

/-- An `R`-linear endomorphism `P` of `ModifiedWitt R` is a weight-zero Rota--Baxter operator
if it satisfies the canonical Lie Rota--Baxter predicate `RotaBaxter.IsLieRotaBaxterOp (0 : R) P`.
-/
abbrev IsWeightZeroRotaBaxter {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) : Prop :=
  RotaBaxter.IsLieRotaBaxterOp (0 : R) P

/-- Definitional unfolding of `IsWeightZeroRotaBaxter`. -/
theorem isWeightZeroRotaBaxter_def {R : Type*} [CommRing R]
    (P : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    IsWeightZeroRotaBaxter P = RotaBaxter.IsLieRotaBaxterOp (0 : R) P := rfl

/-- Characterization of `IsWeightZeroRotaBaxter`. -/
@[grind =] theorem isWeightZeroRotaBaxter_iff {R : Type*} [CommRing R]
    {P : ModifiedWitt R →ₗ[R] ModifiedWitt R} :
    IsWeightZeroRotaBaxter P ↔
      ∀ x y : ModifiedWitt R, ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆) := by
  simp [IsWeightZeroRotaBaxter, RotaBaxter.isLieRotaBaxterOp_iff]

/-- Applying the weight-zero Rota--Baxter identity to a pair of elements. -/
theorem IsWeightZeroRotaBaxter.map_bracket {R : Type*} [CommRing R]
    {P : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hP : IsWeightZeroRotaBaxter P)
    (x y : ModifiedWitt R) : ⁅P x, P y⁆ = P (⁅P x, y⁆ + ⁅x, P y⁆) :=
  (isWeightZeroRotaBaxter_iff.mp hP) x y

/-- A linear endomorphism `P` of `ModifiedWitt R` is a weight-zero Rota--Baxter operator if and
only if the Rota--Baxter identity holds on all `(L_m, L_n)`, `(G_m, G_n)`, and `(L_m, G_n)`. -/
theorem isWeightZeroRotaBaxter_iff_LG {R : Type*} [CommRing R]
    {P : ModifiedWitt R →ₗ[R] ModifiedWitt R} :
    IsWeightZeroRotaBaxter P ↔
      (∀ m n : ℤ, ⁅P (L R m), P (L R n)⁆ = P (⁅P (L R m), L R n⁆ + ⁅L R m, P (L R n)⁆)) ∧
      (∀ m n : ℤ, ⁅P (G R m), P (G R n)⁆ = P (⁅P (G R m), G R n⁆ + ⁅G R m, P (G R n)⁆)) ∧
      (∀ m n : ℤ, ⁅P (L R m), P (G R n)⁆ = P (⁅P (L R m), G R n⁆ + ⁅L R m, P (G R n)⁆)) := by
  rw [isWeightZeroRotaBaxter_iff]
  refine ⟨fun h ↦ ⟨fun m n ↦ h _ _, fun m n ↦ h _ _, fun m n ↦ h _ _⟩, fun ⟨hLL, hGG, hLG⟩ ↦ ?_⟩
  let lhs : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
    LinearMap.mk₂ R (fun x y ↦ ⁅P x, P y⁆)
      (fun x₁ x₂ y ↦ by simp only [map_add, add_lie])
      (fun r x y ↦ by simp only [map_smul, smul_lie])
      (fun x y₁ y₂ ↦ by simp only [map_add, lie_add])
      (fun r x y ↦ by simp only [map_smul, lie_smul])
  let rhs : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
    LinearMap.mk₂ R (fun x y ↦ P (⁅P x, y⁆ + ⁅x, P y⁆))
      (fun x₁ x₂ y ↦ by simp only [map_add, add_lie, add_add_add_comm])
      (fun r x y ↦ by simp only [map_smul, smul_lie, ← smul_add])
      (fun x y₁ y₂ ↦ by simp only [map_add, lie_add, add_add_add_comm])
      (fun r x y ↦ by simp only [map_smul, lie_smul, ← smul_add])
  have heq : lhs = rhs := by
    refine bilinearMap_ext_LG hLL hLG (fun m n ↦ ?_) hGG
    change ⁅P (G R m), P (L R n)⁆ = P (⁅P (G R m), L R n⁆ + ⁅G R m, P (L R n)⁆)
    have hswap := hLG n m
    rw [← lie_skew (P (G R m)) (P (L R n)), hswap, ← map_neg, neg_add,
      ← lie_skew (P (L R n)) (G R m), ← lie_skew (L R n) (P (G R m)), neg_neg, neg_neg, add_comm]
  exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- Homogeneous odd operator `R_k` of degree shift `k : ℤ` determined by coefficient sequences
`f, g : ℤ → R` via `L_m ↦ f (m + k) • G_{m + k}` and `G_n ↦ g (n + k) • L_{n + k}`. -/
noncomputable def oddOp {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) :
    ModifiedWitt R →ₗ[R] ModifiedWitt R :=
  liftLG (fun m ↦ f (m + k) • G R (m + k)) (fun n ↦ g (n + k) • L R (n + k))

/-- Definitional unfolding of `oddOp`. -/
theorem oddOp_def {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) :
    oddOp k f g =
      liftLG (fun m ↦ f (m + k) • G R (m + k)) (fun n ↦ g (n + k) • L R (n + k)) := rfl

/-- Action of `oddOp k f g` on the even generator `L R m`. -/
@[simp, grind =] theorem oddOp_L {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (m : ℤ) :
    oddOp k f g (L R m) = f (m + k) • G R (m + k) := by
  simp [oddOp_def]

/-- Action of `oddOp k f g` on the odd generator `G R n`. -/
@[simp, grind =] theorem oddOp_G {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) (n : ℤ) :
    oddOp k f g (G R n) = g (n + k) • L R (n + k) := by
  simp [oddOp_def]

/-- Every operator `oddOp k f g` is homogeneous of odd parity `1` on `(ModifiedWitt R, grading R)`.
-/
theorem isHomogeneous_oddOp {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) :
    TauCeti.LinearMap.IsHomogeneous (oddOp k f g) (grading R) (grading R) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i x hx
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
  · have hx1 : x.oddPart = 0 := mem_grading_zero_iff.mp hx
    rw [zero_add, eq_sum x, hx1, Finsupp.sum_zero_index, add_zero, Finsupp.sum, map_sum]
    refine sum_mem fun m _ ↦ ?_
    rw [map_smul, oddOp_L]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (G_mem_one (m + k)))
  · have hx0 : x.evenPart = 0 := mem_grading_one_iff.mp hx
    rw [show (1 : ZMod 2) + 1 = 0 by decide, eq_sum x, hx0, Finsupp.sum_zero_index, zero_add,
      Finsupp.sum, map_sum]
    refine sum_mem fun n _ ↦ ?_
    rw [map_smul, oddOp_G]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (L_mem_zero (n + k)))

/-- The `(LL)` functional equation for a homogeneous odd Rota--Baxter operator `oddOp k f g`. -/
def IsLL {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) : Prop :=
  ∀ m n : ℤ, g (m + n) * (((m - n + k + 1 : ℤ) : R) * f m + ((m - n - k - 1 : ℤ) : R) * f n) = 0

/-- Definitional unfolding of `IsLL`. -/
theorem isLL_def {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) :
    IsLL k f g =
      (∀ m n : ℤ,
        g (m + n) * (((m - n + k + 1 : ℤ) : R) * f m + ((m - n - k - 1 : ℤ) : R) * f n) = 0) :=
  rfl

/-- Characterization of `IsLL`. -/
@[simp, grind =] theorem isLL_iff {R : Type*} [CommRing R] {k : ℤ} {f g : ℤ → R} :
    IsLL k f g ↔
      ∀ m n : ℤ,
        g (m + n) * (((m - n + k + 1 : ℤ) : R) * f m + ((m - n - k - 1 : ℤ) : R) * f n) = 0 :=
  Iff.rfl

/-- The `(GG)` functional equation for a homogeneous odd Rota--Baxter operator `oddOp k f g`. -/
def IsGG {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) : Prop :=
  ∀ m n : ℤ,
    ((m - n : ℤ) : R) * g m * g n =
      g (m + n) * (((m - n + k - 1 : ℤ) : R) * g m + ((m - n - k + 1 : ℤ) : R) * g n)

/-- Definitional unfolding of `IsGG`. -/
theorem isGG_def {R : Type*} [CommRing R] (k : ℤ) (g : ℤ → R) :
    IsGG k g =
      (∀ m n : ℤ,
        ((m - n : ℤ) : R) * g m * g n =
          g (m + n) * (((m - n + k - 1 : ℤ) : R) * g m + ((m - n - k + 1 : ℤ) : R) * g n)) := rfl

/-- Characterization of `IsGG`. -/
@[simp, grind =] theorem isGG_iff {R : Type*} [CommRing R] {k : ℤ} {g : ℤ → R} :
    IsGG k g ↔
      ∀ m n : ℤ,
        ((m - n : ℤ) : R) * g m * g n =
          g (m + n) * (((m - n + k - 1 : ℤ) : R) * g m + ((m - n - k + 1 : ℤ) : R) * g n) :=
  Iff.rfl

/-- The `(LG)` functional equation for a homogeneous odd Rota--Baxter operator `oddOp k f g`. -/
def IsLG {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) : Prop :=
  ∀ m n : ℤ, ((m - n + 1 : ℤ) : R) * f m * g n = ((m - n - k : ℤ) : R) * f (m + n) * g n

/-- Definitional unfolding of `IsLG`. -/
theorem isLG_def {R : Type*} [CommRing R] (k : ℤ) (f g : ℤ → R) :
    IsLG k f g =
      (∀ m n : ℤ,
        ((m - n + 1 : ℤ) : R) * f m * g n = ((m - n - k : ℤ) : R) * f (m + n) * g n) := rfl

/-- Characterization of `IsLG`. -/
@[simp, grind =] theorem isLG_iff {R : Type*} [CommRing R] {k : ℤ} {f g : ℤ → R} :
    IsLG k f g ↔
      ∀ m n : ℤ,
        ((m - n + 1 : ℤ) : R) * f m * g n = ((m - n - k : ℤ) : R) * f (m + n) * g n := Iff.rfl

/-- An `R`-linear endomorphism `D` of `ModifiedWitt R` is a Witt derivation if
`D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆` for all `x, y : ModifiedWitt R`. -/
def IsWittDerivation {R : Type*} [CommRing R] (D : ModifiedWitt R →ₗ[R] ModifiedWitt R) : Prop :=
  ∀ x y : ModifiedWitt R, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆

/-- Definitional unfolding of `IsWittDerivation`. -/
theorem isWittDerivation_def {R : Type*} [CommRing R]
    (D : ModifiedWitt R →ₗ[R] ModifiedWitt R) :
    IsWittDerivation D = (∀ x y : ModifiedWitt R, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆) := rfl

/-- Characterization of `IsWittDerivation`. -/
@[simp, grind =] theorem isWittDerivation_iff {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} :
    IsWittDerivation D ↔ ∀ x y : ModifiedWitt R, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := Iff.rfl

/-- Applying the Witt derivation identity to a pair of elements. -/
theorem IsWittDerivation.map_bracket {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hD : IsWittDerivation D)
    (x y : ModifiedWitt R) : D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := hD x y

/-- Upgrade a Witt derivation `D` on `ModifiedWitt R` to a canonical Mathlib
`LieDerivation R (ModifiedWitt R) (ModifiedWitt R)`. -/
def IsWittDerivation.toLieDerivation {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hD : IsWittDerivation D) :
    LieDerivation R (ModifiedWitt R) (ModifiedWitt R) where
  toLinearMap := D
  leibniz' x y := by rw [hD x y, add_comm, sub_eq_add_neg, lie_skew]

/-- The underlying linear map of `hD.toLieDerivation` is `D`. -/
@[simp, grind =] theorem IsWittDerivation.toLieDerivation_toLinearMap {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} (hD : IsWittDerivation D) :
    hD.toLieDerivation.toLinearMap = D := rfl

/-- Every canonical `LieDerivation` on `ModifiedWitt R` satisfies `IsWittDerivation`. -/
theorem isWittDerivation_of_lieDerivation {R : Type*} [CommRing R]
    (D : LieDerivation R (ModifiedWitt R) (ModifiedWitt R)) :
    IsWittDerivation D.toLinearMap := by
  intro x y
  rw [D.leibniz', sub_eq_add_neg, lie_skew, add_comm]

/-- `IsWittDerivation D` holds if and only if `D` is the underlying linear map of a canonical
`LieDerivation R (ModifiedWitt R) (ModifiedWitt R)`. -/
theorem isWittDerivation_iff_exists_lieDerivation {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} :
    IsWittDerivation D ↔
      ∃ D' : LieDerivation R (ModifiedWitt R) (ModifiedWitt R), D'.toLinearMap = D :=
  ⟨fun hD ↦ ⟨hD.toLieDerivation, rfl⟩, fun ⟨D', hD'⟩ ↦ hD' ▸ isWittDerivation_of_lieDerivation D'⟩

/-- A linear endomorphism `D` of `ModifiedWitt R` is a Witt derivation if and only if the Leibniz
identity holds on all `(L_m, L_n)`, `(G_m, G_n)`, and `(L_m, G_n)`. -/
theorem isWittDerivation_iff_LG {R : Type*} [CommRing R]
    {D : ModifiedWitt R →ₗ[R] ModifiedWitt R} :
    IsWittDerivation D ↔
      (∀ m n : ℤ, D ⁅L R m, L R n⁆ = ⁅D (L R m), L R n⁆ + ⁅L R m, D (L R n)⁆) ∧
      (∀ m n : ℤ, D ⁅G R m, G R n⁆ = ⁅D (G R m), G R n⁆ + ⁅G R m, D (G R n)⁆) ∧
      (∀ m n : ℤ, D ⁅L R m, G R n⁆ = ⁅D (L R m), G R n⁆ + ⁅L R m, D (G R n)⁆) := by
  refine ⟨fun h ↦ ⟨fun m n ↦ h _ _, fun m n ↦ h _ _, fun m n ↦ h _ _⟩, fun ⟨hLL, hGG, hLG⟩ ↦ ?_⟩
  let lhs : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
    LinearMap.mk₂ R (fun x y ↦ D ⁅x, y⁆)
      (fun x₁ x₂ y ↦ by simp only [add_lie, map_add])
      (fun r x y ↦ by simp only [smul_lie, map_smul])
      (fun x y₁ y₂ ↦ by simp only [lie_add, map_add])
      (fun r x y ↦ by simp only [lie_smul, map_smul])
  let rhs : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] ModifiedWitt R :=
    LinearMap.mk₂ R (fun x y ↦ ⁅D x, y⁆ + ⁅x, D y⁆)
      (fun x₁ x₂ y ↦ by simp only [map_add, add_lie, add_add_add_comm])
      (fun r x y ↦ by simp only [map_smul, smul_lie, smul_add])
      (fun x y₁ y₂ ↦ by simp only [map_add, lie_add, add_add_add_comm])
      (fun r x y ↦ by simp only [map_smul, lie_smul, smul_add])
  have heq : lhs = rhs := by
    refine bilinearMap_ext_LG hLL hLG (fun m n ↦ ?_) hGG
    change D ⁅G R m, L R n⁆ = ⁅D (G R m), L R n⁆ + ⁅G R m, D (L R n)⁆
    have hswap := hLG n m
    rw [← lie_skew (G R m) (L R n), map_neg, hswap, neg_add,
      ← lie_skew (D (L R n)) (G R m), ← lie_skew (L R n) (D (G R m)), neg_neg, neg_neg, add_comm]
  exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun heq x) y

/-- An `R`-bilinear form `B` on `ModifiedWitt R` is invariant if `B ⁅x, y⁆ z = B x ⁅y, z⁆` for
all `x, y, z : ModifiedWitt R`. -/
def IsInvariantBilinForm {R : Type*} [CommRing R]
    (B : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] R) : Prop :=
  ∀ x y z : ModifiedWitt R, B ⁅x, y⁆ z = B x ⁅y, z⁆

/-- Definitional unfolding of `IsInvariantBilinForm`. -/
theorem isInvariantBilinForm_def {R : Type*} [CommRing R]
    (B : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] R) :
    IsInvariantBilinForm B = (∀ x y z : ModifiedWitt R, B ⁅x, y⁆ z = B x ⁅y, z⁆) := rfl

/-- Characterization of `IsInvariantBilinForm`. -/
@[simp, grind =] theorem isInvariantBilinForm_iff {R : Type*} [CommRing R]
    {B : ModifiedWitt R →ₗ[R] ModifiedWitt R →ₗ[R] R} :
    IsInvariantBilinForm B ↔ ∀ x y z : ModifiedWitt R, B ⁅x, y⁆ z = B x ⁅y, z⁆ := Iff.rfl

end OperatorsAndPredicates

end ModifiedWitt

section SuperVarieties
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An even `R`-bilinear multiplication `mul` on `(M, ℳ)` is a *left pre-Lie superalgebra* if
`mulAssociator mul x y z = koszulSign i j • mulAssociator mul y x z` for all homogeneous
`x ∈ ℳ i`, `y ∈ ℳ j`, and `z : M`. -/
def IsLeftPreLieSuper (ℳ : ZMod 2 → Submodule R M) (mul : M →ₗ[R] M →ₗ[R] M) : Prop :=
  Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
      LinearMap.mulAssociator mul x y z =
        Superalgebra.koszulSign i j • LinearMap.mulAssociator mul y x z

/-- Definitional unfolding of `IsLeftPreLieSuper`. -/
theorem isLeftPreLieSuper_def (ℳ : ZMod 2 → Submodule R M) (mul : M →ₗ[R] M →ₗ[R] M) :
    IsLeftPreLieSuper ℳ mul =
      (Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄ (z : M), x ∈ ℳ i → y ∈ ℳ j →
          LinearMap.mulAssociator mul x y z =
            Superalgebra.koszulSign i j • LinearMap.mulAssociator mul y x z) := rfl

/-- Characterization of `IsLeftPreLieSuper`. -/
@[simp, grind =] theorem isLeftPreLieSuper_iff {ℳ : ZMod 2 → Submodule R M}
    {mul : M →ₗ[R] M →ₗ[R] M} :
    IsLeftPreLieSuper ℳ mul ↔
      Superalgebra.IsHomogeneousBilinearMap ℳ 0 mul ∧
        ∀ (i j : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j →
          LinearMap.mulAssociator mul x y z =
            Superalgebra.koszulSign i j • LinearMap.mulAssociator mul y x z :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 z hx hy⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ _ z hx hy ↦ h2 _ _ _ _ z hx hy⟩⟩

/-- A pair of even `R`-bilinear operations `(prec, succ)` on `(M, ℳ)` forms a *super dendriform
algebra* if it satisfies the three dendriform identities on all homogeneous triples
`x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
def IsSuperDendriform (ℳ : ZMod 2 → Submodule R M) (prec succ : M →ₗ[R] M →ₗ[R] M) : Prop :=
  Superalgebra.IsHomogeneousBilinearMap ℳ 0 prec ∧
    Superalgebra.IsHomogeneousBilinearMap ℳ 0 succ ∧
    ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      prec (prec x y) z = prec x (prec y z + succ y z) ∧
        prec (succ x y) z = succ x (prec y z) ∧
        succ x (succ y z) = succ (prec x y + succ x y) z

/-- Definitional unfolding of `IsSuperDendriform`. -/
theorem isSuperDendriform_def (ℳ : ZMod 2 → Submodule R M)
    (prec succ : M →ₗ[R] M →ₗ[R] M) :
    IsSuperDendriform ℳ prec succ =
      (Superalgebra.IsHomogeneousBilinearMap ℳ 0 prec ∧
        Superalgebra.IsHomogeneousBilinearMap ℳ 0 succ ∧
        ∀ ⦃i j k : ZMod 2⦄ ⦃x y z : M⦄, x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          prec (prec x y) z = prec x (prec y z + succ y z) ∧
            prec (succ x y) z = succ x (prec y z) ∧
            succ x (succ y z) = succ (prec x y + succ x y) z) := rfl

/-- Characterization of `IsSuperDendriform`. -/
@[simp, grind =] theorem isSuperDendriform_iff {ℳ : ZMod 2 → Submodule R M}
    {prec succ : M →ₗ[R] M →ₗ[R] M} :
    IsSuperDendriform ℳ prec succ ↔
      Superalgebra.IsHomogeneousBilinearMap ℳ 0 prec ∧
        Superalgebra.IsHomogeneousBilinearMap ℳ 0 succ ∧
        ∀ (i j k : ZMod 2) (x y z : M), x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          prec (prec x y) z = prec x (prec y z + succ y z) ∧
            prec (succ x y) z = succ x (prec y z) ∧
            succ x (succ y z) = succ (prec x y + succ x y) z :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ hx hy hz ↦ h3 hx hy hz⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun _ _ _ _ _ _ hx hy hz ↦ h3 _ _ _ _ _ _ hx hy hz⟩⟩

end SuperVarieties

end Papers.arxiv_2512_04294
