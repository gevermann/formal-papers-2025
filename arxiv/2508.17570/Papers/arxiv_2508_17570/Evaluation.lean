module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kutzschebauch, Tran Nam Son, Pham Duy
   Vinh (arXiv metadata: Pham Duy Vin), "On the injectivity of evaluation maps induced by
   polynomials on certain algebras", arXiv:2508.17570v1, https://arxiv.org/abs/2508.17570v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Matrix.Basic

/-!
# Polynomial Evaluation Maps on Unital and Non-Unital Algebras

This module develops the polynomial evaluation maps $\mathrm{eva}_{f,\mathcal{A}}$ studied in
`arXiv:2508.17570v1` for univariate and multivariate polynomials over $F$ acting on associative
$F$-algebras $\mathcal{A}$ (unital or non-unital, possibly non-commutative), polynomial-evaluation
bridges on the unital corner algebra $e \mathcal{A} e$ (`IsIdempotentElem.Corner`), foundational
properties of evaluation injectivity, and invariance under algebra isomorphisms. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17570.polyEval`, `Papers.arxiv_2508_17570.mvMonomialEval`,
  `Papers.arxiv_2508_17570.mvEval`, `Papers.arxiv_2508_17570.mvToPolyAlgEquiv`: unital
  evaluation and the $m = 1$ polynomial bridge.
- `Papers.arxiv_2508_17570.nonUnitalPow`, `Papers.arxiv_2508_17570.nonUnitalPolyEval`,
  `Papers.arxiv_2508_17570.nonUnitalListProd`,
  `Papers.arxiv_2508_17570.nonUnitalMvMonomialEval`, `Papers.arxiv_2508_17570.nonUnitalMvEval`:
  positive powers and zero-constant-term evaluation on non-unital associative algebras.
- `Papers.arxiv_2508_17570.cornerNontrivial`,
  `Papers.arxiv_2508_17570.cornerToNonUnitalAlgHom`,
  `Papers.arxiv_2508_17570.val_polyEval_corner`, `Papers.arxiv_2508_17570.val_mvEval_corner`,
  `Papers.arxiv_2508_17570.polyEval_corner_injective_of_nonUnitalPolyEval_injective`,
  `Papers.arxiv_2508_17570.mvEval_corner_injective_of_nonUnitalMvEval_injective`: evaluation
  bridges on the unital corner $F$-algebra `IsIdempotentElem.Corner` ($e \mathcal{A} e$).
- `Papers.arxiv_2508_17570.ne_C_of_mvEval_injective`,
  `Papers.arxiv_2508_17570.polyEval_linear_injective`,
  `Papers.arxiv_2508_17570.nonUnitalPolyEval_linear_bijective`,
  `Papers.arxiv_2508_17570.mvEval_field_injective_of_mvEval_injective`,
  `Papers.arxiv_2508_17570.mvEval_field_injective_of_nonUnitalMvEval_injective`,
  `Papers.arxiv_2508_17570.polyEval_injective_iff_of_bijective_algHom`,
  `Papers.arxiv_2508_17570.mvEval_injective_iff_of_bijective_algHom`,
  `Papers.arxiv_2508_17570.nonUnitalPolyEval_injective_iff_of_bijective_nonUnitalAlgHom`,
  `Papers.arxiv_2508_17570.nonUnitalMvEval_injective_iff_of_bijective_nonUnitalAlgHom`,
  `Papers.arxiv_2508_17570.witness_nonUnital_corner_and_linear_eval`.

## Source correspondence

- Section 1 (lines 133–138): `polyEval`, `mvEval`, `nonUnitalPolyEval`, `nonUnitalMvEval`,
  `mvToPolyAlgEquiv`.
- Section 2, `\label{remark}` (lines 149–156): `ne_C_of_mvEval_injective`,
  `natDegree_pos_of_polyEval_injective`, `ne_C_of_nonUnitalMvEval_injective`,
  `ne_zero_of_nonUnitalMvEval_injective`, `natDegree_pos_of_nonUnitalPolyEval_injective`,
  `polyEval_linear_bijective`, `polyEval_linear_injective`,
  `polyEval_injective_of_natDegree_eq_one`, `nonUnitalPolyEval_linear_bijective`,
  `nonUnitalPolyEval_linear_injective`, `nonUnitalPolyEval_injective_of_natDegree_eq_one`,
  `mvEval_field_injective_of_mvEval_injective`, `eval_injective_of_polyEval_injective`.
- Section 3, Observations 1 & 2 (lines 243–255): `cornerNontrivial`, `cornerToNonUnitalAlgHom`,
  `val_polyEval_corner`, `val_mvEval_corner`,
  `polyEval_corner_injective_of_nonUnitalPolyEval_injective`,
  `mvEval_corner_injective_of_nonUnitalMvEval_injective`,
  `mvEval_field_injective_of_nonUnitalMvEval_injective`,
  `eval_injective_of_nonUnitalPolyEval_injective` (built on `IsIdempotentElem.Corner`), and
  `witness_nonUnital_corner_and_linear_eval`.
- Section 4, `\label{lem}` (lines 421–423): `polyEval_injective_iff_of_bijective_algHom`,
  `polyEval_injective_iff_of_algEquiv`, `mvEval_injective_iff_of_bijective_algHom`,
  `mvEval_injective_iff_of_algEquiv`,
  `nonUnitalPolyEval_injective_iff_of_bijective_nonUnitalAlgHom`,
  `nonUnitalMvEval_injective_iff_of_bijective_nonUnitalAlgHom`.

## Formalization notes

None in the scope of this module (routine nontriviality hypotheses `Nontrivial A` and `0 < m` are
made explicit in type signatures).
-/

public section

namespace Papers.arxiv_2508_17570

section PolyEvalSemiring
variable {F A B : Type*} [CommSemiring F] [Semiring A] [Algebra F A] [Semiring B] [Algebra F B]
/-- Evaluation $\mathrm{eva}_{f,A}(a)$ of $f \in F[X]$ at $a$ in a unital $F$-algebra $A$. -/
noncomputable def polyEval (f : Polynomial F) (a : A) : A := Polynomial.aeval a f
lemma polyEval_def (f : Polynomial F) (a : A) : polyEval f a = Polynomial.aeval a f := by rfl
@[simp, grind =] lemma polyEval_zero (a : A) : polyEval (0 : Polynomial F) a = 0 := by
  simp [polyEval_def]
@[simp, grind =] lemma polyEval_one (a : A) : polyEval (1 : Polynomial F) a = 1 := by
  simp [polyEval_def]
@[simp, grind =] lemma polyEval_C (c : F) (a : A) :
    polyEval (Polynomial.C c) a = algebraMap F A c := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_X (a : A) : polyEval (Polynomial.X : Polynomial F) a = a := by
  simp [polyEval_def]
@[simp, grind =] lemma polyEval_add (f g : Polynomial F) (a : A) :
    polyEval (f + g) a = polyEval f a + polyEval g a := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_mul (f g : Polynomial F) (a : A) :
    polyEval (f * g) a = polyEval f a * polyEval g a := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_pow (f : Polynomial F) (n : ℕ) (a : A) :
    polyEval (f ^ n) a = polyEval f a ^ n := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_smul (c : F) (f : Polynomial F) (a : A) :
    polyEval (c • f) a = c • polyEval f a := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_field_eq_eval (f : Polynomial F) (x : F) :
    polyEval f x = f.eval x := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_algebraMap (f : Polynomial F) (x : F) :
    polyEval f (algebraMap F A x) = algebraMap F A (f.eval x) := by
  simp [polyEval_def, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
@[simp, grind =] lemma polyEval_algHom (φ : A →ₐ[F] B) (f : Polynomial F) (a : A) :
    φ (polyEval f a) = polyEval f (φ a) := by simp [polyEval_def, Polynomial.aeval_algHom_apply]
end PolyEvalSemiring
section PolyEvalRing
variable {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
@[simp, grind =] lemma polyEval_neg (f : Polynomial F) (a : A) :
    polyEval (-f) a = -polyEval f a := by simp [polyEval_def]
@[simp, grind =] lemma polyEval_sub (f g : Polynomial F) (a : A) :
    polyEval (f - g) a = polyEval f a - polyEval g a := by simp [polyEval_def]
end PolyEvalRing
private lemma list_prod_map_eq_single {α M : Type*} [Monoid M] {l : List α} {j : α} (g : α → M)
    (hj : j ∈ l) (hnodup : l.Nodup) (h1 : ∀ i ∈ l, i ≠ j → g i = 1) : (l.map g).prod = g j := by
  induction l with
  | nil => cases hj
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hx_not_mem, hxs_nodup⟩
    by_cases hxj : x = j
    · subst hxj
      have hxs_one : ∀ y ∈ xs.map g, y = 1 := fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
        exact h1 i (List.mem_cons_of_mem x hi) (fun h ↦ hx_not_mem (h ▸ hi))
      simp [List.prod_eq_one hxs_one]
    · simp [h1 x List.mem_cons_self hxj, ih ((List.mem_cons.mp hj).resolve_left (Ne.symm hxj))
        hxs_nodup (fun i hi hij ↦ h1 i (List.mem_cons_of_mem x hi) hij)]
private lemma sum_support_add {ι F A : Type*} [DecidableEq ι] [Semiring F] [AddCommMonoid A]
    [Module F A] (S₁ S₂ S₃ : Finset ι) (c₁ c₂ c₃ : ι → F) (w : ι → A) (hsub : S₃ ⊆ S₁ ∪ S₂)
    (hz₁ : ∀ i, i ∉ S₁ → c₁ i = 0) (hz₂ : ∀ i, i ∉ S₂ → c₂ i = 0) (hz₃ : ∀ i, i ∉ S₃ → c₃ i = 0)
    (hadd : ∀ i, c₃ i = c₁ i + c₂ i) :
    ∑ i ∈ S₃, c₃ i • w i = ∑ i ∈ S₁, c₁ i • w i + ∑ i ∈ S₂, c₂ i • w i := by
  have h₁ : ∑ i ∈ S₁, c₁ i • w i = ∑ i ∈ S₁ ∪ S₂, c₁ i • w i :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by rw [hz₁ i hi, zero_smul]
  have h₂ : ∑ i ∈ S₂, c₂ i • w i = ∑ i ∈ S₁ ∪ S₂, c₂ i • w i :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by rw [hz₂ i hi, zero_smul]
  rw [Finset.sum_subset hsub (fun i _ hi ↦ by rw [hz₃ i hi, zero_smul]), h₁, h₂,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hadd i, add_smul]
section MvMonomialEval
variable {m : ℕ} {A : Type*} [Semiring A]
/-- Ordered monomial evaluation $a_1^{s_1} \cdots a_m^{s_m}$ in a unital semiring $A$. -/
def mvMonomialEval (a : Fin m → A) (s : Fin m →₀ ℕ) : A :=
  ((List.finRange m).map fun i ↦ a i ^ s i).prod
lemma mvMonomialEval_def (a : Fin m → A) (s : Fin m →₀ ℕ) :
    mvMonomialEval a s = ((List.finRange m).map fun i ↦ a i ^ s i).prod := by rfl
@[simp, grind =] lemma mvMonomialEval_zero (a : Fin m → A) : mvMonomialEval a 0 = 1 := by
  rw [mvMonomialEval_def]
  exact List.prod_eq_one fun x hx ↦ by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; simp
@[simp, grind =] lemma mvMonomialEval_single (a : Fin m → A) (j : Fin m) (k : ℕ) :
    mvMonomialEval a (Finsupp.single j k) = a j ^ k := by
  classical
  rw [mvMonomialEval_def]
  have h := list_prod_map_eq_single (fun i ↦ a i ^ (Finsupp.single j k) i)
    (List.mem_finRange j) (List.nodup_finRange m) (fun i _ hij ↦ by simp [hij.symm])
  rwa [Finsupp.single_eq_same] at h
end MvMonomialEval
section MvEvalSemiring
variable {m : ℕ} {F A B : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
  [Semiring B] [Algebra F B]
/-- Evaluation $\mathrm{eva}_{f,A}(a)$ of $f \in F[x_1, \dots, x_m]$ at $a : \mathrm{Fin}\,m \to A$
in a (possibly non-commutative) unital associative $F$-algebra $A$. -/
noncomputable def mvEval (f : MvPolynomial (Fin m) F) (a : Fin m → A) : A :=
  ∑ s ∈ f.support, f.coeff s • mvMonomialEval a s
lemma mvEval_def (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    mvEval f a = ∑ s ∈ f.support, f.coeff s • mvMonomialEval a s := by rfl
@[simp, grind =] lemma mvEval_zero (a : Fin m → A) :
    mvEval (0 : MvPolynomial (Fin m) F) a = 0 := by simp [mvEval_def]
@[simp, grind =] lemma mvEval_monomial (s : Fin m →₀ ℕ) (c : F) (a : Fin m → A) :
    mvEval (MvPolynomial.monomial s c) a = c • mvMonomialEval a s := by
  classical
  rw [mvEval_def, Finset.sum_subset MvPolynomial.support_monomial_subset
    (fun t _ ht ↦ by rw [MvPolynomial.notMem_support_iff.mp ht, zero_smul])]; simp
@[simp, grind =] lemma mvEval_C (c : F) (a : Fin m → A) :
    mvEval (MvPolynomial.C c : MvPolynomial (Fin m) F) a = algebraMap F A c := by
  rw [← MvPolynomial.monomial_zero', mvEval_monomial, mvMonomialEval_zero, Algebra.smul_def,
    mul_one]
@[simp, grind =] lemma mvEval_one (a : Fin m → A) :
    mvEval (1 : MvPolynomial (Fin m) F) a = 1 := by rw [← MvPolynomial.C_1, mvEval_C, map_one]
@[simp, grind =] lemma mvEval_X (i : Fin m) (a : Fin m → A) :
    mvEval (MvPolynomial.X i : MvPolynomial (Fin m) F) a = a i := by
  rw [MvPolynomial.X, mvEval_monomial, mvMonomialEval_single, pow_one, one_smul]
@[simp, grind =] lemma mvEval_add (f g : MvPolynomial (Fin m) F) (a : Fin m → A) :
    mvEval (f + g) a = mvEval f a + mvEval g a := by
  classical
  exact sum_support_add f.support g.support (f + g).support f.coeff g.coeff (f + g).coeff
    (mvMonomialEval a) MvPolynomial.support_add (fun _ ↦ MvPolynomial.notMem_support_iff.mp)
    (fun _ ↦ MvPolynomial.notMem_support_iff.mp) (fun _ ↦ MvPolynomial.notMem_support_iff.mp)
    (fun _ ↦ by simp)
@[simp, grind =] lemma mvEval_smul (c : F) (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    mvEval (c • f) a = c • mvEval f a := by
  rw [mvEval_def, mvEval_def, Finset.sum_subset MvPolynomial.support_smul (fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]
/-- On a commutative $F$-algebra $R$, `mvEval` agrees with `MvPolynomial.aeval`. -/
lemma mvEval_eq_aeval {R : Type*} [CommSemiring R] [Algebra F R]
    (f : MvPolynomial (Fin m) F) (a : Fin m → R) : mvEval f a = MvPolynomial.aeval a f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [mvEval_monomial, MvPolynomial.aeval_monomial, Algebra.smul_def, mvMonomialEval_def,
      ← Fin.prod_univ_def, Finsupp.prod]
    exact congrArg (algebraMap F R c * ·) (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦
      by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
  | add p q hp hq => rw [mvEval_add, map_add, hp, hq]
/-- Evaluating $f \in F[x_1, \dots, x_m]$ at a tuple in $F$ agrees with `MvPolynomial.eval`. -/
lemma mvEval_field_eq_eval (f : MvPolynomial (Fin m) F) (x : Fin m → F) :
    mvEval f x = MvPolynomial.eval x f := by rw [mvEval_eq_aeval, MvPolynomial.aeval_eq_eval]
/-- Unital $F$-algebra homomorphisms commute with `mvEval`. -/
lemma mvEval_algHom (φ : A →ₐ[F] B) (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    φ (mvEval f a) = mvEval f (fun i ↦ φ (a i)) := by
  rw [mvEval_def, mvEval_def, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, mvMonomialEval_def, mvMonomialEval_def, map_list_prod, List.map_map]
  congr 2; ext i; simp
/-- Evaluating $f$ at scalar multiples of $1_A$ gives `algebraMap F A (MvPolynomial.eval x f)`. -/
lemma mvEval_algebraMap (f : MvPolynomial (Fin m) F) (x : Fin m → F) :
    mvEval f (fun i ↦ algebraMap F A (x i)) = algebraMap F A (MvPolynomial.eval x f) := by
  rw [← mvEval_field_eq_eval]; exact (mvEval_algHom (Algebra.ofId F A) f x).symm
end MvEvalSemiring
section MvEvalRing
variable {m : ℕ} {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
@[simp, grind =] lemma mvEval_neg (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    mvEval (-f) a = -mvEval f a := by
  have h : (-f : MvPolynomial (Fin m) F) = (-1 : F) • f := by simp
  rw [h, mvEval_smul, neg_one_smul]
@[simp, grind =] lemma mvEval_sub (f g : MvPolynomial (Fin m) F) (a : Fin m → A) :
    mvEval (f - g) a = mvEval f a - mvEval g a := by
  rw [sub_eq_add_neg, mvEval_add, mvEval_neg, sub_eq_add_neg]
end MvEvalRing
section FinOneBridge
variable {F A : Type*} [CommSemiring F] [Semiring A] [Algebra F A]
/-- Canonical $F$-algebra isomorphism $F[x_1] \simeq_F F[X]$ identifying $x_0$ with $X$. -/
noncomputable def mvToPolyAlgEquiv : MvPolynomial (Fin 1) F ≃ₐ[F] Polynomial F :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X))
    (Polynomial.aeval (MvPolynomial.X 0)) (by ext; simp) (by ext i; rw [Fin.eq_zero i]; simp)
@[simp, grind =] lemma mvToPolyAlgEquiv_C (c : F) :
    mvToPolyAlgEquiv (MvPolynomial.C c) = Polynomial.C c := mvToPolyAlgEquiv.commutes c
@[simp, grind =] lemma mvToPolyAlgEquiv_X (i : Fin 1) :
    mvToPolyAlgEquiv (MvPolynomial.X i : MvPolynomial (Fin 1) F) = Polynomial.X := by
  change MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) (MvPolynomial.X i) = Polynomial.X; simp
@[simp, grind =] lemma mvToPolyAlgEquiv_symm_C (c : F) :
    mvToPolyAlgEquiv.symm (Polynomial.C c) = MvPolynomial.C c := mvToPolyAlgEquiv.symm.commutes c
@[simp, grind =] lemma mvToPolyAlgEquiv_symm_X :
    mvToPolyAlgEquiv.symm (Polynomial.X : Polynomial F) = MvPolynomial.X 0 := by
  change Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) Polynomial.X = MvPolynomial.X 0; simp
/-- Evaluating `mvToPolyAlgEquiv.symm f` on $a$ agrees with `polyEval f (a 0)`. -/
lemma mvEval_mvToPolyAlgEquiv_symm (f : Polynomial F) (a : Fin 1 → A) :
    mvEval (mvToPolyAlgEquiv.symm f) a = polyEval f (a 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mvEval_add, polyEval_add, hp, hq]
  | monomial n c =>
    have hsymm : mvToPolyAlgEquiv.symm (Polynomial.monomial n c) =
        MvPolynomial.monomial (Finsupp.single 0 n) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mvToPolyAlgEquiv_symm_C,
        mvToPolyAlgEquiv_symm_X, MvPolynomial.C_mul_X_pow_eq_monomial]
    rw [hsymm, mvEval_monomial, mvMonomialEval_single, ← Polynomial.C_mul_X_pow_eq_monomial,
      polyEval_mul, polyEval_C, polyEval_pow, polyEval_X, Algebra.smul_def]
/-- Evaluating $g \in F[x_1]$ on $a$ agrees with `polyEval (mvToPolyAlgEquiv g) (a 0)`. -/
lemma mvEval_eq_polyEval_mvToPolyAlgEquiv (g : MvPolynomial (Fin 1) F) (a : Fin 1 → A) :
    mvEval g a = polyEval (mvToPolyAlgEquiv g) (a 0) := by
  simpa using mvEval_mvToPolyAlgEquiv_symm (mvToPolyAlgEquiv g) a
/-- Injectivity of $1$-variable multivariate evaluation is equivalent to injectivity of univariate
evaluation under `mvToPolyAlgEquiv`. -/
lemma mvEval_fin_one_injective_iff (g : MvPolynomial (Fin 1) F) :
    Function.Injective (mvEval g : (Fin 1 → A) → A) ↔
      Function.Injective (polyEval (mvToPolyAlgEquiv g) : A → A) := by
  refine ⟨fun hg x y hxy ↦ ?_, fun hp a b hab ↦ ?_⟩
  · exact congrFun (hg (by simpa [mvEval_eq_polyEval_mvToPolyAlgEquiv] using hxy :
      mvEval g (fun _ ↦ x) = mvEval g (fun _ ↦ y))) 0
  · rw [mvEval_eq_polyEval_mvToPolyAlgEquiv, mvEval_eq_polyEval_mvToPolyAlgEquiv] at hab
    have h0 := hp hab; ext i; rw [Fin.eq_zero i]; exact h0
@[simp, grind =] lemma coeff_zero_mvToPolyAlgEquiv (g : MvPolynomial (Fin 1) F) :
    (mvToPolyAlgEquiv g).coeff 0 = MvPolynomial.constantCoeff g := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← polyEval_field_eq_eval]
  have h := mvEval_eq_polyEval_mvToPolyAlgEquiv g (0 : Fin 1 → F)
  change mvEval g (0 : Fin 1 → F) = polyEval (mvToPolyAlgEquiv g) 0 at h
  rw [← h, mvEval_field_eq_eval]; simp [MvPolynomial.eval_zero]
/-- $g \in F[x_1]$ has zero constant term iff `mvToPolyAlgEquiv g` has zero constant coefficient. -/
lemma constantCoeff_eq_zero_iff_mvToPolyAlgEquiv (g : MvPolynomial (Fin 1) F) :
    MvPolynomial.constantCoeff g = 0 ↔ (mvToPolyAlgEquiv g).coeff 0 = 0 := by
  rw [coeff_zero_mvToPolyAlgEquiv]
end FinOneBridge
/-- Positive powers $a^k$ ($k \ge 1$) in a non-unital semiring $A$, extended by $0$ at $k = 0$. -/
def nonUnitalPow {A : Type*} [NonUnitalSemiring A] (a : A) : ℕ → A
  | 0 => 0
  | 1 => a
  | k + 2 => nonUnitalPow a (k + 1) * a
@[simp, grind =] lemma nonUnitalPow_zero {A : Type*} [NonUnitalSemiring A] (a : A) :
    nonUnitalPow a 0 = 0 := by rfl
@[simp, grind =] lemma nonUnitalPow_one {A : Type*} [NonUnitalSemiring A] (a : A) :
    nonUnitalPow a 1 = a := by rfl
lemma nonUnitalPow_succ_succ {A : Type*} [NonUnitalSemiring A] (a : A) (k : ℕ) :
    nonUnitalPow a (k + 2) = nonUnitalPow a (k + 1) * a := by rfl
lemma nonUnitalPow_succ {A : Type*} [NonUnitalSemiring A] (a : A) {k : ℕ} (hk : 1 ≤ k) :
    nonUnitalPow a (k + 1) = nonUnitalPow a k * a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.one_add, nonUnitalPow_succ_succ]
@[simp, grind =] lemma zero_nonUnitalPow {A : Type*} [NonUnitalSemiring A] (k : ℕ) :
    nonUnitalPow (0 : A) k = 0 := by rcases k with _ | _ | m <;> simp [nonUnitalPow_succ_succ]
/-- In a unital semiring $A$, `nonUnitalPow a k` coincides with $a^k$ for all $k \ge 1$. -/
lemma nonUnitalPow_eq_pow {A : Type*} [Semiring A] (a : A) {k : ℕ} (hk : 1 ≤ k) :
    nonUnitalPow a k = a ^ k := by
  induction k with | zero => omega | succ n ih =>
    rcases n with _ | m; · simp
    rw [nonUnitalPow_succ_succ, ih (by omega), ← pow_succ]
/-- Addition law $a^{j + k} = a^j \cdot a^k$ for positive exponents in a non-unital semiring. -/
lemma nonUnitalPow_add {A : Type*} [NonUnitalSemiring A] (a : A) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) : nonUnitalPow a (j + k) = nonUnitalPow a j * nonUnitalPow a k := by
  induction k with | zero => omega | succ n ih =>
    rcases n with _ | m; · simpa using nonUnitalPow_succ a hj
    calc
      nonUnitalPow a (j + (m + 2)) = nonUnitalPow a ((j + (m + 1)) + 1) := by ring_nf
      _ = nonUnitalPow a (j + (m + 1)) * a := nonUnitalPow_succ a (by omega)
      _ = nonUnitalPow a j * nonUnitalPow a (m + 2) := by
        rw [ih (by omega), mul_assoc, nonUnitalPow_succ_succ]
/-- Any zero-preserving multiplicative map commutes with `nonUnitalPow`. -/
lemma map_nonUnitalPow {A B Hom : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [FunLike Hom A B] [MulHomClass Hom A B] [ZeroHomClass Hom A B] (φ : Hom) (a : A) (k : ℕ) :
    φ (nonUnitalPow a k) = nonUnitalPow (φ a) k := by
  induction k with | zero => exact map_zero φ | succ n ih =>
    rcases n with _ | m; · simp
    rw [nonUnitalPow_succ_succ, map_mul, ih, nonUnitalPow_succ_succ]
/-- Homogeneity of `nonUnitalPow` with respect to scalar multiplication for $k \ge 1$. -/
lemma nonUnitalPow_smul {F A : Type*} [CommSemiring F] [NonUnitalSemiring A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (c : F) (a : A) {k : ℕ} (hk : 1 ≤ k) :
    nonUnitalPow (c • a) k = c ^ k • nonUnitalPow a k := by
  induction k with | zero => omega | succ n ih =>
    rcases n with _ | m; · simp
    rw [nonUnitalPow_succ_succ, ih (by omega), smul_mul_assoc, mul_smul_comm, smul_smul,
      ← pow_succ, ← nonUnitalPow_succ_succ]
/-- Every positive power of an idempotent element $e$ equals $e$. -/
lemma nonUnitalPow_idempotent {A : Type*} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)
    {k : ℕ} (hk : 1 ≤ k) : nonUnitalPow e k = e := by
  induction k with | zero => omega | succ n ih =>
    rcases n with _ | m; · simp
    rw [nonUnitalPow_succ_succ, ih (by omega), he.eq]
section NonUnitalPolyEval
variable {F A B : Type*} [CommSemiring F] [NonUnitalSemiring A] [Module F A]
  [NonUnitalSemiring B] [Module F B]
/-- Evaluation $\mathrm{eva}_{f,A}(a)$ of $f \in F[X]$ (omitting constant term) in a non-unital
associative $F$-algebra $A$. -/
noncomputable def nonUnitalPolyEval (f : Polynomial F) (a : A) : A :=
  ∑ k ∈ f.support.erase 0, f.coeff k • nonUnitalPow a k
lemma nonUnitalPolyEval_def (f : Polynomial F) (a : A) :
    nonUnitalPolyEval f a = ∑ k ∈ f.support.erase 0, f.coeff k • nonUnitalPow a k := by rfl
private lemma nonUnitalPolyEval_eq_sum_support (f : Polynomial F) (a : A) :
    nonUnitalPolyEval f a = ∑ k ∈ f.support, f.coeff k • nonUnitalPow a k := by
  rw [nonUnitalPolyEval_def]
  refine Finset.sum_subset (Finset.erase_subset 0 f.support) fun k hk hk0 ↦ ?_
  have hk_zero : k = 0 := by by_contra hne; exact hk0 (Finset.mem_erase.mpr ⟨hne, hk⟩)
  subst hk_zero; simp
@[simp, grind =] lemma nonUnitalPolyEval_zero_left (a : A) :
    nonUnitalPolyEval (0 : Polynomial F) a = 0 := by simp [nonUnitalPolyEval_def]
@[simp, grind =] lemma nonUnitalPolyEval_zero_right (f : Polynomial F) :
    nonUnitalPolyEval f (0 : A) = 0 := by simp [nonUnitalPolyEval_def]
@[simp, grind =] lemma nonUnitalPolyEval_C (c : F) (a : A) :
    nonUnitalPolyEval (Polynomial.C c) a = 0 := by
  rw [nonUnitalPolyEval_def]
  exact Finset.sum_eq_zero fun k hk ↦ by simp [Polynomial.coeff_C, (Finset.mem_erase.mp hk).1]
@[simp, grind =] lemma nonUnitalPolyEval_monomial (k : ℕ) (c : F) (a : A) :
    nonUnitalPolyEval (Polynomial.monomial k c) a = c • nonUnitalPow a k := by
  classical
  rw [nonUnitalPolyEval_eq_sum_support, Finset.sum_eq_single k]; · simp
  · intro j _ hjk; simp [Polynomial.coeff_monomial, Ne.symm hjk]
  · intro hk; rw [Polynomial.notMem_support_iff.mp hk, zero_smul]
@[simp, grind =] lemma nonUnitalPolyEval_X (a : A) :
    nonUnitalPolyEval (Polynomial.X : Polynomial F) a = a := by
  rw [← Polynomial.monomial_one_one_eq_X, nonUnitalPolyEval_monomial, nonUnitalPow_one, one_smul]
@[simp, grind =] lemma nonUnitalPolyEval_C_mul_X (c : F) (a : A) :
    nonUnitalPolyEval (Polynomial.C c * Polynomial.X) a = c • a := by
  rw [Polynomial.C_mul_X_eq_monomial, nonUnitalPolyEval_monomial, nonUnitalPow_one]
@[simp, grind =] lemma nonUnitalPolyEval_add (f g : Polynomial F) (a : A) :
    nonUnitalPolyEval (f + g) a = nonUnitalPolyEval f a + nonUnitalPolyEval g a := by
  rw [nonUnitalPolyEval_eq_sum_support, nonUnitalPolyEval_eq_sum_support,
    nonUnitalPolyEval_eq_sum_support]
  exact sum_support_add f.support g.support (f + g).support f.coeff g.coeff (f + g).coeff
    (nonUnitalPow a) Polynomial.support_add (fun _ ↦ Polynomial.notMem_support_iff.mp)
    (fun _ ↦ Polynomial.notMem_support_iff.mp) (fun _ ↦ Polynomial.notMem_support_iff.mp)
    (Polynomial.coeff_add f g)
@[simp, grind =] lemma nonUnitalPolyEval_smul (c : F) (f : Polynomial F) (a : A) :
    nonUnitalPolyEval (c • f) a = c • nonUnitalPolyEval f a := by
  rw [nonUnitalPolyEval_eq_sum_support, nonUnitalPolyEval_eq_sum_support,
    Finset.sum_subset (Polynomial.support_smul c f) (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, zero_smul]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]
/-- On a unital $F$-algebra $R$, `nonUnitalPolyEval f a = polyEval f a` when $f(0) = 0$. -/
lemma nonUnitalPolyEval_eq_polyEval {R : Type*} [Semiring R] [Algebra F R]
    {f : Polynomial F} (hf : f.coeff 0 = 0) (a : R) : nonUnitalPolyEval f a = polyEval f a := by
  have h0 : (0 : ℕ) ∉ f.support := by simp [hf]
  rw [nonUnitalPolyEval_def, Finset.erase_eq_of_notMem h0, polyEval_def,
    Polynomial.aeval_eq_sum_range, Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk)))
      (fun k _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, zero_smul])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0; · simp [hf]
  rw [nonUnitalPow_eq_pow a (Nat.pos_of_ne_zero hk0)]
/-- Non-unital $F$-algebra homomorphisms commute with `nonUnitalPolyEval`. -/
lemma nonUnitalPolyEval_nonUnitalAlgHom (φ : A →ₙₐ[F] B) (f : Polynomial F) (a : A) :
    φ (nonUnitalPolyEval f a) = nonUnitalPolyEval f (φ a) := by
  rw [nonUnitalPolyEval_def, nonUnitalPolyEval_def, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_nonUnitalPow]
/-- Evaluating a polynomial $f$ with $f(0) = 0$ at $x \cdot e$ ($e^2 = e$) gives $f(x) \cdot e$. -/
lemma nonUnitalPolyEval_smul_idempotent [IsScalarTower F A A] [SMulCommClass F A A]
    {e : A} (he : IsIdempotentElem e) {f : Polynomial F} (hf : f.coeff 0 = 0) (x : F) :
    nonUnitalPolyEval f (x • e) = f.eval x • e := by
  have h0 : (0 : ℕ) ∉ f.support := by simp [hf]
  rw [nonUnitalPolyEval_def, Finset.erase_eq_of_notMem h0, Polynomial.eval_eq_sum,
    Polynomial.sum_def, Finset.sum_smul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h ↦ h0 (h ▸ hk))
  rw [nonUnitalPow_smul x e hk1, nonUnitalPow_idempotent he hk1, smul_smul]
end NonUnitalPolyEval
section NonUnitalPolyEvalRing
variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
@[simp, grind =] lemma nonUnitalPolyEval_neg (f : Polynomial F) (a : A) :
    nonUnitalPolyEval (-f) a = -nonUnitalPolyEval f a := by
  have h : (-f : Polynomial F) = (-1 : F) • f := by simp
  rw [h, nonUnitalPolyEval_smul, neg_one_smul]
@[simp, grind =] lemma nonUnitalPolyEval_sub (f g : Polynomial F) (a : A) :
    nonUnitalPolyEval (f - g) a = nonUnitalPolyEval f a - nonUnitalPolyEval g a := by
  rw [sub_eq_add_neg, nonUnitalPolyEval_add, nonUnitalPolyEval_neg, sub_eq_add_neg]
end NonUnitalPolyEvalRing
/-- Product of a list in a non-unital structure ($0$ on `[]`, left-fold on nonempty lists). -/
def nonUnitalListProd {A : Type*} [Mul A] [Zero A] : List A → A
  | [] => 0
  | x :: xs => xs.foldl (· * ·) x
@[simp, grind =] lemma nonUnitalListProd_nil {A : Type*} [Mul A] [Zero A] :
    nonUnitalListProd ([] : List A) = 0 := by rfl
@[simp, grind =] lemma nonUnitalListProd_cons {A : Type*} [Mul A] [Zero A] (x : A) (xs : List A) :
    nonUnitalListProd (x :: xs) = xs.foldl (· * ·) x := by rfl
private lemma nonUnitalListProd_eq_prod {A : Type*} [Semiring A] {l : List A} (hl : l ≠ []) :
    nonUnitalListProd l = l.prod := by
  rcases l with _ | ⟨x, xs⟩; · contradiction
  clear hl; rw [nonUnitalListProd_cons]; induction xs generalizing x with
  | nil => simp
  | cons y ys ih => simp only [List.foldl_cons, ih (x * y), List.prod_cons, mul_assoc]
private lemma map_nonUnitalListProd {A B Hom : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]
    [FunLike Hom A B] [MulHomClass Hom A B] [ZeroHomClass Hom A B] (φ : Hom) (l : List A) :
    φ (nonUnitalListProd l) = nonUnitalListProd (l.map φ) := by
  rcases l with _ | ⟨x, xs⟩; · exact map_zero φ
  simp only [nonUnitalListProd_cons, List.map_cons]; induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [List.foldl_cons, List.map_cons, ih (x * y), map_mul]
private lemma foldl_zero_mul {A : Type*} [MulZeroClass A] (xs : List A) :
    xs.foldl (· * ·) (0 : A) = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => simpa [zero_mul] using ih
private lemma nonUnitalListProd_replicate {A : Type*} [NonUnitalSemiring A] (a : A) (k : ℕ) :
    nonUnitalListProd (List.replicate k a) = nonUnitalPow a k := by
  induction k with | zero => simp | succ n ih =>
    rcases n with _ | m; · simp
    rw [List.replicate_succ', nonUnitalPow_succ_succ, ← ih]
    cases h : List.replicate (m + 1) a with
    | nil => have := congrArg List.length h; simp at this
    | cons x xs => simp [List.foldl_append]
private lemma list_prod_flatMap_replicate {ι A : Type*} [Semiring A] (l : List ι)
    (a : ι → A) (s : ι → ℕ) :
    (l.flatMap fun i ↦ List.replicate (s i) (a i)).prod = (l.map fun i ↦ a i ^ s i).prod := by
  induction l with | nil => simp | cons _ _ ih => simp [List.prod_append, List.prod_replicate, ih]
private lemma nonUnitalListProd_map_smul_idempotent {F A : Type*} [CommSemiring F]
    [NonUnitalSemiring A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {e : A} (he : IsIdempotentElem e) {cs : List F} (hcs : cs ≠ []) :
    nonUnitalListProd (cs.map (· • e)) = cs.prod • e := by
  rcases cs with _ | ⟨c, cs'⟩; · contradiction
  clear hcs; simp only [List.map_cons, nonUnitalListProd_cons]; induction cs' generalizing c with
  | nil => simp
  | cons d ds ih =>
    have hmul : (c • e) * (d • e) = (c * d) • e := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, he.eq]
    simp only [List.map_cons, List.foldl_cons, hmul, ih (c * d), List.prod_cons, mul_assoc]
section NonUnitalMvMonomialEval
variable {m : ℕ} {A : Type*} [NonUnitalSemiring A]
/-- Ordered monomial evaluation on a non-unital semiring $A$, returning $0$ for $s = 0$. -/
def nonUnitalMvMonomialEval (a : Fin m → A) (s : Fin m →₀ ℕ) : A :=
  nonUnitalListProd ((List.finRange m).flatMap fun i ↦ List.replicate (s i) (a i))
lemma nonUnitalMvMonomialEval_def (a : Fin m → A) (s : Fin m →₀ ℕ) :
    nonUnitalMvMonomialEval a s =
      nonUnitalListProd ((List.finRange m).flatMap fun i ↦ List.replicate (s i) (a i)) := by rfl
private lemma flatMap_replicate_eq_nil_iff {X : Type*} (a : Fin m → X) (s : Fin m →₀ ℕ) :
    ((List.finRange m).flatMap fun i ↦ List.replicate (s i) (a i)) = [] ↔ s = 0 := by
  rw [List.flatMap_eq_nil_iff, DFunLike.ext_iff]; simp [List.mem_finRange]
@[simp, grind =] lemma nonUnitalMvMonomialEval_zero (a : Fin m → A) :
    nonUnitalMvMonomialEval a 0 = 0 := by
  rw [nonUnitalMvMonomialEval_def, (flatMap_replicate_eq_nil_iff a 0).mpr rfl,
    nonUnitalListProd_nil]
@[simp, grind =] lemma nonUnitalMvMonomialEval_zero_left (s : Fin m →₀ ℕ) :
    nonUnitalMvMonomialEval (0 : Fin m → A) s = 0 := by
  rw [nonUnitalMvMonomialEval_def]
  cases h : ((List.finRange m).flatMap fun i ↦ List.replicate (s i) ((0 : Fin m → A) i)) with
  | nil => simp
  | cons x xs =>
    have hx : x ∈ x :: xs := List.mem_cons_self
    rw [← h] at hx; rcases List.mem_flatMap.mp hx with ⟨_, _, hmem⟩
    rcases List.eq_of_mem_replicate hmem with rfl; exact foldl_zero_mul xs
end NonUnitalMvMonomialEval
section NonUnitalMvEval
variable {m : ℕ} {F A B : Type*} [CommSemiring F] [NonUnitalSemiring A] [Module F A]
  [NonUnitalSemiring B] [Module F B]
/-- Evaluation $\mathrm{eva}_{f,A}(a)$ of $f \in F[x_1, \dots, x_m]$ (omitting constant term) in a
non-unital associative $F$-algebra $A$. -/
noncomputable def nonUnitalMvEval (f : MvPolynomial (Fin m) F) (a : Fin m → A) : A :=
  ∑ s ∈ f.support.erase 0, f.coeff s • nonUnitalMvMonomialEval a s
lemma nonUnitalMvEval_def (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    nonUnitalMvEval f a = ∑ s ∈ f.support.erase 0, f.coeff s • nonUnitalMvMonomialEval a s := by
  rfl
private lemma nonUnitalMvEval_eq_sum_support (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    nonUnitalMvEval f a = ∑ s ∈ f.support, f.coeff s • nonUnitalMvMonomialEval a s := by
  rw [nonUnitalMvEval_def]
  refine Finset.sum_subset (Finset.erase_subset 0 f.support) fun s hs hs0 ↦ ?_
  have hs_zero : s = 0 := by by_contra hne; exact hs0 (Finset.mem_erase.mpr ⟨hne, hs⟩)
  subst hs_zero; simp
@[simp, grind =] lemma nonUnitalMvEval_zero_left (a : Fin m → A) :
    nonUnitalMvEval (0 : MvPolynomial (Fin m) F) a = 0 := by simp [nonUnitalMvEval_def]
@[simp, grind =] lemma nonUnitalMvEval_zero_right (f : MvPolynomial (Fin m) F) :
    nonUnitalMvEval f (0 : Fin m → A) = 0 := by simp [nonUnitalMvEval_def]
@[simp, grind =] lemma nonUnitalMvEval_monomial (s : Fin m →₀ ℕ) (c : F) (a : Fin m → A) :
    nonUnitalMvEval (MvPolynomial.monomial s c) a = c • nonUnitalMvMonomialEval a s := by
  classical
  rw [nonUnitalMvEval_eq_sum_support, Finset.sum_subset MvPolynomial.support_monomial_subset
    (fun t _ ht ↦ by rw [MvPolynomial.notMem_support_iff.mp ht, zero_smul])]; simp
@[simp, grind =] lemma nonUnitalMvEval_C (c : F) (a : Fin m → A) :
    nonUnitalMvEval (MvPolynomial.C c : MvPolynomial (Fin m) F) a = 0 := by
  rw [← MvPolynomial.monomial_zero', nonUnitalMvEval_monomial, nonUnitalMvMonomialEval_zero,
    smul_zero]
@[simp, grind =] lemma nonUnitalMvEval_add (f g : MvPolynomial (Fin m) F) (a : Fin m → A) :
    nonUnitalMvEval (f + g) a = nonUnitalMvEval f a + nonUnitalMvEval g a := by
  classical
  rw [nonUnitalMvEval_eq_sum_support, nonUnitalMvEval_eq_sum_support,
    nonUnitalMvEval_eq_sum_support]
  exact sum_support_add f.support g.support (f + g).support f.coeff g.coeff (f + g).coeff
    (nonUnitalMvMonomialEval a) MvPolynomial.support_add
    (fun _ ↦ MvPolynomial.notMem_support_iff.mp) (fun _ ↦ MvPolynomial.notMem_support_iff.mp)
    (fun _ ↦ MvPolynomial.notMem_support_iff.mp) (fun _ ↦ by simp)
@[simp, grind =] lemma nonUnitalMvEval_smul (c : F) (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    nonUnitalMvEval (c • f) a = c • nonUnitalMvEval f a := by
  rw [nonUnitalMvEval_eq_sum_support, nonUnitalMvEval_eq_sum_support,
    Finset.sum_subset MvPolynomial.support_smul (fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, zero_smul]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]
/-- On a unital $F$-algebra $R$, `nonUnitalMvEval f a = mvEval f a` when `constantCoeff f = 0`. -/
lemma nonUnitalMvEval_eq_mvEval {R : Type*} [Semiring R] [Algebra F R]
    {f : MvPolynomial (Fin m) F} (hf : MvPolynomial.constantCoeff f = 0) (a : Fin m → R) :
    nonUnitalMvEval f a = mvEval f a := by
  have h0 : (0 : Fin m →₀ ℕ) ∉ f.support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq]; exact not_not.mpr hf
  rw [nonUnitalMvEval_def, Finset.erase_eq_of_notMem h0, mvEval_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hnil := mt (flatMap_replicate_eq_nil_iff a s).mp (fun h ↦ h0 (h ▸ hs))
  rw [nonUnitalMvMonomialEval_def, nonUnitalListProd_eq_prod hnil,
    list_prod_flatMap_replicate (List.finRange m) a s, mvMonomialEval_def]
/-- Non-unital $F$-algebra homomorphisms commute with `nonUnitalMvEval`. -/
lemma nonUnitalMvEval_nonUnitalAlgHom (φ : A →ₙₐ[F] B) (f : MvPolynomial (Fin m) F)
    (a : Fin m → A) : φ (nonUnitalMvEval f a) = nonUnitalMvEval f (fun i ↦ φ (a i)) := by
  rw [nonUnitalMvEval_def, nonUnitalMvEval_def, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrep : ((List.finRange m).flatMap fun i ↦ (List.replicate (s i) (a i)).map φ) =
      (List.finRange m).flatMap fun i ↦ List.replicate (s i) (φ (a i)) := by
    simp [List.map_replicate]
  rw [map_smul, nonUnitalMvMonomialEval_def, nonUnitalMvMonomialEval_def, map_nonUnitalListProd,
    List.map_flatMap, hrep]
/-- Evaluating a zero-constant-term polynomial $f$ at $x_i \cdot e$ ($e^2 = e$) gives
$f(x_1, \dots, x_m) \cdot e$. -/
lemma nonUnitalMvEval_smul_idempotent [IsScalarTower F A A] [SMulCommClass F A A]
    {e : A} (he : IsIdempotentElem e) {f : MvPolynomial (Fin m) F}
    (hf : MvPolynomial.constantCoeff f = 0) (x : Fin m → F) :
    nonUnitalMvEval f (fun i ↦ x i • e) = MvPolynomial.eval x f • e := by
  have h0 : (0 : Fin m →₀ ℕ) ∉ f.support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq]; exact not_not.mpr hf
  rw [nonUnitalMvEval_def, Finset.erase_eq_of_notMem h0, ← mvEval_field_eq_eval, mvEval_def,
    Finset.sum_smul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  let cs : List F := (List.finRange m).flatMap fun i ↦ List.replicate (s i) (x i)
  have hcs : cs ≠ [] := mt (flatMap_replicate_eq_nil_iff x s).mp (fun h ↦ h0 (h ▸ hs))
  have hmap : cs.map (· • e) =
      (List.finRange m).flatMap fun i ↦ List.replicate (s i) (x i • e) := by
    simp [cs, List.map_flatMap, List.map_replicate]
  have hprod : cs.prod = mvMonomialEval x s := by
    simpa [cs, mvMonomialEval_def] using list_prod_flatMap_replicate (List.finRange m) x s
  rw [nonUnitalMvMonomialEval_def, ← hmap, nonUnitalListProd_map_smul_idempotent he hcs, hprod,
    smul_smul, ← smul_eq_mul]
/-- Evaluating `mvToPolyAlgEquiv.symm f` via `nonUnitalMvEval` equals
`nonUnitalPolyEval f (a 0)`. -/
lemma nonUnitalMvEval_mvToPolyAlgEquiv_symm (f : Polynomial F) (a : Fin 1 → A) :
    nonUnitalMvEval (mvToPolyAlgEquiv.symm f) a = nonUnitalPolyEval f (a 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, nonUnitalMvEval_add, nonUnitalPolyEval_add, hp, hq]
  | monomial k c =>
    have hsymm : mvToPolyAlgEquiv.symm (Polynomial.monomial k c) =
        MvPolynomial.monomial (Finsupp.single 0 k) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mvToPolyAlgEquiv_symm_C,
        mvToPolyAlgEquiv_symm_X, MvPolynomial.C_mul_X_pow_eq_monomial]
    have hmon : nonUnitalMvMonomialEval a (Finsupp.single (0 : Fin 1) k) =
        nonUnitalPow (a 0) k := by
      have hfr : List.finRange 1 = [(0 : Fin 1)] := rfl
      simp [nonUnitalMvMonomialEval_def, hfr, nonUnitalListProd_replicate]
    rw [hsymm, nonUnitalMvEval_monomial, nonUnitalPolyEval_monomial, hmon]
/-- Non-unital $1$-variable multivariate evaluation of $g \in F[x_1]$ equals
`nonUnitalPolyEval (mvToPolyAlgEquiv g) (a 0)`. -/
lemma nonUnitalMvEval_eq_nonUnitalPolyEval_mvToPolyAlgEquiv (g : MvPolynomial (Fin 1) F)
    (a : Fin 1 → A) : nonUnitalMvEval g a = nonUnitalPolyEval (mvToPolyAlgEquiv g) (a 0) := by
  simpa using nonUnitalMvEval_mvToPolyAlgEquiv_symm (mvToPolyAlgEquiv g) a
/-- Injectivity of non-unital $1$-variable multivariate evaluation is equivalent to injectivity of
non-unital univariate evaluation under `mvToPolyAlgEquiv`. -/
lemma nonUnitalMvEval_fin_one_injective_iff (g : MvPolynomial (Fin 1) F) :
    Function.Injective (nonUnitalMvEval g : (Fin 1 → A) → A) ↔
      Function.Injective (nonUnitalPolyEval (mvToPolyAlgEquiv g) : A → A) := by
  refine ⟨fun hg x y hxy ↦ ?_, fun hp a b hab ↦ ?_⟩
  · exact congrFun (hg (by
      simpa [nonUnitalMvEval_eq_nonUnitalPolyEval_mvToPolyAlgEquiv] using hxy :
      nonUnitalMvEval g (fun _ ↦ x) = nonUnitalMvEval g (fun _ ↦ y))) 0
  · rw [nonUnitalMvEval_eq_nonUnitalPolyEval_mvToPolyAlgEquiv,
      nonUnitalMvEval_eq_nonUnitalPolyEval_mvToPolyAlgEquiv] at hab
    have h0 := hp hab; ext i; rw [Fin.eq_zero i]; exact h0
end NonUnitalMvEval
section NonUnitalMvEvalRing
variable {m : ℕ} {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
@[simp, grind =] lemma nonUnitalMvEval_neg (f : MvPolynomial (Fin m) F) (a : Fin m → A) :
    nonUnitalMvEval (-f) a = -nonUnitalMvEval f a := by
  have h : (-f : MvPolynomial (Fin m) F) = (-1 : F) • f := by simp
  rw [h, nonUnitalMvEval_smul, neg_one_smul]
@[simp, grind =] lemma nonUnitalMvEval_sub (f g : MvPolynomial (Fin m) F) (a : Fin m → A) :
    nonUnitalMvEval (f - g) a = nonUnitalMvEval f a - nonUnitalMvEval g a := by
  rw [sub_eq_add_neg, nonUnitalMvEval_add, nonUnitalMvEval_neg, sub_eq_add_neg]
end NonUnitalMvEvalRing
section CornerEvalBridge
/-- When $e \ne 0$ is an idempotent in a non-unital semiring $A$, the corner semiring `he.Corner`
($e A e$) is nontrivial since its multiplicative identity $e$ differs from $0$. -/
lemma cornerNontrivial {A : Type*} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)
    (he0 : e ≠ 0) : Nontrivial he.Corner :=
  ⟨⟨1, 0, fun h ↦ he0 (by simpa using congrArg Subtype.val h)⟩⟩

variable {m : ℕ} {F A : Type*} [CommSemiring F] [NonUnitalSemiring A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] {e : A}

/-- Inclusion of the unital corner $F$-algebra `he.Corner` ($e A e$) into the ambient non-unital
$F$-algebra $A$ as a non-unital $F$-algebra homomorphism. -/
def cornerToNonUnitalAlgHom (he : IsIdempotentElem e) : he.Corner →ₙₐ[F] A where
  toFun := Subtype.val
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma cornerToNonUnitalAlgHom_apply (he : IsIdempotentElem e) (x : he.Corner) :
    cornerToNonUnitalAlgHom (F := F) he x = x.val := by rfl

/-- The inclusion `cornerToNonUnitalAlgHom` of `he.Corner` into $A$ is injective. -/
lemma cornerToNonUnitalAlgHom_injective (he : IsIdempotentElem e) :
    Function.Injective (cornerToNonUnitalAlgHom (F := F) he) :=
  Subtype.val_injective

/-- Unital evaluation on `he.Corner` agrees with `nonUnitalPolyEval` on $A$ when $f(0) = 0$. -/
lemma val_polyEval_corner (he : IsIdempotentElem e) {f : Polynomial F} (hf : f.coeff 0 = 0)
    (x : he.Corner) : (polyEval f x).val = nonUnitalPolyEval f x.val := by
  rw [← nonUnitalPolyEval_eq_polyEval hf x, ← cornerToNonUnitalAlgHom_apply (F := F) he,
    nonUnitalPolyEval_nonUnitalAlgHom, cornerToNonUnitalAlgHom_apply]

/-- Unital multivariate evaluation on `he.Corner` agrees with `nonUnitalMvEval` on $A$ when
`constantCoeff f = 0`. -/
lemma val_mvEval_corner (he : IsIdempotentElem e) {f : MvPolynomial (Fin m) F}
    (hf : MvPolynomial.constantCoeff f = 0) (x : Fin m → he.Corner) :
    (mvEval f x).val = nonUnitalMvEval f (fun i ↦ (x i).val) := by
  rw [← nonUnitalMvEval_eq_mvEval hf x, ← cornerToNonUnitalAlgHom_apply (F := F) he,
    nonUnitalMvEval_nonUnitalAlgHom]
  simp only [cornerToNonUnitalAlgHom_apply]

/-- Injectivity of `nonUnitalPolyEval f` on $A$ restricts to injectivity of `polyEval f` on
`he.Corner` when $f(0) = 0$. -/
lemma polyEval_corner_injective_of_nonUnitalPolyEval_injective (he : IsIdempotentElem e)
    {f : Polynomial F} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) :
    Function.Injective (polyEval f : he.Corner → he.Corner) := fun _ _ hxy ↦
  Subtype.ext <| hinj (by rw [← val_polyEval_corner he hf, ← val_polyEval_corner he hf, hxy])

/-- Injectivity of `nonUnitalMvEval f` on $A^m$ restricts to injectivity of `mvEval f` on
`(he.Corner)^m` when `constantCoeff f = 0`. -/
lemma mvEval_corner_injective_of_nonUnitalMvEval_injective (he : IsIdempotentElem e)
    {f : MvPolynomial (Fin m) F} (hf : MvPolynomial.constantCoeff f = 0)
    (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) :
    Function.Injective (mvEval f : (Fin m → he.Corner) → he.Corner) := fun x y hxy ↦
  funext fun i ↦ Subtype.ext <| congrFun (hinj <|
    (val_mvEval_corner he hf x).symm.trans <|
      (congrArg Subtype.val hxy).trans (val_mvEval_corner he hf y)) i
end CornerEvalBridge
section RemarkUnital
variable {m : ℕ} {F A : Type*} [Field F] [Ring A] [Algebra F A]
/-- If `mvEval f` is injective on $A^m$ for nontrivial unital $A$ and $m \ge 1$, then $f$ is
nonconstant. -/
theorem ne_C_of_mvEval_injective [Nontrivial A] {f : MvPolynomial (Fin m) F} (hm : 0 < m)
    (hinj : Function.Injective (mvEval f : (Fin m → A) → A)) (c : F) :
    f ≠ MvPolynomial.C c := by
  rintro rfl
  have h : mvEval (MvPolynomial.C c : MvPolynomial (Fin m) F) (0 : Fin m → A) =
      mvEval (MvPolynomial.C c : MvPolynomial (Fin m) F) (fun _ ↦ (1 : A)) := by simp
  exact zero_ne_one (congrFun (hinj h) ⟨0, hm⟩)
/-- If `polyEval f` is injective on a nontrivial unital $F$-algebra $A$, then $\deg f \ge 1$. -/
theorem natDegree_pos_of_polyEval_injective [Nontrivial A] {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) : 0 < f.natDegree := by
  by_contra hdeg; have hf := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hdeg)
  exact zero_ne_one (hinj (by rw [hf, polyEval_C, polyEval_C] : polyEval f (0 : A) = polyEval f 1))
/-- If `polyEval f` is injective on a nontrivial unital $F$-algebra $A$, then $f$ is
nonconstant. -/
theorem ne_C_of_polyEval_injective [Nontrivial A] {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) (c : F) : f ≠ Polynomial.C c := by
  have hpos := natDegree_pos_of_polyEval_injective hinj
  rintro rfl
  simp at hpos
/-- An affine linear polynomial $a X + b$ ($a \ne 0$) induces a bijective evaluation map on $A$. -/
theorem polyEval_linear_bijective {a : F} (ha : a ≠ 0) (b : F) :
    Function.Bijective (polyEval (Polynomial.C a * Polynomial.X + Polynomial.C b) : A → A) := by
  have heq : ∀ x : A,
      polyEval (Polynomial.C a * Polynomial.X + Polynomial.C b) x = a • x + algebraMap F A b :=
    fun x ↦ by simp [Algebra.smul_def]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ a⁻¹ • (y - algebraMap F A b), ?_, ?_⟩
  · intro x; dsimp only; rw [heq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ha, one_smul]
  · intro y; dsimp only; rw [heq, smul_smul, mul_inv_cancel₀ ha, one_smul, sub_add_cancel]
/-- An affine linear polynomial $a X + b$ ($a \ne 0$) induces an injective evaluation map on $A$. -/
theorem polyEval_linear_injective {a : F} (ha : a ≠ 0) (b : F) :
    Function.Injective (polyEval (Polynomial.C a * Polynomial.X + Polynomial.C b) : A → A) :=
  (polyEval_linear_bijective ha b).injective
/-- Every polynomial $f \in F[X]$ of degree $1$ induces an injective evaluation map on $A$. -/
theorem polyEval_injective_of_natDegree_eq_one {f : Polynomial F} (hf : f.natDegree = 1) :
    Function.Injective (polyEval f : A → A) := by
  have hc1 : f.coeff 1 ≠ 0 := by
    rw [← hf, ← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)]
  exact polyEval_linear_injective hc1 (f.coeff 0)
/-- If `mvEval f` is injective on a nontrivial unital $F$-algebra $A$, then evaluation of $f$ on
$F^m$ is also injective. -/
theorem mvEval_field_injective_of_mvEval_injective [Nontrivial A] {f : MvPolynomial (Fin m) F}
    (hinj : Function.Injective (mvEval f : (Fin m → A) → A)) :
    Function.Injective (fun x : Fin m → F ↦ MvPolynomial.eval x f) := by
  intro x y hxy; dsimp only at hxy
  have hfun := hinj (by rw [mvEval_algebraMap, mvEval_algebraMap, hxy] :
    mvEval f (fun i ↦ algebraMap F A (x i)) = mvEval f (fun i ↦ algebraMap F A (y i)))
  ext i; exact (algebraMap F A).injective (congrFun hfun i)
/-- If `polyEval f` is injective on a nontrivial unital $F$-algebra $A$, then `f.eval` on $F$ is
also injective. -/
theorem eval_injective_of_polyEval_injective [Nontrivial A] {f : Polynomial F}
    (hinj : Function.Injective (polyEval f : A → A)) :
    Function.Injective (fun x : F ↦ f.eval x) := by
  intro x y hxy; dsimp only at hxy
  exact (algebraMap F A).injective <| hinj <| by rw [polyEval_algebraMap, polyEval_algebraMap, hxy]
end RemarkUnital
section RemarkNonUnital
variable {m : ℕ} {F A : Type*} [Field F] [NonUnitalRing A] [Module F A]
/-- If `nonUnitalMvEval f` is injective on $A^m$ for nontrivial non-unital $A$ and $m \ge 1$, then
$f$ is nonconstant. -/
theorem ne_C_of_nonUnitalMvEval_injective [Nontrivial A] {f : MvPolynomial (Fin m) F} (hm : 0 < m)
    (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) (c : F) :
    f ≠ MvPolynomial.C c := by
  rintro rfl; obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  have h : nonUnitalMvEval (MvPolynomial.C c : MvPolynomial (Fin m) F) (fun _ ↦ a₀) =
      nonUnitalMvEval (MvPolynomial.C c : MvPolynomial (Fin m) F) 0 := by simp
  exact ha₀ (congrFun (hinj h) ⟨0, hm⟩)
/-- If `nonUnitalMvEval f` is injective on $A^m$ for nontrivial non-unital $A$ and $m \ge 1$, then
$f \ne 0$. -/
theorem ne_zero_of_nonUnitalMvEval_injective [Nontrivial A] {f : MvPolynomial (Fin m) F}
    (hm : 0 < m) (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) : f ≠ 0 := by
  simpa using ne_C_of_nonUnitalMvEval_injective hm hinj 0
/-- If `nonUnitalPolyEval f` is injective on a nontrivial non-unital $F$-algebra $A$, then
$\deg f \ge 1$. -/
theorem natDegree_pos_of_nonUnitalPolyEval_injective [Nontrivial A] {f : Polynomial F}
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) : 0 < f.natDegree := by
  by_contra hdeg; have hf := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hdeg)
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  exact ha₀ <| hinj (by rw [hf, nonUnitalPolyEval_C, nonUnitalPolyEval_C])
/-- Homogeneous linear polynomial $a X$ ($a \ne 0$) induces a bijective evaluation map on a
non-unital associative $F$-algebra $A$. -/
theorem nonUnitalPolyEval_linear_bijective {a : F} (ha : a ≠ 0) :
    Function.Bijective (nonUnitalPolyEval (Polynomial.C a * Polynomial.X) : A → A) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y ↦ a⁻¹ • y, ?_, ?_⟩
  · intro x; dsimp only; rw [nonUnitalPolyEval_C_mul_X, smul_smul, inv_mul_cancel₀ ha, one_smul]
  · intro y; dsimp only; rw [nonUnitalPolyEval_C_mul_X, smul_smul, mul_inv_cancel₀ ha, one_smul]
/-- Homogeneous linear polynomial $a X$ ($a \ne 0$) induces an injective evaluation map on $A$. -/
theorem nonUnitalPolyEval_linear_injective {a : F} (ha : a ≠ 0) :
    Function.Injective (nonUnitalPolyEval (Polynomial.C a * Polynomial.X) : A → A) :=
  (nonUnitalPolyEval_linear_bijective ha).injective
/-- Every polynomial $f \in F[X]$ of degree $1$ induces an injective non-unital evaluation map
on $A$. -/
theorem nonUnitalPolyEval_injective_of_natDegree_eq_one {f : Polynomial F}
    (hf : f.natDegree = 1) : Function.Injective (nonUnitalPolyEval f : A → A) := by
  have hc1 : f.coeff 1 ≠ 0 := by
    rw [← hf, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
  have heq : (nonUnitalPolyEval f : A → A) =
      nonUnitalPolyEval (Polynomial.C (f.coeff 1) * Polynomial.X) := funext fun x ↦ by
    nth_rw 1 [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hf)]
    rw [nonUnitalPolyEval_add, nonUnitalPolyEval_C, add_zero]
  rw [heq]
  exact nonUnitalPolyEval_linear_injective hc1
/-- If $A$ contains a nonzero idempotent $e$ and `nonUnitalMvEval f` is injective on $A^m$ for a
zero-constant-term polynomial $f$, then evaluation of $f$ on $F^m$ is injective. -/
theorem mvEval_field_injective_of_nonUnitalMvEval_injective [IsScalarTower F A A]
    [SMulCommClass F A A] {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0)
    {f : MvPolynomial (Fin m) F} (hf : MvPolynomial.constantCoeff f = 0)
    (hinj : Function.Injective (nonUnitalMvEval f : (Fin m → A) → A)) :
    Function.Injective (fun x : Fin m → F ↦ MvPolynomial.eval x f) := by
  have : Nontrivial he.Corner := cornerNontrivial he he0
  exact mvEval_field_injective_of_mvEval_injective
    (mvEval_corner_injective_of_nonUnitalMvEval_injective he hf hinj)
/-- If $A$ contains a nonzero idempotent $e$ and `nonUnitalPolyEval f` is injective on $A$ for a
zero-constant-term polynomial $f \in F[X]$, then `f.eval` on $F$ is injective. -/
theorem eval_injective_of_nonUnitalPolyEval_injective [IsScalarTower F A A] [SMulCommClass F A A]
    {e : A} (he : IsIdempotentElem e) (he0 : e ≠ 0) {f : Polynomial F} (hf : f.coeff 0 = 0)
    (hinj : Function.Injective (nonUnitalPolyEval f : A → A)) :
    Function.Injective (fun x : F ↦ f.eval x) := by
  have : Nontrivial he.Corner := cornerNontrivial he he0
  exact eval_injective_of_polyEval_injective
    (polyEval_corner_injective_of_nonUnitalPolyEval_injective he hf hinj)
end RemarkNonUnital
section AlgebraIsoInvariance
variable {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
/-- If $\varphi : A \to B$ is a bijective $F$-algebra homomorphism, then `polyEval f` is injective
on $A$ if and only if `polyEval f` is injective on $B$. -/
theorem polyEval_injective_iff_of_bijective_algHom (φ : A →ₐ[F] B) (hφ : Function.Bijective φ)
    (f : Polynomial F) :
    Function.Injective (polyEval f : A → A) ↔ Function.Injective (polyEval f : B → B) := by
  refine ⟨fun hA b₁ b₂ hb ↦ ?_, fun hB a₁ a₂ ha ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := hφ.surjective b₁; obtain ⟨a₂, rfl⟩ := hφ.surjective b₂
    rw [← polyEval_algHom, ← polyEval_algHom] at hb; exact congrArg φ (hA (hφ.injective hb))
  · exact hφ.injective <| hB <| by rw [← polyEval_algHom, ← polyEval_algHom, ha]
/-- Invariance of univariate evaluation injectivity under an $F$-algebra equivalence
$A \simeq_F B$. -/
theorem polyEval_injective_iff_of_algEquiv (φ : A ≃ₐ[F] B) (f : Polynomial F) :
    Function.Injective (polyEval f : A → A) ↔ Function.Injective (polyEval f : B → B) :=
  polyEval_injective_iff_of_bijective_algHom φ.toAlgHom φ.bijective f
/-- If $\varphi : A \to B$ is a bijective $F$-algebra homomorphism, then `mvEval f` is injective
on $A^m$ if and only if `mvEval f` is injective on $B^m$. -/
theorem mvEval_injective_iff_of_bijective_algHom {m : ℕ} (φ : A →ₐ[F] B)
    (hφ : Function.Bijective φ) (f : MvPolynomial (Fin m) F) :
    Function.Injective (mvEval f : (Fin m → A) → A) ↔
      Function.Injective (mvEval f : (Fin m → B) → B) := by
  refine ⟨fun hA b₁ b₂ hb ↦ ?_, fun hB a₁ a₂ ha ↦ ?_⟩
  · choose a₁ ha₁ using fun i ↦ hφ.surjective (b₁ i)
    choose a₂ ha₂ using fun i ↦ hφ.surjective (b₂ i)
    have hb' : mvEval f (fun i ↦ φ (a₁ i)) = mvEval f (fun i ↦ φ (a₂ i)) := by
      simpa [ha₁, ha₂] using hb
    rw [← mvEval_algHom, ← mvEval_algHom] at hb'
    have haeq := hA (hφ.injective hb')
    ext i; rw [← ha₁ i, ← ha₂ i, congrFun haeq i]
  · have ha' : mvEval f (fun i ↦ φ (a₁ i)) = mvEval f (fun i ↦ φ (a₂ i)) := by
      rw [← mvEval_algHom, ← mvEval_algHom, ha]
    have hfa := hB ha'
    ext i; exact hφ.injective (congrFun hfa i)
/-- Invariance of multivariate evaluation injectivity under an $F$-algebra equivalence
$A \simeq_F B$. -/
theorem mvEval_injective_iff_of_algEquiv {m : ℕ} (φ : A ≃ₐ[F] B)
    (f : MvPolynomial (Fin m) F) :
    Function.Injective (mvEval f : (Fin m → A) → A) ↔
      Function.Injective (mvEval f : (Fin m → B) → B) :=
  mvEval_injective_iff_of_bijective_algHom φ.toAlgHom φ.bijective f
end AlgebraIsoInvariance
section NonUnitalAlgebraIsoInvariance
variable {F A B : Type*} [Field F] [NonUnitalRing A] [Module F A]
  [NonUnitalRing B] [Module F B]
/-- If $\varphi : A \to B$ is a bijective non-unital $F$-algebra homomorphism, then
`nonUnitalPolyEval f` is injective on $A$ if and only if `nonUnitalPolyEval f` is injective on
$B$. -/
theorem nonUnitalPolyEval_injective_iff_of_bijective_nonUnitalAlgHom (φ : A →ₙₐ[F] B)
    (hφ : Function.Bijective φ) (f : Polynomial F) :
    Function.Injective (nonUnitalPolyEval f : A → A) ↔
      Function.Injective (nonUnitalPolyEval f : B → B) := by
  refine ⟨fun hA b₁ b₂ hb ↦ ?_, fun hB a₁ a₂ ha ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := hφ.surjective b₁; obtain ⟨a₂, rfl⟩ := hφ.surjective b₂
    rw [← nonUnitalPolyEval_nonUnitalAlgHom, ← nonUnitalPolyEval_nonUnitalAlgHom] at hb
    exact congrArg φ (hA (hφ.injective hb))
  · exact hφ.injective <| hB <| by
      rw [← nonUnitalPolyEval_nonUnitalAlgHom, ← nonUnitalPolyEval_nonUnitalAlgHom, ha]
/-- If $\varphi : A \to B$ is a bijective non-unital $F$-algebra homomorphism, then
`nonUnitalMvEval f` is injective on $A^m$ if and only if `nonUnitalMvEval f` is injective on
$B^m$. -/
theorem nonUnitalMvEval_injective_iff_of_bijective_nonUnitalAlgHom {m : ℕ} (φ : A →ₙₐ[F] B)
    (hφ : Function.Bijective φ) (f : MvPolynomial (Fin m) F) :
    Function.Injective (nonUnitalMvEval f : (Fin m → A) → A) ↔
      Function.Injective (nonUnitalMvEval f : (Fin m → B) → B) := by
  refine ⟨fun hA b₁ b₂ hb ↦ ?_, fun hB a₁ a₂ ha ↦ ?_⟩
  · choose a₁ ha₁ using fun i ↦ hφ.surjective (b₁ i)
    choose a₂ ha₂ using fun i ↦ hφ.surjective (b₂ i)
    have hb' : nonUnitalMvEval f (fun i ↦ φ (a₁ i)) =
        nonUnitalMvEval f (fun i ↦ φ (a₂ i)) := by
      simpa [ha₁, ha₂] using hb
    rw [← nonUnitalMvEval_nonUnitalAlgHom, ← nonUnitalMvEval_nonUnitalAlgHom] at hb'
    have haeq := hA (hφ.injective hb')
    ext i; rw [← ha₁ i, ← ha₂ i, congrFun haeq i]
  · have ha' : nonUnitalMvEval f (fun i ↦ φ (a₁ i)) =
        nonUnitalMvEval f (fun i ↦ φ (a₂ i)) := by
      rw [← nonUnitalMvEval_nonUnitalAlgHom, ← nonUnitalMvEval_nonUnitalAlgHom, ha]
    have hfa := hB ha'
    ext i; exact hφ.injective (congrFun hfa i)
end NonUnitalAlgebraIsoInvariance
section NonUnitalCornerWitness
private def upperRowSubalgebra : NonUnitalSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := { M : Matrix (Fin 2) (Fin 2) ℚ | M 1 0 = 0 ∧ M 1 1 = 0 }
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  mul_mem' {A B} hA hB :=
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2],
     by simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2]⟩
  smul_mem' c {A} hA := ⟨by simp [hA.1], by simp [hA.2]⟩

private def upperRowElem (a b : ℚ) : upperRowSubalgebra :=
  ⟨Matrix.of ![![a, b], ![0, 0]], rfl, rfl⟩

/-- Standing-hypothesis non-vacuity witness for `CornerEvalBridge` and `RemarkNonUnital`: there
exists a genuinely non-unital, non-commutative associative $\mathbb{Q}$-algebra $A$ (having no
two-sided multiplicative identity) containing a nonzero idempotent $e$ (so its corner algebra
$e A e$ is nontrivial) on which `nonUnitalPolyEval (3 * Polynomial.X)` is injective. -/
theorem witness_nonUnital_corner_and_linear_eval :
    ∃ (A : Type) (_ : NonUnitalRing A) (_ : Module ℚ A)
      (_ : IsScalarTower ℚ A A) (_ : SMulCommClass ℚ A A) (e : A)
      (he : IsIdempotentElem e),
      e ≠ 0 ∧ Nontrivial he.Corner ∧
      (¬ ∃ u : A, ∀ a : A, u * a = a ∧ a * u = a) ∧
      (∃ x y : A, x * y ≠ y * x) ∧
      Function.Injective (nonUnitalPolyEval (3 * Polynomial.X : Polynomial ℚ) : A → A) := by
  let e : upperRowSubalgebra := upperRowElem 1 0
  have he : IsIdempotentElem e := by
    ext i j
    change (e.1 * e.1) i j = e.1 i j
    fin_cases i <;> fin_cases j <;> simp [e, upperRowElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he0 : e ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : upperRowSubalgebra ↦ M.1 0 0) h
    change (1 : ℚ) = 0 at h00
    norm_num at h00
  have hcorner : Nontrivial he.Corner := cornerNontrivial he he0
  have hnonunital :
      ¬ ∃ u : upperRowSubalgebra, ∀ a : upperRowSubalgebra, u * a = a ∧ a * u = a := by
    rintro ⟨u, hu⟩
    have hmul := congrArg (fun M : upperRowSubalgebra ↦ M.1 0 1) (hu (upperRowElem 0 1)).2
    have hmul' : u.1 1 1 = 1 := by
      simpa [upperRowElem, Matrix.mul_apply, Fin.sum_univ_two] using hmul
    rw [u.2.2] at hmul'
    exact zero_ne_one hmul'
  have hnoncomm : ∃ x y : upperRowSubalgebra, x * y ≠ y * x := by
    refine ⟨upperRowElem 1 0, upperRowElem 0 1, fun h ↦ ?_⟩
    have h01 := congrArg (fun M : upperRowSubalgebra ↦ M.1 0 1) h
    simp [upperRowElem, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hinj : Function.Injective
      (nonUnitalPolyEval (3 * Polynomial.X : Polynomial ℚ) :
        upperRowSubalgebra → upperRowSubalgebra) := by
    rw [← map_ofNat Polynomial.C 3]
    exact nonUnitalPolyEval_linear_injective (by norm_num : (3 : ℚ) ≠ 0)
  exact ⟨upperRowSubalgebra, inferInstance, inferInstance, inferInstance, inferInstance,
    e, he, he0, hcorner, hnonunital, hnoncomm, hinj⟩
end NonUnitalCornerWitness
end Papers.arxiv_2508_17570
end
