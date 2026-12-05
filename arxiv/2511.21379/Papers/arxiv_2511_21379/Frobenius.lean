module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixia Zhang, Panyue Zhou, "Triangulated
   categories arising from n-fold matrix factorizations", arXiv:2511.21379,
   https://arxiv.org/abs/2511.21379, DOI: https://doi.org/10.1142/s0219498828500818. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21379.Adjunctions
public import Papers.arxiv_2511_21379.ExactStructure
public import Papers.arxiv_2511_21379.Suspension
public import TauCeti.CategoryTheory.Exact.Stable.Triangulated

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.CategoryTheory.Exact.HomologicalComplex.Frobenius
import TauCeti.CategoryTheory.Exact.Product

/-!
# Projectives, Injectives, Frobenius Exactness, and Stable Triangulated Structure on `Fact_n`

This module formalizes the relative projective and injective objects of the category
$\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ of $n$-fold $(\mathcal{A}, T)$-factorizations of a
commuting natural transformation $\omega : \mathrm{Id}_{\mathcal{A}} \to T$ equipped with the
componentwise exact structure $\tilde{\mathcal{E}}$, characterizes when
$(\mathrm{Fact}_{n}(\mathcal{A}, T, \omega), \tilde{\mathcal{E}})$ is a Frobenius exact category,
deduces Happel's triangulated structure on its projective-injective stable category, establishes
the signed-suspension right adjunction $(\mathrm{pr}^{n-1} \circ \Sigma, \theta^{1})$ for even
$n$, and provides concrete counterexamples and non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-2511.21379».NFoldFactorization.thetaZeroCompEvalIso`,
  `isConflationExact_thetaFunctor_zero`: natural isomorphism
  $\mathrm{pr}^{j} \circ \theta^{0} \cong \mathrm{Id}_{\mathcal{A}}$ and unconditional conflation
  exactness of $\theta^{0}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.isProjective_thetaFunctor`,
  `isProjective_thetaFunctor_zero`, `isProjective_thetaFunctor_one`: unconditional preservation of
  relative projectives by $\theta^{s}$ for all $s \in \mathrm{Fin}\,n$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.isInjective_thetaFunctor_zero`,
  `isInjective_thetaFunctor_functor_obj`, `isInjective_thetaFunctor`,
  `isInjective_thetaFunctor_one`: preservation of relative injectives by $\theta^{0}$
  unconditionally, by $\theta^{s} \circ T$ ($s > 0$) unconditionally, and by $\theta^{s}$ when $T$
  is conflation-exact.
- `Papers.«arxiv-2511.21379».NFoldFactorization.enoughProjectives_componentwiseExact`,
  `componentwiseExact_isProjective_iff`, `componentwiseExact_isProjective_two_iff`: unconditional
  transfer of enough projectives and characterization of relative projectives as retracts of
  $\bigoplus_{s \in \mathrm{Fin}\,n} \theta^{s}(P^{s})$ (recovering
  $\theta^{0}(P^{0}) \oplus \theta^{1}(P^{1})$ at $n = 2$).
- `Papers.«arxiv-2511.21379».NFoldFactorization.enoughInjectives_componentwiseExact`,
  `componentwiseExact_isInjective_unconditional_iff`, `componentwiseExact_isInjective_iff`,
  `componentwiseExact_isInjective_two_iff`: unconditional transfer of enough injectives and
  characterizations of relative injectives.
- `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isFrobenius`,
  `componentwiseExact_isFrobenius_iff`, `componentwiseExact_one_isFrobenius`,
  `abelian_componentwiseExact_isFrobenius`: Frobenius exactness under conflation-exact $T$ and
  $T^{-1}$, sharp necessary-and-sufficient condition for $n \ge 2$, unconditional $n = 1$ case,
  and unconditional specialization to Frobenius abelian categories.
- `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExactStableHasShift`,
  `componentwiseExactStableShiftAdditive`, `componentwiseExactStablePretriangulated`,
  `componentwiseExact_stableIsTriangulated`, `componentwiseExact_stableIsTriangulated_of_exact`,
  `abelian_componentwiseExact_stableIsTriangulated`: triangulated structure on the stable category
  of $(\mathrm{Fact}_{n}(\mathcal{A}, T, \omega), \tilde{\mathcal{E}})$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionCompEvalLastIso`,
  `suspensionCompEvalLastAdjThetaOne`, `isInjective_thetaFunctor_one_via_suspension`: natural
  isomorphism $\Sigma \ggg \mathrm{pr}^{n-1} \cong \mathrm{pr}^{0} \ggg T$, right adjunction
  $(\Sigma \ggg \mathrm{pr}^{n-1}) \dashv \theta^{1}$ for even $n$, and the resulting preservation
  of relative injectives by $\theta^{1}$.
- `Papers.«arxiv-2511.21379».NFoldFactorization.exists_abelian_isFrobenius_not_retract_biprod`,
  `exists_isFrobenius_not_isInjective_thetaOne`, `exists_isFrobenius_nonSplit_nontrivial_stable`,
  `exists_curved_isFrobenius_nonSplit_nontrivial_stable`: concrete counterexamples and
  non-abelian (including curved $\omega \neq 0$) intended-domain non-vacuity witnesses.

## Source correspondence

Formalizes Section 4 (Lemmas 4.6--4.8, Theorem 4.9, Corollary 4.10, and Remark 4.11(2)) of
Yixia Zhang and Panyue Zhou, *Triangulated categories arising from $n$-fold matrix factorizations*
(`arXiv:2511.21379v1`, `ZZ1126.tex`, lines 1861--1946):

- Lemma 4.6 (`\label{lem4}`):
  `Papers.«arxiv-2511.21379».NFoldFactorization.isProjective_thetaFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isProjective_thetaFunctor_zero`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isProjective_thetaFunctor_one`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isInjective_thetaFunctor_zero`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isInjective_thetaFunctor_functor_obj`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isInjective_thetaFunctor`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isInjective_thetaFunctor_one`.
- Lemma 4.7 (`\label{lem5}`):
  `Papers.«arxiv-2511.21379».NFoldFactorization.enoughProjectives_componentwiseExact`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isProjective_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isProjective_two_iff`.
- Lemma 4.8 (`\label{lem5 dual}`):
  `Papers.«arxiv-2511.21379».NFoldFactorization.enoughInjectives_componentwiseExact`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isInjective_unconditional_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isInjective_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isInjective_two_iff`.
- Theorem 4.9 (`\label{main2}`):
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isFrobenius`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_isFrobenius_iff`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.abelian_componentwiseExact_isFrobenius`.
- Corollary 4.10:
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_stableIsTriangulated`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.componentwiseExact_stableIsTriangulated_of_exact`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.abelian_componentwiseExact_stableIsTriangulated`.
- Remark 4.11(2):
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionCompEvalLastIso`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.suspensionCompEvalLastAdjThetaOne`,
  `Papers.«arxiv-2511.21379».NFoldFactorization.isInjective_thetaFunctor_one_via_suspension`.

## Formalization notes

- **Number of $\theta^{s}$ summands in Lemmas 4.7 and 4.8 (`arXiv:2511.21379v1`, `\label{lem5}`,
  `\label{lem5 dual}`)**: Both lemmas characterize projective (resp. injective) objects of
  $\mathrm{Fact}_{n}(\mathcal{A}, T, \omega)$ as direct summands of
  $\theta^{0}(P^{0}) \oplus \theta^{1}(P^{1})$ (resp.
  $\theta^{0}(I^{0}) \oplus \theta^{1}(I^{1})$), and their proofs construct a presentation from two
  morphisms out of $\theta^{0}(P^{0})$ and $\theta^{1}(P^{1})$. For $n = 2$ this is exact
  (`componentwiseExact_isProjective_two_iff`, `componentwiseExact_isInjective_two_iff`), whereas
  for $n \ge 3$ all $n$ functors $\theta^{0}, \dots, \theta^{n-1}$ are needed
  (`componentwiseExact_isProjective_iff`, `componentwiseExact_isInjective_iff`): on
  $\mathcal{A} = \mathrm{Mod}_{\mathbb{Q}}$ with its canonical abelian Frobenius structure,
  $T = \mathrm{Id}$, $\omega = 0$, and $n = 3$, the object $\theta^{2}(\mathbb{Q})$ is both
  projective and injective in $\mathrm{Fact}_{3}$ yet is not a retract of
  $\theta^{0}(C_{0}) \oplus \theta^{1}(C_{1})$ for any $C_{0}, C_{1} \in \mathcal{A}$
  (`exists_abelian_isFrobenius_not_retract_biprod`).
- **Exactness of the autoequivalence $T$ in Lemma 4.8, Theorem 4.9, and Corollary 4.10
  (`arXiv:2511.21379v1`, `\label{lem5 dual}`, `\label{main2}`)**: Lemma 4.6 (`\label{lem4}`)
  explicitly assumes that $T$ is an exact functor (used only in part (2) for $\theta^{1}$), whereas
  Lemma 4.8, Theorem 4.9, and Corollary 4.10 omit exactness of $T$ and $T^{-1}$ from their
  statements while invoking Lemma 4.6(2) in their proofs. Enough projectives and enough injectives
  transfer unconditionally (`enoughProjectives_componentwiseExact`,
  `enoughInjectives_componentwiseExact`), as does Frobenius exactness when $\mathcal{A}$ is abelian
  with its canonical exact structure (`abelian_componentwiseExact_isFrobenius`). For general exact
  structures and $n \ge 2$, $(\mathrm{Fact}_{n}(\mathcal{A}, T, \omega), \tilde{\mathcal{E}})$ is
  Frobenius if and only if both $T$ and $T^{-1}$ preserve $\mathcal{E}$-projective objects
  (`componentwiseExact_isFrobenius_iff`); without this hypothesis, on a product $H \times H$ of
  cochain-complex categories equipped with the product of the degreewise-split Frobenius structure
  and the split Frobenius structure under the coordinate-swap autoequivalence, there is a
  projective-injective object $P$ such that $\theta^{1}(P)$ is not injective and $\mathrm{Fact}_{2}$
  is not Frobenius (`exists_isFrobenius_not_isInjective_thetaOne`).
-/

public section

universe v u

namespace Papers.arxiv_2511_21379

open CategoryTheory

namespace NFoldFactorization

open Limits ZeroObject

/-! ### Internal exact-category and finite-biproduct helpers -/

section InternalHelpers

private def retractOfIsoRight {D : Type*} [Category* D] {X Y Z : D}
    (r : Retract X Y) (iso : Y ≅ Z) : Retract X Z where
  i := r.i ≫ iso.hom
  r := iso.inv ≫ r.r
  retract := by rw [Category.assoc, Iso.hom_inv_id_assoc, r.retract]

private lemma isInjective_of_adj_of_map_extension {C : Type u} [Category.{v} C]
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    {E' : TauCeti.ExactStructure D} {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {J : C}
    (hext : ∀ ⦃X Y : D⦄ {i : X ⟶ Y}, E'.IsInflation i →
      ∀ f : F.obj X ⟶ J, ∃ g : F.obj Y ⟶ J, F.map i ≫ g = f) :
    E'.isInjective (G.obj J) := by
  rw [TauCeti.ExactStructure.isInjective_iff]
  intro X Y i hi φ
  obtain ⟨g, hg⟩ := hext hi ((adj.homEquiv X J).symm φ)
  refine ⟨adj.homEquiv Y J g, (adj.homEquiv X J).symm.injective ?_⟩
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, hg]

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private lemma isInjective_map_right_adjoint
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
    (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D)
    {F : D ⥤ C} {G : C ⥤ D} [F.Additive] (adj : F ⊣ G)
    (hF : E'.IsConflationExact E F) {I : C} (hI : E.isInjective I) : E'.isInjective (G.obj I) :=
  isInjective_of_adj_of_map_extension adj fun {_ _ _} hi f ↦
    TauCeti.ExactStructure.isInjective_iff.1 hI (hF.map_isInflation hi) f

private lemma isProjective_biproduct [HasFiniteBiproducts C] (E : TauCeti.ExactStructure C)
    {n : ℕ} {Q : Fin n → C} (hQ : ∀ s : Fin n, E.isProjective (Q s)) : E.isProjective (⨁ Q) := by
  rw [TauCeti.ExactStructure.isProjective_iff]
  intro X Y p hp f
  refine ⟨biproduct.desc (fun s ↦ (hQ s).factorThru hp (biproduct.ι Q s ≫ f)), ?_⟩
  apply biproduct.hom_ext'; intro s; rw [biproduct.ι_desc_assoc, (hQ s).factorThru_comp]

private lemma isInjective_biproduct [HasFiniteBiproducts C] (E : TauCeti.ExactStructure C)
    {n : ℕ} {I : Fin n → C} (hI : ∀ s : Fin n, E.isInjective (I s)) : E.isInjective (⨁ I) := by
  rw [TauCeti.ExactStructure.isInjective_iff]
  intro X Y i hi f
  refine ⟨biproduct.lift (fun s ↦ (hI s).factorThru hi (f ≫ biproduct.π I s)), ?_⟩
  apply biproduct.hom_ext; intro s; rw [Category.assoc, biproduct.lift_π, (hI s).comp_factorThru]

private noncomputable def biproductFinTwoIso [HasFiniteBiproducts C] (F : Fin 2 → C) :
    (⨁ F) ≅ F 0 ⊞ F 1 where
  hom := biprod.lift (biproduct.π F 0) (biproduct.π F 1)
  inv := biprod.desc (biproduct.ι F 0) (biproduct.ι F 1)
  hom_inv_id := by apply biproduct.hom_ext'; intro s; fin_cases s <;> simp
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [biproduct.ι_π_ne _ (by decide : (0 : Fin 2) ≠ 1),
        biproduct.ι_π_ne _ (by decide : (1 : Fin 2) ≠ 0)]

end InternalHelpers

section EvalBiproductHelpers

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]

private noncomputable def evalBiproductIso [HasFiniteBiproducts A]
    (M : Fin n → NFoldFactorization T ω n) (j : Fin n) :
    (⨁ M).obj j ≅ ⨁ (fun s : Fin n ↦ (M s).obj j) where
  hom := biproduct.lift (fun s ↦ (biproduct.π M s).f j)
  inv := biproduct.desc (fun s ↦ (biproduct.ι M s).f j)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    have htot : ((eval T ω n j).map (∑ s : Fin n, biproduct.π M s ≫ biproduct.ι M s) :
        (⨁ M).obj j ⟶ (⨁ M).obj j) = 𝟙 ((⨁ M).obj j) := by rw [biproduct.total, eval_map, id_f]
    rw [← htot, (eval T ω n j).map_sum]; rfl
  inv_hom_id := by
    apply biproduct.hom_ext'; intro s; apply biproduct.hom_ext; intro t
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    rw [← comp_f]
    by_cases hst : s = t
    · subst hst; rw [biproduct.ι_π_self, id_f, biproduct.ι_π_self]
    · rw [biproduct.ι_π_ne _ hst, zero_f, biproduct.ι_π_ne _ hst]

@[simp]
private lemma evalBiproductIso_hom [HasFiniteBiproducts A]
    (M : Fin n → NFoldFactorization T ω n) (j : Fin n) :
    (evalBiproductIso M j).hom = biproduct.lift (fun s ↦ (biproduct.π M s).f j) := rfl

@[simp]
private lemma evalBiproductIso_inv [HasFiniteBiproducts A]
    (M : Fin n → NFoldFactorization T ω n) (j : Fin n) :
    (evalBiproductIso M j).inv = biproduct.desc (fun s ↦ (biproduct.ι M s).f j) := rfl

private lemma evalBiproductIso_inv_comp_desc_f [HasFiniteBiproducts A]
    {M : Fin n → NFoldFactorization T ω n} {X : NFoldFactorization T ω n}
    (a : ∀ s : Fin n, M s ⟶ X) (j : Fin n) :
    (evalBiproductIso M j).inv ≫ (biproduct.desc a).f j = biproduct.desc (fun s ↦ (a s).f j) := by
  rw [evalBiproductIso_inv]; apply biproduct.hom_ext'; intro s
  rw [biproduct.ι_desc_assoc, biproduct.ι_desc, ← comp_f, biproduct.ι_desc]

private lemma lift_f_comp_evalBiproductIso_hom [HasFiniteBiproducts A]
    {X : NFoldFactorization T ω n} {M : Fin n → NFoldFactorization T ω n}
    (b : ∀ s : Fin n, X ⟶ M s) (j : Fin n) :
    (biproduct.lift b).f j ≫ (evalBiproductIso M j).hom = biproduct.lift (fun s ↦ (b s).f j) := by
  rw [evalBiproductIso_hom]; apply biproduct.hom_ext; intro s
  rw [Category.assoc, biproduct.lift_π, biproduct.lift_π, ← comp_f, biproduct.lift_π]

end EvalBiproductHelpers

/-! ### Preservation and reflection of projectives and injectives under `θ^s` -/

section ThetaProjectiveInjective

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (E : TauCeti.ExactStructure A) (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor)

omit [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A] [e.functor.Additive] in
/-- The canonical natural isomorphism `θ^0 ⋙ pr^j ≅ 𝟭 A` for every `j : Fin n`. -/
def thetaZeroCompEvalIso (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (j : Fin n) : thetaFunctor e ω hω n 0 ⋙ eval e.functor ω n j ≅ 𝟭 A :=
  NatIso.ofComponents (fun C ↦ eqToIso (thetaFunctor_obj_obj_zero e ω hω n C j)) fun {C₁ C₂} f ↦ by
    change ((thetaFunctor e ω hω n 0).map f).f j ≫
        eqToHom (thetaFunctor_obj_obj_zero e ω hω n C₂ j) =
      eqToHom (thetaFunctor_obj_obj_zero e ω hω n C₁ j) ≫ f
    rw [thetaFunctor_map_f_of_ge e ω hω n 0 f
      (show ¬ j.val < (0 : Fin n).val by rw [Fin.val_zero]; exact Nat.not_lt_zero _)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The functor `θ^0` is unconditionally conflation-exact from `E` to
`componentwiseExact E e.functor ω n`. -/
theorem isConflationExact_thetaFunctor_zero
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (n : ℕ) [NeZero n] :
    E.IsConflationExact (componentwiseExact E e.functor ω n) (thetaFunctor e ω hω n 0) where
  map_conflation {S} hS := by
    rw [componentwiseExact_conflation_iff]; intro j; rw [← S.map_comp]
    exact (TauCeti.ExactStructure.IsConflationExact.id.of_iso
      (thetaZeroCompEvalIso e ω hω n j).symm).map_conflation hS

/-- For every `s : Fin n`, `θ^s` sends `E`-projective objects of `A` to
`componentwiseExact E e.functor ω n`-projective objects, with no exactness assumption on `e`. -/
theorem isProjective_thetaFunctor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) {P : A} (hP : E.isProjective P) :
    (componentwiseExact E e.functor ω n).isProjective ((thetaFunctor e ω hω n s).obj P) :=
  E.isProjective_map_adjoint (componentwiseExact E e.functor ω n) (thetaAdjEval e ω hω n s)
    (isConflationExact_eval E e.functor ω n s) hP

/-- `θ^0` sends `E`-projective objects of `A` to `componentwiseExact`-projective objects. -/
theorem isProjective_thetaFunctor_zero
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] {P : A} (hP : E.isProjective P) :
    (componentwiseExact E e.functor ω n).isProjective ((thetaFunctor e ω hω n 0).obj P) :=
  isProjective_thetaFunctor E e ω hω n 0 hP

/-- For `2 ≤ n`, `θ^1` sends `E`-projective objects of `A` to `componentwiseExact`-projective
objects, with no exactness assumption on `e`. -/
theorem isProjective_thetaFunctor_one
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) {P : A} (hP : E.isProjective P) :
    (componentwiseExact E e.functor ω n).isProjective
      ((thetaFunctor e ω hω n ⟨1, by omega⟩).obj P) :=
  isProjective_thetaFunctor E e ω hω n ⟨1, by omega⟩ hP

/-- Evaluating any `componentwiseExact`-projective object at index `n - 1` yields an
`E`-projective object in `A`. -/
theorem isProjective_eval_last_of_isProjective
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] {X : NFoldFactorization e.functor ω n}
    (hX : (componentwiseExact E e.functor ω n).isProjective X) :
    E.isProjective (X.obj ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) :=
  (componentwiseExact E e.functor ω n).isProjective_map_adjoint E
    (evalLastAdjThetaZero e ω hω n) (isConflationExact_thetaFunctor_zero E e ω hω n) hX

/-- `θ^0` sends `E`-injective objects of `A` to `componentwiseExact`-injective objects, with no
exactness assumption on `e`. -/
theorem isInjective_thetaFunctor_zero
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] {I : A} (hI : E.isInjective I) :
    (componentwiseExact E e.functor ω n).isInjective ((thetaFunctor e ω hω n 0).obj I) :=
  isInjective_map_right_adjoint E (componentwiseExact E e.functor ω n)
    (evalLastAdjThetaZero e ω hω n)
    (isConflationExact_eval E e.functor ω n
      ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) hI

/-- For every `s : Fin n` with `0 < s.val` and every `E`-injective object `I : A`, the twisted
object `(θ^s).obj (e.functor.obj I)` is `componentwiseExact`-injective, with no exactness
assumption on `e`. -/
theorem isInjective_thetaFunctor_functor_obj
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (s : Fin n) (hs : 0 < s.val) {I : A} (hI : E.isInjective I) :
    (componentwiseExact E e.functor ω n).isInjective
      ((thetaFunctor e ω hω n s).obj (e.functor.obj I)) := by
  refine isInjective_of_adj_of_map_extension (evalPrevCompFunctorAdjTheta e ω hω n s hs)
    fun {X Y i} hi f ↦ ?_
  let f' : e.functor.obj (X.obj ⟨s.val - 1, by omega⟩) ⟶ e.functor.obj I := f
  have hi_prev : E.IsInflation (i.f ⟨s.val - 1, by omega⟩) :=
    (componentwiseExact_isInflation_iff E e.functor ω n i).1 hi ⟨s.val - 1, by omega⟩
  obtain ⟨g₀, hg₀⟩ := TauCeti.ExactStructure.isInjective_iff.1 hI hi_prev (e.functor.preimage f')
  refine ⟨e.functor.map g₀, ?_⟩
  change e.functor.map (i.f ⟨s.val - 1, by omega⟩) ≫ e.functor.map g₀ = f'
  rw [← e.functor.map_comp, hg₀, e.functor.map_preimage]

/-- When `e.functor` is conflation-exact on `E`, `θ^s` sends `E`-injective objects of `A` to
`componentwiseExact`-injective objects for every `s : Fin n`. -/
theorem isInjective_thetaFunctor
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hT : E.IsConflationExact E e.functor) (s : Fin n) {I : A}
    (hI : E.isInjective I) :
    (componentwiseExact E e.functor ω n).isInjective ((thetaFunctor e ω hω n s).obj I) := by
  by_cases hs : 0 < s.val
  · exact isInjective_map_right_adjoint E (componentwiseExact E e.functor ω n)
      (evalPrevCompFunctorAdjTheta e ω hω n s hs)
      ((isConflationExact_eval E e.functor ω n ⟨s.val - 1, by omega⟩).comp hT) hI
  · have hs0 : s = 0 := Fin.ext (by change s.val = 0; omega)
    subst hs0; exact isInjective_thetaFunctor_zero E e ω hω n hI

/-- For `2 ≤ n`, when `e.functor` is conflation-exact on `E`, `θ^1` sends `E`-injective objects
of `A` to `componentwiseExact`-injective objects. -/
theorem isInjective_thetaFunctor_one
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hT : E.IsConflationExact E e.functor) (hn : 2 ≤ n)
    {I : A} (hI : E.isInjective I) :
    (componentwiseExact E e.functor ω n).isInjective
      ((thetaFunctor e ω hω n ⟨1, by omega⟩).obj I) :=
  isInjective_thetaFunctor E e ω hω n hT ⟨1, by omega⟩ hI

/-- Evaluating any `componentwiseExact`-injective object at index `0` yields an `E`-injective
object in `A`. -/
theorem isInjective_eval_zero_of_isInjective
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] {X : NFoldFactorization e.functor ω n}
    (hX : (componentwiseExact E e.functor ω n).isInjective X) : E.isInjective (X.obj 0) :=
  isInjective_map_right_adjoint (componentwiseExact E e.functor ω n) E
    (thetaAdjEval e ω hω n 0) (isConflationExact_thetaFunctor_zero E e ω hω n) hX

end ThetaProjectiveInjective

/-! ### Enough projectives and characterization of projective objects -/

section EnoughProjectives

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (E : TauCeti.ExactStructure A) (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor)

private lemma exists_deflation_from_biproduct_theta
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughProjectives) (X : NFoldFactorization e.functor ω n) :
    ∃ (P : Fin n → A) (p : (⨁ fun s : Fin n ↦ (thetaFunctor e ω hω n s).obj (P s)) ⟶ X),
      (∀ s : Fin n, E.isProjective (P s)) ∧ (componentwiseExact E e.functor ω n).IsDeflation p := by
  let _ : HasFiniteProducts A := hasFiniteProducts_of_has_binary_and_terminal
  let _ : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  let pres : ∀ s : Fin n, E.ProjectivePresentation (X.obj s) :=
    fun s ↦ hE.projectivePresentation (X.obj s)
  let M : Fin n → NFoldFactorization e.functor ω n :=
    fun s ↦ (thetaFunctor e ω hω n s).obj (pres s).P
  let a : ∀ s : Fin n, M s ⟶ X :=
    fun s ↦ ((thetaAdjEval e ω hω n s).homEquiv (pres s).P X).symm (pres s).p
  refine ⟨fun s ↦ (pres s).P, biproduct.desc a, fun s ↦ (pres s).isProjective, ?_⟩
  rw [componentwiseExact_isDeflation_iff]; intro j
  have haj : E.IsDeflation ((a j).f j) := by
    rw [thetaAdjEval_homEquiv_symm_f_self]
    change E.deflations (eqToHom _ ≫ (pres j).p)
    rw [E.deflations.cancel_left_of_respectsIso]
    exact E.isDeflation_g (pres j).conflation
  have hdesc := isDeflation_biproduct_desc_of_mem E (fun s ↦ (a s).f j) j haj
  change E.deflations ((biproduct.desc a).f j)
  rw [← E.deflations.cancel_left_of_respectsIso (evalBiproductIso M j).inv,
    evalBiproductIso_inv_comp_desc_f]
  exact hdesc

/-- If `(A, E)` has enough relative projectives, then so does
`(NFoldFactorization e.functor ω n, componentwiseExact E e.functor ω n)`, with no exactness
assumption on `e`. -/
theorem enoughProjectives_componentwiseExact
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughProjectives) :
    (componentwiseExact E e.functor ω n).EnoughProjectives where
  presentation X := by
    obtain ⟨P, p, hP, hp⟩ := exists_deflation_from_biproduct_theta E e ω hω n hE X
    obtain ⟨K, i, zero, hS⟩ := (TauCeti.ConflationClass.isDeflation_iff _ _).1 hp
    exact ⟨⟨K, _, i, p, zero, hS, isProjective_biproduct (componentwiseExact E e.functor ω n)
      fun s ↦ isProjective_thetaFunctor E e ω hω n s (hP s)⟩⟩

/-- When `(A, E)` has enough relative projectives, an `n`-fold factorization `X` is relatively
projective for `componentwiseExact E e.functor ω n` if and only if it is a retract of a finite
biproduct `⨁ s : Fin n, θ^s(P s)` for `E`-projective objects `P s` in `A`. -/
theorem componentwiseExact_isProjective_iff
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughProjectives) (X : NFoldFactorization e.functor ω n) :
    (componentwiseExact E e.functor ω n).isProjective X ↔
      ∃ P : Fin n → A, (∀ s : Fin n, E.isProjective (P s)) ∧
        Nonempty (Retract X (⨁ fun s : Fin n ↦ (thetaFunctor e ω hω n s).obj (P s))) := by
  constructor
  · intro hX
    obtain ⟨P, p, hP, hp⟩ := exists_deflation_from_biproduct_theta E e ω hω n hE X
    exact ⟨P, hP, ⟨{ i := hX.factorThru hp (𝟙 X), r := p, retract := hX.factorThru_comp hp _ }⟩⟩
  · rintro ⟨P, hP, ⟨r⟩⟩
    exact (componentwiseExact E e.functor ω n).isProjective.prop_of_retract r
      (isProjective_biproduct (componentwiseExact E e.functor ω n)
        fun s ↦ isProjective_thetaFunctor E e ω hω n s (hP s))

/-- At `n = 2`, when `(A, E)` has enough relative projectives, a `2`-fold factorization `X` is
`componentwiseExact`-projective if and only if it is a retract of `θ^0(P₀) ⊞ θ^1(P₁)` for some
`E`-projective objects `P₀, P₁ : A`. -/
theorem componentwiseExact_isProjective_two_iff
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (hE : E.EnoughProjectives) (X : NFoldFactorization e.functor ω 2) :
    (componentwiseExact E e.functor ω 2).isProjective X ↔
      ∃ P₀ P₁ : A, E.isProjective P₀ ∧ E.isProjective P₁ ∧
        Nonempty (Retract X
          ((thetaFunctor e ω hω 2 0).obj P₀ ⊞ (thetaFunctor e ω hω 2 1).obj P₁)) := by
  rw [componentwiseExact_isProjective_iff E e ω hω 2 hE X]
  constructor
  · rintro ⟨P, hP, ⟨r⟩⟩
    exact ⟨P 0, P 1, hP 0, hP 1, ⟨retractOfIsoRight r
      (biproductFinTwoIso fun s : Fin 2 ↦ (thetaFunctor e ω hω 2 s).obj (P s))⟩⟩
  · rintro ⟨P₀, P₁, hP₀, hP₁, ⟨r⟩⟩
    let P : Fin 2 → A := fun s ↦ if s = 0 then P₀ else P₁
    refine ⟨P, fun s ↦ by fin_cases s <;> assumption, ⟨retractOfIsoRight r
      (biproductFinTwoIso fun s : Fin 2 ↦ (thetaFunctor e ω hω 2 s).obj (P s)).symm⟩⟩

end EnoughProjectives

/-! ### Enough injectives and characterizations of injective objects -/

section EnoughInjectives

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (E : TauCeti.ExactStructure A) (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor)

private lemma isInjective_thetaFunctor_twisted
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (I : Fin n → A) (hI : ∀ s : Fin n, E.isInjective (I s)) (s : Fin n) :
    (componentwiseExact E e.functor ω n).isInjective
      ((thetaFunctor e ω hω n s).obj (if s = 0 then I s else e.functor.obj (I s))) := by
  by_cases hs0 : s = 0
  · subst hs0; rw [ite_eq_left rfl]; exact isInjective_thetaFunctor_zero E e ω hω n (hI 0)
  · rw [ite_eq_right hs0]
    exact isInjective_thetaFunctor_functor_obj E e ω hω n s
      (Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)) (hI s)

private lemma exists_inflation_to_biproduct_theta
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughInjectives) (X : NFoldFactorization e.functor ω n) :
    ∃ (I : Fin n → A)
      (i : X ⟶ ⨁ fun s : Fin n ↦
        (thetaFunctor e ω hω n s).obj (if s = 0 then I s else e.functor.obj (I s))),
      (∀ s : Fin n, E.isInjective (I s)) ∧ (componentwiseExact E e.functor ω n).IsInflation i := by
  let _ : HasFiniteProducts A := hasFiniteProducts_of_has_binary_and_terminal
  let _ : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  let pres : ∀ j : Fin n, E.InjectivePresentation (X.obj j) :=
    fun j ↦ hE.injectivePresentation (X.obj j)
  let jLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩
  let prevIdx : ∀ s : Fin n, 0 < s.val → Fin n := fun s hs ↦ ⟨s.val - 1, by omega⟩
  let I : Fin n → A := fun s ↦
    if hs : 0 < s.val then (pres (prevIdx s hs)).I else (pres jLast).I
  let M : Fin n → NFoldFactorization e.functor ω n := fun s ↦
    (thetaFunctor e ω hω n s).obj (if s = 0 then I s else e.functor.obj (I s))
  let b : ∀ s : Fin n, X ⟶ M s := fun s ↦
    if hs : 0 < s.val then
      have hs0 : s ≠ 0 := fun h ↦ by subst h; exact Nat.lt_irrefl 0 hs
      ((evalPrevCompFunctorAdjTheta e ω hω n s hs).homEquiv X
        (e.functor.obj (pres (prevIdx s hs)).I) (e.functor.map (pres (prevIdx s hs)).i)) ≫
        eqToHom (by dsimp only [M, I]; rw [ite_eq_right hs0, dite_eq_left hs])
    else
      have hs0 : s = 0 := Fin.ext (by change s.val = 0; omega)
      eqToHom rfl ≫
        ((evalLastAdjThetaZero e ω hω n).homEquiv X (pres jLast).I (pres jLast).i) ≫
        eqToHom (by subst hs0; dsimp only [M, I]; rw [ite_eq_left rfl, dite_eq_right hs])
  have hI : ∀ s : Fin n, E.isInjective (I s) := fun s ↦ by
    dsimp only [I]; split_ifs with hs <;> exact (pres _).isInjective
  refine ⟨I, biproduct.lift b, hI, ?_⟩
  rw [componentwiseExact_isInflation_iff]; intro j
  have hex : ∃ k : Fin n, E.IsInflation ((b k).f j) := by
    by_cases hjn : j.val + 1 < n
    · let k : Fin n := ⟨j.val + 1, hjn⟩
      have hk : 0 < k.val := Nat.succ_pos j.val
      have hk0 : k ≠ 0 := fun h ↦ Nat.succ_ne_zero j.val (congrArg Fin.val h)
      have hprev : prevIdx k hk = j := Fin.ext (Nat.add_sub_cancel j.val 1)
      refine ⟨k, ?_⟩
      let p₀ := prevIdx k hk
      let ek : (thetaFunctor e ω hω n k).obj (e.functor.obj (pres p₀).I) ⟶ M k :=
        eqToHom (by dsimp only [M, I, p₀]; rw [ite_eq_right hk0, dite_eq_left hk])
      let eLt := eqToHom (thetaFunctor_obj_obj_of_lt e ω hω n k
        (e.functor.obj (pres p₀).I) (Nat.sub_lt hk Nat.one_pos)).symm
      have hbk : b k = ((evalPrevCompFunctorAdjTheta e ω hω n k hk).homEquiv X
          (e.functor.obj (pres p₀).I) (e.functor.map (pres p₀).i)) ≫ ek := dite_eq_left hk
      rw [hbk, ← hprev, comp_f]
      have hprev_eq := evalPrevCompFunctorAdjTheta_homEquiv_f_prev e ω hω n k hk X
        (e.functor.obj (pres p₀).I) (e.functor.map (pres p₀).i)
      have hnat := e.unitIso.hom.naturality (pres p₀).i
      dsimp only [Functor.id_map, Functor.comp_map] at hnat
      have hfac :
          (((evalPrevCompFunctorAdjTheta e ω hω n k hk).homEquiv X (e.functor.obj (pres p₀).I))
              (e.functor.map (pres p₀).i)).f p₀ ≫ ek.f p₀ =
            (pres p₀).i ≫ (e.unitIso.hom.app (pres p₀).I ≫ eLt ≫ ek.f p₀) := by
        refine (congrArg (· ≫ ek.f p₀) hprev_eq).trans ?_
        rw [← reassoc_of% hnat]; simp only [eLt, Category.assoc]
      rw [hfac]
      have hiso_f : IsIso (ek.f p₀) := (isIso_iff ek).1 inferInstance p₀
      have hiso_right : IsIso (e.unitIso.hom.app (pres p₀).I ≫ eLt ≫ ek.f p₀) := inferInstance
      change E.inflations _; rw [E.inflations.cancel_right_of_respectsIso]
      exact E.isInflation_f (pres p₀).conflation
    · have hj_last : j = jLast := Fin.ext (by have := j.isLt; dsimp [jLast]; omega)
      subst hj_last; refine ⟨0, ?_⟩
      have h0 : ¬ 0 < (0 : Fin n).val := by rw [Fin.val_zero]; exact Nat.not_lt_zero 0
      let e0 : (thetaFunctor e ω hω n 0).obj (pres jLast).I ⟶ M 0 :=
        eqToHom (by dsimp only [M, I]; rw [ite_eq_left rfl, dite_eq_right h0])
      have hb0 : b 0 = eqToHom rfl ≫
          ((evalLastAdjThetaZero e ω hω n).homEquiv X (pres jLast).I (pres jLast).i) ≫ e0 :=
        dite_eq_right h0
      rw [hb0, eqToHom_refl, Category.id_comp, comp_f, evalLastAdjThetaZero_homEquiv_f_last,
        Category.assoc]
      have hiso_f : IsIso (e0.f jLast) := (isIso_iff e0).1 inferInstance jLast
      change E.inflations _; rw [E.inflations.cancel_right_of_respectsIso]
      exact E.isInflation_f (pres jLast).conflation
  obtain ⟨k, hk⟩ := hex
  have hlift := isInflation_biproduct_lift_of_mem E (fun s ↦ (b s).f j) k hk
  change E.inflations ((biproduct.lift b).f j)
  rw [← E.inflations.cancel_right_of_respectsIso _ (evalBiproductIso M j).hom,
    lift_f_comp_evalBiproductIso_hom]
  exact hlift

/-- If `(A, E)` has enough relative injectives, then so does
`(NFoldFactorization e.functor ω n, componentwiseExact E e.functor ω n)`, with no exactness
assumption on `e`. -/
theorem enoughInjectives_componentwiseExact
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughInjectives) :
    (componentwiseExact E e.functor ω n).EnoughInjectives where
  presentation X := by
    obtain ⟨I, i, hI, hi⟩ := exists_inflation_to_biproduct_theta E e ω hω n hE X
    obtain ⟨K, p, zero, hS⟩ := (TauCeti.ConflationClass.isInflation_iff _ _).1 hi
    exact ⟨⟨_, K, i, p, zero, hS, isInjective_biproduct (componentwiseExact E e.functor ω n)
      (isInjective_thetaFunctor_twisted E e ω hω n I hI)⟩⟩

/-- Unconditional characterization of relative injectives when `(A, E)` has enough relative
injectives: `X` is `componentwiseExact`-injective if and only if it is a retract of a finite
biproduct `⨁ s : Fin n, θ^s(if s = 0 then I s else e.functor.obj (I s))` for `E`-injective
objects `I s` in `A`. -/
theorem componentwiseExact_isInjective_unconditional_iff
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughInjectives) (X : NFoldFactorization e.functor ω n) :
    (componentwiseExact E e.functor ω n).isInjective X ↔
      ∃ I : Fin n → A, (∀ s : Fin n, E.isInjective (I s)) ∧
        Nonempty (Retract X (⨁ fun s : Fin n ↦
          (thetaFunctor e ω hω n s).obj (if s = 0 then I s else e.functor.obj (I s)))) := by
  constructor
  · intro hX
    obtain ⟨I, i, hI, hi⟩ := exists_inflation_to_biproduct_theta E e ω hω n hE X
    exact ⟨I, hI, ⟨{ i := i, r := hX.factorThru hi (𝟙 X), retract := hX.comp_factorThru hi _ }⟩⟩
  · rintro ⟨I, hI, ⟨r⟩⟩
    exact (componentwiseExact E e.functor ω n).isInjective.prop_of_retract r
      (isInjective_biproduct (componentwiseExact E e.functor ω n)
        (isInjective_thetaFunctor_twisted E e ω hω n I hI))

/-- When `(A, E)` has enough relative injectives and both `e.functor` and `e.inverse` are
conflation-exact on `E`, an `n`-fold factorization `X` is `componentwiseExact`-injective if and
only if it is a retract of `⨁ s : Fin n, θ^s(I s)` for `E`-injective objects `I s` in `A`. -/
theorem componentwiseExact_isInjective_iff
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.EnoughInjectives)
    (hT : E.IsConflationExact E e.functor) (hTinv : E.IsConflationExact E e.inverse)
    (X : NFoldFactorization e.functor ω n) :
    (componentwiseExact E e.functor ω n).isInjective X ↔
      ∃ I : Fin n → A, (∀ s : Fin n, E.isInjective (I s)) ∧
        Nonempty (Retract X (⨁ fun s : Fin n ↦ (thetaFunctor e ω hω n s).obj (I s))) := by
  constructor
  · intro hX
    obtain ⟨I, hI, ⟨r⟩⟩ :=
      (componentwiseExact_isInjective_unconditional_iff E e ω hω n hE X).1 hX
    refine ⟨fun s ↦ if s = 0 then I s else e.functor.obj (I s), fun s ↦ ?_, ⟨r⟩⟩
    dsimp only
    by_cases hs : s = 0
    · rw [ite_eq_left hs]; exact hI s
    · rw [ite_eq_right hs]; exact (E.isInjective_map_equivalence_iff E e hT hTinv (I s)).2 (hI s)
  · rintro ⟨I, hI, ⟨r⟩⟩
    exact (componentwiseExact E e.functor ω n).isInjective.prop_of_retract r
      (isInjective_biproduct (componentwiseExact E e.functor ω n)
        fun s ↦ isInjective_thetaFunctor E e ω hω n hT s (hI s))

/-- At `n = 2`, when `(A, E)` has enough relative injectives and both `e.functor` and `e.inverse`
are conflation-exact on `E`, a `2`-fold factorization `X` is `componentwiseExact`-injective if
and only if it is a retract of `θ^0(I₀) ⊞ θ^1(I₁)` for some `E`-injective objects `I₀, I₁ : A`. -/
theorem componentwiseExact_isInjective_two_iff
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hE : E.EnoughInjectives)
    (hT : E.IsConflationExact E e.functor) (hTinv : E.IsConflationExact E e.inverse)
    (X : NFoldFactorization e.functor ω 2) :
    (componentwiseExact E e.functor ω 2).isInjective X ↔
      ∃ I₀ I₁ : A, E.isInjective I₀ ∧ E.isInjective I₁ ∧
        Nonempty (Retract X
          ((thetaFunctor e ω hω 2 0).obj I₀ ⊞ (thetaFunctor e ω hω 2 1).obj I₁)) := by
  rw [componentwiseExact_isInjective_iff E e ω hω 2 hE hT hTinv X]
  constructor
  · rintro ⟨I, hI, ⟨r⟩⟩
    exact ⟨I 0, I 1, hI 0, hI 1, ⟨retractOfIsoRight r
      (biproductFinTwoIso fun s : Fin 2 ↦ (thetaFunctor e ω hω 2 s).obj (I s))⟩⟩
  · rintro ⟨I₀, I₁, hI₀, hI₁, ⟨r⟩⟩
    let I : Fin 2 → A := fun s ↦ if s = 0 then I₀ else I₁
    refine ⟨I, fun s ↦ by fin_cases s <;> assumption, ⟨retractOfIsoRight r
      (biproductFinTwoIso fun s : Fin 2 ↦ (thetaFunctor e ω hω 2 s).obj (I s)).symm⟩⟩

end EnoughInjectives

/-! ### Frobenius exactness and triangulated stable category -/

section FrobeniusExact

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
  (E : TauCeti.ExactStructure A) (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor)

/-- If `(A, E)` is Frobenius and both `e.functor` and `e.inverse` preserve `E`-projective objects,
then `(NFoldFactorization e.functor ω n, componentwiseExact E e.functor ω n)` is Frobenius. -/
theorem componentwiseExact_isFrobenius_of_map_isProjective
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.IsFrobenius)
    (hTP : ∀ P : A, E.isProjective P → E.isProjective (e.functor.obj P))
    (hTinvP : ∀ P : A, E.isProjective P → E.isProjective (e.inverse.obj P)) :
    (componentwiseExact E e.functor ω n).IsFrobenius where
  enoughProjectives := enoughProjectives_componentwiseExact E e ω hω n hE.enoughProjectives
  enoughInjectives := enoughInjectives_componentwiseExact E e ω hω n hE.enoughInjectives
  projective_iff_injective X := by
    constructor
    · intro hX
      obtain ⟨P, hP, ⟨r⟩⟩ :=
        (componentwiseExact_isProjective_iff E e ω hω n hE.enoughProjectives X).1 hX
      refine (componentwiseExact E e.functor ω n).isInjective.prop_of_retract r
        (isInjective_biproduct (componentwiseExact E e.functor ω n) fun s ↦ ?_)
      by_cases hs : 0 < s.val
      · have hI_inv := (hE.projective_iff_injective _).1 (hTinvP (P s) (hP s))
        exact (componentwiseExact E e.functor ω n).isInjective.prop_of_iso
          ((thetaFunctor e ω hω n s).mapIso (e.counitIso.app (P s)))
          (isInjective_thetaFunctor_functor_obj E e ω hω n s hs hI_inv)
      · have hs0 : s = 0 := Fin.ext (by change s.val = 0; omega)
        subst hs0
        exact isInjective_thetaFunctor_zero E e ω hω n ((hE.projective_iff_injective _).1 (hP 0))
    · intro hX
      obtain ⟨I, hI, ⟨r⟩⟩ :=
        (componentwiseExact_isInjective_unconditional_iff E e ω hω n hE.enoughInjectives X).1 hX
      refine (componentwiseExact E e.functor ω n).isProjective.prop_of_retract r
        (isProjective_biproduct (componentwiseExact E e.functor ω n) fun s ↦ ?_)
      apply isProjective_thetaFunctor E e ω hω n s
      have hPs := (hE.projective_iff_injective _).2 (hI s)
      split_ifs with hs0
      · exact hPs
      · exact hTP (I s) hPs

/-- If `(A, E)` is Frobenius and both `e.functor` and `e.inverse` are conflation-exact on `E`,
then `(NFoldFactorization e.functor ω n, componentwiseExact E e.functor ω n)` is Frobenius. -/
theorem componentwiseExact_isFrobenius
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.IsFrobenius)
    (hT : E.IsConflationExact E e.functor) (hTinv : E.IsConflationExact E e.inverse) :
    (componentwiseExact E e.functor ω n).IsFrobenius := by
  let _ : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  exact componentwiseExact_isFrobenius_of_map_isProjective E e ω hω n hE
    (fun P hP ↦ (E.isProjective_map_equivalence_iff E e hT hTinv P).2 hP)
    (fun P hP ↦ (E.isProjective_map_equivalence_iff E e.symm hTinv hT P).2 hP)

/-- Sharp necessary-and-sufficient characterization for `2 ≤ n`: when `(A, E)` is Frobenius,
`(NFoldFactorization e.functor ω n, componentwiseExact E e.functor ω n)` is Frobenius if and only
if both `e.functor` and `e.inverse` preserve `E`-projective objects. -/
theorem componentwiseExact_isFrobenius_iff
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.IsFrobenius) (hn : 2 ≤ n) :
    (componentwiseExact E e.functor ω n).IsFrobenius ↔
      (∀ P : A, E.isProjective P → E.isProjective (e.functor.obj P)) ∧
        (∀ P : A, E.isProjective P → E.isProjective (e.inverse.obj P)) := by
  constructor
  · intro hFrob
    let s₁ : Fin n := ⟨1, by omega⟩
    have hs₁ : 0 < s₁.val := Nat.zero_lt_one
    constructor
    · intro P hP
      have hInj := isInjective_thetaFunctor_functor_obj E e ω hω n s₁ hs₁
        ((hE.projective_iff_injective P).1 hP)
      have hProjLast := isProjective_eval_last_of_isProjective E e ω hω n
        ((hFrob.projective_iff_injective _).2 hInj)
      have hge : ¬ (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ :
          Fin n).val < s₁.val := by dsimp [s₁]; omega
      exact E.isProjective.prop_of_iso
        (eqToIso (thetaFunctor_obj_obj_of_ge e ω hω n s₁ (e.functor.obj P) hge)) hProjLast
    · intro P hP
      have hProj := isProjective_thetaFunctor E e ω hω n s₁ hP
      have hInjZero := isInjective_eval_zero_of_isInjective E e ω hω n
        ((hFrob.projective_iff_injective _).1 hProj)
      have hlt : (0 : Fin n).val < s₁.val := by rw [Fin.val_zero]; exact hs₁
      exact (hE.projective_iff_injective _).2
        (E.isInjective.prop_of_iso (eqToIso (thetaFunctor_obj_obj_of_lt e ω hω n s₁ P hlt))
          hInjZero)
  · rintro ⟨hTP, hTinvP⟩
    exact componentwiseExact_isFrobenius_of_map_isProjective E e ω hω n hE hTP hTinvP

/-- At `n = 1`, `(NFoldFactorization e.functor ω 1, componentwiseExact E e.functor ω 1)` is
Frobenius unconditionally whenever `(A, E)` is Frobenius. -/
theorem componentwiseExact_one_isFrobenius
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z)) (hE : E.IsFrobenius) :
    (componentwiseExact E e.functor ω 1).IsFrobenius where
  enoughProjectives := enoughProjectives_componentwiseExact E e ω hω 1 hE.enoughProjectives
  enoughInjectives := enoughInjectives_componentwiseExact E e ω hω 1 hE.enoughInjectives
  projective_iff_injective X := by
    constructor
    · intro hX
      obtain ⟨P, hP, ⟨r⟩⟩ :=
        (componentwiseExact_isProjective_iff E e ω hω 1 hE.enoughProjectives X).1 hX
      refine (componentwiseExact E e.functor ω 1).isInjective.prop_of_retract r
        (isInjective_biproduct (componentwiseExact E e.functor ω 1) fun s ↦ ?_)
      fin_cases s
      exact isInjective_thetaFunctor_zero E e ω hω 1 ((hE.projective_iff_injective _).1 (hP 0))
    · intro hX
      obtain ⟨I, hI, ⟨r⟩⟩ :=
        (componentwiseExact_isInjective_unconditional_iff E e ω hω 1 hE.enoughInjectives X).1 hX
      refine (componentwiseExact E e.functor ω 1).isProjective.prop_of_retract r
        (isProjective_biproduct (componentwiseExact E e.functor ω 1) fun s ↦ ?_)
      have hs0 : s = 0 := Subsingleton.elim s 0
      subst hs0; rw [ite_eq_left rfl]
      exact isProjective_thetaFunctor_zero E e ω hω 1 ((hE.projective_iff_injective _).2 (hI 0))

/-- The `ℤ`-shift structure on `(componentwiseExact E e.functor ω n).ProjectiveStableCategory`
induced by a Frobenius structure `hFrob` on `componentwiseExact E e.functor ω n`. -/
@[instance_reducible]
noncomputable def componentwiseExactStableHasShift (n : ℕ) [NeZero n]
    (hFrob : (componentwiseExact E e.functor ω n).IsFrobenius) :
    HasShift (componentwiseExact E e.functor ω n).ProjectiveStableCategory ℤ :=
  hFrob.stableHasShift

/-- Additivity of the shift endofunctors on
`(componentwiseExact E e.functor ω n).ProjectiveStableCategory` for a Frobenius structure
`hFrob`. -/
theorem componentwiseExactStableShiftAdditive (n : ℕ) [NeZero n]
    (hFrob : (componentwiseExact E e.functor ω n).IsFrobenius) :
    ∀ k : ℤ, Functor.Additive (@_root_.CategoryTheory.shiftFunctor
      (componentwiseExact E e.functor ω n).ProjectiveStableCategory ℤ _ _
      (componentwiseExactStableHasShift E e ω n hFrob) k) :=
  hFrob.stableShiftFunctor_additive

/-- Happel's pretriangulated structure on
`(componentwiseExact E e.functor ω n).ProjectiveStableCategory` for a Frobenius structure
`hFrob`. -/
@[instance_reducible]
noncomputable def componentwiseExactStablePretriangulated (n : ℕ) [NeZero n]
    (hFrob : (componentwiseExact E e.functor ω n).IsFrobenius) :
    @Pretriangulated (componentwiseExact E e.functor ω n).ProjectiveStableCategory _ _
      (componentwiseExactStableHasShift E e ω n hFrob) _
      (componentwiseExactStableShiftAdditive E e ω n hFrob) :=
  hFrob.stablePretriangulated

/-- Happel's theorem for `(componentwiseExact E e.functor ω n)`: when `componentwiseExact` is
Frobenius, its projective-injective stable category is a triangulated category. -/
theorem componentwiseExact_stableIsTriangulated (n : ℕ) [NeZero n]
    (hFrob : (componentwiseExact E e.functor ω n).IsFrobenius) :
    @IsTriangulated (componentwiseExact E e.functor ω n).ProjectiveStableCategory _ _ _
      (componentwiseExactStableHasShift E e ω n hFrob)
      (componentwiseExactStableShiftAdditive E e ω n hFrob)
      (componentwiseExactStablePretriangulated E e ω n hFrob) :=
  hFrob.stableIsTriangulated

/-- When `(A, E)` is Frobenius and both `e.functor` and `e.inverse` are conflation-exact, the
projective-injective stable category of `componentwiseExact E e.functor ω n` is triangulated. -/
theorem componentwiseExact_stableIsTriangulated_of_exact
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : E.IsFrobenius)
    (hT : E.IsConflationExact E e.functor) (hTinv : E.IsConflationExact E e.inverse) :
    @IsTriangulated (componentwiseExact E e.functor ω n).ProjectiveStableCategory _ _ _
      (componentwiseExactStableHasShift E e ω n
        (componentwiseExact_isFrobenius E e ω hω n hE hT hTinv))
      (componentwiseExactStableShiftAdditive E e ω n
        (componentwiseExact_isFrobenius E e ω hω n hE hT hTinv))
      (componentwiseExactStablePretriangulated E e ω n
        (componentwiseExact_isFrobenius E e ω hω n hE hT hTinv)) :=
  componentwiseExact_stableIsTriangulated E e ω n
    (componentwiseExact_isFrobenius E e ω hω n hE hT hTinv)

end FrobeniusExact

/-! ### Unconditional Frobenius and triangulated theorems in the abelian case -/

section AbelianFrobenius

variable {A : Type u} [Category.{v} A] [Abelian A]
  (e : A ≌ A) [e.functor.Additive] (ω : 𝟭 A ⟶ e.functor)

/-- When `A` is abelian and `(A, ExactStructure.abelian A)` is Frobenius, the componentwise exact
structure on `NFoldFactorization e.functor ω n` is unconditionally Frobenius, with no additional
exactness hypothesis on `e`. -/
theorem abelian_componentwiseExact_isFrobenius
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : (TauCeti.ExactStructure.abelian A).IsFrobenius) :
    (componentwiseExact (TauCeti.ExactStructure.abelian A) e.functor ω n).IsFrobenius :=
  componentwiseExact_isFrobenius (TauCeti.ExactStructure.abelian A) e ω hω n hE
    (TauCeti.ExactStructure.isConflationExact_abelian e.functor)
    (TauCeti.ExactStructure.isConflationExact_abelian e.inverse)

/-- When `A` is abelian and `(A, ExactStructure.abelian A)` is Frobenius, the stable category of
`componentwiseExact (ExactStructure.abelian A) e.functor ω n` is unconditionally triangulated. -/
theorem abelian_componentwiseExact_stableIsTriangulated
    (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hE : (TauCeti.ExactStructure.abelian A).IsFrobenius) :
    @IsTriangulated
      (componentwiseExact (TauCeti.ExactStructure.abelian A) e.functor ω n).ProjectiveStableCategory
      _ _ _
      (componentwiseExactStableHasShift (TauCeti.ExactStructure.abelian A) e ω n
        (abelian_componentwiseExact_isFrobenius e ω hω n hE))
      (componentwiseExactStableShiftAdditive (TauCeti.ExactStructure.abelian A) e ω n
        (abelian_componentwiseExact_isFrobenius e ω hω n hE))
      (componentwiseExactStablePretriangulated (TauCeti.ExactStructure.abelian A) e ω n
        (abelian_componentwiseExact_isFrobenius e ω hω n hE)) :=
  componentwiseExact_stableIsTriangulated (TauCeti.ExactStructure.abelian A) e ω n
    (abelian_componentwiseExact_isFrobenius e ω hω n hE)

end AbelianFrobenius

/-! ### Signed suspension right adjunction for even `n` -/

section SignedSuspensionAdjunction

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- For even `n`, the composite `suspensionFunctor T ω n hω hn ⋙ eval T ω n ⟨n - 1, _⟩` is
naturally isomorphic to `eval T ω n 0 ⋙ T`. -/
def suspensionCompEvalLastIso (T : A ⥤ A) [T.Additive] (ω : 𝟭 A ⟶ T) (n : ℕ) [NeZero n]
    (hω : ∀ Z : A, ω.app (T.obj Z) = T.map (ω.app Z)) (hn : Even n) :
    suspensionFunctor T ω n hω hn ⋙
        eval T ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≅
      eval T ω n 0 ⋙ T :=
  NatIso.ofComponents (fun X ↦ eqToIso (nextObj_last_fin T X.obj)) fun {X Y} φ ↦ by
    change nextMap T φ.f ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ ≫
        eqToHom (nextObj_last_fin T Y.obj) =
      eqToHom (nextObj_last_fin T X.obj) ≫ T.map (φ.f 0)
    rw [nextMap_last_fin T φ.f]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- For even `n`, replacing the unsigned shift `S` by the signed suspension functor `Σ` preserves
the right adjunction `(Σ ⋙ pr^{n-1}) ⊣ θ^1`. -/
def suspensionCompEvalLastAdjThetaOne (e : A ≌ A) [e.functor.Additive]
    (ω : 𝟭 A ⟶ e.functor) (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hn : Even n) :
    (suspensionFunctor e.functor ω n hω hn ⋙
        eval e.functor ω n ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩) ⊣
      thetaFunctor e ω hω n ⟨1, by obtain ⟨k, rfl⟩ := hn; have := NeZero.ne (k + k); omega⟩ :=
  (evalPrevCompFunctorAdjTheta e ω hω n
    ⟨1, by obtain ⟨k, rfl⟩ := hn; have := NeZero.ne (k + k); omega⟩
    Nat.zero_lt_one).ofNatIsoLeft (suspensionCompEvalLastIso e.functor ω n hω hn).symm

/-- For even `n`, when `e.functor` is conflation-exact on `E`, the signed-suspension right
adjunction `suspensionCompEvalLastAdjThetaOne` directly implies that `θ^1` sends `E`-injective
objects of `A` to `componentwiseExact`-injective objects. -/
theorem isInjective_thetaFunctor_one_via_suspension [HasZeroObject A] [HasBinaryBiproducts A]
    (E : TauCeti.ExactStructure A) (e : A ≌ A) [e.functor.Additive]
    (ω : 𝟭 A ⟶ e.functor) (hω : ∀ Z : A, ω.app (e.functor.obj Z) = e.functor.map (ω.app Z))
    (n : ℕ) [NeZero n] (hn : Even n) (hT : E.IsConflationExact E e.functor)
    {J : A} (hJ : E.isInjective J) :
    (componentwiseExact E e.functor ω n).isInjective
      ((thetaFunctor e ω hω n
        ⟨1, by obtain ⟨k, rfl⟩ := hn; have := NeZero.ne (k + k); omega⟩).obj J) :=
  isInjective_map_right_adjoint E (componentwiseExact E e.functor ω n)
    (suspensionCompEvalLastAdjThetaOne e ω hω n hn)
    (((isConflationExact_eval E e.functor ω n 0).comp hT).of_iso
      (suspensionCompEvalLastIso e.functor ω n hω hn).symm) hJ

end SignedSuspensionAdjunction

/-! ### Counterexamples and intended-domain non-vacuity witnesses -/

section CounterexamplesAndWitnesses

private local instance instAdditiveReflFunctor {C : Type*} [Category* C] [Preadditive C] :
    (CategoryTheory.Equivalence.refl (C := C)).functor.Additive := inferInstanceAs (𝟭 C).Additive

private lemma isIso_d_of_retract {A : Type u} [Category.{v} A] {T : A ⥤ A} {ω : 𝟭 A ⟶ T}
    {n : ℕ} [NeZero n] {X W : NFoldFactorization T ω n} (r : Retract X W) (j : Fin n)
    [IsIso (W.d j)] : IsIso (X.d j) := by
  refine ⟨⟨nextMap T r.i.f j ≫ inv (W.d j) ≫ r.r.f j, ?_, ?_⟩⟩
  · rw [← Category.assoc, r.i.comm j, Category.assoc, IsIso.hom_inv_id_assoc,
      ← comp_f, r.retract, id_f]
  · have hcomm : inv (W.d j) ≫ r.r.f j ≫ X.d j = nextMap T r.r.f j := by
      rw [← r.r.comm j, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hcomm, ← nextMap_comp,
      show (fun i ↦ r.i.f i ≫ r.r.f i) = (r.i ≫ r.r).f from rfl, r.retract,
      show (𝟙 X : X ⟶ X).f = fun i ↦ 𝟙 (X.obj i) from rfl, nextMap_id]

private lemma isIso_d_biprod {A : Type u} [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A]
    {T : A ⥤ A} [T.Additive] {ω : 𝟭 A ⟶ T} {n : ℕ} [NeZero n]
    (U V : NFoldFactorization T ω n) (j : Fin n) [IsIso (U.d j)] [IsIso (V.d j)] :
    IsIso ((U ⊞ V).d j) := by
  have hiso_map : IsIso (biprod.map (U.d j) (V.d j)) :=
    ⟨⟨biprod.map (inv (U.d j)) (inv (V.d j)),
      by apply biprod.hom_ext' <;> simp, by apply biprod.hom_ext' <;> simp⟩⟩
  have hiso_comp : IsIso (biprod.map (U.d j) (V.d j) ≫ (nextObjBiprodIso T U.obj V.obj j).hom) :=
    IsIso.comp_isIso
  have hiso_biprodObj : IsIso ((biprodObj U V).d j) := by rw [biprodObj_d]; exact hiso_comp
  let iso : (U ⊞ V) ≅ biprodObj U V := (biprod.uniqueUpToIso U V (biprodBiconeIsBilimit U V)).symm
  exact isIso_d_of_retract { i := iso.hom, r := iso.inv, retract := iso.hom_inv_id } j

private lemma ratModule_abelian_isProjective (M : ModuleCat.{0} ℚ) :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ)).isProjective M :=
  (TauCeti.ExactStructure.abelian_isProjective_iff M).2 inferInstance

private lemma ratModule_abelian_isInjective (M : ModuleCat.{0} ℚ) :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ)).isInjective M := by
  rw [TauCeti.ExactStructure.isInjective_iff]; intro X Y i hi f
  have hinj :=
    (ModuleCat.mono_iff_injective i).1 ((TauCeti.ExactStructure.abelian_isInflation_iff i).1 hi)
  obtain ⟨g, hg⟩ := i.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨ModuleCat.ofHom (f.hom.comp g), ?_⟩
  ext x; exact DFunLike.congr_arg f.hom (LinearMap.congr_fun hg x)

private lemma ratModule_abelian_isFrobenius :
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ)).IsFrobenius where
  enoughProjectives := ⟨fun M ↦ ⟨⟨0, M, 0, 𝟙 M, by simp,
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ)).conflation_zero_id M,
    ratModule_abelian_isProjective M⟩⟩⟩
  enoughInjectives := ⟨fun M ↦ ⟨⟨M, 0, 𝟙 M, 0, by simp,
    (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ)).conflation_id_zero M,
    ratModule_abelian_isInjective M⟩⟩⟩
  projective_iff_injective M :=
    ⟨fun _ ↦ ratModule_abelian_isInjective M, fun _ ↦ ratModule_abelian_isProjective M⟩

private abbrev ratReflEquiv : ModuleCat.{0} ℚ ≌ ModuleCat.{0} ℚ :=
  CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ)

private noncomputable def ratThetaTwoObj : NFoldFactorization (𝟭 (ModuleCat.{0} ℚ)) 0 3 :=
  (thetaFunctor ratReflEquiv 0 (fun _ ↦ rfl) 3 ⟨2, by decide⟩).obj (ModuleCat.of ℚ ℚ)

private lemma ratThetaTwoObj_isProjective :
    (componentwiseExact (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ))
      (𝟭 (ModuleCat.{0} ℚ)) 0 3).isProjective ratThetaTwoObj :=
  isProjective_thetaFunctor (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ))
    ratReflEquiv 0 (fun _ ↦ rfl) 3 ⟨2, by decide⟩
    (ratModule_abelian_isProjective (ModuleCat.of ℚ ℚ))

private lemma ratThetaTwoObj_isInjective :
    (componentwiseExact (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ))
      (𝟭 (ModuleCat.{0} ℚ)) 0 3).isInjective ratThetaTwoObj :=
  isInjective_thetaFunctor (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℚ))
    ratReflEquiv 0 (fun _ ↦ rfl) 3 TauCeti.ExactStructure.IsConflationExact.id ⟨2, by decide⟩
    (ratModule_abelian_isInjective (ModuleCat.of ℚ ℚ))

private lemma not_isIso_ratThetaTwoObj_d_one :
    ¬ IsIso (ratThetaTwoObj.d ⟨1, Nat.one_lt_succ_succ 1⟩) := by
  let j₁ : Fin 3 := ⟨1, Nat.one_lt_succ_succ 1⟩
  let s₂ : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  intro hiso
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let W : NFoldFactorization (𝟭 (ModuleCat.{0} ℚ)) 0 3 :=
    { obj := fun _ ↦ Q, d := fun _ ↦ 0
      comp_d_eq_omega := fun j ↦ by
        rw [nFoldComp_eq_compEvalD, compEvalD_succ_left, evalD_of_lt _ _ _ j.isLt]; simp }
  let ψ : W ⟶ ratThetaTwoObj :=
    (evalPrevCompFunctorAdjTheta ratReflEquiv 0 (fun _ ↦ rfl) 3
      s₂ (Nat.succ_pos 1)).homEquiv W Q (𝟙 Q)
  have hiso_ψ : IsIso (ψ.f j₁) := by
    have hprev := evalPrevCompFunctorAdjTheta_homEquiv_f_prev
      ratReflEquiv 0 (fun _ ↦ rfl) 3 s₂ (Nat.succ_pos 1) W Q (𝟙 Q)
    change IsIso (((evalPrevCompFunctorAdjTheta ratReflEquiv 0 (fun _ ↦ rfl) 3
      s₂ (Nat.succ_pos 1)).homEquiv W Q (𝟙 Q)).f ⟨s₂.val - 1, _⟩)
    rw [hprev]; infer_instance
  have hzero : ψ.f j₁ ≫ ratThetaTwoObj.d j₁ = 0 := by
    rw [← ψ.comm j₁]; change (0 : Q ⟶ _) ≫ _ = 0; exact zero_comp
  have hψ_zero : ψ.f j₁ = 0 := (cancel_mono (ratThetaTwoObj.d j₁)).1 (hzero.trans zero_comp.symm)
  have hid_zero : (𝟙 Q : Q ⟶ Q) = 0 :=
    (IsIso.hom_inv_id (ψ.f j₁)).symm.trans
      ((congrArg (· ≫ inv (ψ.f j₁)) hψ_zero).trans zero_comp)
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid_zero) 1)

private lemma ratThetaTwoObj_not_retract_thetaZero_biprod_thetaOne :
    ¬ ∃ C₀ C₁ : ModuleCat.{0} ℚ, Nonempty (Retract ratThetaTwoObj
      (((thetaFunctor ratReflEquiv 0 (fun _ ↦ rfl) 3 0).obj C₀) ⊞
        ((thetaFunctor ratReflEquiv 0 (fun _ ↦ rfl) 3 1).obj C₁))) := by
  let j₁ : Fin 3 := ⟨1, Nat.one_lt_succ_succ 1⟩
  rintro ⟨C₀, C₁, ⟨r⟩⟩
  let U := (thetaFunctor ratReflEquiv 0 (fun _ ↦ rfl) 3 0).obj C₀
  let V := (thetaFunctor ratReflEquiv 0 (fun _ ↦ rfl) 3 1).obj C₁
  have hiso0 : IsIso (U.d j₁) := thetaFunctor_d_isIso ratReflEquiv 0
    (fun _ ↦ rfl) 3 0 C₀ (Nat.zero_le 1) (Nat.lt_succ_self 2)
  have hiso1 : IsIso (V.d j₁) := thetaFunctor_d_isIso ratReflEquiv 0
    (fun _ ↦ rfl) 3 1 C₁ (le_refl 1) (Nat.lt_succ_self 2)
  have hiso_biprod : IsIso ((U ⊞ V).d j₁) := isIso_d_biprod U V j₁
  exact not_isIso_ratThetaTwoObj_d_one (isIso_d_of_retract r j₁)

/-- For `n = 3`, there exist a Frobenius abelian category `(A, ExactStructure.abelian A)` and an
object `M : A` such that `θ^2(M)` is both projective and injective in
`componentwiseExact (ExactStructure.abelian A) (𝟭 A) 0 3`, yet is not a retract of
`θ^0(C₀) ⊞ θ^1(C₁)` for any `C₀, C₁ : A`. -/
theorem exists_abelian_isFrobenius_not_retract_biprod :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Abelian A)
      (_ : (TauCeti.ExactStructure.abelian A).IsFrobenius) (M : A),
      let eId : A ≌ A := CategoryTheory.Equivalence.mk (𝟭 A) (𝟭 A) (Iso.refl (𝟭 A)) (Iso.refl (𝟭 A))
      let X : NFoldFactorization (𝟭 A) 0 3 :=
        (thetaFunctor eId 0 (fun _ ↦ rfl) 3 ⟨2, by decide⟩).obj M
      (componentwiseExact (TauCeti.ExactStructure.abelian A) (𝟭 A) 0 3).isProjective X ∧
        (componentwiseExact (TauCeti.ExactStructure.abelian A) (𝟭 A) 0 3).isInjective X ∧
        ¬ ∃ C₀ C₁ : A, Nonempty (Retract X
          (((thetaFunctor eId 0 (fun _ ↦ rfl) 3 0).obj C₀) ⊞
            ((thetaFunctor eId 0 (fun _ ↦ rfl) 3 1).obj C₁))) :=
  ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, ratModule_abelian_isFrobenius,
    ModuleCat.of ℚ ℚ, ratThetaTwoObj_isProjective, ratThetaTwoObj_isInjective,
    ratThetaTwoObj_not_retract_thetaZero_biprod_thetaOne⟩

private abbrev RatCochain : Type 1 :=
  HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up' (1 : ℤ))

private noncomputable abbrev ratCochainSplitExact : TauCeti.ExactStructure RatCochain :=
  (TauCeti.ExactStructure.split (ModuleCat.{0} ℚ)).homologicalComplex (ComplexShape.up' (1 : ℤ))

private noncomputable abbrev ratCochainProdExact :
    TauCeti.ExactStructure (RatCochain × RatCochain) :=
  ratCochainSplitExact.prod (TauCeti.ExactStructure.split RatCochain)

private local instance instAdditiveProdBraidingFunctor :
    (CategoryTheory.Prod.braiding RatCochain RatCochain).functor.Additive where
  map_add := rfl

private noncomputable def singleZeroModule (R : Type) [CommRing R] :
    HomologicalComplex (ModuleCat.{0} R) (ComplexShape.up' (1 : ℤ)) :=
  (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up' (1 : ℤ)) (0 : ℤ)).obj
    (ModuleCat.of R R)

private lemma not_isProjective_singleZeroModule {R : Type} [CommRing R] [Nontrivial R] :
    ¬ ((TauCeti.ExactStructure.split (ModuleCat.{0} R)).homologicalComplex
        (ComplexShape.up' (1 : ℤ))).isProjective (singleZeroModule R) := by
  rw [TauCeti.ExactStructure.homologicalComplex_split_isProjective_iff (fun i : ℤ ↦ ⟨i + 1, rfl⟩)]
  rintro ⟨h⟩
  have hcomm := h.comm (0 : ℤ)
  have hdNext : dNext (0 : ℤ) h.hom = 0 := by
    rw [dNext_eq h.hom (show (ComplexShape.up' (1 : ℤ)).Rel 0 1 from rfl)]
    have hz : IsZero ((singleZeroModule R).X 1) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide : (1 : ℤ) ≠ 0)
    rw [hz.eq_of_src (h.hom 1 0) 0, comp_zero]
  have hprevD : prevD (0 : ℤ) h.hom = 0 := by
    rw [prevD_eq h.hom (show (ComplexShape.up' (1 : ℤ)).Rel (-1) 0 by decide)]
    have hz : IsZero ((singleZeroModule R).X (-1)) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide : (-1 : ℤ) ≠ 0)
    rw [hz.eq_of_tgt (h.hom 0 (-1)) 0, zero_comp]
  rw [hdNext, hprevD, add_zero, zero_add, HomologicalComplex.id_f, HomologicalComplex.zero_f]
    at hcomm
  let iso0 : (singleZeroModule R).X 0 ≅ ModuleCat.of R R :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up' (1 : ℤ)) 0 (ModuleCat.of R R)
  have hidR : 𝟙 (ModuleCat.of R R) = 0 := by
    rw [← iso0.inv_hom_id, ← Category.id_comp iso0.hom, hcomm, zero_comp, comp_zero]
  exact one_ne_zero (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hidR) 1)

private noncomputable abbrev singleZeroRat : RatCochain := singleZeroModule ℚ

private lemma ratCochainProdExact_isFrobenius : ratCochainProdExact.IsFrobenius :=
  (TauCeti.ExactStructure.homologicalComplex_split_up'_isFrobenius
    (C := ModuleCat.{0} ℚ) (1 : ℤ)).prod TauCeti.ExactStructure.split_isFrobenius

private lemma not_isProjective_singleZeroRat :
    ¬ ratCochainSplitExact.isProjective singleZeroRat :=
  not_isProjective_singleZeroModule (R := ℚ)

private noncomputable def swapPairObj : RatCochain × RatCochain := ((0 : RatCochain), singleZeroRat)

private lemma swapPairObj_isProjective : ratCochainProdExact.isProjective swapPairObj := by
  rw [TauCeti.ExactStructure.prod_isProjective_iff]
  exact ⟨ratCochainSplitExact.isProjective.prop_of_isZero (isZero_zero RatCochain),
    TauCeti.ExactStructure.split_isProjective singleZeroRat⟩

private lemma swapPairObj_isInjective : ratCochainProdExact.isInjective swapPairObj :=
  (ratCochainProdExact_isFrobenius.projective_iff_injective swapPairObj).1 swapPairObj_isProjective

private lemma not_isInjective_thetaOne_swapPairObj :
    ¬ (componentwiseExact ratCochainProdExact
        (CategoryTheory.Prod.braiding RatCochain RatCochain).functor 0 2).isInjective
      ((thetaFunctor (CategoryTheory.Prod.braiding RatCochain RatCochain) 0
        (fun _ ↦ rfl) 2 1).obj swapPairObj) := by
  intro hInj
  have hInj0 := isInjective_eval_zero_of_isInjective ratCochainProdExact
    (CategoryTheory.Prod.braiding RatCochain RatCochain) 0 (fun _ ↦ rfl) 2 hInj
  have hInjSwap : ratCochainProdExact.isInjective (singleZeroRat, (0 : RatCochain)) :=
    ratCochainProdExact.isInjective.prop_of_iso
      (eqToIso (thetaFunctor_obj_obj_of_lt (CategoryTheory.Prod.braiding RatCochain RatCochain)
        0 (fun _ ↦ rfl) 2 1 swapPairObj (by decide : (0 : Fin 2).val < (1 : Fin 2).val))) hInj0
  have hProjSwap := (ratCochainProdExact_isFrobenius.projective_iff_injective _).2 hInjSwap
  exact not_isProjective_singleZeroRat
    ((TauCeti.ExactStructure.prod_isProjective_iff _ _ _).1 hProjSwap).1

private lemma not_isFrobenius_componentwiseExact_swap :
    ¬ (componentwiseExact ratCochainProdExact
      (CategoryTheory.Prod.braiding RatCochain RatCochain).functor 0 2).IsFrobenius := by
  rw [componentwiseExact_isFrobenius_iff ratCochainProdExact
    (CategoryTheory.Prod.braiding RatCochain RatCochain) 0 (fun _ ↦ rfl) 2
    ratCochainProdExact_isFrobenius (le_refl 2)]
  rintro ⟨hTP, -⟩
  exact not_isProjective_singleZeroRat
    ((TauCeti.ExactStructure.prod_isProjective_iff _ _ _).1
      (hTP swapPairObj swapPairObj_isProjective)).1

/-- Without exactness of the autoequivalence `e`, there exist a Frobenius exact category `(A, E)`,
an additive autoequivalence `e : A ≌ A`, and a projective-injective object `P : A` such that
`(θ^1).obj P` fails to be `componentwiseExact`-injective and
`componentwiseExact E e.functor 0 2` fails to be Frobenius. -/
theorem exists_isFrobenius_not_isInjective_thetaOne :
    ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : HasZeroObject A)
      (_ : HasBinaryBiproducts A) (E : TauCeti.ExactStructure A) (e : A ≌ A)
      (_ : e.functor.Additive) (hω : ∀ Z : A, (0 : 𝟭 A ⟶ e.functor).app (e.functor.obj Z) =
        e.functor.map ((0 : 𝟭 A ⟶ e.functor).app Z)) (P : A),
      E.IsFrobenius ∧ E.isProjective P ∧ E.isInjective P ∧
        ¬ (componentwiseExact E e.functor 0 2).isInjective ((thetaFunctor e 0 hω 2 1).obj P) ∧
        ¬ (componentwiseExact E e.functor 0 2).IsFrobenius :=
  ⟨RatCochain × RatCochain, inferInstance, inferInstance, inferInstance, inferInstance,
    ratCochainProdExact, CategoryTheory.Prod.braiding RatCochain RatCochain, inferInstance,
    fun _ ↦ rfl, swapPairObj, ratCochainProdExact_isFrobenius, swapPairObj_isProjective,
    swapPairObj_isInjective, not_isInjective_thetaOne_swapPairObj,
    not_isFrobenius_componentwiseExact_swap⟩

private abbrev ratCochainReflEquiv : RatCochain ≌ RatCochain :=
  CategoryTheory.Equivalence.refl (C := RatCochain)

private lemma ratCochain_componentwiseExact_isFrobenius :
    (componentwiseExact ratCochainSplitExact (𝟭 RatCochain) 0 2).IsFrobenius :=
  componentwiseExact_isFrobenius ratCochainSplitExact ratCochainReflEquiv 0
    (fun _ ↦ rfl) 2
    (TauCeti.ExactStructure.homologicalComplex_split_up'_isFrobenius (C := ModuleCat.{0} ℚ) (1 : ℤ))
    TauCeti.ExactStructure.IsConflationExact.id TauCeti.ExactStructure.IsConflationExact.id

private lemma ratCochain_componentwiseExact_nontrivial_stable :
    Nontrivial
      (componentwiseExact ratCochainSplitExact (𝟭 RatCochain) 0 2).ProjectiveStableCategory := by
  let E₂ := componentwiseExact ratCochainSplitExact (𝟭 RatCochain) 0 2
  let X₁ : NFoldFactorization (𝟭 RatCochain) 0 2 :=
    (thetaFunctor ratCochainReflEquiv 0 (fun _ ↦ rfl) 2 0).obj singleZeroRat
  refine ⟨⟨E₂.projectiveStableFunctor.obj X₁, E₂.projectiveStableFunctor.obj 0, fun heq ↦ ?_⟩⟩
  have hz1 : IsZero (E₂.projectiveStableFunctor.obj X₁) :=
    heq ▸ E₂.projectiveStableFunctor.map_isZero (isZero_zero _)
  have hProjLast := isProjective_eval_last_of_isProjective ratCochainSplitExact
    ratCochainReflEquiv 0 (fun _ ↦ rfl) 2
    ((TauCeti.ExactStructure.isZero_projectiveStableFunctor_obj_iff E₂ X₁).1 hz1)
  exact not_isProjective_singleZeroRat (ratCochainSplitExact.isProjective.prop_of_iso
    (eqToIso (thetaFunctor_obj_obj_zero ratCochainReflEquiv 0 (fun _ ↦ rfl) 2 singleZeroRat 1))
    hProjLast)

/-- Non-split intended-domain non-vacuity witness: there exists a Frobenius exact category `(H, E₁)`
having non-projective objects such that `componentwiseExact E₁ (𝟭 H) 0 2` is Frobenius and its
projective-injective stable category is both triangulated and nontrivial. -/
theorem exists_isFrobenius_nonSplit_nontrivial_stable :
    ∃ (H : Type 1) (_ : Category.{0} H) (_ : Preadditive H) (_ : HasZeroObject H)
      (_ : HasBinaryBiproducts H) (E₁ : TauCeti.ExactStructure H),
      E₁.IsFrobenius ∧ (∃ Q : H, ¬ E₁.isProjective Q) ∧
        ∃ hFrob : (componentwiseExact E₁ (𝟭 H) 0 2).IsFrobenius,
          @IsTriangulated (componentwiseExact E₁ (𝟭 H) 0 2).ProjectiveStableCategory _ _ _
            hFrob.stableHasShift hFrob.stableShiftFunctor_additive hFrob.stablePretriangulated ∧
            Nontrivial (componentwiseExact E₁ (𝟭 H) 0 2).ProjectiveStableCategory :=
  ⟨RatCochain, inferInstance, inferInstance, inferInstance, inferInstance, ratCochainSplitExact,
    TauCeti.ExactStructure.homologicalComplex_split_up'_isFrobenius (C := ModuleCat.{0} ℚ) (1 : ℤ),
    ⟨singleZeroRat, not_isProjective_singleZeroRat⟩, ratCochain_componentwiseExact_isFrobenius,
    ratCochain_componentwiseExact_isFrobenius.stableIsTriangulated,
    ratCochain_componentwiseExact_nontrivial_stable⟩

private abbrev PolyRatCochain : Type 1 :=
  HomologicalComplex (ModuleCat.{0} (Polynomial ℚ)) (ComplexShape.up' (1 : ℤ))

private noncomputable abbrev polyRatCochainSplitExact : TauCeti.ExactStructure PolyRatCochain :=
  (TauCeti.ExactStructure.split (ModuleCat.{0} (Polynomial ℚ))).homologicalComplex
    (ComplexShape.up' (1 : ℤ))

private noncomputable abbrev polyRatCochainReflEquiv : PolyRatCochain ≌ PolyRatCochain :=
  CategoryTheory.Equivalence.refl (C := PolyRatCochain)

private noncomputable abbrev singleZeroPolyRat : PolyRatCochain :=
  singleZeroModule (Polynomial ℚ)

private noncomputable def polyRatOmega : 𝟭 PolyRatCochain ⟶ 𝟭 PolyRatCochain where
  app K :=
    { f := fun i ↦ ModuleCat.ofHom
        (LinearMap.lsmul (Polynomial ℚ) (K.X i) ((Polynomial.X : Polynomial ℚ) ^ 2))
      comm' := fun i j _ ↦ by ext x; simp }
  naturality _ _ φ := by ext i x; simp

private lemma polyRatOmega_ne_zero : polyRatOmega ≠ 0 := by
  intro h0
  let iso0 : singleZeroPolyRat.X 0 ≅ ModuleCat.of (Polynomial ℚ) (Polynomial ℚ) :=
    HomologicalComplex.singleObjXSelf (ComplexShape.up' (1 : ℤ)) 0
      (ModuleCat.of (Polynomial ℚ) (Polynomial ℚ))
  have hcomp : iso0.inv ≫ (polyRatOmega.app singleZeroPolyRat).f 0 ≫ iso0.hom = 0 := by
    rw [h0]; simp
  have heval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) 1
  change iso0.hom.hom (((Polynomial.X : Polynomial ℚ) ^ 2) • iso0.inv.hom 1) = 0 at heval
  rw [iso0.hom.hom.map_smul] at heval
  have hinv_hom : iso0.hom.hom (iso0.inv.hom 1) = (1 : Polynomial ℚ) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom iso0.inv_hom_id) 1
  rw [hinv_hom, smul_eq_mul, mul_one] at heval
  exact pow_ne_zero 2 Polynomial.X_ne_zero heval

private lemma polyRatCochain_curved_isFrobenius :
    (componentwiseExact polyRatCochainSplitExact (𝟭 PolyRatCochain) polyRatOmega 2).IsFrobenius :=
  componentwiseExact_isFrobenius polyRatCochainSplitExact polyRatCochainReflEquiv polyRatOmega
    (fun _ ↦ rfl) 2
    (TauCeti.ExactStructure.homologicalComplex_split_up'_isFrobenius
      (C := ModuleCat.{0} (Polynomial ℚ)) (1 : ℤ))
    TauCeti.ExactStructure.IsConflationExact.id TauCeti.ExactStructure.IsConflationExact.id

private lemma polyRatCochain_curved_nontrivial_stable :
    Nontrivial (componentwiseExact polyRatCochainSplitExact (𝟭 PolyRatCochain)
      polyRatOmega 2).ProjectiveStableCategory := by
  let E₂ := componentwiseExact polyRatCochainSplitExact (𝟭 PolyRatCochain) polyRatOmega 2
  let X₁ : NFoldFactorization (𝟭 PolyRatCochain) polyRatOmega 2 :=
    (thetaFunctor polyRatCochainReflEquiv polyRatOmega (fun _ ↦ rfl) 2 0).obj singleZeroPolyRat
  refine ⟨⟨E₂.projectiveStableFunctor.obj X₁, E₂.projectiveStableFunctor.obj 0, fun heq ↦ ?_⟩⟩
  have hz1 : IsZero (E₂.projectiveStableFunctor.obj X₁) :=
    heq ▸ E₂.projectiveStableFunctor.map_isZero (isZero_zero _)
  have hProjLast := isProjective_eval_last_of_isProjective polyRatCochainSplitExact
    polyRatCochainReflEquiv polyRatOmega (fun _ ↦ rfl) 2
    ((TauCeti.ExactStructure.isZero_projectiveStableFunctor_obj_iff E₂ X₁).1 hz1)
  exact not_isProjective_singleZeroModule (R := Polynomial ℚ)
    (polyRatCochainSplitExact.isProjective.prop_of_iso
      (eqToIso (thetaFunctor_obj_obj_zero polyRatCochainReflEquiv polyRatOmega (fun _ ↦ rfl)
        2 singleZeroPolyRat 1))
      hProjLast)

/-- Curved non-split intended-domain non-vacuity witness: there exist a Frobenius exact category
`(H, E₁)` having non-projective objects and a non-zero commuting natural transformation
`ω : 𝟭 H ⟶ 𝟭 H` such that `componentwiseExact E₁ (𝟭 H) ω 2` is Frobenius and its
projective-injective stable category is both triangulated and nontrivial. -/
theorem exists_curved_isFrobenius_nonSplit_nontrivial_stable :
    ∃ (H : Type 1) (_ : Category.{0} H) (_ : Preadditive H) (_ : HasZeroObject H)
      (_ : HasBinaryBiproducts H) (E₁ : TauCeti.ExactStructure H) (ω : 𝟭 H ⟶ 𝟭 H),
      ω ≠ 0 ∧ (∀ Z : H, ω.app ((𝟭 H).obj Z) = (𝟭 H).map (ω.app Z)) ∧
        E₁.IsFrobenius ∧ (∃ Q : H, ¬ E₁.isProjective Q) ∧
          ∃ hFrob : (componentwiseExact E₁ (𝟭 H) ω 2).IsFrobenius,
            @IsTriangulated (componentwiseExact E₁ (𝟭 H) ω 2).ProjectiveStableCategory _ _ _
              hFrob.stableHasShift hFrob.stableShiftFunctor_additive hFrob.stablePretriangulated ∧
              Nontrivial (componentwiseExact E₁ (𝟭 H) ω 2).ProjectiveStableCategory :=
  ⟨PolyRatCochain, inferInstance, inferInstance, inferInstance, inferInstance,
    polyRatCochainSplitExact, polyRatOmega, polyRatOmega_ne_zero, fun _ ↦ rfl,
    TauCeti.ExactStructure.homologicalComplex_split_up'_isFrobenius
      (C := ModuleCat.{0} (Polynomial ℚ)) (1 : ℤ),
    ⟨singleZeroPolyRat, not_isProjective_singleZeroModule (R := Polynomial ℚ)⟩,
    polyRatCochain_curved_isFrobenius, polyRatCochain_curved_isFrobenius.stableIsTriangulated,
    polyRatCochain_curved_nontrivial_stable⟩

end CounterexamplesAndWitnesses

end NFoldFactorization

end Papers.arxiv_2511_21379
