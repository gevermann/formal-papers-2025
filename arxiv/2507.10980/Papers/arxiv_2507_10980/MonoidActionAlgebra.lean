module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Ong, Dexter Kozen, "A Decision
   Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism", arXiv:2507.10980,
   https://arxiv.org/abs/2507.10980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2507_10980.FiniteTrees
public import Papers.arxiv_2507_10980.SignedMeasureAlgebra

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-!
# Monoid Actions, `(M, R)`-Algebras, and Partial Evaluation

This module formalizes Section 3 and Lemma `lem:eval` (Section 4.2) of Ong and Kozen,
*A Decision Procedure for Probabilistic Kleene Algebra with Angelic Nondeterminism*
(`arXiv:2507.10980`):

* `MRAlgebra M R V` and `MRAlgHom M R V W`: `(M, R)`-algebras with distinguished element `ε` and
  monoid actions by `R`-algebra endomorphisms, plus the injectivity condition `InjectiveAction`.
* Concrete `(Σ*, ℝ)`-algebra structures on `SignedMultisetMeasure Γ` (injective action of
  `eq:Saction`, `main.tex:270-280`), `FreeSRAlgebra Γ S` (`FS = ℝ[Σ*·ε, Σ*·S]`), `ℝ` (trivial
  action), and `MvPolynomial (FreeMonoid Γ × S) V` (`V[Σ*·S]`).
* Lemma `lem:eval` (`main.tex:644-647`): `evalUniv : 𝒮(ℕ^(Σ*)) → ℝ` is a `(Σ*, ℝ)`-algebra
  morphism.
* Lemma `lem:prodf` (`main.tex:324-327`): `(g‡ ∘ f)‡ = g‡ ∘ f‡` for the free `(Σ*, ℝ)`-algebra.
* Partial evaluation `B • h`: both `partialEval` / `partialEvalFS` (`main.tex:361-369`) and the
  `V`-fixing endomorphism operator `partialEvalEndo` on `V[Σ*·S] →ₐ[V] V[Σ*·S]`, with Lemma
  `lem:cdprops` proved unconditionally for `partialEvalEndo` (`lem_cdprops_endo_*`) and proved
  for `FS →ₐ[ℝ] V` (`lem_cdprops_*`) together with `lem_cdprops_ii_counterexample`.
-/

public section

namespace Papers.arxiv_2507_10980

open MeasureTheory

/-! ## `(M, R)`-Algebras and Morphisms -/

/-- An `(M, R)`-algebra is a commutative `R`-algebra `V` equipped with a distinguished element
`eps` and a monoid action `act : M →* (V →ₐ[R] V)` by `R`-algebra endomorphisms
(`main.tex:282-303`). -/
class MRAlgebra (M : Type*) (R : Type*) (V : Type*)
    [Monoid M] [CommRing R] [CommRing V] [Algebra R V] where
  /-- Action of `M` by `R`-algebra endomorphisms on `V`. -/
  act : M →* (V →ₐ[R] V)
  /-- Distinguished element `ε ∈ V`. -/
  eps : V

/-- An `(M, R)`-algebra has an injective monoid action if every `act x` is injective
(`main.tex:295-300`). -/
def InjectiveAction (M R V : Type*) [Monoid M] [CommRing R] [CommRing V] [Algebra R V]
    [MRAlgebra M R V] : Prop :=
  ∀ x : M, Function.Injective (MRAlgebra.act (M := M) (R := R) (V := V) x)

/-- Injectivity of an `(M, R)`-algebra action is equivalent to trivial kernel
(`main.tex:299`: if `x • u = 0`, then `u = 0`). -/
theorem injectiveAction_iff_eq_zero {M R V : Type*} [Monoid M] [CommRing R] [CommRing V]
    [Algebra R V] [MRAlgebra M R V] :
    InjectiveAction M R V ↔ ∀ (x : M) (u : V), MRAlgebra.act (R := R) x u = 0 → u = 0 := by
  constructor
  · intro hinj x u hu
    apply hinj x
    rw [hu, map_zero]
  · intro h0 x u v huv
    have hsub : MRAlgebra.act (R := R) x (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (h0 x (u - v) hsub)

/-- A morphism of `(M, R)`-algebras: an `R`-algebra homomorphism preserving `act` and `eps`
(`main.tex:303`). -/
@[ext]
structure MRAlgHom (M R V W : Type*) [Monoid M] [CommRing R] [CommRing V] [CommRing W]
    [Algebra R V] [Algebra R W] [MRAlgebra M R V] [MRAlgebra M R W] where
  /-- Underlying `R`-algebra homomorphism. -/
  toAlgHom : V →ₐ[R] W
  /-- Equivariance under the monoid action. -/
  map_act' : ∀ (x : M) (u : V),
    toAlgHom (MRAlgebra.act (R := R) x u) = MRAlgebra.act (R := R) x (toAlgHom u)
  /-- Preservation of the distinguished element `ε`. -/
  map_eps' : toAlgHom (MRAlgebra.eps (M := M) (R := R)) = MRAlgebra.eps (M := M) (R := R)

namespace MRAlgHom

variable {M R V W U : Type*} [Monoid M] [CommRing R] [CommRing V] [CommRing W] [CommRing U]
  [Algebra R V] [Algebra R W] [Algebra R U]
  [MRAlgebra M R V] [MRAlgebra M R W] [MRAlgebra M R U]

instance : FunLike (MRAlgHom M R V W) V W where
  coe f := f.toAlgHom
  coe_injective f g h := by
    cases f; cases g
    congr
    exact DFunLike.coe_injective h

@[simp] theorem coe_toAlgHom (f : MRAlgHom M R V W) : (f.toAlgHom : V → W) = f := rfl

@[simp] theorem map_act (f : MRAlgHom M R V W) (x : M) (u : V) :
    f (MRAlgebra.act (R := R) x u) = MRAlgebra.act (R := R) x (f u) := f.map_act' x u

@[simp] theorem map_eps (f : MRAlgHom M R V W) :
    f (MRAlgebra.eps (M := M) (R := R)) = MRAlgebra.eps (M := M) (R := R) := f.map_eps'

@[simp] theorem map_add (f : MRAlgHom M R V W) (u v : V) : f (u + v) = f u + f v :=
  f.toAlgHom.map_add u v

@[simp] theorem map_mul (f : MRAlgHom M R V W) (u v : V) : f (u * v) = f u * f v :=
  f.toAlgHom.map_mul u v

@[simp] theorem map_one (f : MRAlgHom M R V W) : f 1 = 1 := f.toAlgHom.map_one

@[simp] theorem map_zero (f : MRAlgHom M R V W) : f 0 = 0 := f.toAlgHom.map_zero

@[simp] theorem map_smul (f : MRAlgHom M R V W) (r : R) (u : V) : f (r • u) = r • f u :=
  _root_.map_smul f.toAlgHom r u

/-- Identity `(M, R)`-algebra morphism. -/
def id : MRAlgHom M R V V where
  toAlgHom := AlgHom.id R V
  map_act' _ _ := rfl
  map_eps' := rfl

/-- Composition of `(M, R)`-algebra morphisms. -/
def comp (g : MRAlgHom M R W U) (f : MRAlgHom M R V W) : MRAlgHom M R V U where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_act' x u := by simp [f.map_act, g.map_act]
  map_eps' := by simp [f.map_eps, g.map_eps]

@[simp] theorem comp_apply (g : MRAlgHom M R W U) (f : MRAlgHom M R V W) (u : V) :
    g.comp f u = g (f u) := by rfl

end MRAlgHom

/-! ## Word-Shift Action on Multisets and Signed Measures (`eq:Saction`) -/

/-- Strip a prefix `x` from `y` in `FreeMonoid Γ`, returning `some z` iff `y = x * z`. -/
noncomputable def stripPrefix {Γ : Type*} (x y : FreeMonoid Γ) : Option (FreeMonoid Γ) := by
  classical
  exact if IsWordPrefix x y then some (FreeMonoid.ofList (y.toList.drop x.toList.length)) else none

/-- Characterization of `stripPrefix x y = some z`. -/
theorem stripPrefix_eq_some_iff {Γ : Type*} {x y z : FreeMonoid Γ} :
    stripPrefix x y = some z ↔ y = x * z := by
  classical
  unfold stripPrefix
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      apply FreeMonoid.toListEquiv.injective
      change y.toList = (x * FreeMonoid.ofList (y.toList.drop x.toList.length)).toList
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList]
      rcases isWordPrefix_iff_toList.mp h with ⟨l, hl⟩
      rw [← hl, List.drop_left]
    · rintro rfl
      apply FreeMonoid.toListEquiv.injective
      simp [FreeMonoid.toList_mul]
  · constructor
    · intro hno; cases hno
    · rintro rfl
      exact absurd (isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩) h

/-- Stripping `x` from `x * z` yields `some z`. -/
@[simp]
theorem stripPrefix_mul {Γ : Type*} (x z : FreeMonoid Γ) :
    stripPrefix x (x * z) = some z :=
  stripPrefix_eq_some_iff.mpr rfl

/-- `stripPrefix x y = none` iff `¬ IsWordPrefix x y`. -/
theorem stripPrefix_eq_none_iff {Γ : Type*} {x y : FreeMonoid Γ} :
    stripPrefix x y = none ↔ ¬ IsWordPrefix x y := by
  classical
  unfold stripPrefix
  split_ifs with h <;> simp [h]

/-- Prefix-shift action `x • α` on multisets `α : FreeMonoid Γ → ℕ` (`eq:Saction`,
`main.tex:273-276`). -/
noncomputable def wordShift {Γ : Type*} (x : FreeMonoid Γ) (α : FreeMonoid Γ → ℕ) :
    FreeMonoid Γ → ℕ :=
  fun y ↦ match stripPrefix x y with
    | some z => α z
    | none => 0

/-- Evaluation of `wordShift x α` at `x * z`. -/
@[simp]
theorem wordShift_apply_mul {Γ : Type*} (x z : FreeMonoid Γ) (α : FreeMonoid Γ → ℕ) :
    wordShift x α (x * z) = α z := by
  simp [wordShift]

/-- Evaluation of `wordShift x α` at a word without prefix `x`. -/
theorem wordShift_apply_of_not_prefix {Γ : Type*} {x y : FreeMonoid Γ}
    (h : ¬ IsWordPrefix x y) (α : FreeMonoid Γ → ℕ) :
    wordShift x α y = 0 := by
  simp [wordShift, stripPrefix_eq_none_iff.mpr h]

/-- `wordShift 1` is the identity. -/
@[simp]
theorem wordShift_one {Γ : Type*} (α : FreeMonoid Γ → ℕ) : wordShift 1 α = α := by
  funext y
  conv_lhs => rw [← one_mul y]
  exact wordShift_apply_mul 1 y α

/-- `wordShift` is a monoid action on `ℕ^(Σ*)`. -/
theorem wordShift_mul {Γ : Type*} (x y : FreeMonoid Γ) (α : FreeMonoid Γ → ℕ) :
    wordShift (x * y) α = wordShift x (wordShift y α) := by
  funext w
  by_cases hxy : IsWordPrefix (x * y) w
  · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxy
    rw [wordShift_apply_mul, mul_assoc, wordShift_apply_mul, wordShift_apply_mul]
  · rw [wordShift_apply_of_not_prefix hxy]
    by_cases hx : IsWordPrefix x w
    · obtain ⟨u, rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
      rw [wordShift_apply_mul]
      have hyu : ¬ IsWordPrefix y u := fun hy ↦
        hxy ((isWordPrefix_mul_left_iff x y u).mpr hy)
      rw [wordShift_apply_of_not_prefix hyu]
    · rw [wordShift_apply_of_not_prefix hx]

/-- `wordShift x` preserves pointwise addition of multisets. -/
theorem wordShift_add {Γ : Type*} (x : FreeMonoid Γ) (α β : FreeMonoid Γ → ℕ) :
    wordShift x (α + β) = wordShift x α + wordShift x β := by
  funext w
  simp only [Pi.add_apply, wordShift]
  cases stripPrefix x w <;> simp

/-- `wordShift x 0 = 0`. -/
@[simp]
theorem wordShift_zero {Γ : Type*} (x : FreeMonoid Γ) :
    wordShift x (0 : FreeMonoid Γ → ℕ) = 0 := by
  funext w
  unfold wordShift
  cases stripPrefix x w <;> simp

/-- `wordShift x` is injective on `ℕ^(Σ*)`. -/
theorem wordShift_injective {Γ : Type*} (x : FreeMonoid Γ) :
    Function.Injective (wordShift x) := by
  intro α β h
  funext z
  have hz := congrFun h (x * z)
  simpa using hz

/-- `wordShift x` maps the singleton multiset `{1}` to `{x}`. -/
theorem wordShift_single_one {Γ : Type*} [DecidableEq (FreeMonoid Γ)] (x : FreeMonoid Γ) :
    wordShift x (Pi.single 1 1) = Pi.single x 1 := by
  funext w
  by_cases hwx : w = x
  · subst hwx
    have h1 := wordShift_apply_mul w 1 (Pi.single (1 : FreeMonoid Γ) (1 : ℕ))
    rw [mul_one, Pi.single_eq_same] at h1
    rw [Pi.single_eq_same]
    exact h1
  · rw [Pi.single_eq_of_ne hwx]
    by_cases hx : IsWordPrefix x w
    · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
      have hz1 : z ≠ 1 := fun h ↦ hwx (by simp [h])
      rw [wordShift_apply_mul, Pi.single_eq_of_ne hz1]
    · exact wordShift_apply_of_not_prefix hx _

/-- `wordShift x` is measurable on `ℕ^(Σ*)`. -/
@[fun_prop]
theorem measurable_wordShift {Γ : Type*} (x : FreeMonoid Γ) :
    Measurable (wordShift x) := by
  refine Measurable.of_eval fun w ↦ ?_
  unfold wordShift
  cases stripPrefix x w with
  | none => exact measurable_const
  | some z => exact measurable_pi_apply z

/-- The shifted finite tree `prefixTree x ∪ xA` for a nonempty finite tree `A`. -/
noncomputable def shiftTree {Γ : Type*} (x : FreeMonoid Γ) (A : FiniteTree Γ) : FiniteTree Γ := by
  classical
  refine ⟨(prefixTree x).carrier ∪ A.carrier.image (x * ·), fun {u y} hy huy ↦ ?_⟩
  rw [Finset.mem_union] at hy ⊢
  rcases hy with hyP | hyA
  · exact Or.inl ((prefixTree x).prefix_closed hyP huy)
  · rw [Finset.mem_image] at hyA
    rcases hyA with ⟨a, haA, rfl⟩
    have hx_pref : IsWordPrefix x (x * a) := isWordPrefix_iff_exists_mul.mpr ⟨a, rfl⟩
    rcases isWordPrefix_total_of_prefix huy hx_pref with hux | hxu
    · exact Or.inl ((prefixTree x).prefix_closed (mem_prefixTree_self x) hux)
    · obtain ⟨v, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxu
      have hva : IsWordPrefix v a := (isWordPrefix_mul_left_iff x v a).mp huy
      exact Or.inr (Finset.mem_image.mpr ⟨v, A.prefix_closed haA hva, rfl⟩)

/-- Preimage of a shifted cylinder set under `wordShift x` recovers the original cylinder set
whenever `1 ∈ A`. -/
theorem preimage_wordShift_shiftTree_cylinderSet {Γ : Type*} (x : FreeMonoid Γ)
    {A : FiniteTree Γ} (h1 : (1 : FreeMonoid Γ) ∈ A.carrier) (α : FreeMonoid Γ → ℕ) :
    wordShift x ⁻¹' cylinderSet (shiftTree x A) (wordShift x α) = cylinderSet A α := by
  classical
  ext β
  simp only [Set.mem_preimage, mem_cylinderSet_iff, shiftTree, Finset.mem_union, Finset.mem_image]
  constructor
  · intro h a haA
    have ha := h (x * a) (Or.inr ⟨a, haA, rfl⟩)
    simpa using ha
  · rintro h w (hwP | ⟨a, haA, rfl⟩)
    · by_cases hxw : IsWordPrefix x w
      · have hwx : w = x :=
          isWordPrefix_antisymm (mem_prefixTree_iff.mp hwP) hxw
        subst hwx
        have h1' := h 1 h1
        have hwa : wordShift w α w = α 1 := by
          conv_lhs => arg 3; rw [← mul_one w]
          exact wordShift_apply_mul w 1 α
        have hwb : wordShift w β w = β 1 := by
          conv_lhs => arg 3; rw [← mul_one w]
          exact wordShift_apply_mul w 1 β
        rw [hwa, hwb]
        exact h1'
      · rw [wordShift_apply_of_not_prefix hxw, wordShift_apply_of_not_prefix hxw]
    · simp [h a haA]

/-! ## `(Σ*, ℝ)`-Algebra Structure on `𝒮(ℕ^(Σ*))` and `𝒟(ℕ^(Σ*))` -/

namespace SignedMultisetMeasure

variable {Γ : Type*}

/-- Pushforward of `μ ∈ 𝒮(ℕ^(Σ*))` by `wordShift x` (`eq:Saction`, `main.tex:278`). -/
noncomputable def wordActHom (x : FreeMonoid Γ) :
    SignedMultisetMeasure Γ →ₐ[ℝ] SignedMultisetMeasure Γ where
  toFun μ := ⟨μ.toSignedMeasure.map (wordShift x)⟩
  map_one' := by
    apply SignedMultisetMeasure.ext
    ext s hs
    rw [show
        ({ toSignedMeasure := (1 : SignedMultisetMeasure Γ).toSignedMeasure.map (wordShift x) } :
          SignedMultisetMeasure Γ).toSignedMeasure =
        (VectorMeasure.dirac (0 : FreeMonoid Γ → ℕ) (1 : ℝ)).map (wordShift x) by
      simp [toSignedMeasure_one], toSignedMeasure_one]
    rw [VectorMeasure.map_apply _ (measurable_wordShift x) hs]
    by_cases h0 : (0 : FreeMonoid Γ → ℕ) ∈ s
    · have h0' : (0 : FreeMonoid Γ → ℕ) ∈ wordShift x ⁻¹' s := by simpa using h0
      rw [VectorMeasure.dirac_apply_of_mem (measurable_wordShift x hs) h0',
        VectorMeasure.dirac_apply_of_mem hs h0]
    · have h0' : (0 : FreeMonoid Γ → ℕ) ∉ wordShift x ⁻¹' s := by simpa using h0
      rw [VectorMeasure.dirac_apply_of_notMem h0', VectorMeasure.dirac_apply_of_notMem h0]
  map_mul' μ ν := by
    apply SignedMultisetMeasure.ext
    ext s hs
    have hadd : Measurable (fun p : (FreeMonoid Γ → ℕ) × (FreeMonoid Γ → ℕ) ↦ p.1 + p.2) := by
      refine Measurable.of_eval fun i ↦ ?_
      exact ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
    have hshift := measurable_wordShift x
    have hlhs : ((μ * ν).toSignedMeasure.map (wordShift x)) s =
        (μ.toSignedMeasure.prod ν.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ))
          ((wordShift x ∘ fun p ↦ p.1 + p.2) ⁻¹' s) := by
      rw [toSignedMeasure_mul, VectorMeasure.map_apply _ hshift hs,
        VectorMeasure.map_apply _ hadd (hshift hs), Set.preimage_comp]
    have hprod_map :
        ((μ.toSignedMeasure.map (wordShift x)).prod (ν.toSignedMeasure.map (wordShift x))
          (ContinuousLinearMap.mul ℝ ℝ)) =
        (μ.toSignedMeasure.prod ν.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ)).map
          (Prod.map (wordShift x) (wordShift x)) := by
      apply VectorMeasure.prod_eq_of_forall_apply_prod
      intro A B hA hB
      rw [VectorMeasure.map_apply _ (hshift.prodMap hshift) (hA.prod hB)]
      have hpre : Prod.map (wordShift x) (wordShift x) ⁻¹' (A ×ˢ B) =
          (wordShift x ⁻¹' A) ×ˢ (wordShift x ⁻¹' B) := by ext ⟨α, β⟩; simp
      rw [hpre]
      have : IsFiniteMeasure μ.toSignedMeasure.variation := μ.isFiniteMeasure_variation
      have : VectorMeasure.HasProd μ.toSignedMeasure ν.toSignedMeasure
          (ContinuousLinearMap.mul ℝ ℝ) := inferInstance
      simp [VectorMeasure.map_apply _ hshift hA, VectorMeasure.map_apply _ hshift hB]
    have hrhs : (({ toSignedMeasure := μ.toSignedMeasure.map (wordShift x) } :
        SignedMultisetMeasure Γ) *
        { toSignedMeasure := ν.toSignedMeasure.map (wordShift x) }).toSignedMeasure s =
        (μ.toSignedMeasure.prod ν.toSignedMeasure (ContinuousLinearMap.mul ℝ ℝ))
          (((fun p : (FreeMonoid Γ → ℕ) × (FreeMonoid Γ → ℕ) ↦ p.1 + p.2) ∘
            Prod.map (wordShift x) (wordShift x)) ⁻¹' s) := by
      rw [toSignedMeasure_mul, hprod_map, VectorMeasure.map_apply _ hadd hs,
        VectorMeasure.map_apply _ (hshift.prodMap hshift) (hadd hs), Set.preimage_comp]
    rw [hlhs, hrhs]
    congr 2
    funext ⟨α, β⟩
    exact wordShift_add x α β
  map_zero' := by
    apply SignedMultisetMeasure.ext
    exact VectorMeasure.map_zero _
  map_add' μ ν := by
    apply SignedMultisetMeasure.ext
    ext s hs
    simp [VectorMeasure.map_apply _ (measurable_wordShift x) hs]
  commutes' r := by
    apply SignedMultisetMeasure.ext
    ext s hs
    rw [Algebra.algebraMap_eq_smul_one]
    change ((r • (1 : SignedMultisetMeasure Γ)).toSignedMeasure.map (wordShift x)) s =
      (r • (1 : SignedMultisetMeasure Γ)).toSignedMeasure s
    rw [toSignedMeasure_smul, toSignedMeasure_one,
      VectorMeasure.map_apply _ (measurable_wordShift x) hs, smul_apply, smul_apply]
    by_cases h0 : (0 : FreeMonoid Γ → ℕ) ∈ s
    · have h0' : (0 : FreeMonoid Γ → ℕ) ∈ wordShift x ⁻¹' s := by simpa using h0
      rw [VectorMeasure.dirac_apply_of_mem (measurable_wordShift x hs) h0',
        VectorMeasure.dirac_apply_of_mem hs h0]
    · have h0' : (0 : FreeMonoid Γ → ℕ) ∉ wordShift x ⁻¹' s := by simpa using h0
      rw [VectorMeasure.dirac_apply_of_notMem h0', VectorMeasure.dirac_apply_of_notMem h0]

/-- The `(Σ*, ℝ)`-algebra structure on `SignedMultisetMeasure Γ` (`main.tex:305`), with
distinguished element `ε = δ_{ {1} }`. -/
noncomputable instance instMRAlgebra :
    MRAlgebra (FreeMonoid Γ) ℝ (SignedMultisetMeasure Γ) where
  act :=
    { toFun := wordActHom
      map_one' := by
        ext μ s hs
        change (μ.toSignedMeasure.map (wordShift 1)) s = μ.toSignedMeasure s
        rw [VectorMeasure.map_apply _ (measurable_wordShift 1) hs]
        have hid : wordShift (1 : FreeMonoid Γ) ⁻¹' s = s := by
          ext α; simp
        rw [hid]
      map_mul' := fun x y ↦ by
        ext μ s hs
        change (μ.toSignedMeasure.map (wordShift (x * y))) s =
          ((μ.toSignedMeasure.map (wordShift y)).map (wordShift x)) s
        rw [VectorMeasure.map_apply _ (measurable_wordShift (x * y)) hs,
          VectorMeasure.map_apply _ (measurable_wordShift x) hs,
          VectorMeasure.map_apply _ (measurable_wordShift y) (measurable_wordShift x hs)]
        congr 1
        ext α
        simp [wordShift_mul] }
  eps := by
    classical exact dirac (Pi.single 1 1)

/-- Action of `x ∈ Σ*` on a Dirac measure `δ_α` is `δ_{x • α}`. -/
theorem act_dirac (x : FreeMonoid Γ) (α : FreeMonoid Γ → ℕ) :
    MRAlgebra.act (R := ℝ) x (dirac α) = dirac (wordShift x α) := by
  apply SignedMultisetMeasure.ext
  ext s hs
  change ((dirac α).toSignedMeasure.map (wordShift x)) s = (dirac (wordShift x α)).toSignedMeasure s
  rw [toSignedMeasure_dirac, toSignedMeasure_dirac,
    VectorMeasure.map_apply _ (measurable_wordShift x) hs]
  by_cases h : wordShift x α ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (measurable_wordShift x hs) h,
      VectorMeasure.dirac_apply_of_mem hs h]
  · rw [VectorMeasure.dirac_apply_of_notMem (by simpa using h),
      VectorMeasure.dirac_apply_of_notMem h]

/-- Evaluation of `(x • μ)` on a measurable set `s` is `μ ((wordShift x) ⁻¹' s)`. -/
theorem act_apply (x : FreeMonoid Γ) (μ : SignedMultisetMeasure Γ)
    {s : Set (FreeMonoid Γ → ℕ)} (hs : MeasurableSet s) :
    (MRAlgebra.act (R := ℝ) x μ).toSignedMeasure s = μ.toSignedMeasure (wordShift x ⁻¹' s) :=
  VectorMeasure.map_apply _ (measurable_wordShift x) hs

/-- The `Σ*`-action on `SignedMultisetMeasure Γ` is injective (`main.tex:305`). -/
theorem injectiveAction :
    InjectiveAction (FreeMonoid Γ) ℝ (SignedMultisetMeasure Γ) := by
  intro x μ ν hμν
  apply SignedMultisetMeasure.ext
  apply signedMeasure_ext_cylinderSet
  intro A α
  by_cases hA : A.carrier = ∅
  · have hcyl : cylinderSet A α = Set.univ := by
      ext β; simp [mem_cylinderSet_iff, hA]
    rw [hcyl]
    have h1 := congrArg (fun ρ : SignedMultisetMeasure Γ ↦ ρ.toSignedMeasure Set.univ) hμν
    simpa [act_apply x _ MeasurableSet.univ] using h1
  · have h1 : (1 : FreeMonoid Γ) ∈ A.carrier := by
      obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact A.prefix_closed hw (one_isWordPrefix w)
    have heq := congrArg
      (fun ρ : SignedMultisetMeasure Γ ↦
        ρ.toSignedMeasure (cylinderSet (shiftTree x A) (wordShift x α))) hμν
    rw [act_apply x μ (measurableSet_cylinderSet _ _),
      act_apply x ν (measurableSet_cylinderSet _ _),
      preimage_wordShift_shiftTree_cylinderSet x h1 α] at heq
    exact heq

end SignedMultisetMeasure

namespace ProbMultisetMeasure

variable {Γ : Type*}

/-- Prefix-shift action `x • μ` on probability measures `𝒟(ℕ^(Σ*))`. -/
noncomputable def wordAct (x : FreeMonoid Γ) (μ : ProbMultisetMeasure Γ) :
    ProbMultisetMeasure Γ where
  toMeasure := μ.toMeasure.map (wordShift x)
  isProbabilityMeasure :=
    (Measure.isProbabilityMeasure_map_iff (measurable_wordShift x).aemeasurable).mpr inferInstance

/-- `toSigned` is equivariant with respect to `wordAct`. -/
theorem toSigned_wordAct (x : FreeMonoid Γ) (μ : ProbMultisetMeasure Γ) :
    (wordAct x μ).toSigned = MRAlgebra.act (R := ℝ) x μ.toSigned := by
  apply SignedMultisetMeasure.ext
  ext s hs
  rw [toSigned_apply_measurable _ hs, SignedMultisetMeasure.act_apply x _ hs,
    toSigned_apply_measurable _ (measurable_wordShift x hs)]
  change (μ.toMeasure.map (wordShift x)).real s = μ.toMeasure.real (wordShift x ⁻¹' s)
  rw [measureReal_def, Measure.map_apply (measurable_wordShift x) hs, measureReal_def]

end ProbMultisetMeasure

/-! ## Trivial `(Σ*, ℝ)`-Algebra on `ℝ` and Lemma `lem:eval` -/

/-- `ℝ` regarded as a `(Σ*, ℝ)`-algebra with trivial action `x • r = r` and `ε = 1`
(`main.tex:646`). -/
instance instMRAlgebraReal (Γ : Type*) : MRAlgebra (FreeMonoid Γ) ℝ ℝ where
  act :=
    { toFun := fun _ ↦ AlgHom.id ℝ ℝ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  eps := 1

@[simp]
theorem act_real_eq {Γ : Type*} (x : FreeMonoid Γ) (r : ℝ) :
    MRAlgebra.act (R := ℝ) x r = r := rfl

@[simp]
theorem eps_real_eq (Γ : Type*) :
    (MRAlgebra.eps (M := FreeMonoid Γ) (R := ℝ) : ℝ) = 1 := rfl

/-- **Lemma `lem:eval` (`main.tex:644-647`)**:
The total-mass evaluation map `evalUniv : 𝒮(ℕ^(Σ*)) → ℝ`, `μ ↦ μ(ℕ^(Σ*))`, is a
`(Σ*, ℝ)`-algebra morphism. -/
noncomputable def evalUniv (Γ : Type*) :
    MRAlgHom (FreeMonoid Γ) ℝ (SignedMultisetMeasure Γ) ℝ where
  toAlgHom :=
    { toFun := fun μ ↦ μ.toSignedMeasure Set.univ
      map_one' := by
        rw [SignedMultisetMeasure.toSignedMeasure_one]
        exact VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)
      map_mul' := fun μ ν ↦ SignedMultisetMeasure.mul_apply_univ μ ν
      map_zero' := by simp
      map_add' := fun μ ν ↦ by simp
      commutes' := fun r ↦ by
        rw [SignedMultisetMeasure.algebraMap_apply r MeasurableSet.univ,
          Set.indicator_of_mem (Set.mem_univ _)]
        rfl }
  map_act' := fun x μ ↦ by
    change (MRAlgebra.act (R := ℝ) x μ).toSignedMeasure Set.univ = μ.toSignedMeasure Set.univ
    rw [SignedMultisetMeasure.act_apply x μ MeasurableSet.univ, Set.preimage_univ]
  map_eps' := by
    classical
    change (SignedMultisetMeasure.dirac (Pi.single 1 1 : FreeMonoid Γ → ℕ)).toSignedMeasure
      Set.univ = 1
    rw [SignedMultisetMeasure.toSignedMeasure_dirac]
    exact VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)

@[simp]
theorem evalUniv_apply {Γ : Type*} (μ : SignedMultisetMeasure Γ) :
    evalUniv Γ μ = μ.toSignedMeasure Set.univ := by rfl

/-! ## Free `(Σ*, ℝ)`-Algebra `FS = ℝ[Σ*·ε, Σ*·S]` and Lemma `lem:prodf` -/

/-- The free `(Σ*, ℝ)`-algebra `FS = ℝ[Σ*·ε, Σ*·S]` on generator set `S` (`main.tex:307`).
Generators `Sum.inl x` represent `x • ε` and `Sum.inr (x, s)` represent `x • s`. -/
abbrev FreeSRAlgebra (Γ S : Type*) :=
  MvPolynomial (FreeMonoid Γ ⊕ (FreeMonoid Γ × S)) ℝ

/-- Monoid action on `FreeSRAlgebra Γ S` by prefixing every generator word. -/
noncomputable def freeSRActHom {Γ S : Type*} (x : FreeMonoid Γ) :
    FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
  MvPolynomial.rename (Sum.map (x * ·) (Prod.map (x * ·) id))

/-- `(Σ*, ℝ)`-algebra structure on `FreeSRAlgebra Γ S` (`main.tex:307`). -/
noncomputable instance instMRAlgebraFreeSR (Γ S : Type*) :
    MRAlgebra (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) where
  act :=
    { toFun := freeSRActHom
      map_one' := by
        apply MvPolynomial.algHom_ext
        rintro (w | ⟨w, s⟩) <;> simp [freeSRActHom]
      map_mul' := fun x y ↦ by
        apply MvPolynomial.algHom_ext
        rintro (w | ⟨w, s⟩) <;> simp [freeSRActHom, mul_assoc] }
  eps := MvPolynomial.X (Sum.inl 1)

@[simp]
theorem freeSR_act_X_inl {Γ S : Type*} (x w : FreeMonoid Γ) :
    MRAlgebra.act (R := ℝ) x (MvPolynomial.X (Sum.inl w) : FreeSRAlgebra Γ S) =
      MvPolynomial.X (Sum.inl (x * w)) := by
  simp [MRAlgebra.act, freeSRActHom]

@[simp]
theorem freeSR_act_X_inr {Γ S : Type*} (x w : FreeMonoid Γ) (s : S) :
    MRAlgebra.act (R := ℝ) x (MvPolynomial.X (Sum.inr (w, s)) : FreeSRAlgebra Γ S) =
      MvPolynomial.X (Sum.inr (x * w, s)) := by
  simp [MRAlgebra.act, freeSRActHom]

/-- `MRAlgebra.act x` on `FreeSRAlgebra Γ S` is `MvPolynomial.rename`. -/
theorem freeSR_act_eq_rename {Γ S : Type*} (x : FreeMonoid Γ) (p : FreeSRAlgebra Γ S) :
    MRAlgebra.act (R := ℝ) x p =
      MvPolynomial.rename (Sum.map (x * ·) (Prod.map (x * ·) id)) p := by
  rfl

/-- The monoid action on `FreeSRAlgebra Γ S` is injective (`main.tex:305`). -/
theorem freeSR_injectiveAction (Γ S : Type*) :
    InjectiveAction (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) := by
  intro x
  refine MvPolynomial.rename_injective _ ?_
  rintro (w₁ | ⟨w₁, s₁⟩) (w₂ | ⟨w₂, s₂⟩) h
  · simp only [Sum.map_inl, Sum.inl.injEq] at h
    exact congrArg Sum.inl (freeMonoid_mul_left_cancel h)
  · simp at h
  · simp at h
  · simp only [Sum.map_inr, Prod.map_apply, id_eq, Sum.inr.injEq, Prod.mk.injEq] at h
    exact congrArg Sum.inr (Prod.ext (freeMonoid_mul_left_cancel h.1) h.2)

/-- Canonical embedding `ℝ[S] ↪ FS` sending `s ↦ 1 • s`. -/
noncomputable def embedPoly (Γ S : Type*) : MvPolynomial S ℝ →ₐ[ℝ] FreeSRAlgebra Γ S :=
  MvPolynomial.rename fun s ↦ Sum.inr (1, s)

/-- Value of `embedPoly Γ S` on a generator `X s`. -/
@[simp]
theorem embedPoly_X {Γ S : Type*} (s : S) :
    embedPoly Γ S (MvPolynomial.X s) = MvPolynomial.X (Sum.inr (1, s)) := by
  simp [embedPoly]

/-- `embedPoly Γ S` is injective. -/
theorem embedPoly_injective (Γ S : Type*) : Function.Injective (embedPoly Γ S) := by
  refine MvPolynomial.rename_injective _ fun s₁ s₂ h ↦ ?_
  simpa using h

/-- Universal extension `f‡ : FS → V` of a set function `f : S → V` to a `(Σ*, ℝ)`-algebra
morphism (`main.tex:319`). -/
noncomputable def extendSR {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (f : S → V) :
    MRAlgHom (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) V where
  toAlgHom := MvPolynomial.aeval fun g ↦ match g with
    | Sum.inl w => MRAlgebra.act (R := ℝ) w (MRAlgebra.eps (M := FreeMonoid Γ) (R := ℝ))
    | Sum.inr (w, s) => MRAlgebra.act (R := ℝ) w (f s)
  map_act' := fun x p ↦ by
    change ((MvPolynomial.aeval _).comp (freeSRActHom x)) p =
      ((MRAlgebra.act (R := ℝ) x).comp (MvPolynomial.aeval _)) p
    congr 1
    apply MvPolynomial.algHom_ext
    rintro (w | ⟨w, s⟩)
    · simp [freeSRActHom, map_mul]
    · simp [freeSRActHom, map_mul]
  map_eps' := by
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl 1)) = _
    simp

@[simp]
theorem extendSR_X_inl {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (f : S → V) (w : FreeMonoid Γ) :
    extendSR f (MvPolynomial.X (Sum.inl w)) =
      MRAlgebra.act (R := ℝ) w (MRAlgebra.eps (M := FreeMonoid Γ) (R := ℝ)) := by
  change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl w)) = _
  simp

@[simp]
theorem extendSR_X_inr {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (f : S → V) (w : FreeMonoid Γ) (s : S) :
    extendSR f (MvPolynomial.X (Sum.inr (w, s))) = MRAlgebra.act (R := ℝ) w (f s) := by
  change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr (w, s))) = _
  simp

/-- Uniqueness of the `(Σ*, ℝ)`-algebra extension `f‡ : FS → V` (`main.tex:319`). -/
theorem extendSR_unique {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {f : S → V}
    (h : MRAlgHom (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) V)
    (hf : ∀ s : S, h (MvPolynomial.X (Sum.inr (1, s))) = f s) :
    h = extendSR f := by
  apply MRAlgHom.ext
  apply MvPolynomial.algHom_ext
  rintro (w | ⟨w, s⟩)
  · have hw : (MvPolynomial.X (Sum.inl w) : FreeSRAlgebra Γ S) =
        MRAlgebra.act (R := ℝ) w (MRAlgebra.eps (M := FreeMonoid Γ) (R := ℝ)) := by
      change MvPolynomial.X (Sum.inl w) = MRAlgebra.act (R := ℝ) w (MvPolynomial.X (Sum.inl 1))
      rw [freeSR_act_X_inl, mul_one]
    change h (MvPolynomial.X (Sum.inl w)) = extendSR f (MvPolynomial.X (Sum.inl w))
    rw [hw, h.map_act, h.map_eps, (extendSR f).map_act, (extendSR f).map_eps]
  · have hw : (MvPolynomial.X (Sum.inr (w, s)) : FreeSRAlgebra Γ S) =
        MRAlgebra.act (R := ℝ) w (MvPolynomial.X (Sum.inr (1, s))) := by
      rw [freeSR_act_X_inr, mul_one]
    change h (MvPolynomial.X (Sum.inr (w, s))) = extendSR f (MvPolynomial.X (Sum.inr (w, s)))
    rw [hw, h.map_act, hf s, (extendSR f).map_act]
    simp

/-- **Lemma `lem:prodf` (`main.tex:324-327`)**:
For set functions `f : T → FS` and `g : S → V` (with `V` a `(Σ*, ℝ)`-algebra),
`(g‡ ∘ f)‡ = g‡ ∘ f‡`. -/
theorem lem_prodf {Γ T S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (f : T → FreeSRAlgebra Γ S) (g : S → V) :
    extendSR (Γ := Γ) (fun t ↦ extendSR (Γ := Γ) g (f t)) =
      (extendSR (Γ := Γ) g).comp (extendSR (Γ := Γ) f) := by
  symm
  apply extendSR_unique
  intro t
  simp

/-- The unique `(Σ*, ℝ)`-algebra homomorphism `𝟏 : FS → ℝ` sending every `s ∈ S` to `1`
(`main.tex:666`). -/
noncomputable def oneHom (Γ S : Type*) : MRAlgHom (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) ℝ :=
  extendSR fun _ ↦ (1 : ℝ)

@[simp]
theorem oneHom_X_inl {Γ S : Type*} (w : FreeMonoid Γ) :
    oneHom Γ S (MvPolynomial.X (Sum.inl w)) = 1 := by
  simp [oneHom]

@[simp]
theorem oneHom_X_inr {Γ S : Type*} (w : FreeMonoid Γ) (s : S) :
    oneHom Γ S (MvPolynomial.X (Sum.inr (w, s))) = 1 := by
  simp [oneHom]

/-- Evaluation at `(1, ..., 1)` on `ℝ[S]`. -/
noncomputable def onePoly (S : Type*) : MvPolynomial S ℝ →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval fun _ ↦ (1 : ℝ)

/-- Value of `onePoly S` on a generator `X s`. -/
@[simp]
theorem onePoly_X {S : Type*} (s : S) : onePoly S (MvPolynomial.X s) = 1 := by
  simp [onePoly]

@[simp]
theorem oneHom_embedPoly {Γ S : Type*} (p : MvPolynomial S ℝ) :
    oneHom Γ S (embedPoly Γ S p) = onePoly S p := by
  change ((oneHom Γ S).toAlgHom.comp (embedPoly Γ S)) p = onePoly S p
  congr 1
  apply MvPolynomial.algHom_ext
  intro s
  simp [embedPoly, onePoly]

/-- The `ℝ`-algebra endomorphism `𝟏_fix : FS → FS` fixing `Σ* · ε` pointwise and sending every
`w • s` to `1` (used in the proof of Lemma `lem:cc`, `main.tex:748-804`). -/
noncomputable def oneFixHom (Γ S : Type*) : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S :=
  MvPolynomial.aeval fun g ↦ match g with
    | Sum.inl w => MvPolynomial.X (Sum.inl w)
    | Sum.inr _ => 1

@[simp]
theorem oneFixHom_X_inl {Γ S : Type*} (w : FreeMonoid Γ) :
    oneFixHom Γ S (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w) := by
  simp [oneFixHom]

@[simp]
theorem oneFixHom_X_inr {Γ S : Type*} (w : FreeMonoid Γ) (s : S) :
    oneFixHom Γ S (MvPolynomial.X (Sum.inr (w, s))) = 1 := by
  simp [oneFixHom]

/-! ## Partial Evaluation `B • h` and Lemma `lem:cdprops` (`main.tex:358-464`) -/

/-- `(Σ*, ℝ)`-algebra structure on `V[Σ* · S]`, acting on `V`-coefficients by `MRAlgebra.act`
and prefixing indeterminates `(w, s) ↦ (x * w, s)` (`main.tex:369`). -/
noncomputable def mvPolyActHom {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (x : FreeMonoid Γ) :
    MvPolynomial (FreeMonoid Γ × S) V →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V :=
  (MvPolynomial.mapAlgHom (MRAlgebra.act (R := ℝ) x)).comp
    ((MvPolynomial.rename (Prod.map (x * ·) id)).restrictScalars ℝ)

@[simp]
theorem mvPolyActHom_C {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (x : FreeMonoid Γ) (v : V) :
    mvPolyActHom (S := S) x (MvPolynomial.C v) = MvPolynomial.C (MRAlgebra.act (R := ℝ) x v) := by
  simp [mvPolyActHom]

@[simp]
theorem mvPolyActHom_X {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (x w : FreeMonoid Γ) (s : S) :
    mvPolyActHom (V := V) x (MvPolynomial.X (w, s)) = MvPolynomial.X (x * w, s) := by
  simp [mvPolyActHom]

/-- `(Σ*, ℝ)`-algebra structure on `V[Σ* · S]`. -/
noncomputable instance instMRAlgebraMvPoly (Γ S V : Type*) [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] :
    MRAlgebra (FreeMonoid Γ) ℝ (MvPolynomial (FreeMonoid Γ × S) V) where
  act :=
    { toFun := mvPolyActHom
      map_one' := by
        apply AlgHom.ext
        intro p
        induction p using MvPolynomial.induction_on with
        | C v => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p g hp =>
          rcases g with ⟨w, s⟩
          simp [hp]
      map_mul' := fun x y ↦ by
        apply AlgHom.ext
        intro p
        induction p using MvPolynomial.induction_on with
        | C v => simp [map_mul]
        | add p q hp hq => simp [hp, hq]
        | mul_X p g hp =>
          rcases g with ⟨w, s⟩
          simp [hp, mul_assoc] }
  eps := MvPolynomial.C (MRAlgebra.eps (M := FreeMonoid Γ) (R := ℝ))

/-- Canonical `ℝ`-algebra embedding `V →ₐ[ℝ] V[Σ* · S]` via `MvPolynomial.C`. -/
noncomputable def polyC (Γ S V : Type*) [CommRing V] [Algebra ℝ V] :
    V →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V :=
  IsScalarTower.toAlgHom ℝ V (MvPolynomial (FreeMonoid Γ × S) V)

@[simp]
theorem polyC_apply {Γ S V : Type*} [CommRing V] [Algebra ℝ V] (v : V) :
    polyC Γ S V v = MvPolynomial.C v := by rfl

/-- Partial evaluation operator `B • h : FS →ₐ[ℝ] W` for a prefix-incomparable set `B ⊆ Σ*` and
an `ℝ`-algebra morphism `h : FS →ₐ[ℝ] W` into `W = V[Σ* · S]` (`main.tex:361-369`). -/
noncomputable def partialEvalW {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (B : Set (FreeMonoid Γ))
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V) :
    FreeSRAlgebra Γ S →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V := by
  classical
  exact MvPolynomial.aeval fun g ↦ match g with
    | Sum.inl w => h (MvPolynomial.X (Sum.inl w))
    | Sum.inr (w, s) =>
      if hB : ∃ x ∈ B, IsWordPrefix x w then
        let x := Classical.choose hB
        let z := FreeMonoid.ofList (w.toList.drop x.toList.length)
        MRAlgebra.act (R := ℝ) x (h (MvPolynomial.X (Sum.inr (z, s))))
      else
        MvPolynomial.X (w, s)

/-- Partial evaluation `B • h : FS →ₐ[ℝ] V[Σ* · S]` of an `ℝ`-algebra morphism `h : FS →ₐ[ℝ] V`
(`main.tex:361-369`). -/
noncomputable def partialEval {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (B : Set (FreeMonoid Γ)) (h : FreeSRAlgebra Γ S →ₐ[ℝ] V) :
    FreeSRAlgebra Γ S →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V :=
  partialEvalW B ((polyC Γ S V).comp h)

/-- Canonical `V`-algebra lift of `B • h` to an endomorphism of `V[Σ* · S]` fixing `V`
pointwise, enabling composition `(A • f) ∘ (B • g)` for general `V` (`main.tex:388`). -/
noncomputable def partialEvalLift {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (B : Set (FreeMonoid Γ)) (h : FreeSRAlgebra Γ S →ₐ[ℝ] V) :
    MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V :=
  MvPolynomial.aeval fun p ↦ partialEval B h (MvPolynomial.X (Sum.inr p))

/-- Internal partial evaluation `B • h : FS →ₐ[ℝ] FS` for an endomorphism `h : FS →ₐ[ℝ] FS`
(used for `x • θ` and `x • θ_B` in Section 4.1). -/
noncomputable def partialEvalFS {Γ S : Type*}
    (B : Set (FreeMonoid Γ)) (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S) :
    FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S := by
  classical
  exact MvPolynomial.aeval fun g ↦ match g with
    | Sum.inl w => h (MvPolynomial.X (Sum.inl w))
    | Sum.inr (w, s) =>
      if hB : ∃ x ∈ B, IsWordPrefix x w then
        let x := Classical.choose hB
        let z := FreeMonoid.ofList (w.toList.drop x.toList.length)
        MRAlgebra.act (R := ℝ) x (h (MvPolynomial.X (Sum.inr (z, s))))
      else
        MvPolynomial.X (Sum.inr (w, s))

private lemma unique_prefix_of_incomparable {Γ : Type*} {B : Set (FreeMonoid Γ)}
    (hB : PairwisePrefixIncomparable B) {x₁ x₂ w : FreeMonoid Γ}
    (hx₁ : x₁ ∈ B) (hp₁ : IsWordPrefix x₁ w) (hx₂ : x₂ ∈ B) (hp₂ : IsWordPrefix x₂ w) :
    x₁ = x₂ := by
  rw [pairwisePrefixIncomparable_iff] at hB
  rcases isWordPrefix_total_of_prefix hp₁ hp₂ with h | h
  · exact hB x₁ hx₁ x₂ hx₂ h
  · exact (hB x₂ hx₂ x₁ hx₁ h).symm

/-- Value of `partialEvalW B h` on `w • ε`. -/
@[simp] theorem partialEvalW_X_inl {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (B : Set (FreeMonoid Γ))
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V) (w : FreeMonoid Γ) :
    partialEvalW B h (MvPolynomial.X (Sum.inl w)) = h (MvPolynomial.X (Sum.inl w)) := by
  simp [partialEvalW]

/-- Value of `partialEvalW B h` on `(x * z) • s` when `x ∈ B` and `B` is prefix-incomparable. -/
theorem partialEvalW_X_inr_of_mem {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)} (hB : PairwisePrefixIncomparable B)
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V)
    {x : FreeMonoid Γ} (hx : x ∈ B) (z : FreeMonoid Γ) (s : S) :
    partialEvalW B h (MvPolynomial.X (Sum.inr (x * z, s))) =
      MRAlgebra.act (R := ℝ) x (h (MvPolynomial.X (Sum.inr (z, s)))) := by
  classical
  have hex : ∃ u ∈ B, IsWordPrefix u (x * z) := ⟨x, hx, isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩⟩
  simp only [partialEvalW, MvPolynomial.aeval_X, hex, ↓reduceDIte]
  rw [unique_prefix_of_incomparable hB (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
    hx (isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩),
    show FreeMonoid.ofList ((x * z).toList.drop x.toList.length) = z from
      FreeMonoid.toListEquiv.injective (by simp [FreeMonoid.toList_mul])]

/-- Value of `partialEvalW B h` on `w • s` when `w` has no prefix in `B`. -/
theorem partialEvalW_X_inr_of_not_prefix {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)}
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] MvPolynomial (FreeMonoid Γ × S) V)
    {w : FreeMonoid Γ} (hw : ∀ x ∈ B, ¬ IsWordPrefix x w) (s : S) :
    partialEvalW B h (MvPolynomial.X (Sum.inr (w, s))) = MvPolynomial.X (w, s) := by
  classical
  simp [partialEvalW, show ¬ ∃ x ∈ B, IsWordPrefix x w from fun ⟨x, hx, hp⟩ ↦ hw x hx hp]

/-- Value of `partialEval B h` on `w • ε`. -/
@[simp] theorem partialEval_X_inl {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (B : Set (FreeMonoid Γ))
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] V) (w : FreeMonoid Γ) :
    partialEval B h (MvPolynomial.X (Sum.inl w)) =
      MvPolynomial.C (h (MvPolynomial.X (Sum.inl w))) := by
  simp [partialEval]

/-- Value of `partialEval B h` on `(x * z) • s` for `x ∈ B` and `B` prefix-incomparable. -/
theorem partialEval_X_inr_of_mem {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)}
    (hB : PairwisePrefixIncomparable B) (h : FreeSRAlgebra Γ S →ₐ[ℝ] V)
    {x : FreeMonoid Γ} (hx : x ∈ B) (z : FreeMonoid Γ) (s : S) :
    partialEval B h (MvPolynomial.X (Sum.inr (x * z, s))) =
      MvPolynomial.C (MRAlgebra.act (R := ℝ) x (h (MvPolynomial.X (Sum.inr (z, s))))) := by
  unfold partialEval; rw [partialEvalW_X_inr_of_mem hB _ hx z s]
  exact mvPolyActHom_C x (h (MvPolynomial.X (Sum.inr (z, s))))

/-- Value of `partialEval B h` on `w • s` when `w` has no prefix in `B`. -/
theorem partialEval_X_inr_of_not_prefix {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)} (h : FreeSRAlgebra Γ S →ₐ[ℝ] V)
    {w : FreeMonoid Γ} (hw : ∀ x ∈ B, ¬ IsWordPrefix x w) (s : S) :
    partialEval B h (MvPolynomial.X (Sum.inr (w, s))) = MvPolynomial.X (w, s) :=
  partialEvalW_X_inr_of_not_prefix _ hw s

/-- Value of `partialEvalFS B h` on `w • ε`. -/
@[simp] theorem partialEvalFS_X_inl {Γ S : Type*} (B : Set (FreeMonoid Γ))
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S) (w : FreeMonoid Γ) :
    partialEvalFS B h (MvPolynomial.X (Sum.inl w)) = h (MvPolynomial.X (Sum.inl w)) := by
  simp [partialEvalFS]

/-- Value of `partialEvalFS B h` on `(x * z) • s` for `x ∈ B` and `B` prefix-incomparable. -/
theorem partialEvalFS_X_inr_of_mem {Γ S : Type*} {B : Set (FreeMonoid Γ)}
    (hB : PairwisePrefixIncomparable B) (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    {x : FreeMonoid Γ} (hx : x ∈ B) (z : FreeMonoid Γ) (s : S) :
    partialEvalFS B h (MvPolynomial.X (Sum.inr (x * z, s))) =
      MRAlgebra.act (R := ℝ) x (h (MvPolynomial.X (Sum.inr (z, s)))) := by
  classical
  have hex : ∃ u ∈ B, IsWordPrefix u (x * z) := ⟨x, hx, isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩⟩
  simp only [partialEvalFS, MvPolynomial.aeval_X, hex, ↓reduceDIte]
  rw [unique_prefix_of_incomparable hB (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
    hx (isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩),
    show FreeMonoid.ofList ((x * z).toList.drop x.toList.length) = z from
      FreeMonoid.toListEquiv.injective (by simp [FreeMonoid.toList_mul])]

/-- Value of `partialEvalFS B h` on `w • s` when `w` has no prefix in `B`. -/
theorem partialEvalFS_X_inr_of_not_prefix {Γ S : Type*} {B : Set (FreeMonoid Γ)}
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    {w : FreeMonoid Γ} (hw : ∀ x ∈ B, ¬ IsWordPrefix x w) (s : S) :
    partialEvalFS B h (MvPolynomial.X (Sum.inr (w, s))) = MvPolynomial.X (Sum.inr (w, s)) := by
  classical
  simp [partialEvalFS, show ¬ ∃ x ∈ B, IsWordPrefix x w from fun ⟨x, hx, hp⟩ ↦ hw x hx hp]

/-- **Lemma `lem:cdprops` (i) (`main.tex:382`)**:
If `A` and `B` are pairwise prefix-incomparable sets of strings, then so is `AB`, and
`(AB) • h = A • (B • h)`. -/
theorem lem_cdprops_i {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    {A B : Set (FreeMonoid Γ)}
    (hA : PairwisePrefixIncomparable A) (hB : PairwisePrefixIncomparable B)
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] V) :
    PairwisePrefixIncomparable { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } ∧
      partialEval { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } h = partialEvalW A (partialEval B h) := by
  have hAB : PairwisePrefixIncomparable { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } := hA.mul hB
  refine ⟨hAB, MvPolynomial.algHom_ext ?_⟩
  rintro (w | ⟨w, s⟩)
  · simp
  · by_cases hu : ∃ u ∈ A, IsWordPrefix u w
    · rcases hu with ⟨u, huA, hpref⟩; obtain ⟨w', rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
      rw [partialEvalW_X_inr_of_mem hA _ huA w' s]
      by_cases hv : ∃ v ∈ B, IsWordPrefix v w'
      · rcases hv with ⟨v, hvB, hpref'⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref'
        rw [partialEval_X_inr_of_mem hB h hvB z s, ← mul_assoc,
          partialEval_X_inr_of_mem hAB h ⟨u, huA, v, hvB, rfl⟩ z s]
        change MvPolynomial.C (MRAlgebra.act (R := ℝ) (u * v) _) =
          mvPolyActHom u (MvPolynomial.C (MRAlgebra.act (R := ℝ) v _))
        rw [mvPolyActHom_C, map_mul]; rfl
      · have hnotB : ∀ v ∈ B, ¬ IsWordPrefix v w' := fun v hvB hp ↦ hv ⟨v, hvB, hp⟩
        have hnotAB : ∀ x ∈ { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v }, ¬ IsWordPrefix x (u * w') := by
          rintro _ ⟨u', hu'A, v', hv'B, rfl⟩ hp
          obtain rfl : u' = u := unique_prefix_of_incomparable hA hu'A
            (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨v', rfl⟩) hp) huA
            (isWordPrefix_iff_exists_mul.mpr ⟨w', rfl⟩)
          exact hnotB v' hv'B ((isWordPrefix_mul_left_iff u' v' w').mp hp)
        rw [partialEval_X_inr_of_not_prefix h hnotB s,
          partialEval_X_inr_of_not_prefix h hnotAB s]
        exact (mvPolyActHom_X u w' s).symm
    · have hnotA : ∀ u ∈ A, ¬ IsWordPrefix u w := fun u huA hp ↦ hu ⟨u, huA, hp⟩
      have hnotAB : ∀ x ∈ { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v }, ¬ IsWordPrefix x w := by
        rintro _ ⟨u, huA, v, _, rfl⟩ hp
        exact hnotA u huA (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨v, rfl⟩) hp)
      rw [partialEval_X_inr_of_not_prefix h hnotAB s, partialEvalW_X_inr_of_not_prefix _ hnotA s]

/-- Internal version of Lemma `lem:cdprops` (i) for endomorphisms of `FS` fixing `Σ* · ε`
(or arbitrary `h : FS →ₐ[ℝ] FS` on singletons): `(x * y) • h = x • (y • h)`. -/
theorem partialEvalFS_mul_singleton {Γ S : Type*} (x y : FreeMonoid Γ)
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S) :
    partialEvalFS {x * y} h = partialEvalFS {x} (partialEvalFS {y} h) := by
  apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
  · simp
  · by_cases hx : IsWordPrefix x w
    · obtain ⟨w', rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
      rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) _ rfl w' s]
      by_cases hy : IsWordPrefix y w'
      · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hy
        rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton y) h rfl z s,
          ← mul_assoc,
          partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton (x * y)) h rfl z s,
          map_mul]; rfl
      · have hnoty : ∀ v ∈ ({y} : Set (FreeMonoid Γ)), ¬ IsWordPrefix v w' := fun v hv ↦
          (Set.mem_singleton_iff.mp hv) ▸ hy
        have hnotxy : ∀ v ∈ ({x * y} : Set (FreeMonoid Γ)), ¬ IsWordPrefix v (x * w') :=
          fun v hv hp ↦
            hy ((isWordPrefix_mul_left_iff x y w').mp ((Set.mem_singleton_iff.mp hv) ▸ hp))
        rw [partialEvalFS_X_inr_of_not_prefix h hnoty s,
          partialEvalFS_X_inr_of_not_prefix h hnotxy s, freeSR_act_X_inr]
    · have hnotx : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := fun u hu ↦
        (Set.mem_singleton_iff.mp hu) ▸ hx
      have hnotxy : ∀ u ∈ ({x * y} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := fun u hu hp ↦
        hx (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨y, rfl⟩)
          ((Set.mem_singleton_iff.mp hu) ▸ hp))
      rw [partialEvalFS_X_inr_of_not_prefix h hnotxy s, partialEvalFS_X_inr_of_not_prefix _ hnotx s]

/-- **Lemma `lem:cdprops` (ii) (`main.tex:384`, repaired)**:
If `f : FS →ₐ[ℝ] FS` fixes `Σ* · ε` pointwise and `g : FS →ₐ[ℝ] V` satisfies
`g (x • (w • ε)) = x • g (w • ε)` for all `w ∈ Σ*` (which holds automatically when `g` is a
`(Σ*, ℝ)`-algebra morphism or fixes `Σ* · ε`), then `(x • g) ∘ (x • f) = x • (g ∘ f)`. -/
theorem lem_cdprops_ii {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (x : FreeMonoid Γ)
    (f : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S) (g : FreeSRAlgebra Γ S →ₐ[ℝ] V)
    (hf_eps : ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    (hg_eps : ∀ w : FreeMonoid Γ,
      g (MvPolynomial.X (Sum.inl (x * w))) =
        MRAlgebra.act (R := ℝ) x (g (MvPolynomial.X (Sum.inl w)))) :
    (partialEval {x} g).comp (partialEvalFS {x} f) = partialEval {x} (g.comp f) := by
  have hcomm : (partialEval {x} g).comp (MRAlgebra.act (R := ℝ) x) =
      ((polyC Γ S V).comp (MRAlgebra.act (R := ℝ) x)).comp g := by
    apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
    · simp [hg_eps w]
    · simp only [AlgHom.coe_comp, Function.comp_apply, freeSR_act_X_inr, polyC_apply]
      rw [partialEval_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) g rfl w s]
  apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
  · simp [hf_eps w]
  · by_cases hx : IsWordPrefix x w
    · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) f rfl z s,
        partialEval_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) (g.comp f) rfl z s]
      exact DFunLike.congr_fun hcomm (f (MvPolynomial.X (Sum.inr (z, s))))
    · have hnot : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := fun u hu ↦
        (Set.mem_singleton_iff.mp hu) ▸ hx
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [partialEvalFS_X_inr_of_not_prefix f hnot s, partialEval_X_inr_of_not_prefix g hnot s,
        partialEval_X_inr_of_not_prefix (g.comp f) hnot s]

/-- Internal version of Lemma `lem:cdprops` (ii) for endomorphisms `f, g : FS →ₐ[ℝ] FS` both
fixing `Σ* · ε` pointwise: `(x • g) ∘ (x • f) = x • (g ∘ f)`. -/
theorem partialEvalFS_comp_singleton {Γ S : Type*} (x : FreeMonoid Γ)
    (f g : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hf_eps : ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    (hg_eps : ∀ w : FreeMonoid Γ, g (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w)) :
    (partialEvalFS {x} g).comp (partialEvalFS {x} f) = partialEvalFS {x} (g.comp f) := by
  have hcomm : (partialEvalFS {x} g).comp (MRAlgebra.act (R := ℝ) x) =
      (MRAlgebra.act (R := ℝ) x).comp g := by
    apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
    · simp [hg_eps]
    · simp only [AlgHom.coe_comp, Function.comp_apply, freeSR_act_X_inr]
      rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) g rfl w s]
  apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
  · simp [hf_eps w]
  · by_cases hx : IsWordPrefix x w
    · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) f rfl z s,
        partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton x) (g.comp f) rfl z s]
      exact DFunLike.congr_fun hcomm (f (MvPolynomial.X (Sum.inr (z, s))))
    · have hnot : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := fun u hu ↦
        (Set.mem_singleton_iff.mp hu) ▸ hx
      simp only [AlgHom.coe_comp, Function.comp_apply]
      rw [partialEvalFS_X_inr_of_not_prefix f hnot s, partialEvalFS_X_inr_of_not_prefix g hnot s,
        partialEvalFS_X_inr_of_not_prefix (g.comp f) hnot s]

/-- **Counterexample for the non-equivariant `FS →ₐ[ℝ] V` formulation of Lemma `lem:cdprops` (ii)
(`main.tex:384`)**: without assuming `g (x • (w • ε)) = x • g (w • ε)`, there exist
`f : FS →ₐ[ℝ] FS` fixing `ℝ[Σ* · ε]` pointwise and `g : FS →ₐ[ℝ] ℝ` such that
`(x • g) ∘ (x • f) ≠ x • (g ∘ f)` (whereas for `V`-fixing endomorphisms of `V[Σ* · S]`,
`lem_cdprops_endo_ii` holds unconditionally). -/
theorem lem_cdprops_ii_counterexample :
    ∃ (x : FreeMonoid (Fin 1))
      (f : FreeSRAlgebra (Fin 1) (Fin 1) →ₐ[ℝ] FreeSRAlgebra (Fin 1) (Fin 1))
      (g : FreeSRAlgebra (Fin 1) (Fin 1) →ₐ[ℝ] ℝ),
      (∀ w : FreeMonoid (Fin 1), f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w)) ∧
      (partialEval {x} g).comp (partialEvalFS {x} f) ≠ partialEval {x} (g.comp f) := by
  classical
  let a : FreeMonoid (Fin 1) := FreeMonoid.of 0
  let f : FreeSRAlgebra (Fin 1) (Fin 1) →ₐ[ℝ] FreeSRAlgebra (Fin 1) (Fin 1) :=
    MvPolynomial.aeval (Sum.elim (fun w ↦ MvPolynomial.X (Sum.inl w))
      fun _ ↦ MvPolynomial.X (Sum.inl 1))
  let g : FreeSRAlgebra (Fin 1) (Fin 1) →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval (Sum.elim (fun w ↦ if w = 1 then 0 else 1) fun _ ↦ 0)
  refine ⟨a, f, g, fun w ↦ by simp [f], fun heq ↦ ?_⟩
  have hval := DFunLike.congr_fun heq (MvPolynomial.X (Sum.inr (a, 0)))
  have h1 : (partialEvalFS {a} f) (MvPolynomial.X (Sum.inr (a, 0))) =
      MvPolynomial.X (Sum.inl a) := by
    rw [show (MvPolynomial.X (Sum.inr (a, (0 : Fin 1))) : FreeSRAlgebra (Fin 1) (Fin 1)) =
      MvPolynomial.X (Sum.inr (a * 1, 0)) by rw [mul_one],
      partialEvalFS_X_inr_of_mem (pairwisePrefixIncomparable_singleton a) f rfl 1 0]; simp [f]
  have hlhs : ((partialEval {a} g).comp (partialEvalFS {a} f)) (MvPolynomial.X (Sum.inr (a, 0))) =
      MvPolynomial.C (1 : ℝ) := by
    simp [AlgHom.coe_comp, h1, g, show a ≠ 1 from FreeMonoid.of_ne_one 0]
  have hrhs : partialEval {a} (g.comp f) (MvPolynomial.X (Sum.inr (a, 0))) =
      MvPolynomial.C (0 : ℝ) := by
    rw [show (MvPolynomial.X (Sum.inr (a, (0 : Fin 1))) : FreeSRAlgebra (Fin 1) (Fin 1)) =
      MvPolynomial.X (Sum.inr (a * 1, 0)) by rw [mul_one],
      partialEval_X_inr_of_mem (pairwisePrefixIncomparable_singleton a) (g.comp f) rfl 1 0]
    simp [f, g]
  rw [hlhs, hrhs] at hval; exact one_ne_zero (MvPolynomial.C_injective _ _ hval)

/-- Predicate asserting that every `S`-indeterminate appearing in `p ∈ FS` has word outside `A`. -/
def varsOutsideTree {Γ S : Type*} (A : FiniteTree Γ) (p : FreeSRAlgebra Γ S) : Prop :=
  ∀ w : FreeMonoid Γ, ∀ s : S, Sum.inr (w, s) ∈ p.vars → w ∉ A.carrier

private lemma algHom_eq_of_eq_on_vars {σ R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (f g : MvPolynomial σ R →ₐ[R] A) {p : MvPolynomial σ R}
    (h : ∀ x ∈ p.vars, f (MvPolynomial.X x) = g (MvPolynomial.X x)) : f p = g p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, AlgHom.commutes]
  congr 1; simp only [Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_congr rfl fun x hx ↦ congrArg (· ^ d x) (h x (by_contra fun hnot ↦
    Finsupp.mem_support_iff.mp hx (MvPolynomial.mem_support_notMem_vars_zero hd hnot)))

/-- **Lemma `lem:cdprops` (iii) (`main.tex:386`)**:
If `f : FS → V` is a `(Σ*, ℝ)`-algebra morphism and `A` is a finite tree, then `C ∘ f` and
`∂A • f` agree on every `p ∈ ℝ[Σ* · ε, (Σ* \ A) · S]`. -/
theorem lem_cdprops_iii {Γ S V : Type*} [Fintype Γ] [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (f : MRAlgHom (FreeMonoid Γ) ℝ (FreeSRAlgebra Γ S) V)
    (A : FiniteTree Γ) {p : FreeSRAlgebra Γ S} (hp : varsOutsideTree A p) :
    MvPolynomial.C (f p) = partialEval (A.boundary : Set (FreeMonoid Γ)) f.toAlgHom p := by
  classical
  refine algHom_eq_of_eq_on_vars ((polyC Γ S V).comp f.toAlgHom) _ ?_
  rintro (w | ⟨w, s⟩) hg
  · simp
  · obtain ⟨x, hxB, hxw⟩ := A.exists_boundary_prefix_of_notMem (hp w s hg)
    obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxw
    rw [partialEval_X_inr_of_mem A.boundary_prefix_incomparable f.toAlgHom
      (Finset.mem_coe.mpr hxB) z s]
    simp only [AlgHom.coe_comp, Function.comp_apply, polyC_apply, MRAlgHom.coe_toAlgHom]
    have hact : (MvPolynomial.X (Sum.inr (x * z, s)) : FreeSRAlgebra Γ S) =
        MRAlgebra.act (R := ℝ) x (MvPolynomial.X (Sum.inr (z, s))) := by rw [freeSR_act_X_inr]
    rw [hact, f.map_act]

private lemma algHom_eq_on_disjoint_prefix_sets {Γ S W : Type*} [CommSemiring W] [Algebra ℝ W]
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) (φ ψ : FreeSRAlgebra Γ S →ₐ[ℝ] W)
    (heps : ∀ w : FreeMonoid Γ, φ (MvPolynomial.X (Sum.inl w)) = ψ (MvPolynomial.X (Sum.inl w)))
    (hA_case : ∀ u ∈ A, ∀ (z : FreeMonoid Γ) (s : S), (∀ v ∈ B, ¬ IsWordPrefix v (u * z)) →
      φ (MvPolynomial.X (Sum.inr (u * z, s))) = ψ (MvPolynomial.X (Sum.inr (u * z, s))))
    (hB_case : ∀ v ∈ B, ∀ (z : FreeMonoid Γ) (s : S), (∀ u ∈ A, ¬ IsWordPrefix u (v * z)) →
      φ (MvPolynomial.X (Sum.inr (v * z, s))) = ψ (MvPolynomial.X (Sum.inr (v * z, s))))
    (hneither : ∀ (w : FreeMonoid Γ) (s : S),
      (∀ u ∈ A, ¬ IsWordPrefix u w) → (∀ v ∈ B, ¬ IsWordPrefix v w) →
      φ (MvPolynomial.X (Sum.inr (w, s))) = ψ (MvPolynomial.X (Sum.inr (w, s)))) : φ = ψ := by
  apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
  · exact heps w
  · by_cases hu : ∃ u ∈ A, IsWordPrefix u w
    · rcases hu with ⟨u, huA, hpref⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
      exact hA_case u huA z s fun v hvB hp ↦ Set.disjoint_left.mp hdisj huA
        ((unique_prefix_of_incomparable hAB (Or.inl huA)
          (isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩) (Or.inr hvB) hp) ▸ hvB)
    · have hnotA : ∀ u ∈ A, ¬ IsWordPrefix u w := fun u huA hp ↦ hu ⟨u, huA, hp⟩
      by_cases hv : ∃ v ∈ B, IsWordPrefix v w
      · rcases hv with ⟨v, hvB, hpref⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
        exact hB_case v hvB z s hnotA
      · exact hneither w s hnotA fun v hvB hp ↦ hv ⟨v, hvB, hp⟩

private lemma partialEvalFS_fix_of_disjoint {Γ S : Type*}
    (g : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hg_eps : ∀ w : FreeMonoid Γ, g (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B) (hAB : PairwisePrefixIncomparable (A ∪ B))
    {u : FreeMonoid Γ} (huA : u ∈ A) (p : FreeSRAlgebra Γ S) :
    partialEvalFS B g (MRAlgebra.act (R := ℝ) u p) = MRAlgebra.act (R := ℝ) u p := by
  change ((partialEvalFS B g).comp (MRAlgebra.act (R := ℝ) u)) p = (MRAlgebra.act (R := ℝ) u) p
  congr 1; apply MvPolynomial.algHom_ext; rintro (w | ⟨w, s⟩)
  · simp [hg_eps]
  · simp only [AlgHom.coe_comp, Function.comp_apply, freeSR_act_X_inr]
    exact partialEvalFS_X_inr_of_not_prefix g (fun v hvB hp ↦ Set.disjoint_left.mp hdisj huA
      ((unique_prefix_of_incomparable hAB (Or.inl huA)
        (isWordPrefix_iff_exists_mul.mpr ⟨w, rfl⟩) (Or.inr hvB) hp) ▸ hvB)) s

/-- **Lemma `lem:cdprops` (iv) (`main.tex:388`)**:
If `f, g : FS →ₐ[ℝ] V` agree on `Σ* · ε`, and `A, B ⊆ Σ*` are disjoint with `A ∪ B` pairwise
prefix-incomparable, then `(A • f) ∘ (B • g) = (B • g) ∘ (A • f)` (via `partialEvalLift`), and
when `f = g` both equal `(A ∪ B) • f`. -/
theorem lem_cdprops_iv {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (f g : FreeSRAlgebra Γ S →ₐ[ℝ] V)
    (hfg : ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = g (MvPolynomial.X (Sum.inl w)))
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) :
    ((partialEvalLift A f).restrictScalars ℝ).comp (partialEval B g) =
      ((partialEvalLift B g).restrictScalars ℝ).comp (partialEval A f) := by
  have hA := hAB.mono Set.subset_union_left; have hB := hAB.mono Set.subset_union_right
  refine algHom_eq_on_disjoint_prefix_sets hdisj hAB _ _ (fun w ↦ by simp [partialEvalLift, hfg w])
    (fun u huA z s hnotB ↦ ?_) (fun v hvB z s hnotA ↦ ?_) (fun w s hnotA hnotB ↦ ?_) <;>
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply]
  · rw [partialEval_X_inr_of_not_prefix g hnotB s, partialEval_X_inr_of_mem hA f huA z s]
    simp [partialEvalLift, partialEval_X_inr_of_mem hA f huA z s]
  · rw [partialEval_X_inr_of_mem hB g hvB z s, partialEval_X_inr_of_not_prefix f hnotA s]
    simp [partialEvalLift, partialEval_X_inr_of_mem hB g hvB z s]
  · rw [partialEval_X_inr_of_not_prefix g hnotB s, partialEval_X_inr_of_not_prefix f hnotA s]
    simp [partialEvalLift, partialEval_X_inr_of_not_prefix f hnotA s,
      partialEval_X_inr_of_not_prefix g hnotB s]

/-- Second part of **Lemma `lem:cdprops` (iv) (`main.tex:388`)**: when `f = g`,
`(A • f) ∘ (B • f) = (A ∪ B) • f`. -/
theorem lem_cdprops_iv_union {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (f : FreeSRAlgebra Γ S →ₐ[ℝ] V)
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) :
    ((partialEvalLift A f).restrictScalars ℝ).comp (partialEval B f) =
      partialEval (A ∪ B) f := by
  have hA := hAB.mono Set.subset_union_left; have hB := hAB.mono Set.subset_union_right
  refine algHom_eq_on_disjoint_prefix_sets hdisj hAB _ _ (fun _ ↦ by simp [partialEvalLift])
    (fun u huA z s hnotB ↦ ?_) (fun v hvB z s _ ↦ ?_) (fun w s hnotA hnotB ↦ ?_) <;>
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply]
  · rw [partialEval_X_inr_of_not_prefix f hnotB s, partialEval_X_inr_of_mem hAB f (Or.inl huA) z s]
    simp [partialEvalLift, partialEval_X_inr_of_mem hA f huA z s]
  · rw [partialEval_X_inr_of_mem hB f hvB z s, partialEval_X_inr_of_mem hAB f (Or.inr hvB) z s]
    simp [partialEvalLift]
  · rw [partialEval_X_inr_of_not_prefix f hnotB s,
      partialEval_X_inr_of_not_prefix f (fun x hx ↦ Or.elim hx (hnotA x) (hnotB x)) s]
    simp [partialEvalLift, partialEval_X_inr_of_not_prefix f hnotA s]

/-- Internal version of Lemma `lem:cdprops` (iv) for endomorphisms `f, g : FS →ₐ[ℝ] FS` that both
fix `Σ* · ε` pointwise: `(A • f) ∘ (B • g) = (B • g) ∘ (A • f)`. -/
theorem partialEvalFS_comm {Γ S : Type*}
    (f g : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hf_eps : ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    (hg_eps : ∀ w : FreeMonoid Γ, g (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) :
    (partialEvalFS A f).comp (partialEvalFS B g) =
      (partialEvalFS B g).comp (partialEvalFS A f) := by
  have hA := hAB.mono Set.subset_union_left; have hB := hAB.mono Set.subset_union_right
  have hBA : PairwisePrefixIncomparable (B ∪ A) := by simpa [Set.union_comm] using hAB
  refine algHom_eq_on_disjoint_prefix_sets hdisj hAB _ _ (fun _ ↦ by simp [hf_eps, hg_eps])
    (fun u huA z s hnotB ↦ ?_) (fun v hvB z s hnotA ↦ ?_) (fun w s hnotA hnotB ↦ ?_) <;>
    simp only [AlgHom.coe_comp, Function.comp_apply]
  · rw [partialEvalFS_X_inr_of_not_prefix g hnotB s, partialEvalFS_X_inr_of_mem hA f huA z s,
      partialEvalFS_fix_of_disjoint g hg_eps hdisj hAB huA]
  · rw [partialEvalFS_X_inr_of_mem hB g hvB z s, partialEvalFS_X_inr_of_not_prefix f hnotA s,
      partialEvalFS_X_inr_of_mem hB g hvB z s,
      partialEvalFS_fix_of_disjoint f hf_eps hdisj.symm hBA hvB]
  · rw [partialEvalFS_X_inr_of_not_prefix g hnotB s, partialEvalFS_X_inr_of_not_prefix f hnotA s,
      partialEvalFS_X_inr_of_not_prefix g hnotB s]

/-- Internal union rule: for `f : FS →ₐ[ℝ] FS` fixing `Σ* · ε`, disjoint `A, B` with `A ∪ B`
prefix-incomparable, `(A • f) ∘ (B • f) = (A ∪ B) • f`. -/
theorem partialEvalFS_union {Γ S : Type*}
    (f : FreeSRAlgebra Γ S →ₐ[ℝ] FreeSRAlgebra Γ S)
    (hf_eps : ∀ w : FreeMonoid Γ, f (MvPolynomial.X (Sum.inl w)) = MvPolynomial.X (Sum.inl w))
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) :
    (partialEvalFS A f).comp (partialEvalFS B f) = partialEvalFS (A ∪ B) f := by
  have hA := hAB.mono Set.subset_union_left; have hB := hAB.mono Set.subset_union_right
  have hBA : PairwisePrefixIncomparable (B ∪ A) := by simpa [Set.union_comm] using hAB
  refine algHom_eq_on_disjoint_prefix_sets hdisj hAB _ _ (fun _ ↦ by simp [hf_eps])
    (fun u huA z s hnotB ↦ ?_) (fun v hvB z s _ ↦ ?_) (fun w s hnotA hnotB ↦ ?_) <;>
    simp only [AlgHom.coe_comp, Function.comp_apply]
  · rw [partialEvalFS_X_inr_of_not_prefix f hnotB s, partialEvalFS_X_inr_of_mem hA f huA z s,
      partialEvalFS_X_inr_of_mem hAB f (Or.inl huA) z s]
  · rw [partialEvalFS_X_inr_of_mem hB f hvB z s, partialEvalFS_X_inr_of_mem hAB f (Or.inr hvB) z s,
      partialEvalFS_fix_of_disjoint f hf_eps hdisj.symm hBA hvB]
  · rw [partialEvalFS_X_inr_of_not_prefix f hnotB s, partialEvalFS_X_inr_of_not_prefix f hnotA s,
      partialEvalFS_X_inr_of_not_prefix f (fun x hx ↦ Or.elim hx (hnotA x) (hnotB x)) s]

/-! ## Partial Evaluation on `V`-Fixing Endomorphisms of `V[Σ* · S]` -/

/-- Partial evaluation `B • h : V[Σ* · S] →ₐ[V] V[Σ* · S]` on a `V`-fixing endomorphism `h`
of `V[Σ* · S]` for a pairwise prefix-incomparable set `B ⊆ Σ*`. -/
noncomputable def partialEvalEndo {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (B : Set (FreeMonoid Γ))
    (h : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V) :
    MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V := by
  classical
  exact MvPolynomial.aeval fun p : FreeMonoid Γ × S ↦
    if hB : ∃ x ∈ B, IsWordPrefix x p.1 then
      let x := Classical.choose hB
      mvPolyActHom x (h (MvPolynomial.X (FreeMonoid.ofList (p.1.toList.drop x.toList.length), p.2)))
    else MvPolynomial.X p

/-- Value of `partialEvalEndo B h` on `(x * z, s)` when `x ∈ B` and `B` is prefix-incomparable. -/
theorem partialEvalEndo_X_of_mem {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)} (hB : PairwisePrefixIncomparable B)
    (h : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    {x : FreeMonoid Γ} (hx : x ∈ B) (z : FreeMonoid Γ) (s : S) :
    partialEvalEndo B h (MvPolynomial.X (x * z, s)) =
      mvPolyActHom x (h (MvPolynomial.X (z, s))) := by
  classical
  have hex : ∃ u ∈ B, IsWordPrefix u (x * z) := ⟨x, hx, isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩⟩
  simp only [partialEvalEndo, MvPolynomial.aeval_X, hex, ↓reduceDIte]
  rw [unique_prefix_of_incomparable hB (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
    hx (isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩),
    show FreeMonoid.ofList ((x * z).toList.drop x.toList.length) = z from
      FreeMonoid.toListEquiv.injective (by simp [FreeMonoid.toList_mul])]

/-- Value of `partialEvalEndo B h` on `(w, s)` when `w` has no prefix in `B`. -/
theorem partialEvalEndo_X_of_not_prefix {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)}
    (h : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    {w : FreeMonoid Γ} (hw : ∀ x ∈ B, ¬ IsWordPrefix x w) (s : S) :
    partialEvalEndo B h (MvPolynomial.X (w, s)) = MvPolynomial.X (w, s) := by
  classical
  simp [partialEvalEndo, show ¬ ∃ x ∈ B, IsWordPrefix x w from fun ⟨x, hx, hp⟩ ↦ hw x hx hp]

private lemma partialEvalEndo_singleton_mvPolyActHom {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (x : FreeMonoid Γ)
    (g : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V) :
    ((partialEvalEndo {x} g).restrictScalars ℝ).comp (mvPolyActHom x) =
      (mvPolyActHom x).comp (g.restrictScalars ℝ) := by
  apply AlgHom.ext; intro p; induction p using MvPolynomial.induction_on with
  | C v => simp
  | add p q hp hq =>
    simp only [AlgHom.coe_comp, Function.comp_apply, map_add,
      AlgHom.coe_restrictScalars'] at hp hq ⊢; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with ⟨w, s⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars', map_mul,
      mvPolyActHom_X] at hp ⊢
    rw [hp, partialEvalEndo_X_of_mem (pairwisePrefixIncomparable_singleton x) g rfl w s]

/-- **Lemma `lem:cdprops` (i) on `V`-fixing endomorphisms**: `(AB) • h = A • (B • h)`. -/
theorem lem_cdprops_endo_i {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {A B : Set (FreeMonoid Γ)}
    (hA : PairwisePrefixIncomparable A) (hB : PairwisePrefixIncomparable B)
    (h : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V) :
    PairwisePrefixIncomparable { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } ∧
      partialEvalEndo { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } h =
        partialEvalEndo A (partialEvalEndo B h) := by
  have hAB : PairwisePrefixIncomparable { w | ∃ u ∈ A, ∃ v ∈ B, w = u * v } := hA.mul hB
  refine ⟨hAB, MvPolynomial.algHom_ext fun ⟨w, s⟩ ↦ ?_⟩
  by_cases hu : ∃ u ∈ A, IsWordPrefix u w
  · rcases hu with ⟨u, huA, hpref⟩; obtain ⟨w', rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
    rw [partialEvalEndo_X_of_mem hA _ huA w' s]
    by_cases hv : ∃ v ∈ B, IsWordPrefix v w'
    · rcases hv with ⟨v, hvB, hpref'⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref'
      rw [partialEvalEndo_X_of_mem hB h hvB z s, ← mul_assoc,
        partialEvalEndo_X_of_mem hAB h ⟨u, huA, v, hvB, rfl⟩ z s]
      exact DFunLike.congr_fun (map_mul (MRAlgebra.act (M := FreeMonoid Γ) (R := ℝ)
        (V := MvPolynomial (FreeMonoid Γ × S) V)) u v) _
    · have hnotB : ∀ v ∈ B, ¬ IsWordPrefix v w' := fun v hvB hp ↦ hv ⟨v, hvB, hp⟩
      rw [partialEvalEndo_X_of_not_prefix h hnotB s, partialEvalEndo_X_of_not_prefix h (by
        rintro _ ⟨u', hu'A, v', hv'B, rfl⟩ hp
        obtain rfl : u' = u := unique_prefix_of_incomparable hA hu'A
          (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨v', rfl⟩) hp) huA
          (isWordPrefix_iff_exists_mul.mpr ⟨w', rfl⟩)
        exact hnotB v' hv'B ((isWordPrefix_mul_left_iff u' v' w').mp hp)) s, mvPolyActHom_X]
  · have hnotA : ∀ u ∈ A, ¬ IsWordPrefix u w := fun u huA hp ↦ hu ⟨u, huA, hp⟩
    rw [partialEvalEndo_X_of_not_prefix h (by
      rintro _ ⟨u, huA, v, _, rfl⟩ hp
      exact hnotA u huA (isWordPrefix_trans (isWordPrefix_iff_exists_mul.mpr ⟨v, rfl⟩) hp)) s,
      partialEvalEndo_X_of_not_prefix _ hnotA s]

/-- **Lemma `lem:cdprops` (ii) on arbitrary `V`-fixing endomorphisms of `V[Σ* · S]`**:
for all `f, g : V[Σ* · S] →ₐ[V] V[Σ* · S]`, `(x • g) ∘ (x • f) = x • (g ∘ f)` unconditionally. -/
theorem lem_cdprops_endo_ii {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] (x : FreeMonoid Γ)
    (f g : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V) :
    (partialEvalEndo {x} g).comp (partialEvalEndo {x} f) = partialEvalEndo {x} (g.comp f) := by
  apply MvPolynomial.algHom_ext; rintro ⟨w, s⟩
  by_cases hx : IsWordPrefix x w
  · obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hx
    simp only [AlgHom.coe_comp, Function.comp_apply]
    rw [partialEvalEndo_X_of_mem (pairwisePrefixIncomparable_singleton x) f rfl z s,
      partialEvalEndo_X_of_mem (pairwisePrefixIncomparable_singleton x) (g.comp f) rfl z s]
    exact DFunLike.congr_fun
      (partialEvalEndo_singleton_mvPolyActHom x g) (f (MvPolynomial.X (z, s)))
  · have hnot : ∀ u ∈ ({x} : Set (FreeMonoid Γ)), ¬ IsWordPrefix u w := fun u hu ↦
      (Set.mem_singleton_iff.mp hu) ▸ hx
    simp only [AlgHom.coe_comp, Function.comp_apply, partialEvalEndo_X_of_not_prefix f hnot s,
      partialEvalEndo_X_of_not_prefix g hnot s, partialEvalEndo_X_of_not_prefix (g.comp f) hnot s]

/-- **Lemma `lem:cdprops` (iii) on equivariant `V`-fixing endomorphisms of `V[Σ* · S]`**:
if `f (X (x * w, s)) = x • f (X (w, s))` for all `x, w, s`, then `f` and `∂A • f` agree on
`V[(Σ* \ A) · S]`. -/
theorem lem_cdprops_endo_iii {Γ S V : Type*} [Fintype Γ] [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (f : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    (hf : ∀ (x w : FreeMonoid Γ) (s : S),
      f (MvPolynomial.X (x * w, s)) = mvPolyActHom x (f (MvPolynomial.X (w, s))))
    (A : FiniteTree Γ) {p : MvPolynomial (FreeMonoid Γ × S) V}
    (hp : ∀ (w : FreeMonoid Γ) (s : S), (w, s) ∈ p.vars → w ∉ A.carrier) :
    f p = partialEvalEndo (A.boundary : Set (FreeMonoid Γ)) f p := by
  refine algHom_eq_of_eq_on_vars f (partialEvalEndo (A.boundary : Set (FreeMonoid Γ)) f)
    fun ⟨w, s⟩ hws ↦ ?_
  obtain ⟨x, hxB, hxw⟩ := A.exists_boundary_prefix_of_notMem (hp w s hws)
  obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hxw
  rw [partialEvalEndo_X_of_mem A.boundary_prefix_incomparable f (Finset.mem_coe.mpr hxB) z s, hf]

private lemma partialEvalEndo_fix_of_disjoint {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (g : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) {u : FreeMonoid Γ} (huA : u ∈ A)
    (q : MvPolynomial (FreeMonoid Γ × S) V) :
    partialEvalEndo B g (mvPolyActHom u q) = mvPolyActHom u q := by
  induction q using MvPolynomial.induction_on with
  | C v => simp
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p₁ k h₁ =>
    rcases k with ⟨w', s'⟩; simp only [map_mul, mvPolyActHom_X] at h₁ ⊢
    rw [h₁, partialEvalEndo_X_of_not_prefix g (fun v hvB hp ↦ Set.disjoint_left.mp hdisj huA
      ((unique_prefix_of_incomparable hAB (Or.inl huA)
        (isWordPrefix_iff_exists_mul.mpr ⟨w', rfl⟩) (Or.inr hvB) hp) ▸ hvB)) s']

private lemma algHomV_disj_ext {Γ S V : Type*} [CommRing V]
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B) (hAB : PairwisePrefixIncomparable (A ∪ B))
    (φ ψ : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    (hA : ∀ u ∈ A, ∀ z s, (∀ v ∈ B, ¬ IsWordPrefix v (u * z)) →
      φ (MvPolynomial.X (u * z, s)) = ψ (MvPolynomial.X (u * z, s)))
    (hB : ∀ v ∈ B, ∀ z s, (∀ u ∈ A, ¬ IsWordPrefix u (v * z)) →
      φ (MvPolynomial.X (v * z, s)) = ψ (MvPolynomial.X (v * z, s)))
    (hN : ∀ w s, (∀ u ∈ A, ¬ IsWordPrefix u w) → (∀ v ∈ B, ¬ IsWordPrefix v w) →
      φ (MvPolynomial.X (w, s)) = ψ (MvPolynomial.X (w, s))) : φ = ψ := by
  apply MvPolynomial.algHom_ext; rintro ⟨w, s⟩
  by_cases hu : ∃ u ∈ A, IsWordPrefix u w
  · rcases hu with ⟨u, huA, hp⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hp
    exact hA u huA z s fun v hvB hp' ↦ Set.disjoint_left.mp hdisj huA
      ((unique_prefix_of_incomparable hAB (Or.inl huA)
        (isWordPrefix_iff_exists_mul.mpr ⟨z, rfl⟩) (Or.inr hvB) hp') ▸ hvB)
  · have hnotA : ∀ u ∈ A, ¬ IsWordPrefix u w := fun u huA hp ↦ hu ⟨u, huA, hp⟩
    by_cases hv : ∃ v ∈ B, IsWordPrefix v w
    · rcases hv with ⟨v, hvB, hp⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hp
      exact hB v hvB z s hnotA
    · exact hN w s hnotA fun v hvB hp ↦ hv ⟨v, hvB, hp⟩

/-- **Lemma `lem:cdprops` (iv) on arbitrary `V`-fixing endomorphisms of `V[Σ* · S]`**:
`(A • f) ∘ (B • g) = (B • g) ∘ (A • f)` unconditionally. -/
theorem lem_cdprops_endo_iv {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (f g : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) :
    (partialEvalEndo A f).comp (partialEvalEndo B g) =
      (partialEvalEndo B g).comp (partialEvalEndo A f) := by
  have hA := hAB.mono Set.subset_union_left; have hB := hAB.mono Set.subset_union_right
  have hBA : PairwisePrefixIncomparable (B ∪ A) := by simpa [Set.union_comm] using hAB
  refine algHomV_disj_ext hdisj hAB _ _ (fun u huA z s hnotB ↦ ?_) (fun v hvB z s hnotA ↦ ?_)
    (fun w s hnotA hnotB ↦ ?_) <;> simp only [AlgHom.coe_comp, Function.comp_apply]
  · rw [partialEvalEndo_X_of_not_prefix g hnotB s, partialEvalEndo_X_of_mem hA f huA z s,
      partialEvalEndo_fix_of_disjoint g hdisj hAB huA]
  · rw [partialEvalEndo_X_of_mem hB g hvB z s, partialEvalEndo_X_of_not_prefix f hnotA s,
      partialEvalEndo_X_of_mem hB g hvB z s, partialEvalEndo_fix_of_disjoint f hdisj.symm hBA hvB]
  · rw [partialEvalEndo_X_of_not_prefix g hnotB s, partialEvalEndo_X_of_not_prefix f hnotA s,
      partialEvalEndo_X_of_not_prefix g hnotB s]

/-- Second part of **Lemma `lem:cdprops` (iv) on `V`-fixing endomorphisms**:
`(A • f) ∘ (B • f) = (A ∪ B) • f`. -/
theorem lem_cdprops_endo_iv_union {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V]
    (f : MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V)
    {A B : Set (FreeMonoid Γ)} (hdisj : Disjoint A B)
    (hAB : PairwisePrefixIncomparable (A ∪ B)) :
    (partialEvalEndo A f).comp (partialEvalEndo B f) = partialEvalEndo (A ∪ B) f := by
  have hA := hAB.mono Set.subset_union_left; have hB := hAB.mono Set.subset_union_right
  have hBA : PairwisePrefixIncomparable (B ∪ A) := by simpa [Set.union_comm] using hAB
  refine algHomV_disj_ext hdisj hAB _ _ (fun u huA z s hnotB ↦ ?_) (fun v hvB z s _ ↦ ?_)
    (fun w s hnotA hnotB ↦ ?_) <;> simp only [AlgHom.coe_comp, Function.comp_apply]
  · rw [partialEvalEndo_X_of_not_prefix f hnotB s, partialEvalEndo_X_of_mem hA f huA z s,
      partialEvalEndo_X_of_mem hAB f (Or.inl huA) z s]
  · rw [partialEvalEndo_X_of_mem hB f hvB z s, partialEvalEndo_X_of_mem hAB f (Or.inr hvB) z s,
      partialEvalEndo_fix_of_disjoint f hdisj.symm hBA hvB]
  · rw [partialEvalEndo_X_of_not_prefix f hnotB s, partialEvalEndo_X_of_not_prefix f hnotA s,
      partialEvalEndo_X_of_not_prefix f (fun x hx ↦ Or.elim hx (hnotA x) (hnotB x)) s]

/-- Lift `h : FS →ₐ[ℝ] V` to a `V`-fixing endomorphism of `V[Σ* · S]` on `Σ* · S`. -/
noncomputable def liftVAlgHom {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] V) :
    MvPolynomial (FreeMonoid Γ × S) V →ₐ[V] MvPolynomial (FreeMonoid Γ × S) V :=
  MvPolynomial.aeval fun p ↦ MvPolynomial.C (h (MvPolynomial.X (Sum.inr p)))

/-- Bridge: `partialEvalEndo B (liftVAlgHom h)` coincides with `partialEvalLift B h`. -/
theorem partialEvalEndo_liftVAlgHom {Γ S V : Type*} [CommRing V] [Algebra ℝ V]
    [MRAlgebra (FreeMonoid Γ) ℝ V] {B : Set (FreeMonoid Γ)} (hB : PairwisePrefixIncomparable B)
    (h : FreeSRAlgebra Γ S →ₐ[ℝ] V) : partialEvalEndo B (liftVAlgHom h) = partialEvalLift B h := by
  apply MvPolynomial.algHom_ext; rintro ⟨w, s⟩
  by_cases hx : ∃ x ∈ B, IsWordPrefix x w
  · rcases hx with ⟨x, hxB, hpref⟩; obtain ⟨z, rfl⟩ := isWordPrefix_iff_exists_mul.mp hpref
    rw [partialEvalEndo_X_of_mem hB _ hxB z s]
    simp [partialEvalLift, partialEval_X_inr_of_mem hB h hxB z s, liftVAlgHom]
  · have hnot : ∀ x ∈ B, ¬ IsWordPrefix x w := fun x hxB hp ↦ hx ⟨x, hxB, hp⟩
    rw [partialEvalEndo_X_of_not_prefix _ hnot s]
    simp [partialEvalLift, partialEval_X_inr_of_not_prefix h hnot s]

end Papers.arxiv_2507_10980
