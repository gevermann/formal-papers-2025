module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Jonsson,
   "Differential Geometry on Pointwise Affine Spaces", arXiv:2509.06748,
   https://arxiv.org/abs/2509.06748. Original paper copyright (c) 2025 Dan Jonsson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Affine Actions, Translation Spaces, and Pointwise Affine Spaces

Formalization of Sections 2 and 3, together with the four-point torsor identity from Section 5,
of Dan Jonsson, *Differential Geometry on Pointwise Affine Spaces* (`arXiv:2509.06748`).

## Main declarations (in `Papers.arxiv_2509_06748.Affine.Pointwise`)

* `IsAffineAction`, `isAffineAction_iff`, `isAffineAction_iff_existsUnique`: unbundled affine action
  predicate and its equivalence with simple transitivity.
* `AffineAction`, `AffineAction.applyPerm`, `AffineAction.existsUnique_applyPerm`: bundled
  Berger-style affine actions of a $K$-vector space $V$ on a point type $A$.
* `AffineAction.TranslationSpace`, `AffineAction.translationOfVec`,
  `AffineAction.TranslationSpace.actPerm`, `AffineAction.translationBetween`,
  `AffineAction.toAddTorsor`: the translation space $\vec{V} = \mathfrak{a}(V)$ linearly
  isomorphic to $V$, its additive torsor action on $A$, and Weyl's axioms.
* `vsub_sub_vsub_eq`, `AffineAction.translationBetween_sub_translationBetween`: four-point
  difference commutation identity in general additive torsors and affine action translation spaces.
* `canonicalAffineAction`, `AffineAction.pointVectorEquiv`, `PointInterval`,
  `PointInterval.translation`: canonical self-action of $V$ on itself, point-based vectorization
  $\mathfrak{v}(p) : A \simeq V$, and directed point intervals.
* `PointwiseAffineSpace`, `PointwiseAffineSpace.toAffineAction`,
  `PointwiseAffineSpace.toAffineAction_range_eq`, `PointwiseAffineSpace.ofAffineAction`,
  `PointwiseAffineSpace.step`, `PointwiseAffineSpace.transition`, `PointwiseAffineSpace.canonical`,
  `PointwiseAffineSpace.ofConstFrame`: pointwise affine spaces, step map $p + \overline{u}$,
  transition automorphisms $p^{-1} \circ q$, and flat models.
* `PointwiseAffineSpace.IsAffineFlat`, `PointwiseAffineSpace.isAffineFlat_iff_step_step_vsub`,
  `PointwiseAffineSpace.isAffineFlat_iff_frame_step_sub`,
  `PointwiseAffineSpace.isAffineFlat_iff_transition_step_sub`: affine flatness and its
  characterizations via second-order steps, frame differences, and transition differences.
* `NormedPointwiseAffineSpace`, `NormedPointwiseAffineSpace.toPointwiseAffineSpace`,
  `NormedPointwiseAffineSpace.ctransition`, `NormedPointwiseAffineSpace.canonical`,
  `PointwiseAffineSpace.toNormed`: continuous linear frame structure for normed and
  finite-dimensional pointwise affine spaces.

## Source correspondence

* Section 2 (`sec:Fundamental-notionss2`, `arXiv:2509.06748`):
  * Definition `\label{d1}`: `IsAffineAction`, `isAffineAction_iff`, `AffineAction`,
    `AffineAction.applyPerm`.
  * Simple transitivity equivalence (lines 317–321): `isAffineAction_iff_existsUnique`,
    `AffineAction.existsUnique_applyPerm`.
  * Translation space and Proposition 2.3 (lines 327–360): `AffineAction.TranslationSpace`,
    `AffineAction.instAddCommGroupTranslationSpace`,
    `AffineAction.instModuleTranslationSpace`, `AffineAction.translationOfVec`.
  * Equations `\ref{eq:21}`, `\ref{eq:22-1}`, `\ref{eq:23}`, `\ref{eq:23-1}`, `\ref{eq:23-2}`:
    `AffineAction.TranslationSpace.actPerm_zero`, `AffineAction.TranslationSpace.actPerm_add`,
    `AffineAction.TranslationSpace.actPerm_add_comm`, `AffineAction.translationBetween`,
    `AffineAction.actPerm_translationBetween`, `AffineAction.translationBetween_self`,
    `AffineAction.translationBetween_add_translationBetween`, `AffineAction.toAddTorsor`.
  * Canonical self-action $\mathfrak{ci}_V$, vectorization $\mathfrak{v}(p)$, and intervals
    (lines 395–428): `canonicalAffineAction`, `canonicalAffineAction_translationBetween`,
    `AffineAction.pointVectorEquiv`, `PointInterval`, `PointInterval.translation`.
* Section 3 (lines 429–520):
  * Pointwise affine spaces and bridge to affine actions: `PointwiseAffineSpace`,
    `PointwiseAffineSpace.toAffineAction`, `PointwiseAffineSpace.toAffineAction_range_eq`,
    `PointwiseAffineSpace.ofAffineAction`, `PointwiseAffineSpace.step`,
    `PointwiseAffineSpace.transition`, `PointwiseAffineSpace.canonical`,
    `PointwiseAffineSpace.ofConstFrame`.
  * Affine flatness, Proposition `\label{p8}`, and Corollary `\label{cor:c8}`
    (`\ref{eq:conn-0}`, `\ref{eq:conn-1}`): `PointwiseAffineSpace.IsAffineFlat`,
    `PointwiseAffineSpace.isAffineFlat_iff_step_step_vsub`,
    `PointwiseAffineSpace.isAffineFlat_iff_frame_step_sub`,
    `PointwiseAffineSpace.isAffineFlat_iff_transition_step_sub`.
  * Normed frames for Banach-space calculus: `NormedPointwiseAffineSpace`,
    `NormedPointwiseAffineSpace.toPointwiseAffineSpace`, `NormedPointwiseAffineSpace.ctransition`,
    `NormedPointwiseAffineSpace.canonical`, `PointwiseAffineSpace.toNormed`.
* Section 5, Lemma `\label{lem:l18}` (`\ref{eq:perm}`): `vsub_sub_vsub_eq`,
  `AffineAction.translationBetween_sub_translationBetween`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_06748.Affine.Pointwise

section UnbundledAffineAction

variable {V A : Type*} [AddCommGroup V]

/-- A homomorphism from the additive group of `V` into the permutation group of `A` is an affine
action if it is injective and acts transitively on `A`. -/
def IsAffineAction (a : V →+ Additive (Equiv.Perm A)) : Prop :=
  Function.Injective a ∧ ∀ p q : A, ∃ v : V, (Additive.toMul (a v)) p = q

@[grind =]
theorem isAffineAction_iff (a : V →+ Additive (Equiv.Perm A)) :
    IsAffineAction a ↔
      Function.Injective a ∧ ∀ p q : A, ∃ v : V, (Additive.toMul (a v)) p = q :=
  Iff.rfl

/-- Since the additive group of `V` is abelian, an additive-to-permutation homomorphism into
`Equiv.Perm A` on a nonempty point type `A` is an affine action if and only if it acts simply
transitively on `A`. -/
theorem isAffineAction_iff_existsUnique [Nonempty A] (a : V →+ Additive (Equiv.Perm A)) :
    IsAffineAction a ↔ ∀ p q : A, ∃! v : V, (Additive.toMul (a v)) p = q := by
  constructor
  · rintro ⟨hinj, htrans⟩ p q
    obtain ⟨v, hv⟩ := htrans p q
    refine ⟨v, hv, fun w hw ↦ hinj ?_⟩
    apply Additive.toMul.injective
    ext x
    obtain ⟨u, hu⟩ := htrans p x
    have hwu :
        Additive.toMul (a w) (Additive.toMul (a u) p) =
          Additive.toMul (a u) (Additive.toMul (a w) p) := by
      have hcomm : a (w + u) = a (u + w) := by rw [add_comm]
      simpa [toMul_add, Equiv.Perm.mul_apply] using
        congrArg (fun f ↦ (Additive.toMul f) p) hcomm
    have hvu :
        Additive.toMul (a v) (Additive.toMul (a u) p) =
          Additive.toMul (a u) (Additive.toMul (a v) p) := by
      have hcomm : a (v + u) = a (u + v) := by rw [add_comm]
      simpa [toMul_add, Equiv.Perm.mul_apply] using
        congrArg (fun f ↦ (Additive.toMul f) p) hcomm
    calc
      (Additive.toMul (a w)) x = (Additive.toMul (a w)) ((Additive.toMul (a u)) p) := by rw [hu]
      _ = (Additive.toMul (a u)) ((Additive.toMul (a w)) p) := hwu
      _ = (Additive.toMul (a u)) q := by rw [hw]
      _ = (Additive.toMul (a u)) ((Additive.toMul (a v)) p) := by rw [hv]
      _ = (Additive.toMul (a v)) ((Additive.toMul (a u)) p) := hvu.symm
      _ = (Additive.toMul (a v)) x := by rw [hu]
  · intro huniq
    refine ⟨fun u v huv ↦ ?_, fun p q ↦ (huniq p q).exists⟩
    obtain ⟨p⟩ := ‹Nonempty A›
    refine (huniq p ((Additive.toMul (a u)) p)).unique rfl ?_
    simp [huv]

end UnbundledAffineAction

section BundledAffineAction

/-- A Berger-style affine action of a `K`-vector space `V` on a point type `A`: an injective
homomorphism from `(V, +)` into `Equiv.Perm A` acting transitively on `A`. -/
@[ext]
structure AffineAction (K V A : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The underlying additive group homomorphism from `V` to permutations of `A`. -/
  toAddMonoidHom : V →+ Additive (Equiv.Perm A)
  /-- Faithfulness: distinct vectors act by distinct permutations. -/
  injective : Function.Injective toAddMonoidHom
  /-- Transitivity: any point can be mapped to any other point. -/
  transitive : ∀ p q : A, ∃ v : V, (Additive.toMul (toAddMonoidHom v)) p = q

namespace AffineAction

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The permutation of `A` associated with a vector `v : V` under the affine action `α`. -/
def applyPerm (α : AffineAction K V A) (v : V) : Equiv.Perm A :=
  Additive.toMul (α.toAddMonoidHom v)

/-- Definitional unfolding lemma for `AffineAction.applyPerm`. -/
theorem applyPerm_def (α : AffineAction K V A) (v : V) :
    α.applyPerm v = Additive.toMul (α.toAddMonoidHom v) :=
  rfl

@[simp]
theorem applyPerm_zero (α : AffineAction K V A) : α.applyPerm 0 = 1 := by
  simp [applyPerm]

@[simp]
theorem applyPerm_add (α : AffineAction K V A) (u v : V) :
    α.applyPerm (u + v) = α.applyPerm u * α.applyPerm v := by
  simp [applyPerm]

@[simp]
theorem applyPerm_neg (α : AffineAction K V A) (v : V) :
    α.applyPerm (-v) = (α.applyPerm v)⁻¹ := by
  simp [applyPerm]

@[simp]
theorem applyPerm_sub (α : AffineAction K V A) (u v : V) :
    α.applyPerm (u - v) = α.applyPerm u / α.applyPerm v := by
  simp [applyPerm]

@[simp]
theorem applyPerm_injective (α : AffineAction K V A) : Function.Injective α.applyPerm :=
  fun _ _ h ↦ α.injective (Additive.toMul.injective h)

@[simp]
theorem applyPerm_inj (α : AffineAction K V A) {u v : V} :
    α.applyPerm u = α.applyPerm v ↔ u = v :=
  α.applyPerm_injective.eq_iff

@[simp]
theorem isAffineAction_toAddMonoidHom (α : AffineAction K V A) :
    IsAffineAction α.toAddMonoidHom :=
  ⟨α.injective, α.transitive⟩

/-- An affine action on a nonempty point type `A` acts simply transitively. -/
theorem existsUnique_applyPerm [Nonempty A] (α : AffineAction K V A) (p q : A) :
    ∃! v : V, α.applyPerm v p = q :=
  (isAffineAction_iff_existsUnique α.toAddMonoidHom).mp α.isAffineAction_toAddMonoidHom p q

/-! ### Translation space $\vec{V}$ and torsor action on $A$ -/

/-- The translation space $\vec{V} = \mathfrak{a}(V)$ of an affine action `α`, realized as the
range subgroup in `Additive (Equiv.Perm A)`. -/
def TranslationSpace (α : AffineAction K V A) : Type _ :=
  α.toAddMonoidHom.range

/-- Extensionality for translations in `α.TranslationSpace` via their underlying element of
`Additive (Equiv.Perm A)`. -/
@[ext]
theorem translationSpace_ext {α : AffineAction K V A} {t₁ t₂ : α.TranslationSpace}
    (h : t₁.1 = t₂.1) : t₁ = t₂ :=
  Subtype.ext h

/-- Additive commutative group structure on `α.TranslationSpace`, inherited from `Equiv.Perm A`
with commutativity induced from `V`. -/
instance instAddCommGroupTranslationSpace (α : AffineAction K V A) :
    AddCommGroup α.TranslationSpace where
  add t₁ t₂ := ⟨t₁.1 + t₂.1, α.toAddMonoidHom.range.add_mem t₁.2 t₂.2⟩
  add_assoc t₁ t₂ t₃ := Subtype.ext (add_assoc t₁.1 t₂.1 t₃.1)
  zero := ⟨0, α.toAddMonoidHom.range.zero_mem⟩
  zero_add t := Subtype.ext (zero_add t.1)
  add_zero t := Subtype.ext (add_zero t.1)
  neg t := ⟨-t.1, α.toAddMonoidHom.range.neg_mem t.2⟩
  sub t₁ t₂ := ⟨t₁.1 - t₂.1, α.toAddMonoidHom.range.sub_mem t₁.2 t₂.2⟩
  sub_eq_add_neg t₁ t₂ := Subtype.ext (sub_eq_add_neg t₁.1 t₂.1)
  nsmul n t := ⟨n • t.1, α.toAddMonoidHom.range.nsmul_mem t.2 n⟩
  nsmul_zero t := Subtype.ext (zero_nsmul t.1)
  nsmul_succ n t := Subtype.ext (succ_nsmul t.1 n)
  zsmul n t := ⟨n • t.1, α.toAddMonoidHom.range.zsmul_mem t.2 n⟩
  zsmul_zero' t := Subtype.ext (zero_zsmul t.1)
  zsmul_succ' n t := Subtype.ext (SubNegMonoid.zsmul_succ' n t.1)
  zsmul_neg' n t := Subtype.ext (SubNegMonoid.zsmul_neg' n t.1)
  neg_add_cancel t := Subtype.ext (neg_add_cancel t.1)
  add_comm t₁ t₂ := by
    obtain ⟨v₁, hv₁⟩ := t₁.2
    obtain ⟨v₂, hv₂⟩ := t₂.2
    apply Subtype.ext
    change t₁.1 + t₂.1 = t₂.1 + t₁.1
    rw [← hv₁, ← hv₂, ← map_add, ← map_add, add_comm]

@[simp]
theorem TranslationSpace.val_zero (α : AffineAction K V A) :
    (0 : α.TranslationSpace).1 = 0 :=
  rfl

@[simp]
theorem TranslationSpace.val_add (α : AffineAction K V A) (t₁ t₂ : α.TranslationSpace) :
    (t₁ + t₂).1 = t₁.1 + t₂.1 :=
  rfl

@[simp]
theorem TranslationSpace.val_neg (α : AffineAction K V A) (t : α.TranslationSpace) :
    (-t).1 = -t.1 :=
  rfl

@[simp]
theorem TranslationSpace.val_sub (α : AffineAction K V A) (t₁ t₂ : α.TranslationSpace) :
    (t₁ - t₂).1 = t₁.1 - t₂.1 :=
  rfl

/-- Additive group isomorphism between `V` and the translation space `α.TranslationSpace`. -/
noncomputable def translationAddEquiv (α : AffineAction K V A) :
    V ≃+ α.TranslationSpace :=
  AddEquiv.ofBijective
    ({ toFun := fun v ↦ ⟨α.toAddMonoidHom v, v, rfl⟩
       map_zero' := by apply translationSpace_ext; exact map_zero α.toAddMonoidHom
       map_add' := fun u v ↦ by apply translationSpace_ext; exact map_add α.toAddMonoidHom u v } :
      V →+ α.TranslationSpace)
    ⟨fun _ _ h ↦ α.injective (congrArg Subtype.val h),
     fun ⟨_, v, hv⟩ ↦ ⟨v, translationSpace_ext hv⟩⟩

/-- Scalar multiplication on `α.TranslationSpace` transported from `V` via `α`, sending
`α(v) ↦ α(c • v)`. -/
noncomputable instance instModuleTranslationSpace (α : AffineAction K V A) :
    Module K α.TranslationSpace :=
  (translationAddEquiv α).symm.module K

/-- Linear isomorphism between the ground space `V` and the translation space
`α.TranslationSpace`. -/
noncomputable def translationOfVec (α : AffineAction K V A) : V ≃ₗ[K] α.TranslationSpace :=
  { translationAddEquiv α with
    map_smul' := fun c v ↦ by
      change (translationAddEquiv α) (c • v) =
        (translationAddEquiv α) (c • (translationAddEquiv α).symm ((translationAddEquiv α) v))
      rw [AddEquiv.symm_apply_apply] }

/-- Definitional unfolding lemma for `AffineAction.translationOfVec`. -/
theorem translationOfVec_def (α : AffineAction K V A) :
    α.translationOfVec.toAddEquiv = translationAddEquiv α :=
  rfl

@[simp]
theorem coe_translationOfVec (α : AffineAction K V A) (v : V) :
    (α.translationOfVec v).1 = α.toAddMonoidHom v :=
  rfl

@[simp]
theorem toAddMonoidHom_translationOfVec_symm (α : AffineAction K V A) (t : α.TranslationSpace) :
    α.toAddMonoidHom (α.translationOfVec.symm t) = t.1 :=
  congrArg Subtype.val (α.translationOfVec.apply_symm_apply t)

/-- If the ground space `V` is finite-dimensional over `K`, so is `α.TranslationSpace`. -/
noncomputable instance instFiniteDimensionalTranslationSpace [FiniteDimensional K V]
    (α : AffineAction K V A) : FiniteDimensional K α.TranslationSpace :=
  α.translationOfVec.finiteDimensional

/-- The underlying permutation on `A` of a translation `t : α.TranslationSpace`. -/
def TranslationSpace.actPerm {α : AffineAction K V A} (t : α.TranslationSpace) : Equiv.Perm A :=
  Additive.toMul t.1

/-- Definitional unfolding lemma for `TranslationSpace.actPerm`. -/
theorem TranslationSpace.actPerm_def {α : AffineAction K V A} (t : α.TranslationSpace) :
    t.actPerm = Additive.toMul t.1 :=
  rfl

@[simp]
theorem actPerm_translationOfVec (α : AffineAction K V A) (v : V) :
    (α.translationOfVec v).actPerm = α.applyPerm v :=
  rfl

@[simp]
theorem applyPerm_translationOfVec_symm (α : AffineAction K V A) (t : α.TranslationSpace) :
    α.applyPerm (α.translationOfVec.symm t) = t.actPerm := by
  simp [applyPerm, TranslationSpace.actPerm]

/-- Scalar multiplication on `α.TranslationSpace` sends `α(v)` to `α(c • v)`. -/
theorem TranslationSpace.smul_def (α : AffineAction K V A) (c : K) (t : α.TranslationSpace) :
    c • t = α.translationOfVec (c • α.translationOfVec.symm t) :=
  rfl

@[simp]
theorem TranslationSpace.val_smul (α : AffineAction K V A) (c : K) (t : α.TranslationSpace) :
    (c • t).1 = α.toAddMonoidHom (c • α.translationOfVec.symm t) :=
  rfl

@[simp]
theorem TranslationSpace.actPerm_smul (α : AffineAction K V A) (c : K) (t : α.TranslationSpace) :
    (c • t).actPerm = α.applyPerm (c • α.translationOfVec.symm t) :=
  rfl

@[simp]
theorem TranslationSpace.actPerm_zero (α : AffineAction K V A) (p : A) :
    (0 : α.TranslationSpace).actPerm p = p :=
  rfl

/-- Translation addition corresponds to composition of permutations on `A`. -/
theorem TranslationSpace.actPerm_add (α : AffineAction K V A) (t₁ t₂ : α.TranslationSpace)
    (p : A) : (t₁ + t₂).actPerm p = t₁.actPerm (t₂.actPerm p) :=
  rfl

/-- Translation addition commutes when acting on a point of `A`. -/
theorem TranslationSpace.actPerm_add_comm (α : AffineAction K V A) (t₁ t₂ : α.TranslationSpace)
    (p : A) : (t₁ + t₂).actPerm p = t₂.actPerm (t₁.actPerm p) := by
  rw [add_comm, TranslationSpace.actPerm_add]

/-- Any two translations in `α.TranslationSpace` commute as permutations of `A`. -/
theorem TranslationSpace.actPerm_comm (α : AffineAction K V A) (t₁ t₂ : α.TranslationSpace)
    (p : A) : t₁.actPerm (t₂.actPerm p) = t₂.actPerm (t₁.actPerm p) := by
  rw [← TranslationSpace.actPerm_add, TranslationSpace.actPerm_add_comm]

/-- Two translations in `α.TranslationSpace` are equal if they agree at a single point `p`. -/
theorem TranslationSpace.actPerm_right_cancel {α : AffineAction K V A}
    {t₁ t₂ : α.TranslationSpace} (p : A) (h : t₁.actPerm p = t₂.actPerm p) : t₁ = t₂ := by
  have : Nonempty A := ⟨p⟩
  apply α.translationOfVec.symm.injective
  refine (α.existsUnique_applyPerm p (t₁.actPerm p)).unique ?_ ?_
  · simp
  · simp [h]

/-- The unique translation in `α.TranslationSpace` sending `p` to `q` (denoted $q \leftarrow p$).
-/
noncomputable def translationBetween (α : AffineAction K V A) (q p : A) : α.TranslationSpace :=
  α.translationOfVec (Classical.choose (α.transitive p q))

/-- Characterization of `translationBetween`: `α.translationBetween q p = t` if and only if
`t.actPerm p = q`. -/
theorem translationBetween_eq_iff (α : AffineAction K V A) (q p : A) (t : α.TranslationSpace) :
    α.translationBetween q p = t ↔ t.actPerm p = q := by
  constructor
  · rintro rfl
    exact Classical.choose_spec (α.transitive p q)
  · intro ht
    apply TranslationSpace.actPerm_right_cancel p
    rw [ht]
    exact Classical.choose_spec (α.transitive p q)

@[simp]
theorem actPerm_translationBetween (α : AffineAction K V A) (q p : A) :
    (α.translationBetween q p).actPerm p = q :=
  Classical.choose_spec (α.transitive p q)

@[simp]
theorem translationBetween_self (α : AffineAction K V A) (p : A) :
    α.translationBetween p p = 0 :=
  (α.translationBetween_eq_iff p p 0).mpr (TranslationSpace.actPerm_zero α p)

@[simp]
theorem translationBetween_add_translationBetween (α : AffineAction K V A) (r q p : A) :
    α.translationBetween r q + α.translationBetween q p = α.translationBetween r p := by
  symm
  rw [translationBetween_eq_iff, TranslationSpace.actPerm_add,
    actPerm_translationBetween, actPerm_translationBetween]

@[simp]
theorem translationBetween_actPerm_left (α : AffineAction K V A) (t : α.TranslationSpace)
    (p : A) : α.translationBetween (t.actPerm p) p = t :=
  (α.translationBetween_eq_iff (t.actPerm p) p t).mpr rfl

/-- Negating the translation `q ← p` yields the reverse translation `p ← q`. -/
theorem neg_translationBetween (α : AffineAction K V A) (q p : A) :
    -α.translationBetween q p = α.translationBetween p q :=
  neg_eq_of_add_eq_zero_left (by simp)

/-- The additive torsor structure on a nonempty point space `A` induced by an affine action `α`.
Declared as an explicit `noncomputable def` rather than a global instance because `AddTorsor`
carries the vector space as an `outParam`. -/
@[instance_reducible]
noncomputable def toAddTorsor [Nonempty A] (α : AffineAction K V A) :
    AddTorsor α.TranslationSpace A where
  vadd t p := t.actPerm p
  zero_vadd := TranslationSpace.actPerm_zero α
  add_vadd := TranslationSpace.actPerm_add α
  vsub q p := α.translationBetween q p
  vsub_vadd' := α.actPerm_translationBetween
  vadd_vsub' := α.translationBetween_actPerm_left

@[simp]
theorem toAddTorsor_vadd [Nonempty A] (α : AffineAction K V A) (t : α.TranslationSpace) (p : A) :
    @HVAdd.hVAdd α.TranslationSpace A A (@instHVAdd α.TranslationSpace A α.toAddTorsor.toVAdd)
      t p = t.actPerm p :=
  rfl

@[simp]
theorem toAddTorsor_vsub [Nonempty A] (α : AffineAction K V A) (q p : A) :
    @VSub.vsub α.TranslationSpace A α.toAddTorsor.toVSub q p = α.translationBetween q p :=
  rfl

end AffineAction

/-! ### Four-point commutation identity and point intervals -/

/-- Four-point difference commutation identity in an additive torsor over an abelian group:
`(p -ᵥ q) - (s -ᵥ r) = (p -ᵥ s) - (q -ᵥ r)`. -/
theorem vsub_sub_vsub_eq {VecV A : Type*} [AddCommGroup VecV] [AddTorsor VecV A]
    (p q r s : A) : (p -ᵥ q) - (s -ᵥ r) = (p -ᵥ s) - (q -ᵥ r) :=
  vsub_sub_vsub_comm p q s r

namespace AffineAction

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Four-point translation commutation identity for `AffineAction.translationBetween`:
`(p ← q) - (s ← r) = (p ← s) - (q ← r)`. -/
theorem translationBetween_sub_translationBetween (α : AffineAction K V A) (p q r s : A) :
    α.translationBetween p q - α.translationBetween s r =
      α.translationBetween p s - α.translationBetween q r := by
  have : Nonempty A := ⟨p⟩
  let _ := α.toAddTorsor
  exact vsub_sub_vsub_eq p q r s

end AffineAction

/-- A directed point interval `p ⋯ q` in `A`, represented as an ordered pair `(p, q)`. -/
abbrev PointInterval (A : Type*) := A × A

namespace PointInterval

/-- The translation vector sending the initial point `I.1` of a point interval `I` to its terminal
point `I.2`. -/
def translation {VecV A : Type*} [AddCommGroup VecV] [AddTorsor VecV A]
    (I : PointInterval A) : VecV :=
  I.2 -ᵥ I.1

/-- Definitional unfolding lemma for `PointInterval.translation`. -/
theorem translation_def {VecV A : Type*} [AddCommGroup VecV] [AddTorsor VecV A]
    (I : PointInterval A) : I.translation = I.2 -ᵥ I.1 :=
  rfl

@[simp]
theorem translation_mk {VecV A : Type*} [AddCommGroup VecV] [AddTorsor VecV A] (p q : A) :
    PointInterval.translation (VecV := VecV) (p, q) = q -ᵥ p :=
  rfl

@[simp]
theorem vadd_translation {VecV A : Type*} [AddCommGroup VecV] [AddTorsor VecV A]
    (I : PointInterval A) : (I.translation : VecV) +ᵥ I.1 = I.2 :=
  vsub_vadd I.2 I.1

end PointInterval

/-! ### Canonical self-action and point-based vectorization -/

section CanonicalAction

/-- The canonical affine self-action $\mathfrak{ci}_V$ of a `K`-vector space `V` on itself by left
translation `a ↦ (v ↦ a + v)`. -/
def canonicalAffineAction (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    AffineAction K V V where
  toAddMonoidHom :=
    { toFun := fun a ↦ Additive.ofMul (Equiv.addLeft a)
      map_zero' := by ext v; simp
      map_add' := fun a b ↦ by ext v; simp }
  injective := fun a b h ↦ by
    have h0 := congrArg (fun f ↦ (Additive.toMul f) (0 : V)) h
    simpa using h0
  transitive := fun p q ↦ ⟨q - p, by simp⟩

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Formula for `(canonicalAffineAction K V).applyPerm a` as `Equiv.addLeft a`. -/
theorem canonicalAffineAction_applyPerm_eq (a : V) :
    (canonicalAffineAction K V).applyPerm a = Equiv.addLeft a :=
  rfl

@[simp, grind =]
theorem canonicalAffineAction_applyPerm (a v : V) :
    (canonicalAffineAction K V).applyPerm a v = a + v :=
  rfl

/-- In the canonical affine self-action on `V`, the translation sending `v` to `u` corresponds to
`u - v`. -/
theorem canonicalAffineAction_translationBetween (u v : V) :
    (canonicalAffineAction K V).translationBetween u v =
      (canonicalAffineAction K V).translationOfVec (u - v) := by
  rw [AffineAction.translationBetween_eq_iff, AffineAction.actPerm_translationOfVec,
    canonicalAffineAction_applyPerm]
  exact sub_add_cancel u v

end

end CanonicalAction

section PointVectorization

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Point-based vectorization $\mathfrak{v}(p) : A \simeq V$ sending `q ↦ α⁻¹(p ← q)`. -/
noncomputable def AffineAction.pointVectorEquiv (α : AffineAction K V A) (p : A) : A ≃ V where
  toFun q := α.translationOfVec.symm (α.translationBetween p q)
  invFun v := α.applyPerm (-v) p
  left_inv q := by
    let v := α.translationOfVec.symm (α.translationBetween p q)
    have hv : α.translationOfVec v = α.translationBetween p q :=
      α.translationOfVec.apply_symm_apply _
    have hq : α.applyPerm v q = p := by
      rw [← α.actPerm_translationOfVec v, hv, α.actPerm_translationBetween]
    calc
      α.applyPerm (-v) p = α.applyPerm (-v) (α.applyPerm v q) := by rw [hq]
      _ = α.applyPerm (-v + v) q := by rw [α.applyPerm_add, Equiv.Perm.mul_apply]
      _ = q := by simp
  right_inv v := by
    have hp : (α.translationOfVec v).actPerm (α.applyPerm (-v) p) = p := by
      rw [α.actPerm_translationOfVec, ← Equiv.Perm.mul_apply, ← α.applyPerm_add, add_neg_cancel,
        α.applyPerm_zero, Equiv.Perm.one_apply]
    have htb : α.translationBetween p (α.applyPerm (-v) p) = α.translationOfVec v :=
      (α.translationBetween_eq_iff p (α.applyPerm (-v) p) (α.translationOfVec v)).mpr hp
    dsimp only
    rw [htb, LinearEquiv.symm_apply_apply]

/-- Formula for `α.pointVectorEquiv p q`. -/
theorem AffineAction.pointVectorEquiv_apply (α : AffineAction K V A) (p q : A) :
    α.pointVectorEquiv p q = α.translationOfVec.symm (α.translationBetween p q) :=
  rfl

@[simp]
theorem AffineAction.pointVectorEquiv_symm_apply (α : AffineAction K V A) (p : A) (v : V) :
    (α.pointVectorEquiv p).symm v = α.applyPerm (-v) p :=
  rfl

@[simp]
theorem AffineAction.pointVectorEquiv_self (α : AffineAction K V A) (p : A) :
    α.pointVectorEquiv p p = 0 := by
  simp [AffineAction.pointVectorEquiv]

@[simp]
theorem AffineAction.pointVectorEquiv_applyPerm (α : AffineAction K V A) (p q : A) (v : V) :
    α.pointVectorEquiv p (α.applyPerm v q) = α.pointVectorEquiv p q - v := by
  have h1 : α.translationBetween (α.applyPerm v q) q = α.translationOfVec v :=
    (α.translationBetween_eq_iff _ _ _).mpr rfl
  have h2 :
      α.translationBetween p (α.applyPerm v q) + α.translationOfVec v =
        α.translationBetween p q := by
    rw [← h1, α.translationBetween_add_translationBetween]
  have h3 :
      α.translationBetween p (α.applyPerm v q) =
        α.translationBetween p q - α.translationOfVec v :=
    eq_sub_of_add_eq h2
  simp [AffineAction.pointVectorEquiv, h3]

end PointVectorization

end BundledAffineAction

/-! ### Pointwise affine spaces and flatness characterizations -/

section Algebraic

/-- A pointwise affine space over `(K, V, VecV, A)`: a point-indexed family of `K`-linear
isomorphisms `frame p : V ≃ₗ[K] VecV` assigning a local affine frame at each point `p : A`. -/
@[ext]
structure PointwiseAffineSpace (K V VecV A : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A] where
  /-- The local `K`-linear identification `V ≃ₗ[K] VecV` at each point `p : A`. -/
  frame : A → (V ≃ₗ[K] VecV)

namespace PointwiseAffineSpace

section OfAffineAction

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Given a base affine action `α₀ : AffineAction K V A` on a nonempty type `A` and a family of
linear isomorphisms `f : A → (V ≃ₗ[K] α₀.TranslationSpace)`, construct the induced pointwise
affine space with respect to `α₀.toAddTorsor`. -/
noncomputable def ofAffineAction [Nonempty A] (α₀ : AffineAction K V A)
    (f : A → (V ≃ₗ[K] α₀.TranslationSpace)) :
    @PointwiseAffineSpace K V α₀.TranslationSpace A _ _ _ _ _ α₀.toAddTorsor :=
  @PointwiseAffineSpace.mk K V α₀.TranslationSpace A _ _ _ _ _ α₀.toAddTorsor f

@[simp]
theorem ofAffineAction_frame [Nonempty A] (α₀ : AffineAction K V A)
    (f : A → (V ≃ₗ[K] α₀.TranslationSpace)) (p : A) :
    (@PointwiseAffineSpace.frame K V α₀.TranslationSpace A _ _ _ _ _ α₀.toAddTorsor
      (ofAffineAction α₀ f)) p = f p :=
  rfl

end OfAffineAction

section General

variable {K V VecV A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VecV] [Module K VecV] [AddTorsor VecV A]

/-- The affine action of `V` on `A` induced by the local frame `S.frame p` at `p : A`. -/
def toAffineAction (S : PointwiseAffineSpace K V VecV A) (p : A) : AffineAction K V A where
  toAddMonoidHom :=
    { toFun := fun v ↦ Additive.ofMul (Equiv.constVAdd A (S.frame p v))
      map_zero' := by ext q; simp
      map_add' := fun u v ↦ by ext q; simp }
  injective := fun u v h ↦ by
    obtain ⟨q⟩ := (inferInstance : Nonempty A)
    have hq := congrArg (fun f ↦ (Additive.toMul f) q) h
    have huv : S.frame p u +ᵥ q = S.frame p v +ᵥ q := by simpa using hq
    exact (S.frame p).injective (vadd_right_cancel q huv)
  transitive := fun q₁ q₂ ↦
    ⟨(S.frame p).symm (q₂ -ᵥ q₁), by simp⟩

/-- Formula for `(S.toAffineAction p).applyPerm v` as `Equiv.constVAdd A (S.frame p v)`. -/
theorem toAffineAction_applyPerm_eq (S : PointwiseAffineSpace K V VecV A) (p : A) (v : V) :
    (S.toAffineAction p).applyPerm v = Equiv.constVAdd A (S.frame p v) :=
  rfl

@[simp, grind =]
theorem toAffineAction_applyPerm (S : PointwiseAffineSpace K V VecV A) (p : A) (v : V)
    (q : A) : (S.toAffineAction p).applyPerm v q = S.frame p v +ᵥ q :=
  rfl

/-- All pointwise affine actions `S.toAffineAction p` have the exact same translation subgroup in
`Additive (Equiv.Perm A)`. -/
theorem toAffineAction_range_eq (S : PointwiseAffineSpace K V VecV A) (p q : A) :
    (S.toAffineAction p).toAddMonoidHom.range = (S.toAffineAction q).toAddMonoidHom.range := by
  ext f
  simp only [AddMonoidHom.mem_range, toAffineAction, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(S.frame q).symm (S.frame p v), by simp⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(S.frame p).symm (S.frame q v), by simp⟩

/-- The pointwise affine step `p + \overline{u} := (S.frame p u) +ᵥ p`. -/
def step (S : PointwiseAffineSpace K V VecV A) (p : A) (u : V) : A :=
  S.frame p u +ᵥ p

/-- Definitional unfolding lemma for `PointwiseAffineSpace.step`. -/
theorem step_def (S : PointwiseAffineSpace K V VecV A) (p : A) (u : V) :
    S.step p u = S.frame p u +ᵥ p :=
  rfl

@[simp, grind =]
theorem step_zero (S : PointwiseAffineSpace K V VecV A) (p : A) : S.step p 0 = p := by
  simp [step]

@[simp, grind =]
theorem step_vsub_self (S : PointwiseAffineSpace K V VecV A) (p : A) (u : V) :
    S.step p u -ᵥ p = S.frame p u := by
  simp [step]

@[simp, grind =]
theorem step_symm_vsub (S : PointwiseAffineSpace K V VecV A) (p q : A) :
    S.step p ((S.frame p).symm (q -ᵥ p)) = q := by
  simp [step]

/-- The transition automorphism `p⁻¹ ∘ q : V ≃ₗ[K] V` between frames at `p` and `q`. -/
def transition (S : PointwiseAffineSpace K V VecV A) (p q : A) : V ≃ₗ[K] V :=
  (S.frame q).trans (S.frame p).symm

/-- Definitional unfolding lemma for `PointwiseAffineSpace.transition`. -/
theorem transition_def (S : PointwiseAffineSpace K V VecV A) (p q : A) :
    S.transition p q = (S.frame q).trans (S.frame p).symm :=
  rfl

@[simp, grind =]
theorem transition_apply (S : PointwiseAffineSpace K V VecV A) (p q : A) (v : V) :
    S.transition p q v = (S.frame p).symm (S.frame q v) :=
  rfl

@[simp, grind =]
theorem transition_self (S : PointwiseAffineSpace K V VecV A) (p : A) :
    S.transition p p = LinearEquiv.refl K V := by
  ext v
  simp

@[grind =]
theorem frame_transition (S : PointwiseAffineSpace K V VecV A) (p q : A) (v : V) :
    S.frame p (S.transition p q v) = S.frame q v := by
  simp

@[simp]
theorem transition_symm (S : PointwiseAffineSpace K V VecV A) (p q : A) :
    (S.transition p q).symm = S.transition q p :=
  rfl

@[simp]
theorem transition_trans (S : PointwiseAffineSpace K V VecV A) (p q r : A) :
    (S.transition q r).trans (S.transition p q) = S.transition p r := by
  ext v
  simp

/-- A pointwise affine space `S` is affine flat if its local frames are independent of the base
point. -/
def IsAffineFlat (S : PointwiseAffineSpace K V VecV A) : Prop :=
  ∀ p q : A, ∀ v : V, S.frame p v = S.frame q v

/-- Definitional unfolding lemma for `PointwiseAffineSpace.IsAffineFlat`. -/
theorem isAffineFlat_def (S : PointwiseAffineSpace K V VecV A) :
    S.IsAffineFlat ↔ ∀ p q : A, ∀ v : V, S.frame p v = S.frame q v :=
  Iff.rfl

/-- A pointwise affine space `S` is affine flat if and only if iterated steps satisfy
`((p + \overline{u}) + \overline{v}) -ᵥ ((p(u) + p(v)) +ᵥ p) = 0` for all `p, u, v`. -/
theorem isAffineFlat_iff_step_step_vsub (S : PointwiseAffineSpace K V VecV A) :
    S.IsAffineFlat ↔ ∀ (p : A) (u v : V),
      S.step (S.step p u) v -ᵥ ((S.frame p u + S.frame p v) +ᵥ p) = 0 := by
  constructor
  · intro h p u v
    have hstep : S.step (S.step p u) v = (S.frame p u + S.frame p v) +ᵥ p := by
      calc
        S.step (S.step p u) v = S.frame (S.step p u) v +ᵥ (S.frame p u +ᵥ p) := rfl
        _ = S.frame p v +ᵥ (S.frame p u +ᵥ p) := by rw [h (S.step p u) p v]
        _ = (S.frame p v + S.frame p u) +ᵥ p := (add_vadd _ _ _).symm
        _ = (S.frame p u + S.frame p v) +ᵥ p := by rw [add_comm]
    rw [hstep, vsub_self]
  · intro h p q v
    have hstep_eq : ∀ (p₀ : A) (u₀ : V), S.frame (S.step p₀ u₀) v = S.frame p₀ v := by
      intro p₀ u₀
      have h0 := vsub_eq_zero_iff_eq.mp (h p₀ u₀ v)
      have h1 :
          S.frame (S.step p₀ u₀) v +ᵥ (S.frame p₀ u₀ +ᵥ p₀) =
            S.frame p₀ v +ᵥ (S.frame p₀ u₀ +ᵥ p₀) := by
        simpa [step, add_vadd, add_comm] using h0
      exact vadd_right_cancel (S.frame p₀ u₀ +ᵥ p₀) h1
    let u := (S.frame p).symm (q -ᵥ p)
    have hq : S.step p u = q := S.step_symm_vsub p q
    calc
      S.frame p v = S.frame (S.step p u) v := (hstep_eq p u).symm
      _ = S.frame q v := by rw [hq]

/-- A pointwise affine space `S` is affine flat if and only if the frame difference
`S.frame (S.step p u) v - S.frame p v` vanishes everywhere. -/
theorem isAffineFlat_iff_frame_step_sub (S : PointwiseAffineSpace K V VecV A) :
    S.IsAffineFlat ↔ ∀ (p : A) (u v : V), S.frame (S.step p u) v - S.frame p v = 0 := by
  constructor
  · intro h p u v
    rw [h (S.step p u) p v, sub_self]
  · intro h p q v
    let u := (S.frame p).symm (q -ᵥ p)
    have hstep := sub_eq_zero.mp (h p u v)
    have hq : S.step p u = q := S.step_symm_vsub p q
    calc
      S.frame p v = S.frame (S.step p u) v := hstep.symm
      _ = S.frame q v := by rw [hq]

/-- A pointwise affine space `S` is affine flat if and only if the transition difference
`S.transition p (S.step p u) v - v` vanishes everywhere. -/
theorem isAffineFlat_iff_transition_step_sub (S : PointwiseAffineSpace K V VecV A) :
    S.IsAffineFlat ↔ ∀ (p : A) (u v : V), S.transition p (S.step p u) v - v = 0 := by
  rw [isAffineFlat_iff_frame_step_sub]
  refine forall_congr' fun p ↦ forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  rw [sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    apply (S.frame p).injective
    rw [frame_transition, h]
  · intro h
    have h' := congrArg (S.frame p) h
    simpa using h'

end General

section Canonical

/-- The canonical flat pointwise affine space structure on a `K`-vector space `V`, with every
local frame equal to the identity isomorphism. -/
def canonical (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    PointwiseAffineSpace K V V V :=
  ⟨fun _ ↦ LinearEquiv.refl K V⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

@[simp, grind =]
theorem canonical_frame (x : V) :
    (PointwiseAffineSpace.canonical K V).frame x = LinearEquiv.refl K V :=
  rfl

@[simp, grind =]
theorem canonical_step (x u : V) :
    (PointwiseAffineSpace.canonical K V).step x u = u + x :=
  rfl

/-- Commuted additive form of the canonical step map on `V`. -/
theorem canonical_step_eq_add (x u : V) :
    (PointwiseAffineSpace.canonical K V).step x u = x + u :=
  add_comm u x

@[simp, grind =]
theorem canonical_transition (x y : V) :
    (PointwiseAffineSpace.canonical K V).transition x y = LinearEquiv.refl K V :=
  transition_self _ _

@[simp]
theorem isAffineFlat_canonical : (PointwiseAffineSpace.canonical K V).IsAffineFlat :=
  fun _ _ _ ↦ rfl

end Canonical

section OfConstFrame

variable {K V VecV : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup VecV] [Module K VecV]

/-- The flat pointwise affine space on `A` induced by a constant linear equivalence
`e : V ≃ₗ[K] VecV`. -/
def ofConstFrame (A : Type*) [AddTorsor VecV A] (e : V ≃ₗ[K] VecV) :
    PointwiseAffineSpace K V VecV A :=
  ⟨fun _ ↦ e⟩

variable {A : Type*} [AddTorsor VecV A]

@[simp, grind =]
theorem ofConstFrame_frame (e : V ≃ₗ[K] VecV) (p : A) :
    (PointwiseAffineSpace.ofConstFrame A e).frame p = e :=
  rfl

@[simp, grind =]
theorem ofConstFrame_step (e : V ≃ₗ[K] VecV) (p : A) (u : V) :
    (PointwiseAffineSpace.ofConstFrame A e).step p u = e u +ᵥ p :=
  rfl

@[simp, grind =]
theorem ofConstFrame_transition (e : V ≃ₗ[K] VecV) (p q : A) :
    (PointwiseAffineSpace.ofConstFrame A e).transition p q = LinearEquiv.refl K V := by
  ext v
  simp

@[simp]
theorem isAffineFlat_ofConstFrame (e : V ≃ₗ[K] VecV) :
    (PointwiseAffineSpace.ofConstFrame A e).IsAffineFlat :=
  fun _ _ _ ↦ rfl

end OfConstFrame

end PointwiseAffineSpace

end Algebraic

/-! ### Normed pointwise affine spaces -/

section Normed

/-- A normed pointwise affine space over `(K, V, VecV, A)`: a point-indexed family of continuous
`K`-linear isomorphisms `cframe p : V ≃L[K] VecV`. -/
@[ext]
structure NormedPointwiseAffineSpace (K V VecV A : Type*) [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [NormedAddCommGroup VecV] [NormedSpace K VecV]
    [AddTorsor VecV A] where
  /-- The local continuous `K`-linear identification `V ≃L[K] VecV` at each point `p : A`. -/
  cframe : A → (V ≃L[K] VecV)

namespace NormedPointwiseAffineSpace

section General

variable {K V VecV A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup VecV] [NormedSpace K VecV] [AddTorsor VecV A]

/-- Forget continuity to obtain the underlying algebraic `PointwiseAffineSpace`. -/
def toPointwiseAffineSpace (S : NormedPointwiseAffineSpace K V VecV A) :
    PointwiseAffineSpace K V VecV A :=
  ⟨fun p ↦ (S.cframe p).toLinearEquiv⟩

/-- Forget frame continuity via the canonical coercion `NormedPointwiseAffineSpace →
PointwiseAffineSpace`. -/
instance : Coe (NormedPointwiseAffineSpace K V VecV A) (PointwiseAffineSpace K V VecV A) :=
  ⟨toPointwiseAffineSpace⟩

@[simp, grind =]
theorem toPointwiseAffineSpace_frame_apply (S : NormedPointwiseAffineSpace K V VecV A)
    (p : A) (v : V) : S.toPointwiseAffineSpace.frame p v = S.cframe p v :=
  rfl

@[simp, grind =]
theorem toPointwiseAffineSpace_frame_symm_apply (S : NormedPointwiseAffineSpace K V VecV A)
    (p : A) (w : VecV) : (S.toPointwiseAffineSpace.frame p).symm w = (S.cframe p).symm w :=
  rfl

/-- The continuous transition automorphism `V ≃L[K] V` between local frames at `p` and `q`. -/
def ctransition (S : NormedPointwiseAffineSpace K V VecV A) (p q : A) : V ≃L[K] V :=
  (S.cframe q).trans (S.cframe p).symm

@[simp, grind =]
theorem ctransition_apply (S : NormedPointwiseAffineSpace K V VecV A) (p q : A) (v : V) :
    S.ctransition p q v = S.toPointwiseAffineSpace.transition p q v :=
  rfl

@[simp, grind =]
theorem ctransition_self (S : NormedPointwiseAffineSpace K V VecV A) (p : A) :
    S.ctransition p p = ContinuousLinearEquiv.refl K V := by
  ext v
  simp

@[simp]
theorem ctransition_symm (S : NormedPointwiseAffineSpace K V VecV A) (p q : A) :
    (S.ctransition p q).symm = S.ctransition q p :=
  rfl

@[simp]
theorem ctransition_trans (S : NormedPointwiseAffineSpace K V VecV A) (p q r : A) :
    (S.ctransition q r).trans (S.ctransition p q) = S.ctransition p r := by
  ext v
  simp

end General

section Canonical

/-- The canonical flat normed pointwise affine space structure on a normed vector space `V`. -/
def canonical (K V : Type*) [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] : NormedPointwiseAffineSpace K V V V :=
  ⟨fun _ ↦ ContinuousLinearEquiv.refl K V⟩

variable {K V : Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]

@[simp]
theorem canonical_cframe (x : V) :
    (NormedPointwiseAffineSpace.canonical K V).cframe x = ContinuousLinearEquiv.refl K V :=
  rfl

@[simp]
theorem canonical_toPointwiseAffineSpace :
    (NormedPointwiseAffineSpace.canonical K V).toPointwiseAffineSpace =
      PointwiseAffineSpace.canonical K V := by
  ext x v
  rfl

end Canonical

end NormedPointwiseAffineSpace

section ToNormed

variable {K V VecV A : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup V] [NormedSpace K V]
  [NormedAddCommGroup VecV] [NormedSpace K VecV] [AddTorsor VecV A]

/-- Promote an algebraic `PointwiseAffineSpace` between finite-dimensional normed spaces over a
complete nontrivially normed field `K` to a `NormedPointwiseAffineSpace`. -/
def PointwiseAffineSpace.toNormed [CompleteSpace K] [FiniteDimensional K V]
    [FiniteDimensional K VecV] (S : PointwiseAffineSpace K V VecV A) :
    NormedPointwiseAffineSpace K V VecV A :=
  ⟨fun p ↦
    { S.frame p with
      continuous_toFun := (S.frame p).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := (S.frame p).symm.toLinearMap.continuous_of_finiteDimensional }⟩

@[simp]
theorem PointwiseAffineSpace.toNormed_cframe_apply [CompleteSpace K] [FiniteDimensional K V]
    [FiniteDimensional K VecV] (S : PointwiseAffineSpace K V VecV A) (p : A) (v : V) :
    S.toNormed.cframe p v = S.frame p v :=
  rfl

@[simp]
theorem PointwiseAffineSpace.toNormed_toPointwiseAffineSpace [CompleteSpace K]
    [FiniteDimensional K V] [FiniteDimensional K VecV] (S : PointwiseAffineSpace K V VecV A) :
    S.toNormed.toPointwiseAffineSpace = S := by
  ext p v
  rfl

end ToNormed

end Normed

end Papers.arxiv_2509_06748.Affine.Pointwise
