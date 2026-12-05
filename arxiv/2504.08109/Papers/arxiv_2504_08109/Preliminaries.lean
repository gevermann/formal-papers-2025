module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Menchón, Ricardo O. Rodriguez,
   "Twist-structures isomorphic to modal Nelson lattices", arXiv:2504.08109,
   https://arxiv.org/abs/2504.08109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.NelsonLattice
public import PaperLib.Logic.NonClassical.NelsonTwist
public import PaperLib.Order.Heyting.RegularSubalgebra

/-!
# Preliminaries on Residuated Lattices, Nelson Lattices, and Twist-Structures

Formalizes Section 2 of Paula Menchón and Ricardo O. Rodriguez,
*Twist-structures isomorphic to modal Nelson lattices* (`arXiv:2504.08109`,
`articuloversionfinal__1_.tex`, lines 189–387), bridging to `Order.FLewAlgebra`,
`Order.NelsonLattice`, `Order.BooleanFilter`, and `Order.NelsonTwist`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Source discrepancies (Section 2 of `articuloversionfinal__1_.tex`):
1. Lines 357–363 (`\label{SendlewskiBoolanResult}`(2)): omits `F ≤ F*`
   (`canonicalBooleanFilter A`), disproved by `sendlewski_part2_counterexample` on
   `AsNelson (Bool × Bool)` and repaired in `sendlewski_part2_repaired`.
2. Lines 315, 324–328: claims `x ≡ y ↔ x^2 = y^2` is a congruence on `⟨A, ∨, ∧, *, →, ~, ⊤, ⊥⟩`,
   failing for `~` (`sneg`) on `Order.NelsonThree` (`sqSetoid_not_sneg_congruence`) while holding
   on the `~`-free reduct (`sqSetoid_reduct_congruence`).
-/

public section

namespace Papers.arxiv_2504_08109

open Order
open Order.FLewAlgebra (sneg)
open Order.NelsonLattice (IdempotentHeyting SqQuotient sq_idem sqQuotientOrderIso
  canonicalBooleanFilter sqSetoid nimp wneg)

/-! ### Residuated Lattices, `(RL1)`–`(RL3)`, Nelson Lattices, and 3-Potency -/

/-- Equivalence between residuation `a * b ≤ c ↔ b ≤ imp a c` and `(RL1)`–`(RL3)`. -/
theorem residuation_iff_equational_paper {A : Type*} [Lattice A] [BoundedOrder A] [CommMonoid A]
    (hone : (1 : A) = ⊤) (imp : A → A → A) :
    (∀ a b c : A, a * b ≤ c ↔ b ≤ imp a c) ↔
      (∀ a b c : A, imp (a * b) c = imp a (imp b c)) ∧
      (∀ a b : A, (a * imp a b) ⊔ b = b) ∧ (∀ a b : A, imp (a ⊓ b) b = ⊤) :=
  FLewAlgebra.residuation_iff_equational hone imp

/-- Identities `(RL1)`, `(RL2)`, `(RL3)` and `sneg a = a ⇨ ⊥` in an `FLewAlgebra`. -/
theorem flew_identities_paper {A : Type*} [FLewAlgebra A] (a b c : A) :
    ((a * b) ⇨ c = a ⇨ (b ⇨ c)) ∧ ((a * (a ⇨ b)) ⊔ b = b) ∧ ((a ⊓ b) ⇨ b = ⊤) ∧
      (sneg a = a ⇨ ⊥) :=
  ⟨FLewAlgebra.mul_himp a b c, sup_eq_right.mpr (CommResiduatedLattice.mul_himp_le a b),
    FLewAlgebra.himp_eq_top_iff.mpr inf_le_right, FLewAlgebra.sneg_eq_himp_bot a⟩

/-- Construct a `NelsonLattice` from `(RL1)`–`(RL3)`, involution, and Nelson's axiom. -/
@[instance_reducible]
def nelsonLatticeOfEquational {A : Type*} [Lattice A] [BoundedOrder A] [CommMonoid A]
    (hone : (1 : A) = ⊤) (imp : A → A → A)
    (hrl1 : ∀ a b c : A, imp (a * b) c = imp a (imp b c))
    (hrl2 : ∀ a b : A, (a * imp a b) ⊔ b = b) (hrl3 : ∀ a b : A, imp (a ⊓ b) b = ⊤)
    (hinv : ∀ a : A, imp (imp a ⊥) ⊥ = a)
    (hnelson : ∀ a b : A,
      imp (imp (a ^ 2) b ⊓ imp (imp b ⊥ ^ 2) (imp a ⊥)) (imp a b) = ⊤) :
    NelsonLattice A :=
  let hres := (FLewAlgebra.residuation_iff_equational hone imp).mpr ⟨hrl1, hrl2, hrl3⟩
  let instFL : FLewAlgebra A :=
    { himp := imp, one_eq_top := hone, mul_le_iff_le_himp := hres _ _ _ }
  { instFL with
    sneg_sneg := fun a ↦ by
      rw [@FLewAlgebra.sneg_eq_himp_bot A instFL, @FLewAlgebra.sneg_eq_himp_bot A instFL]
      exact hinv a
    nelson_ax := fun a b ↦ by
      rw [@FLewAlgebra.sneg_eq_himp_bot A instFL, @FLewAlgebra.sneg_eq_himp_bot A instFL]
      exact hnelson a b }

/-- Every Nelson lattice satisfies double negation and Nelson's characteristic axiom. -/
theorem nelson_ax_paper {A : Type*} [NelsonLattice A] (a b : A) :
    sneg (sneg a) = a ∧ ((a ^ 2 ⇨ b) ⊓ ((sneg b) ^ 2 ⇨ sneg a)) ⇨ (a ⇨ b) = ⊤ :=
  ⟨NelsonLattice.sneg_sneg a, NelsonLattice.nelson_ax a b⟩

/-- 3-potency `a ^ 3 = a ^ 2` holds in every Nelson lattice. -/
theorem three_potency {A : Type*} [NelsonLattice A] (a : A) : a ^ 3 = a ^ 2 :=
  NelsonLattice.pow_three_eq_sq a

/-- If `a ^ 2 ⇨ b = ⊤` in a Nelson lattice, then `a ^ 2 ⇨ b ^ 2 = ⊤`. -/
theorem aux1_a {A : Type*} [NelsonLattice A] {a b : A} (h : a ^ 2 ⇨ b = ⊤) :
    a ^ 2 ⇨ b ^ 2 = ⊤ :=
  NelsonLattice.sq_himp_sq_eq_top_of_sq_himp_eq_top h

/-- In every Nelson lattice, `(a * b) ^ 2 = (a ⊓ b) ^ 2`. -/
theorem aux1_b {A : Type*} [NelsonLattice A] (a b : A) : (a * b) ^ 2 = (a ⊓ b) ^ 2 :=
  NelsonLattice.mul_sq_eq_inf_sq a b

/-! ### Regular & Dense Elements, Boolean Filters, and Twist Representation (1)–(4) -/

/-- Regular elements coincide with `Set.range (·ᶜ)` and dense elements satisfy `aᶜ = ⊥`. -/
theorem regular_and_dense_iff {H : Type*} [HeytingAlgebra H] (a : H) :
    (Heyting.IsRegular a ↔ a ∈ Set.range (fun x : H ↦ xᶜ)) ∧
      (a ∈ denseFilter H ↔ aᶜ = ⊥ ∧ aᶜᶜ = ⊤) := by
  refine ⟨?_, ⟨fun h ↦ ⟨mem_denseFilter_iff.mp h, mem_denseFilter_iff_compl_compl.mp h⟩,
    fun h ↦ mem_denseFilter_iff.mpr h.1⟩⟩
  rw [Heyting.isRegular_iff_exists_compl]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩

/-- A filter `F` is Boolean iff `denseFilter H ≤ F`. -/
theorem isBooleanFilter_iff_denseFilter_le {H : Type*} [HeytingAlgebra H] (F : PFilter H) :
    IsBooleanFilter F ↔ denseFilter H ≤ F :=
  isBooleanFilter_def F

/-- Boolean filter characterizations (`H / F` Boolean iff `denseFilter H ≤ F`) and bounds. -/
theorem isBooleanFilter_iff_paper {H : Type*} [HeytingAlgebra H] (F : PFilter H) :
    (IsBooleanFilter F ↔
      (∀ q : Quotient (heytingFilterSetoid F), q ⊔ qᶜ = ⊤) ∧ denseFilter H ≤ F) ∧
    (∀ a : H, a ∈ (⊥ : BooleanFilter H) ↔ a ∈ denseFilter H) ∧
    (∀ a : H, a ∈ (⊤ : BooleanFilter H)) :=
  ⟨⟨fun h ↦ ⟨isBooleanFilter_iff_quotient_isBoolean.mp h, (isBooleanFilter_def F).mp h⟩,
      fun h ↦ (isBooleanFilter_def F).mpr h.2⟩,
    fun _ ↦ BooleanFilter.mem_bot.trans mem_denseFilter_iff.symm, BooleanFilter.mem_top⟩

/-- Coordinate formulas and order on `NelsonTwist F` (`TwistRepresentation` (1)). -/
theorem twistRepresentation_part1 {H : Type*} [HeytingAlgebra H] {F : BooleanFilter H}
    (a b : NelsonTwist F) :
    ((a ⊔ b).fst = a.fst ⊔ b.fst ∧ (a ⊔ b).snd = a.snd ⊓ b.snd) ∧
    ((a ⊓ b).fst = a.fst ⊓ b.fst ∧ (a ⊓ b).snd = a.snd ⊔ b.snd) ∧
    ((a * b).fst = a.fst ⊓ b.fst ∧ (a * b).snd = (a.fst ⇨ b.snd) ⊓ (b.fst ⇨ a.snd)) ∧
    ((a ⇨ b).fst = (a.fst ⇨ b.fst) ⊓ (b.snd ⇨ a.snd) ∧ (a ⇨ b).snd = a.fst ⊓ b.snd) ∧
    ((⊤ : NelsonTwist F).fst = ⊤ ∧ (⊤ : NelsonTwist F).snd = ⊥) ∧
    ((⊥ : NelsonTwist F).fst = ⊥ ∧ (⊥ : NelsonTwist F).snd = ⊤) ∧
    (a ≤ b ↔ a.fst ≤ b.fst ∧ b.snd ≤ a.snd) :=
  ⟨⟨NelsonTwist.fst_sup a b, NelsonTwist.snd_sup a b⟩,
    ⟨NelsonTwist.fst_inf a b, NelsonTwist.snd_inf a b⟩,
    ⟨NelsonTwist.fst_mul a b, NelsonTwist.snd_mul a b⟩,
    ⟨NelsonTwist.fst_himp a b, NelsonTwist.snd_himp a b⟩,
    ⟨NelsonTwist.fst_top, NelsonTwist.snd_top⟩,
    ⟨NelsonTwist.fst_bot, NelsonTwist.snd_bot⟩, NelsonTwist.le_def⟩

/-- Strong negation `sneg (x, y) = (y, x)` and weak negation `wneg (x, y) = (xᶜ, x)` in
`NelsonTwist F` (`TwistRepresentation` (2)). -/
theorem twistRepresentation_part2 {H : Type*} [HeytingAlgebra H] {F : BooleanFilter H}
    (a : NelsonTwist F) :
    ((sneg a).fst = a.snd ∧ (sneg a).snd = a.fst) ∧
      ((wneg a).fst = a.fstᶜ ∧ (wneg a).snd = a.fst) :=
  ⟨⟨NelsonTwist.fst_sneg a, NelsonTwist.snd_sneg a⟩,
    ⟨NelsonTwist.fst_wneg a, NelsonTwist.snd_wneg a⟩⟩

/-- Existence and uniqueness up to Heyting isomorphism of the twist representation for every
Nelson lattice `A` (`TwistRepresentation` (3)). -/
theorem twistRepresentation_part3 {A : Type*} [NelsonLattice A] :
    Nonempty (NelsonEquiv A (NelsonTwist (canonicalBooleanFilter A))) ∧
      ∀ {H : Type*} [HeytingAlgebra H] {F : BooleanFilter H},
        NelsonEquiv A (NelsonTwist F) →
        ∃ φ : H ≃o IdempotentHeyting A,
          (∀ x y : H, φ (x ⇨ y) = φ x ⇨ φ y) ∧
          (∀ x : H, φ x ∈ canonicalBooleanFilter A ↔ x ∈ F) :=
  ⟨⟨NelsonTwist.canonicalEquiv A⟩, fun e ↦ NelsonTwist.unique_heyting_and_filter e⟩

/-- Uniqueness up to Heyting isomorphism between any two twist representations of `A`. -/
theorem twistRepresentation_unique_pair {A H₁ H₂ : Type*} [NelsonLattice A]
    [HeytingAlgebra H₁] [HeytingAlgebra H₂] {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (e₁ : NelsonEquiv A (NelsonTwist F₁)) (e₂ : NelsonEquiv A (NelsonTwist F₂)) :
    ∃ ψ : H₁ ≃o H₂, (∀ x y : H₁, ψ (x ⇨ y) = ψ x ⇨ ψ y) ∧ (∀ x : H₁, ψ x ∈ F₂ ↔ x ∈ F₁) := by
  obtain ⟨φ₁, _, hφ₁_mem⟩ := NelsonTwist.unique_heyting_and_filter e₁
  obtain ⟨φ₂, _, hφ₂_mem⟩ := NelsonTwist.unique_heyting_and_filter e₂
  refine ⟨φ₁.trans φ₂.symm, fun x y ↦ map_himp (φ₁.trans φ₂.symm) x y, fun x ↦ ?_⟩
  change φ₂.symm (φ₁ x) ∈ F₂ ↔ x ∈ F₁
  rw [← hφ₂_mem, φ₂.apply_symm_apply, hφ₁_mem]

/-- Subalgebra inclusion between twist-structures over `H` coincides with filter inclusion
`F₁ ≤ F₂` (`TwistRepresentation` (4)). -/
theorem twistRepresentation_part4 {H : Type*} [HeytingAlgebra H] (F₁ F₂ : BooleanFilter H) :
    (NelsonTwist.subalgebraOfLe (le_top : F₁ ≤ fullBooleanFilter H) ≤
        NelsonTwist.subalgebraOfLe (le_top : F₂ ≤ fullBooleanFilter H) ↔ F₁ ≤ F₂) ∧
      (F₁ ≤ F₂ ↔ ∃ f : NelsonHom (NelsonTwist F₁) (NelsonTwist F₂),
        ∀ a, (f a).fst = a.fst ∧ (f a).snd = a.snd) := by
  refine ⟨⟨fun hsub x hx ↦ ?_, fun hle a ha ↦ ?_⟩, NelsonTwist.le_iff_exists_inclusion_range⟩
  · let p : NelsonTwist (fullBooleanFilter H) := ⟨x, ⊥, inf_bot_eq x, BooleanFilter.mem_top _⟩
    have hp₁ : p ∈ NelsonTwist.subalgebraOfLe (le_top : F₁ ≤ fullBooleanFilter H) :=
      (NelsonTwist.mem_subalgebraOfLe_iff _).mpr (by simpa [p] using hx)
    simpa [p] using (NelsonTwist.mem_subalgebraOfLe_iff _).mp (hsub hp₁)
  · rw [NelsonTwist.mem_subalgebraOfLe_iff] at ha ⊢; exact hle ha

universe u

/-- Fidel–Vakarelov embedding into `NelsonTwist` over the full Boolean filter of `H*`. -/
theorem fidel_vakarelov_embedding (A : Type u) [NelsonLattice A] :
    ∃ (H : Type u) (_ : HeytingAlgebra H)
      (f : NelsonHom A (NelsonTwist (fullBooleanFilter H))), Function.Injective f := by
  refine ⟨IdempotentHeyting A, inferInstance,
    (NelsonTwist.inclusion (le_top : canonicalBooleanFilter A ≤ fullBooleanFilter _)).comp
      (NelsonTwist.canonicalEquiv A).toNelsonHom, ?_⟩
  intro a b hab
  have h1 : (NelsonTwist.canonicalEquiv A a).fst = (NelsonTwist.canonicalEquiv A b).fst := by
    have h := congr_arg NelsonTwist.fst hab
    rwa [NelsonHom.comp_apply, NelsonHom.comp_apply,
      NelsonTwist.fst_inclusion, NelsonTwist.fst_inclusion] at h
  have h2 : (NelsonTwist.canonicalEquiv A a).snd = (NelsonTwist.canonicalEquiv A b).snd := by
    have h := congr_arg NelsonTwist.snd hab
    rwa [NelsonHom.comp_apply, NelsonHom.comp_apply,
      NelsonTwist.snd_inclusion, NelsonTwist.snd_inclusion] at h
  exact EquivLike.injective (NelsonTwist.canonicalEquiv A) (NelsonTwist.ext h1 h2)

/-! ### Variety Transfer (`TwistRepresentation` (5)) -/

/-- Pointwise Nelson lattice structure on a dependent product `∀ i : ι, A i`. -/
@[instance_reducible]
def piNelsonLattice {ι : Type*} (A : ι → Type*) [∀ i, NelsonLattice (A i)] :
    NelsonLattice (∀ i, A i) :=
  let instFL : FLewAlgebra (∀ i, A i) :=
    { himp := fun f g i ↦ f i ⇨ g i
      one_eq_top := funext fun _ ↦ FLewAlgebra.one_eq_top
      mul_le_iff_le_himp := @fun f g h ↦
        ⟨fun hfg i ↦ CommResiduatedLattice.mul_le_iff_le_himp.mp (hfg i),
          fun hgh i ↦ CommResiduatedLattice.mul_le_iff_le_himp.mpr (hgh i)⟩ }
  { instFL with
    sneg_sneg := fun f ↦ funext fun i ↦ by
      rw [@FLewAlgebra.sneg_eq_himp_bot _ instFL, @FLewAlgebra.sneg_eq_himp_bot _ instFL]
      have h := NelsonLattice.sneg_sneg (f i)
      rwa [FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot] at h
    nelson_ax := fun f g ↦ funext fun i ↦ by
      rw [sq, sq, @FLewAlgebra.sneg_eq_himp_bot _ instFL, @FLewAlgebra.sneg_eq_himp_bot _ instFL]
      have h := NelsonLattice.nelson_ax (f i) (g i)
      rwa [sq, sq, FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot] at h }

private lemma piNelsonLattice_pow {ι : Type*} (A : ι → Type*) [∀ i, NelsonLattice (A i)]
    (f : ∀ i, A i) (n : ℕ) (i : ι) :
    (@HPow.hPow (∀ j, A j) ℕ (∀ j, A j)
      (@instHPow (∀ j, A j) ℕ (piNelsonLattice A).toMonoid.toPow) f n) i = (f i) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [@pow_succ _ (piNelsonLattice A).toMonoid f n, pow_succ]
      change ((@HPow.hPow (∀ j, A j) ℕ (∀ j, A j)
        (@instHPow (∀ j, A j) ℕ (piNelsonLattice A).toMonoid.toPow) f n) i) * f i =
        (f i) ^ n * f i
      rw [ih]

/-- A class `V` of Nelson lattices closed under isomorphisms, subalgebras, arbitrary products, and
surjective homomorphic images (HSP variety closure). -/
structure IsNelsonVarietyClass (V : ∀ (A : Type u) [NelsonLattice A], Prop) : Prop where
  /-- Closure under Nelson lattice isomorphisms. -/
  closed_equiv : ∀ {A B : Type u} [NelsonLattice A] [NelsonLattice B],
    Nonempty (NelsonEquiv A B) → V A → V B
  /-- Closure under Nelson subalgebras. -/
  closed_subalgebra : ∀ {A : Type u} [NelsonLattice A] (S : NelsonSubalgebra A), V A → V S
  /-- Closure under arbitrary direct products. -/
  closed_pi : ∀ {ι : Type u} (A : ι → Type u) [∀ i, NelsonLattice (A i)],
    (∀ i, V (A i)) → @V (∀ i, A i) (piNelsonLattice A)
  /-- Closure under surjective homomorphic images. -/
  closed_surj : ∀ {A B : Type u} [NelsonLattice A] [NelsonLattice B]
    (f : NelsonHom A B), Function.Surjective f → V A → V B

/-- Heyting algebra class `H^V` of algebras isomorphic to `IdempotentHeyting A` for some `A` in
`V`. -/
def heytingClassOf (V : ∀ (A : Type u) [NelsonLattice A], Prop)
    (H : Type u) [HeytingAlgebra H] : Prop :=
  ∃ (A : Type u) (_ : NelsonLattice A), V A ∧ Nonempty (H ≃o IdempotentHeyting A)

/-- Unfolding characterization of `heytingClassOf`. -/
theorem heytingClassOf_iff (V : ∀ (A : Type u) [NelsonLattice A], Prop)
    (H : Type u) [HeytingAlgebra H] :
    heytingClassOf V H ↔
      ∃ (A : Type u) (_ : NelsonLattice A), V A ∧ Nonempty (H ≃o IdempotentHeyting A) :=
  Iff.rfl

private def twistEquivOfOrderIso {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (e : H₁ ≃o H₂) {F₁ : BooleanFilter H₁} {F₂ : BooleanFilter H₂}
    (hmem : ∀ x : H₁, x ∈ F₁ ↔ e x ∈ F₂) : NelsonEquiv (NelsonTwist F₁) (NelsonTwist F₂) :=
  let f₁ : HeytingHom H₁ H₂ := e; let f₂ : HeytingHom H₂ H₁ := e.symm
  have hf₁ : F₁ ≤ F₂.comap f₁ := fun x hx ↦ BooleanFilter.mem_comap.mpr ((hmem x).mp hx)
  have hf₂ : F₂ ≤ F₁.comap f₂ := fun y hy ↦ by
    rw [BooleanFilter.mem_comap]
    exact (hmem (f₂ y)).mpr (by change e (e.symm y) ∈ F₂; simpa using hy)
  { toNelsonHom := NelsonTwist.map f₁ hf₁
    invFun := NelsonTwist.map f₂ hf₂
    left_inv := fun p ↦ NelsonTwist.ext
      (by change ((NelsonTwist.map f₂ hf₂) ((NelsonTwist.map f₁ hf₁) p)).fst = p.fst
          rw [NelsonTwist.fst_map, NelsonTwist.fst_map]; exact e.symm_apply_apply p.fst)
      (by change ((NelsonTwist.map f₂ hf₂) ((NelsonTwist.map f₁ hf₁) p)).snd = p.snd
          rw [NelsonTwist.snd_map, NelsonTwist.snd_map]; exact e.symm_apply_apply p.snd)
    right_inv := fun q ↦ NelsonTwist.ext
      (by change ((NelsonTwist.map f₁ hf₁) ((NelsonTwist.map f₂ hf₂) q)).fst = q.fst
          rw [NelsonTwist.fst_map, NelsonTwist.fst_map]; exact e.apply_symm_apply q.fst)
      (by change ((NelsonTwist.map f₁ hf₁) ((NelsonTwist.map f₂ hf₂) q)).snd = q.snd
          rw [NelsonTwist.snd_map, NelsonTwist.snd_map]; exact e.apply_symm_apply q.snd) }

private def sqIdem {A : Type*} [NelsonLattice A] (a : A) : IdempotentHeyting A :=
  ⟨a ^ 2, sq_idem a⟩

private noncomputable def liftedNelsonSubalgebra {A : Type*} [NelsonLattice A]
    (S : HeytingSubalgebra (IdempotentHeyting A)) : NelsonSubalgebra A where
  carrier := {a : A | sqIdem a ∈ S ∧ sqIdem (sneg a) ∈ S}
  top_mem' := ⟨(IdempotentHeyting.ext (by change (⊤ : A) ^ 2 = ⊤; rw [FLewAlgebra.top_pow]) :
      sqIdem (⊤ : A) = ⊤) ▸ S.top_mem,
    (IdempotentHeyting.ext (by
      change (sneg (⊤ : A)) ^ 2 = ⊥; rw [FLewAlgebra.sneg_top, sq, FLewAlgebra.bot_mul]) :
      sqIdem (sneg (⊤ : A)) = ⊥) ▸ S.bot_mem⟩
  bot_mem' := ⟨(IdempotentHeyting.ext (by
      change (⊥ : A) ^ 2 = ⊥; rw [sq, FLewAlgebra.bot_mul]) : sqIdem (⊥ : A) = ⊥) ▸ S.bot_mem,
    (IdempotentHeyting.ext (by
      change (sneg (⊥ : A)) ^ 2 = ⊤; rw [FLewAlgebra.sneg_bot, FLewAlgebra.top_pow]) :
      sqIdem (sneg (⊥ : A)) = ⊤) ▸ S.top_mem⟩
  sup_mem' a b ha hb :=
    ⟨(IdempotentHeyting.ext (by
        change (a ⊔ b) ^ 2 = a ^ 2 ⊔ b ^ 2; exact NelsonLattice.sup_sq_eq_sq_sup_sq a b) :
        sqIdem (a ⊔ b) = sqIdem a ⊔ sqIdem b) ▸ S.sup_mem ha.1 hb.1,
      (IdempotentHeyting.ext (by
        change (sneg (a ⊔ b)) ^ 2 = (sneg a) ^ 2 * (sneg b) ^ 2
        rw [FLewAlgebra.sneg_sup, NelsonLattice.inf_sq_eq_sq_mul_sq]) :
        sqIdem (sneg (a ⊔ b)) = sqIdem (sneg a) ⊓ sqIdem (sneg b)) ▸ S.inf_mem ha.2 hb.2⟩
  inf_mem' a b ha hb :=
    ⟨(IdempotentHeyting.ext (by
        change (a ⊓ b) ^ 2 = a ^ 2 * b ^ 2; exact NelsonLattice.inf_sq_eq_sq_mul_sq a b) :
        sqIdem (a ⊓ b) = sqIdem a ⊓ sqIdem b) ▸ S.inf_mem ha.1 hb.1,
      (IdempotentHeyting.ext (by
        change (sneg (a ⊓ b)) ^ 2 = (sneg a) ^ 2 ⊔ (sneg b) ^ 2
        rw [NelsonLattice.sneg_inf, NelsonLattice.sup_sq_eq_sq_sup_sq]) :
        sqIdem (sneg (a ⊓ b)) = sqIdem (sneg a) ⊔ sqIdem (sneg b)) ▸ S.sup_mem ha.2 hb.2⟩
  mul_mem' a b ha hb := by
    have h1 : sqIdem (a * b) = sqIdem a ⊓ sqIdem b := IdempotentHeyting.ext (by
      change (a * b) ^ 2 = a ^ 2 * b ^ 2
      rw [NelsonLattice.mul_sq_eq_inf_sq, NelsonLattice.inf_sq_eq_sq_mul_sq])
    have hc := congr_arg NelsonTwist.snd ((NelsonTwist.canonicalEquiv A).map_mul a b)
    rw [NelsonTwist.snd_canonicalEquiv, NelsonTwist.snd_mul, NelsonTwist.fst_canonicalEquiv,
      NelsonTwist.snd_canonicalEquiv, NelsonTwist.fst_canonicalEquiv,
      NelsonTwist.snd_canonicalEquiv] at hc
    change sqIdem (sneg (a * b)) =
      (sqIdem a ⇨ sqIdem (sneg b)) ⊓ (sqIdem b ⇨ sqIdem (sneg a)) at hc
    exact ⟨h1 ▸ S.inf_mem ha.1 hb.1, hc ▸ S.inf_mem (S.himp_mem ha.1 hb.2) (S.himp_mem hb.1 ha.2)⟩
  himp_mem' a b ha hb := by
    have h1 := congr_arg NelsonTwist.fst ((NelsonTwist.canonicalEquiv A).map_himp a b)
    rw [NelsonTwist.fst_canonicalEquiv, NelsonTwist.fst_himp, NelsonTwist.fst_canonicalEquiv,
      NelsonTwist.fst_canonicalEquiv, NelsonTwist.snd_canonicalEquiv,
      NelsonTwist.snd_canonicalEquiv] at h1
    have h2 := congr_arg NelsonTwist.snd ((NelsonTwist.canonicalEquiv A).map_himp a b)
    rw [NelsonTwist.snd_canonicalEquiv, NelsonTwist.snd_himp,
      NelsonTwist.fst_canonicalEquiv, NelsonTwist.snd_canonicalEquiv] at h2
    change sqIdem (a ⇨ b) =
      (sqIdem a ⇨ sqIdem b) ⊓ (sqIdem (sneg b) ⇨ sqIdem (sneg a)) at h1
    change sqIdem (sneg (a ⇨ b)) = sqIdem a ⊓ sqIdem (sneg b) at h2
    exact ⟨h1 ▸ S.inf_mem (S.himp_mem ha.1 hb.1) (S.himp_mem hb.2 ha.2),
      h2 ▸ S.inf_mem ha.1 hb.2⟩

private noncomputable def heytingSubalgebraIsoIdempotent {A : Type*} [NelsonLattice A]
    (S : HeytingSubalgebra (IdempotentHeyting A)) :
    S ≃o IdempotentHeyting (liftedNelsonSubalgebra S) where
  toFun x := ⟨⟨x.1.val, by
    have hx : sqIdem x.1.val = x.1 := IdempotentHeyting.ext x.1.property
    have hc : sqIdem (sneg x.1.val) = x.1ᶜ :=
      IdempotentHeyting.ext (IdempotentHeyting.val_compl x.1).symm
    exact ⟨hx.symm ▸ x.2, hc.symm ▸ S.compl_mem x.2⟩⟩,
    Subtype.ext (by rw [NelsonSubalgebra.val_pow]; exact x.1.property)⟩
  invFun y :=
    ⟨⟨y.val.1, by simpa [NelsonSubalgebra.val_pow] using congr_arg Subtype.val y.property⟩, by
      have hy : (y.val.1) ^ 2 = y.val.1 := by
        simpa [NelsonSubalgebra.val_pow] using congr_arg Subtype.val y.property
      have hmem := y.val.2.1
      rwa [show sqIdem y.val.1 = ⟨y.val.1, hy⟩ from IdempotentHeyting.ext hy] at hmem⟩
  left_inv _ := Subtype.ext (IdempotentHeyting.ext rfl)
  right_inv _ := IdempotentHeyting.ext (Subtype.ext rfl)
  map_rel_iff' := by intro x y; rfl

private lemma heytingClassOf_subalgebra {V : ∀ (A : Type u) [NelsonLattice A], Prop}
    (hV : IsNelsonVarietyClass V) {H : Type u} [HeytingAlgebra H]
    (hH : heytingClassOf V H) (S : HeytingSubalgebra H) : heytingClassOf V S := by
  rcases hH with ⟨A, instA, hVA, ⟨φ⟩⟩
  let S' : HeytingSubalgebra (IdempotentHeyting A) := S.map (φ : HeytingHom H _)
  let e₁ : S ≃o S' :=
    { toFun := fun x ↦ ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩; change φ x = y.1 at hxy; rwa [← hxy, φ.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ φ.map_rel_iff }
  refine ⟨liftedNelsonSubalgebra S', inferInstance,
    hV.closed_subalgebra (liftedNelsonSubalgebra S') hVA,
    ⟨e₁.trans (heytingSubalgebraIsoIdempotent S')⟩⟩

section PiHelpers

/-- Local Nelson lattice instance on dependent products. -/
private local instance instPiNelson {ι : Type*} (A : ι → Type*) [∀ i, NelsonLattice (A i)] :
    NelsonLattice (∀ i, A i) := piNelsonLattice A

private noncomputable def piIdempotentEquiv {ι : Type u} (H A : ι → Type u)
    [∀ i, HeytingAlgebra (H i)] [∀ i, NelsonLattice (A i)]
    (φ : ∀ i, H i ≃o IdempotentHeyting (A i)) :
    (∀ i, H i) ≃o IdempotentHeyting (∀ i, A i) where
  toFun f := ⟨fun i ↦ (φ i (f i)).val, funext fun i ↦ by
    rw [piNelsonLattice_pow]; exact (φ i (f i)).property⟩
  invFun u i := (φ i).symm ⟨u.val i, by
    have hu := congr_fun u.property i; rwa [piNelsonLattice_pow] at hu⟩
  left_inv f := funext fun i ↦ (φ i).symm_apply_apply (f i)
  right_inv u := IdempotentHeyting.ext (funext fun i ↦
    congr_arg IdempotentHeyting.val ((φ i).apply_symm_apply ⟨u.val i, _⟩))
  map_rel_iff' := fun {f g} ↦ by
    change (∀ i, (φ i (f i)).val ≤ (φ i (g i)).val) ↔ ∀ i, f i ≤ g i
    exact forall_congr' fun i ↦ (φ i).map_rel_iff

end PiHelpers

private lemma heytingClassOf_pi {V : ∀ (A : Type u) [NelsonLattice A], Prop}
    (hV : IsNelsonVarietyClass V) {ι : Type u} (H : ι → Type u)
    [∀ i, HeytingAlgebra (H i)] (hH : ∀ i, heytingClassOf V (H i)) :
    heytingClassOf V (∀ i, H i) := by
  choose A instA hVA hφ using hH
  exact ⟨∀ i, A i, @piNelsonLattice ι A instA, @hV.closed_pi ι A instA hVA,
    ⟨@piIdempotentEquiv ι H A _ instA fun i ↦ (hφ i).some⟩⟩

private def imageBooleanFilter {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (f : HeytingHom H₁ H₂) (hf : Function.Surjective f) (F : BooleanFilter H₁) :
    BooleanFilter H₂ where
  toPFilter := (IsPFilter.of_def (F := f '' (F : Set H₁)) ⟨⊤, ⊤, F.top_mem, map_top f⟩
    (fun _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ ↦ ⟨f (a ⊓ b), ⟨a ⊓ b, F.inf_mem ha hb, rfl⟩,
      by rw [map_inf, hae, hbe]; exact inf_le_left,
      by rw [map_inf, hae, hbe]; exact inf_le_right⟩)
    (fun {x y} hxy ⟨a, ha, hax⟩ ↦ by
      obtain ⟨b, rfl⟩ := hf y
      exact ⟨a ⊔ b, F.mem_of_le le_sup_left ha,
        by rw [map_sup, hax, sup_eq_right.mpr hxy]⟩)).toPFilter
  isBoolean' := isBooleanFilter_iff_sup_compl_mem.mpr fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y; change ∃ z ∈ F, f z = f x ⊔ (f x)ᶜ
    exact ⟨x ⊔ xᶜ, F.sup_compl_mem x, by rw [map_sup, map_compl]⟩

private lemma mem_imageBooleanFilter_iff {H₁ H₂ : Type*} [HeytingAlgebra H₁] [HeytingAlgebra H₂]
    (f : HeytingHom H₁ H₂) (hf : Function.Surjective f) (F : BooleanFilter H₁) (y : H₂) :
    y ∈ imageBooleanFilter f hf F ↔ ∃ x ∈ F, f x = y := by rfl

private lemma heytingClassOf_surjective {V : ∀ (A : Type u) [NelsonLattice A], Prop}
    (hV : IsNelsonVarietyClass V) {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H']
    (hH : heytingClassOf V H) (f : HeytingHom H H') (hf : Function.Surjective f) :
    heytingClassOf V H' := by
  rcases hH with ⟨A, instA, hVA, ⟨φ⟩⟩
  let F : BooleanFilter H := (canonicalBooleanFilter A).comap (φ : HeytingHom H _)
  let twistEq : NelsonEquiv A (NelsonTwist F) :=
    (NelsonTwist.canonicalEquiv A).trans (twistEquivOfOrderIso φ.symm fun x ↦ by
      rw [BooleanFilter.mem_comap]; change x ∈ canonicalBooleanFilter A ↔
        φ (φ.symm x) ∈ canonicalBooleanFilter A; rw [φ.apply_symm_apply])
  have hVF : V (NelsonTwist F) := hV.closed_equiv ⟨twistEq⟩ hVA
  let F' : BooleanFilter H' := imageBooleanFilter f hf F
  let g : NelsonHom (NelsonTwist F) (NelsonTwist F') :=
    NelsonTwist.map f (fun x hx ↦ BooleanFilter.mem_comap.mpr
      ((mem_imageBooleanFilter_iff f hf F (f x)).mpr ⟨x, hx, rfl⟩))
  have hg : Function.Surjective g := by
    rintro ⟨u', v', huv', huv_mem⟩
    obtain ⟨w, hw, hw_eq⟩ := (mem_imageBooleanFilter_iff f hf F (u' ⊔ v')).mp huv_mem
    obtain ⟨u, rfl⟩ := hf u'; obtain ⟨v, rfl⟩ := hf v'
    let v₁ : H := v ⊓ uᶜ; let u₂ : H := u ⊔ (w ⊓ v₁ᶜ)
    have hdisj : u₂ ⊓ v₁ = ⊥ := by
      rw [inf_sup_right]
      have h1 : u ⊓ v₁ = ⊥ := by dsimp only [v₁]; rw [inf_left_comm, inf_compl_self, inf_bot_eq]
      have h2 : (w ⊓ v₁ᶜ) ⊓ v₁ = ⊥ := by rw [inf_assoc, compl_inf_self, inf_bot_eq]
      rw [h1, h2, bot_sup_eq]
    have hmem : u₂ ⊔ v₁ ∈ F := by
      have hsub : (w ⊔ v₁) ⊓ (v₁ᶜ ⊔ v₁) ≤ u₂ ⊔ v₁ := by
        calc (w ⊔ v₁) ⊓ (v₁ᶜ ⊔ v₁) = (w ⊓ v₁ᶜ) ⊔ v₁ := (sup_inf_right w v₁ᶜ v₁).symm
          _ ≤ (u ⊔ (w ⊓ v₁ᶜ)) ⊔ v₁ := sup_le_sup_right le_sup_right v₁
      exact F.mem_of_le hsub (F.inf_mem (F.mem_of_le le_sup_left hw)
        (by rw [sup_comm]; exact F.sup_compl_mem v₁))
    refine ⟨⟨u₂, v₁, hdisj, hmem⟩, NelsonTwist.ext ?_ ?_⟩
    · have hu_le : f u ≤ (f v)ᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr huv')
      have hv₁ : f v₁ = f v := by
        dsimp only [v₁]
        rw [map_inf, map_compl, inf_eq_left.mpr (le_compl_iff_disjoint_left.mpr
          (disjoint_iff.mpr huv'))]
      dsimp only [g, u₂]
      rw [NelsonTwist.fst_map, map_sup, map_inf, map_compl, hv₁, hw_eq, inf_sup_right,
        inf_compl_self, sup_bot_eq, inf_eq_left.mpr hu_le, sup_idem]
    · dsimp only [g, v₁]
      rw [NelsonTwist.snd_map, map_inf, map_compl, inf_eq_left.mpr (le_compl_iff_disjoint_left.mpr
        (disjoint_iff.mpr huv'))]
  exact ⟨NelsonTwist F', inferInstance, hV.closed_surj g hg hVF, ⟨NelsonTwist.heytingEquiv F'⟩⟩

/-- HSP variety transfer theorem (`TwistRepresentation` (5)): if `V` is a variety of Nelson
lattices, `heytingClassOf V` is closed under Heyting isomorphisms, subalgebras, products, and
surjective images. -/
theorem twistRepresentation_variety {V : ∀ (A : Type u) [NelsonLattice A], Prop}
    (hV : IsNelsonVarietyClass V) :
    (∀ {H₁ H₂ : Type u} [HeytingAlgebra H₁] [HeytingAlgebra H₂],
      heytingClassOf V H₁ → Nonempty (H₁ ≃o H₂) → heytingClassOf V H₂) ∧
    (∀ {H : Type u} [HeytingAlgebra H] (S : HeytingSubalgebra H),
      heytingClassOf V H → heytingClassOf V S) ∧
    (∀ {ι : Type u} (H : ι → Type u) [∀ i, HeytingAlgebra (H i)],
      (∀ i, heytingClassOf V (H i)) → heytingClassOf V (∀ i, H i)) ∧
    (∀ {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H'] (f : HeytingHom H H'),
      Function.Surjective f → heytingClassOf V H → heytingClassOf V H') :=
  ⟨fun ⟨A, instA, hVA, ⟨φ⟩⟩ ⟨e⟩ ↦ ⟨A, instA, hVA, ⟨e.symm.trans φ⟩⟩,
    fun S hH ↦ heytingClassOf_subalgebra hV hH S,
    by intro ι H _ hH; exact heytingClassOf_pi hV H hH,
    fun f hf hH ↦ heytingClassOf_surjective hV hH f hf⟩

/-! ### Nelson Algebra Reduct, Skeleton `H*`, Congruence `≡`, and Stone Translation -/

/-- Interdefinability identities of Nelson algebras via `nimp` and `sneg`. -/
theorem nelson_reduct_identities {A : Type*} [NelsonLattice A] (x y : A) :
    sneg (wneg x) = x ^ 2 ∧
    x * y = sneg (nimp x (sneg y)) ⊔ sneg (nimp y (sneg x)) ∧
    x ⇨ y = nimp x y ⊓ nimp (sneg y) (sneg x) :=
  ⟨NelsonLattice.sneg_wneg x, NelsonLattice.mul_eq_sneg_nimp_sup x y,
    NelsonLattice.himp_eq_nimp_inf x y⟩

/-- Congruence `sqSetoid A` as symmetric preorder `nimp x y = ⊤ ∧ nimp y x = ⊤`, least element
`x ^ 2` in `[x]`, `IdempotentHeyting` pseudocomplement, and `sqQuotientOrderIso`. -/
theorem sqSetoid_and_skeleton_props {A : Type*} [NelsonLattice A] (x y : A) :
    ((sqSetoid A).r x y ↔ nimp x y = ⊤ ∧ nimp y x = ⊤) ∧
    ((sqSetoid A).r y x → x ^ 2 ≤ y) ∧
    (∀ u : IdempotentHeyting A, (uᶜ).val = (sneg u.val) ^ 2) ∧
    (∀ q₁ q₂ : SqQuotient A,
      sqQuotientOrderIso A (q₁ ⇨ q₂) = sqQuotientOrderIso A q₁ ⇨ sqQuotientOrderIso A q₂) := by
  refine ⟨?_, fun h ↦ (NelsonLattice.sqSetoid_rel.mp h).symm.le.trans (FLewAlgebra.sq_le_self y),
    IdempotentHeyting.val_compl, fun q₁ q₂ ↦ map_himp (sqQuotientOrderIso A) q₁ q₂⟩
  rw [NelsonLattice.sqSetoid_rel, NelsonLattice.nimp_eq, NelsonLattice.nimp_eq,
    FLewAlgebra.himp_eq_top_iff, FLewAlgebra.himp_eq_top_iff]
  refine ⟨fun h ↦ ⟨h ▸ FLewAlgebra.sq_le_self y, h.symm ▸ FLewAlgebra.sq_le_self x⟩,
    fun ⟨h₁, h₂⟩ ↦ le_antisymm ?_ ?_⟩
  · simpa only [sq_idem] using FLewAlgebra.pow_mono h₁ 2
  · simpa only [sq_idem] using FLewAlgebra.pow_mono h₂ 2

/-- Translation property: the idempotent Heyting skeleton of `A` is Stonean
iff `A` satisfies `(sneg (x ^ 2)) ^ 2 ⊔ (sneg ((sneg (x ^ 2)) ^ 2)) ^ 2 = ⊤`. -/
theorem idempotentHeyting_stone_iff {A : Type*} [NelsonLattice A] :
    (∀ a : IdempotentHeyting A, aᶜ ⊔ aᶜᶜ = ⊤) ↔
      ∀ x : A, (sneg (x ^ 2)) ^ 2 ⊔ (sneg ((sneg (x ^ 2)) ^ 2)) ^ 2 = ⊤ := by
  refine ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
  · have ha := congr_arg IdempotentHeyting.val (h ⟨x ^ 2, sq_idem x⟩)
    simpa [IdempotentHeyting.val_sup, IdempotentHeyting.val_compl,
      IdempotentHeyting.val_top] using ha
  · apply IdempotentHeyting.ext
    simpa [IdempotentHeyting.val_sup, IdempotentHeyting.val_compl,
      IdempotentHeyting.val_top, a.property] using h a.val

/-! ### Sendlewski's Lemma, Section 2 Errata, and Theorem `MappingNelsonHeyting` -/

/-- Sendlewski's cancellation lemma (`\label{SendlewskiBoolanResult}`(1)). -/
theorem sendlewski_part1 {A : Type*} [NelsonLattice A] {a b : A}
    (h₁ : a ^ 2 = b ^ 2) (h₂ : (sneg a) ^ 2 = (sneg b) ^ 2) : a = b :=
  NelsonLattice.eq_of_sq_eq_of_sneg_sq_eq h₁ h₂

/-- Repaired form of `\label{SendlewskiBoolanResult}`(2) for filters
`F ≤ canonicalBooleanFilter A`. -/
theorem sendlewski_part2_repaired {A : Type*} [NelsonLattice A]
    {F : BooleanFilter (IdempotentHeyting A)} (hF : F ≤ canonicalBooleanFilter A) {a b : A}
    (hab : (a ⊓ b) ^ 2 = ⊥)
    (hmem : (⟨a ^ 2 ⊔ b ^ 2, by rw [NelsonLattice.sup_sq_eq_sq_sup_sq, sq_idem, sq_idem]⟩ :
      IdempotentHeyting A) ∈ F) :
    ∃ c : A, c ^ 2 = a ^ 2 ∧ (sneg c) ^ 2 = b ^ 2 :=
  NelsonLattice.exists_sq_eq_and_sneg_sq_eq
    ((NelsonLattice.toPFilter_canonicalBooleanFilter A) ▸ BooleanFilter.le_def.mp hF) hab hmem

/-- **Erratum 1 counterexample**: `\label{SendlewskiBoolanResult}`(2) fails for general Boolean
filters on `AsNelson (Bool × Bool)` with `F = {x | x.val.val.1 = true}`, `a = ⟨(true, false)⟩`,
and `b = ⟨(false, false)⟩`. -/
theorem sendlewski_part2_counterexample :
    ∃ (A : Type) (_ : NelsonLattice A)
      (F : BooleanFilter (IdempotentHeyting A)) (a b : A),
      (a ⊓ b) ^ 2 = ⊥ ∧
      (⟨a ^ 2 ⊔ b ^ 2, by rw [NelsonLattice.sup_sq_eq_sq_sup_sq, sq_idem, sq_idem]⟩ :
        IdempotentHeyting A) ∈ F ∧
      ¬ ∃ c : A, c ^ 2 = a ^ 2 ∧ (sneg c) ^ 2 = b ^ 2 := by
  let A := AsNelson (Bool × Bool)
  let F : BooleanFilter (IdempotentHeyting A) :=
    { toPFilter := (IsPFilter.of_def (F := {x : IdempotentHeyting A | x.val.val.1 = true})
        ⟨⊤, rfl⟩
        (fun x hx y hy ↦ ⟨x ⊓ y, by
          change (x.val.val.1 && y.val.val.1) = true; simp_all, inf_le_left, inf_le_right⟩)
        (fun {x y} hxy hx ↦ by
          have hle : x.val.val.1 ≤ y.val.val.1 := (hxy : x.val.val ≤ y.val.val).1
          exact le_antisymm (Bool.le_true _) (hx ▸ hle))).toPFilter
      isBoolean' := isBooleanFilter_iff_sup_compl_mem.mpr fun x ↦ by
        change (x ⊔ xᶜ).val.val.1 = true
        rw [IdempotentHeyting.val_sup, IdempotentHeyting.val_compl, AsNelson.sq_eq_self,
          FLewAlgebra.sneg_eq_himp_bot]
        change (x.val.val ⊔ (x.val.val ⇨ ⊥)).1 = true
        rw [himp_bot, sup_compl_eq_top]; rfl }
  let a : A := ⟨(true, false)⟩; let b : A := ⟨(false, false)⟩
  refine ⟨A, inferInstance, F, a, b, ?_, ?_, ?_⟩
  · apply AsNelson.ext
    change ((true && false, false && false) : Bool × Bool) = (false, false); rfl
  · change ((true || false, false || false) : Bool × Bool).1 = true; rfl
  · rintro ⟨c, hc₁, hc₂⟩
    rw [AsNelson.sq_eq_self, AsNelson.sq_eq_self] at hc₁ hc₂
    have hc : c = a := hc₁; rw [hc] at hc₂
    have hfalse : (sneg a).val.2 = b.val.2 := congr_arg (fun z : A ↦ z.val.2) hc₂
    rw [FLewAlgebra.sneg_eq_himp_bot] at hfalse; revert hfalse; decide

/-- Positive part of Erratum 2: `sqSetoid` is a congruence for `(⊔, ⊓, *, nimp, wneg)`. -/
theorem sqSetoid_reduct_congruence {A : Type*} [NelsonLattice A] {a₁ a₂ b₁ b₂ : A}
    (ha : (sqSetoid A).r a₁ a₂) (hb : (sqSetoid A).r b₁ b₂) :
    (sqSetoid A).r (a₁ ⊔ b₁) (a₂ ⊔ b₂) ∧ (sqSetoid A).r (a₁ ⊓ b₁) (a₂ ⊓ b₂) ∧
    (sqSetoid A).r (a₁ * b₁) (a₂ * b₂) ∧ (sqSetoid A).r (nimp a₁ b₁) (nimp a₂ b₂) ∧
    (sqSetoid A).r (wneg a₁) (wneg a₂) :=
  NelsonLattice.sqSetoid_congr ha hb

/-- **Erratum 2 counterexample**: `sqSetoid` (`x ^ 2 = y ^ 2`) fails to preserve strong negation
`sneg` on `Order.NelsonThree` at `bot` and `mid`. -/
theorem sqSetoid_not_sneg_congruence :
    ∃ a b : NelsonThree,
      (sqSetoid NelsonThree).r a b ∧ ¬ (sqSetoid NelsonThree).r (sneg a) (sneg b) := by
  refine ⟨NelsonThree.bot, NelsonThree.mid, ?_, ?_⟩
  · rw [NelsonLattice.sqSetoid_rel]; decide
  · rw [NelsonLattice.sqSetoid_rel, FLewAlgebra.sneg_eq_himp_bot, FLewAlgebra.sneg_eq_himp_bot]
    decide

/-- Canonical Boolean filter `F^≡` on `SqQuotient A`. -/
def quotientBooleanFilter (A : Type*) [NelsonLattice A] : BooleanFilter (SqQuotient A) where
  toPFilter := NelsonLattice.quotientFilter A
  isBoolean' := isBooleanFilter_iff_sup_compl_mem.mpr fun q ↦ by
    induction q using SqQuotient.ind with
    | _ a =>
      have h : (SqQuotient.mk a ⊔ (SqQuotient.mk a)ᶜ : SqQuotient A) =
          SqQuotient.mk (a ⊔ sneg (a ^ 2)) := by
        rw [SqQuotient.mk_sup]; congr 1
        apply (sqQuotientOrderIso A).injective; apply IdempotentHeyting.ext
        rw [map_compl, NelsonLattice.sqQuotientOrderIso_mk,
          NelsonLattice.sqQuotientOrderIso_mk, IdempotentHeyting.val_compl]
      rw [h, NelsonLattice.mem_quotientFilter_mk_iff]
      refine ⟨a ^ 2 ⊔ sneg (a ^ 2),
        by simp only [NelsonLattice.sup_sq_eq_sq_sup_sq, sq_idem], ?_⟩
      rw [FLewAlgebra.sneg_sup, NelsonLattice.sneg_sneg]; exact inf_le_right.trans le_sup_left

/-- Underlying `PFilter` of `quotientBooleanFilter A` coincides with `quotientFilter A`. -/
theorem toPFilter_quotientBooleanFilter (A : Type*) [NelsonLattice A] :
    (quotientBooleanFilter A).toPFilter = NelsonLattice.quotientFilter A := by rfl

/-- Membership in `quotientBooleanFilter A` transfers to `canonicalBooleanFilter A`. -/
@[simp] theorem mem_quotientBooleanFilter_iff_canonical {A : Type*} [NelsonLattice A]
    (q : SqQuotient A) :
    q ∈ quotientBooleanFilter A ↔ sqQuotientOrderIso A q ∈ canonicalBooleanFilter A := by
  induction q using SqQuotient.ind with
  | _ z =>
    change SqQuotient.mk z ∈ NelsonLattice.quotientFilter A ↔
      sqQuotientOrderIso A (SqQuotient.mk z) ∈ canonicalBooleanFilter A
    rw [NelsonLattice.mem_quotientFilter_mk_iff, NelsonLattice.sqQuotientOrderIso_mk,
      NelsonLattice.mem_canonicalBooleanFilter_iff]
    change _ ↔ sqIdem z ∈ (NelsonLattice.canonicalFilter A : Set _)
    rw [NelsonLattice.setOf_mem_canonicalFilter_eq]; rfl

/-- Membership in `quotientBooleanFilter A` matches `{[a ⊔ sneg a]}` and `{[b] | sneg b ≤ b}`. -/
theorem mem_quotientBooleanFilter_iff {A : Type*} [NelsonLattice A] (q : SqQuotient A) :
    (q ∈ quotientBooleanFilter A ↔ ∃ a : A, q = SqQuotient.mk (a ⊔ sneg a)) ∧
    (q ∈ quotientBooleanFilter A ↔ ∃ b : A, q = SqQuotient.mk b ∧ sneg b ≤ b) := by
  induction q using SqQuotient.ind with
  | _ z =>
    change (SqQuotient.mk z ∈ NelsonLattice.quotientFilter A ↔ _) ∧
      (SqQuotient.mk z ∈ NelsonLattice.quotientFilter A ↔ _)
    rw [NelsonLattice.mem_quotientFilter_mk_iff]
    constructor
    · refine ⟨fun ⟨b, hzb, hle⟩ ↦ ⟨b, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a ⊔ sneg a, ?_, ?_⟩⟩
      · rw [sup_eq_left.mpr hle]; exact SqQuotient.mk_eq_mk_iff.mpr hzb
      · exact SqQuotient.mk_eq_mk_iff.mp ha
      · rw [FLewAlgebra.sneg_sup, NelsonLattice.sneg_sneg]; exact inf_le_right.trans le_sup_left
    · refine ⟨fun ⟨b, hzb, hle⟩ ↦ ⟨b, SqQuotient.mk_eq_mk_iff.mpr hzb, hle⟩,
        fun ⟨b, hzb, hle⟩ ↦ ⟨b, SqQuotient.mk_eq_mk_iff.mp hzb, hle⟩⟩

private noncomputable def canonicalToQuotientTwist {A : Type*} [NelsonLattice A] :
    NelsonEquiv (NelsonTwist (canonicalBooleanFilter A))
      (NelsonTwist (quotientBooleanFilter A)) :=
  twistEquivOfOrderIso (sqQuotientOrderIso A).symm fun x ↦ by
    rw [mem_quotientBooleanFilter_iff_canonical, OrderIso.apply_symm_apply]

private lemma fst_canonicalToQuotientTwist {A : Type*} [NelsonLattice A]
    (p : NelsonTwist (canonicalBooleanFilter A)) :
    (canonicalToQuotientTwist p).fst = (sqQuotientOrderIso A).symm p.fst := by
  let f : HeytingHom (IdempotentHeyting A) (SqQuotient A) := (sqQuotientOrderIso A).symm
  change (NelsonTwist.map f _ p).fst = _; rw [NelsonTwist.fst_map]; rfl

private lemma snd_canonicalToQuotientTwist {A : Type*} [NelsonLattice A]
    (p : NelsonTwist (canonicalBooleanFilter A)) :
    (canonicalToQuotientTwist p).snd = (sqQuotientOrderIso A).symm p.snd := by
  let f : HeytingHom (IdempotentHeyting A) (SqQuotient A) := (sqQuotientOrderIso A).symm
  change (NelsonTwist.map f _ p).snd = _; rw [NelsonTwist.snd_map]; rfl

/-- Explicit Nelson equivalence `A ≃ NelsonTwist (quotientBooleanFilter A)` sending `a` to
`(SqQuotient.mk a, SqQuotient.mk (sneg a))`. -/
noncomputable def quotientTwistEquiv (A : Type*) [NelsonLattice A] :
    NelsonEquiv A (NelsonTwist (quotientBooleanFilter A)) where
  toFun a := canonicalToQuotientTwist (NelsonTwist.canonicalEquiv A a)
  invFun q := (NelsonTwist.canonicalEquiv A).symm (canonicalToQuotientTwist.symm q)
  left_inv a := by simp
  right_inv q := by simp
  map_sup' a b := by simp
  map_inf' a b := by simp
  map_mul' a b := by simp
  map_himp' a b := by simp
  map_bot' := by simp

/-- Theorem `\label{MappingNelsonHeyting}`(1): `quotientTwistEquiv A` maps each `a : A` to
`(SqQuotient.mk a, SqQuotient.mk (sneg a))`. -/
theorem mappingNelsonHeyting_part1 (A : Type*) [NelsonLattice A] (a : A) :
    (quotientTwistEquiv A a).fst = SqQuotient.mk a ∧
      (quotientTwistEquiv A a).snd = SqQuotient.mk (sneg a) := by
  change (canonicalToQuotientTwist (NelsonTwist.canonicalEquiv A a)).fst = _ ∧
    (canonicalToQuotientTwist (NelsonTwist.canonicalEquiv A a)).snd = _
  rw [fst_canonicalToQuotientTwist, snd_canonicalToQuotientTwist,
    NelsonTwist.fst_canonicalEquiv, NelsonTwist.snd_canonicalEquiv,
    NelsonLattice.sqQuotientOrderIso_symm_apply, NelsonLattice.sqQuotientOrderIso_symm_apply]
  exact ⟨SqQuotient.mk_eq_mk_iff.mpr (sq_idem a),
    SqQuotient.mk_eq_mk_iff.mpr (sq_idem (sneg a))⟩

/-- Theorem `\label{MappingNelsonHeyting}`(2) (Odintsov): for any subalgebra `B` of
`NelsonTwist (fullBooleanFilter H)` with surjective first projection, the second projection is
also surjective, `F(B) := π₁({a ⊔ sneg a | a ∈ B})` equals `NelsonTwist.subalgebraFilter B hsurj`,
`D(H) ≤ F(B)`, and `B` coincides with `NelsonTwist F(B)`. -/
theorem mappingNelsonHeyting_part2 {H : Type*} [HeytingAlgebra H]
    (B : NelsonSubalgebra (NelsonTwist (fullBooleanFilter H)))
    (hsurj : ∀ x : H, ∃ a ∈ B, a.fst = x) :
    (∀ y : H, ∃ a ∈ B, a.snd = y) ∧
    ({u : H | ∃ a ∈ B, (a ⊔ sneg a).fst = u} =
      (NelsonTwist.subalgebraFilter B hsurj : Set H)) ∧
    denseFilter H ≤ (NelsonTwist.subalgebraFilter B hsurj).toPFilter ∧
    (B : Set (NelsonTwist (fullBooleanFilter H))) =
      {a | a.fst ⊔ a.snd ∈ NelsonTwist.subalgebraFilter B hsurj} ∧
    Nonempty (NelsonEquiv B (NelsonTwist (NelsonTwist.subalgebraFilter B hsurj))) := by
  refine ⟨fun y ↦ ?_, ?_,
    (isBooleanFilter_def _).mp (NelsonTwist.subalgebraFilter B hsurj).isBoolean,
    NelsonTwist.coe_subalgebra_eq_twist B hsurj, ⟨NelsonTwist.subalgebraEquiv B hsurj⟩⟩
  · obtain ⟨a, ha, haf⟩ := hsurj y
    exact ⟨sneg a, B.sneg_mem ha, by rw [NelsonTwist.snd_sneg, haf]⟩
  · ext u
    rw [SetLike.mem_coe, NelsonTwist.mem_subalgebraFilter_iff]
    simp only [Set.mem_ofPred_eq, NelsonTwist.fst_sup, NelsonTwist.fst_sneg]

end Papers.arxiv_2504_08109
