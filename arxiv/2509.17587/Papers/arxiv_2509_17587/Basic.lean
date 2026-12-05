module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Support
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Foundations for Groups with Exactly One Noncommutator

Formalizes the paper-independent structural lemmas from Skresanov ("On finite groups with
exactly one noncommutator", `arXiv:2509.17587v1`):

* `HasUniqueNoncommutator`: the predicate that a group has a unique element outside
  `commutatorSet G`, together with its unique witness `noncommutator` and basic API.
* Introduction lemma: the unique noncommutator `t` satisfies `t ^ 2 = 1` and `t ∈ Z(G)`, and any
  group with a unique noncommutator is either cyclic of order `2` or perfect (`commutator G = ⊤`).
* Conjugacy-class criterion: a central element `t ∈ Z(G)` is a commutator iff left
  multiplication by `t` fixes some conjugacy class in `ConjClasses G`.
* Doubling construction: for a group `G` with unique central noncommutator `t`, the quotient
  `DoublingGroup G ht := (G × G) ⧸ Subgroup.zpowers (t, t)` also has a unique noncommutator and
  strictly larger order whenever `2 < Nat.card G`.
* Infinite series & bounded-exponent group: iterating the doubling construction from a seed yields
  strictly increasing finite groups with unique noncommutator, and a restricted-support parity
  quotient yields an infinite bounded-exponent group with unique noncommutator.
-/

public section

namespace Papers.arxiv_2509_17587

open scoped commutatorElement

universe u

/-! ## 1. Groups with a unique noncommutator -/

/-- An element `x : G` lies in `commutatorSet G` iff `x = a⁻¹ * b⁻¹ * a * b` for some
`a, b : G`. -/
theorem mem_commutatorSet_iff_exists_inv_mul_inv_mul_mul {G : Type*} [Group G] {x : G} :
    x ∈ commutatorSet G ↔ ∃ a b : G, a⁻¹ * b⁻¹ * a * b = x := by
  rw [mem_commutatorSet_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a⁻¹, b⁻¹, by simp [commutatorElement_def]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a⁻¹, b⁻¹, by simp [commutatorElement_def]⟩

/-- A group `G` has a unique noncommutator if there is a unique element `t : G` outside
`commutatorSet G`. -/
def HasUniqueNoncommutator (G : Type*) [Group G] : Prop :=
  ∃! t : G, t ∉ commutatorSet G

/-- Definitional unfolding of `HasUniqueNoncommutator`. -/
theorem hasUniqueNoncommutator_def {G : Type*} [Group G] :
    HasUniqueNoncommutator G = (∃! t : G, t ∉ commutatorSet G) := by
  rw [HasUniqueNoncommutator]

/-- Characterization of `HasUniqueNoncommutator` as `∃! t, t ∉ commutatorSet G`. -/
@[simp]
theorem hasUniqueNoncommutator_iff {G : Type*} [Group G] :
    HasUniqueNoncommutator G ↔ ∃! t : G, t ∉ commutatorSet G := by
  rw [HasUniqueNoncommutator]

/-- A group has a unique noncommutator iff the complement of `commutatorSet G` has cardinality
`1`. -/
theorem hasUniqueNoncommutator_iff_card_compl_eq_one {G : Type*} [Group G] :
    HasUniqueNoncommutator G ↔ Nat.card { x : G // x ∉ commutatorSet G } = 1 := by
  rw [hasUniqueNoncommutator_def, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨t, ht, hunique⟩
    exact ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ((hunique x hx).trans (hunique y hy).symm)⟩,
      ⟨⟨t, ht⟩⟩⟩
  · rintro ⟨hsub, ⟨⟨t, ht⟩⟩⟩
    exact ⟨t, ht, fun x hx => congrArg Subtype.val (hsub.elim ⟨x, hx⟩ ⟨t, ht⟩)⟩

/-- For a finite group `G`, `HasUniqueNoncommutator G` holds iff the `Finset` of elements outside
`commutatorSet G` has cardinality `1`. -/
theorem hasUniqueNoncommutator_iff_card_filter_eq_one (G : Type*) [Group G] [Fintype G]
    [DecidablePred (· ∈ commutatorSet G)] :
    HasUniqueNoncommutator G ↔ (Finset.univ.filter fun x : G ↦ x ∉ commutatorSet G).card = 1 := by
  rw [hasUniqueNoncommutator_def, Finset.card_eq_one]
  refine exists_congr fun t ↦ ?_
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨ht, hu⟩ x ↦ ⟨hu x, fun h ↦ h ▸ ht⟩,
    fun h ↦ ⟨(h t).mpr rfl, fun y hy ↦ (h y).mp hy⟩⟩

/-- The unique element of `G` outside `commutatorSet G`. -/
noncomputable def noncommutator {G : Type*} [Group G] (h : HasUniqueNoncommutator G) : G :=
  (hasUniqueNoncommutator_def.mp h).choose

/-- The witness `noncommutator h` does not lie in `commutatorSet G`. -/
theorem noncommutator_not_mem {G : Type*} [Group G] (h : HasUniqueNoncommutator G) :
    noncommutator h ∉ commutatorSet G :=
  (hasUniqueNoncommutator_def.mp h).choose_spec.1

/-- Any element outside `commutatorSet G` equals `noncommutator h`. -/
theorem noncommutator_unique {G : Type*} [Group G] (h : HasUniqueNoncommutator G) {x : G}
    (hx : x ∉ commutatorSet G) : x = noncommutator h :=
  (hasUniqueNoncommutator_def.mp h).choose_spec.2 x hx

/-- Every element distinct from `noncommutator h` lies in `commutatorSet G`. -/
theorem mem_commutatorSet_of_ne_noncommutator {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) {x : G} (hx : x ≠ noncommutator h) : x ∈ commutatorSet G := by
  by_contra hnot
  exact hx (noncommutator_unique h hnot)

/-- An element lies in `commutatorSet G` iff it differs from `noncommutator h`. -/
theorem mem_commutatorSet_iff_ne_noncommutator {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) {x : G} : x ∈ commutatorSet G ↔ x ≠ noncommutator h :=
  ⟨fun hmem heq => noncommutator_not_mem h (heq ▸ hmem), mem_commutatorSet_of_ne_noncommutator h⟩

/-- The unique noncommutator cannot be `1`, since `1 ∈ commutatorSet G`. -/
theorem noncommutator_ne_one {G : Type*} [Group G] (h : HasUniqueNoncommutator G) :
    noncommutator h ≠ 1 := by
  intro heq
  exact noncommutator_not_mem h (heq ▸ one_mem_commutatorSet G)

private theorem map_mem_commutatorSet_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {x : G} : e x ∈ commutatorSet H ↔ x ∈ commutatorSet G := by
  constructor
  · rintro ⟨c, d, hcd⟩
    refine ⟨e.symm c, e.symm d, ?_⟩
    rw [← map_commutatorElement, hcd, e.symm_apply_apply]
  · rintro ⟨a, b, rfl⟩
    exact ⟨e a, e b, (map_commutatorElement e a b).symm⟩

/-- Having a unique noncommutator transfers across multiplicative equivalences. -/
theorem HasUniqueNoncommutator.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : HasUniqueNoncommutator G) : HasUniqueNoncommutator H := by
  rw [hasUniqueNoncommutator_def]
  refine ⟨e (noncommutator h), ?_, ?_⟩
  · dsimp only
    rw [map_mem_commutatorSet_iff e]
    exact noncommutator_not_mem h
  · intro y hy
    have hy' : e.symm y ∉ commutatorSet G := by
      intro hmem
      exact hy (by simpa [map_mem_commutatorSet_iff] using hmem)
    have heq := noncommutator_unique h hy'
    exact (e.apply_symm_apply y).symm.trans (congrArg e heq)

/-- Having a unique noncommutator is invariant under multiplicative equivalences. -/
theorem HasUniqueNoncommutator.iff_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasUniqueNoncommutator G ↔ HasUniqueNoncommutator H :=
  ⟨HasUniqueNoncommutator.of_mulEquiv e, HasUniqueNoncommutator.of_mulEquiv e.symm⟩

/-- Multiplicative equivalences carry `noncommutator` to `noncommutator`. -/
theorem noncommutator_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : HasUniqueNoncommutator G) :
    noncommutator (h.of_mulEquiv e) = e (noncommutator h) := by
  symm
  apply noncommutator_unique (h.of_mulEquiv e)
  rw [map_mem_commutatorSet_iff]
  exact noncommutator_not_mem h

/-! ## 2. Introduction lemma: order two, centrality, and perfectness -/

/-- The unique noncommutator is its own inverse, because the inverse of a commutator is a
commutator. -/
theorem HasUniqueNoncommutator.inv_noncommutator {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) : (noncommutator h)⁻¹ = noncommutator h := by
  apply noncommutator_unique h
  rintro ⟨a, b, hab⟩
  apply noncommutator_not_mem h
  refine ⟨b, a, ?_⟩
  rw [← commutatorElement_inv, hab, inv_inv]

/-- The unique noncommutator has square `1`. -/
theorem HasUniqueNoncommutator.sq_eq_one {G : Type*} [Group G] (h : HasUniqueNoncommutator G) :
    (noncommutator h) ^ 2 = 1 := by
  rw [sq, ← inv_eq_iff_mul_eq_one]
  exact h.inv_noncommutator

/-- The unique noncommutator lies in the center `Subgroup.center G`. -/
theorem HasUniqueNoncommutator.mem_center {G : Type*} [Group G] (h : HasUniqueNoncommutator G) :
    noncommutator h ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hconj : g * noncommutator h * g⁻¹ ∉ commutatorSet G := by
    rintro ⟨a, b, hab⟩
    apply noncommutator_not_mem h
    refine ⟨g⁻¹ * a * (g⁻¹)⁻¹, g⁻¹ * b * (g⁻¹)⁻¹, ?_⟩
    rw [← conjugate_commutatorElement, hab]
    simp [mul_assoc]
  exact mul_inv_eq_iff_eq_mul.mp (noncommutator_unique h hconj)

/-- A group with a unique noncommutator is either cyclic of order `2` or perfect
(`commutator G = ⊤`). -/
theorem HasUniqueNoncommutator.isCyclic_card_two_or_commutator_eq_top {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) : (IsCyclic G ∧ Nat.card G = 2) ∨ commutator G = ⊤ := by
  by_cases htop : commutator G = ⊤
  · exact Or.inr htop
  · left
    have hne : ∃ g : G, g ∉ commutator G := by
      by_contra hforall
      push Not at hforall
      exact htop (eq_top_iff.mpr fun x _ => hforall x)
    obtain ⟨g, hg⟩ := hne
    have hg_nc : g ∉ commutatorSet G := fun hmem =>
      hg (commutator_eq_closure G ▸ Subgroup.subset_closure hmem)
    have hg_eq : g = noncommutator h := noncommutator_unique h hg_nc
    have hcomm_bot : commutator G = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      have hgc : g * c ∉ commutator G := fun hmem =>
        hg (((commutator G).mul_mem_cancel_right hc).mp hmem)
      have hgc_nc : g * c ∉ commutatorSet G := fun hmem =>
        hgc (commutator_eq_closure G ▸ Subgroup.subset_closure hmem)
      have hgc_eq : g * c = noncommutator h := noncommutator_unique h hgc_nc
      rw [← hg_eq] at hgc_eq
      exact mul_left_cancel (hgc_eq.trans (mul_one g).symm)
    have huniv : ∀ x : G, x = 1 ∨ x = noncommutator h := by
      intro x
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · right
        apply noncommutator_unique h
        intro hmem
        have hx_comm : x ∈ commutator G :=
          commutator_eq_closure G ▸ Subgroup.subset_closure hmem
        rw [hcomm_bot, Subgroup.mem_bot] at hx_comm
        exact hx1 hx_comm
    have hne1 : noncommutator h ≠ 1 := noncommutator_ne_one h
    classical
    let e : G ≃ Bool :=
      { toFun := fun x => if x = 1 then false else true
        invFun := fun b => if b then noncommutator h else 1
        left_inv := fun x => by
          rcases huniv x with rfl | rfl
          · simp
          · simp [hne1]
        right_inv := fun b => by
          cases b <;> simp [hne1] }
    have hcard : Nat.card G = 2 := by
      rw [Nat.card_congr e]
      simp
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨isCyclic_of_prime_card hcard, hcard⟩

/-- A group with a unique noncommutator and cardinality strictly greater than `2` is perfect. -/
theorem HasUniqueNoncommutator.commutator_eq_top_of_two_lt_card {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) (hcard : 2 < Nat.card G) : commutator G = ⊤ := by
  rcases h.isCyclic_card_two_or_commutator_eq_top with ⟨_, h2⟩ | htop
  · omega
  · exact htop

/-- A group with a unique noncommutator and cardinality strictly greater than `2` is
nonabelian. -/
theorem HasUniqueNoncommutator.not_isMulCommutative_of_two_lt_card {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) (hcard : 2 < Nat.card G) : ¬ IsMulCommutative G := by
  intro hcomm
  have htop : commutator G = ⊤ := h.commutator_eq_top_of_two_lt_card hcard
  have hbot : commutator G = ⊥ := commutator_eq_bot G
  have hsub : Subsingleton G := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Subgroup G) := hbot ▸ htop ▸ Subgroup.mem_top x
    have hy : y ∈ (⊥ : Subgroup G) := hbot ▸ htop ▸ Subgroup.mem_top y
    rw [Subgroup.mem_bot] at hx hy
    rw [hx, hy]
  have h1 : Nat.card G = 1 := Nat.card_unique
  omega

/-- A finite nonabelian group has order strictly greater than `2`. -/
theorem two_lt_card_of_not_isMulCommutative {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) : 2 < Nat.card G := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  by_contra hle
  push Not at hle
  have hcases : Nat.card G = 1 ∨ Nat.card G = 2 := by omega
  rcases hcases with h1 | h2
  · have hsub : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hnc inferInstance
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card h2
    exact hnc inferInstance

/-- For a finite group with a unique noncommutator, having order `> 2` is equivalent to being
nonabelian. -/
theorem HasUniqueNoncommutator.two_lt_card_iff_not_isMulCommutative {G : Type*} [Group G]
    [Finite G] (h : HasUniqueNoncommutator G) : 2 < Nat.card G ↔ ¬ IsMulCommutative G :=
  ⟨h.not_isMulCommutative_of_two_lt_card, two_lt_card_of_not_isMulCommutative⟩

/-! ## 3. Conjugacy-class action criterion (Section 2) -/

/-- Left multiplication by a central element `t ∈ Z(G)` induces an action on `ConjClasses G`. -/
def centerConjAct {G : Type*} [Group G] (t : G) (ht : t ∈ Subgroup.center G) :
    ConjClasses G → ConjClasses G :=
  Quotient.lift (fun g => ConjClasses.mk (t * g)) fun a b hab => by
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    obtain ⟨c, hc⟩ := isConj_iff.mp hab
    refine isConj_iff.mpr ⟨c, ?_⟩
    have hct : c * t = t * c := Subgroup.mem_center_iff.mp ht c
    calc
      c * (t * a) * c⁻¹ = c * t * a * c⁻¹ := by simp [mul_assoc]
      _ = t * c * a * c⁻¹ := by rw [hct]
      _ = t * (c * a * c⁻¹) := by simp [mul_assoc]
      _ = t * b := by rw [hc]

/-- Evaluation of `centerConjAct` on a conjugacy class representative. -/
@[simp]
theorem centerConjAct_mk {G : Type*} [Group G] {t : G} (ht : t ∈ Subgroup.center G) (g : G) :
    centerConjAct t ht (ConjClasses.mk g) = ConjClasses.mk (t * g) := by
  rw [centerConjAct, ← ConjClasses.quotient_mk_eq_mk]
  exact Quotient.lift_mk _ _ g

/-- The identity element acts trivially on conjugacy classes. -/
@[simp]
theorem centerConjAct_one {G : Type*} [Group G] (h1 : (1 : G) ∈ Subgroup.center G)
    (c : ConjClasses G) : centerConjAct (1 : G) h1 c = c := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  simp

/-- Composition law for `centerConjAct`. -/
theorem centerConjAct_mul {G : Type*} [Group G] {t₁ t₂ : G} (ht₁ : t₁ ∈ Subgroup.center G)
    (ht₂ : t₂ ∈ Subgroup.center G) (c : ConjClasses G) :
    centerConjAct (t₁ * t₂) ((Subgroup.center G).mul_mem ht₁ ht₂) c =
      centerConjAct t₁ ht₁ (centerConjAct t₂ ht₂ c) := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
  simp [mul_assoc]

/-- A central element `t ∈ Z(G)` is a commutator iff `centerConjAct t ht` fixes some conjugacy
class. -/
theorem mem_commutatorSet_iff_exists_fixed_conjClass {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) :
    t ∈ commutatorSet G ↔ ∃ c : ConjClasses G, centerConjAct t ht c = c := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨ConjClasses.mk b, ?_⟩
    rw [centerConjAct_mk, ConjClasses.mk_eq_mk_iff_isConj]
    refine IsConj.symm (isConj_iff.mpr ⟨a, ?_⟩)
    simp [commutatorElement_def, mul_assoc]
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := ConjClasses.exists_rep c
    rw [centerConjAct_mk, ConjClasses.mk_eq_mk_iff_isConj] at hc
    obtain ⟨a, ha⟩ := isConj_iff.mp hc.symm
    refine ⟨a, b, ?_⟩
    rw [commutatorElement_def, ha]
    simp [mul_assoc]

/-- A central element `t ∈ Z(G)` is not a commutator iff `centerConjAct t ht` has no fixed
conjugacy class. -/
theorem not_mem_commutatorSet_iff_forall_centerConjAct_ne {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) :
    t ∉ commutatorSet G ↔ ∀ c : ConjClasses G, centerConjAct t ht c ≠ c := by
  rw [mem_commutatorSet_iff_exists_fixed_conjClass ht]
  push Not
  rfl

/-! ## 4. Doubling construction (Corollary) -/

/-- The diagonal subgroup generated by `(t, t)` in `G × G` for a central element `t`. -/
def doublingDiagSubgroup (G : Type*) [Group G] {t : G} (_ht : t ∈ Subgroup.center G) :
    Subgroup (G × G) :=
  Subgroup.zpowers (t, t)

/-- Definitional unfolding of `doublingDiagSubgroup`. -/
theorem doublingDiagSubgroup_def (G : Type*) [Group G] {t : G} (ht : t ∈ Subgroup.center G) :
    doublingDiagSubgroup G ht = Subgroup.zpowers (t, t) := by
  rw [doublingDiagSubgroup]

/-- Membership characterization for `doublingDiagSubgroup`. -/
@[simp]
theorem mem_doublingDiagSubgroup_iff {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) {x : G × G} :
    x ∈ doublingDiagSubgroup G ht ↔ x ∈ Subgroup.zpowers (t, t) := by
  rw [doublingDiagSubgroup]

/-- Since `t ∈ Z(G)`, `(t, t)` is central in `G × G`, so `doublingDiagSubgroup G ht` is
normal. -/
instance instNormalDoublingDiagSubgroup {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) : (doublingDiagSubgroup G ht).Normal where
  conj_mem x hx g := by
    rw [mem_doublingDiagSubgroup_iff] at hx ⊢
    obtain ⟨k, rfl⟩ := hx
    have hcomm : g * (t, t) = (t, t) * g := by
      ext
      · exact Subgroup.mem_center_iff.mp ht g.1
      · exact Subgroup.mem_center_iff.mp ht g.2
    have hcomm_zpow : g * (t, t) ^ k = (t, t) ^ k * g :=
      Commute.zpow_right hcomm k
    rw [hcomm_zpow, mul_inv_cancel_right]
    exact ⟨k, rfl⟩

/-- The doubled group `(G × G) ⧸ ⟨(t, t)⟩`. -/
abbrev DoublingGroup (G : Type*) [Group G] {t : G} (ht : t ∈ Subgroup.center G) :=
  (G × G) ⧸ doublingDiagSubgroup G ht

private theorem mem_zpowers_pair_iff {G : Type*} [Group G] {t : G} (ht_sq : t ^ 2 = 1)
    {x : G × G} : x ∈ Subgroup.zpowers (t, t) ↔ x = 1 ∨ x = (t, t) := by
  constructor
  · rintro ⟨k, rfl⟩
    have hsq : (t, t) ^ (2 : ℤ) = 1 := by
      ext <;> simp [ht_sq]
    dsimp only
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers (t, t)

/-- Order of `DoublingGroup G ht` when `G` is finite and `t` is a central involution. -/
theorem card_doublingGroup {G : Type*} [Group G] [Finite G] {t : G}
    (ht : t ∈ Subgroup.center G) (ht_sq : t ^ 2 = 1) (ht_ne : t ≠ 1) :
    Nat.card (DoublingGroup G ht) = Nat.card G ^ 2 / 2 := by
  have hord : orderOf (t, t) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime ?_ ?_
    · ext <;> simp [ht_sq]
    · intro h1
      exact ht_ne (congrArg Prod.fst h1)
  have hsub_card : Nat.card (doublingDiagSubgroup G ht) = 2 := by
    rw [doublingDiagSubgroup_def, Nat.card_zpowers, hord]
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, hsub_card, Nat.card_prod, sq]

/-- When `2 < Nat.card G`, the doubling group has strictly larger order than `G`. -/
theorem card_lt_card_doublingGroup {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) (ht_sq : t ^ 2 = 1) (ht_ne : t ≠ 1)
    (hcard : 2 < Nat.card G) :
    Nat.card G < Nat.card (DoublingGroup G ht) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rw [card_doublingGroup ht ht_sq ht_ne]
  have h3 : 3 ≤ Nat.card G := hcard
  have hmul : 2 * Nat.card G + 2 ≤ Nat.card G ^ 2 := by
    rw [sq]
    have : 3 * Nat.card G ≤ Nat.card G * Nat.card G := Nat.mul_le_mul_right _ h3
    omega
  exact (Nat.lt_div_iff_mul_lt (by decide : 0 < 2)).mpr (by omega)

/-- The image of `(t, 1)` in `DoublingGroup G ht`. -/
def doublingNoncommutator (G : Type*) [Group G] {t : G} (ht : t ∈ Subgroup.center G) :
    DoublingGroup G ht :=
  QuotientGroup.mk (t, 1)

/-- Definitional unfolding of `doublingNoncommutator`. -/
theorem doublingNoncommutator_def (G : Type*) [Group G] {t : G} (ht : t ∈ Subgroup.center G) :
    doublingNoncommutator G ht = QuotientGroup.mk (t, 1) := by
  rw [doublingNoncommutator]

/-- If `t` is an involution outside `commutatorSet G`, then `(t, 1)T` is not a commutator in
`DoublingGroup G ht`. -/
theorem doublingNoncommutator_not_mem_commutatorSet {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) (ht_sq : t ^ 2 = 1) (ht_not : t ∉ commutatorSet G) :
    doublingNoncommutator G ht ∉ commutatorSet (DoublingGroup G ht) := by
  rintro ⟨a, b, hab⟩
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := QuotientGroup.mk_surjective b
  rw [commutatorElement_def, doublingNoncommutator_def, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul] at hab
  have hmem : (t, 1)⁻¹ * (a₁ * b₁ * a₁⁻¹ * b₁⁻¹, a₂ * b₂ * a₂⁻¹ * b₂⁻¹) ∈
      doublingDiagSubgroup G ht := by
    rw [← QuotientGroup.eq]
    simpa [mul_assoc] using hab.symm
  rw [mem_doublingDiagSubgroup_iff, mem_zpowers_pair_iff ht_sq] at hmem
  have ht_inv : t⁻¹ = t := by
    rw [inv_eq_iff_mul_eq_one, ← sq, ht_sq]
  rcases hmem with h1 | htt
  · have hfst : t⁻¹ * (a₁ * b₁ * a₁⁻¹ * b₁⁻¹) = 1 := congrArg Prod.fst h1
    rw [ht_inv, mul_eq_one_iff_eq_inv] at hfst
    refine ht_not ⟨b₁, a₁, ?_⟩
    rw [← commutatorElement_inv, commutatorElement_def, ← hfst]
  · have hsnd : a₂ * b₂ * a₂⁻¹ * b₂⁻¹ = t := by
      simpa using congrArg Prod.snd htt
    exact ht_not ⟨a₂, b₂, hsnd⟩

/-- Every element of `DoublingGroup G ht` distinct from `(t, 1)T` is a commutator whenever
every element of `G` distinct from `t` is a commutator. -/
theorem mem_commutatorSet_of_ne_doublingNoncommutator {G : Type*} [Group G] {t : G}
    (ht : t ∈ Subgroup.center G) (ht_sq : t ^ 2 = 1)
    (h_others : ∀ x : G, x ≠ t → x ∈ commutatorSet G)
    {z : DoublingGroup G ht} (hz : z ≠ doublingNoncommutator G ht) :
    z ∈ commutatorSet (DoublingGroup G ht) := by
  have mk_comm : ∀ x y : G, x ∈ commutatorSet G → y ∈ commutatorSet G →
      (QuotientGroup.mk (x, y) : DoublingGroup G ht) ∈ commutatorSet (DoublingGroup G ht) := by
    rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨QuotientGroup.mk (a₁, a₂), QuotientGroup.mk (b₁, b₂), ?_⟩
    rw [commutatorElement_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    rfl
  by_cases ht1 : t = 1
  · obtain ⟨⟨x, y⟩, rfl⟩ := QuotientGroup.mk_surjective z
    have hcomm_all : ∀ u : G, u ∈ commutatorSet G := by
      intro u
      by_cases hu : u = 1
      · exact hu ▸ one_mem_commutatorSet G
      · exact h_others u (ht1 ▸ hu)
    exact mk_comm x y (hcomm_all x) (hcomm_all y)
  · have htt_one : (QuotientGroup.mk (t, t) : DoublingGroup G ht) = 1 := by
      rw [QuotientGroup.eq_one_iff, mem_doublingDiagSubgroup_iff]
      exact Subgroup.mem_zpowers (t, t)
    have ht_mul : t * t = 1 := by
      rw [← sq, ht_sq]
    obtain ⟨⟨x, y⟩, rfl⟩ := QuotientGroup.mk_surjective z
    by_cases hx : x = t
    · have hy1 : y ≠ 1 := by
        intro hy1
        apply hz
        rw [hx, hy1, doublingNoncommutator_def]
      have hyt : y * t ≠ t := fun h => hy1 (mul_eq_right.mp h)
      have hshift : (QuotientGroup.mk (x, y) : DoublingGroup G ht) =
          QuotientGroup.mk (1, y * t) := by
        calc
          (QuotientGroup.mk (x, y) : DoublingGroup G ht) =
              QuotientGroup.mk (t, y) := by rw [hx]
          _ = QuotientGroup.mk (t, y) * QuotientGroup.mk (t, t) := by rw [htt_one, mul_one]
          _ = QuotientGroup.mk (t * t, y * t) := rfl
          _ = QuotientGroup.mk (1, y * t) := by rw [ht_mul]
      rw [hshift]
      exact mk_comm 1 (y * t) (one_mem_commutatorSet G) (h_others (y * t) hyt)
    · by_cases hy : y = t
      · have hx1 : x ≠ 1 := by
          intro hx1
          apply hz
          rw [doublingNoncommutator_def]
          calc
            (QuotientGroup.mk (x, y) : DoublingGroup G ht) =
                QuotientGroup.mk (1, t) := by rw [hx1, hy]
            _ = QuotientGroup.mk (1, t) * QuotientGroup.mk (t, t) := by rw [htt_one, mul_one]
            _ = QuotientGroup.mk (1 * t, t * t) := rfl
            _ = QuotientGroup.mk (t, 1) := by rw [one_mul, ht_mul]
        have hxt : x * t ≠ t := fun h => hx1 (mul_eq_right.mp h)
        have hshift : (QuotientGroup.mk (x, y) : DoublingGroup G ht) =
            QuotientGroup.mk (x * t, 1) := by
          calc
            (QuotientGroup.mk (x, y) : DoublingGroup G ht) =
                QuotientGroup.mk (x, t) := by rw [hy]
            _ = QuotientGroup.mk (x, t) * QuotientGroup.mk (t, t) := by rw [htt_one, mul_one]
            _ = QuotientGroup.mk (x * t, t * t) := rfl
            _ = QuotientGroup.mk (x * t, 1) := by rw [ht_mul]
        rw [hshift]
        exact mk_comm (x * t) 1 (h_others (x * t) hxt) (one_mem_commutatorSet G)
      · exact mk_comm x y (h_others x hx) (h_others y hy)

/-- If `G` has a unique noncommutator, so does `DoublingGroup G h.mem_center`. -/
theorem hasUniqueNoncommutator_doublingGroup {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) : HasUniqueNoncommutator (DoublingGroup G h.mem_center) := by
  refine ⟨doublingNoncommutator G h.mem_center, ?_, ?_⟩
  · exact doublingNoncommutator_not_mem_commutatorSet h.mem_center h.sq_eq_one
      (noncommutator_not_mem h)
  · intro z hz
    by_contra hne
    exact hz (mem_commutatorSet_of_ne_doublingNoncommutator h.mem_center h.sq_eq_one
      (fun x hx => mem_commutatorSet_of_ne_noncommutator h hx) hne)

/-- The unique noncommutator of `DoublingGroup G h.mem_center` is `(t, 1)T`. -/
theorem noncommutator_doublingGroup {G : Type*} [Group G] (h : HasUniqueNoncommutator G) :
    noncommutator (hasUniqueNoncommutator_doublingGroup h) =
      doublingNoncommutator G h.mem_center := by
  symm
  apply noncommutator_unique (hasUniqueNoncommutator_doublingGroup h)
  exact doublingNoncommutator_not_mem_commutatorSet h.mem_center h.sq_eq_one
    (noncommutator_not_mem h)

/-! ## 5. Infinite series and bounded-exponent construction -/

private structure GroupSeed : Type (u + 1) where
  carrier : Type u
  grp : Group carrier
  fin : Finite carrier
  uniq : @HasUniqueNoncommutator carrier grp
  gt_two : 2 < Nat.card carrier

private noncomputable def nextGroupSeed (s : GroupSeed.{u}) : GroupSeed.{u} :=
  let _ := s.grp
  let _ := s.fin
  { carrier := DoublingGroup s.carrier s.uniq.mem_center
    grp := inferInstance
    fin := inferInstance
    uniq := hasUniqueNoncommutator_doublingGroup s.uniq
    gt_two := lt_trans s.gt_two (card_lt_card_doublingGroup s.uniq.mem_center
      s.uniq.sq_eq_one (noncommutator_ne_one s.uniq) s.gt_two) }

private noncomputable def iterGroupSeed (s₀ : GroupSeed.{u}) : ℕ → GroupSeed.{u}
  | 0 => s₀
  | n + 1 => nextGroupSeed (iterGroupSeed s₀ n)

private theorem iterGroupSeed_card_lt (s₀ : GroupSeed.{u}) (n : ℕ) :
    Nat.card (iterGroupSeed s₀ n).carrier < Nat.card (iterGroupSeed s₀ (n + 1)).carrier := by
  let s := iterGroupSeed s₀ n
  let _ := s.grp
  let _ := s.fin
  exact card_lt_card_doublingGroup s.uniq.mem_center s.uniq.sq_eq_one
    (noncommutator_ne_one s.uniq) s.gt_two

/-- Iterating the doubling construction from a seed finite group `G₀` of order `> 2` yields a
sequence of finite groups with strictly increasing cardinalities, each having a unique
noncommutator. -/
theorem exists_strictMono_unique_noncommutator_of_seed {G₀ : Type u} [Group G₀] [Finite G₀]
    (h₀ : HasUniqueNoncommutator G₀) (hcard : 2 < Nat.card G₀) :
    ∃ f : ℕ → Σ G : Type u, Group G,
      (∀ n, let _ : Group (f n).1 := (f n).2
        Finite (f n).1 ∧ HasUniqueNoncommutator (f n).1) ∧
      StrictMono (fun n => Nat.card (f n).1) := by
  let s₀ : GroupSeed.{u} := ⟨G₀, ‹_›, ‹_›, h₀, hcard⟩
  refine ⟨fun n => ⟨(iterGroupSeed s₀ n).carrier, (iterGroupSeed s₀ n).grp⟩, ?_, ?_⟩
  · intro n
    exact ⟨(iterGroupSeed s₀ n).fin, (iterGroupSeed s₀ n).uniq⟩
  · exact strictMono_nat_of_lt_succ (iterGroupSeed_card_lt s₀)

/-- Given a finite seed group `G₀` of order `> 2` with a unique noncommutator, there exist
arbitrarily large finite groups with a unique noncommutator. -/
theorem exists_infinitely_many_finite_unique_noncommutator_of_seed {G₀ : Type u} [Group G₀]
    [Finite G₀] (h₀ : HasUniqueNoncommutator G₀) (hcard : 2 < Nat.card G₀) :
    ∀ N : ℕ, ∃ (G : Type u) (_ : Group G) (_ : Finite G),
      N < Nat.card G ∧ HasUniqueNoncommutator G := by
  obtain ⟨f, hprop, hmono⟩ :=
    exists_strictMono_unique_noncommutator_of_seed h₀ hcard
  intro N
  obtain ⟨hgfin, hguniq⟩ := hprop (N + 1)
  have hle : N + 1 ≤ Nat.card (f (N + 1)).1 := hmono.id_le (N + 1)
  exact ⟨(f (N + 1)).1, (f (N + 1)).2, hgfin, by omega, hguniq⟩

private def finSupportSubgroup (G₀ : Type u) [Group G₀] : Subgroup (ℕ → G₀) where
  carrier := { f | f.mulSupport.Finite }
  mul_mem' hf hg := (hf.union hg).subset (Function.mulSupport_mul _ _)
  one_mem' := by simp [Function.mulSupport_one]
  inv_mem' hf := by simpa [Function.mulSupport_inv] using hf

private def mulSingleFinSupport {G₀ : Type u} [Group G₀] (k : ℕ) (x : G₀) :
    finSupportSubgroup G₀ :=
  ⟨fun i => if i = k then x else 1, by
    refine (Set.finite_singleton k).subset ?_
    intro i hi
    simp only [Function.mem_mulSupport, ne_eq] at hi
    split_ifs at hi with heq
    · exact heq
    · exact False.elim (hi rfl)⟩

private noncomputable def suppFinset {G₀ : Type u} [Group G₀]
    (f : finSupportSubgroup G₀) : Finset ℕ :=
  f.2.toFinset

private theorem mem_suppFinset {G₀ : Type u} [Group G₀] (f : finSupportSubgroup G₀) {i : ℕ} :
    i ∈ suppFinset f ↔ f.1 i ≠ 1 :=
  (Set.Finite.mem_toFinset f.2).trans Function.mem_mulSupport

private noncomputable def chi {G₀ : Type u} (t₀ x : G₀) : ZMod 2 := by
  classical
  exact if x = t₀ then 1 else 0

private theorem chi_self {G₀ : Type u} (t₀ : G₀) : chi t₀ t₀ = 1 := by
  classical
  change (if t₀ = t₀ then (1 : ZMod 2) else 0) = 1
  simp

private theorem chi_of_ne {G₀ : Type u} {t₀ x : G₀} (hx : x ≠ t₀) : chi t₀ x = 0 := by
  classical
  change (if x = t₀ then (1 : ZMod 2) else 0) = 0
  simp [hx]

private noncomputable def noncommParity {G₀ : Type u} [Group G₀] (t₀ : G₀)
    (f : finSupportSubgroup G₀) : ZMod 2 :=
  ∑ i ∈ suppFinset f, chi t₀ (f.1 i)

private theorem noncommParity_eq_sum_of_subset {G₀ : Type u} [Group G₀] {t₀ : G₀}
    (ht_ne : t₀ ≠ 1) (f : finSupportSubgroup G₀) {s : Finset ℕ}
    (hs : suppFinset f ⊆ s) :
    noncommParity t₀ f = ∑ i ∈ s, chi t₀ (f.1 i) := by
  unfold noncommParity
  refine Finset.sum_subset hs fun i _ hi => ?_
  have hi' : f.1 i = 1 := by
    by_contra hne
    exact hi ((mem_suppFinset f).mpr hne)
  rw [hi']
  exact chi_of_ne ht_ne.symm

private theorem noncommParity_mul {G₀ : Type u} [Group G₀] {t₀ : G₀} (ht_sq : t₀ ^ 2 = 1)
    (ht_ne : t₀ ≠ 1) {f g : finSupportSubgroup G₀}
    (hf : ∀ i, f.1 i = 1 ∨ f.1 i = t₀) (hg : ∀ i, g.1 i = 1 ∨ g.1 i = t₀) :
    noncommParity t₀ (f * g) = noncommParity t₀ f + noncommParity t₀ g := by
  let s := suppFinset f ∪ suppFinset g
  have hfs : suppFinset f ⊆ s := Finset.subset_union_left
  have hgs : suppFinset g ⊆ s := Finset.subset_union_right
  have hfgs : suppFinset (f * g) ⊆ s := by
    intro i hi
    rw [mem_suppFinset] at hi
    have hmul := Function.mulSupport_mul f.1 g.1 hi
    rcases hmul with h1 | h2
    · exact hfs ((mem_suppFinset f).mpr h1)
    · exact hgs ((mem_suppFinset g).mpr h2)
  rw [noncommParity_eq_sum_of_subset ht_ne (f * g) hfgs,
    noncommParity_eq_sum_of_subset ht_ne f hfs,
    noncommParity_eq_sum_of_subset ht_ne g hgs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht_mul : t₀ * t₀ = 1 := by rw [← sq, ht_sq]
  change chi t₀ (f.1 i * g.1 i) = chi t₀ (f.1 i) + chi t₀ (g.1 i)
  rcases hf i with hfi | hfi <;> rcases hg i with hgi | hgi
  · simp [hfi, hgi, chi_of_ne ht_ne.symm]
  · simp [hfi, hgi, chi_of_ne ht_ne.symm, chi_self]
  · simp [hfi, hgi, chi_of_ne ht_ne.symm, chi_self]
  · rw [hfi, hgi, ht_mul, chi_of_ne ht_ne.symm, chi_self]
    decide

private def evenNoncommDiagSubgroup (G₀ : Type u) [Group G₀] {t₀ : G₀}
    (ht_sq : t₀ ^ 2 = 1) (ht_ne : t₀ ≠ 1) : Subgroup (finSupportSubgroup G₀) where
  carrier := { f | (∀ i, f.1 i = 1 ∨ f.1 i = t₀) ∧ noncommParity t₀ f = 0 }
  mul_mem' {f g} hf hg := by
    refine ⟨fun i => ?_, ?_⟩
    · have ht_mul : t₀ * t₀ = 1 := by rw [← sq, ht_sq]
      rcases hf.1 i with hfi | hfi <;> rcases hg.1 i with hgi | hgi <;>
        simp [hfi, hgi, ht_mul]
    · rw [noncommParity_mul ht_sq ht_ne hf.1 hg.1, hf.2, hg.2, add_zero]
  one_mem' := by
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    have hempty : suppFinset (1 : finSupportSubgroup G₀) ⊆ ∅ := by
      intro i hi
      rw [mem_suppFinset] at hi
      exact False.elim (hi rfl)
    rw [noncommParity_eq_sum_of_subset ht_ne (1 : finSupportSubgroup G₀) hempty]
    simp
  inv_mem' {f} hf := by
    have hinv : f⁻¹ = f := by
      ext i
      have ht_inv : t₀⁻¹ = t₀ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, ht_sq])
      rcases hf.1 i with hfi | hfi
      · simp [hfi]
      · simp [hfi, ht_inv]
    simpa [hinv] using hf

private theorem evenNoncommDiagSubgroup_normal {G₀ : Type u} [Group G₀] {t₀ : G₀}
    (ht_center : t₀ ∈ Subgroup.center G₀) (ht_sq : t₀ ^ 2 = 1) (ht_ne : t₀ ≠ 1) :
    (evenNoncommDiagSubgroup G₀ ht_sq ht_ne).Normal where
  conj_mem f hf g := by
    have hconj : g * f * g⁻¹ = f := by
      ext i
      rcases hf.1 i with hfi | hfi
      · simp [hfi]
      · have hcomm : g.1 i * t₀ = t₀ * g.1 i := Subgroup.mem_center_iff.mp ht_center (g.1 i)
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, hfi]
        rw [hcomm, mul_inv_cancel_right]
    simpa [hconj] using hf

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Given a finite seed group `G₀` of order `> 2` with a unique noncommutator, there exists an
infinite group of bounded exponent with a unique noncommutator. -/
theorem exists_infinite_bounded_exponent_unique_noncommutator_of_seed {G₀ : Type u} [Group G₀]
    [Finite G₀] (h₀ : HasUniqueNoncommutator G₀) (hcard : 2 < Nat.card G₀) :
    ∃ (G : Type u) (_ : Group G) (e : ℕ),
      Infinite G ∧ 0 < e ∧ (∀ g : G, g ^ e = 1) ∧ HasUniqueNoncommutator G := by
  classical
  let t₀ : G₀ := noncommutator h₀
  have ht_not : t₀ ∉ commutatorSet G₀ := noncommutator_not_mem h₀
  have ht_sq : t₀ ^ 2 = 1 := h₀.sq_eq_one
  have ht_ne : t₀ ≠ 1 := noncommutator_ne_one h₀
  have ht_center : t₀ ∈ Subgroup.center G₀ := h₀.mem_center
  let P := finSupportSubgroup G₀
  let N := evenNoncommDiagSubgroup G₀ ht_sq ht_ne
  let _ : N.Normal := evenNoncommDiagSubgroup_normal ht_center ht_sq ht_ne
  refine ⟨P ⧸ N, inferInstance, Nat.card G₀, ?_, Nat.card_pos, ?_, ?_⟩
  · -- Infinite cardinality via an element `a ∉ {1, t₀}`.
    have ha_exists : ∃ a : G₀, a ≠ 1 ∧ a ≠ t₀ := by
      let _ := Fintype.ofFinite G₀
      have hcard_ft : Fintype.card G₀ = Nat.card G₀ := Nat.card_eq_fintype_card.symm
      have huniv_card : (Finset.univ : Finset G₀).card = Fintype.card G₀ := Finset.card_univ
      have hsub : (Finset.univ \ ({1, t₀} : Finset G₀)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        have hle := Finset.card_le_card hemp
        have hle2 : ({1, t₀} : Finset G₀).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨a, ha⟩ := hsub
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at ha
      exact ⟨a, ha.1, ha.2⟩
    obtain ⟨a, ha1, hat⟩ := ha_exists
    let emb : ℕ → P ⧸ N := fun n => QuotientGroup.mk (mulSingleFinSupport n a)
    refine Infinite.of_injective emb fun m n hmn => ?_
    by_contra hne
    have hmem : (mulSingleFinSupport m a)⁻¹ * mulSingleFinSupport n a ∈ N :=
      (QuotientGroup.eq).mp hmn
    have hcoord := hmem.1 m
    have ha_inv_1 : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
    have ha_inv_t : a⁻¹ ≠ t₀ := by
      intro h
      apply hat
      rw [← inv_inv a, h, inv_eq_iff_mul_eq_one.mpr (by rw [← sq, ht_sq])]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
      mulSingleFinSupport, ↓reduceIte, hne, mul_one] at hcoord
    exact hcoord.elim ha_inv_1 ha_inv_t
  · -- Bounded exponent `e = Nat.card G₀`.
    intro g
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow]
    have hfpow : f ^ Nat.card G₀ = 1 := by
      ext i
      exact pow_card_eq_one'
    rw [hfpow, QuotientGroup.mk_one]
  · -- Unique noncommutator is the image of `(t₀, 1, 1, ...)`.
    let u₀ : P := mulSingleFinSupport 0 t₀
    have hu₀_supp : ∀ i, u₀.1 i = 1 ∨ u₀.1 i = t₀ := fun i => by
      by_cases hi : i = 0 <;> simp [u₀, mulSingleFinSupport, hi]
    have hu₀_parity : noncommParity t₀ u₀ = 1 := by
      have hsub : suppFinset u₀ ⊆ ({0} : Finset ℕ) := by
        intro i hi
        rw [mem_suppFinset] at hi
        by_contra hne
        simp only [Finset.mem_singleton] at hne
        exact hi (by simp [u₀, mulSingleFinSupport, hne])
      rw [noncommParity_eq_sum_of_subset ht_ne u₀ hsub]
      simp [u₀, mulSingleFinSupport, chi_self]
    have hu₀_inv : u₀⁻¹ = u₀ := by
      ext i
      have ht_inv : t₀⁻¹ = t₀ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, ht_sq])
      rcases hu₀_supp i with h1 | h2
      · simp [h1]
      · simp [h2, ht_inv]
    refine ⟨QuotientGroup.mk u₀, ?_, ?_⟩
    · -- `QuotientGroup.mk u₀ ∉ commutatorSet (P ⧸ N)`.
      rintro ⟨a, b, hab⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      have hcomm_eq : (QuotientGroup.mk ⁅a, b⁆ : P ⧸ N) = QuotientGroup.mk u₀ := by
        simpa [commutatorElement_def] using hab
      have hmem : u₀⁻¹ * ⁅a, b⁆ ∈ N := (QuotientGroup.eq).mp hcomm_eq.symm
      set n := u₀⁻¹ * ⁅a, b⁆
      have hprod : ⁅a, b⁆ = u₀ * n := by
        simp [n, ← mul_assoc]
      have hpar : noncommParity t₀ (u₀ * n) = 1 := by
        rw [noncommParity_mul ht_sq ht_ne hu₀_supp hmem.1, hu₀_parity, hmem.2, add_zero]
      have hex : ∃ i, (u₀ * n).1 i = t₀ := by
        by_contra hno
        push Not at hno
        have hzero : noncommParity t₀ (u₀ * n) = 0 := by
          unfold noncommParity
          refine Finset.sum_eq_zero fun i _ => ?_
          exact chi_of_ne (hno i)
        rw [hpar] at hzero
        exact one_ne_zero hzero
      obtain ⟨i, hi⟩ := hex
      have hcomm_i : ⁅a.1 i, b.1 i⁆ = t₀ := by
        rw [← hi, ← hprod]
        simp [commutatorElement_def]
      exact ht_not ⟨a.1 i, b.1 i, hcomm_i⟩
    · -- Every element `z ≠ QuotientGroup.mk u₀` is a commutator.
      intro z hz
      by_contra hne
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective z
      have lift_comm : ∀ g : P, (∀ i, g.1 i ≠ t₀) →
          (QuotientGroup.mk g : P ⧸ N) ∈ commutatorSet (P ⧸ N) := by
        intro g hg
        have hg_comm : ∀ i, ∃ x y : G₀, ⁅x, y⁆ = g.1 i := fun i =>
          mem_commutatorSet_of_ne_noncommutator h₀ (hg i)
        let a_fun : ℕ → G₀ := fun i => if g.1 i = 1 then 1 else (hg_comm i).choose
        let b_fun : ℕ → G₀ := fun i => if g.1 i = 1 then 1 else (hg_comm i).choose_spec.choose
        have ha_fin : a_fun.mulSupport.Finite := g.2.subset fun i hi => by
          simp only [Function.mem_mulSupport, ne_eq] at hi ⊢
          intro hg1
          exact hi (by simp [a_fun, hg1])
        have hb_fin : b_fun.mulSupport.Finite := g.2.subset fun i hi => by
          simp only [Function.mem_mulSupport, ne_eq] at hi ⊢
          intro hg1
          exact hi (by simp [b_fun, hg1])
        refine ⟨QuotientGroup.mk ⟨a_fun, ha_fin⟩, QuotientGroup.mk ⟨b_fun, hb_fin⟩, ?_⟩
        rw [commutatorElement_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv,
          ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
        apply congrArg QuotientGroup.mk
        ext i
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply]
        by_cases hg1 : g.1 i = 1
        · simp [a_fun, b_fun, hg1]
        · simpa [a_fun, b_fun, hg1, commutatorElement_def] using
            (hg_comm i).choose_spec.choose_spec
      let B : Finset ℕ := (suppFinset f).filter fun i => f.1 i = t₀
      have hB_mem : ∀ {i : ℕ}, i ∈ B ↔ f.1 i = t₀ := fun {i} => by
        simp only [B, Finset.mem_filter, mem_suppFinset]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact ht_ne, h⟩⟩
      let buildFlip : ∀ (S : Finset ℕ), (S.card : ZMod 2) = 0 → P := fun S _ =>
        ⟨fun i => if i ∈ S then t₀ else 1, S.finite_toSet.subset fun i hi => by
          simp only [Function.mem_mulSupport, ne_eq] at hi
          split_ifs at hi with hiS
          · exact hiS
          · exact False.elim (hi rfl)⟩
      have buildFlip_mem : ∀ (S : Finset ℕ) (hS : (S.card : ZMod 2) = 0),
          buildFlip S hS ∈ N := fun S hS => by
        refine ⟨fun i => ?_, ?_⟩
        · by_cases hi : i ∈ S <;> simp [buildFlip, hi]
        · have hsub : suppFinset (buildFlip S hS) ⊆ S := by
            intro i hi
            rw [mem_suppFinset] at hi
            by_contra hiS
            exact hi (by simp [buildFlip, hiS])
          rw [noncommParity_eq_sum_of_subset ht_ne (buildFlip S hS) hsub]
          have hsum : ∑ i ∈ S, chi t₀ ((buildFlip S hS).1 i) = ∑ _ ∈ S, (1 : ZMod 2) :=
            Finset.sum_congr rfl fun i hi => by simp [buildFlip, hi, chi_self]
          rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hS]
      have ht_mul : t₀ * t₀ = 1 := by rw [← sq, ht_sq]
      rcases zmod_two_eq_zero_or_one (B.card : ZMod 2) with hBeven | hBodd
      · let n := buildFlip B hBeven
        have hn_mem : n ∈ N := buildFlip_mem B hBeven
        have hfn_ne : ∀ i, (f * n).1 i ≠ t₀ := by
          intro i
          by_cases hi : i ∈ B
          · have hfi : f.1 i = t₀ := hB_mem.mp hi
            simp [n, buildFlip, hi, hfi, ht_mul, ht_ne.symm]
          · have hfi : f.1 i ≠ t₀ := fun h => hi (hB_mem.mpr h)
            simp [n, buildFlip, hi, hfi]
        have hq : (QuotientGroup.mk f : P ⧸ N) = QuotientGroup.mk (f * n) := by
          symm
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hn_mem, mul_one]
        exact hz (hq ▸ lift_comm (f * n) hfn_ne)
      · have hj_exists : ∃ j : ℕ, f.1 j ≠ 1 ∧ f.1 j ≠ t₀ := by
          by_contra hall
          push Not at hall
          have hsupp : ∀ i, f.1 i = 1 ∨ f.1 i = t₀ := fun i =>
            or_iff_not_imp_left.mpr (hall i)
          have hf_par : noncommParity t₀ f = 1 := by
            have hsub : suppFinset f ⊆ B := by
              intro i hi
              rw [mem_suppFinset] at hi
              exact hB_mem.mpr ((hsupp i).resolve_left hi)
            rw [noncommParity_eq_sum_of_subset ht_ne f hsub]
            have hsum : ∑ i ∈ B, chi t₀ (f.1 i) = ∑ _ ∈ B, (1 : ZMod 2) :=
              Finset.sum_congr rfl fun i hi => by simp [hB_mem.mp hi, chi_self]
            rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hBodd]
          have hmem : u₀⁻¹ * f ∈ N := by
            refine ⟨fun i => ?_, ?_⟩
            · have ht_inv : t₀⁻¹ = t₀ := inv_eq_iff_mul_eq_one.mpr (by rw [← sq, ht_sq])
              rcases hu₀_supp i with h1 | h2 <;> rcases hsupp i with h3 | h4
              · simp [h1, h3]
              · simp [h1, h4]
              · simp [h2, h3, ht_inv]
              · simp [h2, h4, ht_inv, ht_mul]
            · rw [hu₀_inv, noncommParity_mul ht_sq ht_ne hu₀_supp hsupp, hu₀_parity, hf_par]
              decide
          exact hne ((QuotientGroup.eq).mpr hmem).symm
        obtain ⟨j, hj1, hjt⟩ := hj_exists
        have hjB : j ∉ B := fun h => hjt (hB_mem.mp h)
        let S := insert j B
        have hSeven : (S.card : ZMod 2) = 0 := by
          rw [Finset.card_insert_of_notMem hjB, Nat.cast_add, Nat.cast_one, hBodd]
          decide
        let n := buildFlip S hSeven
        have hn_mem : n ∈ N := buildFlip_mem S hSeven
        have hfn_ne : ∀ i, (f * n).1 i ≠ t₀ := by
          intro i
          by_cases hij : i = j
          · have hjs : j ∈ S := Finset.mem_insert_self j B
            simp only [Subgroup.coe_mul, Pi.mul_apply, n, buildFlip, hij, hjs, ↓reduceIte]
            intro hmul
            exact hj1 (mul_eq_right.mp hmul)
          · by_cases hiB : i ∈ B
            · have his : i ∈ S := Finset.mem_insert_of_mem hiB
              have hfi : f.1 i = t₀ := hB_mem.mp hiB
              simp [n, buildFlip, his, hfi, ht_mul, ht_ne.symm]
            · have his : i ∉ S := by
                simp only [S, Finset.mem_insert, not_or]
                exact ⟨hij, hiB⟩
              have hfi : f.1 i ≠ t₀ := fun h => hiB (hB_mem.mpr h)
              simp [n, buildFlip, his, hfi]
        have hq : (QuotientGroup.mk f : P ⧸ N) = QuotientGroup.mk (f * n) := by
          symm
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hn_mem, mul_one]
        exact hz (hq ▸ lift_comm (f * n) hfn_ne)

end Papers.arxiv_2509_17587
