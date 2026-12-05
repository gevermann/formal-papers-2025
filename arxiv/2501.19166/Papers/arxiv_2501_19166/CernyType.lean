module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2501_19166.Automata

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4 Černý Type Monoids, Congruences, and Synchronization Criterion

This module formalizes the first part of Section 4 of Igor Rystsov, *"Černý type automata and
rank conjecture"* (`arXiv:2501.19166`, `paper.md`): regular
permutation groups, Černý type transformation monoids (Definition 4.1), their canonical
t-invariant congruence (Lemma 4.1, Corollary 4.2), co-image propagation (Lemma 4.3), the cyclic
synchronization threshold bound (Theorem 4.4), and the synchronization criterion (Theorem 4.5).

## Main definitions

- `IsTransitiveMonoid`, `IsTransitivePermGroup`, `IsSemiregularPermGroup`, `IsRegularPermGroup`:
  transitivity, semiregularity, and regularity of permutation groups.
- `cernyTypeMonoid`, `IsCernyType` (Definition 4.1): transformation monoid `⟨{f} ∪ G⟩` generated
  by a simple idempotent `f` and a regular permutation group `G`.
- `cernyGen`, `cernySubgroup`, `cernyIndex`, `cernyEquiv`: the unique `y ∈ G` with `y e_f = d_f`
  (Eq. (10)), the cyclic subgroup `H = ⟨y⟩`, its index `|G : H|`, and the coset equivalence `ε`
  (Eq. (11)).

## Main results

- `genLength_le_card_sub_one_of_submonoid` and `genLength_perm_le_card_sub_one` (Eq. (9)):
  Cayley word-length bound `l_Y(g) ≤ |G| - 1`.
- `cernyEquiv_isCongruence` and `cernyEquiv_isTInvariant` (Lemma 4.1).
- `cernyIndex_le_monoidRank` (Corollary 4.2): `|G : ⟨y⟩| ≤ rk(M)`.
- `mapCoimage_perm_mul` and `mapCoimage_simpleIdempotent_mul` (Lemma 4.3).
- `cernyType_cyclic_sync_and_rt_le` (Theorem 4.4): `rk(A) = 1` and `rt(A) ≤ (n - 1)^2` for
  `A = (S, {f} ∪ Y)` with `⟨Y⟩ = ⟨y⟩`.
- `isSynchronizing_cernyTypeMonoid_iff` (Theorem 4.5): `M = ⟨{f} ∪ G⟩` is synchronizing iff
  `G = ⟨y⟩`.
-/

public section

namespace Papers.arxiv_2501_19166

section RegularPermGroups

variable {S : Type*}

/-- A transformation monoid `M` on `S` is transitive if for every pair `s, t ∈ S` there exists
`f ∈ M` with `f s = t`. -/
def IsTransitiveMonoid (M : Submonoid (Function.End S)) : Prop :=
  ∀ s t : S, ∃ f ∈ M, f s = t

/-- A permutation group `G ≤ Sym(S)` is transitive if its transformation monoid is transitive. -/
def IsTransitivePermGroup (G : Subgroup (Equiv.Perm S)) : Prop :=
  ∀ s t : S, ∃ g ∈ G, g s = t

/-- A permutation group `G ≤ Sym(S)` is semiregular if every point stabilizer in `G` is
trivial. -/
def IsSemiregularPermGroup (G : Subgroup (Equiv.Perm S)) : Prop :=
  ∀ s : S, ∀ g ∈ G, g s = s → g = 1

/-- A permutation group `G ≤ Sym(S)` is regular if it is both semiregular and transitive. -/
def IsRegularPermGroup (G : Subgroup (Equiv.Perm S)) : Prop :=
  IsSemiregularPermGroup G ∧ IsTransitivePermGroup G

theorem isRegularPermGroup_iff {G : Subgroup (Equiv.Perm S)} :
    IsRegularPermGroup G ↔
      (∀ s : S, ∀ g ∈ G, g s = s → g = 1) ∧ (∀ s t : S, ∃ g ∈ G, g s = t) := by rfl

theorem IsRegularPermGroup.semiregular {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) : ∀ s : S, ∀ g ∈ G, g s = s → g = 1 := hG.1

theorem IsRegularPermGroup.transitive {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) : ∀ s t : S, ∃ g ∈ G, g s = t := hG.2

/-- **Eq. (8)** (`paper.md:136`): In a regular permutation group, equality at a single state
implies equality of permutations. -/
theorem IsRegularPermGroup.eq_of_apply_eq {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) {g h : Equiv.Perm S} (hg : g ∈ G) (hh : h ∈ G) {s : S}
    (hst : g s = h s) : g = h := by
  have h1 : (h⁻¹ * g) s = s := by
    rw [Equiv.Perm.mul_apply, hst, Equiv.Perm.coe_inv, h.symm_apply_apply]
  have hmem : h⁻¹ * g ∈ G := G.mul_mem (G.inv_mem hh) hg
  have heq : h⁻¹ * g = 1 := hG.1 s (h⁻¹ * g) hmem h1
  calc
    g = h * (h⁻¹ * g) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = h * 1 := by rw [heq]
    _ = h := mul_one h

theorem IsRegularPermGroup.existsUnique_apply {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) (s t : S) : ∃! g : G, g.1 s = t := by
  rcases hG.2 s t with ⟨g, hg, hgst⟩
  refine ⟨⟨g, hg⟩, hgst, ?_⟩
  rintro ⟨g', hg'⟩ h'
  exact Subtype.ext (hG.eq_of_apply_eq hg' hg (h'.trans hgst.symm))

/-- Bijection `G ≃ S` given by evaluating a regular permutation group at a base state `s₀`. -/
noncomputable def IsRegularPermGroup.equivState {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) (s₀ : S) : G ≃ S :=
  Equiv.ofBijective (fun g : G ↦ g.1 s₀)
    ⟨fun g₁ g₂ h ↦ Subtype.ext (hG.eq_of_apply_eq g₁.2 g₂.2 h),
     fun t ↦ let ⟨g, hg, hgt⟩ := hG.2 s₀ t; ⟨⟨g, hg⟩, hgt⟩⟩

theorem IsRegularPermGroup.card_eq [Nonempty S] {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) : Nat.card G = Nat.card S :=
  Nat.card_congr (hG.equivState (Classical.arbitrary S))

/-- General finite-monoid Cayley diameter bound: if `Y ⊆ M` generates a finite transformation
monoid `M`, then every `m ∈ M` has generator length at most `|M| - 1`. -/
theorem genLength_le_card_sub_one_of_submonoid [Finite S] {M : Submonoid (Function.End S)}
    {Y : Set (Function.End S)} (_hYM : Y ⊆ (M : Set (Function.End S)))
    (hgen : Submonoid.closure Y = M) {m : Function.End S} (hm : m ∈ M) :
    genLength Y m ≤ Nat.card M - 1 := by
  have : Finite (Function.End S) := inferInstanceAs (Finite (S → S))
  have : Finite M := Subtype.finite
  have hmY : m ∈ Submonoid.closure Y := hgen.symm ▸ hm
  rcases exists_list_prod_of_mem_closure hmY with ⟨l, hlen, hmem, hprod⟩
  by_contra hlt
  have hge : Nat.card M ≤ l.length := by
    have hpos : 0 < Nat.card M := Nat.card_pos_iff.2 ⟨⟨1, M.one_mem⟩, inferInstance⟩
    omega
  have : Fintype M := Fintype.ofFinite M
  have hcard_lt : Fintype.card M < Fintype.card (Fin (l.length + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  let pref : Fin (l.length + 1) → M := fun i ↦
    ⟨(l.take i.1).prod, by
      rw [← hgen]
      refine mem_closure_iff_exists_list_prod.2 ⟨l.take i.1, fun x hx ↦ ?_, rfl⟩
      exact hmem x (List.mem_of_mem_take hx)⟩
  rcases Fintype.exists_ne_map_eq_of_card_lt pref hcard_lt with ⟨i, j, hne, hpeq⟩
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm hpeq.symm (lt_of_le_of_ne (not_lt.1 hij) hne.symm)
  have hval_eq : (l.take i.1).prod = (l.take j.1).prod := congrArg Subtype.val hpeq
  let l' := l.take i.1 ++ l.drop j.1
  have hl'_mem : ∀ x ∈ l', x ∈ Y := by
    intro x hx
    rcases List.mem_append.1 hx with h1 | h2
    · exact hmem x (List.mem_of_mem_take h1)
    · exact hmem x (List.mem_of_mem_drop h2)
  have hl'_prod : l'.prod = m := by
    dsimp [l']
    rw [List.prod_append, hval_eq, ← List.prod_append, List.take_append_drop, hprod]
  have hl'_len : l'.length < l.length := by
    have hi_le : i.1 ≤ l.length := Nat.le_of_lt_succ i.2
    have hj_le : j.1 ≤ l.length := Nat.le_of_lt_succ j.2
    have hij_nat : i.1 < j.1 := hij
    simp only [l', List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hi_le]
    omega
  have hle_short := genLength_le_of_list_prod hl'_mem hl'_prod
  omega

/-- **Eq. (9)** (`paper.md:143`): If `Y` generates a regular permutation group `G` on a finite
state set `S` (viewed inside `Function.End S`), then `l_Y(g) ≤ |G| - 1 = |S| - 1` for every
`g ∈ G`. -/
theorem genLength_perm_le_card_sub_one [Finite S] {G : Subgroup (Equiv.Perm S)}
    {Y : Set (Function.End S)}
    (hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)))
    (hgen : Submonoid.closure Y = permGroupToSubmonoid G) {g : Equiv.Perm S} (hg : g ∈ G) :
    genLength Y (permToEndHom g) ≤ Nat.card G - 1 := by
  have hcard : Nat.card (permGroupToSubmonoid G) = Nat.card G := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : G ↦ (⟨permToEndHom x.1, permToEndHom_mem_permGroupToSubmonoid x.2⟩ :
        permGroupToSubmonoid G)) ⟨?_, ?_⟩).symm
    · intro x y hxy
      exact Subtype.ext (permToEndHom_injective (congrArg Subtype.val hxy))
    · rintro ⟨f, hf⟩
      rcases mem_permGroupToSubmonoid_iff.1 hf with ⟨g', hg', rfl⟩
      exact ⟨⟨g', hg'⟩, rfl⟩
  rw [← hcard]
  exact genLength_le_card_sub_one_of_submonoid hYG hgen
    (permToEndHom_mem_permGroupToSubmonoid hg)

end RegularPermGroups

section CernyTypeDefs

variable {S : Type*}

/-- The Černý type transformation monoid `⟨{f} ∪ G⟩` generated by `f` and a permutation group
`G`. -/
def cernyTypeMonoid (f : Function.End S) (G : Subgroup (Equiv.Perm S)) :
    Submonoid (Function.End S) :=
  Submonoid.closure ({f} ∪ (permGroupToSubmonoid G : Set (Function.End S)))

/-- **Definition 4.1** (`paper.md:147`): A transformation monoid `M` on `S` is of Černý type if
`M = ⟨{f} ∪ G⟩` for a simple idempotent `f` and a regular permutation group `G`. -/
def IsCernyType (M : Submonoid (Function.End S)) : Prop :=
  ∃ (f : Function.End S) (G : Subgroup (Equiv.Perm S)),
    IsSimpleIdempotent f ∧ IsRegularPermGroup G ∧ M = cernyTypeMonoid f G

theorem cernyTypeMonoid_eq (f : Function.End S) (G : Subgroup (Equiv.Perm S)) :
    cernyTypeMonoid f G =
      Submonoid.closure ({f} ∪ (permGroupToSubmonoid G : Set (Function.End S))) := by rfl

theorem isCernyType_iff {M : Submonoid (Function.End S)} :
    IsCernyType M ↔ ∃ (f : Function.End S) (G : Subgroup (Equiv.Perm S)),
      IsSimpleIdempotent f ∧ IsRegularPermGroup G ∧ M = cernyTypeMonoid f G := by rfl

theorem mem_cernyTypeMonoid_self (f : Function.End S) (G : Subgroup (Equiv.Perm S)) :
    f ∈ cernyTypeMonoid f G :=
  Submonoid.subset_closure (Or.inl rfl)

theorem permToEndHom_mem_cernyTypeMonoid (f : Function.End S) {G : Subgroup (Equiv.Perm S)}
    {g : Equiv.Perm S} (hg : g ∈ G) :
    permToEndHom g ∈ cernyTypeMonoid f G :=
  Submonoid.subset_closure (Or.inr (permToEndHom_mem_permGroupToSubmonoid hg))

theorem permGroupToSubmonoid_le_cernyTypeMonoid (f : Function.End S)
    (G : Subgroup (Equiv.Perm S)) :
    permGroupToSubmonoid G ≤ cernyTypeMonoid f G := by
  intro h hh
  exact Submonoid.subset_closure (Or.inr hh)

/-- The unique permutation `y ∈ G` satisfying `y e_f = d_f` (Eq. (10), `paper.md:152`). -/
noncomputable def cernyGen {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) : Equiv.Perm S :=
  (hG.existsUnique_apply (excludedState hf) (duplicateState hf)).choose.1

theorem cernyGen_mem {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernyGen hf hG ∈ G :=
  (hG.existsUnique_apply (excludedState hf) (duplicateState hf)).choose.2

theorem cernyGen_apply_excludedState {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernyGen hf hG (excludedState hf) = duplicateState hf :=
  (hG.existsUnique_apply (excludedState hf) (duplicateState hf)).choose_spec.1

theorem cernyGen_unique {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) {g : Equiv.Perm S} (hg : g ∈ G)
    (happly : g (excludedState hf) = duplicateState hf) : g = cernyGen hf hG :=
  hG.eq_of_apply_eq hg (cernyGen_mem hf hG)
    (happly.trans (cernyGen_apply_excludedState hf hG).symm)

theorem cernyGen_ne_one {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernyGen hf hG ≠ 1 := by
  intro h1
  have happ := cernyGen_apply_excludedState hf hG
  rw [h1, Equiv.Perm.one_apply] at happ
  exact excludedState_ne_duplicateState hf happ

/-- The cyclic subgroup `H = ⟨y⟩` generated by the canonical permutation `y` of Eq. (10). -/
noncomputable def cernySubgroup {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) : Subgroup (Equiv.Perm S) :=
  Subgroup.zpowers (cernyGen hf hG)

theorem cernySubgroup_eq {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernySubgroup hf hG = Subgroup.zpowers (cernyGen hf hG) := by rfl

theorem cernySubgroup_le {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernySubgroup hf hG ≤ G := by
  unfold cernySubgroup
  rw [Subgroup.zpowers_le]
  exact cernyGen_mem hf hG

/-- The index `r = |G : ⟨y⟩|` of the cyclic subgroup `H = ⟨y⟩` in `G`. -/
noncomputable def cernyIndex {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) : ℕ :=
  ((cernySubgroup hf hG).subgroupOf G).index

theorem cernyIndex_eq {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernyIndex hf hG = ((cernySubgroup hf hG).subgroupOf G).index := by rfl

/-- The canonical coset equivalence relation `ε` on `S` (Eq. (11), `paper.md:158`): states `s`
and `t` are equivalent iff their unique representatives in `G` sending `e_f ↦ s` and `e_f ↦ t`
lie in the same coset of `H = ⟨y⟩`. -/
noncomputable def cernyEquiv {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) : Setoid S where
  r s t := ∃ g ∈ G, ∃ h ∈ cernySubgroup hf hG,
    g (excludedState hf) = s ∧ (g * h) (excludedState hf) = t
  iseqv :=
    { refl := fun s ↦ by
        rcases hG.2 (excludedState hf) s with ⟨g, hg, hgs⟩
        exact ⟨g, hg, 1, (cernySubgroup hf hG).one_mem, hgs, by simpa using hgs⟩
      symm := by
        rintro s t ⟨g, hg, h, hh, hgs, hgt⟩
        refine ⟨g * h, G.mul_mem hg (cernySubgroup_le hf hG hh), h⁻¹,
          (cernySubgroup hf hG).inv_mem hh, hgt, ?_⟩
        simpa [mul_assoc] using hgs
      trans := by
        rintro s t u ⟨g₁, hg₁, h₁, hh₁, h₁s, h₁t⟩ ⟨g₂, hg₂, h₂, hh₂, h₂t, h₂u⟩
        have hgh : g₁ * h₁ = g₂ :=
          hG.eq_of_apply_eq (G.mul_mem hg₁ (cernySubgroup_le hf hG hh₁)) hg₂
            (h₁t.trans h₂t.symm)
        refine ⟨g₁, hg₁, h₁ * h₂, (cernySubgroup hf hG).mul_mem hh₁ hh₂, h₁s, ?_⟩
        rw [← mul_assoc, hgh]
        exact h₂u }

theorem cernyEquiv_r_iff {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) {s t : S} :
    (cernyEquiv hf hG).r s t ↔ ∃ g ∈ G, ∃ h ∈ cernySubgroup hf hG,
      g (excludedState hf) = s ∧ (g * h) (excludedState hf) = t := by rfl

theorem cernyEquiv_apply_simpleIdempotent {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (s : S) : (cernyEquiv hf hG).r (f s) s := by
  by_cases hs : s = excludedState hf
  · subst hs
    rw [apply_excludedState hf]
    refine (cernyEquiv hf hG).symm ?_
    refine ⟨1, G.one_mem, cernyGen hf hG, Subgroup.mem_zpowers _, rfl, ?_⟩
    rw [one_mul]
    exact cernyGen_apply_excludedState hf hG
  · rw [apply_eq_self_of_ne_excludedState hf hs]

theorem cernyEquiv_perm {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) {g : Equiv.Perm S} (hg : g ∈ G)
    {s t : S} (hst : (cernyEquiv hf hG).r s t) :
    (cernyEquiv hf hG).r (g s) (g t) := by
  rcases hst with ⟨g₀, hg₀, h, hh, hgs, hgt⟩
  refine ⟨g * g₀, G.mul_mem hg hg₀, h, hh, ?_, ?_⟩
  · change g (g₀ (excludedState hf)) = g s
    rw [hgs]
  · rw [mul_assoc]
    change g ((g₀ * h) (excludedState hf)) = g t
    rw [hgt]

/-- **Lemma 4.1 (congruence part)** (`paper.md:162`): The canonical coset equivalence `ε` is a
congruence of the Černý type monoid `M = ⟨{f} ∪ G⟩`. -/
theorem cernyEquiv_isCongruence {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    IsCongruence (cernyTypeMonoid f G) (cernyEquiv hf hG) := by
  rw [isCongruence_iff]
  intro w hw
  refine Submonoid.closure_induction
    (motive := fun u _ ↦ ∀ s t : S,
      (cernyEquiv hf hG).r s t → (cernyEquiv hf hG).r (u s) (u t))
    ?_ ?_ ?_ hw
  · rintro x (rfl | hxG) s t hst
    · exact (cernyEquiv hf hG).trans (cernyEquiv_apply_simpleIdempotent hf hG s)
        ((cernyEquiv hf hG).trans hst ((cernyEquiv hf hG).symm
          (cernyEquiv_apply_simpleIdempotent hf hG t)))
    · rcases mem_permGroupToSubmonoid_iff.1 hxG with ⟨g, hg, rfl⟩
      simpa only [permToEndHom_apply] using cernyEquiv_perm hf hG hg hst
  · intro s t hst
    exact hst
  · intro u₁ u₂ _ _ ih₁ ih₂ s t hst
    exact ih₁ _ _ (ih₂ s t hst)

/-- **Lemma 4.1 (t-invariance part)** (`paper.md:162`): The canonical coset equivalence `ε` is
t-invariant for the Černý type monoid `M = ⟨{f} ∪ G⟩`. -/
theorem cernyEquiv_isTInvariant [Finite S] {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    IsTInvariant (cernyTypeMonoid f G) (cernyEquiv hf hG) := by
  rw [isTInvariant_iff_compl_invariant, isRelInvariant_iff]
  intro w hw
  refine Submonoid.closure_induction
    (motive := fun u _ ↦ ∀ p ∈ relCompl (setoidRel (cernyEquiv hf hG)),
      (u p.1, u p.2) ∈ relCompl (setoidRel (cernyEquiv hf hG)))
    ?_ ?_ ?_ hw
  · rintro x (rfl | hxG) p hp
    · rw [mem_relCompl_iff, mem_setoidRel_iff] at hp ⊢
      intro hrel
      have h1 := (cernyEquiv hf hG).symm (cernyEquiv_apply_simpleIdempotent hf hG p.1)
      have h2 := cernyEquiv_apply_simpleIdempotent hf hG p.2
      exact hp ((cernyEquiv hf hG).trans h1 ((cernyEquiv hf hG).trans hrel h2))
    · rcases mem_permGroupToSubmonoid_iff.1 hxG with ⟨g, hg, rfl⟩
      rw [mem_relCompl_iff, mem_setoidRel_iff] at hp ⊢
      intro hrel
      have hback := cernyEquiv_perm hf hG (G.inv_mem hg) hrel
      simp only [permToEndHom_apply, Equiv.Perm.coe_inv, g.symm_apply_apply] at hback
      exact hp hback
  · intro p hp
    exact hp
  · intro u₁ u₂ _ _ ih₁ ih₂ p hp
    exact ih₁ (u₂ p.1, u₂ p.2) (ih₂ p hp)

/-- The rank `|S / ε|` of the canonical equivalence equals the subgroup index `|G : ⟨y⟩|`. -/
theorem equivRank_cernyEquiv {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    equivRank (cernyEquiv hf hG) = cernyIndex hf hG := by
  rw [equivRank_eq_card_quotient]
  unfold cernyIndex
  rw [Subgroup.index_eq_card]
  let eG := hG.equivState (excludedState hf)
  let Hsub := (cernySubgroup hf hG).subgroupOf G
  let φ : Quotient (cernyEquiv hf hG) → G ⧸ Hsub :=
    Quotient.lift (fun s ↦ (eG.symm s : G ⧸ Hsub)) (by
      intro s t hst
      rcases hst with ⟨g, hg, h, hh, hgs, hgt⟩
      have hs : eG.symm s = ⟨g, hg⟩ := by
        apply eG.injective
        rw [eG.apply_symm_apply]
        exact hgs.symm
      have ht : eG.symm t = ⟨g * h, G.mul_mem hg (cernySubgroup_le hf hG hh)⟩ := by
        apply eG.injective
        rw [eG.apply_symm_apply]
        exact hgt.symm
      rw [hs, ht, QuotientGroup.eq]
      change ((⟨g, hg⟩ : G)⁻¹ * ⟨g * h, _⟩).1 ∈ cernySubgroup hf hG
      have hmul :
          ((⟨g, hg⟩ : G)⁻¹ * ⟨g * h, G.mul_mem hg (cernySubgroup_le hf hG hh)⟩).1 = h := by
        change g⁻¹ * (g * h) = h
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      rw [hmul]
      exact hh)
  refine Nat.card_eq_of_bijective φ ⟨?_, ?_⟩
  · intro c₁ c₂ hφ
    refine Quotient.inductionOn₂ c₁ c₂ (fun s t hst ↦ ?_) hφ
    have hq : (eG.symm s : G ⧸ Hsub) = (eG.symm t : G ⧸ Hsub) := hst
    rw [QuotientGroup.eq] at hq
    apply Quotient.sound
    refine ⟨(eG.symm s).1, (eG.symm s).2, ((eG.symm s)⁻¹ * eG.symm t).1, hq, ?_, ?_⟩
    · exact eG.apply_symm_apply s
    · have hmul : (eG.symm s).1 * ((eG.symm s)⁻¹ * eG.symm t).1 = (eG.symm t).1 := by
        change (eG.symm s).1 * ((eG.symm s).1⁻¹ * (eG.symm t).1) = (eG.symm t).1
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [hmul]
      exact eG.apply_symm_apply t
  · intro q
    refine QuotientGroup.induction_on q (fun g ↦ ?_)
    refine ⟨Quotient.mk (cernyEquiv hf hG) (eG g), ?_⟩
    change (eG.symm (eG g) : G ⧸ Hsub) = (g : G ⧸ Hsub)
    rw [eG.symm_apply_apply]

/-- **Corollary 4.2** (`paper.md:175`): For a Černý type monoid `M = ⟨{f} ∪ G⟩`,
`|G : ⟨y⟩| ≤ rk(M)`. -/
theorem cernyIndex_le_monoidRank [Finite S] {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    cernyIndex hf hG ≤ monoidRank (cernyTypeMonoid f G) := by
  rw [← equivRank_cernyEquiv hf hG]
  exact equivRank_le_monoidRank (cernyTypeMonoid f G) (cernyEquiv hf hG)
    (cernyEquiv_isTInvariant hf hG)

end CernyTypeDefs

section CoimagePropagation

variable {S : Type*}

/-- **Lemma 4.3 (first part)** (`paper.md:184`): For any permutation `g ∈ Sym(S)` and map
`w ∈ End(S)`, `cim(g * w) = g '' cim(w)`. -/
theorem mapCoimage_perm_mul (g : Equiv.Perm S) (w : Function.End S) :
    mapCoimage (permToEndHom g * w) = g '' mapCoimage w := by
  ext s
  constructor
  · intro hs
    rw [mem_mapCoimage_iff] at hs
    refine ⟨g.symm s, ?_, g.apply_symm_apply s⟩
    rw [mem_mapCoimage_iff, mem_mapImage_iff]
    rintro ⟨t, ht⟩
    apply hs
    rw [mem_mapImage_iff]
    refine ⟨t, ?_⟩
    change permToEndHom g (w t) = s
    rw [permToEndHom_apply, ht, g.apply_symm_apply]
  · rintro ⟨t, ht, rfl⟩
    rw [mem_mapCoimage_iff] at ht ⊢
    rw [mem_mapImage_iff]
    rintro ⟨u, hu⟩
    apply ht
    rw [mem_mapImage_iff]
    refine ⟨u, ?_⟩
    change permToEndHom g (w u) = g t at hu
    rw [permToEndHom_apply] at hu
    exact g.injective hu

/-- **Lemma 4.3 (second part)** (`paper.md:187`, Eq. (14)): For a simple idempotent `f` and
`w ∈ End(S)`, if `d_f ∈ im(w)` then `cim(f * w) = cim(w) ∪ {e_f}`. -/
theorem mapCoimage_simpleIdempotent_mul {f : Function.End S}
    (hf : IsSimpleIdempotent f) {w : Function.End S} (hd : duplicateState hf ∈ mapImage w) :
    mapCoimage (f * w) = mapCoimage w ∪ {excludedState hf} := by
  ext s
  constructor
  · intro hs
    rw [mem_mapCoimage_iff] at hs
    by_cases hse : s = excludedState hf
    · exact Or.inr (Set.mem_singleton_iff.2 hse)
    · left
      rw [mem_mapCoimage_iff, mem_mapImage_iff]
      rintro ⟨t, ht⟩
      apply hs
      rw [mem_mapImage_iff]
      refine ⟨t, ?_⟩
      change f (w t) = s
      rw [ht, apply_eq_self_of_ne_excludedState hf hse]
  · rintro (hs | hse)
    · rw [mem_mapCoimage_iff] at hs ⊢
      rw [mem_mapImage_iff]
      rintro ⟨t, ht⟩
      by_cases hwt : w t = excludedState hf
      · change f (w t) = s at ht
        rw [hwt, apply_excludedState hf] at ht
        subst ht
        exact hs hd
      · change f (w t) = s at ht
        rw [apply_eq_self_of_ne_excludedState hf hwt] at ht
        exact hs (mem_mapImage_iff.2 ⟨t, ht⟩)
    · rw [Set.mem_singleton_iff.1 hse, mem_mapCoimage_iff, mem_mapImage_iff]
      rintro ⟨t, ht⟩
      have hne : excludedState hf ∈ mapImage f := mem_mapImage_iff.2 ⟨w t, ht⟩
      have hco : excludedState hf ∈ mapCoimage f := by
        rw [mapCoimage_simpleIdempotent hf]
        exact Set.mem_singleton _
      exact (mem_mapCoimage_iff.1 hco) hne

end CoimagePropagation

section CyclicSynchronization

variable {S : Type*}

/-- Power action of a generator `h` of a regular cyclic permutation group `G = ⟨h⟩` on a base
state `d` is injective on `0, ..., n - 1`. -/
theorem pow_apply_injective_of_regular_zpowers {G : Subgroup (Equiv.Perm S)}
    (hG : IsRegularPermGroup G) {h : Equiv.Perm S} (hgen : G = Subgroup.zpowers h) (d : S)
    {i j : ℕ} (hi : i < Nat.card S) (hj : j < Nat.card S)
    (heq : (h ^ i) d = (h ^ j) d) : i = j := by
  have : Nonempty S := ⟨d⟩
  have hmem : h ∈ G := hgen ▸ Subgroup.mem_zpowers h
  have hpow_eq : h ^ i = h ^ j :=
    hG.eq_of_apply_eq (G.pow_mem hmem i) (G.pow_mem hmem j) heq
  have hord : orderOf h = Nat.card S := by
    rw [← Nat.card_zpowers, ← hgen, hG.card_eq]
  rw [← hord] at hi hj
  have hmod : i ≡ j [MOD orderOf h] := pow_eq_pow_iff_modEq.1 hpow_eq
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  exact hmod

/-- Induction step (Eq. (16), `paper.md:223`): in a cyclic Černý type monoid with
`h = y⁻¹`, the co-image of `(f * h)^k * f` equals `{h^j d_f : 1 ≤ j ≤ k + 1}` for
`0 ≤ k ≤ n - 2`. -/
theorem mapCoimage_cernyWord {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) :
    let h := (cernyGen hf hG)⁻¹
    ∀ k : ℕ, k + 2 ≤ Nat.card S →
      mapCoimage ((f * permToEndHom h) ^ k * f) =
        { s : S | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + 1 ∧ (h ^ j) (duplicateState hf) = s } := by
  intro h k hk
  have hh_apply : h (duplicateState hf) = excludedState hf := by
    dsimp [h]
    rw [← cernyGen_apply_excludedState hf hG]
    exact (cernyGen hf hG).symm_apply_apply (excludedState hf)
  have hG_h : G = Subgroup.zpowers h := by
    rw [hcyc, cernySubgroup]
    ext g
    simp [h, Subgroup.mem_zpowers_iff]
  induction k with
  | zero =>
    rw [pow_zero, one_mul, mapCoimage_simpleIdempotent hf]
    ext s
    constructor
    · intro hs
      rw [Set.mem_singleton_iff.1 hs]
      exact ⟨1, le_rfl, le_rfl, by simpa using hh_apply⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      have hj : j = 1 := by omega
      subst hj
      exact Set.mem_singleton_iff.2 (by simpa using hh_apply)
  | succ k ih =>
    have hk_le : k + 2 ≤ Nat.card S := by omega
    have hih := ih hk_le
    have hmul_assoc : (f * permToEndHom h) ^ (k + 1) * f =
        f * (permToEndHom h * ((f * permToEndHom h) ^ k * f)) := by
      rw [pow_succ', mul_assoc, mul_assoc]
    rw [hmul_assoc]
    have hco_hw :
        mapCoimage (permToEndHom h * ((f * permToEndHom h) ^ k * f)) =
          { s : S | ∃ j : ℕ, 2 ≤ j ∧ j ≤ k + 2 ∧ (h ^ j) (duplicateState hf) = s } := by
      rw [mapCoimage_perm_mul, hih]
      ext s
      constructor
      · rintro ⟨t, ⟨j, hj1, hj2, rfl⟩, rfl⟩
        refine ⟨j + 1, by omega, by omega, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply]
      · rintro ⟨j, hj1, hj2, rfl⟩
        rcases Nat.exists_eq_add_of_le hj1 with ⟨m, rfl⟩
        refine ⟨(h ^ (m + 1)) (duplicateState hf),
          ⟨m + 1, by omega, by omega, rfl⟩, ?_⟩
        have hexp : 2 + m = (m + 1) + 1 := by omega
        change h ((h ^ (m + 1)) (duplicateState hf)) = (h ^ (2 + m)) (duplicateState hf)
        rw [hexp, show h ^ ((m + 1) + 1) = h * h ^ (m + 1) from pow_succ' h (m + 1),
          Equiv.Perm.mul_apply]
    have hd_mem : duplicateState hf ∈
        mapImage (permToEndHom h * ((f * permToEndHom h) ^ k * f)) := by
      by_contra hnot
      have hco_d : duplicateState hf ∈
          mapCoimage (permToEndHom h * ((f * permToEndHom h) ^ k * f)) :=
        mem_mapCoimage_iff.2 hnot
      rw [hco_hw] at hco_d
      rcases hco_d with ⟨j, hj2, hjk, hjd⟩
      have h0 : (h ^ 0) (duplicateState hf) = duplicateState hf := rfl
      have heq0 : j = 0 :=
        pow_apply_injective_of_regular_zpowers hG hG_h (duplicateState hf)
          (by omega) (by omega) (hjd.trans h0.symm)
      omega
    rw [mapCoimage_simpleIdempotent_mul hf hd_mem, hco_hw]
    ext s
    constructor
    · rintro (⟨j, hj1, hj2, rfl⟩ | hs)
      · exact ⟨j, by omega, by omega, rfl⟩
      · rw [Set.mem_singleton_iff.1 hs]
        exact ⟨1, le_rfl, by omega, by simpa using hh_apply⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      by_cases h1 : j = 1
      · subst h1
        exact Or.inr (Set.mem_singleton_iff.2 (by simpa using hh_apply))
      · exact Or.inl ⟨j, by omega, by omega, rfl⟩

/-- The explicit synchronizing word `(f * y⁻¹)^{n - 2} * f` of Theorem 4.4 has rank `1`. -/
theorem mapRank_cernyWord_eq_one [Finite S] {f : Function.End S} {G : Subgroup (Equiv.Perm S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG) :
    mapRank ((f * permToEndHom (cernyGen hf hG)⁻¹) ^ (Nat.card S - 2) * f) = 1 := by
  have : Nonempty S := ⟨excludedState hf⟩
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  set h := (cernyGen hf hG)⁻¹
  have hco := mapCoimage_cernyWord hf hG hcyc (Nat.card S - 2) (by omega)
  have hG_h : G = Subgroup.zpowers h := by
    rw [hcyc, cernySubgroup]
    ext g
    simp [h, Subgroup.mem_zpowers_iff]
  have hco_eq : mapCoimage ((f * permToEndHom h) ^ (Nat.card S - 2) * f) =
      ({duplicateState hf} : Set S)ᶜ := by
    rw [hco]
    ext s
    constructor
    · rintro ⟨j, hj1, hj2, rfl⟩ hsd
      rw [Set.mem_singleton_iff] at hsd
      have h0 : (h ^ 0) (duplicateState hf) = duplicateState hf := rfl
      have hj0 := pow_apply_injective_of_regular_zpowers hG hG_h (duplicateState hf)
        (by omega) (by omega) (hsd.trans h0.symm)
      omega
    · intro hs
      have hne : s ≠ duplicateState hf := fun heq ↦ hs (Set.mem_singleton_iff.2 heq)
      rcases hG.2 (duplicateState hf) s with ⟨g, hg, hgs⟩
      rw [hG_h] at hg
      rcases Subgroup.mem_zpowers_iff.1 hg with ⟨m, rfl⟩
      have hord : orderOf h = Nat.card S := by
        rw [← Nat.card_zpowers, ← hG_h, hG.card_eq]
      have hord_pos : 0 < orderOf h := by omega
      let j : ℕ := (m % (orderOf h : ℤ)).toNat
      have hj_lt : j < orderOf h := by
        have hnonneg : 0 ≤ m % (orderOf h : ℤ) := Int.emod_nonneg m (by omega)
        have hlt_z : m % (orderOf h : ℤ) < (orderOf h : ℤ) := Int.emod_lt_of_pos m (by omega)
        omega
      have hpow_eq : h ^ m = h ^ j := by
        have hj_z : (j : ℤ) = m % (orderOf h : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
        rw [← zpow_natCast, hj_z, zpow_mod_orderOf]
      have hjs : (h ^ j) (duplicateState hf) = s := by
        rw [← hpow_eq]
        exact hgs
      have hj_ne0 : j ≠ 0 := by
        intro hj0
        rw [hj0, pow_zero, Equiv.Perm.one_apply] at hjs
        exact hne hjs.symm
      exact ⟨j, by omega, by omega, hjs⟩
  have hcrk : mapCorank ((f * permToEndHom h) ^ (Nat.card S - 2) * f) = Nat.card S - 1 := by
    rw [mapCorank_eq_ncard_mapCoimage, hco_eq, Set.ncard_compl {duplicateState hf},
      Set.ncard_singleton]
  have hsum := mapRank_add_mapCorank ((f * permToEndHom h) ^ (Nat.card S - 2) * f)
  omega

/-- **Theorem 4.4** (`paper.md:207`): Let `A = (S, {f} ∪ Y)` be a Černý type automaton with
`n = |S|` states and regular cyclic group `G = ⟨Y⟩ = ⟨y⟩`, where `y` satisfies Eq. (10).
Then `rk(A) = 1` and `rt(A) ≤ (n - 1)^2`. -/
theorem cernyType_cyclic_sync_and_rt_le [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} {Y : Set (Function.End S)}
    (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G)
    (hcyc : G = cernySubgroup hf hG)
    (hYG : Y ⊆ (permGroupToSubmonoid G : Set (Function.End S)))
    (hYgen : Submonoid.closure Y = permGroupToSubmonoid G) :
    let A : Automaton S := ⟨{f} ∪ Y⟩
    A.rank = 1 ∧ A.resetThreshold ≤ (Nat.card S - 1) ^ 2 := by
  intro A
  have : Nonempty S := ⟨excludedState hf⟩
  have hn2 : 2 ≤ Nat.card S := card_ge_two_of_isSimpleIdempotent hf
  set h := (cernyGen hf hG)⁻¹
  set w : Function.End S := (f * permToEndHom h) ^ (Nat.card S - 2) * f
  have hY_sub : Y ⊆ A.gens := Set.subset_union_right
  have hf_mem : f ∈ A.transitionMonoid := by
    rw [Automaton.transitionMonoid_eq]
    exact Submonoid.subset_closure (Or.inl rfl)
  have hh_mem_G : h ∈ G := G.inv_mem (cernyGen_mem hf hG)
  have hh_mem_Y : permToEndHom h ∈ Submonoid.closure Y :=
    hYgen.symm ▸ permToEndHom_mem_permGroupToSubmonoid hh_mem_G
  have hh_mem_A : permToEndHom h ∈ A.transitionMonoid := by
    rw [Automaton.transitionMonoid_eq]
    exact Submonoid.closure_mono hY_sub hh_mem_Y
  have hfh_mem_A : f * permToEndHom h ∈ A.transitionMonoid :=
    A.transitionMonoid.mul_mem hf_mem hh_mem_A
  have hw_mem_A : w ∈ A.transitionMonoid :=
    A.transitionMonoid.mul_mem (A.transitionMonoid.pow_mem hfh_mem_A _) hf_mem
  have hw_rk : mapRank w = 1 := mapRank_cernyWord_eq_one hf hG hcyc
  have hArk : A.rank = 1 := by
    rw [Automaton.rank_eq]
    have hle : monoidRank A.transitionMonoid ≤ 1 := hw_rk ▸ monoidRank_le hw_mem_A
    have hpos : 0 < monoidRank A.transitionMonoid := monoidRank_pos A.transitionMonoid
    omega
  refine ⟨hArk, ?_⟩
  have hw_ideal : w ∈ minimalIdeal A.transitionMonoid :=
    mem_minimalIdeal_iff.2 ⟨hw_mem_A, hw_rk.trans (Automaton.rank_eq A ▸ hArk).symm⟩
  have hf_cl : f ∈ Submonoid.closure A.gens := by
    rwa [← Automaton.transitionMonoid_eq]
  have hh_cl : permToEndHom h ∈ Submonoid.closure A.gens := by
    rwa [← Automaton.transitionMonoid_eq]
  have hfh_cl : f * permToEndHom h ∈ Submonoid.closure A.gens := by
    rwa [← Automaton.transitionMonoid_eq]
  have hlen_f : genLength A.gens f ≤ 1 := genLength_le_one_of_mem (Or.inl rfl)
  have hlen_h : genLength A.gens (permToEndHom h) ≤ Nat.card S - 1 := by
    calc
      genLength A.gens (permToEndHom h) ≤ genLength Y (permToEndHom h) :=
        genLength_mono hY_sub hh_mem_Y
      _ ≤ Nat.card G - 1 := genLength_perm_le_card_sub_one hYG hYgen hh_mem_G
      _ = Nat.card S - 1 := by rw [hG.card_eq]
  have hlen_fh : genLength A.gens (f * permToEndHom h) ≤ Nat.card S := by
    have hmul := genLength_mul_le hf_cl hh_cl
    omega
  have hlen_w : genLength A.gens w ≤ (Nat.card S - 2) * Nat.card S + 1 := by
    calc
      genLength A.gens w
          ≤ genLength A.gens ((f * permToEndHom h) ^ (Nat.card S - 2)) +
            genLength A.gens f :=
          genLength_mul_le ((Submonoid.closure A.gens).pow_mem hfh_cl _) hf_cl
      _ ≤ (Nat.card S - 2) * genLength A.gens (f * permToEndHom h) + 1 :=
          Nat.add_le_add (genLength_pow_le hfh_cl _) hlen_f
      _ ≤ (Nat.card S - 2) * Nat.card S + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen_fh) 1
  have halg : (Nat.card S - 2) * Nat.card S + 1 = (Nat.card S - 1) ^ 2 := by
    zify [hn2, show 1 ≤ Nat.card S by omega]
    ring
  rw [Automaton.resetThreshold_eq]
  calc
    rankThresholdOf A.gens A.transitionMonoid ≤ genLength A.gens w := rankThresholdOf_le hw_ideal
    _ ≤ (Nat.card S - 2) * Nat.card S + 1 := hlen_w
    _ = (Nat.card S - 1) ^ 2 := halg

/-- **Theorem 4.5** (`paper.md:240`): A Černý type monoid `M = ⟨{f} ∪ G⟩` is synchronizing if
and only if `G = ⟨y⟩`, where `y ∈ G` satisfies Eq. (10). -/
theorem isSynchronizing_cernyTypeMonoid_iff [Finite S] {f : Function.End S}
    {G : Subgroup (Equiv.Perm S)} (hf : IsSimpleIdempotent f) (hG : IsRegularPermGroup G) :
    IsSynchronizing (cernyTypeMonoid f G) ↔ G = cernySubgroup hf hG := by
  constructor
  · intro hsync
    have hidx_le : cernyIndex hf hG ≤ 1 := by
      have h := cernyIndex_le_monoidRank hf hG
      rw [isSynchronizing_iff.1 hsync] at h
      exact h
    have hidx_pos : 0 < cernyIndex hf hG := by
      unfold cernyIndex
      rw [Subgroup.index_eq_card]
      exact Nat.card_pos_iff.2 ⟨⟨(1 : G)⟩, inferInstance⟩
    have hidx_eq : ((cernySubgroup hf hG).subgroupOf G).index = 1 := by
      unfold cernyIndex at hidx_le hidx_pos
      omega
    have htop : (cernySubgroup hf hG).subgroupOf G = ⊤ :=
      Subgroup.index_eq_one.1 hidx_eq
    refine le_antisymm ?_ (cernySubgroup_le hf hG)
    intro g hg
    have hmem : (⟨g, hg⟩ : G) ∈ (cernySubgroup hf hG).subgroupOf G := by
      rw [htop]
      trivial
    exact hmem
  · intro hcyc
    have hres := cernyType_cyclic_sync_and_rt_le hf hG hcyc Set.Subset.rfl
      (Submonoid.closure_eq _)
    rw [isSynchronizing_iff]
    simpa [Automaton.rank_eq, Automaton.transitionMonoid_eq, cernyTypeMonoid] using hres.1

end CyclicSynchronization

end Papers.arxiv_2501_19166
