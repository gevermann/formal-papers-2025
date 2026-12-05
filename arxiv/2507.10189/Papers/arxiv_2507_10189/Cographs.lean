module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "A new look at twin
   reduction", arXiv:2507.10189, https://arxiv.org/abs/2507.10189. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10189.Basic

/-!
# Cograph Characterizations and Sibling Partitions

This module formalizes Section 2 of Peter J. Cameron, *"A new look at twin reduction"*
(`arXiv:2507.10189`), under standard Lean axioms:

1. **1-vertex complement/union generation (`IsComplUnionGenerated`)**:
   - The universe-polymorphic inductive predicate `IsComplUnionGenerated` generating finite nonempty
     cographs from `1`-vertex graphs (`[Unique V]`) by complementation (`ᶜ`), disjoint union
     (`⊕g`), and graph isomorphism (`≃g`), together with closure under complete joins
     (`IsComplUnionGenerated.join`), conversion to `SimpleGraph.IsCotree` and
     `SimpleGraph.IsCograph`, and the converse construction on finite nonempty vertex types.
2. **Complete twin reduction characterization of cographs**:
   - Backward invariance of `SimpleGraph.IsCograph` under vertex-deletion twin reduction down to
     `Subsingleton` / cardinality-`1` subsets (`isCograph_of_twinDeleteReachable_subsingleton`,
     `isCograph_of_twinDeleteReachable_ncard_eq_one`, `isCograph_of_twinReductionReachable_top`),
     forward reduction of every finite nonempty cograph to `⊤`
     (`IsCograph.isCompleteTwinReduction_top`), uniqueness of the complete reduction result on
     cographs (`IsCograph.eq_top_of_isCompleteTwinReduction`,
     `IsCograph.ncard_eq_one_of_isCompleteTwinDeleteReduction`), and the five-way `List.TFAE`
     equivalence `tfae_cograph_characterizations`.
3. **Sibling partitions**:
   - `IsSiblingPartition G P`: partitions `P : Setoid V` whose parts induce cographs and satisfy
     uniform empty-or-all inter-part adjacency (`IsModularSetoid G P`), including equivalence with
     the explicit rule-based formulation (`isSiblingPartition_iff_uniform`), base cases on `⊥`, `⊤`,
     and `Gᶜ`, localization of twins inside a common part (`IsModularSetoid.areTwins_iff_induce`,
     `IsSiblingPartition.areTwins_iff_induce`), and preservation of sibling partitions throughout
     twin reduction (`mergeParts_preserves_isSiblingPartition`,
     `TwinReductionStep.isSiblingPartition`, `TwinReductionReachable.isSiblingPartition`).

## Main declarations

* `Papers.arxiv_2507_10189.IsComplUnionGenerated`,
  `Papers.arxiv_2507_10189.IsComplUnionGenerated.join`,
  `Papers.arxiv_2507_10189.IsCograph.isComplUnionGenerated`,
  `Papers.arxiv_2507_10189.isCograph_iff_isComplUnionGenerated`
* `Papers.arxiv_2507_10189.isCograph_of_twinDeleteReachable_subsingleton`,
  `Papers.arxiv_2507_10189.isCograph_of_twinDeleteReachable_ncard_eq_one`,
  `Papers.arxiv_2507_10189.isCograph_of_twinReductionReachable_top`,
  `Papers.arxiv_2507_10189.IsCograph.isCompleteTwinReduction_top`,
  `Papers.arxiv_2507_10189.IsCograph.eq_top_of_isCompleteTwinReduction`,
  `Papers.arxiv_2507_10189.IsCograph.ncard_eq_one_of_isCompleteTwinDeleteReduction`,
  `Papers.arxiv_2507_10189.isCograph_iff_isCompleteTwinReduction_top`,
  `Papers.arxiv_2507_10189.isCograph_iff_exists_isCompleteTwinDeleteReduction_ncard_one`,
  `Papers.arxiv_2507_10189.tfae_cograph_characterizations`
* `Papers.arxiv_2507_10189.IsSiblingPartition`,
  `Papers.arxiv_2507_10189.isSiblingPartition_iff_uniform`,
  `Papers.arxiv_2507_10189.IsModularSetoid.areTwins_iff_induce`,
  `Papers.arxiv_2507_10189.IsSiblingPartition.areTwins_iff_induce`,
  `Papers.arxiv_2507_10189.mergeParts_preserves_isSiblingPartition`,
  `Papers.arxiv_2507_10189.TwinReductionStep.isSiblingPartition`,
  `Papers.arxiv_2507_10189.TwinReductionReachable.isSiblingPartition`

## Source correspondence

Corresponds to `twins.tex`, Section 2 ("Cographs and sibling
partitions", lines 88–135):
* Lines 95–107 (Theorem 2.1, five equivalent characterizations of finite cographs):
  `IsComplUnionGenerated`, `IsCograph.isComplUnionGenerated`,
  `isCograph_of_twinDeleteReachable_ncard_eq_one`, `isCograph_of_twinReductionReachable_top`,
  `IsCograph.isCompleteTwinReduction_top`, `tfae_cograph_characterizations`.
* Lines 109–115 (definition of a sibling partition via rules (a) and (b)):
  `IsSiblingPartition`, `isSiblingPartition_iff_uniform`, `isSiblingPartition_bot`,
  `isSiblingPartition_compl`, `isSiblingPartition_top_iff`.
* Lines 117–119 (localization of twins inside a part of a sibling partition):
  `IsModularSetoid.areTwins_iff_induce`, `IsSiblingPartition.areTwins_iff_induce`,
  `IsSiblingPartition.isFalseTwin_iff_induce`, `IsSiblingPartition.isTrueTwin_iff_induce`.
* Lines 121–134 (Proposition 2.2, preservation of sibling partitions under twin reduction):
  `mergeParts_preserves_isSiblingPartition`, `TwinReductionStep.isSiblingPartition`,
  `TwinReductionReachable.isSiblingPartition`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2507_10189

/-! ### 1-vertex complement/union generation (`IsComplUnionGenerated`) -/

section ComplUnionGenerated

/-- Inductive class of simple graphs in `Type u` constructed from `1`-vertex graphs (`[Unique V]`)
by complementation (`ᶜ`), disjoint union (`⊕g`), and graph isomorphism (`≃g`). -/
inductive IsComplUnionGenerated : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_unique {V : Type u} [Unique V] (G : SimpleGraph V) : IsComplUnionGenerated G
  | compl {V : Type u} {G : SimpleGraph V} :
      IsComplUnionGenerated G → IsComplUnionGenerated Gᶜ
  | sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsComplUnionGenerated G → IsComplUnionGenerated H → IsComplUnionGenerated (G ⊕g H)
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsComplUnionGenerated G → IsComplUnionGenerated H

/-- Every graph generated from `1`-vertex graphs by complementation and disjoint union has a
nonempty vertex type. -/
theorem IsComplUnionGenerated.nonempty {V : Type u} {G : SimpleGraph V}
    (h : IsComplUnionGenerated G) : Nonempty V := by
  induction h with
  | of_unique _ => infer_instance
  | compl _ ih => exact ih
  | sum _ _ ihG _ => exact ihG.elim fun v ↦ ⟨.inl v⟩
  | of_iso e _ ih => exact ih.elim fun v ↦ ⟨e v⟩

/-- Every graph on a nonempty subsingleton vertex type belongs to `IsComplUnionGenerated`. -/
theorem isComplUnionGenerated_of_subsingleton {V : Type u} [Subsingleton V] [Nonempty V]
    (G : SimpleGraph V) : IsComplUnionGenerated G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let _ : Unique V := ⟨⟨v⟩, fun x ↦ Subsingleton.elim x v⟩
  exact .of_unique G

/-- The edgeless graph on a `1`-element vertex type belongs to `IsComplUnionGenerated`. -/
@[simp]
theorem isComplUnionGenerated_bot_of_unique {V : Type u} [Unique V] :
    IsComplUnionGenerated (⊥ : SimpleGraph V) :=
  .of_unique ⊥

/-- The complete graph on a `1`-element vertex type belongs to `IsComplUnionGenerated`. -/
@[simp]
theorem isComplUnionGenerated_top_of_unique {V : Type u} [Unique V] :
    IsComplUnionGenerated (⊤ : SimpleGraph V) :=
  .of_unique ⊤

/-- Graph isomorphisms preserve and reflect `IsComplUnionGenerated`. -/
theorem Iso.isComplUnionGenerated_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsComplUnionGenerated G ↔ IsComplUnionGenerated H :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- `Gᶜ` belongs to `IsComplUnionGenerated` if and only if `G` does. -/
@[simp]
theorem isComplUnionGenerated_compl {V : Type u} {G : SimpleGraph V} :
    IsComplUnionGenerated Gᶜ ↔ IsComplUnionGenerated G :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsComplUnionGenerated.compl⟩

/-- `IsComplUnionGenerated` is closed under complete graph joins via De Morgan duality. -/
theorem IsComplUnionGenerated.join {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsComplUnionGenerated G) (hH : IsComplUnionGenerated H) :
    IsComplUnionGenerated (G.join H) := by
  rw [← compl_compl (G.join H), SimpleGraph.compl_join_eq_sum_compl]
  exact .compl (.sum hG.compl hH.compl)

/-- Every graph in `IsComplUnionGenerated` is cotree-generated (`SimpleGraph.IsCotree`). -/
theorem IsComplUnionGenerated.isCotree {V : Type u} {G : SimpleGraph V}
    (h : IsComplUnionGenerated G) : G.IsCotree := by
  induction h with
  | of_unique G => exact .of_subsingleton G
  | compl _ ih => exact ih.compl
  | sum _ _ ihG ihH => exact .sum ihG ihH
  | of_iso e _ ih => exact .of_iso e ih

/-- Every graph in `IsComplUnionGenerated` is a cograph (`SimpleGraph.IsCograph`). -/
theorem IsComplUnionGenerated.isCograph {V : Type u} {G : SimpleGraph V}
    (h : IsComplUnionGenerated G) : G.IsCograph :=
  h.isCotree.isCograph

private lemma isComplUnionGenerated_of_isCograph_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [Nonempty W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsCograph → IsComplUnionGenerated H := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H hcard hH
    classical
    by_cases hsub : Subsingleton W
    · exact isComplUnionGenerated_of_subsingleton H
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      have split_clopen {K : SimpleGraph W} (hdisc : ¬ K.Preconnected) :
          ∃ A : Set W, A.Nonempty ∧ Aᶜ.Nonempty ∧
            ∀ ⦃u v : W⦄, u ∈ A → v ∉ A → ¬ K.Adj u v := by
        simp only [SimpleGraph.Preconnected, not_forall] at hdisc
        obtain ⟨u₀, v₀, hnr⟩ := hdisc
        exact ⟨{w | K.Reachable u₀ w}, ⟨u₀, SimpleGraph.Reachable.rfl⟩, ⟨v₀, hnr⟩,
          fun _ _ hu hv hadj ↦ hv (hu.trans hadj.reachable)⟩
      rcases hH.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
      · obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hno⟩ := split_clopen hdisc
        have : Nonempty A := ⟨⟨a, ha⟩⟩
        have : Nonempty ↥Aᶜ := ⟨⟨b, hb⟩⟩
        have hltA : Fintype.card A < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
            Subtype.coe_injective (b := b) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hb hx
        have hltAc : Fintype.card ↥Aᶜ < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
            Subtype.coe_injective (b := a) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hx ha
        exact .of_iso (SimpleGraph.induceComplSumIso H A hno)
          (.sum (ih _ hltA (H.induce A) rfl (hH.induce A))
            (ih _ hltAc (H.induce Aᶜ) rfl (hH.induce Aᶜ)))
      · obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, hnoC⟩ := split_clopen hdiscC
        have : Nonempty A := ⟨⟨a, ha⟩⟩
        have : Nonempty ↥Aᶜ := ⟨⟨b, hb⟩⟩
        have hltA : Fintype.card A < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
            Subtype.coe_injective (b := b) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hb hx
        have hltAc : Fintype.card ↥Aᶜ < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
            Subtype.coe_injective (b := a) fun ⟨⟨_, hx⟩, rfl⟩ ↦ hx ha
        have hall : ∀ ⦃u v : W⦄, u ∈ A → v ∉ A → H.Adj u v := fun u v hu hv ↦ by
          by_contra hnadj
          exact hnoC hu hv ⟨fun h ↦ hv (h ▸ hu), hnadj⟩
        exact .of_iso (SimpleGraph.induceComplJoinIso H A hall)
          ((ih _ hltA (H.induce A) rfl (hH.induce A)).join
            (ih _ hltAc (H.induce Aᶜ) rfl (hH.induce Aᶜ)))

/-- Every finite nonempty cograph can be constructed from `1`-vertex graphs by complementation,
disjoint union, and graph isomorphism. -/
theorem IsCograph.isComplUnionGenerated {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsCograph) : IsComplUnionGenerated G := by
  let _ : Fintype V := Fintype.ofFinite V
  exact isComplUnionGenerated_of_isCograph_aux (Fintype.card V) G rfl hG

/-- On a finite nonempty vertex type `V : Type u`, a simple graph is a cograph if and only if it
belongs to `IsComplUnionGenerated`. -/
theorem isCograph_iff_isComplUnionGenerated {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} : G.IsCograph ↔ IsComplUnionGenerated G :=
  ⟨IsCograph.isComplUnionGenerated, IsComplUnionGenerated.isCograph⟩

end ComplUnionGenerated

/-! ### Complete twin reduction characterization of cographs -/

section CompleteTwinReductionCharacterization

/-- If vertex-deletion twin reduction on `G` reaches a subsingleton subset `S`, then `G` is a
cograph. -/
theorem isCograph_of_twinDeleteReachable_subsingleton {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : TwinDeleteReachable G S) (hsub : Subsingleton S) : G.IsCograph := by
  rw [twinDeleteReachable_def] at hS
  suffices ∀ {S₀ S₁ : Set V}, Relation.ReflTransGen (TwinDeleteStep G) S₀ S₁ →
      (G.induce S₁).IsCograph → (G.induce S₀).IsCograph by
    let iso : G.induce (Set.univ : Set V) ≃g G :=
      { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
    exact iso.isCograph_iff.mp (this hS SimpleGraph.isCograph_of_subsingleton)
  intro S₀ S₁ hreach
  induction hreach with
  | refl => exact id
  | @tail S₁ S₂ _ hstep ih =>
    intro h2
    obtain ⟨u, v, huv, rfl⟩ := twinDeleteStep_iff.mp hstep
    let iso : G.induce (S₁ \ {v.1}) ≃g (G.induce S₁).induce ({v}ᶜ : Set S₁) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨x, hx₁⟩, hx₂⟩ ↦ ⟨x, hx₁, fun h ↦ hx₂ (Subtype.ext h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ih (huv.isCograph_iff_induce_compl_singleton.mpr (iso.isCograph_iff.mp h2))

/-- If vertex-deletion twin reduction on `G` reaches a `1`-vertex subset `S` (`S.ncard = 1`),
then `G` is a cograph. -/
theorem isCograph_of_twinDeleteReachable_ncard_eq_one {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : TwinDeleteReachable G S) (hcard : S.ncard = 1) : G.IsCograph := by
  obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hcard
  have hsub : Subsingleton ({a} : Set V) :=
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (hx.trans hy.symm)⟩
  exact isCograph_of_twinDeleteReachable_subsingleton hS hsub

/-- If partition-level twin reduction on `G` reaches the single-part partition `⊤`, then `G` is a
cograph. -/
theorem isCograph_of_twinReductionReachable_top {V : Type*} {G : SimpleGraph V}
    (h : TwinReductionReachable G ⊤) : G.IsCograph := by
  obtain ⟨S, hS, hbij, -⟩ := h.exists_twinDeleteReachable
  have hsubQ : Subsingleton (Quotient (⊤ : Setoid V)) := Quotient.subsingleton_iff.mpr rfl
  have hsubS : Subsingleton S := ⟨fun _ _ ↦ hbij.1 (hsubQ.elim _ _)⟩
  exact isCograph_of_twinDeleteReachable_subsingleton hS hsubS

/-- Every finite cograph reaches `⊤` by complete partition-level twin reduction. -/
theorem IsCograph.isCompleteTwinReduction_top {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCograph) : IsCompleteTwinReduction G ⊤ := by
  rw [isCompleteTwinReduction_top_iff]
  suffices ∀ n : ℕ, ∀ P₀ : Setoid V, TwinReductionReachable G P₀ →
      Nat.card (Quotient P₀) = n → TwinReductionReachable G ⊤ from
    this _ ⊥ (TwinReductionReachable.bot G) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P₀ hreach hn
    by_cases hsub : Subsingleton (Quotient P₀)
    · have htop : P₀ = ⊤ :=
        Setoid.eq_top_iff.mpr fun x y ↦ Quotient.exact (hsub.elim ⟦x⟧ ⟦y⟧)
      exact htop ▸ hreach
    · have : Nontrivial (Quotient P₀) := not_subsingleton_iff_nontrivial.mp hsub
      have hqcog : (quotientGraph G P₀).IsCograph := by
        rw [quotientGraph_def]
        exact hreach.isModularSetoid.isModularPartition.isCograph_modularQuotient hG
      obtain ⟨a, b, hab⟩ := hqcog.hasTwinPair
      have hlt : Nat.card (Quotient (mergeParts P₀ a b)) < n :=
        hn ▸ card_quotient_mergeParts_lt hab.ne
      have hreach' : TwinReductionReachable G (mergeParts P₀ a b) := by
        rw [twinReductionReachable_def] at hreach ⊢
        exact hreach.tail (twinReductionStep_iff.mpr ⟨a, b, hab, rfl⟩)
      exact ih _ hlt (mergeParts P₀ a b) hreach' rfl

/-- On a finite cograph `G`, every complete partition-level twin reduction equals `⊤`. -/
theorem IsCograph.eq_top_of_isCompleteTwinReduction {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) {P : Setoid V} (hP : IsCompleteTwinReduction G P) : P = ⊤ := by
  obtain ⟨hreach, hno⟩ := isCompleteTwinReduction_iff.mp hP
  have hqcog : (quotientGraph G P).IsCograph := by
    rw [quotientGraph_def]
    exact hreach.isModularSetoid.isModularPartition.isCograph_modularQuotient hG
  have hsub : Subsingleton (Quotient P) := by
    by_contra hns
    have : Nontrivial (Quotient P) := not_subsingleton_iff_nontrivial.mp hns
    exact hno hqcog.hasTwinPair
  exact Setoid.eq_top_iff.mpr fun x y ↦ Quotient.exact (hsub.elim ⟦x⟧ ⟦y⟧)

/-- On a finite nonempty cograph `G`, every complete vertex-deletion twin reduction yields a
`1`-vertex subset (`S.ncard = 1`). -/
theorem IsCograph.ncard_eq_one_of_isCompleteTwinDeleteReduction {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hG : G.IsCograph) {S : Set V}
    (hS : IsCompleteTwinDeleteReduction G S) : S.ncard = 1 := by
  obtain ⟨P, hP, ⟨iso⟩⟩ := exists_isCompleteTwinReduction_of_delete hS
  have htop : P = ⊤ := IsCograph.eq_top_of_isCompleteTwinReduction hG hP
  subst htop
  let v₀ : S := iso ⟦Classical.arbitrary V⟧
  have hS_eq : S = {v₀.1} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ v₀.2⟩
    have hq : iso.symm ⟨x, hx⟩ = iso.symm v₀ :=
      (Quotient.subsingleton_iff.mpr rfl).elim _ _
    exact congrArg (fun z : S ↦ z.1) (iso.symm.injective hq)
  rw [hS_eq, Set.ncard_singleton]

/-- On any nonempty vertex type `V`, existence of a `1`-vertex complete vertex-deletion twin
reduction is equivalent to `IsCompleteTwinReduction G ⊤`. -/
theorem exists_isCompleteTwinDeleteReduction_ncard_one_iff_isCompleteTwinReduction_top
    {V : Type*} [Nonempty V] {G : SimpleGraph V} :
    (∃ S : Set V, IsCompleteTwinDeleteReduction G S ∧ S.ncard = 1) ↔
      IsCompleteTwinReduction G ⊤ := by
  constructor
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨P, hP, ⟨iso⟩⟩ := exists_isCompleteTwinReduction_of_delete hS
    obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hcard
    have hsubS : Subsingleton ({a} : Set V) :=
      ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (hx.trans hy.symm)⟩
    have hsubQ : Subsingleton (Quotient P) := ⟨fun _ _ ↦ iso.injective (hsubS.elim _ _)⟩
    have htop : P = ⊤ := Setoid.eq_top_iff.mpr fun x y ↦ Quotient.exact (hsubQ.elim ⟦x⟧ ⟦y⟧)
    exact htop ▸ hP
  · intro h
    obtain ⟨S, hS, ⟨iso⟩⟩ := exists_isCompleteTwinDeleteReduction_of_quotient h
    let v₀ : S := iso ⟦Classical.arbitrary V⟧
    have hS_eq : S = {v₀.1} := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ v₀.2⟩
      have hq : iso.symm ⟨x, hx⟩ = iso.symm v₀ :=
        (Quotient.subsingleton_iff.mpr rfl).elim _ _
      exact congrArg (fun z : S ↦ z.1) (iso.symm.injective hq)
    exact ⟨S, hS, by rw [hS_eq, Set.ncard_singleton]⟩

/-- A finite simple graph `G` is a cograph if and only if `IsCompleteTwinReduction G ⊤` holds. -/
theorem isCograph_iff_isCompleteTwinReduction_top {V : Type*} [Finite V]
    {G : SimpleGraph V} : G.IsCograph ↔ IsCompleteTwinReduction G ⊤ :=
  ⟨IsCograph.isCompleteTwinReduction_top,
    fun h ↦ isCograph_of_twinReductionReachable_top ((isCompleteTwinReduction_top_iff G).mp h)⟩

/-- A finite nonempty simple graph `G` is a cograph if and only if complete vertex-deletion twin
reduction reaches a `1`-vertex induced subgraph (`S.ncard = 1`). -/
theorem isCograph_iff_exists_isCompleteTwinDeleteReduction_ncard_one {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} :
    G.IsCograph ↔ ∃ S : Set V, IsCompleteTwinDeleteReduction G S ∧ S.ncard = 1 :=
  isCograph_iff_isCompleteTwinReduction_top.trans
    exists_isCompleteTwinDeleteReduction_ncard_one_iff_isCompleteTwinReduction_top.symm

/-- Five-way `List.TFAE` characterization of finite nonempty cographs:
1. `P₄`-freeness (`G.IsCograph`);
2. every nontrivial induced subgraph or its complement is disconnected;
3. generation from `1`-vertex graphs by complementation and disjoint union
   (`IsComplUnionGenerated G`);
4. every nontrivial induced subgraph contains a twin pair;
5. complete vertex-deletion twin reduction yields a `1`-vertex graph. -/
theorem tfae_cograph_characterizations {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    List.TFAE [
      G.IsCograph,
      ∀ S : Set V, S.Nontrivial → ¬ (G.induce S).Connected ∨ ¬ (G.induce S)ᶜ.Connected,
      IsComplUnionGenerated G,
      ∀ S : Set V, S.Nontrivial → (G.induce S).HasTwinPair,
      ∃ S : Set V, IsCompleteTwinDeleteReduction G S ∧ S.ncard = 1] := by
  tfae_have 1 ↔ 2 := SimpleGraph.isCograph_iff_forall_induce_not_connected_or_compl
  tfae_have 1 ↔ 3 := isCograph_iff_isComplUnionGenerated
  tfae_have 1 ↔ 4 := SimpleGraph.isCograph_iff_forall_induce_hasTwinPair
  tfae_have 1 ↔ 5 := isCograph_iff_exists_isCompleteTwinDeleteReduction_ncard_one
  tfae_finish

end CompleteTwinReductionCharacterization

/-! ### Sibling partitions (`IsSiblingPartition`) and preservation under twin reduction -/

section SiblingPartition

variable {V : Type*}

/-- A setoid `P : Setoid V` is a *sibling partition* of `G : SimpleGraph V` if the induced subgraph
on every part `{v : V | ⟦v⟧ = q}` is a cograph and `P` is a modular setoid of `G` (between any two
distinct parts there are either no edges or all possible edges). -/
def IsSiblingPartition (G : SimpleGraph V) (P : Setoid V) : Prop :=
  (∀ q : Quotient P, (G.induce {v : V | ⟦v⟧ = q}).IsCograph) ∧ IsModularSetoid G P

/-- Definitional expansion of `IsSiblingPartition`. -/
theorem isSiblingPartition_def (G : SimpleGraph V) (P : Setoid V) :
    IsSiblingPartition G P =
      ((∀ q : Quotient P, (G.induce {v : V | ⟦v⟧ = q}).IsCograph) ∧ IsModularSetoid G P) :=
  rfl

/-- Equivalence unfolding `IsSiblingPartition`. -/
@[grind =]
theorem isSiblingPartition_iff {G : SimpleGraph V} {P : Setoid V} :
    IsSiblingPartition G P ↔
      (∀ q : Quotient P, (G.induce {v : V | ⟦v⟧ = q}).IsCograph) ∧ IsModularSetoid G P :=
  Iff.rfl

/-- Every part of a sibling partition of `G` induces a cograph. -/
theorem IsSiblingPartition.induce_isCograph {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) (q : Quotient P) :
    (G.induce {v : V | ⟦v⟧ = q}).IsCograph :=
  hP.1 q

/-- Every sibling partition of `G` is a modular setoid of `G`. -/
theorem IsSiblingPartition.isModularSetoid {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) : IsModularSetoid G P :=
  hP.2

/-- Explicit rule-based characterization of a sibling partition: (a) the induced subgraph on every
part is a cograph, and (b) between any two distinct parts there are either no edges or all possible
edges. -/
theorem isSiblingPartition_iff_uniform {G : SimpleGraph V} {P : Setoid V} :
    IsSiblingPartition G P ↔
      (∀ q : Quotient P, (G.induce {v : V | ⟦v⟧ = q}).IsCograph) ∧
        ∀ p q : Quotient P, p ≠ q →
          (∀ u : V, ⟦u⟧ = p → ∀ v : V, ⟦v⟧ = q → ¬ G.Adj u v) ∨
          (∀ u : V, ⟦u⟧ = p → ∀ v : V, ⟦v⟧ = q → G.Adj u v) := by
  rw [isSiblingPartition_iff, isModularSetoid_iff_uniform]

/-- The singleton partition `⊥ : Setoid V` is always a sibling partition of `G`. -/
@[simp]
theorem isSiblingPartition_bot (G : SimpleGraph V) : IsSiblingPartition G ⊥ := by
  refine ⟨fun q ↦ ?_, isModularSetoid_bot G⟩
  have : Subsingleton {v : V | (⟦v⟧ : Quotient (⊥ : Setoid V)) = q} :=
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (Quotient.exact (hx.trans hy.symm))⟩
  exact SimpleGraph.isCograph_of_subsingleton

/-- Being a sibling partition is invariant under graph complementation. -/
@[simp]
theorem isSiblingPartition_compl {G : SimpleGraph V} {P : Setoid V} :
    IsSiblingPartition Gᶜ P ↔ IsSiblingPartition G P := by
  simp only [isSiblingPartition_iff, isModularSetoid_compl, and_congr_left_iff]
  intro _
  refine forall_congr' fun q ↦ ?_
  have hind : Gᶜ.induce {v : V | ⟦v⟧ = q} = (G.induce {v : V | ⟦v⟧ = q})ᶜ := by
    ext ⟨u, _⟩ ⟨v, _⟩
    simp [Subtype.ext_iff]
  rw [hind, SimpleGraph.isCograph_compl]

/-- The single-part partition `⊤ : Setoid V` is a sibling partition of `G` if and only if `G` is a
cograph. -/
theorem isSiblingPartition_top_iff (G : SimpleGraph V) : IsSiblingPartition G ⊤ ↔ G.IsCograph := by
  refine ⟨fun h ↦ ?_, fun hG ↦ ⟨fun _ ↦ hG.induce _, isModularSetoid_top G⟩⟩
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hset : {v : V | (⟦v⟧ : Quotient (⊤ : Setoid V)) = ⟦v₀⟧} = Set.univ := by
      ext v; simp [Quotient.eq]
    have hcog := h.induce_isCograph ⟦v₀⟧
    rw [hset] at hcog
    let iso : G.induce (Set.univ : Set V) ≃g G :=
      { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
    exact iso.isCograph_iff.mp hcog
  · have : Subsingleton V := ⟨fun x _ ↦ False.elim (hne ⟨x⟩)⟩
    exact SimpleGraph.isCograph_of_subsingleton

/-- Two vertices `u` and `v` in a common part `q` of a modular setoid `P` are twins in `G` if and
only if they are twins in the induced subgraph `G.induce {w : V | ⟦w⟧ = q}`. -/
theorem IsModularSetoid.areTwins_iff_induce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {q : Quotient P} {u v : V} (hu : ⟦u⟧ = q) (hv : ⟦v⟧ = q) :
    G.AreTwins u v ↔ (G.induce {w : V | ⟦w⟧ = q}).AreTwins ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ h.induce hu hv, fun h ↦ (isModularSetoid_iff.mp hP q).areTwins_of_induce h⟩

/-- Two vertices `u` and `v` in a common part `q` of a modular setoid `P` are false twins in `G`
if and only if they are false twins in `G.induce {w : V | ⟦w⟧ = q}`. -/
theorem IsModularSetoid.isFalseTwin_iff_induce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {q : Quotient P} {u v : V} (hu : ⟦u⟧ = q) (hv : ⟦v⟧ = q) :
    G.IsFalseTwin u v ↔ (G.induce {w : V | ⟦w⟧ = q}).IsFalseTwin ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ h.induce hu hv, fun h ↦ (isModularSetoid_iff.mp hP q).isFalseTwin_of_induce h⟩

/-- Two vertices `u` and `v` in a common part `q` of a modular setoid `P` are true twins in `G`
if and only if they are true twins in `G.induce {w : V | ⟦w⟧ = q}`. -/
theorem IsModularSetoid.isTrueTwin_iff_induce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsModularSetoid G P) {q : Quotient P} {u v : V} (hu : ⟦u⟧ = q) (hv : ⟦v⟧ = q) :
    G.IsTrueTwin u v ↔ (G.induce {w : V | ⟦w⟧ = q}).IsTrueTwin ⟨u, hu⟩ ⟨v, hv⟩ :=
  ⟨fun h ↦ h.induce hu hv, fun h ↦ (isModularSetoid_iff.mp hP q).isTrueTwin_of_induce h⟩

/-- Two vertices `u` and `v` in the same part `q` of a sibling partition `P` are twins in `G` if
and only if they are twins in the induced subgraph `G.induce {w : V | ⟦w⟧ = q}`. -/
theorem IsSiblingPartition.areTwins_iff_induce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {q : Quotient P} {u v : V} (hu : ⟦u⟧ = q) (hv : ⟦v⟧ = q) :
    G.AreTwins u v ↔ (G.induce {w : V | ⟦w⟧ = q}).AreTwins ⟨u, hu⟩ ⟨v, hv⟩ :=
  hP.isModularSetoid.areTwins_iff_induce hu hv

/-- Two vertices `u` and `v` in the same part `q` of a sibling partition `P` are false twins in
`G` if and only if they are false twins in `G.induce {w : V | ⟦w⟧ = q}`. -/
theorem IsSiblingPartition.isFalseTwin_iff_induce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {q : Quotient P} {u v : V} (hu : ⟦u⟧ = q) (hv : ⟦v⟧ = q) :
    G.IsFalseTwin u v ↔ (G.induce {w : V | ⟦w⟧ = q}).IsFalseTwin ⟨u, hu⟩ ⟨v, hv⟩ :=
  hP.isModularSetoid.isFalseTwin_iff_induce hu hv

/-- Two vertices `u` and `v` in the same part `q` of a sibling partition `P` are true twins in `G`
if and only if they are true twins in `G.induce {w : V | ⟦w⟧ = q}`. -/
theorem IsSiblingPartition.isTrueTwin_iff_induce {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {q : Quotient P} {u v : V} (hu : ⟦u⟧ = q) (hv : ⟦v⟧ = q) :
    G.IsTrueTwin u v ↔ (G.induce {w : V | ⟦w⟧ = q}).IsTrueTwin ⟨u, hu⟩ ⟨v, hv⟩ :=
  hP.isModularSetoid.isTrueTwin_iff_induce hu hv

/-- Merging a twin pair `a, b` of `quotientGraph G P` preserves `IsSiblingPartition`: the merged
part induces either the disjoint sum or the complete join of two cographs, and modularity is
preserved across the remaining parts. -/
theorem mergeParts_preserves_isSiblingPartition {G : SimpleGraph V} {P : Setoid V}
    (hP : IsSiblingPartition G P) {a b : Quotient P} (hab : (quotientGraph G P).AreTwins a b) :
    IsSiblingPartition G (mergeParts P a b) := by
  classical
  refine ⟨fun q' ↦ ?_, mergeParts_preserves_isModularSetoid hP.isModularSetoid hab⟩
  induction q' using Quotient.inductionOn' with | _ u =>
  change (G.induce {v : V | (⟦v⟧ : Quotient (mergeParts P a b)) = ⟦u⟧}).IsCograph
  have hset := setOf_quotient_mk_mergeParts_eq P a b u
  by_cases hu : (⟦u⟧ : Quotient P) = a ∨ (⟦u⟧ : Quotient P) = b
  · simp only [hu, ↓reduceIte] at hset
    rw [hset]
    have ha : (G.induce {v : V | (⟦v⟧ : Quotient P) = a}).IsCograph := hP.induce_isCograph a
    have hb : (G.induce {v : V | (⟦v⟧ : Quotient P) = b}).IsCograph := hP.induce_isCograph b
    by_cases hadj : (quotientGraph G P).Adj a b
    · exact (hP.isModularSetoid.induceUnionIsoJoinOfAdj hadj).isCograph_iff.mpr
        (SimpleGraph.isCograph_join_iff.mpr ⟨ha, hb⟩)
    · exact (hP.isModularSetoid.induceUnionIsoSumOfNotAdj hab.ne hadj).isCograph_iff.mpr
        (SimpleGraph.isCograph_sum_iff.mpr ⟨ha, hb⟩)
  · simp only [hu, ↓reduceIte] at hset
    rw [hset]
    exact hP.induce_isCograph ⟦u⟧

/-- Every `TwinReductionStep` preserves `IsSiblingPartition`. -/
theorem TwinReductionStep.isSiblingPartition {G : SimpleGraph V} {P P' : Setoid V}
    (hP : IsSiblingPartition G P) (hstep : TwinReductionStep G P P') :
    IsSiblingPartition G P' := by
  obtain ⟨a, b, hab, rfl⟩ := twinReductionStep_iff.mp hstep
  exact mergeParts_preserves_isSiblingPartition hP hab

/-- Any partition obtained in the course of twin reduction is a sibling partition. -/
theorem TwinReductionReachable.isSiblingPartition {G : SimpleGraph V} {P : Setoid V}
    (h : TwinReductionReachable G P) : IsSiblingPartition G P := by
  rw [twinReductionReachable_def] at h
  induction h with
  | refl => exact isSiblingPartition_bot G
  | tail _ hstep ih => exact hstep.isSiblingPartition ih

/-- Every complete twin-reduction partition of `G` is a sibling partition of `G`. -/
theorem IsCompleteTwinReduction.isSiblingPartition {G : SimpleGraph V} {P : Setoid V}
    (h : IsCompleteTwinReduction G P) : IsSiblingPartition G P :=
  h.1.isSiblingPartition

end SiblingPartition

/-! ### Concrete cograph and sibling-partition witnesses -/

section Witnesses

/-- The `4`-vertex paw graph `pawGraph` is a cograph (and hence belongs to
`IsComplUnionGenerated`). -/
theorem pawGraph_isCograph : pawGraph.IsCograph :=
  isCograph_iff_isCompleteTwinReduction_top.mpr isCompleteTwinReduction_pawGraph_top

/-- The `4`-vertex path `pathGraph 4` does not belong to `IsComplUnionGenerated`. -/
theorem not_isComplUnionGenerated_pathGraph_four :
    ¬ IsComplUnionGenerated (SimpleGraph.pathGraph 4) :=
  fun h ↦ SimpleGraph.not_isCograph_pathGraph_four h.isCograph

/-- Complete twin reduction on `pathGraph 4` cannot reach the single-part partition `⊤`. -/
theorem not_isCompleteTwinReduction_pathGraph_four_top :
    ¬ IsCompleteTwinReduction (SimpleGraph.pathGraph 4) ⊤ :=
  fun h ↦ SimpleGraph.not_isCograph_pathGraph_four
    (isCograph_iff_isCompleteTwinReduction_top.mpr h)

/-- The coarse partition `⊤` is not a sibling partition of `pathGraph 4`. -/
theorem not_isSiblingPartition_pathGraph_four_top :
    ¬ IsSiblingPartition (SimpleGraph.pathGraph 4) ⊤ := by
  rw [isSiblingPartition_top_iff]
  exact SimpleGraph.not_isCograph_pathGraph_four

end Witnesses

end Papers.arxiv_2507_10189
