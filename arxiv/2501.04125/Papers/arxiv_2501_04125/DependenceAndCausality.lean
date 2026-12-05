module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein, "$G$-systems and 4E Cognitive Science", arXiv:2501.04125 (2025-01-07, v1),
https://arxiv.org/abs/2501.04125. Original paper copyright (c) 2025 Vadim K. Weinstein, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
constructions, and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2501_04125.Coupling

/-!
# Dependence, Team Semantics, Interventions, and Closed Causal Loops

This module formalizes the dependence and causality theory of Vadim K. Weinstein,
*$G$-systems and 4E Cognitive Science* (`arXiv:2501.04125v1`,
`Coupling.tex`, Sections 2.4 and 3):

1. **Dependence logic laws** (Section 2.4, Dependence, lines 640–668):
   monotonicity in the determining set (`GSystem.ModelsDepOn.mono_left`), anti-monotonicity in
   the determined set (`GSystem.ModelsDepOn.anti_right`), flatness / downward closure in teams
   (`GSystem.ModelsDepOn.anti_team`), empty/universal/union rules, and two-step transitivity
   (`GSystem.modelsDepOn_iterate_two_trans`).
2. **Team semantics translations** (Section 2.4, lines 648–663):
   - Concatenated team `GSystem.concatRow` / `GSystem.concatTeam` over `X ⊕ X`, proving
     `GSystem.modelsDepOn_iff_concatTeam`.
   - Two-column team `GSystem.pairRow` / `GSystem.pairTeam` over `(A → G) × (B → G)`, proving
     `GSystem.modelsDepOn_iff_pairTeam_singleValued` and functional factoring
     `GSystem.modelsDepOn_iff_exists_factor`.
3. **Interventions, substitution, and causality** (Section 3, substitution, lines 743–773):
   - Disjointness and idempotence laws for `GSystem.subst`.
   - Monotonicity and flatness of `GSystem.CausallyInfluencesOn` / `GSystem.CausallyInfluences`,
     and empty-set impossibilities on nonempty teams/fibers.
   - Exact duality between complement dependence `sys.ModelsDep Aᶜ B` and intervention invariance
     (`GSystem.modelsDep_compl_iff_forall_subst`,
     `GSystem.not_causallyInfluences_of_isReducible_disjoint`).
4. **Closed causal loops** (Section 3, lines 767–772):
   `exists_coupled_closed_causal_loop`, constructing a coupled `(ZMod 2)`-system via
   `addCoupleCover` on `Bool` with disjoint cover pieces `{false}` and `{true}` that mutually
   causally influence each other (and hence is irreducible to that disjoint cover).

## Main declarations

* `Papers.arxiv_2501_04125.GSystem.ModelsDepOn.mono_left`,
  `Papers.arxiv_2501_04125.GSystem.ModelsDepOn.anti_right`,
  `Papers.arxiv_2501_04125.GSystem.ModelsDepOn.anti_team`,
  `Papers.arxiv_2501_04125.GSystem.modelsDepOn_iterate_two_trans`
* `Papers.arxiv_2501_04125.GSystem.concatRow`, `Papers.arxiv_2501_04125.GSystem.concatTeam`,
  `Papers.arxiv_2501_04125.GSystem.modelsDepOn_iff_concatTeam`
* `Papers.arxiv_2501_04125.GSystem.pairRow`, `Papers.arxiv_2501_04125.GSystem.pairTeam`,
  `Papers.arxiv_2501_04125.GSystem.modelsDepOn_iff_pairTeam_singleValued`,
  `Papers.arxiv_2501_04125.GSystem.modelsDepOn_iff_exists_factor`
* `Papers.arxiv_2501_04125.GSystem.CausallyInfluencesOn.mono_left`,
  `Papers.arxiv_2501_04125.GSystem.CausallyInfluencesOn.mono_right`,
  `Papers.arxiv_2501_04125.GSystem.CausallyInfluencesOn.anti_team`,
  `Papers.arxiv_2501_04125.GSystem.modelsDep_compl_iff_forall_subst`,
  `Papers.arxiv_2501_04125.GSystem.not_causallyInfluences_of_isReducible_disjoint`,
  `Papers.arxiv_2501_04125.GSystem.not_causallyInfluences_of_isAddReducible_disjoint`
* `Papers.arxiv_2501_04125.exists_coupled_closed_causal_loop`

## Source correspondence

* `Coupling.tex` (`arXiv:2501.04125v1`):
  - Section 2.4 (Dependence, lines 640–668): `ModelsDepOn.*`, `ModelsDep.*`,
    `concatRow`, `concatTeam`, `modelsDepOn_iff_concatTeam`, `pairRow`, `pairTeam`,
    `modelsDepOn_iff_pairTeam_singleValued`, `modelsDepOn_iff_exists_factor`.
  - Section 3 (Intervention and causality, lines 748–773): `subst_*`,
    `CausallyInfluencesOn.*`, `CausallyInfluences.*`, `modelsDep_compl_iff_forall_subst`,
    `not_causallyInfluences_of_isReducible_disjoint`, `exists_coupled_closed_causal_loop`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04125

namespace GSystem

/-! ### 1. Dependence Logic Structural Laws -/

section DependenceLaws

variable {G X : Type*}

/-- Monotonicity of dependence in the determining set: `A ⊆ A'` and `A` determines `B` over `C`
implies `A'` determines `B` over `C`. -/
theorem ModelsDepOn.mono_left {sys : GSystem G X} {C : Set (X → G)} {A A' B : Set X}
    (hAA' : A ⊆ A') (hdep : sys.ModelsDepOn C A B) :
    sys.ModelsDepOn C A' B :=
  fun _ _ hg₀ hg₁ hA' ↦ hdep hg₀ hg₁ (hA'.mono hAA')

/-- Anti-monotonicity of dependence in the determined set: `B' ⊆ B` and `A` determines `B` over
`C` implies `A` determines `B'` over `C`. -/
theorem ModelsDepOn.anti_right {sys : GSystem G X} {C : Set (X → G)} {A B B' : Set X}
    (hB'B : B' ⊆ B) (hdep : sys.ModelsDepOn C A B) :
    sys.ModelsDepOn C A B' :=
  fun _ _ hg₀ hg₁ hA ↦ (hdep hg₀ hg₁ hA).mono hB'B

/-- Downward closure (flatness) of dependence in the team `C`: `C' ⊆ C` preserves
`sys.ModelsDepOn`. -/
theorem ModelsDepOn.anti_team {sys : GSystem G X} {C C' : Set (X → G)} {A B : Set X}
    (hC'C : C' ⊆ C) (hdep : sys.ModelsDepOn C A B) :
    sys.ModelsDepOn C' A B :=
  fun _ _ hg₀ hg₁ hA ↦ hdep (hC'C hg₀) (hC'C hg₁) hA

/-- Global dependence monotonicity in the determining set `A ⊆ A'`. -/
theorem ModelsDep.mono_left {sys : GSystem G X} {A A' B : Set X}
    (hAA' : A ⊆ A') (hdep : sys.ModelsDep A B) :
    sys.ModelsDep A' B :=
  ModelsDepOn.mono_left hAA' hdep

/-- Global dependence anti-monotonicity in the determined set `B' ⊆ B`. -/
theorem ModelsDep.anti_right {sys : GSystem G X} {A B B' : Set X}
    (hB'B : B' ⊆ B) (hdep : sys.ModelsDep A B) :
    sys.ModelsDep A B' :=
  ModelsDepOn.anti_right hB'B hdep

@[simp]
theorem modelsDepOn_empty_team (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDepOn ∅ A B :=
  fun _ _ hg₀ ↦ False.elim hg₀

@[simp]
theorem modelsDepOn_singleton (sys : GSystem G X) (g : X → G) (A B : Set X) :
    sys.ModelsDepOn {g} A B := by
  intro g₀ g₁ hg₀ hg₁ _
  rw [Set.mem_singleton_iff.mp hg₀, Set.mem_singleton_iff.mp hg₁]
  exact Set.eqOn_refl _ _

@[simp]
theorem modelsDepOn_empty_right (sys : GSystem G X) (C : Set (X → G)) (A : Set X) :
    sys.ModelsDepOn C A ∅ :=
  fun _ _ _ _ _ _ hz ↦ False.elim hz

@[simp]
theorem modelsDep_empty_right (sys : GSystem G X) (A : Set X) :
    sys.ModelsDep A ∅ :=
  modelsDepOn_empty_right sys Set.univ A

@[simp]
theorem modelsDepOn_univ_left (sys : GSystem G X) (C : Set (X → G)) (B : Set X) :
    sys.ModelsDepOn C Set.univ B := by
  intro g₀ g₁ _ _ huniv
  have heq : g₀ = g₁ := funext fun x ↦ huniv (Set.mem_univ x)
  subst heq
  exact Set.eqOn_refl _ _

@[simp]
theorem modelsDep_univ_left (sys : GSystem G X) (B : Set X) :
    sys.ModelsDep Set.univ B :=
  modelsDepOn_univ_left sys Set.univ B

/-- Dependence on a union `B₁ ∪ B₂` splits into dependence on `B₁` and `B₂` separately. -/
theorem modelsDepOn_union_right_iff (sys : GSystem G X) (C : Set (X → G)) (A B₁ B₂ : Set X) :
    sys.ModelsDepOn C A (B₁ ∪ B₂) ↔
      sys.ModelsDepOn C A B₁ ∧ sys.ModelsDepOn C A B₂ := by
  constructor
  · intro h
    exact ⟨h.anti_right Set.subset_union_left, h.anti_right Set.subset_union_right⟩
  · rintro ⟨h₁, h₂⟩ g₀ g₁ hg₀ hg₁ hA z hz
    rcases hz with hz₁ | hz₂
    · exact h₁ hg₀ hg₁ hA hz₁
    · exact h₂ hg₀ hg₁ hA hz₂

/-- Global dependence on a union `B₁ ∪ B₂` splits into `B₁` and `B₂` separately. -/
theorem modelsDep_union_right_iff (sys : GSystem G X) (A B₁ B₂ : Set X) :
    sys.ModelsDep A (B₁ ∪ B₂) ↔ sys.ModelsDep A B₁ ∧ sys.ModelsDep A B₂ :=
  modelsDepOn_union_right_iff sys Set.univ A B₁ B₂

/-- Two-step transitivity of dependence across teams: if `sys.step '' C ⊆ C'`, `A` determines `D`
over `C`, and `D` determines `B` over `C'`, then `A` determines `B` over `C` in `sys.iterate 2`. -/
theorem modelsDepOn_iterate_two_trans {sys : GSystem G X} {C C' : Set (X → G)} {A D B : Set X}
    (himg : sys.step '' C ⊆ C')
    (hAD : sys.ModelsDepOn C A D) (hDB : sys.ModelsDepOn C' D B) :
    (sys.iterate 2).ModelsDepOn C A B := by
  intro g₀ g₁ hg₀ hg₁ hA
  have hD : D.EqOn (sys.step g₀) (sys.step g₁) := hAD hg₀ hg₁ hA
  have hs₀ : sys.step g₀ ∈ C' := himg ⟨g₀, hg₀, rfl⟩
  have hs₁ : sys.step g₁ ∈ C' := himg ⟨g₁, hg₁, rfl⟩
  have hstep2 : ∀ g : X → G, (sys.iterate 2).step g = sys.step (sys.step g) := by
    intro g
    rw [iterate_step, Function.iterate_succ_apply', Function.iterate_one]
  rw [hstep2 g₀, hstep2 g₁]
  exact hDB hs₀ hs₁ hD

/-- Global two-step transitivity of dependence: `A` determines `D` and `D` determines `B` implies
`A` determines `B` in `sys.iterate 2`. -/
theorem modelsDep_iterate_two_trans {sys : GSystem G X} {A D B : Set X}
    (hAD : sys.ModelsDep A D) (hDB : sys.ModelsDep D B) :
    (sys.iterate 2).ModelsDep A B :=
  modelsDepOn_iterate_two_trans (Set.subset_univ _) hAD hDB

end DependenceLaws

/-! ### 2. Team Semantics Translations -/

section TeamSemantics

variable {G X : Type*}

/-- Horizontally concatenated row `(g, sys.step g)` indexed by `X ⊕ X` (corresponding to `X₀ ⊔ X₁`
in team semantics). -/
def concatRow (sys : GSystem G X) (g : X → G) : X ⊕ X → G
  | Sum.inl x => g x
  | Sum.inr x => sys.step g x

/-- Definitional unfolding of `concatRow`. -/
theorem concatRow_def (sys : GSystem G X) (g : X → G) :
    concatRow sys g = fun z ↦ match z with | Sum.inl x => g x | Sum.inr x => sys.step g x :=
  rfl

@[simp]
theorem concatRow_inl (sys : GSystem G X) (g : X → G) (x : X) :
    concatRow sys g (Sum.inl x) = g x :=
  rfl

@[simp]
theorem concatRow_inr (sys : GSystem G X) (g : X → G) (x : X) :
    concatRow sys g (Sum.inr x) = sys.step g x :=
  rfl

/-- Concatenated team `{(g, sys.step g) | g ∈ C}` in `(X ⊕ X) → G`. -/
def concatTeam (sys : GSystem G X) (C : Set (X → G)) : Set (X ⊕ X → G) :=
  concatRow sys '' C

/-- Definitional unfolding of `concatTeam`. -/
theorem concatTeam_def (sys : GSystem G X) (C : Set (X → G)) :
    concatTeam sys C = concatRow sys '' C :=
  rfl

@[simp]
theorem mem_concatTeam_iff (sys : GSystem G X) (C : Set (X → G)) (r : X ⊕ X → G) :
    r ∈ concatTeam sys C ↔ ∃ g ∈ C, concatRow sys g = r :=
  Iff.rfl

/-- Equivalence between `sys.ModelsDepOn C A B` and the team-semantics dependence atom
`=(Sum.inl '' A; Sum.inr '' B)` evaluated on the concatenated team `concatTeam sys C`. -/
theorem modelsDepOn_iff_concatTeam (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    sys.ModelsDepOn C A B ↔
      ∀ ⦃r₀ r₁ : X ⊕ X → G⦄, r₀ ∈ concatTeam sys C → r₁ ∈ concatTeam sys C →
        (Sum.inl '' A).EqOn r₀ r₁ → (Sum.inr '' B).EqOn r₀ r₁ := by
  constructor
  · rintro hdep r₀ r₁ ⟨g₀, hg₀, rfl⟩ ⟨g₁, hg₁, rfl⟩ hA
    have hA' : A.EqOn g₀ g₁ := by
      intro x hx
      exact hA ⟨x, hx, rfl⟩
    have hB := hdep hg₀ hg₁ hA'
    rintro _ ⟨y, hy, rfl⟩
    exact hB hy
  · intro hteam g₀ g₁ hg₀ hg₁ hA
    have hA' : (Sum.inl '' A).EqOn (concatRow sys g₀) (concatRow sys g₁) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hA hx
    have hB := hteam ⟨g₀, hg₀, rfl⟩ ⟨g₁, hg₁, rfl⟩ hA'
    intro y hy
    exact hB ⟨y, hy, rfl⟩

/-- Two-column team row `(g|_A, sys.step g|_B)` in `(A → G) × (B → G)`. -/
def pairRow (sys : GSystem G X) (A B : Set X) (g : X → G) : (A → G) × (B → G) :=
  (restrictSet A g, restrictSet B (sys.step g))

/-- Definitional unfolding of `pairRow`. -/
theorem pairRow_def (sys : GSystem G X) (A B : Set X) (g : X → G) :
    pairRow sys A B g = (restrictSet A g, restrictSet B (sys.step g)) :=
  rfl

@[simp]
theorem pairRow_fst (sys : GSystem G X) (A B : Set X) (g : X → G) :
    (pairRow sys A B g).1 = restrictSet A g :=
  rfl

@[simp]
theorem pairRow_snd (sys : GSystem G X) (A B : Set X) (g : X → G) :
    (pairRow sys A B g).2 = restrictSet B (sys.step g) :=
  rfl

/-- Two-column team `{(g|_A, sys.step g|_B) | g ∈ C}` in `(A → G) × (B → G)`. -/
def pairTeam (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) : Set ((A → G) × (B → G)) :=
  pairRow sys A B '' C

/-- Definitional unfolding of `pairTeam`. -/
theorem pairTeam_def (sys : GSystem G X) (C : Set (X → G)) (A B : Set X) :
    pairTeam sys C A B = pairRow sys A B '' C :=
  rfl

@[simp]
theorem mem_pairTeam_iff (sys : GSystem G X) (C : Set (X → G)) (A B : Set X)
    (p : (A → G) × (B → G)) :
    p ∈ pairTeam sys C A B ↔ ∃ g ∈ C, pairRow sys A B g = p :=
  Iff.rfl

/-- `sys.ModelsDepOn C A B` holds iff the two-column team `pairTeam sys C A B` is single-valued
from the `A`-column to the `B`-column. -/
theorem modelsDepOn_iff_pairTeam_singleValued (sys : GSystem G X) (C : Set (X → G))
    (A B : Set X) :
    sys.ModelsDepOn C A B ↔
      ∀ ⦃p q : (A → G) × (B → G)⦄, p ∈ pairTeam sys C A B → q ∈ pairTeam sys C A B →
        p.1 = q.1 → p.2 = q.2 := by
  rw [modelsDepOn_iff_restrictSet]
  constructor
  · rintro hdep p q ⟨g₀, hg₀, rfl⟩ ⟨g₁, hg₁, rfl⟩ heq
    exact hdep hg₀ hg₁ heq
  · rintro hpair g₀ g₁ hg₀ hg₁ heq
    exact hpair ⟨g₀, hg₀, rfl⟩ ⟨g₁, hg₁, rfl⟩ heq

/-- Functional factoring characterization over any nonempty team `C`: `A` determines `B` over `C`
iff `(sys.step g)|_B` factors as a function `F (g|_A)` for all `g ∈ C`. -/
theorem modelsDepOn_iff_exists_factor {sys : GSystem G X} {C : Set (X → G)} (hC : C.Nonempty)
    (A B : Set X) :
    sys.ModelsDepOn C A B ↔
      ∃ F : (A → G) → (B → G), ∀ g ∈ C, restrictSet B (sys.step g) = F (restrictSet A g) := by
  rw [modelsDepOn_iff_restrictSet]
  constructor
  · intro hdep
    classical
    rcases hC with ⟨g₀, hg₀⟩
    refine ⟨fun a ↦ if h : ∃ g ∈ C, restrictSet A g = a then
      restrictSet B (sys.step h.choose) else restrictSet B (sys.step g₀), ?_⟩
    intro g hg
    have hex : ∃ g' ∈ C, restrictSet A g' = restrictSet A g := ⟨g, hg, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hdep hg hex.choose_spec.1 hex.choose_spec.2.symm
  · rintro ⟨F, hF⟩ g₀ g₁ hg₀ hg₁ hA
    rw [hF g₀ hg₀, hF g₁ hg₁, hA]

/-- Functional factoring characterization of global dependence `sys.ModelsDep A B` when `G` is
nonempty. -/
theorem modelsDep_iff_exists_factor [Nonempty G] (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDep A B ↔
      ∃ F : (A → G) → (B → G), ∀ g : X → G, restrictSet B (sys.step g) = F (restrictSet A g) := by
  have hC : (Set.univ : Set (X → G)).Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary G, Set.mem_univ _⟩
  simpa only [modelsDep_def, Set.mem_univ, forall_true_left] using
    modelsDepOn_iff_exists_factor (sys := sys) hC A B

end TeamSemantics

/-! ### 3. Substitution and Causality Laws -/

section CausalityLaws

variable {G X : Type*}

@[simp]
theorem subst_empty (g : X → G) (s : (∅ : Set X) → G) :
    subst g ∅ s = g := by
  funext x
  exact subst_of_notMem g ∅ s (Set.notMem_empty x)

@[simp]
theorem subst_univ (g : X → G) (s : ↥(Set.univ : Set X) → G) :
    subst g Set.univ s = fun x ↦ s ⟨x, Set.mem_univ x⟩ := by
  funext x
  exact subst_of_mem g Set.univ s (Set.mem_univ x)

/-- Substitution `subst g S s` leaves `g` unchanged iff `s` agrees with `restrictSet S g`. -/
theorem subst_eq_self_iff (g : X → G) (S : Set X) (s : S → G) :
    subst g S s = g ↔ s = restrictSet S g := by
  constructor
  · intro h
    funext x
    rw [← subst_of_mem g S s x.2, h]
    rfl
  · rintro rfl
    exact subst_restrictSet g S

/-- Restricting `subst g S s` to a disjoint set `T` recovers `restrictSet T g`. -/
theorem restrictSet_subst_of_disjoint (g : X → G) {S T : Set X} (hST : Disjoint S T)
    (s : S → G) :
    restrictSet T (subst g S s) = restrictSet T g := by
  funext t
  exact subst_of_notMem g S s (Set.disjoint_right.mp hST t.2)

/-- Substitutions on disjoint sets `S` and `T` commute. -/
theorem subst_comm_of_disjoint (g : X → G) {S T : Set X} (hST : Disjoint S T)
    (s : S → G) (t : T → G) :
    subst (subst g S s) T t = subst (subst g T t) S s := by
  funext x
  by_cases hxS : x ∈ S
  · have hxT : x ∉ T := Set.disjoint_left.mp hST hxS
    rw [subst_of_notMem _ T t hxT, subst_of_mem g S s hxS, subst_of_mem _ S s hxS]
  · by_cases hxT : x ∈ T
    · rw [subst_of_mem _ T t hxT, subst_of_notMem _ S s hxS, subst_of_mem g T t hxT]
    · rw [subst_of_notMem _ T t hxT, subst_of_notMem g S s hxS,
        subst_of_notMem _ S s hxS, subst_of_notMem g T t hxT]

/-- Monotonicity of causal influence in the intervened set `A ⊆ A'`. -/
theorem CausallyInfluencesOn.mono_left {sys : GSystem G X} {C : Set (X → G)} {A A' B : Set X}
    (hAA' : A ⊆ A') (hcaus : sys.CausallyInfluencesOn C A B) :
    sys.CausallyInfluencesOn C A' B := by
  intro g hg
  rcases hcaus g hg with ⟨s, hs⟩
  classical
  let s' : A' → G := fun a' ↦ if ha : a'.1 ∈ A then s ⟨a'.1, ha⟩ else g a'.1
  have hsubst : subst g A' s' = subst g A s := by
    funext x
    by_cases hxA : x ∈ A
    · have hxA' : x ∈ A' := hAA' hxA
      rw [subst_of_mem g A' s' hxA', subst_of_mem g A s hxA]
      exact dite_eq_left_of_eq_true (eq_true hxA)
    · by_cases hxA' : x ∈ A'
      · rw [subst_of_mem g A' s' hxA', subst_of_notMem g A s hxA]
        exact dite_eq_right_of_eq_false (eq_false hxA)
      · rw [subst_of_notMem g A' s' hxA', subst_of_notMem g A s hxA]
  refine ⟨s', ?_⟩
  rw [hsubst]
  exact hs

/-- Monotonicity of causal influence in the target set `B ⊆ B'`. -/
theorem CausallyInfluencesOn.mono_right {sys : GSystem G X} {C : Set (X → G)} {A B B' : Set X}
    (hBB' : B ⊆ B') (hcaus : sys.CausallyInfluencesOn C A B) :
    sys.CausallyInfluencesOn C A B' := by
  intro g hg
  rcases hcaus g hg with ⟨s, hs⟩
  exact ⟨s, fun hEq ↦ hs (hEq.mono hBB')⟩

/-- Downward closure of causal influence in the team `C' ⊆ C`. -/
theorem CausallyInfluencesOn.anti_team {sys : GSystem G X} {C C' : Set (X → G)} {A B : Set X}
    (hC'C : C' ⊆ C) (hcaus : sys.CausallyInfluencesOn C A B) :
    sys.CausallyInfluencesOn C' A B :=
  fun g hg ↦ hcaus g (hC'C hg)

/-- Global causal influence monotonicity in the intervened set `A ⊆ A'`. -/
theorem CausallyInfluences.mono_left {sys : GSystem G X} {A A' B : Set X}
    (hAA' : A ⊆ A') (hcaus : sys.CausallyInfluences A B) :
    sys.CausallyInfluences A' B :=
  CausallyInfluencesOn.mono_left hAA' hcaus

/-- Global causal influence monotonicity in the target set `B ⊆ B'`. -/
theorem CausallyInfluences.mono_right {sys : GSystem G X} {A B B' : Set X}
    (hBB' : B ⊆ B') (hcaus : sys.CausallyInfluences A B) :
    sys.CausallyInfluences A B' :=
  CausallyInfluencesOn.mono_right hBB' hcaus

/-- The empty set cannot causally influence any `B` over a nonempty team `C`. -/
theorem not_causallyInfluencesOn_empty_left {sys : GSystem G X} {C : Set (X → G)}
    (hC : C.Nonempty) (B : Set X) :
    ¬ sys.CausallyInfluencesOn C ∅ B := by
  intro hcaus
  rcases hC with ⟨g, hg⟩
  rcases hcaus g hg with ⟨s, hs⟩
  rw [subst_empty] at hs
  exact hs (Set.eqOn_refl _ _)

/-- No set `A` can causally influence the empty set over a nonempty team `C`. -/
theorem not_causallyInfluencesOn_empty_right {sys : GSystem G X} {C : Set (X → G)}
    (hC : C.Nonempty) (A : Set X) :
    ¬ sys.CausallyInfluencesOn C A ∅ := by
  intro hcaus
  rcases hC with ⟨g, hg⟩
  rcases hcaus g hg with ⟨_, hs⟩
  exact hs fun _ hx ↦ False.elim hx

/-- The empty set cannot globally causally influence any `B` when `G` is nonempty. -/
theorem not_causallyInfluences_empty_left [Nonempty G] (sys : GSystem G X) (B : Set X) :
    ¬ sys.CausallyInfluences ∅ B :=
  not_causallyInfluencesOn_empty_left ⟨fun _ ↦ Classical.arbitrary G, Set.mem_univ _⟩ B

/-- No set `A` can globally causally influence the empty set when `G` is nonempty. -/
theorem not_causallyInfluences_empty_right [Nonempty G] (sys : GSystem G X) (A : Set X) :
    ¬ sys.CausallyInfluences A ∅ :=
  not_causallyInfluencesOn_empty_right ⟨fun _ ↦ Classical.arbitrary G, Set.mem_univ _⟩ A

/-- Global duality: `Aᶜ` determines `B` in `sys` iff every intervention `s : A → G` at every
state `g : X → G` preserves `(sys.step g)|_B`. -/
theorem modelsDep_compl_iff_forall_subst (sys : GSystem G X) (A B : Set X) :
    sys.ModelsDep Aᶜ B ↔
      ∀ (g : X → G) (s : A → G), B.EqOn (sys.step g) (sys.step (subst g A s)) := by
  rw [modelsDep_iff]
  constructor
  · intro hdep g s
    exact hdep (eqOn_subst_compl g A s).symm
  · intro hsubst g₀ g₁ hcompl
    have h1 : g₁ = subst g₀ A (restrictSet A g₁) := by
      funext x
      by_cases hx : x ∈ A
      · rw [subst_of_mem g₀ A (restrictSet A g₁) hx]
        rfl
      · rw [subst_of_notMem g₀ A (restrictSet A g₁) hx]
        exact (hcompl hx).symm
    rw [h1]
    exact hsubst g₀ (restrictSet A g₁)

/-- `Aᶜ` determines `B` iff `A` fails to causally influence `B` on every singleton team `{g}`. -/
theorem modelsDep_compl_iff_forall_not_causallyInfluencesOn_singleton (sys : GSystem G X)
    (A B : Set X) :
    sys.ModelsDep Aᶜ B ↔ ∀ g : X → G, ¬ sys.CausallyInfluencesOn {g} A B := by
  rw [modelsDep_compl_iff_forall_subst]
  constructor
  · intro h g hcaus
    rcases hcaus g (Set.mem_singleton g) with ⟨s, hs⟩
    exact hs (h g s)
  · intro h g s
    by_contra hne
    exact h g fun _ hg ↦ by
      rw [Set.mem_singleton_iff.mp hg]
      exact ⟨s, hne⟩

/-- Whenever `A` globally causally influences `B` (for nonempty `G`), `Aᶜ` cannot determine `B`. -/
theorem not_modelsDep_compl_of_causallyInfluences [Nonempty G] {sys : GSystem G X} {A B : Set X}
    (hcaus : sys.CausallyInfluences A B) :
    ¬ sys.ModelsDep Aᶜ B := by
  rw [modelsDep_compl_iff_forall_not_causallyInfluencesOn_singleton]
  intro h
  let g₀ : X → G := fun _ ↦ Classical.arbitrary G
  exact h g₀ fun _ hg ↦ by
    rw [Set.mem_singleton_iff.mp hg]
    exact hcaus g₀ (Set.mem_univ g₀)

/-- If `sys` is reducible to a *disjoint* cover `{A, B}` over a nonempty magma `G`, neither
component can globally causally influence the other. -/
@[to_additive not_causallyInfluences_of_isAddReducible_disjoint
/-- If `sys` is additively reducible to a *disjoint* cover `{A, B}` over a nonempty additive magma
`G`, neither component can globally causally influence the other. -/]
theorem not_causallyInfluences_of_isReducible_disjoint [Mul G] [Nonempty G]
    {sys : GSystem G X} {A B : Set X} (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ)
    (hred : sys.IsReducible A B hcov) :
    ¬ sys.CausallyInfluences A B ∧ ¬ sys.CausallyInfluences B A := by
  rw [isReducible_iff] at hred
  rcases hred with ⟨α, β, rfl⟩
  have hB : (coupleCover A B hcov α β).ModelsDep Aᶜ B := by
    rw [modelsDep_iff]
    intro g₀ g₁ hcompl z hzB
    have hzA : z ∉ A := Set.disjoint_right.mp hdisj hzB
    have hBA : z ∈ B \ A := ⟨hzB, hzA⟩
    rw [coupleCover_apply_of_mem_sdiff_right A B hcov α β g₀ hBA,
      coupleCover_apply_of_mem_sdiff_right A B hcov α β g₁ hBA]
    have hY : restrictSet B g₀ = restrictSet B g₁ := by
      funext ⟨y, hy⟩
      exact hcompl (Set.disjoint_right.mp hdisj hy)
    rw [hY]
  have hA : (coupleCover A B hcov α β).ModelsDep Bᶜ A := by
    rw [modelsDep_iff]
    intro g₀ g₁ hcompl z hzA
    have hzB : z ∉ B := Set.disjoint_left.mp hdisj hzA
    have hAB : z ∈ A \ B := ⟨hzA, hzB⟩
    rw [coupleCover_apply_of_mem_sdiff A B hcov α β g₀ hAB,
      coupleCover_apply_of_mem_sdiff A B hcov α β g₁ hAB]
    have hX : restrictSet A g₀ = restrictSet A g₁ := by
      funext ⟨x, hx⟩
      exact hcompl (Set.disjoint_left.mp hdisj hx)
    rw [hX]
  exact ⟨fun hc ↦ not_modelsDep_compl_of_causallyInfluences hc hB,
    fun hc ↦ not_modelsDep_compl_of_causallyInfluences hc hA⟩

end CausalityLaws

end GSystem

/-! ### 4. Coupled Closed Causal Loop Witness -/

section ClosedCausalLoops

/-- Concrete coupled `(ZMod 2)`-system constructed via `addCoupleCover` on `Bool` realizing a
genuine closed causal loop: the disjoint covering components `A = {false}` and `B = {true}`
mutually causally influence each other (`CausallyInfluences A B ∧ CausallyInfluences B A`), and
consequently the coupled system is not additively reducible to the disjoint cover `{A, B}`. -/
theorem exists_coupled_closed_causal_loop :
    ∃ (Z : Type) (A B : Set Z) (hcov : A ∪ B = Set.univ)
      (α : GSystem (ZMod 2) (Set.univ : Set Z)) (β : GSystem (ZMod 2) (Set.univ : Set Z)),
      let sys := addCoupleCover Set.univ Set.univ (Set.union_self Set.univ) α β
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
        sys.CausallyInfluences A B ∧ sys.CausallyInfluences B A ∧
        ¬ sys.IsAddReducible A B hcov := by
  let A : Set Bool := {false}
  let B : Set Bool := {true}
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_iff]
    intro z ⟨hzA, hzB⟩
    have hf : z = false := hzA
    have ht : z = true := hzB
    exact Bool.false_ne_true (hf.symm.trans ht)
  have hcov : A ∪ B = Set.univ := by
    ext z
    cases z <;> simp [A, B]
  let α : GSystem (ZMod 2) (Set.univ : Set Bool) := ⟨fun g z ↦
    match z.1 with
    | false => g ⟨true, Set.mem_univ true⟩
    | true => 0⟩
  let β : GSystem (ZMod 2) (Set.univ : Set Bool) := ⟨fun g z ↦
    match z.1 with
    | false => 0
    | true => g ⟨false, Set.mem_univ false⟩⟩
  let sys := addCoupleCover Set.univ Set.univ (Set.union_self Set.univ) α β
  have hstep : ∀ (g : Bool → ZMod 2) (z : Bool),
      sys.step g z = if z then g false else g true := by
    intro g z
    have hinter : z ∈ (Set.univ : Set Bool) ∩ Set.univ := ⟨Set.mem_univ z, Set.mem_univ z⟩
    change (addCoupleCover Set.univ Set.univ (Set.union_self Set.univ) α β).step g z = _
    rw [addCoupleCover_apply_of_mem_inter _ _ _ _ _ g hinter]
    cases z
    · change g true + 0 = g true
      rw [add_zero]
    · change 0 + g false = g false
      rw [zero_add]
  have hAB : sys.CausallyInfluences A B := by
    intro g _
    refine ⟨fun _ ↦ g false + 1, ?_⟩
    intro hEq
    have htrue := hEq (rfl : (true : Bool) ∈ B)
    rw [hstep, hstep, GSystem.subst_of_mem g A _ (rfl : (false : Bool) ∈ A)] at htrue
    change g false = g false + 1 at htrue
    have h01 : (0 : ZMod 2) = 1 := by
      calc
        (0 : ZMod 2) = g false - g false := (sub_self (g false)).symm
        _ = (g false + 1) - g false := by nth_rw 1 [htrue]
        _ = 1 := add_sub_cancel_left (g false) 1
    exact absurd h01 (by decide)
  have hBA : sys.CausallyInfluences B A := by
    intro g _
    refine ⟨fun _ ↦ g true + 1, ?_⟩
    intro hEq
    have hfalse := hEq (rfl : (false : Bool) ∈ A)
    rw [hstep, hstep, GSystem.subst_of_mem g B _ (rfl : (true : Bool) ∈ B)] at hfalse
    change g true = g true + 1 at hfalse
    have h01 : (0 : ZMod 2) = 1 := by
      calc
        (0 : ZMod 2) = g true - g true := (sub_self (g true)).symm
        _ = (g true + 1) - g true := by nth_rw 1 [hfalse]
        _ = 1 := add_sub_cancel_left (g true) 1
    exact absurd h01 (by decide)
  refine ⟨Bool, A, B, hcov, α, β, hdisj, ⟨false, rfl⟩, ⟨true, rfl⟩, hAB, hBA, ?_⟩
  intro hred
  exact (GSystem.not_causallyInfluences_of_isAddReducible_disjoint hdisj hcov hred).1 hAB

end ClosedCausalLoops

end Papers.arxiv_2501_04125
